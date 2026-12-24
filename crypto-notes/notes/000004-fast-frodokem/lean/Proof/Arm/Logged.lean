import Proof.Common.Logged
import Proof.Model.Arm.Step

/-!
# The events of an aarch64 step

A step of the model adds events, and changes memory only inside the stores among them. The exception
is a step that may lead to any state.
-/

namespace FrodoAsm.Arm

open Term

/-- The part does not store. -/
def Term.Micro.quiet : Micro → Bool
  | .stx .. | .stq .. | .std .. => false
  | _ => true

/-- The parts of the instruction change memory only inside the stores among their events. -/
def Term.Ins.fine (n : Ins) : Prop :=
  ∀ s, logged ArmState.memory ArmState.events s (n.parts.foldl Micro.step s)

theorem logged_of_eq {s u : ArmState} (l : List trace_event) (hm : u.memory = s.memory)
    (he : u.events = l ++ s.events) : logged ArmState.memory ArmState.events s u :=
  ⟨l, he, fun _ _ => congrFun hm _⟩

private theorem quiet_parts {ms : List Micro} (h : ms.all Micro.quiet = true) (s : ArmState) :
    (ms.foldl Micro.step s).memory = s.memory ∧
      ∃ l, (ms.foldl Micro.step s).events = l ++ s.events := by
  induction ms generalizing s with
  | nil => exact ⟨rfl, [], rfl⟩
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hm, l, he⟩ := ih h.2 (m.step s)
    rw [List.foldl_cons, hm, he]
    cases m <;> first
      | exact ⟨rfl, l, rfl⟩
      | exact ⟨rfl, l ++ [_], (List.append_assoc l [_] _).symm⟩
      | cases h.1

private theorem fine_quiet {n : Ins} (h : n.parts.all Micro.quiet = true) : n.fine := fun s =>
  let ⟨hm, l, he⟩ := quiet_parts h s
  logged_of_eq l hm he

/-- The part writes `k` bytes at its offset from its base register, and nothing else. -/
private def writes (p : BitVec 5 → BitVec 5 → Nat → Micro) (k : Nat) : Prop :=
  ∀ t rn off s, ∃ v, (p t rn off).step s =
    putm s (store_nat (s.registers rn + BitVec.ofNat 64 off) k v s.memory)

private theorem writes_x : writes .stx 8 := fun _ _ _ _ => ⟨_, rfl⟩
private theorem writes_q : writes .stq 16 := fun _ _ _ _ => ⟨_, rfl⟩
private theorem writes_d : writes .std 8 := fun _ _ _ _ => ⟨_, rfl⟩

private theorem fine_one {p k} (hp : writes p k) (t rn : BitVec 5) (m : Mode) (o : BitVec 64) :
    (Ins.one true p k t rn m o).fine := by
  intro s
  simp only [Ins.one, List.foldl_cons]
  obtain ⟨v, hv⟩ := hp t rn (m.at o) ((Micro.ev true rn (m.at o) k).step s)
  rw [hv]
  cases m <;> exact ⟨[_], rfl, agrees_outside_write (agrees_outside_refl _ _) _ _ _
    List.mem_cons_self (in_region_prefix _ _ _ (Nat.le_refl _))⟩

private theorem fine_two {p k} (hp : writes p k) (t u rn : BitVec 5) (m : Mode) (o : BitVec 64) :
    (Ins.two true p k t u rn m o).fine := by
  intro s
  simp only [Ins.two, List.foldl_cons]
  obtain ⟨v, hv⟩ := hp t rn (m.at o) ((Micro.ev true rn (m.at o) (2 * k)).step s)
  rw [hv]
  obtain ⟨v', hv'⟩ := hp u rn (m.at o + k) (putm _ _)
  rw [hv', ← add_ofNat_add_ofNat]
  cases m <;> exact ⟨[_], rfl, agrees_outside_write
    (agrees_outside_write (agrees_outside_refl _ _) _ _ _ List.mem_cons_self
      (in_region_prefix _ _ _ (by omega)))
    _ _ _ List.mem_cons_self (in_region_offset _ _ _ _ (by omega))⟩

private theorem fine_classes : ∀ c ∈ classes, ∀ w, always Ins.fine (c.ins w) := by
  simp only [classes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' apply And.intro
  all_goals
    intro w
    first | refine always_some ?_ | refine always_ite (always_some ?_) always_none
    try split
    all_goals first
      | with_reducible exact fine_one writes_x _ _ _ _
      | with_reducible exact fine_one writes_q _ _ _ _
      | with_reducible exact fine_two writes_x _ _ _ _ _
      | with_reducible exact fine_two writes_q _ _ _ _ _
      | with_reducible exact fine_two writes_d _ _ _ _ _
      | exact fine_quiet rfl

private theorem fine_classify {cs : List Class} (h : ∀ c ∈ cs, ∀ w, always Ins.fine (c.ins w))
    (w : BitVec 32) : always Ins.fine (classify cs w) := by
  induction cs with
  | nil => exact always_none
  | cons c cs ih =>
    unfold classify
    rw [cond_eq_ite]
    exact always_ite (h c List.mem_cons_self w) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

private theorem fine_of_decode (w : BitVec 32) : always (fun r => ∀ s u, r s u →
    logged ArmState.memory ArmState.events s u ∨ ∀ v, r s v) (decode w) := by
  have jump {s u : ArmState} {t : BitVec 64} (h : u = jump_to s t) :
      logged ArmState.memory ArmState.events s u := h ▸ logged_of_eq [_] rfl rfl
  unfold decode
  refine always_ite (always_ite always_none (always_some fun _ _ h => .inl (jump h)))
    (always_ite (always_ite always_none (always_some fun _ _ h => .inl (jump h)))
      (always_ite (always_some fun _ _ h => .inl (jump h)) fun r hr s u h => ?_))
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hr
  by_cases hal : n.sp = true → aligned 16 (s.registers 31#5)
  · exact .inl (h hal ▸ fine_classify fine_classes w n hn s)
  · exact .inr fun _ h' => absurd h' hal

theorem arm_logged {t u : ArmState} (h : arm t u) :
    logged ArmState.memory ArmState.events t u ∨ arm t t := by
  obtain ⟨w, r, hw, hd, h⟩ := h
  exact (fine_of_decode w r hd _ _ h).imp id fun all => ⟨w, r, hw, hd, all t⟩

end FrodoAsm.Arm
