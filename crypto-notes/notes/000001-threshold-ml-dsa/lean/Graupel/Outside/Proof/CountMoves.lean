import Graupel.Outside.Proof.CountBase
import Graupel.Outside.Proof.Cases
/-! What one step spends on tests, against the weight of its run -/
noncomputable section
namespace Graupel.Outside.Counts
open Classical Finset Function Common Common.Threshold Common.Hop Form
variable {Λ : Form}

/-- The strings that a run may still test. -/
def weight : Run Λ.E → ℕ
  | .coinCommitted t .. | .coinOpened t .. => t.extra + 1
  | .opened _ _ _ _ _ kept => 2 * #{a | (kept a).isSome}
  | .told _ _ _ live => #{a | (live a).isSome}
  | _ => 0
def Gone (a : Attempt) : Batch Λ.E → Prop
  | .committed .. => False
  | .ready _ _ _ kept => kept a = none
  | .dropped => True
/-- The party will not open this attempt again. -/
def Used (s : Graupel.State Λ.E) (y : Digest × Attempt) : Prop := ∃ b, s.batch y.1 = some b ∧ Gone y.2 b
def gain : Input → ℕ | .start t => t.extra + 1 | _ => 0
/-- A step of run r on the input x that tests at most c strings. -/
def Moves (s : Graupel.State Λ.E) (r : ℕ) (x : Input) (c : ℕ) (s' : Graupel.State Λ.E) : Prop :=
  (∀ r' ≠ r, s'.run r' = s.run r') ∧ (∀ y, Used s y → Used s' y) ∧ ∃ V : Finset (Digest × Attempt),
    (∀ y ∈ V, ¬ Used s y ∧ Used s' y ∧ ∃ S I msg, x = .sign S y.1 I msg ∧ y.2 ∈ I) ∧
    weight (s'.run r) + c ≤ weight (s.run r) + gain x + 2 * #V
variable {s : Graupel.State Λ.E} {r c : ℕ} {x : Input}
theorem moves_same : Moves s r x 0 s := ⟨fun _ _ => rfl, fun _ u => u, ∅, by simp, by omega⟩
theorem moves_put {y : Run Λ.E} (h : weight y + c ≤ weight (s.run r) + gain x) : Moves s r x c (s.put r y) :=
  ⟨fun _ ne => update_of_ne ne .., fun _ u => u, ∅, by simp, by simpa [State.put] using h⟩
theorem moves_store {y : Run Λ.E} {rid b} (h : weight y + c ≤ weight (s.run r) + gain x)
    (h' : ∀ a, Used s (rid, a) → Gone a b) : Moves s r x c ((s.put r y).store rid b) := by
  refine ⟨fun _ ne => update_of_ne ne .., fun z u => ?_, ∅, by simp, by simpa [State.put, State.store] using h⟩
  by_cases e : z.1 = rid
  · exact ⟨b, e ▸ update_self .., h' z.2 (e ▸ u)⟩
  · exact u.imp fun b' v => ⟨(update_of_ne e ..).trans v.1, v.2⟩
theorem moves_drop {rid} (h : c ≤ weight (s.run r)) : Moves s r x c ((s.put r .idle).store rid .dropped) :=
  moves_store (show 0 + c ≤ _ by omega) fun _ _ => trivial
theorem live_le {β : Type} (kept : ByAttempt β) (c) : #{a | (liveOf kept c a).isSome} ≤ #{a | (kept a).isSome} :=
  card_le_card fun a m => by
    have := (mem_filter.1 m).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    cases e : kept a <;> simp_all [liveOf]
theorem now_le {β : Type} (live : ByAttempt β) (v') : #{a | (nowOf live v' a).isSome} ≤ #{a | (live a).isSome} :=
  card_le_card fun a m => by
    have := (mem_filter.1 m).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    cases e : live a <;> simp_all [nowOf]
theorem base_moves : Leaves (fun z => Moves s r x 0 z.2) (Graupel.step s r x) := by
  by_cases f : Fits (s.run r) x
  swap
  · rw [at_other f]; exact moves_same
  rcases e : s.run r with _ | _ | _ | ⟨rid⟩ | _ | _ <;> rw [e] at f <;> cases x <;> try exact f.elim
  · rw [at_start e]
    split_ifs
    · exact leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => moves_put (by simp [weight, gain])
    · exact moves_same
  · rename_i S rid I msg
    by_cases h : ∃ t view b kept, s.batch rid = some (.ready t view b kept)
    swap
    · rw [at_sign' e fun t view b kept u => h ⟨t, view, b, kept, u⟩]; exact moves_same
    obtain ⟨t, view, b, kept, h⟩ := h
    rw [at_sign e h]
    split_ifs with ok
    swap
    · exact moves_same
    refine leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => ⟨fun _ ne => update_of_ne ne .., fun z u => ?_,
      I.image (rid, ·), fun z m => ?_, ?_⟩
    · by_cases q : z.1 = rid
      · obtain ⟨b', u, v⟩ := u
        rw [q, h] at u; cases u
        refine ⟨_, (congrArg _ q).trans (update_self ..), ?_⟩
        simp only [Gone] at v ⊢; simp [v]
      · exact u.imp fun b' v => ⟨(update_of_ne q ..).trans v.1, v.2⟩
    · obtain ⟨a, m', rfl⟩ := mem_image.1 m
      refine ⟨fun ⟨b', u, v⟩ => ?_, ⟨_, update_self .., if_pos m'⟩, S, I, msg, rfl, m'⟩
      rw [h] at u; cases u
      have := ok.2.2 a m'
      simp only [Gone] at v; simp [v] at this
    · rw [card_image_of_injective _ (Prod.mk_right_injective rid)]
      have : #{a | (if a ∈ I then kept a else none).isSome} ≤ #I := card_le_card fun a m => by
        by_contra n; simp [n] at m
      simp only [State.put, State.store, update_self, weight]; omega
  · rw [at_list e]
    show Moves _ _ _ _ _
    split_ifs <;> exact moves_put (by simp [weight, e])
  · rw [at_coin e]
    split_ifs
    · refine leaves_skip fun | none => moves_put (by simp [weight]) | some _ => ?_
      refine leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun rid => ?_
      split_ifs with ok
      · exact leaves_skip fun _ => moves_store (by simp [weight]) fun _ ⟨_, u, _⟩ => by rw [ok.2] at u; cases u
      · exact moves_put (by simp [weight])
    · exact moves_put (by simp [weight])
  · by_cases h : ∃ t kept, s.batch rid = some (.committed t kept)
    swap
    · rw [at_bodies' e fun t kept u => h ⟨t, kept, u⟩]; exact moves_same
    obtain ⟨t, kept, h⟩ := h
    rw [at_bodies e h]
    split_ifs
    · exact leaves_map _ fun _ => moves_store (by simp [weight]) fun _ ⟨_, u, v⟩ => by rw [h] at u; cases u; exact v.elim
    · exact moves_drop (Nat.zero_le _)
  · rename_i kept _
    rw [at_open e]
    split_ifs
    · refine leaves_skip fun c => ?_
      split_ifs
      · exact moves_drop (Nat.zero_le _)
      · refine leaves_skip fun _ => leaves_map _ fun _ => moves_put ?_
        have := live_le kept c
        simp only [weight, e]; omega
    · exact moves_drop (Nat.zero_le _)
    · exact moves_same
  · rw [at_tell e]
    split_ifs
    · exact leaves_skip fun _ => leaves_map _ fun _ => moves_put (by simp [weight])
    · exact moves_drop (Nat.zero_le _)
    · exact moves_same
variable {u : Λ.State} {y : Λ.Added}
/-- The step tests at most c strings, and moves the state by that count. -/
def Pays (u : Λ.State) (r : ℕ) (x : Input) (p : Λ.Code (Output × Λ.State)) : Prop :=
  ∃ c, Law.Calls tests p (c * #Λ.lists.members) ∧ c ≤ weight (u.base.run r) ∧ Leaves (fun z => Moves u.base r x c z.2.base) p
theorem asBase_pays : Pays u r x (asBase u r x) :=
  ⟨0, calls_map _ (up_tests ..), Nat.zero_le _, leaves_map' (leaves_via _ base_moves)⟩
theorem step_pays : Pays u r x (Form.step u r x y) := by
  by_cases f : Departs Λ (u.base.run r) x
  swap
  · rw [light_other f]; exact asBase_pays
  rcases e : u.base.run r with _ | _ | ⟨t, _⟩ | _ | ⟨t, rid, view, μ, b, kept⟩ | ⟨t, rid, view, live⟩ <;> rw [e] at f <;> cases x <;>
    try exact f.elim
  · have stop {x} : Moves u.base r x (t.extra + 1) (u.base.put r .idle) := moves_put (by simp [weight, e])
    rw [light_coin e]
    refine ⟨t.extra + 1, calls_ite trivial (calls_le (up_tests _ 0) (fun | none => trivial | some _ => ?_) (Nat.zero_add _).le),
      by simp [weight, e], ?_⟩
    · exact calls_le (up_tests _ 0) (fun _ => calls_add (m := 0) (blocksPass_tests ..) fun _ => calls_ite trivial
        (calls_add (m := 0) (up_tests _ 0) fun _ => calls_ite trivial (calls_add (m := 0) (up_tests _ 0) fun _ => trivial))) (by simp)
    · split_ifs
      swap
      · exact stop
      refine leaves_skip fun | none => stop | some _ => leaves_skip fun _ => leaves_skip fun _ => ?_
      split_ifs
      swap
      · exact stop
      refine leaves_skip fun _ => ?_
      split_ifs with ok
      · exact leaves_skip fun _ => moves_store (by simp [weight, e]) fun _ ⟨_, v, _⟩ => by rw [ok.2] at v; cases v
      · exact stop
  · rw [light_open e f]
    split_ifs
    rotate_left
    · exact ⟨0, trivial, Nat.zero_le _, moves_drop (Nat.zero_le _)⟩
    · exact ⟨0, trivial, Nat.zero_le _, moves_same⟩
    have le : #{a | (kept a).isSome} ≤ weight (u.base.run r) := by simp only [weight, e]; omega
    refine ⟨#{a | (kept a).isSome}, calls_le (up_tests _ 0) (fun c => calls_ite trivial (calls_add (m := 0)
      (Law.calls_mono (ctsPass_tests ..) (Nat.mul_le_mul_right _ (by simpa using live_le kept c))) fun _ => calls_ite trivial
        (calls_add (m := 0) (up_tests _ 0) fun _ => calls_add (m := 0) (up_tests _ 0) fun _ => trivial))) (by simp), le,
      leaves_skip fun c => ?_⟩
    split_ifs
    · exact moves_drop le
    refine leaves_skip fun _ => ?_
    split_ifs
    · refine leaves_skip fun _ => leaves_skip fun _ => moves_put ?_
      have := live_le kept c
      simp only [weight, e]; omega
    · exact moves_drop le
  · rename_i v'
    rw [light_tell e f]
    split_ifs
    rotate_left
    · exact ⟨0, trivial, Nat.zero_le _, moves_drop (Nat.zero_le _)⟩
    · exact ⟨0, trivial, Nat.zero_le _, moves_same⟩
    have le : #{a | (live a).isSome} ≤ weight (u.base.run r) := by simp only [weight, e]; omega
    refine ⟨#{a | (live a).isSome}, calls_add (m := 0)
      (Law.calls_mono (ctsPass_tests ..) (Nat.mul_le_mul_right _ (by simpa using now_le live v'))) fun _ => calls_ite trivial
        (calls_add (m := 0) (up_tests _ 0) fun _ => calls_add (m := 0) (up_tests _ 0) fun _ => trivial), le,
      leaves_skip fun _ => ?_⟩
    split_ifs
    · exact leaves_skip fun _ => leaves_skip fun _ => moves_put (by simp only [weight, e]; omega)
    · exact moves_drop le
end Graupel.Outside.Counts
