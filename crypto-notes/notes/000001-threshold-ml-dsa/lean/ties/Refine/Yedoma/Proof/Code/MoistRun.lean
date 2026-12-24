import Refine.Yedoma.Proof.Code.Moist
/-! # The same for a party in a run -/
noncomputable section
namespace Refine.Yedoma.Joined.Dry.InRun
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Classical
open seed_engine (keys.Keys)
open Common (Bytes)
variable {x : Online} {aes : Cipher} {k : keys.Keys} {p : Prop}

theorem ends_cases {α : Type} (a : Online.Move α) :
    (∃ u, a.1 = .ok u ∧ Online.ends a = a) ∨ ∃ e, a.1 = .error e ∧ Online.ends a = (.error e, a.2.stop) := by
  obtain ⟨e | u, y⟩ := a
  exacts [.inr ⟨e, rfl, rfl⟩, .inl ⟨u, rfl, rfl⟩]
abbrev Same (x y : Online) : Prop := Keeps x.toParty y.toParty
/-- What a reply changes, and what a message changes. -/
def Took (x : Online) (a : Online.Move Unit) : Prop := a.2.plan = x.plan ∧ Coins a.2.toParty ∧
  (a.1 = .ok () → a.2.me = x.me ∧ a.2.stage = .Ready ∧ x.stage = .Sent ∧ a.2.done = x.done + 1)
def Gave (x : Online) (a : Online.Move Bytes) : Prop := Same x a.2 ∧ ∀ u, a.1 = .ok u →
  (x.stage = .Ready ∨ x.stage = .Prepared) ∧ x.done ≠ rounds x.plan ∧ a.2.stage = .Sent

theorem fold_moist {t : Tape} (h : DenseTape t) (r i : ℕ) : Moist p (x.fold r t i) fun _ => True := by
  unfold Online.fold
  exact .foldlM trivial fun a c _ _ => .ite (fun _ => .need (.ite (fun _ => .need (.draws (foldAt_some h ..) fun _ => .pure trivial))
    fun _ => .pure trivial)) fun _ => .pure trivial
theorem handIn_moist (m c) : Moist p (x.handIn m c) fun _ => True := by
  have last (m : Mem) : Moist p ((c.folds x.plan).last.elim (pure m) fun a =>
      if (step x.plan a.2.val).round.val = x.done + 1 then do
        Batch.need (c.level = (c.folds x.plan).blocks.val.length)
        pure { m with handed := Function.update m.handed a.2.val (Check.left x.plan m c.claim) }
      else pure m : Halts Mem) fun _ => True := by
    cases (c.folds x.plan).last
    exacts [.pure trivial, .ite (fun _ => .need (.pure trivial)) fun _ => .pure trivial]
  unfold Online.handIn
  exact .need (.ite (fun _ => .need (last _)) fun _ => last _)
theorem judged_same {r b y} (e : x.judged r b = y) (c : Coins x.toParty) : Same x y.2 := by
  subst e
  unfold Online.judged
  split
  · exact ⟨rfl, rfl, rfl, c⟩
  split <;> exact ⟨rfl, rfl, rfl, c⟩
variable (D : Dense) (c : Coins x.toParty)
include c
theorem weigh_moist (a i : ℕ) : Moist p (x.weigh a i) (Same x) := by
  unfold Online.weigh
  split
  · exact .pure ⟨rfl, rfl, rfl, c⟩
  · rename_i t e
    exact .ite (fun _ => .need (.draws (batch_some (c t e) ..) fun _ => .pure ⟨rfl, rfl, rfl, by rintro _ ⟨⟩; exact c t e⟩))
      fun _ => .pure ⟨rfl, rfl, rfl, c⟩
theorem prepare_moist : Moist p x.prepare (Same x) := by
  unfold Online.prepare
  refine (Moist.foldlM (Q := Same x) ⟨rfl, rfl, rfl, c⟩ fun y a _ hy => .foldlM hy fun z i _ hz =>
    (weigh_moist hz.2.2.2 a i).mono fun _ => hz.trans).bind fun y hy => ?_
  exact (Moist.foldlM (Q := fun _ => True) trivial fun m a _ _ => handIn_moist m a).bind fun _ _ => .pure hy
theorem ready_moist : Moist p x.ready fun a => Same x a.2 ∧ (a.1 = .ok () → x.stage = .Ready) := by
  unfold Online.ready
  exact .ite (fun _ => .pure ⟨⟨rfl, rfl, rfl, c⟩, nofun⟩) fun s => .ite (fun _ => .pure ⟨⟨rfl, rfl, rfl, c⟩, nofun⟩) fun _ =>
    (prepare_moist (x := { x with toParty := x.form }) c).bind fun _ h => .pure ⟨h, fun _ => not_not.1 s⟩
include D
theorem tail_moist (hp : Plain x.plan) : Moist p (x.tail aes k) fun a => Same x a.2 := by
  unfold Online.tail
  cases e : verdictIn x.plan (x.done + 1) with
  | none => exact .pure ⟨rfl, rfl, rfl, c⟩
  | some a =>
    have ok : ∀ r ∈ (checkOf x.plan a).folds.val.map (·.ring), RingOk r := fun r hr =>
      (hp.ringsIn_check (r := x.done + 1) (by rwa [ringsIn, e])).ok
    dsimp only [Option.elim]
    unfold Online.judge
    exact .need (.draws (mapM_some _ _ fun _ => by rw [Option.isSome_map]; exact covered_some D k ok ..) fun _ =>
      .draws (by rw [Option.isSome_map]; exact covered_some D k ok ..) fun _ => .pure ⟨rfl, rfl, rfl, c⟩)
theorem take_moist (b) : Moist p (x.take k b) (Took x) := by
  unfold Online.take
  refine .map (R := fun a : Online.Move Unit => a.2.plan = x.plan ∧ Coins a.2.toParty ∧ (a.1 = .ok () → a.2.me = x.me ∧
    x.stage = .Sent ∧ a.2.done = x.done + 1)) ?_ fun a h => ?_
  swap
  · rcases ends_cases (a.1, { a.2 with stage := .Ready }) with ⟨u, e, e'⟩ | ⟨u, -, e'⟩ <;> rw [e']
    exacts [⟨h.1, h.2.1, fun _ => ⟨(h.2.2 e).1, rfl, (h.2.2 e).2⟩⟩, ⟨h.1, h.2.1, nofun⟩]
  refine .ite (fun s => ?_) fun _ => .pure ⟨rfl, c, nofun⟩
  unfold Online.takenTagged
  split
  · exact .pure ⟨rfl, c, nofun⟩
  unfold Online.taken
  refine .ite (fun _ => .pure ⟨rfl, c, nofun⟩) fun _ => .ite (fun _ => .pure ⟨rfl, c, nofun⟩) fun _ => ?_
  dsimp only
  generalize hy : Online.judged _ _ _ = y
  have h := judged_same hy c
  exact .ite (fun n => .pure ⟨h.1, h.2.2.2, fun e => absurd e n⟩) fun _ => (fold_moist (D [] _ _).2 ..).bind fun _ _ =>
    .pure ⟨h.1, by rintro _ ⟨⟩; exact (D [] _ _).2, fun _ => ⟨h.2.1, s.2, h.2.2.1⟩⟩
theorem send_moist (hp : Plain x.plan) (d : x.done ≤ rounds x.plan) : Moist p (x.send aes k) (Gave x) := by
  unfold Online.send
  refine .map (R := Gave x) ?_ fun a h => ?_
  swap
  · rcases ends_cases a with ⟨u, e, e'⟩ | ⟨u, -, e'⟩ <;> rw [e']
    exacts [h, ⟨h.1, nofun⟩]
  unfold Online.message
  refine .ite (fun _ => .pure ⟨⟨rfl, rfl, rfl, c⟩, nofun⟩) fun n => Moist.bind (R := fun a : Online.Move Unit => Same x a.2 ∧
    (a.1 = .ok () → x.stage = .Ready ∨ x.stage = .Prepared)) (.ite (fun s => .pure ⟨⟨rfl, rfl, rfl, c⟩, fun _ => .inr s⟩)
      fun _ => (ready_moist c).mono fun _ h => ⟨h.1, fun e => .inl (h.2 e)⟩) ?_
  rintro ⟨e | u, y⟩ ⟨h, s⟩
  · exact .pure ⟨h, nofun⟩
  have ne : x.done ≠ rounds x.plan := fun e => n (.inr e)
  have hy : Plain y.plan := h.1 ▸ hp
  dsimp only
  unfold Online.round
  refine (round_moist D h.2.2.2 hy (by rw [h.1, h.2.2.1]; omega)).bind ?_
  rintro ⟨e | out, z⟩ q
  · exact .pure ⟨h, nofun⟩
  exact (tail_moist (x := { y with toParty := z }) D q.2.2.2 (q.1 ▸ hy)).bind fun b hb =>
    .pure ⟨((h.trans q).trans hb).trans (seal_keeps hb.2.2.2 _), fun _ _ => ⟨s rfl, ne, rfl⟩⟩

omit D c
theorem masks_same (a : ℕ) : ∃ m, (x.masks aes k a).2 = { x with mem := m } := by
  unfold Online.masks
  dsimp only
  split <;> exact ⟨_, rfl⟩
/-- What the start and growth give. -/
theorem started {id names P} (e : Online.start aes k id names P = .ok x) :
    x.plan = P ∧ x.me = k.me.val ∧ x.stage = .Ready ∧ x.done = 0 ∧ x.coins = none := by
  unfold Online.start at e
  split at e
  swap
  · cases e
  dsimp only at e
  generalize hy : Online.masks _ _ _ _ = y at e
  obtain ⟨m, em⟩ := hy ▸ masks_same (aes := aes) (k := k) 0
  obtain ⟨_ | u, y⟩ := y <;> cases e
  dsimp only at em
  rw [em]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem grown (P) : (x.grow aes k P).2.coins = x.coins ∧ ((x.grow aes k P).1 = .ok () → x.stage = .Ready ∧ Extends P x.plan x.done ∧
    (x.grow aes k P).2.plan = P ∧ (x.grow aes k P).2.me = x.me ∧ (x.grow aes k P).2.done = x.done ∧ (x.grow aes k P).2.stage = .Ready) := by
  unfold Online.grow
  split
  swap
  · exact ⟨rfl, nofun⟩
  rename_i s
  obtain ⟨m, em⟩ := masks_same (x := x.room P) (aes := aes) (k := k) x.plan.regions.val.length
  rcases ends_cases ((x.room P).masks aes k x.plan.regions.val.length) with ⟨u, -, e⟩ | ⟨u, -, e⟩ <;> rw [e, em]
  exacts [⟨rfl, fun _ => ⟨s.1, s.2.2, rfl, rfl, rfl, s.1⟩⟩, ⟨rfl, nofun⟩]

end Refine.Yedoma.Joined.Dry.InRun
