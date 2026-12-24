import Refine.FrazilLarge.Proof.Rules.Abstract
/-! # What the steps of a list keep -/
noncomputable section
namespace Refine.FrazilLarge.Holder.Rule
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.list (Signer)
open seed_engine (Abort)
open Common (Bytes)

variable {α β : Type}
theorem bind_ok {x : Try α} {f : α → Try β} {r} (h : (x >>= f).run = some (.ok r)) : ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok r) := by
  rw [ExceptT.run_bind] at h
  rcases e : x.run with _ | a | a <;> rw [e] at h
  · simp at h
  · simp [pure] at h
  · exact ⟨a, rfl, h⟩
theorem need_ok {c : Prop} {e u} (h : (need c e).run = some (.ok u)) : c := by
  by_contra z
  simp [need, ExceptT.run, z] at h
theorem pure_ok {a r : α} (h : (pure a : Try α).run = some (.ok r)) : r = a := by
  simpa [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, eq_comm] using h
theorem mapM_length (f : α → Try β) : ∀ (l : List α) r, (l.mapM f).run = some (.ok r) → r.length = l.length
  | [], r, h => by rw [pure_ok h]; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, -, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [pure_ok h, List.length_cons, List.length_cons, mapM_length f l y hy]

def rowOf (o : Opened) : Row := ⟨o.label, o.signers, o.mu, o.positions.map attemptName, o.positions.map kitName, o.picks ≠ [], o.keys.length⟩
variable {s : Signer} {o : Opened} {b : Bytes} {y : Opened × Bytes}
theorem number_row (h : (o.number s b).run = some (.ok y)) (n : 1 ≤ o.positions.length) :
    o.picks = [] ∧ y.1.picks ≠ [] ∧ rowOf y.1 = { rowOf o with num := y.1.picks ≠ [] } := by
  unfold Opened.number at h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨picks, h2, h⟩ := bind_ok h
  have := mapM_length _ _ _ h2
  rw [pure_ok h]
  exact ⟨(need_ok h1).2, fun e => by have e : picks = [] := e; rw [e, List.length_zipIdx, List.length_nil] at this; omega, rfl⟩
theorem body_row (h : (o.body s).run = some (.ok y)) : rowOf y.1 = { rowOf o with sent := o.keys.length + 1 } := by
  unfold Opened.body at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  rw [pure_ok h]
  split <;> simp [rowOf]
theorem bodies_row {c} (h : (o.bodies s c b).run = some (.ok y)) :
    rowOf y.1 = { rowOf o with sent := o.keys.length + c } ∧ o.keys.length + c ≤ o.positions.length := by
  unfold Opened.bodies at h
  obtain ⟨_, h1, h⟩ := bind_ok h
  refine ⟨?_, (need_ok h1).2⟩
  suffices g : ∀ (l : List ℕ) (a y : Opened × Bytes), (l.foldlM (fun a _ => do let b ← a.1.body s; pure (b.1, a.2 ++ b.2)) a : Try _).run = some (.ok y) →
      rowOf y.1 = { rowOf a.1 with sent := a.1.keys.length + l.length } by simpa [rowOf] using g _ _ _ h
  intro l
  induction l with
  | nil => intro a y h; rw [pure_ok h]; rfl
  | cons i l ih =>
    intro a y h
    rw [List.foldlM_cons] at h
    obtain ⟨x, h1, h⟩ := bind_ok h
    obtain ⟨z, h2, h1⟩ := bind_ok h1
    have e := body_row h2
    have k : z.1.keys.length = a.1.keys.length + 1 := congrArg Row.sent e
    rw [ih _ _ h, pure_ok h1, e, k, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
theorem tested : Tested := by
  intro s o b y p rest n
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ _ _ _ _ => rfl⟩
  · unfold Opened.release at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    refine ⟨(need_ok h1).1, (need_ok h1).2.1, ?_⟩
    split_ifs at h ⊢ <;> obtain ⟨_, h2, -⟩ := bind_ok h <;> exact need_ok h2
  · unfold Opened.next at h
    obtain ⟨_, h1, -⟩ := bind_ok h
    exact (need_ok h1).2
  · obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    rw [pure_ok h]
/-- Release and Next send the next bodies. -/
theorem sends_row (h : (o.release s b).run = some (.ok y) ∨ (o.next s b).run = some (.ok y)) :
    ∃ c, rowOf y.1 = { rowOf o with sent := o.keys.length + c } ∧ o.keys.length + c ≤ o.positions.length := by
  rcases h with h | h
  · unfold Opened.release at h
    obtain ⟨_, -, h⟩ := bind_ok h
    split_ifs at h <;> obtain ⟨_, -, h⟩ := bind_ok h <;> (try dsimp only at h) <;> (have := bodies_row h; exact ⟨_, this⟩)
  · unfold Opened.next at h
    obtain ⟨_, -, h⟩ := bind_ok h
    exact ⟨_, bodies_row h⟩
theorem Inv.sends {C K A a b seen} {o : Opened} (u : o.picks ≠ []) : ∀ c k log, k + c ≤ o.positions.length →
    Inv ⟨C, K, A, a ++ { rowOf o with sent := k } :: b⟩ seen log → Inv ⟨C, K, A, a ++ { rowOf o with sent := k + c } :: b⟩ seen
      (log ++ ((o.positions.zipIdx.take (k + c)).drop k).map fun x => .sent o.label x.2 (attemptName x.1))
  | 0, k, log, _, h => by simpa using h
  | c + 1, k, log, n, h => by
    have lt : k < o.positions.length := by omega
    have := Inv.sends u c (k + 1) _ (by omega) (h.send (r := { rowOf o with sent := k }) u (x := attemptName o.positions[k]) (by simp [rowOf, lt]))
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simpa [Nat.add_assoc, Nat.add_comm 1, rowOf] using this

end Refine.FrazilLarge.Holder.Rule
