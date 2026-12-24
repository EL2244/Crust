import Refine.Nunatak.Statement.Keygen
import Common.LowBits.Proof.Prog
/-! # Programs of the model's party on fixed answers, and the terms that the proofs share -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem answered_bind {Q α β : Type} {R : Q → Type} (A : (x : Q) → R x) (p : Prog Q R (Option α))
    (f : α → Prog Q R (Option β)) :
    answered A (p >>= fun o => o.elim (pure none) f) = (answered A p).bind fun a => answered A (f a) := by
  induction p with
  | ret a => cases a <;> rfl
  | draw l k ih => rfl
  | ask x k ih => exact ih (A x)
variable {H : Hashes} {own : Bytes} {α β : Type}
@[simp] theorem run_pure (a : α) : run H own (pure a) = some a := rfl
@[simp] theorem run_failure : run H own (failure : Program H α) = none := rfl
@[simp] theorem run_bind (p : Program H α) (f : α → Program H β) :
    run H own (p >>= f) = (run H own p).bind fun a => run H own (f a) := by
  refine Eq.trans ?_ (answered_bind (answers H own) p.run fun a => (f a).run)
  unfold run
  congr 1
  show (p.run >>= _) = _
  congr 1
  funext o
  cases o <;> rfl
@[simp] theorem run_map (f : α → β) (p : Program H α) : run H own (f <$> p) = (run H own p).map f := by
  rw [← bind_pure_comp, run_bind]; cases run H own p <;> rfl
@[simp] theorem run_ask (x : Call field (kem H)) : run H own (ask x) = some (oracle H x) := rfl
@[simp] theorem run_kem (x : PCall field (kem H)) : run H own (Nunatak.Engine.Keygen.kem x) = some (answers H own x) := rfl
@[simp] theorem run_need (b : Prop) : run H own (need b) = if b then some () else none := by unfold need; split <;> rfl
theorem run_ite (b : Prop) [Decidable b] (p p' : Program H α) :
    run H own (if b then p else p') = if b then run H own p else run H own p' := by split <;> rfl
@[simp] theorem run_valuesAt (st : State H) (p : Party) : run H own (st.valuesAt p) = some (record H (st.keys p) st.sid) := rfl
@[simp] theorem run_values (st : State H) (K : Piece) :
    run H own (st.values K) = some (record H (st.keys (st.lacker K)) st.sid) := rfl
@[simp] theorem run_body (st : State H) (r : ℕ) (j : Party) : run H own (st.body r j) = st.got r j := by
  unfold PState.body; split <;> simp [*]
theorem run_mapM_nil (f : α → Program H β) : run H own (([] : List α).mapM f) = some [] := rfl
theorem run_mapM_cons (f : α → Program H β) (a : α) (l : List α) : run H own ((a :: l).mapM f) =
    (run H own (f a)).bind fun b => (run H own (l.mapM f)).map (b :: ·) := by
  rw [List.mapM_cons, run_bind]; congr 1; funext b; rw [run_bind]; cases run H own (l.mapM f) <;> rfl
theorem Is.eq {prog : Program H α} {P : α → Prop} {v : α} (h : Is H own prog P) (e : run H own prog = some v) : P v := by
  obtain ⟨w, a, b⟩ := h; rw [Option.mem_def, e] at a; exact Option.some.inj a ▸ b

variable (H)
/-- The party, the run's name and the pair keys, from round 2 on. -/
structure Keyed (x : nunatak.keygen.Keygen) (st : State H) : Prop where
  party : x.party.val = st.me
  sid : bytes x.sid.val = str64 st.sid
  keys : ∀ p : Party, bytes (x.keys.val[p.val]!).val = str32 (st.keys p)
theorem Holds.keyed {x st} (h : Holds H own x st) (s : 3 ≤ st.stage) : Keyed H x st := ⟨h.place.1, (h.keys s).1, (h.keys s).2⟩
/-- A table of n values below q that is the model's sequence f, which is zero after them. -/
def Table (l : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := l.length = n ∧ (∀ y ∈ l, y.val < q) ∧ Check.tab fqReading l = f
/-- The bytes of a proof's statement. -/
def stmtBytes (x : Dealt ⊕ ModPair) : Bytes := x.elim packQ fun d => packQ (pairVals d)
/-- The plain parts of an input, with their lengths. -/
def Parts (st : State H) (parts : Std.Array (alloc.vec.Vec U8) 3#usize) (P : Party → Bytes) : Prop := ∀ i : Party,
  bytes (parts.val[i.val]!).val = P i ∧ (P i).length = if st.stage = 0 then 0 else bodyLength st.roles (st.stage - 1) i st.me
/-- receive keeps the digest at the head of a signer's first body to the other signer, and changes nothing else. -/
def Took (st : State H) (P : Party → Bytes) (x x' : nunatak.keygen.Keygen) : Prop := { x' with held := x.held } = x ∧
  ∀ i : Party, bytes (x'.held.val[i.val]!).val = if i ≠ st.me ∧ i ≠ st.roles 0 ∧ st.role ≠ 0 ∧
    st.stage = (st.roles.symm i).val + 2 then (P i).take 64 else bytes (x.held.val[i.val]!).val
/-- The messages of round r before the link: a broadcast stands in the party's own place. -/
def Outs (st : State H) (r : ℕ) (out : Std.Array (alloc.vec.Vec U8) 3#usize) (box : Outbox field (kem H)) : Prop :=
  box st.me = none ∧ ∀ j : Party, bytes (out.val[j.val]!).val = (if r < 2 then (if j = st.me then box (st.me + 1) else none)
    else box j).elim [] (msgBytes H) ∧ (2 ≤ r → ∀ m ∈ box j, msgBytes H m ≠ [] ∧ (msgBytes H m).length < 2 ^ 16)
/-- The state after the step counter moves on. -/
def After (own : Bytes) (x : nunatak.keygen.Keygen) (st : State H) : Prop :=
  ∀ s : Usize, s.val = x.step.val + 1 → Holds H own { x with step := s } st

end Refine.Nunatak.Keygen
