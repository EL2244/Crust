import Ml87.Glaze.Centred.Game.Proof.Honest.Marked
import Ml87.Glaze.Centred.Game.Proof.Argument.Sides
import Common.Threshold.Proof.Serve
-- A copy of `Glaze.Centred.Game.Proof.Honest.Stuck` at the constants of ML-DSA-87.
/-! # The honest run over the argument: the work rarely runs out -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {Q α β σ : Type} {R : Q → Type}

/-! ## Where the argument reads the bits of the work -/
/-- Pool, party and number of the attempt. -/
abbrev mark (t : Game.Start Γ) : Name Γ := (t.1.1, t.1.2.1, t.2.1.1)
/-- A call that reads bits of the work does so for a mark in `N`. -/
def Reading (N : Name Γ → Prop) : Ora₃ Γ → Prop | .finish t .. => N (mark t) | _ => True
variable {N : Name Γ → Prop}
theorem only_map {P : Q → Prop} {p : Prog Q R α} {f : α → β} (h : Only P p) : Only P (f <$> p) := only_bind h fun _ => trivial
theorem only_every {P : Q → Prop} {n} {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_call {P : Q → Prop} {x : Q} (h : P x) : Only P (call (R := R) x) := ⟨h, fun _ => trivial⟩
theorem only_grow {P : Q → Prop} {δ : Type} {node : δ → δ → Prog Q R δ} (h : ∀ l r, Only P (node l r)) (d x) : Only P (HashTree.grow node d x) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih => exact only_bind (ih _) fun _ => only_bind (ih _) fun _ => only_bind (h ..) fun _ => trivial
theorem only_climb {P : Q → Prop} {δ : Type} {node : δ → δ → Prog Q R δ} (h : ∀ l r, Only P (node l r)) (d p x s) :
    Only P (HashTree.climb node d p x s) := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    cases s with
    | nil => trivial
    | cons y s => exact only_bind (ih ..) fun | none => trivial | some _ => only_map (by split_ifs <;> exact h ..)
theorem only_elim {P : Q → Prop} {o : Option α} {a : Prog Q R β} {f : α → Prog Q R β} (h : Only P a) (h' : ∀ x, Only P (f x)) :
    Only P (o.elim a f) := by cases o; exacts [h, h' _]
theorem only_pure {P : Q → Prop} {a : α} : Only P (pure a : Prog Q R α) := trivial
theorem only_sample {P : Q → Prop} {p : PMF α} : Only P (sample p : Prog Q R α) := fun _ _ => trivial
theorem only_ora {z : Ora₃ Γ} (h : Reading N z) : Only (Reading N) (ora₃ z) := only_call h
theorem named_commit (id i B e) : Only (Reading N) (commitPool (Γ := Γ) id i B e) := by
  unfold commitPool Sealed.commit front
  repeat' with_reducible first
    | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_grow (fun _ _ => ?_) _ _
    | refine only_climb (fun _ _ => ?_) _ _ _ _ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_ora ?_
  all_goals trivial
theorem named_check (o : Opening) (r : Root Γ) (B s) (h : N (r.1, r.2.1, s.1)) : Only (Reading N) (o.check r B s) := by
  unfold Opening.check Proof.check
  dsimp only
  repeat' with_reducible first
    | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_grow (fun _ _ => ?_) _ _
    | refine only_climb (fun _ _ => ?_) _ _ _ _ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_ora ?_
  any_goals trivial
  split_ifs; swap; · trivial
  cases o.proof.shown _; · trivial
  exact only_bind (only_call trivial) fun _ => only_climb (fun l r => only_ora (z := .node l r) trivial) _ _ _ _
theorem named_work (t : Game.Start Γ) (h : N (mark t)) (q v k n) : Only (Reading N) (work t q v k n) := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih => exact ⟨h, fun w => by change Only _ (ite ..); split_ifs; exacts [trivial, ih _]⟩
theorem named_prove (m : Made) (id i) (s : FullClaim Γ) (r) (h : N (id, i, s.n)) : Only (Reading N) (m.prove id i s r) := by
  unfold Made.prove
  dsimp only
  split_ifs
  · cases m.block _ with
    | none => trivial
    | some z =>
      refine only_bind (only_bind (only_ora trivial) fun _ => only_bind (only_ora trivial) fun _ => only_bind only_sample fun _ =>
        only_bind (named_work _ ?_ _ _ _ _) fun _ => only_pure) fun _ => only_pure
      exact h
  · trivial
theorem ro_other {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {y z : Z} {T r} (hr : r ∈ (ro ν y T).support) (ne : z ≠ y) : r.2 z = T z := by
  cases c : T y with
  | some a => rw [ro_some ν c] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | none => rw [ro_none ν c] at hr; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact update_of_ne ne ..
theorem work_mostly (t : Game.Start Γ) (q v n) {T : Table₃ Γ} (h : ∀ k, T (.finish t q v k) = none) :
    Mostly (fun y => y.1.2 ≠ ∅) tiny (lawWith (ro Ora₃.law) (work t q v (2 ^ 20) n) T) := by
  have := Argument.work_fails t q v (2 ^ 20) n T fun k _ => h k
  rw [lazy_eq_lawWith, mean_map] at this
  simp only [Mostly, tiny, ne_eq, not_not]; exact this
theorem prove_shows (m : Made) (id i) (s : FullClaim Γ) (r) {T : Table₃ Γ}
    (fresh : ∀ t q v n, mark t = (id, i, s.n) → T (.finish t q v n) = none) :
    Mostly (fun o => ∀ o' ∈ o, ¬ Bare o') tiny (lazy Ora₃.law (m.prove id i s r) T) := by
  have no : Mostly (fun o : Option Opening => ∀ o' ∈ o, ¬ Bare o') tiny (.pure none) :=
    (Mostly.of_all fun o ho => by cases (PMF.mem_support_pure_iff ..).1 ho; simp).mono (fun _ _ => _root_.id) zero_le
  unfold Made.prove
  dsimp only
  split_ifs
  swap; · exact no
  cases m.block _ with
  | none => exact no
  | some z =>
    have keep (y : Ora₃ Γ) (hy : Reading (fun _ => False) y) (T : Table₃ Γ) (h : ∀ t q v n, mark t = (id, i, s.n) → T (.finish t q v n) = none) :
        ∀ r ∈ (ro Ora₃.law y T).support, ∀ t q v n, mark t = (id, i, s.n) → r.2 (.finish t q v n) = none := fun r hr t q v n e =>
      (ro_other hr fun j => by subst j; exact hy).trans (h t q v n e)
    simp only [Option.elim_some, Sealed.prove, LawfulMonad.bind_assoc, lazy_eq_lawWith]
    refine Mostly.map ?_
    erw [lawWith_call_seq]
    refine Mostly.seq fun γ hγ => ?_
    erw [lawWith_call_seq]
    refine Mostly.seq fun e he => ?_
    erw [lawWith_sample_seq]
    refine Mostly.seq fun n _ => ?_
    erw [lawWith_seq]
    rw [← add_zero tiny]
    refine Mostly.bind (work_mostly _ _ _ _ fun k => keep (.points ..) trivial _ (keep (.mix _) trivial _ fresh γ hγ) e he _ _ _ k rfl)
      fun y _ hy => Mostly.of_all fun r hr => ?_
    cases (PMF.mem_support_pure_iff ..).1 hr
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hy
    rintro _ ⟨⟩ blank
    simpa [hp] using blank p

/-! ## The calls of a step other than Prove -/
section Steps
variable (ok : ℕ → Prop)
def Op.Spares : Op Γ → Prop | .prove .. => False | .check _ y => ok y.1 | _ => True
def Spares : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inr (.prove ..) => False | .inr (.check _ y) => ok y.1 | _ => True
def Spares₂ : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop | .inr (.prove ..) => False | .inr (.verify _ c) => ok c.n | _ => True
def Checks (l : Ledger Γ) (id : B32) (b : ℕ) : Prop := ∀ p, l.pools id = some p → ∀ ct n c os, p.stage b = .proved ct n c os → ok (p.order.number b n)
def In.Spares (l : Ledger Γ) : Command (types Γ) ⊕ In Γ → Prop | .inr (.prove ..) => False | .inr (.answer id b) => Checks ok l id b | _ => True
def In₂.Spares (l : Ledger Γ) : Command (types Γ) ⊕ In₂ Γ → Prop
  | .inr (.prove ..) => False | .inr (.answer id b _) => Checks ok l id b | _ => True
variable {ok}
theorem spares_control (k i run) {x} {l : Ledger Γ} (h : In.Spares ok l x) : Only (Op.Spares ok) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> exact trivial
  cases x <;> (try exact h.elim) <;> simp only [control, forMembers, steer, challenges, digest] <;>
    repeat' with_reducible first
      | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | split
  all_goals first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨h _ (by assumption) _ _ _ _ (by assumption), fun _ => trivial⟩ | exact only_elim trivial fun _ => ⟨trivial, fun _ => trivial⟩
theorem spares_operate (k i) {x} (h : Op.Spares ok x) (v : Vault Γ) : Only (Spares ok) (operate k i x v) := by
  cases x <;> (try exact h.elim) <;> simp only [operate, masks, forMembers] <;>
    repeat' with_reducible first
      | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | split
  all_goals first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨h, fun _ => trivial⟩
theorem spares_adapt (i pair sent) {x} (h : Spares ok x) (s : Rounds Γ) : Only (Spares₂ ok) (adapt i pair sent x s) := by
  rcases x with (_ | _) | x
  iterate 2 exact only_map (only_call trivial)
  cases x with
  | join id S B =>
    refine only_bind (only_call trivial) fun | none => trivial | some u => only_bind (only_every fun _ => only_every fun _ => ?_) fun _ => trivial
    split_ifs; exacts [only_call trivial, trivial]
  | prove => exact h.elim
  | check id y =>
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [adapt, Ask.pool]
    cases s id; · trivial
    dsimp only
    cases sent l; · trivial
    exact ⟨trivial, fun _ => ⟨h, fun _ => trivial⟩⟩
  | enter id e =>
    simp only [adapt, Ask.pool]
    cases s id; · trivial
    exact ⟨trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  | twist id n =>
    simp only [adapt, Ask.pool]
    cases s id; · trivial
    exact only_map (only_call trivial)
  | toss id | tag id | share id n => simp only [adapt, Ask.pool]; cases s id <;> trivial
theorem spares_inner (i run sent) {x} {s : State₂ Γ} (h : In.Spares ok s.1.2.1 x) : Only (Spares₂ ok) (inner i run sent x s) :=
  only_map (only_serve (only_map (only_serve (spares_control _ _ _ h) (fun _ v h => spares_operate _ _ h v) _))
    (fun _ s h => spares_adapt _ _ _ h s) _)
theorem spares_next (tr pair i) (p : Round Γ) (x) : Only (Spares₂ ok) (p.next tr pair i x) := by
  cases x <;> simp only [Round.next, forMembers] <;>
    repeat' with_reducible first
      | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | split
  all_goals exact ⟨trivial, fun _ => trivial⟩
theorem spares_step (i run) {x} {s : State₂ Γ} (h : In₂.Spares ok s.1.2.1 x) : Only (Spares₂ ok) (step₂ i run x s) := by
  let P : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → Prop := fun | .inl y => Spares₂ ok y | .inr y => In.Spares ok y.2.2.1.2.1 y.2.1
  refine only_via (P := P) ?_ fun | .inl y, h => only_call h | .inr y, h => spares_inner _ _ _ h
  have pool (id : B32) (x : In₂ Γ) : Only P (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    refine only_via (P := Spares₂ ok) ?_ fun y h => only_call h
    cases s.2 id
    exacts [trivial, only_bind (only_map (only_call trivial)) fun _ => only_map (spares_next ..)]
  rcases x with _ | x
  · exact only_map (only_call trivial)
  cases x <;> first | exact h.elim | exact only_map (only_call trivial) | exact only_map (only_call h) | exact pool .. |
    exact only_bind (pool ..) fun _ => only_map (only_call trivial)
end Steps

/-! ## The pools stay tidy -/
section Tidy
open Threshold.Witness (leaves_map leaves_bind leaves_mono leaves_all)
variable {Q' : Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} {K : ℕ} {l : Ledger Γ}
theorem leaves_served (h : Leaves P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r.1 (h r.1) r.2)
theorem leaves_via (h : Leaves P p) (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r (h r))
theorem Tidy.put (t : Tidy K l) {id p} (h : p.order.K = K ∧ ∀ b ct n c os, p.stage b = .proved ct n c os → n < K) :
    Tidy K { l with pools := update l.pools id (some p) } := fun j q e => by
  by_cases c : j = id
  · subst c; cases (update_self ..).symm.trans e; exact h
  · exact t j q ((update_of_ne c ..).symm.trans e)
theorem Tidy.staged (t : Tidy K l) {id p b a} (e : l.pools id = some p) (h : ∀ ct n c os, a = .proved ct n c os → n < K) : Tidy K (l.staged id p b a) :=
  t.put ⟨(t _ _ e).1, fun j ct n c os m => by
    dsimp only at m
    by_cases i : j = b
    · subst i; exact h _ _ _ _ (by rwa [update_self] at m)
    · exact (t _ _ e).2 j _ _ _ _ (by rwa [update_of_ne i] at m)⟩
theorem Tidy.tagged (t : Tidy K l) {id p a} (e : l.pools id = some p) : Tidy K { l with pools := update l.pools id (some { p with tag := a }) } :=
  t.put (t id p e)
def In.Sized (K : ℕ) : Command (types Γ) ⊕ In Γ → Prop | .inr (.join _ _ B) => B.K = K | .inr (.prove _ _ k _) => k < K | _ => True
def In₂.Sized (K : ℕ) : Command (types Γ) ⊕ In₂ Γ → Prop | .inr (.pool1 _ _ B) => B.K = K | .inr (.prove _ _ k _) => k < K | _ => True
theorem tidy_control (k i run) {x} (h : In.Sized K x) (t : Tidy K l) : Leaves (Tidy K ·.2) (control k i run x l) := by
  rcases x with x | x <;> cases x <;> simp only [control] <;>
    repeat' first
      | exact t | exact t.staged (by assumption) fun _ _ _ _ e => by cases e <;> exact h
      | exact t.put ⟨h, fun _ _ _ _ _ e => by cases e⟩ | exact t.tagged (by assumption) | split | refine leaves_bind _ _ (leaves_all _ fun _ => ?_)
theorem tidy_inner (i run sent) {x} (h : In.Sized K x) {s : State₂ Γ} (t : Tidy K s.1.2.1) : Leaves (Tidy K ·.2.1.2.1) (inner i run sent x s) :=
  leaves_map _ _ (leaves_served (P := fun r : (Said Γ × List (Note (types Γ))) × State Γ => Tidy K r.2.2.1)
    (leaves_map _ _ (leaves_served (tidy_control _ i run h t) _ _)) _ _)
theorem tidy_step (i run) {x} (h : In₂.Sized K x) {s : State₂ Γ} (t : Tidy K s.1.2.1) : Leaves (Tidy K ·.2.1.2.1) (step₂ i run x s) := by
  have pool (id : B32) (x : In₂ Γ) : Leaves (Tidy K ·.2.1.2.1) ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    cases s.2 id
    · exact t
    · exact fun _ => leaves_map _ _ (leaves_all _ fun r => by cases r <;> exact t)
  rcases x with _ | x
  · simp only [step₂, outer, via_map, via_call]; exact leaves_map _ _ (tidy_inner _ _ _ (by trivial) t)
  cases x <;> simp only [step₂, outer, via_map, via_call, via_bind]
  case pool7 => exact leaves_bind _ _ (leaves_mono _ (leaves_via (leaves_via (pool ..) _) _) fun r e => leaves_map _ _ (tidy_inner _ _ _ (by trivial) e))
  all_goals first | exact leaves_map _ _ (tidy_inner _ _ _ (by exact h) t) | exact leaves_via (leaves_via (pool ..) _) _
theorem tidy_step₃ (i) {x} (h : In₂.Sized K x) (m : Openings Γ) {s : (scheme₃ Γ).State} (t : Tidy K s.1.1.2.1) :
    Leaves (Tidy K ·.2.1.1.2.1) ((scheme₃ Γ).step i 0 (x.map id (·, m)) () s) := by
  dsimp only
  split_ifs
  · exact t
  · rw [show (x.map id (·, m)).map id (·.1) = x by cases x <;> rfl]; exact leaves_map _ _ (leaves_served (tidy_step i 0 h t) _ _)
end Tidy

/-! ## One step on random oracles -/
abbrev Points (Γ : Setting) := (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Option (Hashes₃ Γ y)
/-- No bits of work were read for the names in `N`. -/
def Fresh (N : Name Γ → Prop) (T : Points Γ) : Prop := ∀ t q v n, N (mark t) → T (.inr (.inr (.finish t q v n))) = none
variable (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (os : Openings Γ)
abbrev below := under (ro laws₃) ((scheme₃ Γ).link bad i)
abbrev above := under (below bad i) (argue i os)
def Off (N : Name Γ → Prop) : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ → Prop
  | .inl (.inr (.inr z)) => Reading (¬ N ·) z | _ => True
theorem below_ora (y u) : below bad i (.inl y) u = (ro laws₃ y u.2).map fun r => (r.1, u.1, r.2) := by
  simp only [under, Scheme.link, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem below_fresh (y u) (h : Off N y) (f : Fresh N u.2) : ∀ r ∈ (below bad i y u).support, Fresh N r.2.2 := fun r hr t q v n m => by
  cases y with
  | inl y =>
    rw [below_ora] at hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (ro_other ha fun j => by subst j; exact h m).trans (f t q v n m)
  | inr y =>
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    change a ∈ (lawWith _ (sample _) _).support at ha
    rw [lawWith_sample] at ha
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact f t q v n m
theorem off_proving {p : Code₃ Γ α} (h : Only (Reading (¬ N ·)) p) : Only (Off N) (proving p) := only_via h fun _ h => only_call h
theorem above_keeps {y u} (h : Only (Off N) (argue i os y u.1)) (f : Fresh N u.2.2) : ∀ r ∈ (above bad i os y u).support, Fresh N r.2.2.2 :=
  fun r hr => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_only (below_fresh bad i) h f a ha
/-- Calls other than Prove leave the opening and the later blocks. -/
theorem above_spares {b : ℕ} (y u) (h : Spares₂ (· < b) y) (f : u.1.2 = none ∧ Fresh (b ≤ ·.2.2) u.2.2) :
    ∀ r ∈ (above bad i os y u).support, r.2.1.2 = none ∧ Fresh (b ≤ ·.2.2) r.2.2.2 := fun r hr => by
  have key : Only (Off (b ≤ ·.2.2)) (argue i os y u.1) ∧ Leaves (·.2.2 = u.1.2) (argue i os y u.1) := by
    rcases y with (_ | _) | y
    iterate 2 exact ⟨⟨trivial, fun _ => trivial⟩, fun _ => rfl⟩
    cases y with
    | prove => exact h.elim
    | take => exact ⟨⟨trivial, fun _ => trivial⟩, fun _ => rfl⟩
    | commit => exact ⟨only_map (off_proving (named_commit ..)), Threshold.Witness.leaves_bind _ _ (Threshold.Witness.leaves_all _ fun _ => rfl)⟩
    | verify root c =>
      simp only [argue]
      cases os root.2.1
      · exact ⟨trivial, rfl⟩
      · exact ⟨only_map (off_proving (named_check (N := (¬ b ≤ ·.2.2)) _ _ _ _ (not_le.2 h))), Threshold.Witness.leaves_bind _ _ (Threshold.Witness.leaves_all _ fun _ => rfl)⟩
    | make | bind | accept => exact ⟨trivial, rfl⟩
  refine ⟨?_, above_keeps bad i os key.1 f.2 r hr⟩
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (lawWith_leaves key.2 _ a ha).trans f.1
theorem below_proving (p : Code₃ Γ α) (u) :
    (lawWith (below bad i) (proving p) u).map (·.1) = lazy Ora₃.law p fun y => u.2 (.inr (.inr y)) := by
  rw [proving, lawWith_via, lazy_eq_lawWith]
  refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) (lawWith_abs (h := fun y => lawWith (below bad i) (call (.inl (.inr (.inr y)))))
    (fun u : Ideal Γ × Points Γ => fun y => u.2 (.inr (.inr y))) (fun y u => ?_) p u))
  · erw [PMF.map_comp]; rfl
  rw [lawWith_call, below_ora, PMF.map_comp]
  cases c : u.2 (.inr (.inr y)) with
  | some a => rw [ro_some _ c, PMF.pure_map]; exact (ro_some Ora₃.law (T := fun y => u.2 (.inr (.inr y))) c).symm
  | none =>
    rw [ro_none _ c, PMF.map_comp]
    refine .trans ?_ (ro_none Ora₃.law (T := fun y => u.2 (.inr (.inr y))) c).symm
    refine congrArg (PMF.map · _) (funext fun a => Prod.ext rfl (funext fun z => ?_))
    by_cases e : z = y
    · subst e; simp
    · simp [update_of_ne e, update_of_ne fun j : (.inr (.inr z) : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) = .inr (.inr y) => e (by injection j with j; injection j)]
theorem above_prove {N' : Name Γ → Prop} (r c radius u) (f : Fresh N u.2.2) (own : N (r.1, i, c.n))
    (sub : ∀ x, N' x → N x ∧ x ≠ (r.1, i, c.n)) :
    Mostly (fun y => (∀ o ∈ y.2.1.2, ¬ Bare o) ∧ Fresh N' y.2.2.2) tiny (above bad i os (.inr (.prove r c radius)) u) := by
  refine Mostly.mono (P := fun y => ∀ o ∈ y.2.1.2, ¬ Bare o) ?_ (fun y hy h => ⟨h, above_keeps bad i os ?_ (fun t q v n m => f t q v n (sub _ m).1) y hy⟩)
    le_rfl
  · simp only [under, argue, lawWith_map, PMF.map_comp]
    cases u.1.1.2 r.1 with
    | none => exact (Mostly.of_all fun y hy => by
        obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; cases (PMF.mem_support_pure_iff ..).1 m; simp).mono (fun _ _ => id) zero_le
    | some m =>
      have := prove_shows m r.1 i c radius (T := fun y => u.2.2 (.inr (.inr y))) fun t q v n e => f t q v n (e ▸ own)
      rw [← below_proving bad i _ u.2, Mostly, mean_map] at this
      exact Mostly.map this
  · simp only [argue]
    cases u.1.1.2 r.1
    exacts [trivial, only_map (off_proving (named_prove _ _ _ _ _ fun m => (sub _ m).2 rfl))]
theorem prove_shape {K} (id b k v) (s : State₂ Γ) (t : Tidy K s.1.2.1) : (∃ a, step₂ i 0 (.inr (.prove id b k v)) s = .ret a) ∨
    ∃ z f, step₂ i 0 (.inr (.prove id b k v)) s = .ask (.inl z) f ∧ ∀ w, ∃ root c r f', c.n = b * K + k ∧
      f w = .ask (.inr (.prove (id, i, root) c r)) f' ∧ ∀ ok, ∃ a, f' ok = .ret a := by
  simp only [step₂, outer, inner, via_map, via_call, scheme, control]
  repeat' split
  any_goals exact .inl ⟨_, rfl⟩
  simp only [op, serve_seq, serve_call, operate, ask, serve_map, adapt, Ask.pool]
  cases s.2 id
  · exact .inl ⟨_, rfl⟩
  · refine .inr ⟨_, _, rfl, fun w => ⟨_, _, _, _, ?_, rfl, fun ok => ?_⟩⟩
    · exact congrArg (b * · + k) (t _ _ (by assumption)).1
    · cases ok <;> exact ⟨_, rfl⟩
abbrev Reply (Γ : Setting) := (((Said₂ Γ × Option Opening) × List (Note (types Γ))) × State₂ Γ × Kept) × Ideal Γ × Points Γ
def Shows (N : Name Γ → Prop) (r : Reply Γ) : Prop := (∀ o ∈ r.1.1.1.2, ¬ Bare o) ∧ Fresh N r.2.2
theorem step_spares {b x} (m : Openings Γ) (s : (scheme₃ Γ).State) (hx : In₂.Spares (· < b) s.1.1.2.1 x) (u) (f : Fresh (b ≤ ·.2.2) u.2) :
    Mostly (Shows (b ≤ ·.2.2)) 0 (lawWith (below bad i) ((scheme₃ Γ).step i 0 (x.map id (·, m)) () s) u) := Mostly.of_all fun r hr => by
  dsimp only at hr
  split_ifs at hr
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by simp, f⟩
  rw [lawWith_map, lawWith_serve', PMF.map_comp, show (x.map id (·, m)).map id (·.1) = x by cases x <;> rfl] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := lawWith_only (above_spares bad i _) (spares_step i 0 hx) (s := ((s.2, none), u)) ⟨rfl, f⟩ y hy
  exact ⟨by simp [this.1], this.2⟩
theorem step_proves {N' : Name Γ → Prop} {K} (id b k v) (m : Openings Γ) (s : (scheme₃ Γ).State) (t : Tidy K s.1.1.2.1) (u) (f : Fresh N u.2)
    (own : N (id, i, b * K + k)) (sub : ∀ x, N' x → N x ∧ x ≠ (id, i, b * K + k)) :
    Mostly (Shows N') tiny (lawWith (below bad i) ((scheme₃ Γ).step i 0 (.inr (.prove id b k v, m)) () s) u) := by
  dsimp only
  rw [if_neg (by simp [Empty₃]), lawWith_map, lawWith_serve', PMF.map_comp]
  refine Mostly.map ?_
  obtain ⟨a, e⟩ | ⟨z, f', e, h⟩ := prove_shape i id b k v s.1 t <;> erw [e]
  · exact (Mostly.of_all fun r hr => by
      cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by simp, fun t q v n m => f t q v n (sub _ m).1⟩).mono (fun _ _ => _root_.id) zero_le
  refine Mostly.seq fun w hw => ?_
  obtain ⟨root, c, r, f'', n, e, h⟩ := h w.1
  rw [e, ← add_zero tiny]
  refine Mostly.bind (above_prove bad i m (id, i, root) c r w.2 (above_keeps bad i m (by cases z <;> exact ⟨trivial, fun _ => trivial⟩) f w hw)
    (by rwa [n]) (by rwa [n])) fun y _ hy => Mostly.of_all fun r hr => ?_
  obtain ⟨a, e⟩ := h y.1
  rw [e] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  exact hy

/-! ## Rounds, blocks and the whole run -/
variable (J : Job Γ)
abbrev third := under (ro laws₃) (directing bad ((scheme₃ Γ).step · 0) J.S)
/-- No bits of work were read for the marks in `N`, and the pools are tidy. -/
def Clean (N : Name Γ → Prop) (u : Whole (scheme₃ Γ) × Points Γ) : Prop := Fresh N u.2 ∧ ∀ i, Tidy J.B.K (u.1.1 i).1.1.2.1
theorem round_shows {x m} (hx : In₂.Sized J.B.K x) (N : ℕ → Name Γ → Prop) {ε} (mono : ∀ k x, N (k + 1) x → N k x)
    (one : ∀ i : Party Γ.ρ, ∀ s u, Tidy J.B.K s.1.1.2.1 → Fresh (N i) u.2 →
      Mostly (Shows (N (i + 1))) ε (lawWith (below bad i) ((scheme₃ Γ).step i 0 (x.map id (·, m)) () s) u))
    {u} (f : Clean J (N 0) u) : Mostly (fun r => (∀ i, ∀ o ∈ (r.1 i).bind (·.2), ¬ Bare o) ∧ Clean J (N Γ.ρ.N) r.2) (#J.S * ε)
      (third bad J (.round (x.map id (·, m))) u) := by
  have e := lawWith_each_state (ro laws₃) (turning bad ((scheme₃ Γ).step · 0) J.S (x.map id (·, m))) u.1 u.2
  refine (e ▸ Mostly.each _ (fun k => Clean J (N k))
    (fun _ (y : Option (Said₂ Γ × Option Opening)) => ∀ o ∈ y.bind (·.2), ¬ Bare o) (fun i => if i ∈ J.S then ε else 0)
    (fun i u f => ?_) f :).mono (fun _ _ => _root_.id) (by simp [← sum_filter])
  refine Mostly.map ?_
  unfold turning
  split_ifs
  · rw [lawWith_sample_seq]
    refine Mostly.seq fun _ _ => ?_
    rw [lawWith_map, lawWith_serve', PMF.map_comp]
    refine Mostly.map ((one i _ (u.1.2, u.2) (f.2 i) f.1).mono (fun r hr h => ⟨h.1, h.2, fun j => ?_⟩) le_rfl)
    by_cases c : j = i
    · subst c; simpa using lawWith_leaves (tidy_step₃ j hx m (f.2 j)) _ r hr
    · simpa [c] using f.2 j
  · exact Mostly.of_all fun r hr => by
      cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by simp, fun t q v n m => f.1 t q v n (mono _ _ m), f.2⟩
abbrev second := under (third bad J) marked
/-- No opening was bare, and no bits of work were read for attempt `b` or a later one. -/
def Calm (b : ℕ) (s : (Openings Γ × Prop) × Whole (scheme₃ Γ) × Points Γ) : Prop :=
  ¬ s.1.2 ∧ (∀ i, ∀ o ∈ s.1.1 i, ¬ Bare o) ∧ Clean J (b ≤ ·.2.2) s.2
theorem Calm.next {b s} (h : Calm J (b * J.B.K) s) : Calm J ((b + 1) * J.B.K) s :=
  ⟨h.1, h.2.1, fun t q v n m => h.2.2.1 t q v n ((Nat.mul_le_mul_right _ b.le_succ).trans m), h.2.2.2⟩
theorem second_round {x b b' ε s} (c : Calm J b s) (h : Mostly (fun r => (∀ i, ∀ o ∈ (r.1 i).bind (·.2), ¬ Bare o) ∧ Clean J (b' ≤ ·.2.2) r.2) ε
    (third bad J (.round (x.map id (·, s.1.1))) s.2)) : Mostly (fun r => Calm J b' r.2) ε (second bad J (.round x) s) := by
  change Mostly _ _ (PMF.map _ (lawWith _ (_ <$> _ <$> call (Q := Act (scheme₃ Γ)) (.round _)) _))
  rw [lawWith_map, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
  exact Mostly.map (h.mono (fun r _ h => ⟨fun f => f.elim c.1 fun ⟨i, o, m, bare⟩ => h.1 i o m bare, h.1, h.2⟩) le_rfl)
def Quiet (b : ℕ) : Act (scheme₂ Γ) → Prop
  | .round (.inr (.prove ..)) => False | .round (.inr (.answer _ b' _)) => (b' + 1) * J.B.K ≤ b | .round (.inr (.pool1 _ _ B)) => B.K = J.B.K | _ => True
theorem Quiet.spares {b x} (h : Quiet J b (.round x)) : In₂.Sized J.B.K x ∧ ∀ l, Tidy J.B.K l → In₂.Spares (· < b) l x := by
  rcases x with _ | x
  · exact ⟨trivial, fun _ _ => trivial⟩
  cases x <;> first | exact h.elim | exact ⟨trivial, fun _ _ => trivial⟩ | exact ⟨h, fun _ _ => trivial⟩ | skip
  refine ⟨trivial, fun l t p e ct n c os m => lt_of_lt_of_le ?_ h⟩
  rw [Order.number, (t _ _ e).1, Nat.succ_mul]
  exact Nat.add_lt_add_left ((t _ _ e).2 _ _ _ _ _ m) _
theorem second_quiet {b} (x s) (h : Quiet J b x) (c : Calm J b s) : ∀ r ∈ (second bad J x s).support, Calm J b r.2 := by
  have same {y : Act (scheme₃ Γ)} (keep : ∀ r ∈ (third bad J y s.2).support, Clean J (b ≤ ·.2.2) r.2) {β : Type} (f : y.Ans → β) :
      ∀ r ∈ ((lawWith (third bad J) ((fun r : β × Openings Γ => (r.1, r.2, s.1.2 ∨ ∃ i, ∃ o ∈ r.2 i, Bare o)) <$>
        (fun a => (f a, s.1.1)) <$> call (Q := Act (scheme₃ Γ)) y) s.2).map fun r => (r.1.1, r.1.2, r.2)).support, Calm J b r.2 := by
    rw [lawWith_map, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
    intro r hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun f => f.elim c.1 fun ⟨i, o, m, bare⟩ => c.2.1 i o m bare, c.2.1, keep a ha⟩
  have ora (y) (ne : ∀ t q v n, y ≠ .inr (.inr (.finish t q v n))) : ∀ r ∈ (third bad J (.oracle y) s.2).support, Clean J (b ≤ ·.2.2) r.2 := by
    simp only [under, directing, lawWith_map, lawWith_call, PMF.map_comp]
    intro r hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun t q v n m => (ro_other ha (ne t q v n).symm).trans (c.2.2.1 t q v n m), c.2.2.2⟩
  rcases x with (y | y) | y | x
  · exact same (ora (.inl y) (by simp)) _root_.id
  · exact same (ora (.inr (.inl y)) (by simp)) _root_.id
  · have net (y) : ∀ r ∈ (third bad J (.net y) s.2).support, Clean J (b ≤ ·.2.2) r.2 := by
      simp only [under, directing, lawWith_map, lawWith_sample, PMF.map_comp]
      intro r hr
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact c.2.2
    cases y
    case make | take => exact same (net ⟨_, rfl⟩) _root_.id
    all_goals
      intro r hr
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases (PMF.mem_support_pure_iff ..).1 ha
      exact ⟨fun f => f.elim c.1 fun ⟨i, o, m, bare⟩ => c.2.1 i o m bare, c.2⟩
  · have := second_round bad J c (round_shows bad J h.spares.1 (fun _ => (b ≤ ·.2.2)) (fun _ _ => _root_.id)
      (fun i s' u t f => step_spares bad i _ s' (h.spares.2 _ t) u f) c.2.2)
    rw [mul_zero] at this
    exact fun r hr => not_not.1 ((mean_ind_eq_zero ..).1 (le_zero_iff.1 this) r hr)
theorem mostly_then {O RO} {𝒮 : Scheme (types Γ) O RO} {h : (x : Act 𝒮) → σ → PMF (x.Ans × σ)} {ok} {I P : σ → Prop} {ε}
    (keep : ∀ x s, ok x → I s → ∀ r ∈ (h x s).support, I r.2) (stop : ∀ s, I s → P s) {m : Lead 𝒮 α} {f : α → Lead 𝒮 β} (hm : Only ok m.run)
    (rest : ∀ a s, I s → Mostly (fun r => P r.2) ε (lawWith h (f a).run s)) {s} (hs : I s) :
    Mostly (fun r => P r.2) ε (lawWith h (m >>= f).run s) := by
  rw [run_bind, lawWith_seq]
  refine Mostly.seq fun r hr => ?_
  have := lawWith_only keep hm hs r hr
  obtain ⟨_ | a, s⟩ := r
  · exact (Mostly.of_all fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact stop _ this).mono (fun _ _ => _root_.id) zero_le
  · exact rest a s this
abbrev top := under (second bad J) (boarded (step := step₂))
def Still (b : ℕ) : Act (scheme Γ) → Prop
  | .round (.inr (.prove ..)) | .round (.inr (.join ..)) => False | .round (.inr (.answer _ b')) => b' < b | _ => True
theorem first_still {b} (x s) (h : Still b x) (c : Calm J (b * J.B.K) s.2) : ∀ r ∈ (top bad J x s).support, Calm J (b * J.B.K) r.2.2 := fun r hr => by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine lawWith_only (second_quiet bad J) ?_ c a ha
  rcases x with (_ | _) | _ | _ | x
  iterate 4 first | exact ⟨trivial, fun _ => trivial⟩ | trivial
  cases x <;> first | exact h.elim | exact ⟨trivial, fun _ => trivial⟩ | skip
  exact ⟨Nat.mul_le_mul_right _ h, fun _ => trivial⟩
theorem block_calm (pub b s) (c : Calm J (b * J.B.K) s.2) :
    Mostly (fun r => Calm J ((b + 1) * J.B.K) r.2.2) (#J.S * tiny) (lawWith (top bad J) (J.block pub b).run s) := by
  have a (y) : Only (Still b) (act (𝒮 := scheme Γ) (.oracle y)).run := ⟨trivial, fun _ => trivial⟩
  have step {α β : Type} {m f} := mostly_then (α := α) (β := β) (h := top bad J) (P := fun s => Calm J ((b + 1) * J.B.K) s.2) (ε := #J.S * tiny)
    (m := m) (f := f) (first_still (b := b) bad J) fun _ => Calm.next J
  rw [Job.block]
  iterate 3
    refine step (by exact only_round trivial) (fun _ s c => ?_) c
  refine step (by exact only_seq (a _) fun _ => only_seq (a _) fun _ => trivial) (fun _ s c => ?_) c
  refine step ?_ (fun _ s c => ?_) c
  · refine only_each fun n => only_seq (only_each fun _ => ?_) fun _ => only_seq (only_each fun _ => a _) fun _ =>
      only_seq (only_each fun _ => ?_) fun _ => trivial
    · split_ifs; exacts [a _, trivial]
    · rw [← bind_pure_comp]; exact only_seq (a _) fun _ => trivial
  split
  swap
  · exact (Mostly.of_all fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact c.next).mono (fun _ _ => _root_.id) zero_le
  rename_i k _ _
  have lt : b * J.B.K + k < (b + 1) * J.B.K := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left k.2 _
  rw [run_round, ← add_zero (_ * tiny)]
  refine Mostly.bind (P := fun r => Calm J ((b + 1) * J.B.K) r.2.2) ?_ fun r _ c => Mostly.of_all ?_
  · change Mostly _ _ (PMF.map _ (lawWith _ (_ <$> call (Q := Act (scheme₂ Γ)) (.round _)) _))
    rw [lawWith_map, lawWith_call, PMF.map_comp]
    refine Mostly.map (second_round bad J c ((round_shows bad J (by exact k.2)
      (fun j x => b * J.B.K + k < x.2.2 ∨ x.2.2 = b * J.B.K + k ∧ j ≤ x.2.1) (fun k x => by omega)
      (fun i s u t f => step_proves bad i _ _ _ _ _ s t u f (.inr ⟨rfl, le_rfl⟩) fun x m => ⟨by omega, fun e => by subst e; simp at m⟩)
      ⟨fun t q v n m => c.2.2.1 t q v n (by omega), c.2.2.2⟩).mono
      (fun r _ h => ⟨h.1, fun t q v n m => h.2.1 t q v n (.inl (lt.trans_le m)), h.2.2⟩) le_rfl))
  · split_ifs
    · refine lawWith_only (first_still (b := b + 1) bad J) (only_seq (only_round (by exact Nat.lt_succ_self b)) fun _ => ?_) c
      cases combine .. <;> trivial
    · intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact c
theorem blocks_calm (pub) (n b : ℕ) (s) (c : Calm J (b * J.B.K) s.2) :
    Mostly (fun r => ¬ r.2.2.1.2) (#J.S * n * tiny) (lawWith (top bad J) ((List.range' b n).firstM (J.block pub)).run s) := by
  induction n generalizing b s with
  | zero => exact (Mostly.of_all fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact c.1).mono (fun _ _ => _root_.id) zero_le
  | succ n ih =>
    change Mostly _ _ (lawWith _ ((J.block _ b).run >>= _) s)
    rw [lawWith_seq, Nat.cast_succ, mul_add, add_mul, mul_one, add_comm]
    refine (block_calm bad J pub b s c).bind ?_
    rintro ⟨_ | _, s⟩ - c
    · exact ih _ s c
    · exact (Mostly.of_all fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact c.1).mono (fun _ _ => _root_.id) zero_le
/-- **The flag is rarely set.** -/
theorem flag_rare (last pub) (w : Whole (scheme₃ Γ)) (T : Points Γ) (tidy : ∀ i, Tidy J.B.K (w.1 i).1.1.2.1)
    (fresh : ∀ t q v n, T (.inr (.inr (.finish t q v n))) = none) :
    Mostly (fun r => ¬ r.1.1.2) (#J.S * J.B.blocks * tiny)
      (lawWith (ro laws₃) ((lead₃ J pub last).serve (directing bad ((scheme₃ Γ).step · 0) J.S) w) T) := by
  rw [lawWith_serve', lead₃, lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp]
  refine Mostly.map ?_
  have step {α β : Type} {m f} := mostly_then (α := α) (β := β) (h := second bad J) (P := fun s => ¬ s.1.2) (ε := #J.S * J.B.blocks * tiny)
    (m := m) (f := f) (second_quiet (b := 0) bad J) fun _ c => c.1
  rw [Job.lead₂]
  refine step (by exact only_round trivial) (fun _ s c => ?_) ⟨_root_.id, by simp, fun t q v n _ => fresh t q v n, tidy⟩
  refine step (by exact ⟨trivial, fun _ => trivial⟩) (fun _ s c => ?_) c
  iterate 7
    refine step (by exact only_round (by trivial)) (fun _ s c => ?_) c
  change Mostly _ _ (lawWith _ (Prod.fst <$> Prog.serve _ _ _) s)
  rw [lawWith_map, lawWith_serve', PMF.map_comp, List.range_eq_range']
  exact Mostly.map (blocks_calm bad J pub _ 0 (_, s) (by rwa [zero_mul]))

end Glaze.Game.Run
