import Common.Threshold.Proof.Serve
import Glaze.Finer.Game.Proof.Honest.Marked
import Glaze.Finer.Game.Proof.Argument.Sides
-- A copy of `Glaze.Game.Proof.Honest.Stuck` for cells of 11 bits and more signers.
/-! # The honest run over the argument: the work rarely runs out -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {Q α β σ : Type} {R : Q → Type}

/-! ## Where the argument reads the bits of the work -/
/-- A call that reads bits of the work does so for a name in `N`. -/
def Reading (N : Name Γ → Prop) : Ora₃ Γ → Prop | .finish t .. => N t.1 | _ => True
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
theorem named_check (o : Opening) (r : Root Γ) (B s) (h : N (r.1, r.2.1, s.1 / Γ.ρ.K)) : Only (Reading N) (o.check r B s) := by
  unfold Opening.check Proof.check
  dsimp only
  repeat' with_reducible first
    | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_grow (fun _ _ => ?_) _ _
    | refine only_climb (fun _ _ => ?_) _ _ _ _ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_ora ?_
  any_goals trivial
  split_ifs; swap; · trivial
  cases o.proof.shown _; · trivial
  exact only_bind (only_call trivial) fun _ => only_climb (fun l r => only_ora (z := .node l r) trivial) _ _ _ _
theorem named_work (t : Game.Start Γ) (h : N t.1) (q v k n) : Only (Reading N) (work t q v k n) := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih => exact ⟨h, fun w => by change Only _ (ite ..); split_ifs; exacts [trivial, ih _]⟩
theorem named_prove (m : Made) (id i) (s : FullClaim Γ) (r) (h : N (id, i, s.n / Γ.ρ.K)) : Only (Reading N) (m.prove id i s r) := by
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
    (fresh : ∀ t q v n, t.1 = (id, i, s.n / Γ.ρ.K) → T (.finish t q v n) = none) :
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
    have keep (y : Ora₃ Γ) (hy : Reading (fun _ => False) y) (T : Table₃ Γ) (h : ∀ t q v n, t.1 = (id, i, s.n / Γ.ρ.K) → T (.finish t q v n) = none) :
        ∀ r ∈ (ro Ora₃.law y T).support, ∀ t q v n, t.1 = (id, i, s.n / Γ.ρ.K) → r.2 (.finish t q v n) = none := fun r hr t q v n e =>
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
def In.Spares : Command (types Γ) ⊕ In Γ → Prop | .inr (.prove ..) => False | .inr (.answer _ b) => ∀ n : Fin Γ.ρ.K, ok (number b n) | _ => True
def In₂.Spares : Command (types Γ) ⊕ In₂ Γ → Prop
  | .inr (.prove ..) => False | .inr (.answer _ b _) => ∀ n : Fin Γ.ρ.K, ok (number b n) | _ => True
variable {ok}
theorem spares_control (k i run) {x} (h : In.Spares ok x) (l : Ledger Γ) : Only (Op.Spares ok) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> exact trivial
  cases x <;> (try exact h.elim) <;> simp only [control, forMembers, steer, challenges, digest] <;>
    repeat' with_reducible first
      | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | split
  all_goals first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨h _, fun _ => trivial⟩ | exact only_elim trivial fun _ => ⟨trivial, fun _ => trivial⟩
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
theorem spares_inner (i run sent) {x} (h : In.Spares ok x) (s : State₂ Γ) : Only (Spares₂ ok) (inner i run sent x s) :=
  only_map (only_serve (only_map (only_serve (spares_control _ _ _ h _) (fun _ v h => spares_operate _ _ h v) _))
    (fun _ s h => spares_adapt _ _ _ h s) _)
theorem spares_next (tr pair i) (p : Round Γ) (x) : Only (Spares₂ ok) (p.next tr pair i x) := by
  cases x <;> simp only [Round.next, forMembers] <;>
    repeat' with_reducible first
      | exact only_pure | exact only_sample | refine only_every fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | split
  all_goals exact ⟨trivial, fun _ => trivial⟩
theorem spares_step (i run) {x} (h : In₂.Spares ok x) (s : State₂ Γ) : Only (Spares₂ ok) (step₂ i run x s) := by
  let P : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → Prop := fun | .inl y => Spares₂ ok y | .inr y => In.Spares ok y.2.1
  refine only_via (P := P) ?_ fun | .inl y, h => only_call h | .inr y, h => spares_inner _ _ _ h _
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

/-! ## One step on random oracles -/
abbrev Points (Γ : Setting) := (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Option (Hashes₃ Γ y)
/-- No bits of work were read for the names in `N`. -/
def Fresh (N : Name Γ → Prop) (T : Points Γ) : Prop := ∀ t q v n, N t.1 → T (.inr (.inr (.finish t q v n))) = none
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
theorem above_spares {b : ℕ} (y u) (h : Spares₂ (· / Γ.ρ.K < b) y) (f : u.1.2 = none ∧ Fresh (b ≤ ·.2.2) u.2.2) :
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
theorem above_prove {N' : Name Γ → Prop} (r c radius u) (f : Fresh N u.2.2) (own : N (r.1, i, c.n / Γ.ρ.K))
    (sub : ∀ x, N' x → N x ∧ x ≠ (r.1, i, c.n / Γ.ρ.K)) :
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
theorem prove_shape (id b k v) (s : State₂ Γ) : (∃ a, step₂ i 0 (.inr (.prove id b k v)) s = .ret a) ∨
    ∃ z f, step₂ i 0 (.inr (.prove id b k v)) s = .ask (.inl z) f ∧ ∀ w, ∃ root c r f', c.n = number b k ∧
      f w = .ask (.inr (.prove (id, i, root) c r)) f' ∧ ∀ ok, ∃ a, f' ok = .ret a := by
  simp only [step₂, outer, inner, via_map, via_call, scheme, control]
  repeat' split
  any_goals exact .inl ⟨_, rfl⟩
  simp only [op, serve_seq, serve_call, operate, ask, serve_map, adapt, Ask.pool]
  cases s.2 id
  · exact .inl ⟨_, rfl⟩
  · refine .inr ⟨_, _, rfl, fun w => ⟨_, _, _, _, ?_, rfl, fun ok => ?_⟩⟩
    · rfl
    · cases ok <;> exact ⟨_, rfl⟩
abbrev Reply (Γ : Setting) := (((Said₂ Γ × Option Opening) × List (Note (types Γ))) × State₂ Γ × Kept) × Ideal Γ × Points Γ
def Shows (N : Name Γ → Prop) (r : Reply Γ) : Prop := (∀ o ∈ r.1.1.1.2, ¬ Bare o) ∧ Fresh N r.2.2
theorem step_spares {b x} (hx : In₂.Spares (· / Γ.ρ.K < b) x) (m : Openings Γ) (s u) (f : Fresh (b ≤ ·.2.2) u.2) :
    Mostly (Shows (b ≤ ·.2.2)) 0 (lawWith (below bad i) ((scheme₃ Γ).step i 0 (x.map id (·, m)) () s) u) := Mostly.of_all fun r hr => by
  dsimp only at hr
  split_ifs at hr
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by simp, f⟩
  rw [lawWith_map, lawWith_serve', PMF.map_comp, show (x.map id (·, m)).map id (·.1) = x by cases x <;> rfl] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := lawWith_only (above_spares bad i _) (spares_step i 0 hx s.1) (s := ((s.2, none), u)) ⟨rfl, f⟩ y hy
  exact ⟨by simp [this.1], this.2⟩
theorem step_proves {N' : Name Γ → Prop} (id b k v) (m : Openings Γ) (s u) (f : Fresh N u.2) (own : N (id, i, b))
    (sub : ∀ x, N' x → N x ∧ x ≠ (id, i, b)) :
    Mostly (Shows N') tiny (lawWith (below bad i) ((scheme₃ Γ).step i 0 (.inr (.prove id b k v, m)) () s) u) := by
  have div : number b k / Γ.ρ.K = b := by rw [number, mul_comm, Nat.mul_add_div k.pos, Nat.div_eq_of_lt k.2, add_zero]
  dsimp only
  rw [if_neg (by simp [Empty₃]), lawWith_map, lawWith_serve', PMF.map_comp]
  refine Mostly.map ?_
  obtain ⟨a, e⟩ | ⟨z, f', e, h⟩ := prove_shape i id b k v s.1 <;> erw [e]
  · exact (Mostly.of_all fun r hr => by
      cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by simp, fun t q v n m => f t q v n (sub _ m).1⟩).mono (fun _ _ => _root_.id) zero_le
  refine Mostly.seq fun w hw => ?_
  obtain ⟨root, c, r, f'', n, e, h⟩ := h w.1
  rw [e, ← add_zero tiny]
  refine Mostly.bind (above_prove bad i m (id, i, root) c r w.2 (above_keeps bad i m (by cases z <;> exact ⟨trivial, fun _ => trivial⟩) f w hw)
    (by rwa [n, div]) (by rwa [n, div])) fun y _ hy => Mostly.of_all fun r hr => ?_
  obtain ⟨a, e⟩ := h y.1
  rw [e] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  exact hy

/-! ## Rounds, blocks and the whole run -/
variable (J : Job Γ)
abbrev third := under (ro laws₃) (directing bad ((scheme₃ Γ).step · 0) J.S)
theorem round_shows {x} (N : ℕ → Name Γ → Prop) {ε} (mono : ∀ k x, N (k + 1) x → N k x)
    (one : ∀ i : Party Γ.ρ, ∀ s u, Fresh (N i) u.2 → Mostly (Shows (N (i + 1))) ε (lawWith (below bad i) ((scheme₃ Γ).step i 0 x () s) u))
    {u} (f : Fresh (N 0) u.2) : Mostly (fun r => (∀ i, ∀ o ∈ (r.1 i).bind (·.2), ¬ Bare o) ∧ Fresh (N Γ.ρ.N) r.2.2) (#J.S * ε)
      (third bad J (.round x) u) := by
  have e := lawWith_each_state (ro laws₃) (turning bad ((scheme₃ Γ).step · 0) J.S x) u.1 u.2
  refine (e ▸ Mostly.each _ (fun k (u : Whole (scheme₃ Γ) × Points Γ) => Fresh (N k) u.2)
    (fun _ (y : Option (Said₂ Γ × Option Opening)) => ∀ o ∈ y.bind (·.2), ¬ Bare o) (fun i => if i ∈ J.S then ε else 0)
    (fun i u f => ?_) f :).mono (fun _ _ => _root_.id) (by simp [← sum_filter])
  refine Mostly.map ?_
  unfold turning
  split_ifs
  · rw [lawWith_sample_seq]
    refine Mostly.seq fun _ _ => ?_
    rw [lawWith_map, lawWith_serve', PMF.map_comp]
    exact Mostly.map (one i _ (u.1.2, u.2) f)
  · exact Mostly.of_all fun r hr => by
      cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by simp, fun t q v n m => f t q v n (mono _ _ m)⟩
abbrev second := under (third bad J) marked
/-- No opening was bare, and no bits of work were read for block `b` or a later one. -/
def Calm (b : ℕ) (s : (Openings Γ × Prop) × Whole (scheme₃ Γ) × Points Γ) : Prop :=
  ¬ s.1.2 ∧ (∀ i, ∀ o ∈ s.1.1 i, ¬ Bare o) ∧ Fresh (b ≤ ·.2.2) s.2.2
theorem Calm.next {b s} (h : Calm (Γ := Γ) b s) : Calm (b + 1) s := ⟨h.1, h.2.1, fun t q v n m => h.2.2 t q v n (Nat.le_of_succ_le m)⟩
theorem second_round {x b b' ε s} (c : Calm b s) (h : Mostly (fun r => (∀ i, ∀ o ∈ (r.1 i).bind (·.2), ¬ Bare o) ∧ Fresh (b' ≤ ·.2.2) r.2.2) ε
    (third bad J (.round (x.map id (·, s.1.1))) s.2)) : Mostly (fun r => Calm b' r.2) ε (second bad J (.round x) s) := by
  change Mostly _ _ (PMF.map _ (lawWith _ (_ <$> _ <$> call (Q := Act (scheme₃ Γ)) (.round _)) _))
  rw [lawWith_map, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
  exact Mostly.map (h.mono (fun r _ h => ⟨fun f => f.elim c.1 fun ⟨i, o, m, bare⟩ => h.1 i o m bare, h.1, h.2⟩) le_rfl)
def Quiet (b : ℕ) : Act (scheme₂ Γ) → Prop | .round x => In₂.Spares (· / Γ.ρ.K < b) x | _ => True
theorem second_quiet {b} (x s) (h : Quiet b x) (c : Calm b s) : ∀ r ∈ (second bad J x s).support, Calm b r.2 := by
  have same {y : Act (scheme₃ Γ)} (keep : ∀ r ∈ (third bad J y s.2).support, Fresh (b ≤ ·.2.2) r.2.2) {β : Type} (f : y.Ans → β) :
      ∀ r ∈ ((lawWith (third bad J) ((fun r : β × Openings Γ => (r.1, r.2, s.1.2 ∨ ∃ i, ∃ o ∈ r.2 i, Bare o)) <$>
        (fun a => (f a, s.1.1)) <$> call (Q := Act (scheme₃ Γ)) y) s.2).map fun r => (r.1.1, r.1.2, r.2)).support, Calm b r.2 := by
    rw [lawWith_map, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
    intro r hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun f => f.elim c.1 fun ⟨i, o, m, bare⟩ => c.2.1 i o m bare, c.2.1, keep a ha⟩
  have ora (y) (ne : ∀ t q v n, y ≠ .inr (.inr (.finish t q v n))) : ∀ r ∈ (third bad J (.oracle y) s.2).support, Fresh (b ≤ ·.2.2) r.2.2 := by
    simp only [under, directing, lawWith_map, lawWith_call, PMF.map_comp]
    intro r hr t q v n m
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (ro_other ha (ne t q v n).symm).trans (c.2.2 t q v n m)
  rcases x with (y | y) | y | x
  · exact same (ora (.inl y) (by simp)) _root_.id
  · exact same (ora (.inr (.inl y)) (by simp)) _root_.id
  · have net (y) : ∀ r ∈ (third bad J (.net y) s.2).support, Fresh (b ≤ ·.2.2) r.2.2 := by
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
  · have := second_round bad J c (round_shows bad J (fun _ => (b ≤ ·.2.2)) (fun _ _ => _root_.id) (fun i s' u f => step_spares bad i h _ s' u f) c.2.2)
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
def Still (b : ℕ) : Act (scheme Γ) → Prop | .round (.inr (.prove ..)) => False | .round (.inr (.answer _ b')) => b' < b | _ => True
theorem first_still {b} (x s) (h : Still b x) (c : Calm b s.2) : ∀ r ∈ (top bad J x s).support, Calm b r.2.2 := fun r hr => by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine lawWith_only (second_quiet bad J) ?_ c a ha
  rcases x with (_ | _) | _ | _ | x
  iterate 4 first | exact ⟨trivial, fun _ => trivial⟩ | trivial
  cases x <;> first | exact h.elim | exact ⟨trivial, fun _ => trivial⟩ | skip
  refine ⟨fun n => ?_, fun _ => trivial⟩
  change _ / _ < _
  rwa [number, mul_comm, Nat.mul_add_div n.pos, Nat.div_eq_of_lt n.2, add_zero]
theorem block_calm (pub b s) (c : Calm b s.2) : Mostly (fun r => Calm (b + 1) r.2.2) (#J.S * tiny) (lawWith (top bad J) (J.block pub b).run s) := by
  have a (y) : Only (Still b) (act (𝒮 := scheme Γ) (.oracle y)).run := ⟨trivial, fun _ => trivial⟩
  have step {α β : Type} {m f} := mostly_then (α := α) (β := β) (h := top bad J) (P := fun s => Calm (b + 1) s.2) (ε := #J.S * tiny)
    (m := m) (f := f) (first_still (b := b) bad J) fun _ => Calm.next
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
  rw [run_round, ← add_zero (_ * _)]
  refine Mostly.bind (P := fun r => Calm (b + 1) r.2.2) ?_ fun r _ c => Mostly.of_all ?_
  · change Mostly _ _ (PMF.map _ (lawWith _ (_ <$> call (Q := Act (scheme₂ Γ)) (.round _)) _))
    rw [lawWith_map, lawWith_call, PMF.map_comp]
    refine Mostly.map (second_round bad J c ((round_shows bad J (fun k x => b < x.2.2 ∨ x.2.2 = b ∧ k ≤ x.2.1) (fun k x => by omega)
      (fun i s u f => step_proves bad i _ _ _ _ _ s u f (.inr ⟨rfl, le_rfl⟩) fun x m => ⟨by omega, fun e => by subst e; simp at m⟩)
      fun t q v n m => c.2.2 t q v n (by omega)).mono (fun r _ h => ⟨h.1, fun t q v n m => h.2 t q v n (.inl m)⟩) le_rfl))
  · split_ifs
    · refine lawWith_only (first_still (b := b + 1) bad J) (only_seq (only_round (by exact Nat.lt_succ_self b)) fun _ => ?_) c
      cases combine .. <;> trivial
    · intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact c
theorem blocks_calm (pub) (n b : ℕ) (s) (c : Calm b s.2) :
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
theorem flag_rare (last pub) (w : Whole (scheme₃ Γ)) (T : Points Γ) (fresh : ∀ t q v n, T (.inr (.inr (.finish t q v n))) = none) :
    Mostly (fun r => ¬ r.1.1.2) (#J.S * J.B * tiny)
      (lawWith (ro laws₃) ((lead₃ J pub last).serve (directing bad ((scheme₃ Γ).step · 0) J.S) w) T) := by
  rw [lawWith_serve', lead₃, lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp]
  refine Mostly.map ?_
  have step {α β : Type} {m f} := mostly_then (α := α) (β := β) (h := second bad J) (P := fun s => ¬ s.1.2) (ε := #J.S * J.B * tiny)
    (m := m) (f := f) (second_quiet (b := 0) bad J) fun _ c => c.1
  rw [Job.lead₂]
  refine step (by exact only_round trivial) (fun _ s c => ?_) ⟨_root_.id, by simp, fun t q v n _ => fresh t q v n⟩
  refine step (by exact ⟨trivial, fun _ => trivial⟩) (fun _ s c => ?_) c
  iterate 7
    refine step (by exact only_round trivial) (fun _ s c => ?_) c
  change Mostly _ _ (lawWith _ (Prod.fst <$> Prog.serve _ _ _) s)
  rw [lawWith_map, lawWith_serve', PMF.map_comp, List.range_eq_range']
  exact Mostly.map (blocks_calm bad J pub _ 0 (_, s) c)

end Glaze.Game.Run
