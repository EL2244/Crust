import RecursiveGate.CallGraphParse
import RecursiveGate.RareStep
/-! The lift: one ideal cipher on single calls, asked both ways. An event on message logs with a step bound is rare for the cipher. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate.CipherLift
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step Wf wf_density own_wf
open ChildLayoutSteps (Cell w8)
open RecursiveVerifier.Tag (Wf sc sc_self sc_c)
open RecursiveVerifier.WholeMessageStep (Wi ms)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut Option.instDecidableEq
/-- ROOT calls with counters 0..256 are the output blocks of one call -/
noncomputable def own (z : In) : In × Fin 257 := if h : fg z 3 ∧ z.ct.c.toNat < 257 then (sc z 0, ⟨_, h.2⟩) else (z, 0)
theorem own_inj : Function.Injective own := Function.LeftInverse.injective (g := fun p => RecursiveVerifier.Tag.xt p.1 p.2) fun z => by
  unfold own; split; swap; exact sc_self z
  dsimp only; rw [RecursiveVerifier.Tag.xt, sc_c _ (by omega), zero_add]; exact sc_self z
noncomputable def bun : Bun ((D × D) ⊕ In × Fin 257) Out In 257 where
  pt z j := if h : ∃ p, own p = (z, j) then (.inl (eI h.choose).1, (eI h.choose).2) else (.inr (z, j), default)
  inj {z j z' j'} e := by
    split_ifs at e with h h' h' <;> replace e := Prod.mk.inj e
    · exact Prod.mk.inj (h.choose_spec.symm.trans ((congrArg own (eI.injective (Prod.ext (Sum.inl.inj e.1) e.2))).trans h'.choose_spec))
    · cases e.1
    · cases e.1
    · exact Prod.mk.inj (Sum.inr.inj e.1)
  Real k := k.isLeft
  own p := own (eI.symm (p.1.elim id fun _ => default, p.2))
  own_pt k x r := by
    cases k with
    | inr => cases r
    | inl k => have h : ∃ p, own p = own (eI.symm (k, x)) := ⟨_, rfl⟩; exact (dif_pos h).trans (congrArg (fun p => ((Sum.inl (eI p).1 : (D × D) ⊕ In × Fin 257), (eI p).2)) (own_inj h.choose_spec))
/-- The model: a uniform cipher on 512-bit states under 512-bit keys; a cell shows the cipher's values -/
theorem cell_own (ω z) : bun.cell ω (own z).1 (own z).2 = ω (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ := congrArg (fun p => ω p.1 p.2) (bun.own_pt (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ rfl)
@[reducible] noncomputable def sig : Sig In Cell := ⟨Option In, D, fun z => if Wf z.ct then none else some z, fun e => low (e.2 0), fun z c => c.elim {z.cv, z.m0, z.m1} fun _ => ∅⟩
theorem wt : sig.Wt (1 / 2 ^ 256) 4 3 := have w : ∀ z c, #(sig.win z c) ≤ 3 := fun z c => by cases c; exacts [card_le_three, Nat.zero_le _]
  ⟨by positivity, fun x d => by convert cell_density (J := 257) 0 (low · = d) (p := 1 / 2 ^ 256) (le_trans (le_of_eq (congrArg _ (card_equiv (t := {y | y.lo = d}) (outp default) fun _ => by simp [outp]))) (by simpa using low_density {d})),
    fun c e => (card_union_le _ _).trans (add_le_add (b := 1) (by split <;> simp) (w _ _)), fun _ => w _ _⟩
def Lo (C : Log In Cell) (z : In) (d : D) : Prop := ∃ s, C (z, s) ∧ low (s 0) = d
-- x is the message that the call z adds to the message log: z closes a parse of x under C
def IsNew (C : Log In Cell) (z : In) (x : Wi) : Prop := (fg z 3 ∧ z.ct.c = 0) ∧ Ps (Lo C) z x.1 (ms x)
def ou (n : In × Cell) : Cell := fun j => outp n.1.cv (n.2 j)
/-- The message log of a log of calls -/
noncomputable def W (D : Finset (In × Cell)) : Finset (Wi × Cell) := {e | ∃ n ∈ D, IsNew (· ∈ D) n.1 e.1 ∧ e.2 = ou n}
variable {C C' : Log In Cell} {z : In} {k : D} {w : List K} {D : Finset (In × Cell)} {n : In × Cell}
theorem Ps.cl {P} (h : Ps (Lo C) z k w) (n : ∀ d, sig.W z none d → sig.Named C P none d) : Ps (Lo (sig.Reach C P)) z k w := by
  have r : ∀ {y d}, Wf y.ct → Lo C y d → sig.Named C P none d → Lo (sig.Reach C P) y d ∧ ∀ d, sig.W y none d → sig.Named C P none d := fun w ⟨s, m, e⟩ n =>
    have r := Sig.Named.reach (σ := sig) (e := (_, s)) (by simp only [w, e, if_true]; exact n) m; ⟨⟨s, r, e⟩, fun _ o => .inr ⟨_, r, o⟩⟩
  induction h with
  | st a b c => exact .st a b c
  | nx a b c m t i => have r := r t.wf m (n _ (by simp [Sig.W])); exact .nx a b c r.1 (i r.2)
  | pa a b m o t s i j => have q := r t.wf m (n _ (by simp [Sig.W])); have r := r s.wf o (n _ (by simp [Sig.W])); exact .pa a b q.1 r.1 (i q.2) (j r.2)
theorem IsNew.mono (s : ∀ e, C e → C' e) {x} (a : IsNew C z x) : IsNew C' z x := ⟨a.1, a.2.mono fun _ _ => .imp fun _ => .imp_left (s _)⟩
theorem IsNew.uniq (hc : ¬ sig.Col C) {x y} (a : IsNew C z x) (b : IsNew C z y) : x = y :=
  have := a.2.uniq (fun _ _ _ p q ⟨_, m, e⟩ ⟨_, o, f⟩ => congrArg Prod.fst (Sig.uniq hc m o ((if_pos p).trans (if_pos q).symm) (e.trans f.symm))) b.2; Prod.ext this.1 (Subtype.ext this.2)
theorem mW {e} : e ∈ W D ↔ ∃ n ∈ D, IsNew (· ∈ D) n.1 e.1 ∧ e.2 = ou n := mf.trans (and_iff_right (mem_univ _))
attribute [local irreducible] W
instance : Nonempty (In × Cell) := ⟨(⟨default, default, default, default⟩, default)⟩
theorem W_ins (hy : sig.dg n ∉ sig.L1 D n.1) (e) : e ∈ W (insert n D) ↔ (IsNew (· ∈ D) n.1 e.1 ∧ e.2 = ou n) ∨ e ∈ W D := by
  have : ∀ u ∈ insert n D, IsNew (· ∈ insert n D) u.1 e.1 ↔ IsNew (· ∈ D) u.1 e.1 := fun u m => ⟨fun p => IsNew.mono (fun _ => Sig.Reach.mem) ⟨p.1, Sig.reach_insert hy m ▸ p.2.cl fun _ => .inl⟩, .mono fun _ => mem_insert_of_mem⟩
  rw [mW, mW, exists_congr fun u => and_congr_right fun m => and_congr_left' (this u m), exists_mem_insert]
theorem W_card (hc : ¬ sig.Col (· ∈ D)) : #(W D) ≤ #D := by
  choose! f a b c using fun e (m : e ∈ W D) => mW.1 m
  exact card_le_card_of_injOn f a fun x p y q e => Prod.ext ((b x p).uniq hc (e ▸ b y q)) ((c x p).trans (e ▸ (c y q).symm))
/-- the lift, any Q -/
theorem lift {R : Finset (Wi × Cell) → Prop} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (r0 : ¬ R ∅) (f : ∀ D x, ¬ R D → (#{c | R (insert (x, c) D)} : ℝ) ≤ (u + v * #D) * Fintype.card Cell) (Q : ℕ) :
    bun.ideal.Rare (fun D => R (W D)) ∅ Q (ρ * (Q * (u + 1 / 2 ^ 152) + (v + 4 / 2 ^ 256) * (Q ^ 2 / 2))) := Ideal.rare (R' := fun D => sig.Col (· ∈ D) ∨ R (W D)) _ (fun _ => .inr) fun A a => by
  have r1 := zero_le_one.trans rho1
  rcases le_total Q (2 ^ 131) with q | q; swap
  · have : (2 ^ 131 : ℝ) ≤ Q := by exact_mod_cast q
    exact (div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card fun _ m => (mf.1 m).1)) (by positivity)).trans (one_le_mul_of_one_le_of_one_le rho1 (le_add_of_nonneg_of_le (by positivity) (le_trans (by norm_num) (show (0 + 4 / 2 ^ 256 : ℝ) * ((2 ^ 131) ^ 2 / 2) ≤ _ by gcongr))))
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r1
  have k : ∀ D n, ¬ (sig.Col (· ∈ D) ∨ R (W D)) → sig.dg n ∉ sig.L1 D n.1 → sig.Col (· ∈ insert n D) ∨ R (W (insert n D)) → Wf n.1.ct ∧ R (insert (epsilon (IsNew (· ∈ D) n.1), ou n) (W D)) := fun D n h y r => by
    have r := r.resolve_left fun c => h (.inl (Sig.col_insert y c))
    have x : ∃ x, IsNew (· ∈ D) n.1 x := by_contra fun x => h (.inr (by rwa [show W (insert n D) = W D from Finset.ext fun e => (W_ins y e).trans (or_iff_right fun z => x ⟨_, z.1⟩)] at r))
    have x := epsilon_spec x
    exact ⟨x.2.wf, by rwa [show W (insert n D) = insert (epsilon (IsNew (· ∈ D) n.1), ou n) (W D) from Finset.ext fun e => (W_ins y e).trans ((or_congr_left ⟨fun z => Prod.ext (z.1.uniq (h <| .inl ·) x) z.2, by rintro rfl; exact ⟨x, rfl⟩⟩).trans mem_insert.symm)] at r⟩
  have st := bun.step (R := fun D => sig.Col (· ∈ D) ∨ R (W D)) (u := u + 1 / 2 ^ 152) (v := v + 4 / 2 ^ 256) (by positivity) (by positivity) ro.1 rp.1 rp.2 (fun D z h => by
      have a : (#(sig.L1 D z) : ℝ) ≤ 3 + 4 * #D := by exact_mod_cast Sig.L1_card wt.hw wt.h0 D z
      have b : (#(W D) : ℝ) ≤ #D := Nat.cast_le.2 (W_card (h <| .inl ·))
      have c := add_le_add (Sig.hit_card wt.hp z (sig.L1 D z)) ((Nat.cast_le.2 (card_le_card_of_injOn (s := {c | R (insert (epsilon (IsNew (· ∈ D) z), ou (z, c)) (W D))}) (Equiv.piCongrRight fun _ => outp z.cv) (fun c m => mf.2 ⟨mem_univ _, (mf.1 m).2⟩) (Equiv.injective _).injOn)).trans (f _ _ (h <| .inr ·)))
      rw [← Nat.cast_add, ← add_mul] at c
      refine le_trans (Nat.cast_le.2 ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (c.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left b hv]) (by positivity)))
      simp only [mem_union, mf, mem_univ, true_and] at m ⊢; exact or_iff_not_imp_left.2 fun g => (k D (z, c) h g m).2) fun D _ y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun x m => mf.2 ⟨mem_univ _, ?_⟩)) (RecursiveVerifier.Tag.Lay.wf_density.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hu).trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : Wf (bun.own (_, x)).1.ct := by_contra fun g => g (k D _ n (fun u => by
        simp only [Sig.L1, Sig.forb, if_neg g, Option.elim_some, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Option.some.inj b); cases u) b).1
      unfold bun own at this; dsimp only at this; split at this <;> exact this
  refine (bun.ideal.bound (by positivity) (by positivity) st ?_ (by simpa using q) A a).trans (le_of_eq (by simp; ring))
  rw [show W ∅ = ∅ from eq_empty_of_forall_notMem fun e m => by simpa using mW.1 m]; simp [Sig.Col, r0]
theorem Rare.imp {Qy Ent} {I : Ideal Qy Ent} {P R : Finset Ent → Prop} {Q b} (i : ∀ D, P D → R D) (h : I.Rare R ∅ Q b) : I.Rare P ∅ Q b := fun β A a => (I.PrC_mono fun ω _ => by
  generalize (∅ : Finset Ent) = D; clear a; induction A generalizing D with | ret => exact i _ | ask q k j => exact Or.imp (i _) (j _ _)).trans (h β A a)
variable {R : Rg} (h : R.Ok) (Q : ℕ)
include h
/-- the step event for the cipher: the proofs -/
theorem step_rare : bun.ideal.Rare (fun D => ¬ R.Step (W D)) ∅ Q (ρ * (Q * (1 / 2 ^ 132 + 2049 / 2 ^ 256 + 1 / 2 ^ 152) + (2049 / 2 ^ 256 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  Rare.imp (fun _ => not_imp_comm.1 (Rg.step_of h)) (lift (by positivity) (by positivity) Sig.not_rb_empty (fun _ x n => by convert RecursiveVerifier.WholeMessageStep.Lay.fwd (by positivity) x n; rfl) Q)
/-- the step event for the cipher: the folds of all ids -/
theorem last_rare : let n : ℝ := #R.ids.toFinset; let v := (2049 + n * 66) / 2 ^ 256; bun.ideal.Rare (fun D => ¬ R.Last (· ∈ W D)) ∅ Q (ρ * (Q * (n * (1 / 2 ^ 184) + v + 1 / 2 ^ 152) + (v + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  Rare.imp (fun _ => not_imp_comm.1 (Rg.last_of h)) (lift (by positivity) (by positivity) (by simp [RecursiveVerifier.WholeMessageStep.Lr.R, Sig.Col]) (fun _ x n => by convert RecursiveVerifier.WholeMessageStep.Lr.fwd (by positivity) x n) Q)
omit h
variable (c : CompiledCircuits.Cf) (D)
/-- the log shows the values of c at the calls it holds; Has: it holds the call u (with all output blocks) -/
def Shows : Prop := ∀ u s, ((own (zi u)).1, s) ∈ D → outp (zi u).cv (s (own (zi u)).2) = let y := c u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2; ⟨cD y.1, cD y.2⟩
def Has (u : Cu) : Prop := ∃ s, ((own (zi u)).1, s) ∈ D
/-- the compression function of a cipher -/
noncomputable def cf (ω : bun.ideal.Ω) : CompiledCircuits.Cf := fun t l k p q => let z := zi (t, l, k, p, q); let y := outp z.cv (ω (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩); (uD y.lo, uD y.hi)
variable {c D}
theorem shows {ω} (g : ∀ e ∈ D, bun.ideal.Gr ω e) : Shows D (cf ω) := fun u s m => by rw [← show bun.cell ω _ = s from g _ m, cell_own]; rfl
theorem own0 {u : Cu} (p : fg (zi u) 3 → u.1 = 0) : own (zi u) = (zi u, 0) := by
  unfold own; split; swap; rfl
  obtain ⟨t, u⟩ := u; cases p (And.left ‹_›); rfl
/-- a log that holds the calls holds their messages -/
theorem holds (s : Shows D c) {e} (w : WB c (Has D) e) : e ∈ W D := by
  obtain ⟨⟨r, z⟩, p⟩ := top_ps w; obtain ⟨y, m⟩ := w.2 _ (.head _); rw [own0 fun _ => z] at m
  refine mW.2 ⟨_, m, ⟨⟨r, z⟩, p.mono ?_⟩, w.1.trans (funext fun j => ?_)⟩
  · rintro _ _ ⟨u, ⟨y, m⟩, q, rfl, rfl⟩; have := s u y m; rw [own0 q] at this m; exact ⟨y, m, congrArg Out.lo this⟩
  unfold xo xof; generalize (top ..).1 = u at *; obtain ⟨_, u⟩ := u; cases z
  have t : (Leaf.n64 j).toNat = j := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  have o : own (zi (Leaf.n64 j, u)) = (zi (0, u), j) := (dif_pos ⟨r, t.trans_lt j.2⟩).trans (Prod.ext rfl (Fin.ext t))
  have := s (Leaf.n64 j, u) y (o ▸ m); rw [o] at this; exact this.symm
#print axioms step_rare
#print axioms last_rare
#print axioms holds
#print axioms shows
end RecursiveGate.CipherLift
