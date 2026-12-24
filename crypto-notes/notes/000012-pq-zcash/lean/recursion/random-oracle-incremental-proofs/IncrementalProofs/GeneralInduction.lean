import IncrementalProofs.BatchStreamDepth
/-! Streamability with depth and size: the general step, the induction, the root. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
namespace Sys
variable {S : Sys K Cf Cq} {I : Type} [Module.Finite K Cf] [MsgSpace K Cf] {j0 dk sk NK : ℕ} {c0 : I → Cf}

/-- what the split into folded prefix and rest preserves -/
structure Inv (dk sk : ℕ) {Pre : Type} {k n : ℕ} {σ : Pre × S.R (k+1) ≃ S.R (n+1)} {τ : Pre × S.R k ≃ S.R n}
    (Λ : S.Lift σ σ) (Λ' : S.Lift τ σ) (wt : Pre → K) : Prop where
  x1 : ∀ f φ, φ.X dk sk → (Λ f φ).X dk sk
  x2 : ∀ f φ, φ.X dk sk → (Λ' f φ).X dk sk
  u1 : ∀ ph, Undo K dk sk 1 ph → Undo K dk sk 1 fun z => σ ((σ.symm z).1, ph (σ.symm z).2)
  u2 : ∀ ph, Undo K dk sk 1 ph → Undo K dk sk 1 fun z => σ ((τ.symm z).1, ph (τ.symm z).2)
  o : OpR K dk sk 0 (fun z => (σ.symm z).2) fun z => wt (σ.symm z).1
  t1 : ∀ W, Tens k W → Tens n fun z => wt (τ.symm z).1 * W (τ.symm z).2
  t2 : ∀ (a : S.R (k+1) → K) (g : S.R (k+1) → S.R k),
    (∀ W, Tens k W → Tens (k+1) fun p => a p * W (g p)) →
    ∀ W, Tens n W → Tens (n+1) fun z => a (σ.symm z).2 * W (τ ((σ.symm z).1, g (σ.symm z).2))

theorem Inv.unit (k : ℕ) : Inv dk sk (Lift.unit S (k+1) (k+1)) (Lift.unit S k (k+1)) fun _ => 1 where
  x1 _ _ h := h
  x2 _ _ h := h
  u1 _ h := h
  u2 _ h := h
  o := ⟨0, by omega, Nx.refl, PF.const 1⟩
  t1 W h := by simp only [one_mul]; exact h
  t2 _ _ h := h
theorem Inv.shift {Pre : Type} {k n : ℕ} {σ : Pre × S.R (k+1+1) ≃ S.R (n+1)} {τ : Pre × S.R (k+1) ≃ S.R n}
    {Λ : S.Lift σ σ} {Λ' : S.Lift τ σ} {wt : Pre → K} (h : Inv dk sk Λ Λ' wt) (r : Fin S.lam → K) :
    Inv dk sk Λ.shift Λ'.shift fun J => wt J.1 * eqw r J.2 where
  x1 _ _ x := h.x1 _ _ x.up
  x2 _ _ x := h.x2 _ _ x.up
  u1 _ x := h.u1 _ x.up
  u2 _ x := h.u2 _ x.up
  o := by
    obtain ⟨c, hc, a, b⟩ := h.o
    exact ⟨c + S.lam, by rw [bits] at hc; omega, a.comp (bR_snd.pull fun z => (σ.symm z).2),
      b.mul ((pf_eqw r).comp (fun z => (σ.symm z).2) a)⟩
  t1 W x := by
    have := h.t1 (fun p => eqw r p.1 * W p.2) ⟨fun i => ln (r i), W, x, fun _ => rfl⟩
    simp only [← mul_assoc] at this; exact this
  t2 a g x := h.t2 (fun p => a p.2) (fun p => (p.1, g p.2)) fun W ⟨θ, W', y, e⟩ =>
    ⟨θ, _, x W' y, fun p => (congrArg (a p.2 * ·) (e (p.1, g p.2))).trans (mul_left_comm _ _ _)⟩

theorem rt_fld {Pre : Type} [Fintype Pre] {k n N v : ℕ} {σ : Pre × S.R k ≃ S.R n} {wt : Pre → K}
    (o : OpR K dk sk 0 (fun z => (σ.symm z).2) fun z => wt (σ.symm z).1) {M : I → S.R n → S.Mv}
    (h : S.RTs j0 dk sk c0 N v M) : S.RTs j0 dk sk c0 N v fun i => fld σ wt (M i) :=
  h.op o fun i y => by
    rw [← σ.sum_comp, Fintype.sum_prod_type]; simp [fld]

variable (X : S.HX j0 dk sk NK)
include X
theorem HX.stage {n v : ℕ} (hA : S.A < n) (hn : n < j0) {f : I → S.R (n+1) → S.Mv}
    (hf : S.RTs j0 dk sk c0 (S.L+1) v f) (hv : v + 1 ≤ S.l ^ 2) {χ' : I → Fin S.Del → S.Mv}
    {W0 W1 : S.R (n+1) → K} (t0 : Tens _ W0) (t1 : Tens _ W1) {z0 z1 : I → S.Mv}
    (hm : ∀ i, Meets (S.α (n+1)) (χ' i) (W0, z0 i) (W1, z1 i) (f i)) :
    X.Fm c0 (fun o => ∃ κ c W, ∃ χ : I → _, ∃ z : I → _, (o = fun i => (κ, c, χ i, (W, z i))) ∧
      Tens n W ∧ ∀ i, StP (f i) (o i)) fun i => S.stage n (χ' i) (W0, z0 i) (W1, z1 i) := by
  have hl : n < S.l := hn.trans_le X.hj
  refine .coin _ _ fun κ => ?_
  have hs : S.RTs j0 dk sk c0 (S.L+1) (v+1) fun i (p : S.R (n+1)) => S.slices κ (f i) p.2 p.1 :=
    hf.undo (undo_perm _ (X.kap n hl κ))
  have hχ := (X.msg hs hv (J := Blk S.lam × Fin S.Del)
    (by rw [Fintype.card_prod, Fintype.card_congr S.num]; simpa using X.n3)
    (fun j => (pf_eqw (bv j.1)).mul ((pf_pow n j.2).comp (fun p : S.R (n+1) => p.2) bR_snd))
    (le_trans (Nat.add_le_add_left (X.lg hA) _) (bits_mono (n := n+1) hn))).map
    (M' := Blk S.lam → Fin S.Del → S.Mv)
    (LinearMap.pi fun j => LinearMap.pi fun b => LinearMap.proj (j, b))
  refine Fam.msg _ _ (fun i => cols (syn (S.α n) S.Del _) _ (S.slices κ (f i))) (.lin _ _ ?_)
    (.coin _ _ fun μ => Fam.bind (X.lin' hs hv (X.H.adm_st hA hl κ W0 W1 μ) ?_ fun i => ?_) ?_)
  · convert hχ using 2 with i
    funext j b
    refine Eq.trans ?_ (Fintype.sum_prod_type_right (fun p : Blk S.lam × S.R n =>
      (eqw (bv j) p.1 * S.α n p.2 ^ (b : ℕ)) • S.slices κ (f i) p.2 p.1)).symm
    simp [eqw_bv, cols, syn_apply]
  · exact (Nx.comp (X.kinv n hl κ) (((X.mle hn t0).add (((X.mle hn t1).add
      ((X.synx (by omega) hn μ).smul μ)).smul μ)).pull (S.kinvx n κ).fx)).mono le_rfl (by omega)
  · refine (ip_mix κ (W0, z0 i) (W1, z1 i) μ _).trans ?_
    rw [unsl_slices, (hm i).1, (hm i).2.1, (hm i).2.2]
  · rintro _ ⟨r, rfl⟩
    exact .ret _ ⟨κ, r.1, eqn n r.2, _, _, rfl, tens_eqn _ _, fun i =>
      ⟨syn_ext _ _ _ _, (ip_succ r fun p => S.slices κ (f i) p.2 p.1).symm, holds_zero _⟩⟩

theorem HX.inner {j n t : ℕ} {sub : S.BatchT (j+1) n} (hs : X.BF c0 sub)
    (ht : t + (j+1) = j0) (s : ℕ) : ∀ (Pre : Type) [Fintype Pre] σ τ Λ Λ' wt
    (c : Ch K S.dx S.lam t (n+1)) (χ' : I → _) W0 W1 (z0 z1 : I → _) x, tab c0 c (j+1) = x → S.A + s ≤ n →
    Inv dk sk Λ Λ' wt → c.X dk sk → c.len + s + 1 ≤ (t - n) * S.l → Tens _ W0 → Tens _ W1 →
    (∀ i, Meets (S.α _) (χ' i) (W0, z0 i) (W1, z1 i) (fld σ wt fun z => S.Mrow j (x i z))) →
    X.Fm c0 (fun o => ∃ f φ W, ∃ z : I → _, (o = fun i => ⟨f, φ, W, z i⟩) ∧ φ.X dk sk ∧ Tens _ W ∧
      ∀ i, ip (fun y => W (f y)) (x i) = z i)
      fun i => S.inner sub s Pre σ τ Λ Λ' wt c (χ' i) (W0, z0 i) (W1, z1 i) := by
  have hj := X.hj
  induction s with
  | zero =>
      intro Pre _ σ τ Λ Λ' wt c χ' W0 W1 z0 z1 x hx h1 iv hc hl _ _ hm
      have := c.le
      have hl' := X.len ht hl
      have hM : S.RTs j0 dk sk c0 (S.L+1) c.len fun i z => S.Mrow j (x i z) := hx ▸ X.rtM ht hc
      have hv : ∀ i, S.Valid (j+1) (x i) := hx ▸ tab_valid c
      refine Fam.bind (P := fun o => ∃ h ρ, o = fun i => (h, ρ, ip (eqn _ ρ) fun y =>
        (fld σ wt fun z => S.Mrow j (x i z)) (S.hh h y, y))) ?_ ?_
      · exact Fam.msg _ _ _ (X.table (rt_fld iv.o hM) (by omega) le_rfl) (Fam.check (fun i => (hm i).2)
          (.coin _ _ fun μ => Fam.check (fun i => by rw [funext (synx_bvn _ μ), ip_syn, (hm i).1])
            (.coin _ _ fun h => .coin _ _ fun ρ => .ret _ ⟨h, ρ, rfl⟩)))
      rintro _ ⟨h, ρ, rfl⟩
      have hh := X.hx (by omega) h
      refine Fam.bind (hs t (c.snoc (Nat.le_succ n) (S.phH σ τ h) (Λ' _ (S.hx h).graph))
        (fun z => wt (τ.symm z).1 * eqn S.A ρ (τ.symm z).2)
        (fun i => ip (eqn S.A ρ) fun y => (fld σ wt fun z => S.Mrow j (x i z)) (S.hh h y, y)) none
        (fun i z => x i (S.phH σ τ h z)) (hx ▸ tab_snoc c _ _ _) ht
        ⟨hc, iv.x2 _ _ hh.graph, iv.u2 _ (undo_graph hh)⟩ hl (iv.t1 _ (tens_eqn _ ρ)) (fun _ e => nomatch e)
        fun i => ⟨fun _ => hv i _, (fun _ e => nomatch e),
          ip_phH σ τ h wt (eqn _ ρ) fun z => S.Mrow j (x i z)⟩) ?_
      rintro _ ⟨r, rfl⟩
      exact .ret _ ⟨_, Λ _ (S.hx h).shear,
        fun z => eqw 0 (σ.symm z).2.1 * eqn n r (τ ((σ.symm z).1, (σ.symm z).2.2)),
        fun i => ip (eqn n r) fun z => x i (S.phH σ τ h z), rfl, iv.x1 _ _ hh.shear,
        iv.t2 (fun p => eqw 0 p.1) (fun p => p.2) (fun W w => ⟨fun _ => ln 0, W, w, fun _ => rfl⟩) _
          (tens_eqn n r), fun i => ip_back' σ τ h (eqn n r) (x i)⟩
  | succ s ih =>
      intro Pre _ σ τ Λ Λ' wt c χ' W0 W1 z0 z1 x hx h1 iv hc hl t0 t1 hm
      have := c.le
      have hl' := X.len ht hl
      have hM : S.RTs j0 dk sk c0 (S.L+1) c.len fun i z => S.Mrow j (x i z) := hx ▸ X.rtM ht hc
      have hX : S.RTs j0 dk sk c0 (S.L+1) c.len x := hx ▸ X.rtx ht hc
      refine Fam.bind (X.stage (by omega) (by omega) (rt_fld iv.o hM) (by omega) t0 t1 hm) ?_
      rintro _ ⟨κ, r, W, χ, z, rfl, tW, ho⟩
      have un := iv.u1 _ (undo_perm _ (X.kap _ (by omega) κ))
      refine Fam.bind (ih _ _ _ Λ.shift Λ'.shift (fun J => wt J.1 * eqw r J.2)
        (c.snoc le_rfl (S.phK σ κ).toEmbedding (Λ _ (S.kinvx _ κ))) χ W 0 z (fun _ => 0)
        (fun i z => x i (S.phK σ κ z)) (hx ▸ tab_snoc c _ (S.phK σ κ).toEmbedding _) (by omega)
        (iv.shift r) ⟨hc, iv.x1 _ _ (X.kinv _ (by omega) κ), un⟩
        (by show c.len + 1 + s + 1 ≤ _; omega) tW (tens_zero _) fun i => ?_) ?_
      · have := ho i; unfold StP at this; rw [fold_fld] at this; exact this
      rintro _ ⟨f, φ, W', z', rfl, xφ, tW', ho'⟩
      refine Fam.bind (X.lin' (u := fun i z => x i (S.phK σ κ z)) (hX.undo un) (by omega)
        (X.H.adm_c (by omega) φ W') ((X.mlec (by omega) tW' xφ).mono le_rfl (by omega)) ho') ?_
      rintro _ ⟨r', rfl⟩
      exact .ret _ ⟨_, Λ _ (S.kapx _ κ), eqn (n+1) r',
        fun i => ip (eqn (n+1) r') fun y => x i (S.phK σ κ y), rfl, iv.x1 _ _ (X.kap _ (by omega) κ),
        tens_eqn _ _, fun i => ip_equiv (S.phK σ κ) _ (x i)⟩

theorem HX.general {j r : ℕ} {prev : S.BatchT j (S.A+r+1+1)} {sub : S.BatchT (j+1) (S.A+r)}
    (hp : X.BF c0 prev) (hs : X.BF c0 sub) : X.BF c0 (S.general r prev sub) := by
  intro t c W z Γ x hx ht hc hl tW hΓ hg
  subst hx
  have := c.le
  have hj := X.hj
  have hl' := X.len ht hl
  have hM := X.rtM (c0 := c0) ht hc
  have hL := X.H.hL
  refine Fam.msg _ _ (fun i => syn (S.α _) S.Del _ fun y => S.Mrow j (tab c0 c (j+1) i y))
    (.lin _ _ (X.msg hM hl' (by
      simpa using le_trans (Nat.le_mul_of_pos_left _ (by omega)) X.n3) (pf_pow _)
      ((X.lg (by omega)).trans hM.1))) (Fam.bind (P := fun o => ∃ ρ, o = fun i =>
      (eqn _ ρ, ip (eqn _ ρ) fun y => S.Mrow j (tab c0 c (j+1) i y))) ?_ ?_)
  · refine Fam.bind (X.prev hp ht c hc hl Γ hΓ fun i => (hg i).2.1) ?_
    rintro _ ⟨ρ, rfl⟩
    exact Fam.msg _ _ _ (.lin _ _ ((X.msg hM hl' (J := Unit) X.B.h1
      (fun _ => pf_tens (tens_eqn _ ρ.2)) hM.1).map (LinearMap.proj ())))
      (Fam.check (fun i => ip_plusT ρ _) (.ret _ ⟨ρ.2, rfl⟩))
  rintro _ ⟨ρ, rfl⟩
  refine Fam.bind (X.inner hs ht r _ _ _ _ _ _ _ _ _ _ _ _ _ rfl le_rfl (Inv.unit _) hc (by
    rw [show t - (S.A + r) = t - (S.A + r + 1) + 1 by omega, Nat.succ_mul]; omega)
    (tens_eqn _ ρ) tW fun i => ?_) ?_
  · have hf : ∀ M : S.R (S.A+r+1) → S.Mv,
        fld (Pre := Unit) (Equiv.punitProd _) (fun _ => (1:K)) M = M := fun M => by
      funext y; simp [fld]
    rw [hf]; exact ⟨rfl, rfl, (hg i).2.2⟩
  rintro _ ⟨f, φ, W', z', rfl, xφ, tW', ho⟩
  refine .coin K _ fun μ => X.lin' (X.rtx ht hc) hl' (X.H.adm_last (by omega) (by omega) φ W' μ)
    (((X.mlec (by omega) tW' xφ).add (((X.synx (by omega) (by omega) μ).smul μ).mono
      (Nat.le_add_left _ _) le_rfl)).mono le_rfl (by omega)) fun i => ?_
  rw [ip_add, ip_smul, ip_syn, ← syn_dd]
  simp only [dd_M X.H]
  exact congrArg (· + _) (ho i)

theorem HX.upper {j : ℕ} {prev : ∀ n, S.BatchT j n} (hp : ∀ n, X.BF c0 (prev n)) (r) :
    X.BF c0 (S.upper prev r) := by
  induction r with
  | zero => exact X.small le_rfl (hp _)
  | succ r ih => exact X.general (hp _) ih
theorem HX.cast {j n n' : ℕ} (h : n = n') {b : S.BatchT j n} (hb : X.BF c0 b) :
    X.BF c0 (h ▸ b : S.BatchT j n') := by subst h; exact hb
theorem HX.batch (j) : ∀ n, X.BF c0 (S.batch j n) := by
  induction j with
  | zero => exact X.base
  | succ j ih =>
    intro n
    rw [Sys.batch]; split_ifs with h
    · exact X.small (by omega) (ih _)
    · exact X.cast _ (X.upper ih _)

/-- streamability with bounds: weights of depth (l²+1) dk + ceil(lg m) + 2 -/
theorem rootT_famX (c : I → Cf) (w : Option ((Fin (bits S.lam j0) → Bool) → K))
    (hw : ∀ w', w = some w' → TensTh j0 0 (S.thB j0 w')) :
    Fam (StrmX K S.qt (fun i (t : Fin (bits S.lam j0) → Bool) =>
        ((1:K), S.F^[IncrementalProofs.num t] (c i), S.F^[IncrementalProofs.num t + 1] (c i)))
        ((S.l ^ 2 + 1) * dk + Nat.clog 2 (bits S.lam j0) + 2)
        ((S.L + 1) * NK * ((2 * bits S.lam j0 + 1) * S.l ^ 2 * sk + sk + 5 * bits S.lam j0 + 2))
        ((S.L + 1) * NK)) (fun _ => True)
      fun i => S.rootT j0 (w.map fun w =>
        (w, ∑ t, w t • (S.F^[IncrementalProofs.num t] (c i), S.F^[IncrementalProofs.num t + 1] (c i)))) (c i, S.F^[S.L ^ j0] (c i)) := by
  have ht : tab c (Ch.nil : Ch K S.dx S.lam 0 0) j0 = fun i _ => (c i, S.F^[S.L ^ j0] (c i)) :=
    funext fun i => funext fun y => by
      have : IncrementalProofs.num (toB 0 ((Ch.nil : Ch K S.dx S.lam 0 0).io y)) = 0 := rfl
      simp [tab, this]
  have := X.batch (c0 := c) j0 0 0 .nil 0 (fun _ => 0) (w.map fun w => (S.thB j0 w, fun i =>
    ∑ t, w t • (S.F^[IncrementalProofs.num t] (c i), S.F^[IncrementalProofs.num t + 1] (c i)))) _ ht (by omega) trivial (Nat.zero_le _)
    trivial (fun g e => by cases w <;> cases e; exact hw _ rfl) fun i => by
      refine (good_zero j0 0 _ _).2 ⟨fun _ => rfl, ?_⟩
      cases w <;> simp [GamOk, gam, gsum_thB]
  have e : ∀ i, gam (w.map fun w => (S.thB j0 w, fun i =>
      ∑ t, w t • (S.F^[IncrementalProofs.num t] (c i), S.F^[IncrementalProofs.num t + 1] (c i)))) i = (w.map fun w =>
        (w, ∑ t, w t • (S.F^[IncrementalProofs.num t] (c i), S.F^[IncrementalProofs.num t + 1] (c i)))).map
        fun g => (S.thB j0 g.1, g.2) := fun i => by cases w <;> rfl
  simp only [e] at this
  rw [show (S.l ^ 2 + 1) * dk + Nat.clog 2 (bits S.lam j0) + 2 = X.B.DD by simp only [Bd.DD, HX.B]; ring,
    show (S.L + 1) * NK * ((2 * bits S.lam j0 + 1) * S.l ^ 2 * sk + sk + 5 * bits S.lam j0 + 2) = X.B.SS by
      simp only [Bd.SS, HX.B]; ring]
  refine Fam.bind this ?_
  rintro _ ⟨r, rfl⟩
  refine Fam.check (fun i => ?_) (.ret (fun _ => ()) trivial)
  show _ = ∑ _y : Unit, (1:K) • _
  simp
#print axioms rootT_famX
end Sys
end IncrementalProofs
