import GyreHelped.Proof.Blame.SimMidInv
import GyreHelped.Proof.Layer.Shamir
/-! # Public blame, simulation: from the engine with rows of its own to the reduction

The run with `hEngine`, on shares of `s₁` by a uniform polynomial, and the reduction's run over the wrapped game, on uniform
shares of the corrupt holders, give the adversary's output and the batches the same law (`mean_hRun_eq_redRun`). In the
reduction's run each message in the wrapped log was bound (`redRun_logged`), and the wrapped game does not stop
(`redRun_going`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open Layer (shamir)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Runs
variable (H : Bytes → Out) (expandA : Rho → Mat) {α : Type}

/-- The parties with `hEngine` serve the adversary's program. -/
def hRun (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    (W H expandA).Prog (α × (State N r × (Hidden × Opened))) :=
  p.serve (parties (fun y => call y) Γ (hEngine Γ Γ.a.2 sh s₁)) ([], (0, fun _ _ => none))

/-- The reduction's parties serve the adversary's program, and the wrapped game's parties, with the true answer under the
key `s`, serve them. -/
def redRun (a : Rho × Mat) (s : Pair) (Γ : Setting N) (held : Fin N → Vec 5 Fq)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    (W H expandA).Prog ((α × (State N r × Kept)) × prep.State) :=
  (p.serve (parties (fun y => call (R := Below H expandA) (Sum.inl y)) Γ (simEngine H expandA Γ held))
    ([], ⟨0, 0, 0, 0, fun _ _ => none⟩)).serve
    (prep.parties (fun y => call y) (W H expandA).hash (PK.of a (image a.2 s)) (prep.trueAnswer H a.2 s))
    Wrapped.Prep.State.empty

/-- The world's calls, as programs with no calls. -/
def upW : (y : (W H expandA).Q) → Plain ((W H expandA).R y) := fun y => call (R := (W H expandA).R) y

theorem law_redRun (a : Rho × Mat) (s : Pair) (Γ : Setting N) (held : Fin N → Vec 5 Fq)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    law (redRun H expandA a s Γ held p) =
      (lawWith (fun x z => law (parties (upW H expandA) Γ (mEngine H expandA a s Γ held) x z)) p
        ([], ⟨0, 0, 0, 0, fun _ _ => none⟩, Wrapped.Prep.State.empty)).map fun v => ((v.1, v.2.1, v.2.2.1), v.2.2.2) := by
  have e1 : redRun H expandA a s Γ held p = (p.serve (parties (fun y => call (R := Below H expandA) (Sum.inl y)) Γ
      (simEngine H expandA Γ held)) ([], ⟨0, 0, 0, 0, fun _ _ => none⟩)).serve (wHost H expandA a s)
      Wrapped.Prep.State.empty := rfl
  rw [e1, serve_serve_pair, LowerBounds.Exact.law_map, Layer.law_serve]
  have e2 := lawWith_abs (h := fun x z => law (parties (upW H expandA) Γ (mEngine H expandA a s Γ held) x z))
    (fun z : State N r × (Kept × prep.State) => ((z.1, z.2.1), z.2.2))
    (h' := fun x u => law ((fun v => (v.1.1, v.1.2, v.2)) <$> (parties (fun y => call (R := Below H expandA) (Sum.inl y)) Γ
      (simEngine H expandA Γ held) x u.1).serve (wHost H expandA a s) u.2)) (fun x z => by
      rw [mEngine, ← parties_over (wHost H expandA a s) (simEngine H expandA Γ held) _
        (fun y => call (R := Below H expandA) (Sum.inl y)) (upW H expandA) (fun y _ => y.elim)
        (simLoad_serve H expandA a s Γ held) Γ x z.1 z.2.1 z.2.2]
      simp only [LowerBounds.Exact.law_map, PMF.map_comp]
      rfl) p ([], ⟨0, 0, 0, 0, fun _ _ => none⟩, Wrapped.Prep.State.empty)
  rw [← e2, PMF.map_comp]
  rfl
end Runs

section Fixed
variable (expandA : Rho → Mat) {s : Pair} {Γ : Setting N} (ht : Γ.t = image Γ.a.2 s) (held : Fin N → Vec 5 Fq) {α : Type}
  (p : Prog ((W Γ.H expandA).Q ⊕ Ask N r) (Two (W Γ.H expandA).R Ask.Reply) α)
include ht

theorem keep_jinv (x : (W Γ.H expandA).Q ⊕ Ask N r) (z : State N r × JState) (hz : JInv Γ s z.1 z.2) :
    ∀ v ∈ (law (parties (upW Γ.H expandA) Γ (jEngine Γ.H expandA Γ.a s Γ held) x z)).support, JInv Γ s v.2.1 v.2.2 :=
  leaves_law' (parties_jinv expandA held ht _ x z.1 z.2 hz)

/-- With the same shares, the two runs give the output and the batches the same law. -/
theorem mean_hRun_held (g : α → State N r → ℝ≥0∞) :
    mean (law (hRun Γ.H expandA Γ held (modq s.1) p)) (fun v => g v.1 v.2.1) =
      mean (law (redRun Γ.H expandA Γ.a s Γ held p)) fun v => g v.1.1 v.1.2.1 := by
  have e : law (hRun Γ.H expandA Γ held (modq s.1) p) = lawWith (fun x z => law (parties (upW Γ.H expandA) Γ
      (hEngine (Q := Empty) (R := fun _ => Unit) Γ Γ.a.2 held (modq s.1)) x z)) p ([], (0, fun _ _ => none)) :=
    Layer.law_serve (parties (upW Γ.H expandA) Γ (hEngine (Q := Empty) (R := fun _ => Unit) Γ Γ.a.2 held (modq s.1))) p _
  rw [e, law_redRun, mean_map,
    mean_engines (upW Γ.H expandA) (fun z => JInv Γ s z.1 z.2) (keep_jinv expandA ht held)
      (fun z hz => callsOK_fill expandA held ht hz) p (jinv_start Γ s) (PMF.pure_map _ _) g,
    mean_engines (upW Γ.H expandA) (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun z _ => callsOK_forget Γ.H expandA Γ.a s Γ held z.1 z.2) p
      (e' := (([], 0), ⟨0, 0, 0, 0, fun _ _ => none⟩, Wrapped.Prep.State.empty)) trivial rfl g]

/-- **Each message in the wrapped log was bound**: some batch has every honest signer's signature on a binding of it. -/
theorem redRun_logged_of : ∀ v ∈ (law (redRun Γ.H expandA Γ.a s Γ held p)).support, ∀ m ∈ v.2.log.map Prod.fst,
    ∃ B ∈ v.1.2.1, ∃ β : Binding, β.msg = m ∧ B.Bound Γ β := by
  intro v hv
  rw [law_redRun, PMF.mem_support_map_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hk := Layer.lawWith_kernel
    (h := fun x z => law (parties (upW Γ.H expandA) Γ (mEngine Γ.H expandA Γ.a s Γ held) x z))
    (h' := fun x z => law (parties (upW Γ.H expandA) Γ (jEngine Γ.H expandA Γ.a s Γ held) x z))
    (fun z : State N r × JState => PMF.pure (z.1, z.2.2)) (fun _ => True) (fun _ _ _ _ _ => trivial) (fun x z _ => by
      have hk := parties_kstep (upW Γ.H expandA) (callsOK_forget Γ.H expandA Γ.a s Γ held z.1 z.2) x
      unfold KStep at hk
      simp only [PMF.pure_bind, PMF.pure_map] at hk ⊢
      exact hk) p (t := ([], ([], 0), ⟨0, 0, 0, 0, fun _ _ => none⟩, Wrapped.Prep.State.empty)) trivial
  rw [PMF.pure_bind] at hk
  rw [hk, PMF.mem_support_bind_iff] at hw
  obtain ⟨u, hu, hw⟩ := hw
  rw [PMF.pure_map, PMF.mem_support_pure_iff] at hw
  subst hw
  exact (lawWith_inv (Inv := fun z : State N r × JState => JInv Γ s z.1 z.2) (keep_jinv expandA ht held) p
    (jinv_start Γ s) u hu).logged
end Fixed

section Shares
variable {Q : Type} {R : Q → Type}

/-- `hEngine` reads the shares of the corrupt holders alone. -/
theorem hEngine_congr (Γ : Setting N) (A : Mat) {sh sh' : Fin N → Vec 5 Fq} (h : ∀ j ∈ Γ.C, sh j = sh' j) (s₁ : Vec 5 Fq) :
    hEngine (Q := Q) (R := R) (r := r) Γ A sh s₁ = hEngine Γ A sh' s₁ := by
  have e : ∀ (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (δ : Fin N → Vec 5 Fq),
      (fun j => if j ∈ S \ Γ.C then δ j else (loadPub S sg co sh).delta j) =
        fun j => if j ∈ S \ Γ.C then δ j else (loadPub S sg co sh').delta j := fun S sg co δ => by
    funext j
    split
    · rfl
    · rename_i hj
      simp only [loadPub]
      split
      · rename_i hS; rw [h j (by by_contra hC; exact hj (mem_sdiff.2 ⟨hS, hC⟩))]
      · rfl
  unfold hEngine
  simp only [e]
  rfl

theorem map_restrict (C : Finset (Fin N)) :
    (unif (Fin N → Vec 5 Fq)).map (fun h (j : C) => h j.1) = unif (C → Vec 5 Fq) :=
  Layer.map_unif_onto (AddMonoidHom.mk' (fun (h : Fin N → Vec 5 Fq) (j : C) => h j.1) fun _ _ => rfl)
    fun y => ⟨fun j => if hj : j ∈ C then y ⟨j, hj⟩ else 0, funext fun j => dif_pos j.2⟩

/-- A value that reads the shares of fewer than `T` holders alone has the same mean under a uniform polynomial of degree
`T - 1` as under uniform shares. -/
theorem mean_shares (hN : N < q) {T : ℕ} {C : Finset (Fin N)} (hC : #C < T) (secret : Vec 5 Fq)
    {F : (Fin N → Vec 5 Fq) → ℝ≥0∞} (hF : ∀ sh sh', (∀ j ∈ C, sh j = sh' j) → F sh = F sh') :
    mean (unif (Fin (T - 1) → Vec 5 Fq)) (fun coef => F (shamir secret coef)) = mean (unif (Fin N → Vec 5 Fq)) F := by
  let G : (C → Vec 5 Fq) → ℝ≥0∞ := fun y => F fun j => if hj : j ∈ C then y ⟨j, hj⟩ else 0
  have hG : ∀ sh, F sh = G fun j => sh j.1 := fun sh => hF _ _ fun j hj => by rw [dif_pos hj]
  simp only [hG]
  rw [← mean_map (unif _) (fun coef (j : C) => shamir secret coef j.1) G, Layer.shares_uniform hN (by omega),
    ← map_restrict, mean_map]
  exact mean_congr _ fun sh _ => (hG sh).symm
end Shares

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair) (T : ℕ) (C : Finset (Fin N)) {α : Type}

/-- **The run with `hEngine` and the reduction's run give the output and the batches the same law.** -/
theorem mean_hRun_eq_redRun (hN : N < q) (hC : #C < T)
    (rest : (Fin N → Option (Vec 5 Fq)) → Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α)
    (g : α → State N r → ℝ≥0∞) :
    mean (unif (Fin (T - 1) → Vec 5 Fq)) (fun coef =>
      mean (law (hRun H expandA ⟨H, a, image a.2 s, T, C⟩ (shamir (modq s.1) coef) (modq s.1)
        (rest fun j => if j ∈ C then some (shamir (modq s.1) coef j) else none))) fun v => g v.1 v.2.1) =
    mean (unif (Fin N → Vec 5 Fq)) fun held =>
      mean (law (redRun H expandA a s ⟨H, a, image a.2 s, T, C⟩ held
        (rest fun j => if j ∈ C then some (held j) else none))) fun v => g v.1.1 v.1.2.1 := by
  rw [mean_shares hN hC (modq s.1) (F := fun sh => mean (law (hRun H expandA ⟨H, a, image a.2 s, T, C⟩ sh (modq s.1)
    (rest fun j => if j ∈ C then some (sh j) else none))) fun v => g v.1 v.2.1) fun sh sh' h => by
      have e : (fun j => if j ∈ C then some (sh j) else none) = fun j => if j ∈ C then some (sh' j) else none :=
        funext fun j => by split; rw [h j ‹_›]; rfl
      simp only [hRun, e, hEngine_congr ⟨H, a, image a.2 s, T, C⟩ a.2 h]]
  exact mean_congr _ fun held _ => mean_hRun_held (Γ := ⟨H, a, image a.2 s, T, C⟩) expandA rfl held _ g

/-- **Each message in the wrapped log was bound.** -/
theorem redRun_logged (held : Fin N → Vec 5 Fq)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    ∀ v ∈ (law (redRun H expandA a s ⟨H, a, image a.2 s, T, C⟩ held p)).support, ∀ m ∈ v.2.log.map Prod.fst,
      ∃ B ∈ v.1.2.1, ∃ β : Binding, β.msg = m ∧ B.Bound ⟨H, a, image a.2 s, T, C⟩ β :=
  redRun_logged_of (Γ := ⟨H, a, image a.2 s, T, C⟩) expandA rfl held p

theorem wHost_going (x : (W H expandA).Q ⊕ prep.Ask) (w : prep.State)
    (hw : w.stopped = false ∧ ∀ y ∈ w.attempts, y.stops = false) :
    Leaves (fun v => v.2.stopped = false ∧ ∀ y ∈ v.2.attempts, y.stops = false) (wHost H expandA a s x w) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | nonce k => exact fun _ => hw
  | attempt n u msg =>
    simp only [wHost, Wrapped.Prep.parties]
    split
    · split
      · exact hw
      · refine fun o => ⟨hw.1, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact hw.2 y hy
        · rw [List.mem_singleton] at hy; subst hy; rfl
    · exact hw
  | reveal i =>
    simp only [wHost, Wrapped.Prep.parties]
    split
    · rename_i t ht
      split
      · split
        · exact ⟨by simp [hw.1, hw.2 t (List.mem_of_getElem? ht)], hw.2⟩
        · exact hw
      · exact hw
    · exact hw

/-- **The wrapped game does not stop** in the reduction's run. -/
theorem redRun_going (Γ : Setting N) (held : Fin N → Vec 5 Fq)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    ∀ v ∈ (law (redRun H expandA a s Γ held p)).support, v.2.stopped = false := fun v hv =>
  (leaves_law' (leaves_serve_inv (I := fun w : prep.State => w.stopped = false ∧ ∀ y ∈ w.attempts, y.stops = false)
    (wHost H expandA a s) (wHost_going H expandA a s) _ Wrapped.Prep.State.empty
    ⟨rfl, fun _ h => by simp [Wrapped.Prep.State.empty] at h⟩) v hv).1
end Top

end GyreHelped.Blame
