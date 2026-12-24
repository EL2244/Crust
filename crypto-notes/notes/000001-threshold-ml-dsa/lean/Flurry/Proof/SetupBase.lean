import Flurry.Proof.SetupPlan
import Flurry.Proof.StrongTwin
import Flurry.Proof.PathsEarlyMove
import Flurry.Proof.BaseVia
import Common.Tools.Prog
/-! # The full game at fixed oracles

`At p μ` says that the program `p` on `H`, with the protocol's hash as a private oracle, has the distribution `μ g` at each
fixed pair of oracles `g`. Bounds at each `g` lift to probabilities. At fixed oracles a run of the game is a run of the
adversary against one kernel, on the desk, the states of the parties and the state of whatever does the lasting steps. -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong MeasureTheory
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}
  {Z α β τ ι : Type} {V : Z → Type}

/-! ## Programs at fixed oracles -/
abbrev Ora (G : Setting) := (z : Bytes ⊕ GIn G) → Low G z
/-- The hash H of the pair of oracles. -/
def Ora.h (g : Ora G) : Bytes → Out := fun y => g (.inl y)
/-- A program on H alone, at the oracles g. -/
abbrev onH (g : Ora G) (p : P α) : PMF α := fixed (V := fun _ => Out) g.h p
def At (p : P α) (μ : Ora G → PMF α) : Prop := ∃ q : Prog (Bytes ⊕ GIn G) (Low G) α, p = aside GIn.law q ∧ ∀ g, fixed g q = μ g
theorem fixed_inl (g : Ora G) (p : P α) : fixed g (p.via (R' := Low G) fun y => call (Sum.inl y)) = onH g p :=
  fixed_via (fun _ => rfl)  p
theorem aside_front {Z' : Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (p : Prog Z V α)
    (f : α → Prog (Z ⊕ Z') (Two V V') β) :
    aside ν ((p.via fun z => call (Sum.inl z)) >>= f) = p >>= fun a => aside ν (f a) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem aside_back {Z' : Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (q : Prog (Z ⊕ Z') (Two V V') α)
    (k : α → Prog Z V β) : aside ν (q >>= fun a => (k a).via fun z => call (Sum.inl z)) = aside ν q >>= k := by
  simp only [aside, serve_seq, Paths.keeps_via, _root_.map_bind, Functor.map_map, bind_map_left]
  exact congrArg _ (funext fun r => id_map _)
theorem At.plain (p : P α) : At (G := G) p fun g => onH g p :=
  ⟨p.via fun y => call (Sum.inl y), (aside_back GIn.law (pure ()) fun _ => p).symm, fun g => fixed_inl g p⟩
theorem At.front (p : P α) {f : α → P β} {μ : α → Ora G → PMF β} (h : ∀ a, At (f a) (μ a)) :
    At (p >>= f) fun g => (onH g p).bind (μ · g) := by
  choose q e e' using h
  exact ⟨(p.via fun y => call (Sum.inl y)) >>= q, by rw [aside_front]; exact congrArg _ (funext e),
    fun g => by rw [fx_bind, fixed_inl]; exact congrArg _ (funext fun a => e' a g)⟩
theorem At.back {p : P α} {μ : Ora G → PMF α} (h : At p μ) (k : α → P β) :
    At (p >>= k) fun g => (μ g).bind fun a => onH g (k a) := by
  obtain ⟨q, rfl, e⟩ := h
  exact ⟨q >>= fun a => (k a).via fun y => call (Sum.inl y), (aside_back ..).symm,
    fun g => by rw [fx_bind, e]; exact congrArg _ (funext fun a => fixed_inl g _)⟩
theorem At.congr {p : P α} {μ μ' : Ora G → PMF α} (h : At p μ) (e : ∀ g, μ g = μ' g) : At p μ' := funext e ▸ h
/-- A bound at each fixed pair of oracles holds for the probabilities. -/
theorem At.le_sum {p : P Prop} {μ : Ora G → PMF Prop} (h : At p μ) (s : Finset ι) {p' : ι → P Prop}
    {μ' : ι → Ora G → PMF Prop} (h' : ∀ i, At (p' i) (μ' i)) (le : ∀ g, mean (μ g) ind ≤ ∑ i ∈ s, mean (μ' i g) ind) :
    Pr p ≤ ∑ i ∈ s, Pr (p' i) := by
  obtain ⟨q, rfl, e⟩ := h
  choose q' e1 e2 using h'
  let _ : ∀ z, MeasurableSpace (Low G z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (Low G z) := fun _ => ⟨fun _ => trivial⟩
  have k : ∀ q : Prog (Bytes ⊕ GIn G) (Low G) Prop,
      lazy lowLaw q (fun _ => none) True = ∫⁻ g, avg (fixed g q) ind ∂whole lowLaw :=
    fun q => (mean_ind_true _).symm.trans (lazy_eq_integral lowLaw q ind fun _ => none)
  simp only [e1, Pr_low]
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) ?_
  simp only [k]
  rw [← lintegral_finsetSum _ fun i _ => measurable_fixed (q' i) ind]
  exact lintegral_mono fun g => by simp only [e, e2]; exact le g
theorem At.le {p p' : P Prop} {μ μ' : Ora G → PMF Prop} (h : At p μ) (h' : At p' μ')
    (le : ∀ g, mean (μ g) ind ≤ mean (μ' g) ind) : Pr p ≤ Pr p' := by
  simpa using h.le_sum {()} (p' := fun _ => p') (fun _ => h') (by simpa using le)
/-- The same with one program apart from the family. -/
theorem At.le_add_sum {p p₀ : P Prop} {μ μ₀ : Ora G → PMF Prop} (h : At p μ) (h₀ : At p₀ μ₀) (s : Finset ι) {p' : ι → P Prop}
    {μ' : ι → Ora G → PMF Prop} (h' : ∀ i, At (p' i) (μ' i))
    (le : ∀ g, mean (μ g) ind ≤ mean (μ₀ g) ind + ∑ i ∈ s, mean (μ' i g) ind) : Pr p ≤ Pr p₀ + ∑ i ∈ s, Pr (p' i) := by
  have := h.le_sum (insertNone s) (p' := fun o => o.elim p₀ p') (μ' := fun o => o.elim μ₀ μ')
    (fun o => by cases o; exacts [h₀, h' _]) fun g => by simpa only [sum_insertNone, Option.elim] using le g
  simpa only [sum_insertNone, Option.elim] using this

/-! ## The run -/
/-- The pair key at the oracles g, and the answer of a step with its secret hashed. -/
def Ora.key (g : Ora G) (s : PairKey) (h : Bytes) (i j : Party G) : PairKey := g (.inr (keyAt s h i j))
def Ext.at (g : Ora G) : (x : Ext G K) → x.Ans I → x.Ans I
  | .sign .., σ => σ
  | .encaps h i j _, c => (c.1, g.key c.2 h i j)
  | .decaps h i j _, s => g.key s h i j
theorem fixed_hashed {γ : (z : Z) → V z} {g : Ora G} {k : PairKey → Bytes → Party G → Party G → Prog Z V PairKey}
    (hk : ∀ s h i j, fixed γ (k s h i j) = .pure (g.key s h i j)) (x : Ext G K) (r : x.Ans I) :
    fixed γ (x.hashed k r) = .pure (x.at g r) := by
  cases x with
  | sign => rfl
  | encaps => rw [Ext.hashed, fx_map, hk, PMF.pure_map]; rfl
  | decaps => exact hk ..
theorem serve_hashed {Z' : Type} {V' : Z' → Type} {H : (z : Z) → τ → Prog Z' V' (V z × τ)} {t : τ}
    {k : PairKey → Bytes → Party G → Party G → Prog Z V PairKey} {k' : PairKey → Bytes → Party G → Party G → Prog Z' V' PairKey}
    (hk : ∀ s h i j, (k s h i j).serve H t = (·, t) <$> k' s h i j) (x : Ext G K) (r : x.Ans I) :
    (x.hashed k r).serve H t = (·, t) <$> x.hashed k' r := by
  cases x with
  | sign => rfl
  | encaps => simp only [Ext.hashed, serve_map, hk, Functor.map_map]
  | decaps => exact hk ..
abbrev Steps (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (τ : Type) :=
  Kernel (Ext.Ans (G := G) (K := K) I) τ
/-- The parties' code at fixed oracles, beside the lasting steps E. -/
def lowK (g : Ora G) (a : Rho × Mat) (E : Steps G I K τ) : Kernel (Below G I K) ((Mem G × Secrets G) × τ)
  | .inl x, s => (atFixed g (real a.2) a.1 a.2 x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => (E x s.2).map fun r => (r.1, s.1, r.2)
def first : Mem G × Secrets G := (.empty, ⟨Mem.named, 0, 0, 0⟩)
abbrev Result (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (w : ℕ) :=
  Many G w × Prop × Desk G I K
/-- The distribution of the result of run, with the last state of the lasting steps. -/
def ran (g : Ora G) (E : Steps G I K τ) (t : τ) (p : Rho × Mat → Prog (Call G ⊕ Ext G K) (Below G I K) (Result G I K w))
    (out : Result G I K w → Prop → Mem G → α) : PMF (α × τ) := (unif (Rho × Mat)).bind fun a =>
  (Flurry.run (lowK g a E) (p a) (first, t)).map fun r => (out r.1 (allBy g.h a.1 a.2 r.1.1) r.2.1.1, r.2.2)
section
variable {hash : Bytes → Prog Z V Out} (h : (z : Z) → τ → P (V z × τ)) (hh : ∀ y t, (hash y).serve h t = (·, t) <$> call y)
include hh
theorem low_serve {low : (x : Bytes ⊕ GIn G) → Prog (Z ⊕ GIn G) (Two V GIn.Ans) (Low G x)}
    (l1 : ∀ y, low (.inl y) = (hash y).via fun z => call (Sum.inl z)) (l2 : ∀ x, low (.inr x) = call (Sum.inr x))
    (q : Prog (Bytes ⊕ GIn G) (Low G) α) (t : τ) : (q.via low).serve (Paths.beside h) t = (·, t) <$> q := by
  have left {β} (p : Prog Z V β) (t) : (p.via (R' := Two V (GIn.Ans (G := G))) fun z => call (Sum.inl z)).serve (Paths.beside h) t =
      (p.serve h t).via fun y => call (Sum.inl y) := by
    rw [Common.serve_via, Common.via_serve]; simp only [serve_call]; rfl
  rw [Common.serve_via]
  refine Eq.trans (congrArg (q.serve · t) (funext fun x => funext fun t => ?_)) ((serve_still call q t).trans (by rw [via_self]))
  cases x with
  | inl y => rw [l1]; erw [left, hh, Common.via_map, Common.via_call]
  | inr x => rw [l2]; exact serve_call ..
/-- The run under a host h that serves its calls on H. -/
theorem at_run (e : (x : Ext G K) → Prog Z V (x.Ans I)) (p) (out : Result G I K w → Prop → Mem G → α) (t : τ) :
    At ((run hash e p out).serve h t) fun g =>
      ran g (fun x t => (onH g ((e x).serve h t)).map fun r => (x.at g r.1, r.2)) t p out := by
  refine ⟨_, Paths.serve_aside .., fun g => ?_⟩
  have left {β} (p : Prog Z V β) (t) : (p.via (R' := Two V (GIn.Ans (G := G))) fun z => call (Sum.inl z)).serve (Paths.beside h) t =
      (p.serve h t).via fun y => call (Sum.inl y) := by
    rw [Common.serve_via, Common.via_serve]; simp only [serve_call]; rfl
  simp only [serve_seq, serve_sample, bind_map_left, serve_serve_pair, fx_bind, fx_sample, ran, serve_pure]
  refine congrArg _ (funext fun a => ?_)
  rw [fixed_serve, PMF.map]
  congr 1
  · congr 1; funext x s
    cases x with
    | inl x => dsimp only; rw [low_serve h hh (fun _ => rfl) fun _ => rfl, Functor.map_map, fx_map]; rfl
    | inr x =>
      have k (r : x.Ans I × τ) : fixed g ((x.hashed (fun s n i j => call (R := Two V GIn.Ans) (Sum.inr (keyAt s n i j))) r.1).serve
          (Paths.beside h) r.2) = .pure (x.at g r.1, r.2) := by
        rw [serve_hashed (k' := fun s n i j => call (R := Low G) (Sum.inr (keyAt s n i j))) fun _ _ _ _ => serve_call ..,
          fx_map, fixed_hashed (g := g) fun _ _ _ _ => rfl, PMF.pure_map]
      simp only [serve_map, serve_seq, left, Functor.map_map, fx_map, fx_bind, fixed_inl, k, lowK, PMF.map_bind, PMF.pure_map,
        PMF.map_comp]
      rfl
  · funext r
    obtain ⟨s', -, e⟩ := gives_readingAll (real_fips g a.2) a.2 (fun _ ok _ m (_ : Secrets G) => out r.1 ok m) a.1 r.1.1 r.2.1.2 trivial
    rw [low_serve h hh (fun _ => rfl) fun _ => rfl, fx_map, e, PMF.pure_map, PMF.pure_bind]
    rfl
end
/-- The lasting steps on H, with their secrets hashed and no state. -/
def still (g : Ora G) (e : (x : Ext G K) → P (x.Ans I)) : Steps G I K Unit := fun x _ => (onH g (e x)).map fun r => (x.at g r, ())
/-- The run on H itself. -/
theorem at_run_call (e : (x : Ext G K) → P (x.Ans I)) (p) (out : Result G I K w → Prop → Mem G → α) :
    At (run call e p out) fun g => (ran g (still g e) () p out).map Prod.fst := by
  have k {β} (q : P β) (t : Unit) : q.serve (fun y t => (·, t) <$> call y) t = (·, t) <$> q := by rw [serve_still, via_self]
  have := (at_run (hash := call) (fun y t => (·, t) <$> call y) (fun _ _ => serve_call ..) e p out ()).back fun r => pure r.1
  rw [k, bind_map_left, bind_pure] at this
  refine this.congr fun g => ?_
  simp only [k, fx_map, PMF.map_comp]; rfl
/-- The run under a map of its calls onto H. -/
theorem at_run_via {hash : Bytes → Prog Z V Out} (h : (z : Z) → P (V z)) (hh : ∀ y, (hash y).via h = call y)
    (e : (x : Ext G K) → Prog Z V (x.Ans I)) (p) (out : Result G I K w → Prop → Mem G → α) :
    At ((run hash e p out).via h) fun g => (ran g (still g fun x => (e x).via h) () p out).map Prod.fst := by
  have := (at_run (hash := hash) (fun y t => (·, t) <$> h y) (fun _ _ => by rw [serve_still, hh]) e p out ()).back
    fun r => pure r.1
  rw [serve_still, bind_map_left, bind_pure] at this
  refine this.congr fun g => ?_
  simp only [serve_still, fx_map, PMF.map_comp]; rfl
theorem mean_ran (g : Ora G) (E : Steps G I K τ) (t : τ) (p) (out : Result G I K w → Prop → Mem G → α) (F : α × τ → ℝ≥0∞) :
    mean (ran g E t p out) F = mean (unif (Rho × Mat)) fun a =>
      worth (lowK g a E) (fun y s => F (out y (allBy g.h a.1 a.2 y.1) s.1.1, s.2)) (p a) (first, t) := by
  simp only [ran, mean_bind, mean_map, worth]

/-! ## The layer -/
variable (S : Strings G K) (strict : Prop) (ek : Party G → K.EK) (own : Party G → PairKey)
def Desk.first (vk : Party G → I.PK) : Desk G I K := ⟨none, vk, fun _ _ => none, ∅, [], []⟩
/-- The whole game as one kernel on the adversary's moves. -/
abbrev moveK (L : Kernel (Below G I K) τ) : Kernel (Move.Reply (G := G) (I := I) (K := K)) (Desk G I K × τ) :=
  served L fun x => (host S strict ek own x).run
theorem worth_front (L : Kernel (Below G I K) τ) (fin : Result G I K w → τ → ℝ≥0∞) (vk) (𝒜 : Adversary G I K w) (a s) :
    worth L fin (front S strict ek own vk 𝒜 a) s = worth (moveK S strict ek own L)
      (fun o x => mean (Flurry.run L ((certified S o).run x.1) x.2) fun r => fin (o.f, r.1.1.isSome, r.1.2) r.2)
      (𝒜 (a, vk, ek)) (.first vk, s) := by
  rw [← worth_serve L _ fun r t => mean (Flurry.run L ((certified S r.1).run r.2) t) fun r' => fin (r.1.f, r'.1.1.isSome, r'.1.2) r'.2]
  simp only [worth, front, run_bind, mean_bind, run_pure, mean_pure]
  rfl

/-! ## Steps of the layer under a kernel -/
section
variable {Q σ : Type} {R : Q → Type} (L : Kernel R τ)
/-- No oracle. -/
abbrev nil : (z : Empty) → Nothing z := fun _ => ()
/-- An act whose calls the kernel L answers, as an act with no calls on both states. -/
def onK (p : Act σ R α) : Act (σ × τ) Nothing α := p.under fun x s => sample (L x s)
theorem morph_onK : Morph (σ := σ) fun _ p => onK L p := morph_under _
theorem onK_bind (p : Act σ R α) (f : α → Act σ R β) : onK L (p >>= f) = onK L p >>= fun a => onK L (f a) :=
  (morph_onK L).bind ..
theorem onK_pure (a : α) : onK (σ := σ) L (pure a) = pure a := rfl
theorem onK_need (a : Option α) : onK (σ := σ) L (need a) = need a := rfl
theorem onK_test (p : Prop) : onK (σ := σ) L (test p) = test p := rfl
theorem onK_ite (c : Prop) [Decidable c] (p p' : Act σ R α) : onK L (if c then p else p') = if c then onK L p else onK L p' :=
  apply_ite ..
theorem onK_each {n : ℕ} (f : Fin n → Act σ R α) : onK L (each n f) = each n fun i => onK L (f i) := (morph_onK L).each f
theorem onK_get : onK (σ := σ) L get = Prod.fst <$> get := rfl
theorem onK_modify (f : σ → σ) : onK L (modify f) = modify fun s => (f s.1, s.2) := rfl
theorem fixed_onK (p : Act σ R α) (s : σ × τ) :
    fixed nil ((onK L p).run s) = (Flurry.run L (p.run s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [onK, under_run, fx_map, fixed_serve]; simp only [fx_sample]
theorem fixed_onK_up (p : Prog Q R α) (s : σ × τ) :
    fixed nil ((onK L (up p)).run s) = (Flurry.run L p s.2).map fun r => (some r.1, s.1, r.2) := by
  rw [fixed_onK, up_run, run_map, PMF.map_comp]; rfl
end
theorem moveK_eq (L : Kernel (Below G I K) τ) (x s) :
    moveK S strict ek own L x s = fixed nil ((onK L (host S strict ek own x)).run s) := (fixed_onK L _ s).symm
/-- A program on H that the layer runs through the game below. -/
theorem run_askH (g : Ora G) (a : Rho × Mat) (E : Steps G I K τ) (p : P α) (s) :
    Flurry.run (lowK g a E) (p.via fun y => (askH y).via fun x => call (Sum.inl x)) s = (onH g p).map (·, s) := by
  induction p with
  | ret b => exact (PMF.pure_map (·, s) b).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    refine Eq.trans ?_ (ih (g.h y))
    show (PMF.map _ (atFixed g (real a.2) a.1 a.2 (.h y) s.1)).bind _ = _
    rw [atFixed_f (c := real a.2) (F := fun _ y => g (.inl y)) (fun _ _ => rfl), PMF.pure_map, PMF.pure_bind]; rfl
theorem onH_each {n : ℕ} (g : Ora G) (f : Fin n → P α) : onH g (each n f) = each n fun i => onH g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, fx_bind, fx_pure, ih]; rfl
/-- A program that draws nothing has one value. -/
theorem noDraw_value {p : Prog Z V α} (h : NoDraw p) (g : (z : Z) → V z) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw _ _ _ => exact h.elim
  | ask z k ih => exact ih _ (h _)
/-- A kernel whose state maps onto the state of another gives the same runs. -/
theorem worth_abs {Q σ : Type} {R : Q → Type} {L : Kernel R σ} {L' : Kernel R τ} (e : σ → τ)
    (h : ∀ x s, (L x s).map (fun r => (r.1, e r.2)) = L' x (e s)) (fin : α → τ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    worth L' fin p (e s) = worth L (fun a s => fin a (e s)) p s := by
  induction p generalizing s with
  | ret a => simp
  | draw q k ih => simp only [worth_draw, ih]
  | ask x k ih => simp only [worth_ask, ← h, mean_map, ih]
end Flurry.Setup
