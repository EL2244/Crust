import Flurry.Statement.Setup
import Flurry.Proof.Base
import Common.Hops.Main
/-! # From the full game to the game with ideal set-up: the steps -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ} (S : Strings G K)

/-- Each signature of an honest party that passed a test is on a string that the party signed. -/
def Desk.Sound (d : Desk G I K) : Prop := ∀ x ∈ d.passed, x.1 ∉ G.C → (x.1, x.2.1) ∈ d.signed
/-- The game, won with no forged signature and under a key for which an honest party vouched. -/
def sound (𝒜 : Adversary G I K w) : ℝ := Pr do
  let id ← each G.N fun _ => I.keygen; let kem ← each G.N fun _ => K.keygen; let own ← sample (unif _)
  run call (keyed (fun i => (id i).2) fun i => (kem i).2) (front S False (fun i => (kem i).1) own (fun i => (id i).1) 𝒜)
    fun y ok m => y.2.2.Sound ∧ Beyond y.1 ok m
/-- The honest pairs that X marks hash the secrets u. -/
def mixed (X : Party G × Party G → Prop) (u : Party G → Party G → PairKey) (e : (x : Ext G K) → P (x.Ans I)) :
    (x : Ext G K) → P (x.Ans I)
  | .encaps h i j k => (fun c => (c.1, if (i, j) ∈ pairs G ∧ X (i, j) then u i j else c.2)) <$> e (.encaps h i j k)
  | y => e y
/-- The strict game, in which the honest pairs that X marks hash uniform secrets. -/
def hybrid (𝒜 : Adversary G I K w) (X : Party G × Party G → Prop) : ℝ := Pr do
  let id ← each G.N fun _ => I.keygen; let kem ← each G.N fun _ => K.keygen
  let u ← sample (unif (Party G → Party G → PairKey))
  run call (mixed X u (keyed (fun i => (id i).2) fun i => (kem i).2))
    (front S True (fun i => (kem i).1) (fun j => u j j) (fun i => (id i).1) 𝒜) fun y => Beyond y.1
/-- Modules SetupEuf. -/
def Forges : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) qI w (𝒜 : Adversary G I K w), #G.C < G.T → S.Apart → Bounded I K qI →
  chance S 𝒜 ≤ ∑ p ∈ G.Cᶜ, I.euf World.rom.env (toEuf S 𝒜 p) + sound S 𝒜
/-- Modules SetupStrict. -/
def Stricts : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) qI w (𝒜 : Adversary G I K w), S.Apart → Bounded I K qI →
  sound S 𝒜 ≤ hybrid S 𝒜 (fun _ => False) + #(pairs G) * failure K
/-- Modules SetupKem. -/
def Hybrids : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) qI w (𝒜 : Adversary G I K w), Bounded I K qI →
  hybrid S 𝒜 (fun _ => False) ≤ hybrid S 𝒜 (fun _ => True) + ∑ x ∈ pairs G, K.cca World.rom.env (toKem S 𝒜 x)
/-- Modules SetupIdeal and SetupHash. -/
def Ideals : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) qI w (𝒜 : Adversary G I K w) qS qD v (r : Rules), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD v →
  r.Bounds Move.isHash 𝒜 → let r' := r.under id (2 * (qI + 1) * G.N ^ 2 * (qS + 2)); let m := mine G (2 * qS)
  Near (hybrid S 𝒜 fun _ => True) (Strong.odds (toIdeal S 𝒜) Beyond) (r'.hideX 1 m (1 / 2 ^ 256)) (r'.hideE 1 m (1 / 2 ^ 256))
/-- Modules SetupCount. -/
def Counts : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) qI w (𝒜 : Adversary G I K w) qS qD v (r : Rules), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD v →
  r.Bounds Move.isHash 𝒜 → Sends (toIdeal S 𝒜) (2 * qS) qD v ∧ Obeys (r.under id (2 * (qI + 1) * G.N ^ 2 * (qS + 2))) (toIdeal S 𝒜)
theorem le_hashing {r : Rules} {m : ℕ} {p p' x : ℝ} (h0 : 0 ≤ p)
    (h : Near p p' (r.hideX 1 m (1 / 2 ^ 256)) (r.hideE 1 m (1 / 2 ^ 256))) (l : p' ≤ x) : p ≤ hashing r m x :=
  (Real.sq_sqrt h0).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans h (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl)) 2)
theorem unforgeable_of (hF : Forges) (hS : Stricts) (hH : Hybrids) (hI : Ideals) (hC : Counts) (hB : Strong.IdealBound) :
    Unforgeable := by
  intro G eS a1 a2 fit keeps I _ K S qI ap bd w 𝒜 qS qD v r mv hr
  obtain ⟨c1, c2⟩ := hC G I K S qI w 𝒜 qS qD v r (by have := fit.few; omega) bd mv hr
  have := hF G I K S qI w 𝒜 fit.few.1 ap bd; have := hS G I K S qI w 𝒜 ap bd; have := hH G I K S qI w 𝒜 bd
  have := le_hashing (p := hybrid S 𝒜 fun _ => True) ENNReal.toReal_nonneg (hI G I K S qI w 𝒜 qS qD v r (by have := fit.few; omega) bd mv hr)
    (hB G eS a1 a2 fit keeps w _ _ _ _ _ c1 c2)
  simp only [bound, sum_add_distrib, sum_const, nsmul_eq_mul]; linarith
theorem adversaries_of (h : Unforgeable) : Adversaries := fun G eS a1 a2 fit keeps I _ K S qI ap bd w qS qD v q =>
  ⟨fun 𝒜 mv c => h G eS a1 a2 fit keeps I K S qI ap bd w 𝒜 qS qD v _ mv ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q c),
    fun 𝒜 d n c mv => h G eS a1 a2 fit keeps I K S qI ap bd w _ qS qD v _ mv ((Hop.rulesMeet _ _ _ _ _).2 𝒜 q d n c)⟩
theorem forwards : Forwards := by
  refine fun G I K S strict ek own rho A => ⟨?_, ?_⟩
  · rintro (x | _ | _ | _ | _) d hx <;> try cases hx
    refine ⟨.ask (.inl x) .ret, ⟨hx, Nat.one_pos, fun _ => trivial⟩, ?_⟩
    cases x <;> cases hx
    all_goals
      simp only [host, below, act_run_bind, get_run, test_run, up_run, pure_bind, if_true, need_run, bind_map_left]; rfl
  · intro x s hx
    cases x with
    | g x => exact ⟨some <$> call (Sum.inr x), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    | h y => exact ⟨some <$> call (Sum.inl y), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    | _ => cases hx
end Flurry.Setup
