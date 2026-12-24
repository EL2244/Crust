import Gyre.Async.Proof.Lemmas.OracleMean
import Gyre.Async.Quantum.Proof.Attackers.Tools
import Quantum.Proof.RationalTop
open Common.Coin
noncomputable section
namespace Quantum
open Classical Shared.Games Common
open scoped ENNReal
variable {I Q G α β σ : Type} {R : Q → Type} {RG : G → Type}

theorem bind_close {μ μ' : PMF β} {η : ℝ≥0∞} (h : ∀ E, μ.toOuterMeasure E ≤ μ'.toOuterMeasure E + η) (κ : β → PMF Bool) :
    μ.bind κ true ≤ μ'.bind κ true + η := by
  let E : Set β := {b | μ' b ≤ μ b}
  have fin : μ'.toOuterMeasure E ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact ne_top_of_le_ne_top (μ'.tsum_coe ▸ ENNReal.one_ne_top) (ENNReal.tsum_le_tsum fun b => Set.indicator_le_self _ _ b)
  have split : ∑' b, (μ b - μ' b) + μ'.toOuterMeasure E = μ.toOuterMeasure E := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ E
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, tsub_add_cancel_of_le hb]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, add_zero]
      exact tsub_eq_zero_of_le (le_of_not_ge hb)
  have gap : ∑' b, (μ b - μ' b) ≤ η := by
    have := h E
    rw [← split, add_comm (μ'.toOuterMeasure E)] at this
    exact (ENNReal.add_le_add_iff_right fin).1 this
  rw [PMF.bind_apply, PMF.bind_apply]
  refine le_trans ?_ (add_le_add_right gap _)
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  calc μ b * κ b true ≤ (μ' b + (μ b - μ' b)) * κ b true := mul_le_mul_left le_add_tsub _
    _ = μ' b * κ b true + (μ b - μ' b) * κ b true := add_mul _ _ _
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right' (PMF.coe_le_one _ _)) _
theorem mix_close {μ : PMF β} {κ κ' : β → PMF Bool} {η : ℝ≥0∞} (h : ∀ b, κ b true ≤ κ' b true + η) :
    μ.bind κ true ≤ μ.bind κ' true + η := by
  rw [PMF.bind_apply, PMF.bind_apply]
  calc ∑' b, μ b * κ b true ≤ ∑' b, (μ b * κ' b true + μ b * η) :=
        ENNReal.tsum_le_tsum fun b => by rw [← mul_add]; exact mul_le_mul_right (h b) _
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
def lazyHost' (ν : (z : G) → PMF (RG z)) (host : (x : Q) → σ → Common.Prog G RG (R x × σ)) (x : Q) (u : σ × Tab RG) :
    PMF (R x × σ × Tab RG) := (lazyT ν (host x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem lazy_serve (ν : (z : G) → PMF (RG z)) (host : (x : Q) → σ → Common.Prog G RG (R x × σ)) (p : Common.Prog Q R α)
    (last : α → σ → Common.Prog G RG β) (s : σ) (T : Tab RG) : lazy ν (p.serve host s >>= fun r => last r.1 r.2) T =
    (lawWith (lazyHost' ν host) p (s, T)).bind fun r => lazy ν (last r.1 r.2.1) r.2.2 := by
  induction p generalizing s T with
  | ret a => simp only [lawWith, PMF.pure_bind]; rfl
  | draw q k ih =>
    simp only [lawWith, PMF.bind_bind]
    exact congrArg q.bind (funext fun b => ih b s T)
  | ask x k ih =>
    show lazy ν (((host x s) >>= fun r => (k r.1).serve host r.2) >>= _) T = _
    rw [LawfulMonad.bind_assoc, lazy_bind]
    simp only [lawWith, lazyHost', PMF.bind_bind, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => ih r.1.1 r.1.2 r.2)
theorem run_close (ν : (z : G) → PMF (RG z)) (first : Common.Prog G RG (I × σ)) (host : (x : Q) → σ → Common.Prog G RG (R x × σ))
    (last : α → σ → Common.Prog G RG Bool) {p p' : I → Common.Prog Q R α} {η : ℝ≥0∞}
    (h : ∀ i t E, (lawWith (lazyHost' ν host) (p i) t).toOuterMeasure E ≤ (lawWith (lazyHost' ν host) (p' i) t).toOuterMeasure E + η) :
    lazy ν (first >>= fun y => (p y.1).serve host y.2 >>= fun r => last r.1 r.2) (fun _ => none) true ≤
      lazy ν (first >>= fun y => (p' y.1).serve host y.2 >>= fun r => last r.1 r.2) (fun _ => none) true + η := by
  rw [lazy_bind, lazy_bind]
  refine mix_close fun r => ?_
  rw [lazy_serve, lazy_serve]
  exact bind_close (h _ _) _
theorem outer_ne_top (μ : PMF β) (E : Set β) : μ.toOuterMeasure E ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact ne_top_of_le_ne_top (μ.tsum_coe ▸ ENNReal.one_ne_top) (ENNReal.tsum_le_tsum fun b => Set.indicator_le_self _ _ b)
theorem le_add_ofReal {a b : ℝ≥0∞} {η : ℝ} (ha : a ≠ ∞) (hb : b ≠ ∞) (hη : 0 ≤ η) :
    a ≤ b + .ofReal η ↔ a.toReal ≤ b.toReal + η := by
  rw [← ENNReal.toReal_le_toReal ha (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη]
theorem reaches_of (r : Rational) : Reaches := by
  intro I Q α R _ A o j q d h η a hη
  obtain ⟨start, tree, c, one, plays, caps, close⟩ := r I Q α R A η hη a.1
  refine ⟨⟨A.S, start, tree⟩, c, ⟨start, tree, rfl, fun o ok q d h m => ⟨one, fun i => caps i o ok q d h (m.2 i)⟩⟩, plays,
    fun i => close i o _ q d h (a.2 i) fun _ => plain_noDraw, ?_⟩
  rintro G RG ν F x ⟨⟨σ, first, host, last⟩, -, same, rfl⟩
  have near (i t E) := abs_le.1 (close i o _ q d h (a.2 i) (fun _ => plain_noDraw) _ (lazyHost' ν host) t E)
  have up := run_close ν first host last (p := A.shadow) (p' := fun i => ofCoins (c i)) (η := .ofReal η) fun i t E =>
    (le_add_ofReal (outer_ne_top _ _) (outer_ne_top _ _) hη.le).2 (by linarith [(near i t E).2])
  have down := run_close ν first host last (p' := A.shadow) (p := fun i => ofCoins (c i)) (η := .ofReal η) fun i t E =>
    (le_add_ofReal (outer_ne_top _ _) (outer_ne_top _ _) hη.le).2 (by linarith [(near i t E).1])
  rw [le_add_ofReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) hη.le] at up down
  have e := same c
  unfold Game.chance at e ⊢
  dsimp only at e ⊢
  rw [e, abs_le]
  constructor <;> linarith
theorem reaches : Reaches := reaches_of rational

def Hosted (o : Q → Bool) (k : ℕ) (F : (I → Coin.Prog Q R α) → Common.Prog G RG Bool) : Prop :=
  ∃ (σ : Type) (first : Common.Prog G RG (I × σ)) (host : (x : Q) → σ → Common.Prog G RG (R x × σ)) (last : α → σ → Common.Prog G RG Bool),
    Law.Pointwise o (fun _ => true) k host ∧
    ∀ c, F c = first >>= fun y => (ofCoins (c y.1)).serve host y.2 >>= fun r => last r.1 r.2
variable {o : Q → Bool} {k : ℕ}
theorem Hosted.enters {F : (I → Coin.Prog Q R α) → Common.Prog G RG Bool} (h : Hosted o k F) (A : Attacker I Q R α) (ν) :
    ∃ x, A.ChanceIn o ν F x :=
  let ⟨σ, first, host, last, pw, e⟩ := h; ⟨_, ⟨σ, first, host, last⟩, ⟨k, pw⟩, fun c => by rw [e]; rfl, rfl⟩
theorem serve_tagged {τ : β → Type} (host : (b : β) → (x : Q) → τ b → Common.Prog G RG (R x × τ b)) (p : Common.Prog Q R α) (b : β) (s : τ b) :
    p.serve (fun x (u : (b : β) × τ b) => (fun r => (r.1, (⟨u.1, r.2⟩ : (b : β) × τ b))) <$> host u.1 x u.2) ⟨b, s⟩ =
      (fun r => (r.1, (⟨b, r.2⟩ : (b : β) × τ b))) <$> p.serve (host b) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun x => ih x s)
  | ask x k ih =>
    show (_ <$> host b x s) >>= _ = _ <$> (host b x s >>= _)
    rw [bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 r.2
theorem Hosted.bind (p : Common.Prog G RG β) {F : β → (I → Coin.Prog Q R α) → Common.Prog G RG Bool} (h : ∀ b, Hosted o k (F b)) :
    Hosted o k fun c => p >>= fun b => F b c := by
  choose τ first host last pw e using h
  refine ⟨(b : β) × τ b, p >>= fun b => (fun y => (y.1, ⟨b, y.2⟩)) <$> first b,
    fun x u => (fun r => (r.1, ⟨u.1, r.2⟩)) <$> host u.1 x u.2, fun a u => last u.1 a u.2, fun x u hx => ?_, fun c => ?_⟩
  · obtain ⟨f, hf, ef⟩ := pw u.1 x u.2 hx
    exact ⟨f, hf, by dsimp only; rw [ef, Functor.map_map]⟩
  rw [LawfulMonad.bind_assoc]
  refine bind_congr fun b => ?_
  rw [e, bind_map_left]
  refine bind_congr fun y => ?_
  rw [serve_tagged, bind_map_left]
theorem Hosted.coins (p : Coin.Prog G RG β) {F : β → (I → Coin.Prog Q R α) → Coin.Prog G RG Bool}
    (h : ∀ b, Hosted o k fun c => ofCoins (F b c)) : Hosted o k fun c => ofCoins (p >>= fun b => F b c) := by
  have := Hosted.bind (ofCoins p) h
  exact (funext fun c => ofCoins_bind p fun b => F b c : (fun c => ofCoins (p >>= fun b => F b c)) = _) ▸ this
theorem Hosted.base (i : I) (host : (x : Q) → σ → Coin.Prog G RG (R x × σ)) (s : σ) (last : α × σ → Coin.Prog G RG Bool)
    (pw : Law.Pointwise o (fun _ => true) k fun x s => ofCoins (host x s)) :
    Hosted o k fun c => ofCoins ((c i).serve host s >>= last) :=
  ⟨σ, .ret (i, s), fun x s => ofCoins (host x s), fun a s => ofCoins (last (a, s)), pw, fun c =>
    (ofCoins_bind _ _).trans (by rw [ofCoins_serve]; rfl)⟩
theorem pointwise_pure (reply : (x : Q) → σ → R x × σ) (h : ∀ x s, o x → (reply x s).2 = s) :
    Law.Pointwise o (fun _ => true) 0 fun x s => ofCoins (pure (reply x s) : Coin.Prog G RG _) :=
  fun x s hx => ⟨.ret (reply x s).1, trivial, congrArg Common.Prog.ret (Prod.ext rfl (h x s hx))⟩
end Quantum
