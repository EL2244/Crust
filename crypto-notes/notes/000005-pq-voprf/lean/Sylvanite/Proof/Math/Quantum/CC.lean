import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Protocol.Bytes.SeedsGen
/-! Closeness of two programs in every bounded quantum context. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy Suite Seeds
variable {Q Sd : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β γ : Type} {ε δ : ℝ≥0∞}

/-- An honest program inside a game. -/
abbrev hon {M : Reg Q} (c : Comp Q R α) : Game R M α := inGame (reads c)

variable {M : Reg Q} (rel : Q → Prop)

theorem cval_bind (c : Game R M α) (K : α → Game R M γ) (g L ψ) :
    cval (c >>= K) g L ψ = wp (c.sim co L) (fun o φ => cval (K o.1) g o.2 φ) ψ := by
  simp only [cval, sim_bind, wp_bind]

theorem cval_le (c : Game R M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (L ψ) :
    cval c g L ψ ≤ nsq ψ :=
  (Eff.wp (Sub.sim co_sub c L) (Eff.out fun o => hg o.1)).le ψ

theorem always_imp {B : Type} [Fintype B] {m : KProg B α} {P P' : α → Vec B → Prop}
    (h : ∀ a φ, P a φ → P' a φ) {ψ} (hm : Always m P ψ) : Always m P' ψ := by
  induction m generalizing ψ with
  | pure a => exact h _ _ hm
  | query i k ih => exact fun j => ih j (hm j)
  | sample p k ih => exact fun b hb => ih b (hm b hb)

theorem always_bind' {B : Type} [Fintype B] {m : KProg B α} {k : α → KProg B β}
    {P : β → Vec B → Prop} {ψ} (hm : Always m (fun a φ => Always (k a) P φ) ψ) :
    Always (m >>= k) P ψ := by
  induction m generalizing ψ with
  | pure a => exact hm
  | query i f ih => exact fun j => ih j (hm j)
  | sample p f ih => exact fun b hb => ih b (hm b hb)

theorem supp_run {c : Game R M α} {n : ℕ} (hc : c.Cost (wq rel) n) {s L ψ} (h : Supp rel s L ψ) :
    Always (c.sim co L) (fun o => Supp rel (s + n) o.2) ψ := by
  induction hc generalizing s L ψ with
  | pure a n => exact h.mono (by omega)
  | query q k n _ ih =>
    exact always_bind' (always_imp (fun o φ ho => by simpa [add_assoc] using ih o.1 ho)
      (co_supp rel q h))
  | sample p k n _ ih => exact fun b _ => ih b h

theorem wp_add_nsq {B : Type} [Fintype B] {m : KProg B α} (hm : Sub m) {f g : α → Vec B → ℝ≥0∞}
    {ψ} (h : Always m (fun a φ => f a φ ≤ g a φ + δ * nsq φ) ψ) :
    wp m f ψ ≤ wp m g ψ + δ * nsq ψ := by
  refine (wp_mono_always h).trans ?_
  rw [wp_add]
  gcongr
  have : ∀ ψ, wp m (fun _ φ => δ * nsq φ) ψ = δ * wp m (fun _ => nsq) ψ := by
    clear h hm
    induction m with
    | pure a => exact fun _ => rfl
    | query i k ih => exact fun ψ => by simp only [wp, ih, Finset.mul_sum]
    | sample p k ih =>
      exact fun ψ => by simp only [wp, ih, ← ENNReal.tsum_mul_left, mul_left_comm]
  rw [this]; gcongr; exact wp_nsq_le hm ψ

/-- `c` gains at most `δ` over `c'` from every state with at most `TL` known inputs in `rel`,
before every continuation with at most `TK` counted calls. -/
def QLe (δ : ℝ≥0∞) (TL TK : ℕ) (c c' : Game R M α) : Prop :=
  ∀ (γ : Type) (K : α → Game R M γ), (∀ a, (K a).Cost (wq rel) TK) → ∀ g : γ → ℝ≥0∞,
    (∀ a, g a ≤ 1) → ∀ L ψ, Supp rel TL L ψ →
      cval (c >>= K) g L ψ ≤ cval (c' >>= K) g L ψ + δ * nsq ψ

/-- Both ways. -/
def QCC (δ : ℝ≥0∞) (TL TK : ℕ) (c c' : Game R M α) : Prop :=
  QLe rel δ TL TK c c' ∧ QLe rel δ TL TK c' c

/-- The same expectation in every context. -/
def WE (c c' : Game R M α) : Prop :=
  ∀ (f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞) L ψ, wp (c.sim co L) f ψ = wp (c'.sim co L) f ψ

variable {rel} {TL TK : ℕ}

theorem QLe.trans {a b c : Game R M α} (e : QLe rel ε TL TK a b) (e' : QLe rel δ TL TK b c) :
    QLe rel (ε + δ) TL TK a c := fun γ K hK g hg L ψ h => by
  grw [e γ K hK g hg L ψ h, e' γ K hK g hg L ψ h, add_mul, add_assoc, add_comm (δ * _)]

theorem QLe.mono {a b : Game R M α} (e : QLe rel ε TL TK a b) (le : ε ≤ δ) : QLe rel δ TL TK a b :=
  fun γ K hK g hg L ψ h => by grw [e γ K hK g hg L ψ h, le]

theorem QLe.left {c c' : Game R M α} {f : α → Game R M β} {m : ℕ} (e : QLe rel ε TL (m + TK) c c')
    (hf : ∀ a, (f a).Cost (wq rel) m) : QLe rel ε TL TK (c >>= f) (c' >>= f) :=
  fun γ K hK g hg L ψ h => by
    rw [bind_assoc', bind_assoc']; exact e γ _ (fun a => (hf a).bind hK) g hg L ψ h

theorem QLe.right {c : Game R M α} {f f' : α → Game R M β} {m : ℕ} (hc : c.Cost (wq rel) m)
    (e : ∀ a, QLe rel ε (TL + m) TK (f a) (f' a)) : QLe rel ε TL TK (c >>= f) (c >>= f') :=
  fun γ K hK g hg L ψ h => by
    rw [bind_assoc', bind_assoc', cval_bind, cval_bind]
    exact wp_add_nsq (Sub.sim co_sub _ _)
      (always_imp (fun o φ ho => e o.1 γ K hK g hg o.2 φ ho) (supp_run rel hc h))

theorem WE.qle {c c' : Game R M α} (e : WE c c') : QLe rel ε TL TK c c' :=
  fun γ K _ g _ L ψ _ => by rw [cval_bind, cval_bind, e]; exact le_self_add

theorem WE.refl (c : Game R M α) : WE c c := fun _ _ _ => rfl
theorem WE.symm {c c' : Game R M α} (e : WE c c') : WE c' c := fun f L ψ => (e f L ψ).symm
theorem WE.trans {a b c : Game R M α} (e : WE a b) (e' : WE b c) : WE a c :=
  fun f L ψ => (e f L ψ).trans (e' f L ψ)
theorem WE.bind {c c' : Game R M α} {k k' : α → Game R M β} (e : WE c c')
    (e' : ∀ a, WE (k a) (k' a)) : WE (c >>= k) (c' >>= k') := fun f L ψ => by
  simp only [sim_bind, wp_bind]
  rw [e]; congr 1; funext o φ; exact e' o.1 f o.2 φ
theorem WE.qcc {c c' : Game R M α} (e : WE c c') : QCC rel ε TL TK c c' := ⟨e.qle, e.symm.qle⟩

theorem QCC.trans {a b c : Game R M α} (e : QCC rel ε TL TK a b) (e' : QCC rel δ TL TK b c) :
    QCC rel (ε + δ) TL TK a c := ⟨e.1.trans e'.1, add_comm δ ε ▸ e'.2.trans e.2⟩
theorem QCC.mono {a b : Game R M α} (e : QCC rel ε TL TK a b) (le : ε ≤ δ) : QCC rel δ TL TK a b :=
  ⟨e.1.mono le, e.2.mono le⟩
theorem QCC.left {c c' : Game R M α} {f : α → Game R M β} {m : ℕ} (e : QCC rel ε TL (m + TK) c c')
    (hf : ∀ a, (f a).Cost (wq rel) m) : QCC rel ε TL TK (c >>= f) (c' >>= f) :=
  ⟨e.1.left hf, e.2.left hf⟩
theorem QCC.right {c : Game R M α} {f f' : α → Game R M β} {m : ℕ} (hc : c.Cost (wq rel) m)
    (e : ∀ a, QCC rel ε (TL + m) TK (f a) (f' a)) : QCC rel ε TL TK (c >>= f) (c >>= f') :=
  ⟨.right hc fun a => (e a).1, .right hc fun a => (e a).2⟩

theorem wp_tsum_coin {B : Type} [Fintype B] (m : KProg B α) (p : PMF β) (f : β → α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => ∑' b, p b * f b a φ) ψ = ∑' b, p b * wp m (f b) ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih =>
    simp only [wp, ih, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  | sample q k ih =>
    simp only [wp, ih, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; simp only [mul_left_comm]

theorem WE.coin_comm (p : PMF β) (c : Game R M α) (k : β → α → Game R M γ) :
    WE (coin p >>= fun t => c >>= k t) (c >>= fun a => coin p >>= fun t => k t a) :=
  fun f L ψ => by simp only [coin_bind, sim_sample, sim_bind, wp, wp_bind, wp_tsum_coin]

theorem WE.coin_bind' (p : PMF β) (q : β → PMF γ) (k : γ → Game R M α) :
    WE (coin (p.bind q) >>= k) (coin p >>= fun a => coin (q a) >>= k) := fun f L ψ => by
  simp only [coin_bind, sim_sample, wp]
  exact ex_bind p q _

theorem WE.coin_pure (a : γ) (k : γ → Game R M α) : WE (coin (PMF.pure a) >>= k) (k a) :=
  fun f L ψ => by simp only [coin_bind, sim_sample, wp]; exact ex_pure a _

theorem WE.coin_drop (p : PMF β) (c : Game R M α) : WE (coin p >>= fun _ => c) c :=
  fun f L ψ => by simp only [coin_bind, sim_sample, wp]; exact ex_const p _

theorem WE.pi_succ {n : ℕ} (p : PMF β) (k : (Fin (n + 1) → β) → Game R M α) :
    WE (coin (piPMF fun _ => p) >>= k)
      (coin p >>= fun a => coin (piPMF fun _ : Fin n => p) >>= fun r => k (Fin.cons a r)) := by
  rw [piPMF_fin_succ]
  refine WE.trans (WE.coin_bind' _ _ _) (WE.bind (.refl _) fun a => ?_)
  exact WE.trans (WE.coin_bind' _ _ _) (WE.bind (.refl _) fun r => WE.coin_pure _ _)

theorem WE.pi_forFin (p : PMF β) (y : β → Game R M α) (n : ℕ) :
    WE (coin (piPMF fun _ : Fin n => p) >>= fun σ => forFin fun a => y (σ a))
      (forFin fun _ => coin p >>= y) := by
  induction n with
  | zero => simpa [forFin_zero] using WE.coin_drop _ _
  | succ n ih =>
    refine (WE.pi_succ p _).trans ?_
    simp only [forFin_succ, Fin.cons_zero, Fin.cons_succ, bind_assoc']
    refine .bind (.refl _) fun a => (WE.coin_comm _ _ _).trans (.bind (.refl _) fun b => ?_)
    rw [← bind_assoc']
    exact ih.bind fun _ => .refl _

/-- Replaces the handler `k` by `k'` call by call. -/
theorem qcc_sim {X σ : Type} {RX : X → Type} {k k' : ∀ x, σ → Game R M (RX x × σ)} (w wS : X → ℕ)
    (hk : ∀ x s, (k x s).Cost (wq rel) (w x)) (hk' : ∀ x s, (k' x s).Cost (wq rel) (w x)) {B : ℕ}
    (e : ∀ x s, QCC rel (wS x * δ) B B (k x s) (k' x s)) {c : Comp X RX α} {T n : ℕ}
    (hT : c.Cost w T) (hn : c.Cost wS n) (h : TL + T + TK ≤ B) (s : σ) :
    QCC rel (n * δ) TL TK (c.sim k s) (c.sim k' s) := by
  induction c generalizing T n TL s with
  | pure a => exact (WE.refl _).qcc
  | sample p f ih =>
    exact QCC.right (c := coin p) (m := 0) (Cost.coin _ 0) fun b =>
      ih b (hT.of_sample b) (hn.of_sample b) h s
  | query x f ih =>
    obtain ⟨h1, h2⟩ := hT.of_query
    obtain ⟨h3, h4⟩ := hn.of_query
    have a : QCC rel (wS x * δ) TL (T - w x + TK) (k x s) (k' x s) :=
      ⟨fun γ K hK g hg L ψ hs => (e x s).1 γ K (fun a => (hK a).mono (by omega)) g hg L ψ
        (hs.mono (by omega)), fun γ K hK g hg L ψ hs =>
        (e x s).2 γ K (fun a => (hK a).mono (by omega)) g hg L ψ (hs.mono (by omega))⟩
    refine ((a.left fun o => Cost.sim hk (h2 o.1) o.2).trans
      (QCC.right (hk' x s) fun o => ih o.1 (h2 o.1) (h4 o.1) (by omega) o.2)).mono (le_of_eq ?_)
    rw [← add_mul, ← Nat.cast_add]; congr 2; omega

theorem le_add_of_rt' {p p' d N : ℝ≥0∞} (h : rt p ≤ rt p' + d * rt N) (hp : p ≤ N) :
    p ≤ p' + 2 * d * N := by
  by_cases hle : p ≤ p'
  · exact hle.trans le_self_add
  have h' : rt p' ≤ rt p := rt_mono (le_of_not_ge hle)
  calc p = rt p * rt p := by rw [← sq, rt_sq]
    _ ≤ rt p * rt p' + rt p * (d * rt N) := by rw [← mul_add]; gcongr
    _ ≤ (rt p' + d * rt N) * rt p' + rt p * (d * rt N) := by gcongr
    _ ≤ (rt p' * rt p' + d * rt N * rt N) + rt N * (d * rt N) := by
      rw [add_mul]; gcongr
      exacts [h'.trans (rt_mono hp), rt_mono hp]
    _ = p' + 2 * d * N := by
      have : rt N * rt N = N := by rw [← sq, rt_sq]
      rw [← sq, rt_sq, mul_assoc, mul_left_comm (rt N), this]; ring

end Sylvanite.Quantum
