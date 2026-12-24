import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraFn
import Refine.MoulinMajorityFull.Proof.ClaimSourcedSafe
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

theorem good_noask {Q : Type} {R : Q → Type} {γ δ : Type} {c b : Q → Bool} {q : Prog Q R γ} (hq : AsksOnly (fun _ => False) q)
    {F : γ → Prog Q R δ} {n : ℕ} {P : δ → ℕ → Prop} (h : ∀ r, GoodThen c b (F r) n P) : GoodThen c b (q.bind F) n P := by
  induction q with
  | ret a => exact h a
  | draw d k ih => exact fun x _ => ih x (hq x)
  | ask y k ih => exact hq.1.elim
theorem asksOnly_right_empty {Z₀ : Type} {V₀ : Z₀ → Type} {γ : Type}
    (p : Prog (Empty ⊕ Empty) (Two Nothing Nothing) γ) :
    AsksOnly (fun _ => False) (right (V₀ := V₀) p) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask y k ih => exact (y.elim (fun e => e.elim) (fun e => e.elim) : False).elim
theorem serve_map' {Q Q' σ γ δ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (f : γ → δ) (p : Prog Q R γ) (s : σ) : (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s).bind (fun r => ((k r.1).bind fun a => Prog.ret (f a)).serve h r.2) =
      ((h x s).bind fun r => (k r.1).serve h r.2).bind _
    rw [Law.bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem good_pass {Q Z Q' τ γ : Type} {R : Q → Type} {V : Z → Type} {R' : Q' → Type}
    (h : (y : Q ⊕ Z) → τ → Prog Q' R' (Two R V y × τ)) (c b : Q ⊕ Z → Bool) (c' b' : Q' → Bool) (φ : Z → Q')
    (eφ : ∀ z, R' (φ z) = V z) (hQ : ∀ y, c (.inl y) = false ∧ b (.inl y) = false)
    (hl : ∀ y t, AsksOnly (fun _ => False) (h (.inl y) t))
    (hr : ∀ z t, h (.inr z) t = Prog.ask (φ z) fun v => Prog.ret (cast (eφ z) v, t))
    (hc : ∀ z, c' (φ z) = c (.inr z)) (hb : ∀ z, b' (φ z) = b (.inr z)) :
    ∀ (p : Prog (Q ⊕ Z) (Two R V) γ) (t : τ) {n : ℕ} {P : γ → ℕ → Prop}, GoodThen c b p n P →
      GoodThen c' b' (p.serve h t) n fun r m => P r.1 m := by
  intro p
  induction p with
  | ret a => intro t n P hp; exact hp
  | draw d k ih => intro t n P hp; exact fun x hx => ih x t (hp x hx)
  | ask y k ih =>
    intro t n P hp
    rcases y with y | z
    · rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by simp [(hQ y).1])
      · refine good_noask (hl y t) fun r => ?_
        have := ih r.1 r.2 (h2 r.1)
        simpa [(hQ y).1] using this
    · show GoodThen c' b' ((h (.inr z) t).bind fun r => (k r.1).serve h r.2) n _
      rw [hr z t]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨(hc z).trans h1, h2⟩
      · exact .inr ⟨(hb z).trans h1, fun v => by rw [hc z]; exact ih _ t (h2 _)⟩

def cSR (k : Kit G) : Empty ⊕ (safeFed k).Z ⊕ (kemGame k).Z → Bool | .inr (.inl f) => isSource (.inr f) | _ => false
def bSR (k : Kit G) (S : List Point) : Empty ⊕ (safeFed k).Z ⊕ (kemGame k).Z → Bool
  | .inr (.inl f) => isSource (.inr f) && !decide ((.inr f : Point) ∈ S) | _ => false
theorem safeFed_good (k : Kit G) (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) (x : SecretCall G) (hx : SecOk H x)
    (sfl : (safeFed k).σ) (hI : Isafe u H sfl) :
    GoodThen (cS (G := G)) (bS (srcOf u H)) ((safeFed k).host x sfl) sfl.2.length fun r m => Isafe u H r.2 ∧ r.2.2.length = m :=
  good_map _ (answer_good k u H x hx sfl.1 sfl.2 hI)
theorem sr_good (k : Kit G) (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) :
    HostGood ((safeFed k).comp (kemGame k)).host (SecOk H) (fun s => Isafe u H s.1) (fun s => s.1.2.length) (cSR k) (bSR k (srcOf u H)) := by
  intro x s hx hI
  obtain ⟨sfl, rg⟩ := s
  have h2 := good_pass ((kemGame k).inner (safeFed k).V) (cS (G := G)) (bS (srcOf u H)) (cSR k) (bSR k (srcOf u H))
    (fun f => .inr (.inl f)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun y t => asksOnly_right_empty _) (fun f t => rfl)
    (fun _ => rfl) (fun _ => rfl) ((safeFed k).host x sfl) rg (safeFed_good k u H x hx sfl hI)
  exact good_map _ (good_mono h2 fun r m ⟨h1, e⟩ => ⟨h1, e⟩)

def liftM {Q'' Z₀ Z : Type} (c : Q'' ⊕ Z → Bool) : Q'' ⊕ Z₀ ⊕ Z → Bool
  | .inl x => c (.inl x) | .inr (.inl _) => false | .inr (.inr z) => c (.inr z)
theorem good_inner {I' Q' α' I'' Q'' α'' Z₀ : Type} {R' : Q' → Type} {R'' : Q'' → Type} (V₀ : Z₀ → Type)
    (M : Layer I' R' α' I'' R'' α'') {okM : Q' → Prop} {I : M.σ → Prop} {μ : M.σ → ℕ} {c b : Q'' ⊕ M.Z → Bool}
    (H : HostGood M.host okM I μ c b) :
    HostGood (M.inner V₀) (Sum.elim okM fun _ => True) I μ (liftM c) (liftM b) := by
  intro y s hy hI
  rcases y with x | z
  · show GoodThen _ _ (right (M.host x s)) _ _
    rw [right_eq_via]
    refine good_via (fun q : Q'' ⊕ M.Z => match q with | .inl g => (Sum.inl g : Q'' ⊕ Z₀ ⊕ M.Z) | .inr z => .inr (.inr z))
      (fun q => by cases q <;> rfl) (fun q => by cases q <;> rfl) (fun q => by cases q <;> rfl) (rightH V₀)
      (fun q => by cases q <;> rfl) (M.host x s) (H x s hy hI)
  · exact .inr ⟨rfl, fun v => ⟨hI, by simp [liftM]⟩⟩
theorem good_comp {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (U : Layer I R α I' R' α') (M : Layer I' R' α' I'' R'' α'') {okU : Q → Prop} {okIn : Q' ⊕ U.Z → Prop}
    {I : M.σ → Prop} {μ : M.σ → ℕ} {c b : Q'' ⊕ U.Z ⊕ M.Z → Bool} (H : HostGood (M.inner U.V) okIn I μ c b)
    (hU : ∀ y su, okU y → AsksOnly okIn (U.host y su)) :
    HostGood (U.comp M).host okU (fun s => I s.2) (fun s => μ s.2) c b := by
  intro y s hy hI
  exact good_map _ (good_mono (good_serve H (U.host y s.1) s.2 (hU y s.1 hy) hI) fun r m ⟨h1, h2⟩ => ⟨h1, h2⟩)
end Refine.MoulinMajorityFull
