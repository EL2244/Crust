import Moulin.Counted.Kept.SoundValue
import MoulinMajority.Counted.Kept.Combined
import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Proof.Combined.Close
open Cost Cost.Circuit MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept.Combined
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Combined MoulinMajority.Counted.Combined.Close
open Cost.Data (code)
open Common (Layer Nothing)
open MoulinMajority.OnBytes (Play Aim Question)
open MoulinMajority.Counted.Cheaters (playPort wrap Prices)
open MoulinMajority.Counted.Forgery.Close (keep seen)
open Cost.Circuit (toState keyBits)
open Cost.Kept (value)
open Cost.Kept.Sound
open scoped ENNReal
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞} [Data Q'] [∀ x, Data (R' x)]

theorem links_move {x : Caps} {c : ℕ → ℕ} {below : Bool} {f f' : Forgery.Call G → Val} {C : ℕ → Chain} {M M' : Reduction} {φ : Shape}
    {s : Val} (e : ∀ w z, value E w M'.ans (pair (f' z) s) = value E w M.ans (pair (f z) s))
    (h : Links x E c R' below f C M φ s) : Links x E c R' below f' C M' φ s := by
  intro j hj a ha g
  have h := h j hj a ha g
  dsimp only at h ⊢
  split_ifs at h ⊢
  · refine ⟨h.1, ?_⟩
    rintro w hw v x' y z ⟨u, hu, e'⟩ i
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e'
    rw [e]; exact h.2 w hw (f u) x' y z ⟨u, hu, congrArg _ e₁⟩ i
  · obtain ⟨τ, h1, b, h2, h3, h4⟩ := h
    refine ⟨τ, h1, b, h2, h3, ?_⟩
    rintro v x' y z ⟨u, hu, e'⟩
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e'
    have := h4 (f u) x' y z ⟨u, hu, congrArg _ e₁⟩
    simp only [e]; exact this
theorem value_wrap (w : Kept.Table) (a : Code) (v t u : Val) :
    value E w (wrap a) (pair (pair (num 0) v) (pair t u)) = value E w (.comp a toView') (pair v (pair t u)) := by
  rw [value_comp, value_comp]; rfl
def Served (G : Setup) (x : Caps) (E : Library) (c : ℕ → ℕ) {Q' : Type} [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] (below : Bool)
    (C : ℕ → Chain) (a : Code) (φ : Shape) (v : Val) : Prop :=
  ∀ t, Links (G := G) x E c R' below code C (answers (.comp a toView')) (beside' φ) (pair t v)

variable [Data I'] [Data α'] [Nonempty α'] [Inj Q'] [Inj α'] {z : ℕ → Search G}
  {U : Layer (Party G → Bytes) (Play.Reply (G := G)) Aim (Party G → Bytes) (Call.Reply (G := G)) α}
  {F : Layer (Party G → Bytes) (Call.Reply (G := G)) α I' R' α'} {e₀ : U.Z → ℕ × Val} {n₀ : (u : U.Z) → Val → U.V u}
  {e : F.Z → ℕ × Val} {n : (u : F.Z) → Val → F.V u} {S₀ : ℕ → Cost.Rep U.σ} {S : ℕ → Cost.Rep F.σ} {f start out b b' d : ℕ} {c c₀ : ℕ → ℕ}
  {M : Reduction} {a : Code} {x : Caps} {y : Cheaters.Prices} {ans : F.σ → (u : Forgery.Call G) → Prog (Q' ⊕ F.Z) (Two R' F.V) u.Reply}
  {view : Val → Val} {φ : Shape} {Φ : Val → ℕ} {below : Bool} {K : ℕ → Chain}
theorem costed (C : Cert' E δ M Play.isOra (U.comp F) (playPort z x.B x.M ⟨f, 0, 0, 0⟩)
      (Port.low E R' (2 ^ 14) (Sum.elim e₀ e) (joint n₀ n)) (twice' S₀ (seen view S)) hostKeys (sized x.B)
      (sized (2 ^ 20 + 2 ^ 16 * G.n)) (sized b') start (fun _ => out) fun _ => 0)
    (he : Injective (Sum.elim e₀ e)) (hm : ∀ u, (E.law (Sum.elim e₀ e u).1 (Sum.elim e₀ e u).2).map (joint n₀ n u) = (U.comp F).ν u)
    (flat : ∀ u s, u.isOra → F.host u s = (·, s) <$> ans s u)
    (ha : ∀ j s t, S j s t → Answers E y.toPrices c₀ b e n (ans s) a below φ (view t))
    (hl : ∀ j s t, S j s t → Served G x E c R' below K a φ (view t))
    (hw : ∀ j s t, S j s t → (φ.fill (view t)).Holds (view t) ∧ φ.Writes keyBits (num 0) (view t) (Φ t) ∧ Φ t < Counted.room x c ∧
      ∃ S' j', Cert' E δ M Play.isOra (U.comp F) (playPort z x.B x.M ⟨f, 0, 0, 0⟩) (Port.low E R' (2 ^ 14) (Sum.elim e₀ e) (joint n₀ n))
        (twice' S₀ (seen view S')) hostKeys (sized x.B) never (sized b') start (fun _ => out) (fun _ => 0) ∧ S' j' s t ∧
        ∀ j'' s' t', S' j'' s' t' → ∃ i, φ.Writes keyBits (view t) (view t') i ∧ i + Φ t ≤ d + Φ t')
    (room : More c₀ c) (hb : b ≤ (Counted.room x c).size) {mk : Val → Bool} {q : ℕ} (plain : Cost.Plain mk a q)
    (hmk : ∀ u : Q', mk (code u) → below) (c0 : (wrapping M a).size + 16 * φ.text + 32 + text K ≤ c 0)
    (c1 : 2 ^ 48 ≤ c 1) (c2 : 2 ^ 18 ≤ c 2) (c3 : q ≤ c 3) (c6 : d < c 6) (c46 : 2 ^ 16 ≤ c 46)
    (hT : start + 10 + (2 ^ 20 + 2 ^ 16 * G.n) + x.M * (f + 16 + x.B) + (out + 6 + x.B + b') ≤ Combined.spent x y c G) {A : Combined.Adversary G}
    (hA : Combined.Brief x A) :
    (Combined.Fast x y E c A (wrapping M a) I' R' α' below ∧ Linked x y E c A (wrapping M a) I' R' α' below) ∧
      ∀ i : I', (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → Cost.Close (2 ^ 14) (δ * (Combined.spent x y c G : ℕ))
        ((Combined.top z (U.comp F) fun s u => right (Prod.fst <$> F.host u s.2)).run A i) (Combined.runs E A (wrapping M a) I' R' α' i) := by
  obtain ⟨h₁, h₂⟩ := Combined.Close.costed C he hm flat ha hw room hb plain hmk (by omega) c1 c2 c3 c6 c46 hT hA
  obtain ⟨h1, -⟩ := (bounded C flat ha room c1 c2 c46).sound (A := A) (N := x.M) Lands.rfl he hm
    (fun i => Within.of_calls (bad := fun u => !u.isOra ∧ (x.B < (code u).size ∨ Wide u)) (fun u h h' => by simp_all)
      (hA.1 i) (hA.2 i).1 (hA.2 i).2) hT
  refine ⟨⟨h₁, beside' φ, fun w => Φ w.fst.snd.fst + 1, K, by rw [text_beside']; omega, h1 ?_⟩, h₂⟩
  rintro j s _ ⟨t, ⟨k₁, k₂, -, g₁, t₀, hS, ht⟩, rfl⟩ hq
  obtain ⟨w1, w2, w3, S', j', C', w4, w5⟩ := hw _ _ _ hS
  have e₂ : t.snd.snd = view t₀ := by rw [ht]; rfl
  refine ⟨Combined.Close.kept C' ⟨k₁, j', rfl, g₁, t₀, w4, ht⟩ ht w2 w3 w5 c6, ?_, fun i hi a' ha' g u u' u'' => ?_⟩
  · dsimp only
    rw [e₂]
    exact links_move (fun w u => value_wrap w a (code u) t _) (hl _ _ _ hS t)
  dsimp only
  rw [e₂]
  obtain ⟨r, r1, r2⟩ := lay_wrap (v := t) ((ha _ _ _ hS).2 i hi a' (hb.trans ha') g u u' u'')
  exact ⟨⟨rfl, w1⟩, r, r1, fun d => (r2 d).trans (more_units room i hi ..)⟩
end MoulinMajority.Counted.Kept.Combined
