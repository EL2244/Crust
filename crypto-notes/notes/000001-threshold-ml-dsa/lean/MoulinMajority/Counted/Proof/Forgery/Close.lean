import Cost.Proof.Paths
import Cost.Proof.Wire
import Moulin.Counted.Bounded
import Moulin.Counted.StateView
import MoulinMajority.Counted.Proof.Forgery.Flat
import MoulinMajority.Counted.Proof.Forgery.Grow
import MoulinMajority.Counted.Proof.Programs.TopClose
import MoulinMajority.Counted.Proof.Programs.TopJoin
open Cost Cost.Circuit MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Forgery.Close
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs (Upper keys_sized)
open Cost.Circuit (toState keyBits)
open Common (Layer)
open scoped ENNReal
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞}

def keep (v : Code) : Code := .pair .fst (.pair .snd (.comp v .snd))
def wrapped (M : Reduction) (p v a : Code) : Reduction :=
  ⟨.comp (keep v) (.comp M.first p), .comp a toView', .comp (keep v) (.comp M.host toState), .comp M.last toState⟩
theorem size_wrapped (M : Reduction) (p v a : Code) : (wrapped M p v a).size ≤ M.size + p.size + 2 * v.size + a.size + 33 := by
  simp only [wrapped, keep, Reduction.size, Code.size]; omega
theorem run_keep {v : Code} {w u : Val} {m : ℕ} (h : run E v w.snd = pure (u, m)) :
    run E (keep v) w = pure (pair w.fst (pair w.snd u), m + 6) := by
  have e : run E (.comp v .snd) w = pure (u, 1 + m + 1) := by rw [run]; exact (congrArg (Prog.bind · _) h).trans rfl
  rw [keep, run, run, run, e]
  exact congrArg (fun n => Prog.ret (_, n)) (by omega)
def seen (view : Val → Val) {σ : Type} (S : ℕ → Cost.Rep σ) : ℕ → Cost.Rep σ := fun k s w => ∃ t, S k s t ∧ w = pair t (view t)
variable [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] [Inj Q'] [Inj α']
  {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {pre : I' → I'}
  {ans : L.σ → (z : Call G) → Prog (Q' ⊕ L.Z) (Two R' L.V) z.Reply} {e : L.Z → ℕ × Val} {n : (z : L.Z) → Val → L.V z}
  {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Cost.Rep L.σ} {rα : Cost.Rep α} {rI' : Cost.Rep I'} {β b b' f start out m m' d : ℕ} {c c' : ℕ → ℕ}
  {M : Reduction} {p v a : Code} {x : Caps} {y : Prices} {view : Val → Val} {φ : Shape} {Φ : Val → ℕ} {below : Bool}
def Later (E : Library) (δ : ℝ≥0∞) (β : ℕ) (M : Reduction) (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α')
    (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (view : Val → Val) (φ : Shape) (Φ : Val → ℕ) (d : ℕ) (s : L.σ) (t : Val) : Prop :=
  ∃ S' j r₁ r₂ r₃ f start out next, Upper E δ β M L J S' r₁ r₂ r₃ f start out next ∧ S' j s t ∧
    ∀ j' s' t', S' j' s' t' → ∃ m, φ.Writes keyBits (view t) (view t') m ∧ m + Φ t ≤ d + Φ t'
theorem moves {r₃ next} (C : Upper E δ β M L J S rα rI' r₃ f start out next) (hJ : Lands J (Port.low E R' (2 ^ 14) e n))
    (z : Call G) (hz : ¬ z.isOra) (hg : (code z).size ≤ β) {s t k} (hS : S k s t) :
    Sim δ (Port.low E R' (2 ^ 14) e n) (fun u (w : Val × ℕ) g => sized (2 ^ 38) u.1 w.1.fst ∧ ∃ k', S k' u.2 w.1.snd ∧ w.2 + g + k' ≤ f + k)
      ((flat L pre ans).host z s) (run E M.host (pair (code z) t)) := by
  have go (u : ByteMove G) (hu : ¬ u.isOra) (l : (code u).size ≤ β) := Sim.lands hJ (C.host u (code u) s t k hu ⟨rfl, hu, l⟩ hS)
  have fin {u : Option Bytes × L.σ} {w : Val × ℕ} {g} : (∃ g', g ≤ g' ∧ sized (2 ^ 38) u.1 w.1.fst ∧
      ∃ k', S k' u.2 w.1.snd ∧ w.2 + g' + k' ≤ f + k) → sized (2 ^ 38) u.1 w.1.fst ∧ ∃ k', S k' u.2 w.1.snd ∧ w.2 + g + k' ≤ f + k :=
    fun ⟨g', a, b, k', d, h⟩ => ⟨b, k', d, by omega⟩
  cases z with
  | committee ρ d => exact (go (.committee ρ d) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | outside h ct u i j v w => exact (go (.outside h ct u i j v w) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | start j d => exact (go (.start j d) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | reply c u v => exact (go (.reply c u v) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | abort c => exact (go (.abort c) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | sign c d => exact (go (.sign c d) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | hedge u j => exact (go (.hedge u j) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | refused c o => exact (go (.refused c o) Bool.false_ne_true hg).mono fun _ _ _ => fin
  | _ => exact absurd rfl hz
theorem kind_lt {z : Call G} (h : z.isOra) : z.kind < 5 := of_decide_eq_true h
theorem bounded (C : Upper E δ β M L J S rα rI' (sized b') f start out 0) (hJ : Lands J (Port.low E R' (2 ^ 14) e n))
    (hα : ∀ a, (code a).size ≤ x.B → rα a (code a)) (hβ : x.B ≤ β)
    (hp : ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → Ev E (code i) (pre i) rI' p m)
    (hv : ∀ j s t, S j s t → ∃ i ≤ m', run E v t = pure (view t, i))
    (ha : ∀ j s t, S j s t → Answers E y c' b e n (ans s) a below φ (view t))
    (hc : ∀ j < 5, ∀ ℓ, steps y c' j ℓ + 6 ≤ steps y c j ℓ) (c1 : 2 ^ 38 ≤ c 1) (c2 : 2 ^ 18 ≤ c 2) :
    Bounded E δ (wrapped M p v a) Call.isOra (fun z => (code z).size ≤ x.B) (fun a => (code a).size ≤ x.B) (flat L pre ans)
      (Port.low E R' (2 ^ 14) e n) (seen view S) (2 ^ 20 + 2 ^ 16 * G.n) (start + m + m' + 8 + (2 ^ 20 + 2 ^ 16 * G.n))
      (c 1 + c 2 * G.n) (c 1) (fun z => steps y c z.kind (code z).size) (f + m' + 13 + x.B) (out + 6 + x.B + b') where
  wide := Nat.le_add_right ..
  first i hi := by
    obtain ⟨w, j, h1, h2, h3⟩ := (hp i hi).out
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run E p (code i)) _) _)
    rw [h1, ← Sim.bind_ret ((flat L pre ans).first i)]
    refine ((Sim.lands hJ (C.first (pre i) w h2)).right' _).bind ?_
    rintro u _ g ⟨z, ⟨g', l, h4, k, h5, h6⟩, rfl⟩
    obtain ⟨i', h7, h8⟩ := hv k _ _ h5
    have := Nat.mul_le_mul_right G.n c2
    change Sim _ _ _ _ (Prog.bind (run E (keep v) z.1) _)
    rw [run_keep h8]
    exact .ret ⟨⟨(keys_sized h4).1, (keys_sized h4).2.trans (by omega)⟩, k, ⟨_, h5, rfl⟩, by dsimp only; omega⟩
  ans z s w k hz := by
    rintro ⟨t, hS, rfl⟩
    rw [flat_call L pre ans z hz]
    refine (congrArg (Sim 0 _ _ _) (run_toView' E a _ t _)).mpr ((((ha k s t hS).1 z hz).right' _).left _ ?_)
    rintro r _ g ⟨u, ⟨h1, h2⟩, rfl⟩
    have := hc _ (kind_lt hz) (code z).size
    exact ⟨⟨h1.1, h1.2.trans (by omega)⟩, rfl, by dsimp only; omega⟩
  host z s w k hz hg := by
    rintro ⟨t, hS, rfl⟩
    change Sim _ _ _ _ (Prog.bind (run E (.comp M.host toState) _) _)
    rw [run_state, ← Sim.bind_ret ((flat L pre ans).host z s)]
    refine ((moves C hJ z hz (hg.trans hβ) hS).right' _).bind ?_
    rintro u _ g ⟨r, ⟨h1, k', h2, h3⟩, rfl⟩
    obtain ⟨i', h7, h8⟩ := hv k' _ _ h2
    change Sim _ _ _ _ (Prog.bind (run E (keep v) r.1) _)
    rw [run_keep h8]
    exact .ret ⟨⟨h1.1, h1.2.trans (by omega)⟩, k', ⟨_, h2, rfl⟩, by dsimp only; omega⟩
  last u s w k hu := by
    rintro ⟨t, hS, rfl⟩
    refine (congrArg (Sim δ _ _ _) (run_state E M.last _ t _)).mpr ((Sim.lands hJ (C.last u (code u) s t k (hα u hu) hS)).right _ ?_)
    rintro r z g ⟨g', l, h1, h2⟩
    exact ⟨h1.1, by have := h1.2; dsimp only; omega⟩
theorem kept (C : Upper E δ β M L J S rα rI' (sized b') f start out 0) (hJ : Lands J (Port.low E R' (2 ^ 14) e n)) (hβ : x.B ≤ β)
    (hv : ∀ j s t, S j s t → ∃ i ≤ m', run E v t = pure (view t, i)) {j s t} (hS : S j s t)
    (h1 : φ.Writes keyBits (num 0) (view t) (Φ t)) (h2 : Φ t < room x c) (h3 : Later E δ β M L J view φ Φ d s t) (c6 : d < c 6) :
    Kept (G := G) x E c R' (wrapped M p v a) (beside' φ) (fun w => Φ w.fst + 1) (pair t (view t)) := by
  refine ⟨⟨0, Nat.succ_pos _, trivial, h1⟩, h2, fun z hz hg => ?_⟩
  obtain ⟨S', j', r₁, r₂, r₃, f', s', o', n', C', hS', H⟩ := h3
  have A := (moves (pre := id) (ans := fun _ _ => pure (Classical.ofNonempty)) C hJ z hz (hg.trans hβ) hS).ends low_grounded 0
  have B := (moves (pre := id) (ans := fun _ _ => pure (Classical.ofNonempty)) C' hJ z hz (hg.trans hβ) hS').ends low_grounded 0
  change Ends _ _ _ _ (Prog.bind (run E (.comp M.host toState) _) _) _
  rw [run_state, ends_bind, ends_bind]
  refine ends_mono ?_ (ends_and A B)
  rintro r i ⟨⟨u, g, ⟨-, k, h4, -⟩, -⟩, u', g', ⟨-, k', h5, -⟩, -⟩
  obtain ⟨i', -, h8⟩ := hv k _ _ h4
  obtain ⟨w, h6, h7⟩ := H k' _ _ h5
  change Ends _ _ _ _ (Prog.bind (run E (keep v) r.1) _) _
  rw [run_keep h8]
  exact ⟨w + 1, ⟨0, Nat.succ_pos _, trivial, h6⟩, show w + 1 + (Φ t + 1) ≤ c 6 + (Φ r.1.snd + 1) by omega⟩
def More (c' c : ℕ → ℕ) : Prop := ∀ j < 5, ∀ i < 64, 48 ≤ i →
  if i = 48 ∨ i = 51 then c' (i + 16 * j) + 6 ≤ c (i + 16 * j) else c' (i + 16 * j) = c (i + 16 * j)
theorem More.same (h : More c' c) {j : ℕ} (hj : j < 5) (i : ℕ) (l : 48 < i ∧ i < 64 ∧ i ≠ 51) : c' (i + 16 * j) = c (i + 16 * j) := by
  have := h j hj i l.2.1 l.1.le; rwa [if_neg (by omega)] at this
theorem More.steps (h : More c' c) (j : ℕ) (hj : j < 5) (ℓ : ℕ) : Forgery.steps y c' j ℓ + 6 ≤ Forgery.steps y c j ℓ := by
  have := h j hj 48 (by omega) le_rfl; rw [if_pos (.inl rfl)] at this
  simp (disch := omega) only [Forgery.steps, h.same hj]; omega
theorem More.units (h : More c' c) (j : ℕ) (hj : j < 5) (a g ℓ p : ℕ) : Forgery.units c' a g j ℓ p + 6 ≤ Forgery.units c a g j ℓ p := by
  have := h j hj 51 (by omega) (by omega); rw [if_pos (.inr rfl)] at this
  simp (disch := omega) only [Forgery.units, h.same hj]; omega
instance inj_reply : ∀ z : Call G, Inj z.Reply
  | .h y => Part.inj_reply (G := G) (.h y) | .a y => Part.inj_reply (G := G) (.a y) | .hash y => Part.inj_reply (G := G) (.hash y)
  | .g .. | .prf .. => ⟨fun _ _ h => Val.num.inj h⟩
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => Part.inj_reply (G := G) (.abort 0)
theorem costed (C : Upper E δ β M L J S rα rI' (sized b') f start out 0) (hJ : Lands J (Port.low E R' (2 ^ 14) e n))
    (he : Injective e) (hm : ∀ z, (E.law (e z).1 (e z).2).map (n z) = L.ν z)
    (hα : ∀ a, (code a).size ≤ x.B → rα a (code a)) (hβ : x.B ≤ β)
    (hp : ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → Ev E (code i) (pre i) rI' p m)
    (hv : ∀ j s t, S j s t → ∃ i ≤ m', run E v t = pure (view t, i))
    (ha : ∀ j s t, S j s t → Answers E y c' b e n (ans s) a below φ (view t))
    (hw : ∀ j s t, S j s t → (φ.fill (view t)).Holds (view t) ∧ φ.Writes keyBits (num 0) (view t) (Φ t) ∧ Φ t < room x c ∧
      Later E δ β M L J view φ Φ d s t)
    {mk : Val → Bool} {q : ℕ} (plain : Cost.Plain mk a q) (hmk : ∀ z : Q', mk (code z) → below) (hb : b ≤ (room x c).size)
    (more : More c' c) (c0 : M.size + p.size + 2 * v.size + a.size + 16 * φ.text + 65 ≤ c 0)
    (c1 : 2 ^ 38 ≤ c 1) (c2 : 2 ^ 18 ≤ c 2) (c3 : q ≤ c 3) (c6 : d < c 6) {T : ℕ}
    (hT : start + m + m' + 8 + (2 ^ 20 + 2 ^ 16 * G.n) + x.M * (f + m' + 13 + x.B) + (out + 6 + x.B + b') ≤ T)
    {A : Adversary G α} (hA : Brief x A) :
    Costed x E c A (wrapped M p v a) I' R' α' T (fun z => steps y c z.kind (code z).size) below ∧
      ∀ i : I', (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n →
        Cost.Close (2 ^ 14) (δ * T) ((flat L pre ans).run A i) (runs E A (wrapped M p v a) I' R' α' i) := by
  obtain ⟨h1, h2⟩ := (bounded C hJ hα hβ hp hv ha more.steps c1 c2).sound (A := A) (N := x.M) Lands.rfl he hm
    (fun i => Within.of_calls (bad := fun z => !z.isOra ∧ x.B < (code z).size) (fun z h h' => by simp_all) (hA.1 i) (hA.2 i).1 (hA.2 i).2) hT
  refine ⟨⟨beside' φ, fun w => Φ w.fst + 1, by have := size_wrapped M p v a; rw [text_beside']; omega, h1 ?_,
    (wrapped M p v a).pointwise _ (Cost.Plain.mono (m := mk) (c := .comp a toView') inferInstance (by simpa using c3)) hmk⟩, h2⟩
  rintro j s _ ⟨t, hS, rfl⟩ hq
  obtain ⟨w1, w2, w3, w4⟩ := hw j s t hS
  refine ⟨hq, kept C hJ hβ hv hS w2 w3 w4 c6, fun i hi a' ha' g u u' u'' => ⟨⟨rfl, w1⟩, ?_⟩⟩
  obtain ⟨r, r1, r2⟩ := lay_view' (v := t) ((ha j s t hS).2 i hi a' (hb.trans ha') g u u' u'')
  exact ⟨r, r1, fun d => (r2 d).trans (more.units i hi ..)⟩
theorem Later.nought {r₃ next} (C : Upper E δ β M L J S rα rI' r₃ f start out next) {j s t} (h : S j s t) :
    Later E δ β M L J view nought' (fun _ => 0) 0 s t := ⟨S, j, _, _, _, _, _, _, _, C, h, fun _ _ _ _ => ⟨0, trivial, le_rfl⟩⟩

abbrev upView (t₁ t₂ u t₃ : Val) : Val := pair t₁.snd (pair t₂.snd (pair u t₃.snd))
def upHeld (b κ₁ κ₂ κ₃ : ℕ) (t₁ t₂ t₃ : Val) : ℕ :=
  t₁.fst.nat * (4 * κ₁ + b + 8) + t₂.fst.nat * (4 * κ₂ + (2 ^ 28 + 1) + 8) + t₃.fst.nat * (4 * κ₃ + 2049 + 8) + 3
section
variable {κ₁ κ₂ κ₃ n₁ n₂ n₃ l₁ l₂ l₃ : ℕ} {t₁ t₂ t₃ w₁ w₂ w₃ u u' : Val}
theorem up_writes {i₁ i₂ i₃ : ℕ} (h₁ : (marked' (.bits b)).Writes keyBits t₁.snd w₁.snd i₁)
    (h₂ : (marked' (.bits (2 ^ 28 + 1))).Writes keyBits t₂.snd w₂.snd i₂) (h₃ : (marked' (.bits 2049)).Writes keyBits t₃.snd w₃.snd i₃) :
    (upForm b).Writes keyBits (upView t₁ t₂ u t₃) (upView w₁ w₂ u' w₃) (i₁ + i₂ + i₃ + 3) :=
  ⟨i₁, by omega, h₁, i₂, by omega, h₂, 0, by omega, trivial, (show i₃ = i₁ + i₂ + i₃ + 3 - i₁ - 1 - i₂ - 1 - 0 - 1 by omega) ▸ h₃⟩
theorem up_holds (h₁ : Tab κ₁ b n₁ t₁) (h₂ : Tab κ₂ (2 ^ 28 + 1) n₂ t₂) (h₃ : Tab κ₃ 2049 n₃ t₃) (l : b ≤ 2 ^ 64) :
    ((upForm b).fill (upView t₁ t₂ u t₃)).Holds (upView t₁ t₂ u t₃) ∧
      (upForm b).Writes keyBits (num 0) (upView t₁ t₂ u t₃) (upHeld b κ₁ κ₂ κ₃ t₁ t₂ t₃) :=
  ⟨⟨h₁.holds le_rfl (num 0), h₂.holds le_rfl (num 0), rfl, h₃.holds le_rfl (num 0)⟩,
    up_writes (t₁ := num 0) (t₂ := num 0) (t₃ := num 0) (u := num 0) (h₁.writes l _) (h₂.writes (by norm_num) _) (h₃.writes (by norm_num) _)⟩
theorem up_later (h₁ : Tab κ₁ b n₁ t₁) (h₂ : Tab κ₂ (2 ^ 28 + 1) n₂ t₂) (h₃ : Tab κ₃ 2049 n₃ t₃) (g₁ : Tab κ₁ b l₁ w₁)
    (g₂ : Tab κ₂ (2 ^ 28 + 1) l₂ w₂) (g₃ : Tab κ₃ 2049 l₃ w₃) (s₁ : Since κ₁ t₁ w₁) (s₂ : Since κ₂ t₂ w₂) (s₃ : Since κ₃ t₃ w₃)
    (l : b ≤ 2 ^ 64) : ∃ i, (upForm b).Writes keyBits (upView t₁ t₂ u t₃) (upView w₁ w₂ u' w₃) i ∧
      i + upHeld b κ₁ κ₂ κ₃ t₁ t₂ t₃ ≤ 3 + upHeld b κ₁ κ₂ κ₃ w₁ w₂ w₃ := by
  refine ⟨_, up_writes (s₁.writes h₁ g₁ l _) (s₂.writes h₂ g₂ (by norm_num) _) (s₃.writes h₃ g₃ (by norm_num) _), ?_⟩
  have e {i j : ℕ} (h : i ≤ j) (r : ℕ) : (j - i) * r + i * r = j * r := by rw [← add_mul, Nat.sub_add_cancel h]
  unfold upHeld
  generalize 4 * κ₁ + b + 8 = r₁; generalize 4 * κ₂ + (2 ^ 28 + 1) + 8 = r₂; generalize 4 * κ₃ + 2049 + 8 = r₃
  have := e s₁.1 r₁; have := e s₂.1 r₂; have := e s₃.1 r₃
  omega
end
end MoulinMajority.Counted.Forgery.Close
