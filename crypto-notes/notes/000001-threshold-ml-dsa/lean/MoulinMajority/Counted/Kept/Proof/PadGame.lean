import Moulin.Counted.Kept.SoundValue
import Moulin.Counted.Lay
import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Proof.Forgery.Close
open Cost Cost.Kept MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit Cost.Kept.Sound
open Cost.Circuit.Shape (known node bits)
open Cost.Data (code)
open Cost.Kept (Table value)
open scoped ENNReal

section
variable {below : Bool} {a g : ℕ} {E : Library} {C : Chain} {M M' : Reduction} {φ : Shape} {X X' : Set (Val × ℕ × ℕ × ℕ)} {s : Val}
  {T T' : Kept.Table → Prop}
def Same (E : Library) (M M' : Reduction) (X X' : Set (Val × ℕ × ℕ × ℕ)) (s s' : Val) : Prop :=
  ∀ v' u, (v', u) ∈ X' → ∃ v, (v, u) ∈ X ∧ ∀ w, value E w M.ans (pair v s) = value E w M'.ans (pair v' s')
theorem Chained.mono {n n₁ : ℕ} {n' n₁' : ℕ → ℕ → Need → ℕ} (h : Chained below a g E C T M φ X n n' s) (hT : ∀ w, T' w → T w)
    (hX : Same E M M' X X' s s) (hn : n ≤ n₁) (hn' : ∀ k ℓ d, n' k ℓ d ≤ n₁' k ℓ d) : Chained below a g E C T' M' φ X' n₁ n₁' s := by
  obtain ⟨τ, hτ, c, h0, h1, h2⟩ := h
  refine ⟨τ, hτ, c, h0, fun m => ⟨(h1 m).1, ?_⟩, fun v' x y z hv => ?_⟩
  · obtain ⟨r, e1, e2, e3⟩ := (h1 m).2; exact ⟨r, e1, e2, e3.trans hn⟩
  obtain ⟨v, hv, e⟩ := hX _ _ hv
  intro m ℓ hb
  obtain ⟨⟨r, e1, e2⟩, e3⟩ := h2 v x y z hv hb
  exact ⟨⟨r, e1, fun d => (e2 d).trans (hn' ..)⟩, fun w hw => e w ▸ e3 w (hT w hw)⟩
theorem Picked.mono {n n₁ : Need → ℕ} (h : Picked below a g E C T M φ X n s) (hT : ∀ w, T' w → T w)
    (hX : Same E M M' X X' s s) (hn : ∀ d, n d ≤ n₁ d) : Picked below a g E C T' M' φ X' n₁ s := by
  obtain ⟨⟨r, e1, e2⟩, h⟩ := h
  refine ⟨⟨r, e1, fun d => (e2 d).trans (hn d)⟩, fun w hw v' x y z hv i => ?_⟩
  obtain ⟨v, hv, e⟩ := hX _ _ hv
  exact e w ▸ h w (hT w hw) v x y z hv i
end
def Wider (c c' : ℕ → ℕ) : Prop := ∀ i < 223, 128 ≤ i → c i ≤ c' i
instance {c c' : ℕ → ℕ} : Decidable (Wider c c') := by unfold Wider; infer_instance
section
variable {G : Setup} {E : Library} {c c' : ℕ → ℕ} {b j e : ℕ} {below : Bool} {C : Chain} {a a' : Code} {φ : Shape} {v : Val}
theorem takes_more (h : Wider c c') (hj : j < 5) (g : ℕ) : takes c g j ≤ takes c' g j := by
  unfold takes; gcongr <;> exact h _ (by omega) (by omega)
theorem ends_more (h : Wider c c') (hj : j < 5) (a g k ℓ p : ℕ) : ends c a g j k ℓ p ≤ ends c' a g j k ℓ p := by
  have H (i : ℕ) (l : i < 15 := by omega) : c (144 + 16 * j + i) ≤ c' (144 + 16 * j + i) := h _ (by omega) (by omega)
  have u : (if k ≤ c (144 + 16 * j + 8) then (c (144 + 16 * j + 9) + c (144 + 16 * j + 10) * a) * a + c (144 + 16 * j + 11) * g else 0) ≤
      if k ≤ c' (144 + 16 * j + 8) then (c' (144 + 16 * j + 9) + c' (144 + 16 * j + 10) * a) * a + c' (144 + 16 * j + 11) * g else 0 := by
    have := H 8
    split_ifs
    · gcongr <;> exact H _
    · omega
    · exact Nat.zero_le _
    · rfl
  unfold ends; dsimp only; gcongr <;> exact H _
theorem same_calls (h : ∀ w z, value E w a (pair z v) = value E w a' (pair z v)) (X) : Same E (answers a) (answers a') X X v v :=
  fun z _ hz => ⟨z, hz, fun w => h w z⟩
theorem Serves.le (h : Serves G E c b below j C a φ v) (e : ∀ w z, value E w a (pair z v) = value E w a' (pair z v))
    (h1 : ∀ g, takes c g j ≤ takes c' g j) (h2 : ∀ a g k ℓ p, ends c a g j k ℓ p ≤ ends c' a g j k ℓ p) :
    Serves G E c' b below j C a' φ v := fun i hi g => by
  have := h i hi g
  split_ifs at this ⊢
  exacts [this.mono (fun _ => id) (same_calls e _) fun _ => h2 .., this.mono (fun _ => id) (same_calls e _) (h1 _) fun _ _ _ => h2 ..]
theorem Serves.more (h : Serves G E c b below j C a φ v) (hj : j < 5) (e : Wider c c') : Serves G E c' b below j C a φ v :=
  h.le (fun _ _ => rfl) (takes_more e hj) (ends_more e hj)
theorem links_of {Q' : Type} [Data Q'] {R' : Q' → Type} [∀ z, Data (R' z)] {x : Caps} {f : Call G → Val} {C : ℕ → Chain} {M : Reduction}
    (h : ∀ j < 5, Serves G E c' b below j (C j) a φ v) (more : Wider c' c) (hb : b ≤ (room x c).size)
    (e : ∀ z : Call G, z.kind < 5 → ∀ w, value E w a (pair (code z) v) = value E w M.ans (pair (f z) v)) :
    Links x E c R' below f C M φ v := fun j hj i hi g => by
  have := (h j hj).more hj more i (hb.trans hi) g
  have S : Same E (answers a) M (callsOf G j) {u | ∃ z : Call G, z.kind = j ∧ u = (f z, strings z)} v v := by
    rintro _ _ ⟨z, hz, u⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj u
    exact ⟨code z, ⟨z, hz, rfl⟩, e z (hz ▸ hj)⟩
  dsimp only
  split_ifs at this ⊢
  exacts [this.mono (fun _ _ => trivial) S fun _ => le_rfl, this.mono (fun _ _ => trivial) S le_rfl fun _ _ _ => le_rfl]
end

abbrev pastView : Code := .pair .fst (.comp toView' .snd)
def Chain.viewed (C : Chain) (j : ℕ) : Chain :=
  ⟨⟨C.step, .comp C.fin (if j = 1 then toView' else pastView), C.b, C.r⟩, .comp C.tab .snd⟩
theorem size_viewed (C : Chain) (j : ℕ) : (C.viewed j).size ≤ C.size + 12 := by
  simp only [Chain.viewed, Chain.size]; split_ifs <;> simp only [Code.size] <;> omega
section
variable {L : Lent} {below : Bool} {a g j : ℕ} {E : Library} {C : Chain} {c : Code} {p q h h' u : Shape} {X : Set (Val × ℕ × ℕ × ℕ)} {s t : Val}
  {w : Kept.Table} {T : Kept.Table → Prop}
theorem both_node : ∀ u : Shape, u.both (node p q) = node u (node p q) | .known _ | .node .. | .cell .. | .table .. => rfl
theorem lay_after {c' : Code} {m : ℕ} {z : Laid} (f : Flows L a g c' h u fun _ => m) (hz : z ∈ lay L a g c u) :
    ∃ z' ∈ lay L a g (.comp c c') h, z'.out = z.out ∧ ∀ d, z'.pre + (z'.back d).1 ≤ z.pre + (z.back d).1 + m + 1 :=
  f.comp ⟨z, hz, rfl, fun _ => le_rfl⟩
theorem flows_view : Flows L a g toView' (node u (node (known t) (node p q))) (node u (node p q)) fun _ => 5 :=
  by rw [← both_node (p := p) (q := q) u]; exact flows_fst.pair (flows_snd.comp flows_snd)
theorem flows_past : Flows L a g pastView (node (node h h') (node u (node (known t) (node p q)))) (node (node h h') (node u (node p q)))
    fun _ => 9 := flows_fst.pair (flows_snd.comp flows_view)
theorem value_view (v : Val) : value E w (.comp c toView') (pair v (pair t s)) = value E w c (pair v s) := value_comp ..
theorem value_past (v v' : Val) : value E w (.comp c pastView) (pair v (pair v' (pair t s))) = value E w c (pair v (pair v' s)) :=
  value_comp ..
theorem kept_viewed (y : ℕ) (v : Val) : ∀ m, (C.viewed j).kept E w y v m = C.kept E w y v m
  | 0 => rfl
  | m + 1 => by rw [Chain.kept, Chain.kept, kept_viewed y v m]; rfl
theorem lay_tab {z : Laid} (hz : z ∈ lay L a g c u) : ∃ z' ∈ lay L a g (.comp c .snd) (node h u), z'.out = z.out ∧ z'.pre = z.pre + 2 := by
  have e : ∃ y ∈ lay L a g .snd (node h u), y.out = u ∧ y.pre = 1 := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨y, e1, rfl, e3⟩ := e
  rw [lay, Option.mem_def.1 e1, Option.bind_eq_bind, Option.bind_some, Option.mem_def.1 hz, Option.bind_some]
  exact ⟨_, rfl, rfl, by dsimp only; omega⟩
theorem Chained.viewed {n n'} (hj : j ≠ 1) (H : Chained below a g E C T (answers c) (node p q) X n n' s) :
    Chained below a g E (C.viewed j) T (answers (.comp c toView')) (beside' (node p q)) X n (fun k ℓ d => n' k ℓ d + 12) (pair t s) := by
  obtain ⟨τ, hτ, r, h0, h1, H⟩ := H
  obtain ⟨τ', e1, e2, e3⟩ := lay_tab (h := known t) hτ
  refine ⟨τ', e1, r, h0, h1, fun v x y z hv => ?_⟩
  intro m ℓ hb
  obtain ⟨⟨o, o1, o2⟩, H⟩ := H v x y z hv hb
  obtain ⟨o', i1, -, i3⟩ := lay_after (flows_past (t := t)) o1
  rw [e2]
  refine ⟨⟨o', by simp only [Chain.viewed, if_neg hj]; exact i1, fun d => by have := i3 d; have := o2 d; dsimp only; omega⟩, fun w hw => ?_⟩
  obtain ⟨u, u1, u2⟩ := H w hw
  exact ⟨u, by rw [kept_viewed]; exact u1, by simp only [Chain.viewed, if_neg hj, value_past, value_view]; exact u2⟩
theorem Picked.viewed {n} (H : Picked below a g E C T (answers c) (node p q) X n s) :
    Picked below a g E (C.viewed 1) T (answers (.comp c toView')) (beside' (node p q)) X (fun d => n d + 6) (pair t s) := by
  obtain ⟨⟨z, h1, h2⟩, H⟩ := H
  obtain ⟨z', e1, -, e3⟩ := lay_after (flows_view (t := t)) h1
  refine ⟨⟨z', e1, fun d => by have := e3 d; have := h2 d; dsimp only; omega⟩, fun w hw v x y z hv i => ?_⟩
  simp only [Chain.viewed, if_true, value_view]; exact H w hw v x y z hv i
end
def past (c : ℕ → ℕ) (i : ℕ) : ℕ := c i + if i = 160 then 6 else if 144 ≤ i ∧ i % 16 = 0 then 12 else 0
section
variable {G : Setup} {E : Library} {c : ℕ → ℕ} {b j : ℕ} {below : Bool} {C : Chain} {a : Code} {φ p q : Shape} {v t : Val}
theorem ends_past (hj : j < 5) (a g k ℓ p : ℕ) : ends (past c) a g j k ℓ p = ends c a g j k ℓ p + if j = 1 then 6 else 12 := by
  have H (i : ℕ) (l : 0 < i ∧ i < 15 := by omega) : past c (144 + 16 * j + i) = c (144 + 16 * j + i) := by
    rw [past, if_neg (by omega), if_neg (by omega)]; rfl
  have H0 : past c (144 + 16 * j + 0) = c (144 + 16 * j + 0) + if j = 1 then 6 else 12 := by
    rw [past]; split_ifs <;> omega
  unfold ends; dsimp only
  simp only [H0, H 1, H 2, H 3, H 4, H 5, H 6, H 7, H 8, H 9, H 10, H 11, H 12, H 13, H 14]; omega
theorem takes_past (hj : j < 5) (g : ℕ) : takes (past c) g j = takes c g j := by
  simp only [takes, past]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
theorem Serves.viewed (hj : j < 5) (H : Serves G E c b below j C a (node p q) v) :
    Serves G E (past c) b below j (C.viewed j) (.comp a toView') (beside' (node p q)) (pair t v) := fun i hi g => by
  have := H i hi g
  simp only [ends_past hj, takes_past hj]
  split_ifs at this ⊢ with e
  · subst e; exact this.viewed
  · exact this.viewed e
def blind : Code → Bool
  | .fst | .num _ => true | .comp _ c => blind c | .pair c c' => blind c && blind c' | .ite k c c' => blind k && blind c && blind c'
  | _ => false
theorem blind_value {w : Kept.Table} {z s s' : Val} : ∀ {c : Code}, blind c → value E w c (pair z s) = value E w c (pair z s')
  | .fst, _ | .num _, _ => rfl
  | .comp _ c, h => by rw [value_comp, value_comp, blind_value (c := c) h]
  | .pair c c', h => by
    simp only [blind, Bool.and_eq_true] at h
    rw [value_pair, value_pair, blind_value h.1, blind_value h.2]
  | .ite k c c', h => by
    simp only [blind, Bool.and_eq_true] at h
    rw [value_ite, value_ite, blind_value h.1.1, blind_value h.1.2, blind_value h.2]
theorem Serves.blind (h : Kept.blind a) (H : Serves G E c b below j C a φ (pair t v)) :
    Serves G E c b below j C (.comp a toView') φ (pair t v) :=
  H.le (fun _ _ => (blind_value h).trans (value_view _).symm) (fun _ => le_rfl) fun _ _ _ _ _ => le_rfl
end

section
open MoulinMajority.Counted.Programs (Upper)
open Common (Layer)
open MoulinMajority.Counted.Forgery (Call Kept Costed Brief steps flat)
open MoulinMajority.Counted.Forgery.Close (Later More bounded costed)
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞}
  [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] [Inj Q'] [Inj α']
  {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {pre : I' → I'}
  {ans : L.σ → (z : Call G) → Prog (Q' ⊕ L.Z) (Two R' L.V) z.Reply} {e : L.Z → ℕ × Val} {n : (z : L.Z) → Val → L.V z}
  {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Cost.Rep L.σ} {rα : Cost.Rep α} {rI' : Cost.Rep I'} {β b b' f start out m m' d : ℕ} {c c' c'' : ℕ → ℕ}
  {M : Reduction} {p v a : Code} {x : Caps} {y : Prices} {view : Val → Val} {φ : Shape} {Φ : Val → ℕ} {below : Bool}
  {K : ℕ → Chain}
theorem linked (C : Upper E δ β M L J S rα rI' (sized b') f start out 0) (hJ : Lands J (Port.low E R' (2 ^ 14) e n))
    (he : Injective e) (hm : ∀ z, (E.law (e z).1 (e z).2).map (n z) = L.ν z)
    (hα : ∀ a, (code a).size ≤ x.B → rα a (code a)) (hβ : x.B ≤ β)
    (hp : ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → Ev E (code i) (pre i) rI' p m)
    (hv : ∀ j s t, S j s t → ∃ i ≤ m', run E v t = pure (view t, i))
    (ha : ∀ j s t, S j s t → Answers E y c' b e n (ans s) a below φ (view t) ∧
      ∀ u, ∀ i < 5, Serves G E c'' b below i (K i) (.comp a toView') (beside' φ) (pair u (view t)))
    (hw : ∀ j s t, S j s t → (φ.fill (view t)).Holds (view t) ∧ φ.Writes keyBits (num 0) (view t) (Φ t) ∧ Φ t < room x c ∧
      Later E δ β M L J view φ Φ d s t)
    {mk : Val → Bool} {q : ℕ} (plain : Cost.Plain mk a q) (hmk : ∀ z : Q', mk (code z) → below) (hb : b ≤ (room x c).size)
    (more : More c' c) (wider : Wider c'' c) (c0 : M.size + p.size + 2 * v.size + a.size + 16 * φ.text + 65 + text K ≤ c 0)
    (c1 : 2 ^ 38 ≤ c 1) (c2 : 2 ^ 18 ≤ c 2) (c3 : q ≤ c 3) (c6 : d < c 6)
    (hT : start + m + m' + 8 + (2 ^ 20 + 2 ^ 16 * G.n) + x.M * (f + m' + 13 + x.B) + (out + 6 + x.B + b') ≤ spent x y c G)
    {A : Forgery.Adversary G α} (hA : Forgery.Brief x A) :
    (Fast x y E c A (wrapped M p v a) I' R' α' below ∧ Linked x y E c A (wrapped M p v a) I' R' α' below) ∧
      ∀ i : I', (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n →
        Cost.Close (2 ^ 14) (δ * spent x y c G) ((Forgery.flat L pre ans).run A i) (runs E A (wrapped M p v a) I' R' α' i) := by
  have old := costed C hJ he hm hα hβ hp hv (fun j s t h => (ha j s t h).1) hw plain hmk hb more (le_of_add_le_left c0) c1 c2 c3 c6 hT hA
  obtain ⟨h1, -⟩ := (bounded C hJ hα hβ hp hv (fun j s t h => (ha j s t h).1) more.steps c1 c2).sound (A := A) (N := x.M) Lands.rfl he hm
    (fun i => Within.of_calls (bad := fun z => !z.isOra ∧ x.B < (code z).size) (fun z h h' => by simp_all) (hA.1 i) (hA.2 i).1 (hA.2 i).2) hT
  refine ⟨⟨old.1, beside' φ, fun w => Φ w.fst + 1, K, by have := size_wrapped M p v a; rw [text_beside']; omega, h1 ?_⟩, old.2⟩
  rintro j s _ ⟨t, hS, rfl⟩ -
  obtain ⟨w1, w2, w3, w4⟩ := hw j s t hS
  refine ⟨Close.kept C hJ hβ hv hS w2 w3 w4 c6, links_of ((ha j s t hS).2 t) wider hb fun _ _ _ => rfl,
    fun i hi a' ha' g u u' u'' => ⟨⟨rfl, w1⟩, ?_⟩⟩
  obtain ⟨r, r1, r2⟩ := lay_view' (v := t) ((ha j s t hS).1.2 i hi a' (hb.trans ha') g u u' u'')
  exact ⟨r, r1, fun d => (r2 d).trans (more.units i hi ..)⟩
end
end MoulinMajority.Counted.Kept
