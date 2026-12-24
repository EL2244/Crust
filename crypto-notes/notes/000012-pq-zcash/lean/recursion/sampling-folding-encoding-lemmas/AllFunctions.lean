import Mathlib
import OneBitLock
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 1024
open Finset BigOperators
namespace RandomizedEncoding

section all
variable {X X' Y Y' : Type} [AddCommGroup X] [AddCommGroup X']
/-- error, random bits and output bits of one gadget, with τ = T+1 -/
noncomputable def err (T n : ℕ) : ℝ := 1 / 2 ^ (T + 1) + (T + 1) / (2 * 4 ^ n)
def coins (T n : ℕ) : ℕ := (T + 1) * (4 * n + 5) - 2
def outs (T n : ℕ) : ℕ := (T + 1) * (4 * n + 5)
/-- the shape of the inputs of a gadget: three affine forms and a quadratic one -/
def Cubic (v : X → Fin 4 → F) : Prop := Aff (v · 0) ∧ Aff (v · 1) ∧ Aff (v · 2) ∧ Quad (v · 3)
lemma Cubic.comp {v : X → Fin 4 → F} {π : X' → X} (h : Cubic v) (hπ : Aff π) : Cubic fun x => v (π x) :=
  ⟨h.1.comp hπ, h.2.1.comp hπ, h.2.2.1.comp hπ, h.2.2.2.comp hπ⟩
/-- f has a perfect encoding with a random bits, whose output is b quadratic bits and g bits of the form xyz+m -/
def Made (f : X → Y) (g a b : ℕ) : Prop :=
  ∃ (R W : Type) (_ : AddCommGroup R) (_ : Module F R) (_ : Fintype R) (_ : AddCommGroup W) (_ : Module F W)
    (_ : Fintype W) (q : X × R → W) (v : Fin g → X × R → Fin 4 → F), Quad q ∧ (∀ i, Cubic (v i)) ∧
    IsRE f (fun x r => (q (x, r), fun i => cub (v i (x, r)))) 0 ∧ Fintype.card R = 2 ^ a ∧ Fintype.card W = 2 ^ b
def Has (f : X → Y) : Prop := ∃ g a b, Made f g a b
variable {g a b g' a' b' : ℕ}
lemma IsRE.out {X R W W' : Type} [Fintype R] [Nonempty R] {ε : ℝ} {f : X → Y} {e : X → R → W} (h : IsRE f e ε)
    (u : W → W') (v : W' → W) (hv : ∀ w, v (u w) = w) : IsRE f (fun x r => u (e x r)) ε := by
  obtain ⟨⟨d, hd⟩, S, _, _, s, hs⟩ := h
  exact ⟨⟨fun w => d (v w), fun x r => by simp [hv, hd]⟩, S, _, ‹_›, fun y t => u (s y t), fun x => (hs x).map u⟩
lemma IsRE.refl {X : Type} (f : X → Y) : IsRE f (fun x (_ : PUnit) => f x) 0 :=
  ⟨⟨id, fun _ _ => rfl⟩, PUnit, inferInstance, inferInstance, fun y _ => y,
    fun x => Close.bij id Function.bijective_id fun _ => rfl⟩
lemma Made.self {W : Type} [AddCommGroup W] [Module F W] [Fintype W] {f : X → W} (h : Quad f)
    (hb : Fintype.card W = 2 ^ b) : Made f 0 0 b :=
  ⟨PUnit, W, inferInstance, inferInstance, inferInstance, _, ‹_›, _, fun p => f p.1, Fin.elim0, h.comp (by fun_prop),
    fun i => i.elim0, by
      convert (IsRE.refl f).out (fun w => (w, (Fin.elim0 : Fin 0 → F))) Prod.fst fun _ => rfl, by simp, hb⟩
lemma Made.concat {f : X → Y} {f' : X → Y'} (h : Made f g a b) (k : Made f' g' a' b') :
    Made (fun x => (f x, f' x)) (g + g') (a + a') (b + b') := by
  obtain ⟨R, W, _, _, _, _, _, _, q, v, hq, hv, r, c, d⟩ := h
  obtain ⟨R', W', _, _, _, _, _, _, q', v', hq', hv', r', c', d'⟩ := k
  have π : Aff fun p : X × R × R' => (p.1, p.2.1) := by fun_prop
  have π' : Aff fun p : X × R × R' => (p.1, p.2.2) := by fun_prop
  refine ⟨R × R', W × W', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Fin.append (fun i p => v i (p.1, p.2.1)) fun i p => v' i (p.1, p.2.2), (hq.comp π).mk (hq'.comp π'), fun i => ?_,
    ?_, by simp [c, c', pow_add], by simp [d, d', pow_add]⟩
  · cases i using Fin.addCases
    · rw [Fin.append_left]; exact (hv _).comp π
    · rw [Fin.append_right]; exact (hv' _).comp π'
  · convert (r.concat r').out (fun w => ((w.1.1, w.2.1), Fin.append w.1.2 w.2.2))
      (fun w => ((w.1.1, fun i => w.2 (.castAdd _ i)), w.1.2, fun i => w.2 (.natAdd _ i))) (by simp) using 1
    · funext x r; congr 1; funext i; cases i using Fin.addCases <;> simp
    · simp
lemma Made.comp {R : Type} [AddCommGroup R] [Module F R] [Fintype R] {f : X → Y} {e : X → R → Y'}
    (h : IsRE f e 0) (c : Fintype.card R = 2 ^ a) (k : Made (fun p : X × R => e p.1 p.2) g a' b) :
    Made f g (a + a') b := by
  obtain ⟨R', W, _, _, _, _, _, _, q, v, hq, hv, r, c', d⟩ := k
  have π : Aff fun p : X × R × R' => ((p.1, p.2.1), p.2.2) := by fun_prop
  exact ⟨R × R', W, inferInstance, inferInstance, inferInstance, _, ‹_›, _, _, _, hq.comp π, fun i => (hv i).comp π,
    by simpa using h.comp r, by simp [c, c', pow_add], d⟩
lemma Made.cub {x y z m : X → F} (hx : Aff x) (hy : Aff y) (hz : Aff z) (hm : Quad m) :
    Made (fun v => x v * y v * z v + m v) 1 0 0 :=
  have π : Aff (Prod.fst : X × PUnit → X) := by fun_prop
  ⟨PUnit, PUnit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => (),
    fun _ p => ![x p.1, y p.1, z p.1, m p.1], (Aff.const _).quad,
    fun _ => ⟨hx.comp π, hy.comp π, hz.comp π, hm.comp π⟩,
    (IsRE.refl _).out (fun w => ((), fun _ : Fin 1 => w)) (·.2 0) fun _ => rfl, by simp, by simp⟩
lemma Made.congr {f : X → Y} {f' : X → Y'} (h : Made f g a b) (u : Y → Y') (v : Y' → Y)
    (hu : ∀ x, u (f x) = f' x) (hv : ∀ x, v (f' x) = f x) : Made f' g a b := by
  obtain ⟨R, W, _, _, _, _, _, _, q, w, hq, hw, r, c⟩ := h
  exact ⟨R, W, _, ‹_›, _, _, ‹_›, _, q, w, hq, hw, r.congr u v hu hv le_rfl, c⟩
lemma Made.pi : ∀ (k : ℕ) (f : Fin k → X → Y) (g a b : Fin k → ℕ), (∀ i, Made (f i) (g i) (a i) (b i)) →
    Made (fun x i => f i x) (∑ i, g i) (∑ i, a i) (∑ i, b i)
  | 0, f, _, _, _, _ => by
    simpa using (Made.self (b := 0) (Aff.const (X := X) PUnit.unit).quad (by simp)).congr
      (fun _ => Fin.elim0) (fun _ => ()) (f' := fun x i => f i x) (fun _ => Subsingleton.elim _ _) fun _ => rfl
  | n + 1, f, _, _, _, h => by
    simp only [Fin.sum_univ_succ]
    exact ((h 0).concat (Made.pi n _ _ _ _ fun i => h i.succ)).congr (fun p => Fin.cons p.1 p.2)
      (fun y => (y 0, Fin.tail y)) (fun x => Fin.cons_self_tail fun i => f i x) fun x => rfl
/-- An encoding of f in which only the gadgets depend on the parameters. A quadratic map q, inputs v for g gadgets, a
decoder d and a simulator s are fixed. The encoder runs q and the gadgets, the decoder runs the gadgets' decoders and
then d, and the simulator runs s and then the gadgets' simulators. -/
def Uniform (f : X → Y) (g a b : ℕ) : Prop :=
  ∃ (R W S : Type) (_ : AddCommGroup R) (_ : Module F R) (_ : Fintype R) (_ : AddCommGroup W) (_ : Module F W)
    (_ : Fintype W) (_ : Fintype S) (_ : Nonempty S) (q : X × R → W) (v : Fin g → X × R → Fin 4 → F)
    (d : W × (Fin g → F) → Y) (s : Y → S → W × (Fin g → F)),
    Fintype.card R = 2 ^ a ∧ Fintype.card W = 2 ^ b ∧ ∀ T n,
      let enc := fun x (c : R × (Fin g → Coins T n)) => (q (x, c.1), fun i => encS T n (v i (x, c.1)) (c.2 i))
      (Quad fun p : X × _ => enc p.1 p.2) ∧ (∀ x c, d ((enc x c).1, fun i => decS ((enc x c).2 i)) = f x) ∧
      ∀ x, Close (g * err T n) (enc x) fun c : S × (Fin g → Coins T n) =>
        ((s (f x) c.1).1, fun i => simS T n ((s (f x) c.1).2 i) (c.2 i))
lemma Made.uniform {f : X → Y} (h : Made f g a b) : Uniform f g a b := by
  obtain ⟨R, W, _, _, _, _, _, _, q, v, hq, hv, ⟨⟨d, hd⟩, S, _, _, s, hs⟩, c, o⟩ := h
  refine ⟨R, W, S, _, ‹_›, _, _, ‹_›, _, ‹_›, ‹_›, q, v, d, s, c, o, fun T n => ⟨?_, fun x c => ?_, fun x => ?_⟩⟩
  · exact (hq.comp (g := fun p : X × R × (Fin g → Coins T n) => (p.1, p.2.1)) (by fun_prop)).mk (.pi fun i =>
      (encS_quad T n (hv i).1 (hv i).2.1 (hv i).2.2.1 (hv i).2.2.2).comp
        (g := fun p : X × R × (Fin g → Coins T n) => ((p.1, p.2.1), p.2.2 i)) (by fun_prop))
  · simp only [encS_dec, hd]
  · exact ((Close.cond' fun r => (Close.pi g _ _ _ fun i => encS_priv T n (v i (x, r))).map
      fun w => (q (x, r), w)).trans ((hs x).rmap fun w (c : Fin g → Coins T n) =>
        (w.1, fun i => simS T n (w.2 i) (c i)))).mono (by simp [err, mul_add])
lemma Made.re {f : X → Y} (h : Made f g a b) (T n) :
    RE2 f (g * err T n) (a + g * coins T n) (b + g * outs T n) := by
  obtain ⟨R, W, S, _, _, _, _, _, _, _, _, q, v, d, s, c, o, h⟩ := h.uniform
  obtain ⟨h1, h2, h3⟩ := h T n
  refine ⟨R × (Fin g → Coins T n), W × (Fin g → Outs T n), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun x c => (q (x, c.1), fun i => encS T n (v i (x, c.1)) (c.2 i)), h1,
    ⟨⟨fun w => d (w.1, fun i => decS (w.2 i)), h2⟩, S × (Fin g → Coins T n), inferInstance, inferInstance,
      fun y c => ((s y c.1).1, fun i => simS T n ((s y c.1).2 i) (c.2 i)), h3⟩, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, card_coins, c, Fintype.card_fin, ← pow_mul, ← pow_add, mul_comm g]; rfl
  · rw [Fintype.card_prod, Fintype.card_fun, card_outs, o, Fintype.card_fin, ← pow_mul, ← pow_add, mul_comm g]; rfl
/-- g gadgets at total error 2^-s: take τ = n = s + 1 + c, where g ≤ 2^c -/
lemma Made.size {f : X → Y} (h : Made f g a b) (s c : ℕ) (hc : g ≤ 2 ^ c) :
    ∃ a' b', RE2 f (1 / 2 ^ s) a' b' ∧ a' + b' ≤ a + b + 18 * g * (s + 1 + c) ^ 2 := by
  refine ⟨_, _, (h.re (s + c) (s + 1 + c)).mono ?_, ?_⟩
  · have h1 : (g : ℝ) ≤ 2 ^ c := by exact_mod_cast hc
    have h2 : ((s + c : ℕ) + 1 : ℝ) / (2 * 4 ^ (s + 1 + c)) ≤ 1 / 2 ^ (s + c + 1) := by
      have : ((s + c : ℕ) + 1 : ℝ) ≤ 2 ^ (s + c + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [div_le_div_iff₀ (by positivity) (by positivity), show (4 : ℝ) = 2 * 2 by norm_num, mul_pow,
        show s + 1 + c = s + c + 1 by ring]
      have p : (0 : ℝ) < 2 ^ (s + c + 1) := by positivity
      nlinarith
    unfold err
    calc _ ≤ (2:ℝ) ^ c * (1 / 2 ^ (s + c + 1) + 1 / 2 ^ (s + c + 1)) := by gcongr
      _ = _ := by field_simp; ring
  · have : coins (s + c) (s + 1 + c) + outs (s + c) (s + 1 + c) ≤ 18 * (s + 1 + c) ^ 2 := by
      have : coins (s + c) (s + 1 + c) ≤ outs (s + c) (s + 1 + c) := Nat.sub_le _ _
      unfold outs at *; nlinarith
    nlinarith [Nat.mul_le_mul_left g this]
lemma Has.quad {f : X → F} (h : Quad f) : Has f := ⟨_, _, 1, .self h (by simp)⟩
lemma Has.concat {f : X → Y} {f' : X → Y'} : Has f → Has f' → Has fun x => (f x, f' x)
  | ⟨_, _, _, h⟩, ⟨_, _, _, k⟩ => ⟨_, _, _, h.concat k⟩
lemma Has.comp {R : Type} [AddCommGroup R] [Module F R] [Fintype R] {f : X → Y} {e : X → R → Y'}
    (h : IsRE f e 0) (a : ℕ) (c : Fintype.card R = 2 ^ a) : (Has fun p : X × R => e p.1 p.2) → Has f
  | ⟨_, _, _, k⟩ => ⟨_, _, _, .comp h c k⟩
lemma Has.cub {x y z m : X → F} (hx : Aff x) (hy : Aff y) (hz : Aff z) (hm : Quad m) :
    Has fun v => x v * y v * z v + m v := ⟨_, _, _, .cub hx hy hz hm⟩
lemma gmul : IsRE (fun v : F × F × F => v.1 * v.2.1 + v.2.2) (fun v (r : F × F × F) => (v.1 + r.1,
    v.2.1 + r.2.1, v.1 * r.2.1 + (v.2.2 + (r.1 * r.2.1 + r.2.2)), r.1 * v.2.1 + r.2.2)) 0 :=
  ⟨⟨fun w => w.1 * w.2.1 + w.2.2.1 + w.2.2.2, by decide⟩, F × F × F, inferInstance, inferInstance,
    fun o r => (r.1, r.2.1, o + r.1 * r.2.1 + r.2.2, r.2.2), fun v =>
    Close.bij (fun r => (v.1 + r.1, v.2.1 + r.2.1, r.1 * v.2.1 + r.2.2))
      (by revert v; decide) (by revert v; decide)⟩
lemma gadd : IsRE (fun v : F × F × F => v.1 + v.2.1 + v.2.2)
    (fun v (r : F) => (v.1 + r, v.2.1 + (v.2.2 + r))) 0 :=
  ⟨⟨fun w => w.1 + w.2, by decide⟩, F, inferInstance, inferInstance, fun o r => (r, o + r), fun v =>
    Close.bij (fun r => v.1 + r) (by revert v; decide) (by revert v; decide)⟩
/-- product of k affine functions -/
def Mon : ℕ → (X → F) → Prop
  | 0, g => g = fun _ => 1
  | k + 1, g => ∃ l h, Aff l ∧ Mon k h ∧ g = fun x => l x * h x
lemma Mon.comp {π : X' → X} (hπ : Aff π) : ∀ (k) (g : X → F), Mon k g → Mon k fun x => g (π x)
  | 0, _, h => by rw [h]; rfl
  | k + 1, _, ⟨l, h, a, b, e⟩ => ⟨_, _, a.comp hπ, b.comp hπ, by rw [e]⟩
lemma mon_has : ∀ (k) (X : Type) [AddCommGroup X] (g m : X → F), Mon k g → Quad m →
    Has fun x => g x + m x
  | 0, _, _, _, _, h, q => by rw [h]; exact .quad ((Aff.const 1).quad.add q)
  | 1, _, _, _, _, ⟨l, h, a, b, e⟩, q => by rw [e, b]; exact .quad ((Quad.mul a (.const 1)).add q)
  | k + 2, X, _, _, m, ⟨l, _, a, ⟨l', h, a', b, e'⟩, e⟩, q => by
    have b' := b.comp (π := (Prod.fst : X × F × F × F → X)) (by fun_prop)
    simp only [e, e', ← mul_assoc]
    refine .comp (gmul.subst fun x => (l x * l' x, h x, m x)) 3 (by simp) (.concat
      (.quad (.add (.mul ?_ ?_) (Aff.quad ?_))) (.concat (mon_has k _ _ _ b' (Aff.quad ?_)) (.concat
      (.cub ?_ ?_ ?_ (.add (q.comp ?_) (.add (.mul ?_ ?_) (Aff.quad ?_))))
      (mon_has (k + 1) _ _ _ ⟨_, _, ?_, b', rfl⟩ (Aff.quad ?_))))) <;> fun_prop
def Good (g : X → F) : Prop := ∀ (X' : Type) [AddCommGroup X'] (π : X' → X) (m : X' → F),
  Aff π → Quad m → Has fun x => g (π x) + m x
lemma Good.sum {I : Type} (s : Finset I) {g : I → X → F} (h : ∀ i, Good (g i)) :
    Good fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => intro _ _ π m _ q; simpa using Has.quad q
  | insert a s ha ih =>
    intro X' _ π m p q
    simp only [sum_insert ha]
    refine .comp (gadd.subst fun x => (g a (π x), ∑ i ∈ s, g i (π x), m x)) 1 (by simp) (.concat
      (h a _ (fun p : X' × F => π p.1) _ ?_ (Aff.quad ?_))
      (ih _ (fun p : X' × F => π p.1) _ ?_ (.add (q.comp ?_) (Aff.quad ?_)))) <;> fun_prop
lemma Mon.prod {I : Type} (s : Finset I) {l : I → X → F} (h : ∀ i, Aff (l i)) :
    Mon #s fun x => ∏ i ∈ s, l i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [Mon]
  | insert a s ha ih => rw [card_insert_of_notMem ha]; exact ⟨_, _, h a, ih, by simp [prod_insert ha]⟩
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma has_bit (f : (ι → F) → F) : Has f := by
  have e : ∀ x a : ι → F, ∏ i, (x i + (a i + 1)) = if x = a then 1 else 0 := fun x a => by
    simp [(by decide : ∀ u v : F, u + (v + 1) = if u = v then 1 else 0), prod_boole, funext_iff]
  have := Good.sum univ (g := fun a x : ι → F => f a * ∏ i, (x i + (a i + 1))) (fun a _ _ π m p q =>
    mon_has _ _ _ _ (Mon.comp p (_ + 1) _ ⟨_, _, .const (f a), Mon.prod univ
      (l := fun i (x : ι → F) => x i + (a i + 1)) fun i => by fun_prop, rfl⟩) q)
    _ (fun x => x) (fun _ => 0) .id (Aff.const 0).quad
  simpa [e] using this
lemma has_all (f : (ι → F) → Y) : Has f := by
  classical
  let q := (Fintype.equivFin (ι → F)).symm
  choose g a b h using fun i => has_bit (fun x => if f x = f (q i) then 1 else 0)
  refine ⟨_, _, _, (Made.pi _ _ _ _ _ h).congr
    (fun w => if h : ∃ i, w i = 1 then f (q h.choose) else f 0)
    (fun y i => if y = f (q i) then 1 else 0) (fun x => ?_) (fun _ => rfl)⟩
  have : ∃ i, (if f x = f (q i) then 1 else 0 : F) = 1 := ⟨q.symm x, by simp⟩
  have k := this.choose_spec
  rw [dif_pos this]
  by_contra c
  rw [if_neg (Ne.symm c)] at k
  exact zero_ne_one k
lemma Has.size {f : X → Y} : Has f →
    ∃ C, ∀ s, ∃ a b, RE2 f (1 / 2 ^ s) a b ∧ a + b ≤ C * (s + 1) ^ 2
  | ⟨g, a, b, h⟩ => ⟨a + b + 18 * g * (1 + g) ^ 2, fun s => by
    obtain ⟨a', b', k, l⟩ := h.size s g Nat.lt_two_pow_self.le
    refine ⟨a', b', k, l.trans ?_⟩
    have p : a + b ≤ (a + b) * (s + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have q : (s + 1 + g) ^ 2 ≤ ((1 + g) * (s + 1)) ^ 2 := by gcongr; nlinarith
    nlinarith [Nat.mul_le_mul_left (18 * g) q]⟩
lemma Has.eps {f : X → Y} (h : Has f) (ε : ℝ) (e : 0 < ε) : ∃ a b, RE2 f ε a b := by
  obtain ⟨C, h⟩ := h.size
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1 / ε) (one_lt_two (α := ℝ))
  obtain ⟨a, b, h, -⟩ := h s
  exact ⟨a, b, h.mono ((one_div_le (by positivity) e).2 hs.le)⟩
/-- Question 5.5: every function on bit strings of fixed length, with any codomain, has perfectly
correct degree-2 encodings with privacy error 2^-s and O(s²) random and output bits. -/
theorem all_functions_size (f : (ι → ZMod 2) → Y) :
    ∃ C, ∀ s, ∃ a b, Deg2RE f (1 / 2 ^ s) a b ∧ a + b ≤ C * (s + 1) ^ 2 :=
  (has_all f).size.imp fun _ h s => (h s).imp fun _ => Exists.imp fun _ k => ⟨k.1.final, k.2⟩
/-- The same encodings, with encoder, decoder and simulator named up to parts that do not depend on the error. -/
theorem all_functions_uniform (f : (ι → ZMod 2) → Y) : ∃ g a b, Uniform f g a b :=
  (has_all f).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Made.uniform
/-- Last sentence of Corollary D4(b): the same for every privacy error ε > 0. -/
theorem all_functions (f : (ι → ZMod 2) → Y) (ε : ℝ) (h : 0 < ε) : ∃ a b, Deg2RE f ε a b :=
  ((has_all f).eps ε h).imp fun a => Exists.imp fun b => RE2.final
end all
end RandomizedEncoding
#print axioms RandomizedEncoding.all_functions_size
#print axioms RandomizedEncoding.all_functions
#print axioms RandomizedEncoding.all_functions_uniform
