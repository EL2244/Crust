import Oracle.Route
import Oracle.Octets
/-! Groups of points with rare bad values, and the stream of SampleInBall. -/
namespace Threshold.Orc
open Skel Skel.Prog Skel.Dist Classical
open E2E (unifNat)
open Vecs (askAll)

/-- Reads the points of each group, and tells whether one group is bad. -/
def anyBad {X A G : Type} (P : G → List X) (bad : G → List A → Bool) : List G → Prog X A Bool
  | [] => .ret false
  | c :: l => (askAll (P c)).bind fun ys => (anyBad P bad l).map (bad c ys || ·)

theorem gives_anyBad {X A G : Type} (O : X → A) (P : G → List X) (bad : G → List A → Bool) (l : List G) :
    Gives O (anyBad P bad l) (l.any fun c => bad c ((P c).map O)) := by
  induction l with
  | nil => exact rfl
  | cons c l ih => exact (gives_askAll O (P c)).bind (ih.map _)

section Groups
variable {X A G : Type} [DecidableEq X] {uY : List A} {P : G → List X} {bad : G → List A → Bool} {p : Rat}

/-- The group g is complete and not bad. -/
def Full (P : G → List X) (bad : G → List A → Bool) (τ : Table X A) (g : G) : Prop :=
  ∃ ys : List A, (P g).map (look τ) = ys.map some ∧ bad g ys = false
def Clean (P : G → List X) (bad : G → List A → Bool) (τ : Table X A) : Prop :=
  ∀ g, (∀ x ∈ P g, look τ x = none) ∨ Full P bad τ g

theorem Clean.congr {τ τ' : Table X A} {g : G} (h : (∀ x ∈ P g, look τ x = none) ∨ Full P bad τ g)
    (e : ∀ x ∈ P g, look τ' x = look τ x) : (∀ x ∈ P g, look τ' x = none) ∨ Full P bad τ' g := by
  rcases h with h | ⟨ys, h1, h2⟩
  · exact .inl fun x hx => (e x hx).trans (h x hx)
  · exact .inr ⟨ys, (List.map_congr_left e).trans h1, h2⟩

theorem touch (hY : uY ≠ []) (hn : ∀ g, (P g).Nodup) (hd : ∀ g g' x, x ∈ P g → x ∈ P g' → g = g')
    (hp : ∀ g, (iid (unif uY) (P g).length).Pr (bad g) ≤ p) (h0 : 0 ≤ p) (U : Prog X A Bool) (g : G) {B : Rat} (hB : 0 ≤ B)
    (h : ∀ τ', Clean P bad τ' → Full P bad τ' g → (U.run (lazy uY) τ').E (fun r => ind r.1) ≤ B)
    (τ : Table X A) (hτ : Clean P bad τ) : (U.run (lazy uY) τ).E (fun r => ind r.1) ≤ p + B := by
  rcases hτ g with hg | hg
  · rw [fill_fresh hY (P g) (hn g) U τ hg ind]
    have a : (iid (unif uY) (P g).length).E (fun ys => (U.run (lazy uY) ((P g).zip ys ++ τ)).E fun r => ind r.1) ≤
        (iid (unif uY) (P g).length).E (fun ys => ind (bad g ys) + B) := by
      refine E_mono_supp fun ys hs => ?_
      cases hb : bad g ys with
      | true =>
        have := (U.run (lazy uY) ((P g).zip ys ++ τ)).E_test_le_one (g := fun r => ind r.1) fun r => ⟨ind_nonneg _, ind_le_one _⟩
        rw [ind_true]; grind
      | false =>
        have f : Full P bad ((P g).zip ys ++ τ) g := ⟨ys, (look_zip (P g) (hn g) ys (iid_length _ _ hs) τ).1, hb⟩
        have := h _ (fun g' => by
          by_cases e : g' = g
          · rw [e]; exact .inr f
          · exact Clean.congr (hτ g') fun x hx => (look_zip_of_not_mem (fun hx' => e (hd _ _ x hx hx')) ys τ).1) f
        rw [ind_false]; grind
    rw [E_add] at a
    have b := (iid (unif uY) (P g).length).E_le_const (f := fun _ => B) hB fun _ _ => Rat.le_refl
    have c := hp g
    unfold Dist.Pr at c
    grind
  · have := h τ hτ hg; grind

theorem cast_mul_le {a b : Nat} (h : a ≤ b) (h0 : 0 ≤ p) : (a : Rat) * p ≤ (b : Rat) * p :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) h0

theorem anyBad_le (hY : uY ≠ []) (hn : ∀ g, (P g).Nodup) (hd : ∀ g g' x, x ∈ P g → x ∈ P g' → g = g')
    (hp : ∀ g, (iid (unif uY) (P g).length).Pr (bad g) ≤ p) (h0 : 0 ≤ p) (l : List G) (τ : Table X A) (hτ : Clean P bad τ) :
    ((anyBad P bad l).run (lazy uY) τ).E (fun r => ind r.1) ≤ (l.length : Rat) * p := by
  induction l generalizing τ with
  | nil => simp [anyBad, run]
  | cons c l ih =>
    have := touch hY hn hd hp h0 (anyBad P bad (c :: l)) c (B := (l.length : Rat) * p) (Rat.mul_nonneg Rat.natCast_nonneg h0)
      (fun τ' h1 ⟨ys, h2, h3⟩ => by
        rw [anyBad, E_run_bind, askAll_known _ ys τ' h2, E_run_map]
        simp only [h3, Bool.false_or]
        exact ih τ' h1) τ hτ
    rw [List.length_cons, Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind

theorem groups_from (hY : uY ≠ []) (hn : ∀ g, (P g).Nodup) (hd : ∀ g g' x, x ∈ P g → x ∈ P g' → g = g')
    (hp : ∀ g, (iid (unif uY) (P g).length).Pr (bad g) ≤ p) (h0 : 0 ≤ p) (c : X → Nat) (hc : ∀ g, ∀ x ∈ P g, 1 ≤ c x)
    (T : Prog X A (List G)) (n m : Nat) (hT : Budget c T n) (hm : LazyTools.Rets (fun l => l.length ≤ m) T)
    (τ : Table X A) (hτ : Clean P bad τ) :
    ((T.bind (anyBad P bad)).run (lazy uY) τ).E (fun r => ind r.1) ≤ ((n + m : Nat) : Rat) * p := by
  induction T generalizing n τ with
  | ret l => exact Rat.le_trans (anyBad_le hY hn hd hp h0 l τ hτ) (cast_mul_le (Nat.le_trans hm (Nat.le_add_left ..)) h0)
  | ask x k ih =>
    have h1 := hT.1
    by_cases hx : ∃ g, x ∈ P g
    · obtain ⟨g, hx⟩ := hx
      have h2 := hc g x hx
      have := touch hY hn hd hp h0 ((Prog.ask x k).bind (anyBad P bad)) g (B := ((n - c x + m : Nat) : Rat) * p)
        (Rat.mul_nonneg Rat.natCast_nonneg h0) (fun τ' a ⟨ys, b, _⟩ => by
          have : look τ' x ∈ ys.map some := b ▸ List.mem_map_of_mem hx
          obtain ⟨y, _, e⟩ := List.mem_map.1 this
          simp only [Prog.bind, run, E_bind, E_lazy_some e.symm]
          exact ih y _ (hT.2 y) (hm y) τ' a) τ hτ
      have b := cast_mul_le (p := p) (show n - c x + m + 1 ≤ n + m by omega) h0
      rw [Rat.natCast_add _ 1] at b
      simp only [Rat.natCast_ofNat] at b
      grind
    · have b := cast_mul_le (p := p) (show n - c x + m ≤ n + m by omega) h0
      simp only [Prog.bind, run, E_bind]
      cases e : look τ x with
      | some y => rw [E_lazy_some e]; exact Rat.le_trans (ih y _ (hT.2 y) (hm y) τ hτ) b
      | none =>
        rw [E_lazy_none e]
        refine E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg h0) fun y _ => Rat.le_trans (ih y _ (hT.2 y) (hm y) _ fun g => ?_) b
        exact Clean.congr (hτ g) fun z hz => if_neg fun e' : x = z => hx ⟨g, e' ▸ hz⟩
  | coin d k ih =>
    simp only [Prog.bind, run, E_bind]
    exact E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg h0) fun b hb => ih b n (hT b hb) (hm b hb) τ hτ
end Groups

/-- The potential with k places left to fill. -/
def ballPot : Nat → Rat
  | 0 => 0
  | k + 1 => max 1 ((256 - k : Nat) / (61 - k : Nat) * ballPot k)
theorem ballPot_step : ∀ k, k < 60 → 1 ≤ ballPot (k + 1) ∧ 0 ≤ ballPot k ∧
    (k : Rat) * ballPot (k + 1) + (256 - k : Nat) * ballPot k ≤ 61 * ballPot (k + 1) := by decide +kernel
theorem ballPot_end : (61 / 256 : Rat) ^ 376 * ballPot 60 ≤ 1 / 2 ^ 528 := by decide +kernel

theorem split_byte {k : Nat} (hk : k < 256) (x y : Rat) :
    (unifNat 256).E (fun j => if 255 - k < j then x else y) = (k * x + (256 - k : Nat) * y) / 256 := by
  unfold unifNat
  rw [E_unif, List.length_range, show List.range 256 = List.range (256 - k + k) by rw [Nat.sub_add_cancel (by omega)],
    List.range_add, lsum_append, lsum_map,
    lsum_congr (g := fun _ => y) (fun j hj => if_neg (by have := List.mem_range.1 hj; omega)),
    lsum_congr (u := List.range k) (g := fun _ => x) (fun j hj => if_pos (by omega)), lsum_const, lsum_const,
    List.length_range, List.length_range]
  simp only [Rat.natCast_ofNat]
  grind

theorem sib_pos (s s' : Nat → Bool) (b : List Nat) (i : Nat) (c c' : Nat → Int) :
    (Sig.sibLoop s b i c).2 = (Sig.sibLoop s' b i c').2 := by
  induction b generalizing i c c' with
  | nil => rfl
  | cons j b ih =>
    simp only [Sig.sibLoop]
    split
    · rfl
    · split <;> exact ih ..

theorem sib_short (sign : Nat → Bool) (n k : Nat) (hk : k ≤ 60) (c : Nat → Int) :
    (iid (unifNat 256) n).E (fun b => ind (decide ((Sig.sibLoop sign b (256 - k) c).2 < 256))) ≤ (61 / 256 : Rat) ^ n * ballPot k := by
  induction n generalizing k c with
  | zero =>
    simp only [iid, E_pure, Sig.sibLoop, Rat.pow_zero, Rat.one_mul]
    cases k with
    | zero => exact Rat.le_refl
    | succ k => exact Rat.le_trans (ind_le_one _) (ballPot_step k hk).1
  | succ n ih =>
    simp only [iid, E_bind, E_map]
    cases k with
    | zero =>
      simp only [Sig.sibLoop, Nat.sub_zero, Nat.le_refl, if_true, Nat.lt_irrefl, decide_false, ind_false, E_zero, ballPot,
        Rat.mul_zero]
      exact Rat.le_refl
    | succ k =>
      have a : (unifNat 256).E (fun j => (iid (unifNat 256) n).E fun b =>
          ind (decide ((Sig.sibLoop sign (j :: b) (256 - (k + 1)) c).2 < 256))) ≤
          (unifNat 256).E fun j => if 255 - k < j then (61 / 256 : Rat) ^ n * ballPot (k + 1) else (61 / 256 : Rat) ^ n * ballPot k := by
        refine E_mono _ fun j => ?_
        have e : 256 - (k + 1) = 255 - k := by omega
        have e' : 255 - k + 1 = 256 - k := by omega
        have i1 := ih (k + 1) hk c
        rw [e] at i1 ⊢
        simp only [Sig.sibLoop, show ¬ 256 ≤ 255 - k by omega, if_false]
        by_cases hj : 255 - k < j
        · simp only [hj, if_true]; exact i1
        · simp only [hj, if_false, e']; exact ih k (by omega) _
      rw [split_byte (by omega)] at a
      refine Rat.le_trans a ?_
      have s := (ballPot_step k hk).2.2
      have z : (0 : Rat) ≤ (61 / 256 : Rat) ^ n := Rat.pow_nonneg (by decide +kernel)
      have := Rat.mul_le_mul_of_nonneg_left s z
      rw [Rat.pow_succ]
      generalize (61 / 256 : Rat) ^ n = w at *
      generalize ((256 - k : Nat) : Rat) = v at *
      grind
end Threshold.Orc
