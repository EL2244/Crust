import Refine.GlazeLasting.Statement.SetupProgram
import Refine.GlazeLasting.Proof.Setup.Layout
import Refine.MoulinUnaided.Proof.Program.Runs
/-! # Formulas as functions of the base values, and the final check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup.Prg
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Moulin.Engine (Form)
variable {a : Ask}

def oneOf (a : Ask) : ℕ := 16384 * (a.ciphertexts + a.pairs.length)
def val (a : Ask) : Form →ₗ[Fp] Val := LinearMap.pi fun σ => onWith (fun v => if a.Inside v then σ (a.placeOf v) else 0) (σ (oneOf a))
def shares (a : Ask) (x y : List Fp) (least : Bool) (w : ℕ) : Fp := if w < oneOf a then (x ++ y).getD w 0 else if w = oneOf a then least.toNat else 0
theorem sizes (h : a.Fits) : 14 ≤ a.ciphertexts ∧ a.ciphertexts ≤ 32 ∧ 13 ≤ a.pairs.length ∧ a.pairs.length ≤ 53 ∧
    oneOf a = 16384 * (a.ciphertexts + a.pairs.length) := by
  have := (groups_le h).2
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> simp only [pairs_length, Ask.ciphertexts] <;> omega
theorem place_lt {v} (h : a.Inside v) : a.placeOf v < oneOf a := by
  rcases v with ⟨x, b⟩ | ⟨x, b⟩ <;> have := b.2 <;> simp only [Ask.placeOf, Ask.Inside, oneOf] at h ⊢ <;> omega
theorem val_slot (h : a.Fits) {w : ℕ} (hw : w < oneOf a) : val a (a.slot w) = cell w := by
  obtain ⟨_, _, _, _, e⟩ := sizes h
  refine funext fun σ => (onWith_one ..).trans ?_
  split_ifs with c d d
  · simp only [Ask.placeOf, Fin.val_ofNat, cell]; congr 1; omega
  · simp only [Ask.Inside, Fin.val_ofNat] at d; omega
  · simp only [Ask.placeOf, Fin.val_ofNat, cell]; congr 1; omega
  · simp only [Ask.Inside, Fin.val_ofNat] at d; omega
theorem val_unit : val a 1 = cell (oneOf a) := funext fun _ => onWith_unit ..
theorem share_eq (x y : List Fp) (least : Bool) (f : Form) :
    (Holder.party (fun v => if a.Inside v then (x ++ y).getD (a.placeOf v) 0 else 0) least).share f = val a f (shares a x y least) := by
  show _ = f.on _ + f.2 * _
  simp only [Holder.share, shares, lt_irrefl, if_false, if_true]
  refine congrArg₂ (· + ·) (congrArg f.on (funext fun v => ?_)) (by cases least <;> simp)
  by_cases hv : a.Inside v
  · simp only [if_pos hv, if_pos (place_lt hv)]
  · simp only [if_neg hv]
theorem place_inj {u v} (hu : a.Inside u) (hv : a.Inside v) (e : a.placeOf u = a.placeOf v) : u = v := by
  rcases u with ⟨x, b⟩ | ⟨x, b⟩ <;> rcases v with ⟨c, d⟩ | ⟨c, d⟩ <;> have := b.2 <;> have := d.2 <;> simp only [Ask.Inside, Ask.placeOf] at hu hv e
  · rw [show x = c from Fin.ext (by omega), show b = d from Fin.ext (by omega)]
  · omega
  · omega
  · rw [show x = c from Fin.ext (by omega), show b = d from Fin.ext (by omega)]
theorem val_single (f : Form) {v} (hv : a.Inside v) : val a f (Pi.single (a.placeOf v) 1) = f.1 v := by
  show ∑ u, f.1 u * (if a.Inside u then (Pi.single (a.placeOf v) 1 : ℕ → Fp) (a.placeOf u) else 0) + f.2 * (Pi.single (a.placeOf v) 1 : ℕ → Fp) (oneOf a) = _
  rw [Pi.single_eq_of_ne (place_lt hv).ne', mul_zero, add_zero, Fintype.sum_eq_single v fun u ne => ?_, if_pos hv, Pi.single_eq_same, mul_one]
  split_ifs with hu
  · rw [Pi.single_eq_of_ne fun e => ne (place_inj hu hv e), mul_zero]
  · exact mul_zero _
theorem val_constant (f : Form) : val a f (Pi.single (oneOf a) 1) = f.2 := by
  show ∑ u, f.1 u * (if a.Inside u then (Pi.single (oneOf a) 1 : ℕ → Fp) (a.placeOf u) else 0) + f.2 * (Pi.single (oneOf a) 1 : ℕ → Fp) (oneOf a) = _
  rw [Pi.single_eq_same, mul_one, sum_eq_zero fun u _ => ?_, zero_add]
  split_ifs with hu
  · rw [Pi.single_eq_of_ne (place_lt hu).ne, mul_zero]
  · exact mul_zero _

/-! ## Pairs of the layout -/
theorem joins (h : a.Fits) {x y : ℕ} (e : x % 16384 = y % 16384) (m : (x / 16384, y / 16384) ∈ a.pairs) :
    Joins a.pairs (a.pairs.idxOf (x / 16384, y / 16384)) x y ∧ a.product x y < oneOf a := by
  have := List.idxOf_lt_length_of_mem m
  exact ⟨⟨e, .inl (List.getElem?_idxOf m)⟩, by unfold Ask.product oneOf; omega⟩
theorem mem_square {c : ℕ} (h1 : 4 ≤ c) (h2 : c < 14) : (c, c) ∈ a.pairs :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_range'_1.2 ⟨h1, h2⟩, rfl⟩))
theorem mem_group {g s t : ℕ} (hg : g < a.groups) (hs : s < 4) (ht : t < 5) : (14 + 9 * g + s, 14 + 9 * g + (4 + t)) ∈ a.pairs :=
  List.mem_append_right _ (List.mem_map.2 ⟨20 * g + 5 * s + t, List.mem_range.2 (by omega), Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩)
theorem three (l : ℕ) (h : l < 3) : a.pairs[l]? = some (l, 3) := by interval_cases l <;> rfl
theorem row_product {l k : ℕ} (h : l < 3) (hk : k < 16384) : a.product (16384 * l + k) (16384 * 3 + k) = 16384 * (a.ciphertexts + l) + k := by
  rw [Ask.product, show (16384 * l + k) / 16384 = l by omega, show (16384 * 3 + k) / 16384 = 3 by omega, show (16384 * l + k) % 16384 = k by omega]
  interval_cases l <;> simp [Ask.pairs, List.idxOf_cons]

variable [X : glaze_lasting.Ext]
theorem weighs (w : Wide) {R : Prog.Run} {p : program.Program} {seen : List (Form × Fp)} (g : Formed R p) (hone : oneAt p = oneOf a)
    (all : p.values.val.length = p.count.val) (ho : Prog.opens R p = seen.map (val a ·.1))
    (hv : ∀ i : Fin seen.length, R.vals i = seen[i].2) : Weighs a p seen := by
  intro f p' shed
  have keep : Formed R p' ∧ Prog.opens R p' = Prog.opens R p ∧ p'.layout = p.layout ∧ p'.count = p.count ∧ p'.values = p.values := by
    induction shed with
    | refl => exact ⟨g, rfl, rfl, rfl, rfl⟩
    | tail _ e ih =>
      obtain ⟨x, b, c, d, f⟩ := (spec_ok _).1 (e ▸ shed_spec ih.1)
      exact ⟨x, b.trans ih.2.1, c.trans ih.2.2.1, d.trans ih.2.2.2.1, f.trans ih.2.2.2.2⟩
  obtain ⟨g', o', l', c', v'⟩ := keep
  have len : p'.count.val = seen.length := by rw [← g'.opens_length, o', ho, List.length_map]
  have one' : oneAt p' = oneOf a := by rw [oneAt, l']; exact hone
  let c (i : ℕ) : Fp := if h : i < seen.length then Wire.filled P seen.length f ⟨i, h⟩ else 0
  refine spec_mono (weigh_spec g' (by rw [v', c', all]) w f (c := c) fun i => ?_) fun y ⟨u, κ, hw, ht, e⟩ => ?_
  · simp only [c, dif_pos (i.2.trans_eq len), Wire.filled, len]
  rw [one', len, o', ho] at *
  rw [show ∑ i, Wire.filled P seen.length f i • seen[i] = ∑ i : Fin seen.length, c i • seen[i] from
    sum_congr rfl fun i _ => by simp only [c, dif_pos i.2]]
  clear_value c
  set sum := ∑ i : Fin seen.length, c i • seen[i] with hsum
  have s1 : sum.1 = ∑ i : Fin seen.length, c i • seen[i].1 := by rw [hsum, Prod.fst_sum]; rfl
  have s2 : sum.2 = ∑ i ∈ range seen.length, c i * R.vals i := by
    rw [hsum, Prod.snd_sum, sum_range]; exact sum_congr rfl fun i _ => by rw [hv]; rfl
  have at' (σ) : val a sum.1 σ = ∑ j ∈ range (oneOf a), u j * σ j + κ * σ (oneOf a) := by
    rw [← e, s1, map_sum, Finset.sum_apply, sum_range]
    exact sum_congr rfl fun i _ => by simp
  refine ⟨hw.1, fun v hv => (hw.2 _ (place_lt hv)).congr ?_, ht.congr ?_⟩
  · have lt := place_lt hv
    rw [← val_single _ hv, at', Pi.single_eq_of_ne lt.ne', mul_zero, add_zero,
      sum_eq_single (s := range (oneOf a)) (a.placeOf v) (fun j _ e => by rw [Pi.single_eq_of_ne e, mul_zero])
        (fun h => absurd (mem_range.2 lt) h), Pi.single_eq_same, mul_one]
  · rw [s2, ← val_constant (a := a), at', Pi.single_eq_same, mul_one,
      sum_eq_zero (s := range (oneOf a)) fun j hj => by rw [Pi.single_eq_of_ne (mem_range.1 hj).ne, mul_zero], zero_add]

end Refine.GlazeLasting.Setup.Prg
