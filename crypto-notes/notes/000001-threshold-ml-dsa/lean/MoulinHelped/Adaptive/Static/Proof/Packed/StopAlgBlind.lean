-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopAlgBlind`.
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeForms
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgAlike
open Common MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G}

theorem keptOnly_mono {n n' : ℕ} (h : n ≤ n') {x : Affine} (hx : KeptOnly t n x) : KeptOnly t n' x :=
  fun v v' e => hx v v' fun k hk => e k (hk.trans_le h)
theorem checked_length (hS : Shaped t γ) : (checked t γ).length = 2 * roots t + ∑ n ∈ Icc 4 11, openedIn t n := by
  have l (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 11) := hS.lengths.2.2.1 n (mem_Icc.2 ⟨h1, h2⟩)
  rw [show Icc 4 11 = ({4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) from rfl]
  simp only [checked, List.range', List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, Nat.reduceAdd,
    hS.lengths.2.1, l 4 le_rfl (by norm_num), l 5 (by norm_num) (by norm_num), l 6 (by norm_num) (by norm_num),
    l 7 (by norm_num) (by norm_num), l 8 (by norm_num) (by norm_num), l 9 (by norm_num) (by norm_num),
    l 10 (by norm_num) (by norm_num), l 11 (by norm_num) le_rfl]
  simp
theorem lists_of (hS : Shaped t γ) {y : Course} (e : y.l = checked t γ) (e' : y.l' = spent t γ) : Lists t y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e, e', hS.products.1, hS.products.2, checked_length hS]
    refine ⟨le_max_left _ _, le_max_right _ _, ?_⟩
    rw [show Icc 4 11 = ({4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) from rfl]
    simp
    omega
  · rw [e]; exact hS.checked
  · rw [e']
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have r := hS.spent z.1 (List.fst_mem_of_mem_zipIdx hz)
    have m := place_mono t true (show 7 ≤ 11 by norm_num)
    exact ⟨keptOnly_mono m r.1, fun p hp => ⟨keptOnly_mono m (r.2 p hp).1, keptOnly_mono m (r.2 p hp).2⟩⟩
theorem rounded_same {x x' : ℕ → Moulin.Fp} (h : ∀ g < 2816, x' g = x g) (d : Pair) : rounded t x' d = rounded t x d := by
  have : both x' = both x := Prod.ext (funext fun k => h _ (by omega)) (funext fun k => h _ (by omega))
  simp only [rounded, this]
theorem cut_congr {n : ℕ × ℕ} {x y : Vals} (h1 : ∀ k < n.1, (x k).1 = (y k).1) (h2 : ∀ k < n.2, (x k).2 = (y k).2) :
    cut n x = cut n y := by
  funext k
  refine Prod.ext ?_ ?_ <;> simp only [cut] <;> split_ifs with h
  exacts [h1 k h, rfl, h2 k h, rfl]
theorem elim_congr {α β : Type} {x : Option α} {b : β} {f g : α → β} (h : ∀ a, x = some a → f a = g a) : x.elim b f = x.elim b g := by
  cases x with
  | none => rfl
  | some a => exact h a rfl
theorem held_eq (i : Party G) (o : PartyState G) : eval t i o = read (vals t i o) := rfl
theorem le_per (n : ℕ) {w : ℕ} (hw : 0 < w) : n ≤ w * ceilDiv n w := by
  have := Nat.div_add_mod (n + w - 1) w
  have := Nat.mod_lt (n + w - 1) hw
  unfold ceilDiv; omega

variable {i : Party G} {v : ℕ} {e : Vals} {o o' : PartyState G} (he : Hidden t v e) (hb : Blind t i e o o')
include hb in
theorem kept_fst {n : ℕ} (h : (e n).1 = 0) : (points t i o' true n).1 = (points t i o true n).1 := by
  rw [hb.kept]; split_ifs <;> simp [h]
include hb in
theorem kept_snd {n : ℕ} (h : (e n).2 = 0) : (points t i o' true n).2 = (points t i o true n).2 := by
  rw [hb.kept]; split_ifs <;> simp [h]
include he hb
theorem coinless : Coinless t (vals t i o) (vals t i o') :=
  ⟨funext fun n => congrArg Prod.fst (congrFun hb.plain n), fun _ hn => kept_fst hb (he.low hn)⟩
omit he in
theorem pads (s : Finset (Party G)) {u : Use} (h : ∀ b, u ≠ .point b) : padOver i s o'.streams u = padOver i s o.streams u := by
  simp only [padOver, fun j => (hb.keys j u h).1, fun j => (hb.keys j u h).2]
theorem cx_same (hZ : Sized t) {n : ℕ} (hn : n < 2816 * t.candidates) : nonceMask t i o' n = nonceMask t i o n := by
  obtain ⟨s1, s2, -, s4, -⟩ := hZ.sizes
  obtain ⟨u1, -⟩ := hZ.units
  have hw : 0 < width t := by simp only [width, deg] at s4 ⊢; omega
  have hc : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun h => by simp [h] at u1
  have hx : (polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) / width t < tied t := by
    rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm (tied t)]
    have a := le_per (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) hw
    have b := Nat.mod_lt (n % 256) hc
    have g := Nat.mul_le_mul_left (polysPerUnit t) (show n / 256 + 1 ≤ 11 * t.candidates by omega)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (polysPerUnit t) 11] at g
    unfold tied; omega
  have hs : n % 256 / polysPerUnit t < t.slots := by
    rw [Nat.div_lt_iff_lt_mul hc, Nat.mul_comm]; omega
  exact Prod.ext (kept_fst hb (he.low (.inl ((tieAt_lt hw hx hs).trans_le rest_le_top)))) (kept_snd hb (he.lowq (.inl (by omega))))
theorem field_same (hk : t.slots ≠ 0) (hZ : Sized t) (P : Plan) : P.roundingMessage t i o' = P.roundingMessage t i o := by
  have r {n : ℕ} (hn : n < 2816 * t.candidates) : P.weightedMask t i o' n = P.weightedMask t i o n := by
    simp only [Plan.weightedMask, Plan.cx_packed hk, Pi.smul_apply, cx_same he hb hZ hn]
  have p := pads hb t.rounders (u := .rounding) (by simp)
  unfold Plan.roundingMessage
  split_ifs
  · refine cut_congr (fun n hn => absurd hn (Nat.not_lt_zero n)) fun n (hn : n < 2816 * t.candidates) => ?_
    have y : P.roundedShare t i o' (n / 2816) = P.roundedShare t i o (n / 2816) := by
      rw [Plan.roundedShare, Plan.roundedShare, hb.dith]
      refine rounded_same (fun g hg => ?_) _
      simp only [after, Plan.additiveShare, p, r (show 2816 * (n / 2816) + g < 2816 * t.candidates by omega)]
    simp only [Pi.add_apply, Pi.sub_apply, ofQ, y, r hn, p]
  · rfl
theorem audit_same (hk : t.slots ≠ 0) (hZ : Sized t) (P : Plan) {r : Broadcast G} (hr : r.audited ⊆ range t.candidates) :
    P.audit t i o' r = P.audit t i o r := by
  have x (n : ℕ) : P.nonceMask t i o' (2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816) =
      P.nonceMask t i o (2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816) := by
    have lt : (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 < t.candidates := by
      rw [List.getD_eq_getElem?_getD]
      rcases h : (r.audited.sort (· ≤ ·))[n / 2816]? with _ | c
      · have := hZ.units.2.2.2.2.2.1
        simp only [Option.getD_none, Task.candidates]; omega
      · exact mem_range.1 (hr ((mem_sort _).1 (List.mem_of_getElem? h)))
    rw [Plan.cx_packed hk, Plan.cx_packed hk]
    exact cx_same he hb hZ (by omega)
  simp only [Plan.audit, hb.dith, x]
theorem showing_same (hS : Shaped t γ) {n : ℕ} (hn : n ∈ Icc 3 11) :
    covered t i (γ 3) n (showsAt t (γ 3) n) o' = covered t i (γ 3) n (showsAt t (γ 3) n) o := by
  have C := coinless he hb
  refine congrArg ofP (funext fun j => elim_congr fun x h => ?_)
  have r := hS.shows n hn x (List.mem_of_getElem? h)
  have lt : j < openedIn t n := (hS.lengths.1 n hn).symm ▸ (List.getElem?_eq_some_iff.1 h).1
  rw [hb.covers _ (hS.once n hn j lt).1, held_eq, held_eq, onPoints_congr (a' := read (vals t i o')) (a := read (vals t i o))
    (y := (x.pairs, x.l)) ⟨C.plain r.1, fun p hp => ⟨C.plain (r.2 p hp).1, C.plain (r.2 p hp).2⟩⟩]
theorem us_same (hS : Shaped t γ) : o'.padded t i 7 (256 * t.attempts) (fun j => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o'))) =
    o.padded t i 7 (256 * t.attempts) fun j => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o)) := by
  have C := coinless he hb
  have x (j : ℕ) : (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o')) = (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o)) := by
    refine elim_congr fun x h => ?_
    have r := hS.spent x (List.mem_of_getElem? h)
    rw [held_eq, held_eq]
    exact onPoints_congr ⟨C.kept r.1, fun p hp => ⟨C.kept (r.2 p hp).1, C.kept (r.2 p hp).2⟩⟩
  rw [funext x, PartyState.padded, PartyState.padded, pads hb _ (fun b h => by cases h)]
omit he in
theorem ch_same {n : ℕ} (h : ∀ c < 8, (e (top t true + n + c)).1 = 0) : ch t (vals t i o') true n = ch t (vals t i o) true n := by
  simp only [ch]
  congr 1
  funext c
  exact kept_fst hb (h c c.2)
end MoulinHelped.Adaptive.Packed.Halt
