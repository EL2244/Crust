import Refine.Frazil.Proof.Honest.Bodies.Response
import Refine.Frazil.Proof.Small.Limbs
/-! # In two rounds the terms add up to v and to the labels -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open Common (Bytes)

theorem of_mapM_some {α β : Type} [Inhabited β] {f : α → Option β} {l : List α} {r : List β} (e : l.mapM f = some r) :
    (∀ x ∈ l, f x = some ((f x).getD default)) ∧ r = l.map fun x => (f x).getD default := by
  induction l generalizing r with
  | nil => cases e; simp
  | cons a l ih =>
    rw [List.mapM_cons] at e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨h1, h2⟩ := ih hc
    cases e
    exact ⟨fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exacts [by simp [hb], h1 x hx], by simp [hb, ← h2]⟩

/-- Value k of the draws from a stream. -/
def drawnM (m n : ℕ) (t : Tape) (k : ℕ) : ZMod m := nth m (((manyBelowM m t n 0).map (·.1)).getD []) k
def padM (m n : ℕ) (pads : List (Tape × Bool)) (k : ℕ) : ZMod m := (pads.map fun t => signed t.2 (drawnM m n t.1 k)).sum
/-- The packed labels of c garblers. -/
def labelBytes (p : Profile) (c : ℕ) (label : ℕ → ℕ → ZMod (M₀ p)) : Bytes := (List.range c).flatMap fun g =>
  (primes p).flatMap fun π => packed π ((List.range (countFor π)).map fun i => (label g i).val % π)
theorem bodyTerms_eq {p j S G v labels steps pads b} (e : bodyTerms p j S G v labels steps pads = some b) :
    let pad := padM (M₀ p) (1 + 52 * (rising G).length) pads
    let w := weight (pointM (M₀ p)) 0 S j
    b = le 4 (w * v + pad 0).val ++ labelBytes p (rising G).length fun g i =>
      w * (nth _ labels (52 * g + i) + (v : ZMod (M₀ p)) * nth _ steps (52 * (rising G)[g]! + i)) + pad (1 + (52 * g + i)) := by
  intro pad w
  unfold bodyTerms at e
  obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨h1, h2⟩ := of_mapM_some hr
  have ep : ∀ k, (r.map fun y => if y.2 then nth (M₀ p) y.1 k else -nth (M₀ p) y.1 k).sum = pad k := fun k => by
    rw [h2, List.map_map]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 (h1 t ht)
    simp only [Function.comp_apply, hy, Option.map_some, Option.getD_some, drawnM, signed]
  simp only [ep] at e
  exact (Option.some.inj e).symm
/-- The residues of label number n / 5 modulo prime number n mod 5. -/
def digitsOf (p : Profile) (label : ℕ → ℕ → ZMod (M₀ p)) (n : ℕ) : List ℕ :=
  (List.range (countFor (primeAt p (n % 5)))).map fun i => (label (n / 5) i).val % primeAt p (n % 5)
theorem labelBytes_eq (p : Profile) (label : ℕ → ℕ → ZMod (M₀ p)) : ∀ c,
    labelBytes p c label = (List.range (5 * c)).flatMap fun n => packed (primeAt p (n % 5)) (digitsOf p label n)
  | 0 => rfl
  | c + 1 => by
    have := labelBytes_eq p label c
    unfold labelBytes at this ⊢
    rw [List.range_succ, List.flatMap_append, this, Nat.mul_succ, List.range_add, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_map, primes_eq, List.flatMap_map]
    refine congrArg _ (List.flatMap_congr fun t ht => ?_)
    have ht := List.mem_range.1 ht
    simp only [digitsOf, show (5 * c + t) % 5 = t by omega, show (5 * c + t) / 5 = c by omega]
theorem readTerms_eq {p : Profile} (h : InTwo p) (e8 : late p = p.f.val) (x : ZMod (M₀ p)) (label : ℕ → ℕ → ZMod (M₀ p)) :
    readTerms p (le 4 x.val ++ labelBytes p (p.f.val + 1) label) = some (x.val, (List.range (5 * (p.f.val + 1))).map (digitsOf p label)) := by
  have m := M₀_le p
  have : NeZero (M₀ p) := ⟨by omega⟩
  have lt := ZMod.val_lt x
  have num : number (le 4 x.val) = x.val := by rw [number_le]; exact Nat.mod_eq_of_lt (by omega)
  rw [readTerms, e8, List.take_left' (le_length ..), List.drop_left' (le_length ..), num, labelBytes_eq, if_pos, mapM_map_some _ (digitsOf p label)]
  · rfl
  · intro n hn
    have hn := List.mem_range.1 hn
    obtain ⟨-, a, -, -, b, -⟩ := primeAt_facts p (t := n % 5) (by omega)
    have := chunk_flatMap (n := 33) (fun n => packed (primeAt p (n % 5)) (digitsOf p label n)) [] (List.range (5 * (p.f.val + 1))) n
      (by simpa using hn) fun _ _ => packed_length ..
    rw [List.append_nil, List.getElem_range] at this
    have e := unpacked_packed (m := primeAt p (n % 5)) (by omega) (digitsOf p label n)
      (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (by omega)) (by simpa [digitsOf] using b)
    rw [this]
    simpa [digitsOf] using e
  · refine ⟨?_, lt⟩
    rw [List.length_append, le_length, h.bytes.2.2.2.2.2, e8, List.length_flatMap]
    simp; ring
theorem pads_cancel {g all S s d o} (h : Team g all S s d o) (m n use i k : ℕ) :
    ∑ j ∈ members S, padM m n ((o j).pads (s j) use i) k = 0 := by
  rw [← cancel S (fun j l => drawnM m n (h.pad use i j l) k) fun j hj l hl => by rw [h.pad_symm use i hj hl]]
  exact Finset.sum_congr rfl fun j hj => by rw [h.pads_eq hj, padM, List.map_map]; rfl

theorem two_holds {g all S s d o} (h : Team g all S s d o) (two : ¬ Three g.profile) (G i : ℕ) (v : ℕ → ℕ) (labels steps : ℕ → List ℕ)
    (V : ZMod (M₀ g.profile)) (K Δ : ℕ → List ℕ) (terms : List Bytes) (hG : (rising G).length = g.profile.f.val + 1)
    (hv : SharesN (pointM (M₀ g.profile)) 0 g.profile.f.val S v V)
    (hK : ∀ a ≤ g.profile.f.val, ∀ n < 52, SharesN (pointM (M₀ g.profile)) 0 g.profile.f.val S (fun j => (labels j)[52 * a + n]!) (nth _ (K a) n) ∧
      SharesN (pointM (M₀ g.profile)) 0 g.profile.f.val S (fun j => (steps j)[52 * (rising G)[a]! + n]!) (nth _ (Δ a) n))
    (e : (rising S).mapM (fun j => bodyTerms g.profile j S G (v j) (labels j) (steps j) ((o j).pads (s j) 3 i)) = some terms) :
    sumTerms g.profile terms = some (V.val, (List.range (5 * (g.profile.f.val + 1))).map fun n =>
      primeLabel g.profile (K (n / 5)) (Δ (n / 5)) (n % 5) V.val) := by
  have m := M₀_le g.profile
  have : NeZero (M₀ g.profile) := ⟨by omega⟩
  let pad j := padM (M₀ g.profile) (1 + 52 * (rising G).length) ((o j).pads (s j) 3 i)
  let w j := weight (pointM (M₀ g.profile)) 0 S j
  let x j : ZMod (M₀ g.profile) := w j * v j + pad j 0
  let label j a n : ZMod (M₀ g.profile) := w j * (nth _ (labels j) (52 * a + n) + (v j : ZMod (M₀ g.profile)) * nth _ (steps j) (52 * (rising G)[a]! + n)) +
    pad j (1 + (52 * a + n))
  obtain ⟨h1, h2⟩ := of_mapM_some e
  have et : terms = (rising S).map fun j => le 4 (x j).val ++ labelBytes g.profile (g.profile.f.val + 1) (label j) := by
    rw [h2]; exact List.map_congr_left fun j hj => by rw [← hG]; exact bodyTerms_eq (h1 j hj)
  have sx : ∑ j ∈ members S, x j = V := by
    rw [Finset.sum_add_distrib, pads_cancel h, add_zero]; exact h.value (apartM h.row.1) (e := g.profile.f.val) (by omega) hv
  have sl : ∀ a ≤ g.profile.f.val, ∀ n < 52, ∑ j ∈ members S, label j a n = nth _ (K a) n + V * nth _ (Δ a) n := fun a ha n hn => by
    rw [Finset.sum_add_distrib, pads_cancel h, add_zero]
    exact h.value (apartM h.row.1) (two_mul _).ge ((Shares.mono (hK a ha n hn).1 (Nat.le_add_right _ _)).add (Shares.mul hv (hK a ha n hn).2))
  rw [sumTerms, et, List.mapM_map, Function.comp_def, mapM_map_some _ (fun j => ((x j).val, (List.range (5 * (g.profile.f.val + 1))).map (digitsOf g.profile (label j))))
    fun j _ => readTerms_eq ⟨h.row.1.served, two⟩ h.row.1.late _ _, Option.map_some, List.map_map, sum_rising, h.row.1.late]
  refine congrArg some (Prod.ext ?_ (List.map_congr_left fun n hn => ?_))
  · simp only [Function.comp_apply]
    rw [← ZMod.val_natCast, Nat.cast_sum, ← sx]; simp only [ZMod.natCast_zmod_val]
  · have hn := List.mem_range.1 hn
    obtain ⟨-, a, -, c, -, -, dvd, -⟩ := primeAt_facts g.profile (t := n % 5) (by omega)
    refine residues_congr fun k hk => ?_
    let φ := ZMod.castHom dvd (ZMod (primeAt g.profile (n % 5)))
    have cast : ∀ y : ZMod (M₀ g.profile), ((y.val : ℕ) : ZMod (primeAt g.profile (n % 5))) = φ y := fun y => by rw [ZMod.natCast_val]; rfl
    have := congrArg φ (sl (n / 5) (by omega) k (by omega))
    rw [map_add, map_mul, map_sum, nth, nth, map_natCast, map_natCast] at this
    rw [List.map_map, sum_rising, cast, nth, nth, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, nth]
    rw [getElem!_pos _ n (by simpa using hn), List.getElem_map, List.getElem_range, digitsOf, getElem!_pos _ k (by simpa using hk),
      List.getElem_map, List.getElem_range, ZMod.natCast_mod, cast]

end Refine.Frazil.Honest
