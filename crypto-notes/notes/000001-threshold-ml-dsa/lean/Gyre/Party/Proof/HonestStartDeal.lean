import Gyre.Party.Proof.HonestParts
import Gyre.Party.Proof.AlgebraSeeded
import Gyre.Party.Proof.Formats
/-! # An honest batch: one dealing -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

/-! ## Places in a row of records -/
theorem cut_mid (a b c : Bytes) {i n : ℕ} (hi : i = a.length) (hn : n = b.length) : cut (a ++ b ++ c) i n = b := by
  subst hi hn; simp [cut]
theorem cut_flatMap_at {α : Type} (F : α → Bytes) (a c : Bytes) (l : List α) {k : ℕ} (hk : k < l.length) {i n : ℕ}
    (hi : i = a.length + ((l.take k).map fun x => (F x).length).sum) (hn : n = (F l[k]).length) :
    cut (a ++ l.flatMap F ++ c) i n = F l[k] := by
  have : l.flatMap F = (l.take k).flatMap F ++ F l[k] ++ (l.drop (k + 1)).flatMap F := by
    conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [this, show a ++ ((l.take k).flatMap F ++ F l[k] ++ (l.drop (k + 1)).flatMap F) ++ c =
    (a ++ (l.take k).flatMap F) ++ F l[k] ++ ((l.drop (k + 1)).flatMap F ++ c) by simp only [List.append_assoc]]
  exact cut_mid _ _ _ (by simp [hi, List.length_flatMap]) hn
theorem sum_const {α : Type} {g : α → ℕ} {s : ℕ} {l : List α} (h : ∀ x ∈ l, g x = s) : (l.map g).sum = l.length * s := by
  rw [List.map_congr_left h]; simp
theorem cut_block {α : Type} (F : α → Bytes) (a c : Bytes) (l : List α) {s : ℕ} (h : ∀ x ∈ l, (F x).length = s) {k : ℕ}
    (hk : k < l.length) {i : ℕ} (hi : i = a.length + k * s) : cut (a ++ l.flatMap F ++ c) i s = F l[k] :=
  cut_flatMap_at F a c l hk (by rw [hi, sum_const fun x hx => h x (List.mem_of_mem_take hx)]; simp [hk.le])
    (h _ (List.getElem_mem _)).symm
theorem length_flat {α : Type} {F : α → Bytes} {l : List α} {s : ℕ} (h : ∀ x ∈ l, (F x).length = s) :
    (l.flatMap F).length = l.length * s := by rw [List.length_flatMap, sum_const h]
theorem cut_cut (b : Bytes) (i n m : ℕ) (h : m ≤ n) : (cut b i n).take m = cut b i m := by
  simp [cut, List.take_take, min_eq_left h]
theorem xor_xor {a b : Bytes} (h : a.length = b.length) : xor (xor a b) b = a := by
  refine List.ext_getElem (by simp [xor, h]) fun i h1 h2 => ?_
  simp only [xor, List.getElem_zipWith]
  apply Fin.ext
  simp [Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc]

/-! ## Interpolation -/
theorem seeded_length {B : Batch} (nd : B.listed.Nodup) (many : B.f + 2 ≤ B.listed.length) {i : ℕ} (hi : i ∈ B.listed) :
    (B.seeded i).length = B.f + 1 := by
  have hd := List.idxOf_lt_length_of_mem hi
  unfold Batch.seeded
  generalize B.listed.idxOf i = d at *
  have e : B.listed = (List.range B.listed.length).map (B.listed.getD · 0) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
  have idx : ∀ k ∈ List.range B.listed.length, B.listed.idxOf (B.listed.getD k 0) = k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (List.mem_range.1 hk)]; exact nd.idxOf_getElem _ _
  conv_lhs => arg 1; arg 2; rw [e]
  rw [List.filter_map, List.length_map, List.filter_congr (q := fun k => decide (1 ≤ (k + B.listed.length - d) % B.listed.length ∧
    (k + B.listed.length - d) % B.listed.length ≤ B.f + 1)) fun k hk => by simp only [Function.comp, idx k hk]]
  generalize B.listed.length = m at *
  have md (x : ℕ) (h : x < 2 * m) : x % m = if x < m then x else x - m := mod_wrap h
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Eq.trans ?_ (show (Finset.Icc 1 (B.f + 1)).card = B.f + 1 by simp)
  refine Finset.card_bij' (fun k _ => (k + m - d) % m) (fun g _ => (g + d) % m) (fun k hk => ?_) (fun g hg => ?_) (fun k hk => ?_)
    fun g hg => ?_
  · simpa using (List.mem_filter.1 (List.mem_toFinset.1 hk)).2
  · rw [Finset.mem_Icc] at hg
    have : ((g + d) % m + m - d) % m = g := by rw [md (g + d) (by omega)]; split <;> rw [md _ (by omega)] <;> split <;> omega
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, this, decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by omega), hg⟩
  · have := List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hk)).1
    show ((k + m - d) % m + d) % m = k
    rw [md (k + m - d) (by omega)]; split <;> rw [md _ (by omega)] <;> split <;> omega
  · rw [Finset.mem_Icc] at hg
    show ((g + d) % m + m - d) % m = g
    rw [md (g + d) (by omega)]; split <;> rw [md _ (by omega)] <;> split <;> omega
theorem length_through (P : List ℕ) (v : List (List Fq)) (x n : ℕ) : (through P v x n).length = n := by simp [through]
/-- Each place of an interpolated vector, also past its end. -/
theorem through_getD (P : List ℕ) (g : ℕ → List Fq) {n : ℕ} (h : ∀ a ∈ P, (g a).length = n) (x c : ℕ) :
    (through P (P.map g) x n).getD c 0 = (P.map fun a => weight P x a * (g a).getD c 0).sum := by
  by_cases hc : c < n
  · rw [List.getD_eq_getElem _ _ (by simpa [through] using hc)]
    simp [through, ← List.map_prod_left_eq_zip, Function.comp_def]
  · rw [List.getD_eq_default _ _ (by simpa [through] using hc), List.map_congr_left (g := fun _ => 0) fun a ha => by
      rw [List.getD_eq_default _ _ (by rw [h a ha]; omega), mul_zero]]
    simp
theorem through_eval {P : List ℕ} (nd : P.Nodup) (g : ℕ → List Fq) {n : ℕ} (h : ∀ a ∈ P, (g a).length = n) (x c : ℕ) :
    (through P (P.map g) x n).getD c 0 = (interp P (P.map g) c).eval (x : Fq) := by
  have := through_interp nd (v := P.map g) (by simp) x (c + 1)
  have e := congrArg (·.getD c 0) this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self c), Option.map_some, Option.getD_some,
    through] at e
  rw [through_getD P g h, ← e]
  simp [← List.map_prod_left_eq_zip, Function.comp_def, List.getD_eq_getElem?_getD]
theorem through_node {P : List ℕ} (hP : Points P) (g : ℕ → List Fq) {n : ℕ} (h : ∀ a ∈ P, (g a).length = n) {l : ℕ} (hl : l ∈ P) :
    through P (P.map g) l n = g l := by
  refine List.ext_getElem (by rw [length_through, h l hl]) fun c h1 h2 => ?_
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, through_eval hP.1 g h, interp,
    Lagrange.eval_interpolate_at_node _ hP.injOn (List.mem_toFinset.2 hl), entry_map g hl]
theorem total_apply (γ : Engine.Ext Fq) (v : List Fq) (c : Fin 16) : total γ v c =
    v.getD (v.length - 16 + c) 0 + ∑ t ∈ Finset.range (v.length - 16), v.getD t 0 * γ.pow (t + 1) c := by
  rw [total, Pi.add_apply, Finset.sum_apply]; rfl
theorem sum_swap (P : List ℕ) (n : ℕ) (F : ℕ → ℕ → Fq) (u : ℕ → Fq) :
    ∑ t ∈ Finset.range n, (P.map (F · t)).sum * u t = (P.map fun a => ∑ t ∈ Finset.range n, F a t * u t).sum := by
  induction P with
  | nil => simp
  | cons a P ih => simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
/-- The sum of a test is linear in the points. -/
theorem total_through (γ : Engine.Ext Fq) (P : List ℕ) (g : ℕ → List Fq) {n : ℕ} (h : ∀ a ∈ P, (g a).length = n) (x : ℕ) :
    List.ofFn (total γ (through P (P.map g) x n)) = through P (P.map fun a => List.ofFn (total γ (g a))) x 16 := by
  refine List.ext_getElem (by rw [length_through, List.length_ofFn]) fun c h1 h2 => ?_
  have hc : c < 16 := by rwa [List.length_ofFn] at h1
  rw [← List.getD_eq_getElem (through _ _ _ _) 0, through_getD P _ (n := 16) (fun _ _ => List.length_ofFn), List.getElem_ofFn, total_apply,
    length_through]
  have one : ∀ a ∈ P, weight P x a * (List.ofFn (total γ (g a))).getD c 0 = weight P x a * (g a).getD (n - 16 + c) 0 +
      ∑ t ∈ Finset.range (n - 16), weight P x a * (g a).getD t 0 * γ.pow (t + 1) ⟨c, hc⟩ := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn, total_apply, h a ha, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  rw [List.map_congr_left one, List.sum_map_add, ← sum_swap]
  simp only [through_getD P g h]
theorem take_drop_block {α β : Type} (F : α → List β) {s : ℕ} : ∀ (l : List α) (_ : ∀ x ∈ l, (F x).length = s) {j : ℕ} (hj : j < l.length),
    ((l.flatMap F).drop (s * j)).take s = F l[j]
  | a :: l, h, 0, _ => by simp [List.take_left' (h a (by simp))]
  | a :: l, h, j + 1, hj => by
    rw [List.flatMap_cons, mul_add, mul_one, add_comm, ← List.drop_drop, List.drop_left' (h a (by simp))]
    exact take_drop_block F l (fun x hx => h x (by simp [hx])) (by simpa using hj)

/-! ## The dealing of an honest party -/
namespace Cast
variable (O K)
def stream (i l : ℕ) : List Fq := K.B.stream O (K.key O i l) i l
/-- The points of l from dealer i. -/
def point (i l : ℕ) : List Fq := through (K.B.seeded i) ((K.B.seeded i).map (K.stream O i)) l K.B.len
def deal (i : ℕ) : Dealing := K.B.deal O i (K.seed O i) (K.B.seals O K.x.who i (K.seed O i) (K.link i))
def sealed (i l : ℕ) : Bytes := K.B.seal O false (K.seed O i) i l (linkTo O (K.link i) (K.x.who.linkKey l))
def parcel (i l : ℕ) : Bytes := if l = i then [] else K.sealed O i l ++ O.keyName (K.key O i l) K.B.sid i l ++
  if l ∈ K.B.seeded i then [] else pack (List.zipWith (· - ·) (K.point O i l) (K.stream O i l))
def digests (i : ℕ) : Bytes := K.L.flatMap fun l => O.digest 16 (K.parcel O i l)
def sums (i : ℕ) : List Fq := (K.B.seeded i).flatMap fun l => List.ofFn (total (K.B.gamma O i (K.digests O i)) (K.stream O i l))
/-- No objection stands, and the links decapsulate. -/
structure Linked : Prop where
  (none : K.B.objections = []) (len : K.B.len ≤ 10 ^ 7)
  link : ∀ i ∈ K.L, ∀ l ∈ K.L, i ≠ l → ∃ ct k, linkTo O (K.link i) (K.x.who.linkKey l) = some (ct, k) ∧
    ct.length = kemBytes ∧ O.decapsulate (O.linkKemSeed (K.link l)) ct = some k
end Cast
theorem deal_parcels (hL : K.Linked O) (i : ℕ) : (K.deal O i).parcels = K.L.map (K.parcel O i) := by
  simp only [Cast.deal, Batch.deal, Batch.seals, hL.none, ← List.map_prod_left_eq_zip, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  by_cases e : l = i
  · simp [e, Cast.parcel]
  · simp only [Function.comp, e, if_false, List.not_mem_nil, Cast.parcel]; rfl
theorem deal_header (hL : K.Linked O) (i : ℕ) : (K.deal O i).header = K.digests O i ++ pack (K.sums O i) := by
  have : (K.deal O i).parcels.flatMap (O.digest 16) = K.digests O i := by rw [deal_parcels hL, List.flatMap_map]; rfl
  rw [Cast.sums, ← this]
  simp only [Cast.deal, Batch.deal, List.flatMap_map, Cast.stream, Cast.key]
theorem deal_own (i : ℕ) : (K.deal O i).own = K.point O i i := rfl
theorem stream_length (i l : ℕ) : (K.stream O i l).length = K.B.len := by simp [Cast.stream, Batch.stream]
theorem point_length (i l : ℕ) : (K.point O i l).length = K.B.len := length_through ..
theorem Cast.Fine.seeded (hK : K.Fine O) {i : ℕ} (hi : i ∈ K.L) : (K.B.seeded i).length = K.B.f + 1 :=
  seeded_length hK.nodup (by have := hK.many; have := hK.pos; simp only [Cast.L] at *; omega) hi
theorem Cast.Fine.nodes (hK : K.Fine O) (i : ℕ) : Points (K.B.seeded i) := hK.points (seeded_sublist ..)
theorem sealed_eq (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) : ∃ ct s, ct.length = kemBytes ∧
    O.decapsulate (O.linkKemSeed (K.link l)) ct = some s ∧
    K.sealed O i l = ct ++ xor (K.key O i l) (O.keyMask false s K.B.sid i l (O.keyName (K.key O i l) K.B.sid i l) ct) := by
  obtain ⟨ct, s, e, h1, h3⟩ := hL.link i hi l hl ne.symm
  exact ⟨ct, s, h1, h3, by simp only [Cast.sealed, e, Batch.seal, Cast.key]⟩
theorem key_length (hK : K.Fine O) (i l : ℕ) : (K.key O i l).length = 32 := (hK.sound.short.2.2.2.2.2.1 ..).1
theorem sealed_length (hK : K.Fine O) (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) :
    (K.sealed O i l).length = sealBytes := by
  obtain ⟨ct, s, h1, -, e⟩ := sealed_eq hL hi hl ne
  simp [e, h1, xor, key_length hK, hK.sound.short.2.2.2.2.2.2.1]
theorem name_length (hK : K.Fine O) (k : Bytes) (i l : ℕ) : (O.keyName k K.B.sid i l).length = 64 := (hK.sound.short.2.2.2.2.2.1 ..).2.1
theorem parcel_length (hK : K.Fine O) (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) :
    (K.parcel O i l).length = K.B.parcelLen i l := by
  unfold Cast.parcel Batch.parcelLen
  by_cases e : l = i
  · simp [e]
  · rw [if_neg e, if_neg (Ne.symm e)]
    split_ifs <;> simp [sealed_length hK hL hi hl e, name_length hK, pack_length, point_length, stream_length, ← add_assoc]
theorem digests_length (hK : K.Fine O) (i : ℕ) : (K.digests O i).length = 64 * K.L.length := by
  rw [Cast.digests, length_flat fun l _ => hK.sound.long.1 .., mul_comm]
theorem sums_length (hK : K.Fine O) {i : ℕ} (hi : i ∈ K.L) : (K.sums O i).length = 16 * (K.B.f + 1) := by
  simp [Cast.sums, List.length_flatMap, hK.seeded hi, mul_comm]
theorem header_length (hK : K.Fine O) (hL : K.Linked O) {i : ℕ} (hi : i ∈ K.L) : (K.deal O i).header.length = K.B.headerLen := by
  rw [deal_header hL, List.length_append, digests_length hK, pack_length, sums_length hK hi]; rfl
theorem header_sums (hK : K.Fine O) (hL : K.Linked O) {i : ℕ} (hi : i ∈ K.L) :
    unpack (K.deal O i).header (64 * K.B.listed.length) (16 * (K.B.f + 1)) = some (K.sums O i) := by
  have := unpack_pack (K.digests O i) [] (K.sums O i)
  rwa [List.append_nil, digests_length hK, sums_length hK hi, ← deal_header hL] at this
theorem parcel_item (hK : K.Fine O) (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) (hs : l ∉ K.B.seeded i) :
    unpack (K.parcel O i l) parcelHead K.B.len = some (List.zipWith (· - ·) (K.point O i l) (K.stream O i l)) := by
  have := unpack_pack (K.sealed O i l ++ O.keyName (K.key O i l) K.B.sid i l) [] (List.zipWith (· - ·) (K.point O i l) (K.stream O i l))
  rw [List.append_nil, List.length_append, sealed_length hK hL hi hl ne, name_length hK, List.length_zipWith, point_length, stream_length,
    min_self] at this
  rw [Cast.parcel, if_neg ne, if_neg hs]; exact this
theorem parcel_name (hK : K.Fine O) (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) :
    cut (K.parcel O i l) sealBytes 64 = O.keyName (K.key O i l) K.B.sid i l := by
  rw [Cast.parcel, if_neg ne]; exact cut_mid _ _ _ (sealed_length hK hL hi hl ne).symm (name_length hK ..).symm
theorem parcel_fits (hK : K.Fine O) (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) :
    K.B.Fits O i l (K.deal O i).header (K.parcel O i l) := by
  refine ⟨header_length hK hL hi, by rw [header_sums hK hL hi]; rfl, parcel_length hK hL hi hl, ?_, fun hs => by
    rw [parcel_item hK hL hi hl ne hs]; rfl⟩
  have := cut_block (fun l => O.digest 16 (K.parcel O i l)) [] (pack (K.sums O i)) K.L (fun l _ => hK.sound.long.1 ..)
    (List.idxOf_lt_length_of_mem hl) (i := 64 * K.B.listed.idxOf l) (by simp [mul_comm])
  rw [deal_header hL, Cast.digests, ← List.nil_append (List.flatMap _ _), this, List.getElem_idxOf]
theorem parcel_unseal (hK : K.Fine O) (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) :
    K.B.unseal O false i l (O.linkKemSeed (K.link l)) ((K.parcel O i l).take sealBytes) (cut (K.parcel O i l) sealBytes 64) =
      some (K.key O i l) := by
  obtain ⟨ct, s, h1, h2, e⟩ := sealed_eq hL hi hl ne
  have e1 : (K.parcel O i l).take sealBytes = K.sealed O i l := by
    rw [Cast.parcel, if_neg ne, List.append_assoc, List.take_left' (sealed_length hK hL hi hl ne)]
  have e2 : (K.sealed O i l).take kemBytes = ct := by rw [e, List.take_left' h1]
  have m := hK.sound.short.2.2.2.2.2.2.1
  have e3 : cut (K.sealed O i l) kemBytes 32 =
      xor (K.key O i l) (O.keyMask false s K.B.sid i l (O.keyName (K.key O i l) K.B.sid i l) ct) := by
    rw [e, ← List.append_nil (ct ++ _)]; exact cut_mid _ _ _ h1.symm (by simp [xor, key_length hK, m])
  simp only [Batch.unseal, e1, e2, e3, h2, parcel_name hK hL hi hl ne, Option.bind_eq_bind, Option.bind_some,
    xor_xor ((key_length hK i l).trans (m ..).symm), if_true]
theorem parcel_receive (hK : K.Fine O) (hL : K.Linked O) {i l : ℕ} (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) :
    K.B.receive O i l (K.deal O i).header (K.parcel O i l) (K.key O i l) = some (K.point O i l) := by
  have v : (if l ∈ K.B.seeded i then K.B.stream O (K.key O i l) i l else List.zipWith (· + ·) (K.B.stream O (K.key O i l) i l)
      ((unpack (K.parcel O i l) parcelHead K.B.len).getD [])) = K.point O i l := by
    split_ifs with hs
    · exact (through_node (hK.nodes i) _ (fun a _ => stream_length i a) hs).symm
    · rw [parcel_item hK hL hi hl ne hs, Option.getD_some]
      refine List.ext_getElem (by simp [point_length, stream_length, Batch.stream]) fun c h1 h2 => ?_
      simp [Cast.stream]
  have g : K.B.gamma O i (K.deal O i).header = K.B.gamma O i (K.digests O i) := by
    simp only [Batch.gamma, deal_header hL]
    rw [List.take_left' (digests_length hK i), List.take_of_length_le (digests_length hK i).le]
  have s : ((List.range (K.B.f + 1)).map fun j => ((K.sums O i).drop (16 * j)).take 16) =
      (K.B.seeded i).map fun a => List.ofFn (total (K.B.gamma O i (K.digests O i)) (K.stream O i a)) := by
    refine List.ext_getElem (by simp [hK.seeded hi]) fun j h1 h2 => ?_
    have hj : j < (K.B.seeded i).length := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, Cast.sums]
    exact take_drop_block _ _ (fun _ _ => List.length_ofFn) hj
  simp only [Batch.receive, v, header_sums hK hL hi, Option.getD_some, parcel_name hK hL hi hl ne, g, s, true_and]
  exact if_pos (total_through _ _ _ (fun a _ => stream_length i a) l)
end Gyre.Party
