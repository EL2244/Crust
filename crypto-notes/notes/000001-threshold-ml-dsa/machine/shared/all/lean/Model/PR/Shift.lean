import Model.PR.Shift0
namespace E2E.PR
open Lean.Grind MM Fields Classical

section
variable {F : Type} [Field F] (R : Par) (pt : Id → F)
/-- wd honest dealers, and a right inverse of the Vandermonde matrix on them. -/
def dealers : List Id := (R.hon R.S).take R.wd
noncomputable def vinv (h0 : Nat) : Id → F :=
  if h : ∃ u : Id → F, ∀ e, e < R.wd → lsum (dealers R) (fun i => pt i ^ e * u i) = if e = h0 then 1 else 0 then choose h
  else fun _ => 0
/-- μ kept n is the polynomial by which value n of the deal moves; mvU is the change of the polynomial of dealer i. -/
noncomputable def mvU (μ : Bool → Nat → F → F) (kept : Bool) (ι : Nat) (i : Id) (x : F) : F :=
  if i ∈ dealers R then lsum (List.range R.wd) fun h0 => vinv R pt h0 i * μ kept (R.wd * ι + h0) x else 0
/-- The translation of the streams, the same under each key of a pair: points and pieces carry μ, and late pads move by pd. -/
noncomputable def dlt (μ : Bool → Nat → F → F) (pd : Nat → Id → Id → F) : Ix → F
  | (_, .inl (false, kept), a, b, n) => if b ∈ R.seeded kept a then mvU R pt μ kept n a (pt b) else 0
  | (_, .inl (true, kept), a, b, n) => if R.Sends kept a b then - mvU R pt μ kept n a (pt b) else 0
  | (_, .inr r, a, b, n) => if r = 33 then pd n a b else 0
def Adm (μ : Bool → Nat → F → F) : Prop :=
  ∀ kept n, IsPoly (R.deg kept + 1) (μ kept n) ∧ ∀ c ∈ R.recv kept, R.C c = true → μ kept n (pt c) = 0

theorem dlt_add (μ μ' : Bool → Nat → F → F) (x : Ix) :
    dlt R pt (fun k n y => μ k n y + μ' k n y) (fun _ _ _ => 0) x
      = dlt R pt μ (fun _ _ _ => 0) x + dlt R pt μ' (fun _ _ _ => 0) x := by
  have hu : ∀ kept ι i y, mvU R pt (fun k n y => μ k n y + μ' k n y) kept ι i y
      = mvU R pt μ kept ι i y + mvU R pt μ' kept ι i y := fun kept ι i y => by
    unfold mvU
    split
    · rw [← lsum_add]; exact lsum_congr fun _ _ => by grind
    · grind
  obtain ⟨k, ⟨⟨_ | _, kept⟩ | r, a, b, n⟩⟩ := x <;> simp only [dlt, hu] <;> (try split) <;> grind
theorem mvU_zero (kept : Bool) (ι : Nat) (i : Id) (y : F) : mvU R pt (fun _ _ _ => 0) kept ι i y = 0 := by
  unfold mvU
  split
  · exact lsum_eq_zero fun _ _ => by grind
  · rfl
theorem dlt_zero (x : Ix) : dlt R pt (fun _ _ _ => 0) (fun _ _ _ => 0) x = 0 := by
  obtain ⟨k, ⟨⟨_ | _, kept⟩ | r, a, b, n⟩⟩ := x <;> simp only [dlt, mvU_zero] <;> (try split) <;> grind
theorem mvU_cor (μ : Bool → Nat → F → F) (kept : Bool) (ι : Nat) {i : Id} (hi : R.C i = true) (y : F) :
    mvU R pt μ kept ι i y = 0 := by
  unfold mvU
  rw [if_neg fun h => by have := (mem_hon.1 (List.mem_of_mem_take h)).2; rw [hi] at this; exact absurd this (by decide)]
theorem mvU_poly {μ : Bool → Nat → F → F} (hμ : Adm R pt μ) (kept : Bool) (ι : Nat) (i : Id) :
    IsPoly (R.deg kept + 1) (mvU R pt μ kept ι i) := by
  by_cases h : i ∈ dealers R
  · exact (IsPoly.lsum (l := List.range R.wd) fun h0 _ => ((hμ kept (R.wd * ι + h0)).1.smul (vinv R pt h0 i))).congr
      fun x => by simp only [mvU, h, if_true]
  · exact (IsPoly.zero _).congr fun x => by simp only [mvU, h, if_false]
theorem mvU_bad {μ : Bool → Nat → F → F} (hμ : Adm R pt μ) {kept : Bool} (ι : Nat) (i : Id) {c : Id} (hc : c ∈ R.recv kept)
    (hC : R.C c = true) : mvU R pt μ kept ι i (pt c) = 0 := by
  unfold mvU
  split
  · exact lsum_eq_zero fun _ _ => by rw [(hμ kept _).2 c hc hC]; grind
  · rfl
theorem rdS_add (t d : Ix → F) (k : Unit ⊕ (Id × Alt)) (l : Lab) (a b : Id) {n : Nat} (hn : n < 2 ^ 22) :
    rdS (fun x => t x + d x) k l a b n = rdS t k l a b n + d (k, l, a, b, ⟨n, hn⟩) := by
  simp only [rdS, hn, dite_true]
theorem mix_add {C link : Id → Bool} {alt : Id → Alt} {i j a b : Id} (t d : Ix → F) (kn : Lab → Id → Id → Nat → F) (l : Lab) {n : Nat}
    (hn : n < 2 ^ 22) (hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i ∧ j ≠ i)) {v : F} (hv : ∀ k, d (k, l, a, b, ⟨n, hn⟩) = v)
    (h0 : C j = true → v = 0) :
    mix C link alt i (fun x => t x + d x) kn l a b n = mix C link alt i t kn l a b n + v := by
  have ej : (if a = i then b else a) = j := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩
    · simp
    · simp [h]
  have e0 : ¬ (a ≠ i ∧ b ≠ i) := by rcases hab with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  simp only [mix, ej, e0, if_false]
  cases hC : C j with
  | true => simp only [if_true, h0 hC]; grind
  | false => simp only [Bool.false_eq_true, if_false]; rw [rdS_add t d _ l a b hn, hv]

variable {R pt} (hR : R.Ok) (hk : R.kind = .reshare) (hp : Pts R pt) {μ : Bool → Nat → F → F} (hμ : Adm R pt μ)
  (pd : Nat → Id → Id → F) (t : Ix → F) (kn : Lab → Id → Id → Nat → F) {link : Id → Bool} {alt : Id → Alt} {i : Id}
local notation "st" => mix R.C link alt i t kn
local notation "st'" => mix R.C link alt i (fun x => t x + dlt R pt μ pd x) kn

include hR hk hp in
theorem vinv_spec (h0 e : Nat) (he : e < R.wd) :
    lsum (dealers R) (fun i => pt i ^ e * vinv R pt h0 i) = if e = h0 then 1 else 0 := by
  have hd : Distinct pt (dealers R) := (hp.S.filter _).take _
  have hl : (dealers R).length = R.wd := by
    have := (wd_facts hR hk).2; simp only [dealers, List.length_take]; omega
  have hex : ∃ u : Id → F, ∀ e, e < R.wd → lsum (dealers R) (fun i => pt i ^ e * u i) = if e = h0 then 1 else 0 := by
    obtain ⟨u, hu⟩ := vandermonde_surj hd fun e => if e = h0 then 1 else 0
    exact ⟨u, fun e he => hu e (by omega)⟩
  unfold vinv
  rw [dif_pos hex]
  exact choose_spec hex e he
include hR hk hp in
theorem usum (μ : Bool → Nat → F → F) (kept : Bool) (n : Nat) (x : F) {G : List Id} (hG : G.Nodup) (hs : R.hon R.S ⊆ G) :
    lsum G (fun i => pt i ^ (n % R.wd) * mvU R pt μ kept (n / R.wd) i x) = μ kept n x := by
  have hw := (wd_facts hR hk).1
  have hm := Nat.mod_lt n hw
  have hd : (dealers R).Nodup := ((hp.S.filter _).take _).nodup
  rw [lsum_subset hG hd (fun a ha => hs (List.mem_of_mem_take ha)) fun a _ ha => by simp only [mvU, ha, if_false]; grind,
    lsum_congr (g := fun i => lsum (List.range R.wd) fun h0 =>
      pt i ^ (n % R.wd) * vinv R pt h0 i * μ kept (R.wd * (n / R.wd) + h0) x) fun a ha => by
        simp only [mvU, ha, if_true]; rw [← lsum_mul_left]; exact lsum_congr fun _ _ => by grind,
    lsum_comm, lsum_congr (g := fun h0 => (if n % R.wd = h0 then 1 else 0) * μ kept (R.wd * (n / R.wd) + h0) x)
      fun h0 _ => by rw [lsum_mul_right, vinv_spec hR hk hp h0 _ hm],
    lsum_single List.nodup_range (List.mem_range.2 hm) fun b _ hb => by rw [if_neg fun e => hb e.symm]; grind,
    if_pos rfl, Nat.div_add_mod]
  grind
include hR hk hp hμ in
theorem dpoly_move (hi : i ∈ R.hon R.S) (kept : Bool) {ι : Nat} (hι : ι < 2 ^ 22) (x : F) :
    R.dpoly pt st' kept ι i x = R.dpoly pt st kept ι i x + mvU R pt μ kept ι i x := by
  obtain ⟨s1, s2, s3, -⟩ := seeded_facts hR hk hp kept (mem_hon.1 hi).1
  unfold Par.dpoly
  rw [← interp_poly s2 (mvU_poly R pt hμ kept ι i) (Nat.le_of_eq s3.symm) x, ← interp_add]
  refine interp_congr (fun j hj => ?_) x
  exact mix_add t _ kn _ hι (Or.inl ⟨rfl, rfl⟩) (fun k => by simp only [Lab.point, dlt, hj, if_true])
    fun hC => mvU_bad R pt hμ ι i (s1 hj) hC
include hR hk hp hμ in
theorem piece_move (hi : i ∈ R.hon R.S) (kept : Bool) {cnt : Nat} (hc : cnt ≤ 2 ^ 22) (j : Id) :
    R.piece pt st' kept cnt i j = R.piece pt st kept cnt i j := by
  unfold Par.piece
  split
  · rename_i hs
    unfold tab
    refine List.map_congr_left fun ι hι => ?_
    have hw := (wd_facts hR hk).1
    have hι' : ι < 2 ^ 22 := by
      have h1 := List.mem_range.1 hι
      unfold ndeal at h1
      have h2 := (Nat.le_div_iff_mul_le hw).1 (Nat.succ_le_of_lt h1)
      have h3 : ι * 1 ≤ ι * R.wd := Nat.mul_le_mul_left _ hw
      rw [Nat.succ_mul] at h2
      omega
    rw [dpoly_move hR hk hp hμ pd t kn hi kept hι', mix_add t _ kn _ hι' (Or.inl ⟨rfl, rfl⟩)
      (v := - mvU R pt μ kept ι i (pt j)) (fun k => by simp only [Lab.deal, dlt, hs, if_true])
      fun hC => by rw [mvU_bad R pt hμ ι i hs.2.1 hC]; grind]
    grind
  · rfl
include hR hk hp hμ in
theorem share_move {kept : Bool} (hi : i ∈ R.hon (R.recv kept)) (del : Id → List F) {n : Nat} (hn : n < 2 ^ 22) :
    R.share pt st' kept del i n = R.share pt st kept del i n + μ kept n (pt i) := by
  have hι : n / R.wd < 2 ^ 22 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  obtain ⟨hi1, hi2⟩ := mem_hon.1 hi
  unfold Par.share
  rw [← usum hR hk hp μ kept n (pt i) hp.S.nodup List.filter_sublist.subset, D_eq hk, ← lsum_add]
  refine lsum_congr fun d hd => ?_
  by_cases e : i = d
  · subst e
    simp only [if_true]
    rw [dpoly_move hR hk hp hμ pd t kn (mem_hon.2 ⟨hd, hi2⟩) kept hι]; grind
  · by_cases hs : i ∈ R.seeded kept d
    · simp only [e, hs, if_true, if_false]
      rw [mix_add t _ kn _ hι (Or.inr ⟨rfl, rfl, fun e' => e e'.symm⟩) (v := mvU R pt μ kept (n / R.wd) d (pt i))
        (fun k => by simp only [Lab.point, dlt, hs, if_true]) fun hC => mvU_cor R pt μ kept _ hC _]
      grind
    · have hS : R.Sends kept d i := ⟨by rw [D_eq hk]; exact hd, hi1, e, hs⟩
      simp only [e, hs, if_false]
      rw [mix_add t _ kn _ hι (Or.inr ⟨rfl, rfl, fun e' => e e'.symm⟩) (v := - mvU R pt μ kept (n / R.wd) d (pt i))
        (fun k => by simp only [Lab.deal, dlt, hS, if_true]) fun hC => by rw [mvU_cor R pt μ kept _ hC]; grind]
      grind
/-- The change of the part of dealer i. -/
noncomputable def dpart (R : Par) (pt : Id → F) (μ : Bool → Nat → F → F) (i : Id) (n : Nat) : F :=
  pt i ^ (n % R.wd) * mvU R pt μ true (n / R.wd) i 0
include hR hk hp hμ in
theorem part_move (hi : i ∈ R.hon R.S) {n : Nat} (hn : n < 2 ^ 22) :
    R.part pt st' i n = R.part pt st i n + dpart R pt μ i n := by
  unfold Par.part dpart
  rw [dpoly_move hR hk hp hμ pd t kn hi true (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]; grind
include hR hk hp in
theorem dpart_sum (μ : Bool → Nat → F → F) (n : Nat) : lsum (R.hon R.S) (fun i => dpart R pt μ i n) = μ true n 0 :=
  usum hR hk hp μ true n 0 (hp.S.filter _).nodup fun _ h => h
include hR hk in
theorem pad_move' (hi : i ∈ R.hon R.S)
    (hpd : ∀ n a b, ¬ (a ∈ R.hon R.S ∧ b ∈ R.hon R.S) → pd n a b = 0) {n : Nat} (hn : n < 2 ^ 22) :
    padAt st' .late R.S i n = padAt st .late R.S i n + pad Fin.val R.S (pd n) i := by
  have _ := hR
  have _ := hk
  have _ := hi
  unfold padAt
  rw [← pad_add]
  unfold pad
  refine lsum_congr fun j hj => ?_
  have e : ∀ a b k, dlt R pt μ pd (k, Lab.late, a, b, ⟨n, hn⟩) = pd n a b := fun a b k => by
    simp only [Lab.late, dlt, if_true]
  have hc : R.C j = true → j ∉ R.hon R.S := fun hC h => by
    have := (mem_hon.1 h).2; rw [hC] at this; exact absurd this (by decide)
  by_cases a : i.val < j.val
  · simp only [a, if_true]
    exact mix_add t _ kn _ hn (Or.inl ⟨rfl, rfl⟩) (e _ _) fun hC => hpd _ _ _ fun h => hc hC h.2
  · by_cases b : j.val < i.val
    · have hne : j ≠ i := fun e' => by rw [e'] at b; omega
      simp only [a, b, if_true, if_false]
      rw [mix_add t _ kn _ hn (Or.inr ⟨rfl, rfl, hne⟩) (e _ _) fun hC => hpd _ _ _ fun h => hc hC h.1]
    · simp only [a, b, if_false]
include hR hk hp in
theorem wt_sum_hon {g : F → F} (hg : IsPoly (R.f + 1) g) (hz : ∀ c ∈ R.cOld, g (pt c) = 0) :
    lsum (R.hon R.S) (fun i => R.wt pt i * g (pt i)) = g 0 := by
  have h1 := hR.S_len
  rw [← interp_poly hp.S hg (by omega) 0]
  unfold interp
  rw [lsum_subset hp.S.nodup (hp.S.filter _).nodup List.filter_sublist.subset (m := R.hon R.S) fun c hc hn => by
    have hC : R.C c = true := by
      cases e : R.C c with
      | true => rfl
      | false => exact absurd (mem_hon.2 ⟨hc, e⟩) hn
    simp only [hz c (mem_cOld.2 ⟨hR.S_old c hc, hC⟩)]; grind]
  exact lsum_congr fun i hi => by simp only [Par.wt, D_eq hk, (mem_hon.1 hi).1, if_true]
end

end E2E.PR
