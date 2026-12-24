import Model.PE.Det
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM Fields Classical

abbrev Amt (F : Type) := Lab → Id → Id → Nat → F
def trF {F : Type} [Field F] (d : Amt F) (t : Ix → F) : Ix → F := fun x => t x + d x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.val
def tr (d : Strm) (ω : Om) : Om := (trF d.p ω.1, trF d.q ω.2.1, ω.2.2)
def Quiet {F : Type} [Field F] (C : Id → Bool) (d : Amt F) : Prop :=
  ∀ l a b n, C a = true ∨ C b = true ∨ 2 ^ 22 ≤ n → d l a b n = 0
def Sh {F : Type} [Field F] (L : Lab → Prop) (i : Id) (d st st' : Amt F) : Prop :=
  ∀ l, L l → ∀ a b n, st' l a b n = st l a b n + if a = i ∨ b = i then d l a b n else 0

section
variable {F : Type} [Field F]
theorem trF_inj {d : Amt F} {t t' : Ix → F} (h : trF d t = trF d t') : t = t' := by
  funext x; have := congrFun h x; unfold trF at this; grind
theorem Quiet.add {C : Id → Bool} {d e : Amt F} (h : Quiet C d) (h' : Quiet C e) :
    Quiet C fun l a b n => d l a b n + e l a b n := fun l a b n x => by simp only [h l a b n x, h' l a b n x]; grind
theorem mix_trF {C : Id → Bool} {d : Amt F} (h : Quiet C d) (link : Id → Bool) (alt : Id → Alt) (i : Id) (t : Ix → F) (kn : Amt F) :
    Sh (fun _ => True) i d (mix C link alt i t kn) (mix C link alt i (trF d t) kn) := fun l _ a b n => by
  unfold mix rdS trF
  by_cases e : a ≠ i ∧ b ≠ i
  · have : ¬ (a = i ∨ b = i) := fun x => x.elim e.1 e.2
    rw [if_pos e, if_pos e, if_neg this]; grind
  · have e' : a = i ∨ b = i := by grind
    simp only [if_neg e, if_pos e']
    by_cases c : C (if a = i then b else a) = true
    · have : d l a b n = 0 := h l a b n (by split at c <;> simp [c])
      simp only [if_pos c, this]; grind
    · simp only [if_neg c]
      by_cases c2 : n < 2 ^ 22
      · simp only [dif_pos c2]
      · have : d l a b n = 0 := h l a b n (.inr (.inr (by omega)))
        simp only [dif_neg c2, this]; grind
end
theorem tr_inj {d : Strm} {ω ω' : Om} (h : tr d ω = tr d ω') : ω = ω' := by
  obtain ⟨a, b, c⟩ := ω; obtain ⟨a', b', c'⟩ := ω'
  simp only [tr, Prod.mk.injEq] at h
  rw [trF_inj h.1, trF_inj h.2.1, h.2.2]
theorem view_tr {C : Id → Bool} {d : Strm} (hp : Quiet C d.p) (hq : Quiet C d.q) (ω : Om) (i : Id) (J : Join) :
    Sh (fun _ => True) i d.p (view C ω i J).s.p (view C (tr d ω) i J).s.p ∧
    Sh (fun _ => True) i d.q (view C ω i J).s.q (view C (tr d ω) i J).s.q ∧ (view C (tr d ω) i J).blk = (view C ω i J).blk :=
  ⟨mix_trF hp _ _ _ _ _, mix_trF hq _ _ _ _ _, rfl⟩

section Lists
variable {R : Par} (h : R.Ok)
theorem mem_hon {l : List Id} {i : Id} : i ∈ R.hon l ↔ i ∈ l ∧ R.C i = false := by simp [Par.hon]
theorem mem_cor {l : List Id} {i : Id} : i ∈ R.cor l ↔ i ∈ l ∧ R.C i = true := by simp [Par.cor]
theorem nodup_of_sorted {l : List Id} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun x => Fin.ne_of_lt x
include h
theorem S_nodup : R.S.Nodup := nodup_of_sorted h.S_sorted
theorem D_sub : R.D ⊆ R.S := by unfold Par.D; split; exact fun _ x => x; exact (List.take_sublist _ _).subset
theorem D_nodup : R.D.Nodup := by unfold Par.D; split; exact S_nodup h; exact (S_nodup h).sublist (List.take_sublist _ _)
theorem D_len : 2 * R.f + 1 ≤ R.D.length := by have := h.S_len; unfold Par.D; split <;> simp <;> omega
theorem mem_cOld {i : Id} (hi : i ∈ R.S) (hc : R.C i = true) : i ∈ R.cOld := by
  have := h.S_old i hi; simp [Par.cOld, Par.cor, hc, this]
theorem hon_len {l : List Id} (hl : l.Nodup) (hs : l ⊆ R.S) : l.length ≤ (R.hon l).length + R.f := by
  have a := List.length_eq_countP_add_countP (l := l) R.C
  have b : (R.cor l).length ≤ R.cOld.length := List.Nodup.length_le_of_subset (hl.filter _) fun i hi =>
    mem_cOld h (hs (mem_cor.1 hi).1) (mem_cor.1 hi).2
  have c := h.S_cor
  simp only [Par.hon, Par.cor, ← List.countP_eq_length_filter] at b ⊢
  have : l.countP (fun a => !R.C a) = l.countP fun a => decide (¬ R.C a = true) := by congr; funext a; simp
  omega
theorem recv_facts (kept : Bool) : (R.recv kept).Nodup ∧ 2 * R.deg kept + 1 ≤ (R.recv kept).length ∧
    ((∀ i ∈ R.recv kept, i.val < 128) ∨ ∀ i ∈ R.recv kept, 128 ≤ i.val) := by
  have a := S_nodup h; have b := D_nodup h; have c := D_len h; have d := h.S_len; have e := h.S_old
  unfold Par.recv Par.deg
  by_cases k : R.kind = .reshare
  · have := h.N_ok k
    cases kept <;> simp only [k, if_true, true_and, Bool.false_eq_true, if_false]
    · exact ⟨a, d, .inl e⟩
    · exact ⟨nodup_of_sorted this.2.1, this.2.2.2.1, .inr this.2.2.1⟩
  · cases kept <;> simp only [k, if_false, false_and, Bool.false_eq_true, if_true]
    · exact ⟨b, c, .inl fun i hi => e i (D_sub h hi)⟩
    · exact ⟨a, d, .inl e⟩
theorem seeded_facts (kept : Bool) {i : Id} (hi : i ∈ R.D) : R.seeded kept i ⊆ R.recv kept ∧ (R.seeded kept i).Nodup ∧
    (R.seeded kept i).length = R.deg kept + 1 ∧ i ∉ R.seeded kept i := by
  have b := D_nodup h; have c := D_len h; have f1 := h.f_pos
  unfold Par.seeded Par.recv Par.deg
  by_cases k : R.kind = .reshare ∧ kept = true
  · have := h.N_ok k.1
    have x := circle_spec (nodup_of_sorted this.2.1) (R.D.idxOf i) (dg := R.f') (by omega)
    simp only [k, and_self, if_true]
    exact ⟨x.1, x.2.1, x.2.2, fun y => by have := this.2.2.1 i (x.1 y); have := h.S_old i (D_sub h hi); omega⟩
  · have x := circle_spec b (R.D.idxOf i) (dg := R.f) (by omega)
    simp only [k, if_false]
    refine ⟨fun j hj => ?_, x.2.1, x.2.2, circle_omits b hi (by omega)⟩
    have y := x.1 hj; have z := D_sub h y
    cases kept <;> split <;> simp_all
end Lists

section Deal
variable {p : Nat} [FermatPrime p] (R : Par)
local notation "pt" => (placePt : Id → Zp p)
def valOf (kept : Bool) (n : Nat) : Val := if kept then .inr n else .inl n
/-- wd honest dealers, and a right inverse of their Vandermonde matrix. -/
def HW : List Id := (R.hon R.D).take R.wd
noncomputable def vinv (R : Par) (p : Nat) [FermatPrime p] (h0 : Nat) : Id → Zp p :=
  if h : ∃ u : Id → Zp p, ∀ k, k < (HW R).length → lsum (HW R) (fun i => (placePt i : Zp p) ^ k * u i) = if k = h0 then 1 else 0
  then choose h else fun _ => 0
/-- The change of the polynomial of dealer i in dealing ι. -/
noncomputable def dU (δ : Val → Zp p → Zp p) (kept : Bool) (ι : Nat) (i : Id) (x : Zp p) : Zp p :=
  if i ∈ HW R then lsum (List.range R.wd) fun h0 => vinv R p h0 i * δ (valOf kept (R.wd * ι + h0)) x else 0
noncomputable def dealD (δ : Val → Zp p → Zp p) : Amt (Zp p) := fun l i j ι =>
  if ι < 2 ^ 22 then match l with
    | .inl (false, kept) => if j ∈ R.seeded kept i then dU R δ kept ι i (pt j) else 0
    | .inl (true, kept) => if R.Sends kept i j then - dU R δ kept ι i (pt j) else 0
    | .inr _ => 0
  else 0
def Adm (δ : Val → Zp p → Zp p) : Prop := ∀ kept n,
  IsPoly (R.deg kept + 1) (δ (valOf kept n)) ∧ ∀ c ∈ R.recv kept, R.C c = true → δ (valOf kept n) (pt c) = 0
def IsDeal (l : Lab) : Prop := ∃ x, l = .inl x
variable {R} (h : R.Ok) (hp : 256 < p) {δ : Val → Zp p → Zp p} (hδ : Adm R δ)

theorem HW_mem {i : Id} (hi : i ∈ HW R) : i ∈ R.D ∧ R.C i = false := mem_hon.1 ((List.take_sublist _ _).subset hi)
theorem dealD_pad (x : Fin 34) (a b : Id) (n : Nat) : dealD R δ (.inr x) a b n = 0 := by unfold dealD; split <;> rfl
include h hp in
theorem distinct_sub {l : List Id} (hl : l.Nodup) (hs : l ⊆ R.S) : Distinct pt l :=
  placePt_distinct hp hl (.inl fun i hi => h.S_old i (hs hi))
include h hp in
theorem dU_extract (kept : Bool) (ι : Nat) {k : Nat} (hk : k < R.wd) (x : Zp p) {l : List Id} (hl : l.Nodup) (hs : HW R ⊆ l) :
    lsum l (fun i => pt i ^ k * dU R δ kept ι i x) = δ (valOf kept (R.wd * ι + k)) x := by
  have hn : (HW R).Nodup := ((D_nodup h).filter _).sublist (List.take_sublist _ _)
  have hd : Distinct pt (HW R) := distinct_sub h hp hn fun i hi => D_sub h (HW_mem hi).1
  have hl' : (HW R).length = R.wd := by
    have := hon_len h (D_nodup h) (D_sub h)
    simp only [HW, List.length_take, Par.wd]; omega
  have sp : ∀ h0 k, k < R.wd → lsum (HW R) (fun i => pt i ^ k * vinv R p h0 i) = if k = h0 then 1 else 0 := fun h0 k hk => by
    have e := vandermonde_surj hd fun k => if k = h0 then 1 else 0
    unfold vinv; rw [dif_pos e]; exact choose_spec e k (hl' ▸ hk)
  rw [lsum_subset hl hn hs fun i _ hi => by simp only [dU, hi, if_false]; grind,
    lsum_congr (g := fun i => lsum (List.range R.wd) fun h0 => pt i ^ k * vinv R p h0 i * δ (valOf kept (R.wd * ι + h0)) x),
    lsum_comm, lsum_single List.nodup_range (List.mem_range.2 hk)]
  · rw [lsum_mul_right, sp k k hk, if_pos rfl]; grind
  · intro h0 _ hne
    rw [lsum_mul_right, sp h0 k hk, if_neg (Ne.symm hne)]; grind
  · intro i hi
    simp only [dU, hi, if_true]
    rw [← lsum_mul_left]
    exact lsum_congr fun _ _ => by grind
include hδ in
theorem dU_adm (kept : Bool) (ι : Nat) (i : Id) :
    IsPoly (R.deg kept + 1) (dU R δ kept ι i) ∧ ∀ c ∈ R.recv kept, R.C c = true → dU R δ kept ι i (pt c) = 0 := by
  by_cases hi : i ∈ HW R
  · refine ⟨(IsPoly.lsum (l := List.range R.wd) (g := fun h0 x => vinv R p h0 i * δ (valOf kept (R.wd * ι + h0)) x)
      fun h0 _ => (hδ kept _).1.smul _).congr fun x => by simp only [dU, hi, if_true], fun c hc hc' => ?_⟩
    simp only [dU, hi, if_true]
    exact lsum_eq_zero fun h0 _ => by rw [(hδ kept _).2 c hc hc']; grind
  · exact ⟨(IsPoly.zero _).congr fun x => by simp only [dU, hi, if_false], fun c _ _ => by simp only [dU, hi, if_false]⟩
include h hδ in
theorem dealD_quiet : Quiet R.C (dealD R δ) := fun l a b n x => by
  unfold dealD
  by_cases hn : n < 2 ^ 22
  · by_cases hi : a ∈ HW R
    · have hc : R.C b = true := by have := (HW_mem hi).2; rcases x with x | x | x <;> first | exact x | omega | simp_all
      simp only [hn, if_true]
      split
      · split
        · exact (dU_adm hδ _ _ _).2 b ((seeded_facts h _ (HW_mem hi).1).1 ‹_›) hc
        · rfl
      · split
        · rename_i s; rw [(dU_adm hδ _ _ _).2 b s.2.1 hc]; grind
        · rfl
      · rfl
    · simp only [hn, if_true, dU, hi, if_false]; split <;> (try split) <;> grind
  · simp only [hn, if_false]
variable {st st' : Amt (Zp p)} {i : Id} (hs : Sh IsDeal i (dealD R δ) st st')
include h hp hδ hs
theorem dpoly_sh (kept : Bool) {ι : Nat} (hι : ι < 2 ^ 22) (hi : i ∈ R.D) (x : Zp p) :
    R.dpoly pt st' kept ι i x = R.dpoly pt st kept ι i x + dU R δ kept ι i x := by
  obtain ⟨s1, s2, s3, _⟩ := seeded_facts h kept hi
  have hd : Distinct pt (R.seeded kept i) := placePt_distinct hp s2 ((recv_facts h kept).2.2.imp
    (fun y j hj => y j (s1 hj)) fun y j hj => y j (s1 hj))
  unfold Par.dpoly
  rw [interp_congr (w := fun j => st (.point kept) i j ι + dU R δ kept ι i (pt j)) fun j hj => by
      rw [hs (.point kept) ⟨_, rfl⟩]; simp only [true_or, if_true, dealD, hι, Lab.point, hj],
    interp_add, interp_poly hd (dU_adm hδ kept ι i).1 (by omega)]
theorem piece_sh (kept : Bool) {cnt : Nat} (hc : ndeal cnt R.wd ≤ 2 ^ 22) (j : Id) :
    R.piece pt st' kept cnt i j = R.piece pt st kept cnt i j := by
  unfold Par.piece; split
  · rename_i s
    refine List.map_congr_left fun ι hι => ?_
    have hι : ι < 2 ^ 22 := by have := List.mem_range.1 hι; omega
    rw [dpoly_sh h hp hδ hs kept hι s.1, hs (.deal kept) ⟨_, rfl⟩]
    simp only [true_or, if_true, dealD, hι, Lab.deal, s]; grind
  · rfl
theorem share_sh (kept : Bool) (del : Id → List (Zp p)) (hi : i ∈ R.recv kept) {n : Nat} (hn : n / R.wd < 2 ^ 22) :
    R.share pt st' kept del i n = R.share pt st kept del i n + δ (valOf kept n) (pt i) := by
  have hw : 0 < R.wd := by have := D_len h; unfold Par.wd; omega
  have e := dU_extract h hp (δ := δ) kept (n / R.wd) (Nat.mod_lt n hw) (pt i) (D_nodup h) fun j hj => (HW_mem hj).1
  rw [Nat.div_add_mod] at e
  unfold Par.share
  rw [← e, ← lsum_add]
  refine lsum_congr fun j hj => ?_
  by_cases c : i = j
  · subst c; simp only [if_true, dpoly_sh h hp hδ hs kept hn hj]; grind
  · by_cases c2 : i ∈ R.seeded kept j
    · simp only [c, c2, if_true, if_false]; rw [hs (.point kept) ⟨_, rfl⟩]; simp only [or_true, if_true, dealD, hn, Lab.point, c2]; grind
    · have s : R.Sends kept j i := ⟨hj, hi, c, c2⟩
      simp only [c, c2, if_false]; rw [hs (.deal kept) ⟨_, rfl⟩]; simp only [or_true, if_true, dealD, hn, Lab.deal, s]; grind
end Deal

section Pads
variable {F : Type} [Field F]
noncomputable def padAmt (G H : List Id) (u : Id → F) : Id → Id → F :=
  if h : ∃ d : Id → Id → F, (∀ a b, ¬ (a ∈ H ∧ b ∈ H) → d a b = 0) ∧ ∀ i ∈ H, pad Fin.val G d i = u i then choose h
  else fun _ _ => 0
theorem padAmt_zero (G H : List Id) (u : Id → F) {a b : Id} (x : ¬ (a ∈ H ∧ b ∈ H)) : padAmt G H u a b = 0 := by
  unfold padAmt; split
  · rename_i e; exact (choose_spec e).1 a b x
  · rfl
theorem padAmt_spec {G H : List Id} (hG : G.Nodup) (hH : H.Nodup) (hs : H ⊆ G) {u : Id → F} (hu : lsum H u = 0) :
    ∀ i ∈ H, pad Fin.val G (padAmt G H u) i = u i := by
  have e := pad_move Fin.val hG hH hs (fun _ _ _ _ x => Fin.ext x) u hu
  unfold padAmt; rw [dif_pos e]; exact (choose_spec e).2
theorem padAt_sh {L : Lab → Prop} {i : Id} {d st st' : Amt F} (hs : Sh L i d st st') {l : Lab} (hl : L l) (G : List Id) (n : Nat) :
    padAt st' l G i n = padAt st l G i n + pad Fin.val G (fun a b => d l a b n) i := by
  unfold padAt; rw [← pad_add]; unfold pad
  exact lsum_congr fun j _ => by simp only [hs l hl, true_or, or_true, if_true]
end Pads

end E2E.PE
