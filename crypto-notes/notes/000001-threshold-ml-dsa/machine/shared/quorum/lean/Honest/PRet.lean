import Honest.PDeal
/-! All shares lie on polynomials, whose values are the dealt and the returned ones. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout Sep)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast

/-- The places that take 0 for polynomial u. -/
def zs (G : List Id) (f u : Nat) : List Id := G.filter fun i => rank G.length (G.idxOf i) u < f
theorem zs_facts {G : List Id} (hG : G.Nodup) (f u : Nat) : (zs G f u).Nodup ∧ zs G f u ⊆ G ∧ (zs G f u).length ≤ f := by
  refine ⟨hG.filter _, List.filter_sublist.subset, ?_⟩
  have n : ((zs G f u).map fun i => rank G.length (G.idxOf i) u).Nodup := by
    refine List.Pairwise.map _ (R := fun a b => a ∈ G ∧ b ∈ G ∧ a ≠ b) (fun a b x e => x.2.2 ?_) ?_
    · have la := List.idxOf_lt_length_of_mem x.1
      have lb := List.idxOf_lt_length_of_mem x.2.1
      have e2 : G.idxOf a = G.idxOf b := by rw [← Index.pos_rank u la, ← Index.pos_rank u lb, e]
      have ea : G[G.idxOf a] = a := List.getElem_idxOf la
      have eb : G[G.idxOf b] = b := List.getElem_idxOf lb
      rw [← ea, ← eb]; simp only [e2]
    · exact List.Pairwise.imp_of_mem (fun ha hb x => ⟨(List.mem_filter.1 ha).1, (List.mem_filter.1 hb).1, x⟩) (hG.filter _)
  have := n.length_le_of_subset (l₂ := List.range f) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (of_decide_eq_true (List.mem_filter.1 hi).2)
  rwa [List.length_map, List.length_range] at this
theorem map_idx {α : Type} {l : List Nat} {u : Nat} (hu : u ∈ l) (F : Nat → α) (d : α) : (l.map F).getD (l.idxOf u) d = F u := by
  have la := List.idxOf_lt_length_of_mem hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem la, List.getElem_idxOf la]; rfl
/-- The polynomial with the values val in the first k slots and 0 at the places zs. -/
noncomputable def rp (G : List Id) (f k u : Nat) (val : Nat → FP) : FP → FP := Packed.pk ptP slP (zs G f u) k (fun _ => 0) val
section
variable {G : List Id} {κ k : Nat} (sp : Sep ptP slP G κ) (hk : k ≤ κ) (f : Nat)
include sp hk
theorem rp_poly (u : Nat) (val : Nat → FP) : IsPoly (f + k) (rp G f k u val) :=
  (Packed.pk_isPoly (zs_facts sp.party.nodup f u).1 k _ _).mono (by have := (zs_facts sp.party.nodup f u).2.2; omega)
theorem rp_slot (u : Nat) (val : Nat → FP) {g : Nat} (hg : g < k) : rp G f k u val (slP g) = val g :=
  Packed.pk_slot sp (zs_facts sp.party.nodup f u).1 (zs_facts sp.party.nodup f u).2.1 hk _ _ hg
theorem ret_back {cnt u : Nat} (hu : u < cnt) (val : Nat → Nat → FP) {j : Id} (hj : j ∈ G) :
    (returned G cnt f (back G f k cnt val j) j).getD u 0 = rp G f k u (val u) (ptP j) := by
  unfold returned
  rw [Snd.tab_getD _ _ hu]
  split
  · rename_i c
    unfold back
    exact map_idx (List.mem_filter.2 ⟨List.mem_range.2 hu, decide_eq_true c⟩) _ _
  · rename_i c
    exact (Packed.pk_party sp (zs_facts sp.party.nodup f u).1 (zs_facts sp.party.nodup f u).2.1 hk (fun _ => 0) (val u)
      (List.mem_filter.2 ⟨hj, decide_eq_true (Nat.lt_of_not_le c)⟩)).symm
end

/-- The place among the returned shares at which those of round r + 3 start. -/
def rb (R : Par) (r : Nat) : Nat := ((List.range r).map fun ρ => R.toS (ρ + 3)).sum
theorem rb_succ (R : Par) (r : Nat) : rb R (r + 1) = rb R r + R.toS (r + 3) := by simp [rb, List.range_succ]
theorem rb_vals (R : Par) : let T := R.task
    rb R 0 = 0 ∧ rb R 1 = 2 * T.R ∧ rb R 2 = rb R 1 + (3 * T.b + 356 * T.G) ∧ rb R 3 = rb R 2 + (T.b + 159 * T.G) ∧
    rb R 4 = rb R 3 + 187 * T.G ∧ rb R 5 = rb R 4 + 830 * T.G ∧ rb R 6 = rb R 5 + 66 * T.G ∧ rb R 7 = rb R 6 + 30 * T.G ∧
    rb R 8 = rb R 7 + 14 * T.G := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [rb_succ] <;> simp [Par.toS, Index.Task.cnt, Index.Task.zr, rb]
theorem rb_cover (R : Par) {n y : Nat} (h : y < rb R n) : ∃ r t, r < n ∧ t < R.toS (r + 3) ∧ y = rb R r + t := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    have e := rb_succ R n
    by_cases c : y < rb R n
    · obtain ⟨r, t, a, b⟩ := ih c; exact ⟨r, t, by omega, b⟩
    · exact ⟨n, y - rb R n, by omega, by omega, by omega⟩
theorem rb_mono (R : Par) {m : Nat} : ∀ {n}, m ≤ n → rb R m ≤ rb R n := by
  intro n h
  induction n with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ n ih =>
    by_cases c : m = n + 1
    · rw [c]; exact Nat.le_refl _
    · have := ih (by omega); have := rb_succ R n; omega
theorem rb_top (R : Par) : Packed.Lay.base R.task + rb R 8 = nS R.task := by
  have := rb_vals R
  simp only [nS, PM] at *; omega
theorem flat_get {α : Type} (F : Nat → List α) {N r t : Nat} (hr : r < N) (ht : t < (F r).length) (d : α) :
    ((List.range N).flatMap F).getD (((List.range r).flatMap F).length + t) d = (F r).getD t d := by
  obtain ⟨k, rfl⟩ : ∃ k, N = r + (k + 1) := ⟨N - r - 1, by omega⟩
  rw [List.range_add, List.flatMap_append, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, Nat.add_zero, List.getElem?_append_left ht, List.getD_eq_getElem?_getD]
theorem onS_back (R : Par) (v : View) (i : Id) (tr : List Reply) {r t : Nat} (hr : r < 8) (ht : t < R.toS (r + 3)) :
    R.onS v i tr (Packed.Lay.base R.task + rb R r + t) = (returned R.places (R.toS (r + 3)) R.f (tr.getD (r + 1) .nil).prv.gS i).getD t 0 := by
  have a := rb_succ R r
  have b := rb_top R
  have c := rb_mono R (m := r + 1) (n := 8) hr
  have e : Layout.srcN R.task (Packed.Lay.base R.task + rb R r + t) = none := by
    unfold Layout.srcN; rw [if_neg (by omega), if_pos (by omega)]
  have l : ((List.range r).flatMap fun r => returned R.places (R.toS (r + 3)) R.f (tr.getD (r + 1) .nil).prv.gS i).length = rb R r :=
    Op.flat_len _ (fun ρ => R.toS (ρ + 3)) (fun ρ => by simp [returned, tab]) r
  unfold Par.onS
  simp only [e]
  rw [show Packed.Lay.base R.task + rb R r + t - Packed.Lay.base R.task = rb R r + t by omega, ← l,
    flat_get _ hr (by simpa [returned, tab] using ht)]

variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
theorem gS_at {r : Nat} (hr : r < 8) (j : Id) : ((tr R A ω key sd j).getD (r + 1) .nil).prv.gS =
    back R.places R.f R.kap (R.toS (r + 3)) (valS R (cs R A ω key sd) (hs R A ω key sd) (r + 3)) j := by
  have h17 : r + 1 < 17 := by omega
  have e : valS R ((cs R A ω key sd).take (r + 1)) ((hs R A ω key sd).take (r + 1 + 1)) (r + 3) = valS R (cs R A ω key sd) (hs R A ω key sd) (r + 3) := by
    funext u g
    simp only [valS, opened_take R (cs R A ω key sd) (hs R A ω key sd) (r := r + 1) (n := r + 3) (by omega) (by omega)]
  rw [rep_at R A ω key sd h17]
  simp only [prv, (last_take R A ω key sd h17).1]
  rw [if_neg (fun c => c H.pk), if_neg (Nat.succ_ne_zero r), show r + 1 + 2 = r + 3 from rfl, e]
theorem gW_at {j : Id} (hj : j ∈ R.S) : ((tr R A ω key sd j).getD 4 .nil).prv.gW.p =
    back R.S R.f 1 (R.toW 6) (fun u _ => op R A ω key sd 6 (u / R.kap) (u % R.kap)) j := by
  have h17 : 4 < 17 := by omega
  rw [rep_at R A ω key sd h17]
  simp only [prv, (last_take R A ω key sd h17).1]
  rw [if_neg (fun c => c H.pk), if_neg (by omega), if_pos hj, opened_take R (cs R A ω key sd) (hs R A ω key sd) (r := 4) (n := 6) (by omega) (by omega)]
theorem atS_ret {r t : Nat} (hr : r < 8) (ht : t < R.toS (r + 3)) {j : Id} (hj : j ∈ R.places) :
    atS R ω (st R A ω key sd) j (Packed.Lay.base R.task + rb R r + t) =
      rp R.places R.f R.kap t (valS R (cs R A ω key sd) (hs R A ω key sd) (r + 3) t) (ptP j) := by
  rw [atS_eq H, onS_back R _ _ _ hr ht, gS_at H hr, ret_back (sepP H.ok H.pk) (Nat.le_refl _) _ ht _ hj]
theorem sepW : Sep ptP slP R.S 1 :=
  (sepP H.ok H.pk).mono (H.ok.S_sorted.imp fun x => Fin.ne_of_lt x) S_sub (by have := fb_eq H.ok H.pk; omega)
theorem atW_ret {t : Nat} (ht : t < R.kap * R.task.b) {j : Id} (hj : j ∈ R.S) :
    atW R ω (st R A ω key sd) j (baseW R.task + t) = rp R.S R.f 1 t (fun _ => op R A ω key sd 6 (t / R.kap) (t % R.kap)) (ptP j) := by
  have κ := (task_eq H.ok H.pk).2.2.1
  have e : Layout.srcWN R.task (baseW R.task + t) = none := by
    unfold Layout.srcWN; rw [if_neg (by omega), if_pos (by unfold nW; rw [κ]; omega)]
  have w : R.toW 6 = R.kap * R.task.b := if_pos rfl
  rw [atW_eq H]
  unfold Par.onW
  simp only [e, Nat.add_sub_cancel_left]
  rw [gW_at H hj, w, ret_back (sepW H) (Nat.le_refl _) _ ht _ hj]
theorem atS_dealt {n m : Nat} (e : Layout.srcN R.task n = some m) (hm : m < R.task.n0) {j : Id} (hj : j ∈ R.places) :
    atS R ω (st R A ω key sd) j n = d0 R ω m (ptP j) := by
  rw [atS_eq H]; unfold Par.onS; simp only [e]; exact deal_S H hj hm
theorem atW_dealt {n m : Nat} (e : Layout.srcWN R.task n = some m) (hm : m < R.task.n1) {j : Id} (hj : j ∈ R.S) :
    atW R ω (st R A ω key sd) j n = d1 R ω m (ptP j) := by
  rw [atW_eq H]; unfold Par.onW; simp only [e]; exact deal_W H hj hm
theorem secS_of {n : Nat} (hn : n < nS R.task + 12) {g : FP → FP} (p : IsPoly (R.task.fb + 1) g)
    (e : ∀ j ∈ R.places, atS R ω (st R A ω key sd) j n = g (ptP j)) {h : Nat} (hh : h < R.kap) : aS R A ω key sd n h = g (slP h) := by
  have := fb_eq H.ok H.pk
  unfold aS secS
  rw [if_pos ⟨hn, hh⟩, H.hon_eq, interp_congr e, interp_poly (sepP H.ok H.pk).party p (by omega)]
theorem secW_of {n : Nat} (hn : n < nW R.task + 12) {g : FP → FP} (p : IsPoly (R.f + 1) g)
    (e : ∀ j ∈ R.S, atW R ω (st R A ω key sd) j n = g (ptP j)) : bW R A ω key sd n = g 0 := by
  have := H.ok.S_len
  unfold bW secW
  rw [if_pos hn, H.hon_eq, interp_congr e, interp_poly (sepW H).party p (by omega)]
theorem rpS_poly (u : Nat) (val : Nat → FP) : IsPoly (R.task.fb + 1) (rp R.places R.f R.kap u val) :=
  (rp_poly (sepP H.ok H.pk) (Nat.le_refl _) R.f u val).mono (by have := fb_eq H.ok H.pk; omega)
theorem a_back {r t g : Nat} (hr : r < 8) (ht : t < R.toS (r + 3)) (hg : g < R.kap) :
    aS R A ω key sd (Packed.Lay.base R.task + rb R r + t) g = valS R (cs R A ω key sd) (hs R A ω key sd) (r + 3) t g := by
  have a := rb_succ R r
  have b := rb_top R
  have c := rb_mono R (m := r + 1) (n := 8) hr
  rw [secS_of H (by omega) (rpS_poly H _ _) (fun j hj => atS_ret H hr ht hj) hg, rp_slot (sepP H.ok H.pk) (Nat.le_refl _) _ _ _ hg]
theorem base_lt : Packed.Lay.base R.task + 12 = R.task.n0 ∧ baseW R.task + 12 = R.task.n1 := by
  have := n0_eq R.task
  have := (Layout.baseW_eq (T := R.task)).2.1
  unfold Packed.Lay.base; omega
theorem consS {n : Nat} (hn : n < nS R.task + 12) : ∃ g : FP → FP, IsPoly (R.task.fb + 1) g ∧
    (∀ j ∈ R.places, atS R ω (st R A ω key sd) j n = g (ptP j)) ∧ ∀ h, h < R.kap → aS R A ω key sd n h = g (slP h) := by
  have b := (base_lt H).1
  have k : ∃ g : FP → FP, IsPoly (R.task.fb + 1) g ∧ ∀ j ∈ R.places, atS R ω (st R A ω key sd) j n = g (ptP j) := by
    by_cases c : n < Packed.Lay.base R.task
    · exact ⟨_, (d_poly H n).1, fun j hj => atS_dealt H (if_pos c) (by omega) hj⟩
    by_cases c' : n < nS R.task
    · have t := rb_top R
      obtain ⟨r, t, h1, h2, h3⟩ := rb_cover R (n := 8) (y := n - Packed.Lay.base R.task) (by omega)
      obtain rfl : n = Packed.Lay.base R.task + rb R r + t := by omega
      exact ⟨_, rpS_poly H _ _, fun j hj => atS_ret H h1 h2 hj⟩
    · exact ⟨_, (d_poly H _).1, fun j hj => atS_dealt H ((if_neg c).trans (if_neg c')) (by omega) hj⟩
  obtain ⟨g, p, e⟩ := k
  exact ⟨g, p, e, fun h hh => secS_of H hn p e hh⟩
theorem consW {n : Nat} (hn : n < nW R.task + 12) : Fit ptP R.f R.S (fun j => atW R ω (st R A ω key sd) j n) (bW R A ω key sd n) := by
  have b := (base_lt H).2
  have k : ∃ g : FP → FP, IsPoly (R.f + 1) g ∧ ∀ j ∈ R.S, atW R ω (st R A ω key sd) j n = g (ptP j) := by
    by_cases c : n < baseW R.task
    · exact ⟨_, (d_poly H n).2.1, fun j hj => atW_dealt H (if_pos c) (by omega) hj⟩
    by_cases c' : n < nW R.task
    · obtain ⟨t, rfl⟩ : ∃ t, n = baseW R.task + t := ⟨n - baseW R.task, by omega⟩
      have κ := (task_eq H.ok H.pk).2.2.1
      exact ⟨_, rp_poly (sepW H) (Nat.le_refl _) _ _ _, fun j hj => atW_ret H (by unfold nW at c'; rw [κ] at c'; omega) hj⟩
    · exact ⟨_, (d_poly H _).2.1, fun j hj => atW_dealt H ((if_neg c).trans (if_neg c')) (by omega) hj⟩
  obtain ⟨g, p, e⟩ := k
  exact ⟨g, p, e, (secW_of H hn p e).symm⟩
theorem consQ {n : Nat} (hn : n < R.task.n2) : Fit ptQ R.f R.S (fun j => atQ R ω (st R A ω key sd) j n) (uQ R A ω key sd n) := by
  have e : ∀ j ∈ R.S, atQ R ω (st R A ω key sd) j n = d2 R ω n (ptQ j) := fun j hj => by
    rw [atQ_eq H]; exact deal_Q H hj hn
  have := H.ok.S_len
  refine ⟨_, (d_poly H n).2.2, e, ?_⟩
  unfold uQ secQ
  rw [if_pos hn, H.hon_eq, interp_congr e,
    interp_poly ((distQ H.ok H.pk).subset (H.ok.S_sorted.imp fun x => Fin.ne_of_lt x) S_sub) (d_poly H n).2.2 (by omega)]
theorem a_dealt {n g : Nat} (hn : n < Packed.Lay.base R.task) (hg : g < R.kap) : aS R A ω key sd n g = d0 R ω n (slP g) := by
  have b := (base_lt H).1
  exact secS_of H (by unfold nS; omega) (d_poly H n).1 (fun j hj => atS_dealt H (if_pos hn) (by omega) hj) hg
theorem a_root {n g : Nat} (hn : n < R.task.R) (hg : g < R.kap) : aS R A ω key sd (iρ R.task n) g = LK.lowRoot (op R A ω key sd 3 n g) ∧
    aS R A ω key sd (iρb R.task n) g = (LK.lowRoot (op R A ω key sd 3 n g))⁻¹ := by
  have w : R.toS (0 + 3) = 2 * R.task.R := if_pos rfl
  have h1 := a_back (A := A) (ω := ω) (key := key) H (r := 0) (t := n) (by omega) (by omega) hg
  have h2 := a_back (A := A) (ω := ω) (key := key) H (r := 0) (t := R.task.R + n) (by omega) (by omega) hg
  rw [(rb_vals R).1] at h1 h2
  refine ⟨h1.trans ?_, ?_⟩
  · simp only [valS, Nat.zero_add, if_true, if_pos hn]
  · rw [show iρb R.task n = Packed.Lay.base R.task + 0 + (R.task.R + n) by unfold iρb; omega, h2]
    simp only [valS, Nat.zero_add, if_true, if_neg (show ¬ R.task.R + n < R.task.R by omega), Nat.add_sub_cancel_left]
theorem a_at {r t g n m j : Nat} (hr : r < 8) (h0 : r ≠ 0) (hg : g < R.kap) (en : n = Packed.Lay.base R.task + rb R r + t)
    (em : m = r + 3) (ht : t < R.toS m) (e5 : m = 5 → R.task.b ≤ t) (ej : j = if m = 6 then R.task.b + t else t) :
    aS R A ω key sd n g = op R A ω key sd m j g := by
  subst en em ej
  rw [a_back H hr ht hg]
  unfold valS
  dsimp only
  rw [if_neg (by omega), if_neg (fun c => by have := e5 c.1; omega)]
  split <;> rfl
theorem a_ret {i g : Nat} (hi : i < PM R.task) (hg : g < R.kap) :
    aS R A ω key sd (iret R.task i) g = op R A ω key sd (Packed.Real.rm R.task i) (Packed.Real.jOf R.task i) g := by
  have s := R.task.st_vals
  have v := rb_vals R
  have z : R.task.zr 4 = 3 * R.task.b + 356 * R.task.G := rfl
  dsimp only at v
  unfold PM at hi
  have key : ∀ r t, r < 8 → r ≠ 0 → Packed.Real.rm R.task i = r + 3 → iret R.task i = Packed.Lay.base R.task + rb R r + t →
      t < R.toS (r + 3) → (r + 3 = 5 → R.task.b ≤ t) →
      R.task.R + i - R.task.st (r + 3) + (if r + 3 = 5 ∨ r + 3 = 6 then R.task.b else 0) = (if r + 3 = 6 then R.task.b + t else t) →
      aS R A ω key sd (iret R.task i) g = op R A ω key sd (Packed.Real.rm R.task i) (Packed.Real.jOf R.task i) g := fun r t a b c d e f k =>
    a_at H a b hg d c (c ▸ e) (fun x => f (c ▸ x)) (by unfold Packed.Real.jOf; rw [c]; exact k)
  have ir : iret R.task i = Packed.Lay.base R.task + 2 * R.task.R + if i < R.task.zr 4 then i else R.task.b + i := rfl
  by_cases c5 : R.task.R + i < R.task.st 5
  · exact key 1 i (by omega) (by omega) (if_pos c5) (by rw [ir, if_pos (by omega)]; omega)
      (by simp [Par.toS, Index.Task.cnt]; omega) (by omega) (by simp; omega)
  have i4 : iret R.task i = Packed.Lay.base R.task + 2 * R.task.R + (R.task.b + i) := by rw [ir, if_neg (by omega)]
  by_cases c6 : R.task.R + i < R.task.st 6
  · exact key 2 (R.task.b + (R.task.R + i - R.task.st 5)) (by omega) (by omega) ((if_neg c5).trans (if_pos c6)) (by omega)
      (by simp [Par.toS, Index.Task.cnt]; omega) (by omega) (by simp; omega)
  by_cases c7 : R.task.R + i < R.task.st 7
  · exact key 3 (R.task.R + i - R.task.st 6) (by omega) (by omega) ((if_neg c5).trans ((if_neg c6).trans (if_pos c7))) (by omega)
      (by simp [Par.toS, Index.Task.cnt]; omega) (by omega) (by simp; omega)
  by_cases c8 : R.task.R + i < R.task.st 8
  · exact key 4 (R.task.R + i - R.task.st 7) (by omega) (by omega)
      ((if_neg c5).trans ((if_neg c6).trans ((if_neg c7).trans (if_pos c8)))) (by omega)
      (by simp [Par.toS, Index.Task.cnt]; omega) (by omega) (by simp)
  by_cases c9 : R.task.R + i < R.task.st 9
  · exact key 5 (R.task.R + i - R.task.st 8) (by omega) (by omega)
      ((if_neg c5).trans ((if_neg c6).trans ((if_neg c7).trans ((if_neg c8).trans (if_pos c9))))) (by omega)
      (by simp [Par.toS, Index.Task.cnt]; omega) (by omega) (by simp)
  by_cases c10 : R.task.R + i < R.task.st 10
  · exact key 6 (R.task.R + i - R.task.st 9) (by omega) (by omega)
      ((if_neg c5).trans ((if_neg c6).trans ((if_neg c7).trans ((if_neg c8).trans ((if_neg c9).trans (if_pos c10)))))) (by omega)
      (by simp [Par.toS, Index.Task.cnt]; omega) (by omega) (by simp)
  · exact key 7 (R.task.R + i - R.task.st 10) (by omega) (by omega)
      ((if_neg c5).trans ((if_neg c6).trans ((if_neg c7).trans ((if_neg c8).trans ((if_neg c9).trans (if_neg c10)))))) (by omega)
      (by simp [Par.toS, Index.Task.cnt]; omega) (by omega) (by simp)
theorem a_retM {p g : Nat} (hp : p < R.task.b) (hg : g < R.kap) : aS R A ω key sd (iretM R.task p) g = Packed.mix 8 1
    (fun e => op R A ω key sd 5 (R.task.c * (p / R.task.c) + e % R.task.c) (e / R.task.c)) (R.task.c * g + p % R.task.c) := by
  have v := rb_vals R
  have z : R.task.zr 4 = 3 * R.task.b + 356 * R.task.G := rfl
  dsimp only at v
  rw [show iretM R.task p = Packed.Lay.base R.task + rb R 2 + p by unfold iretM; omega,
    a_back H (by omega) (by simp [Par.toS, Index.Task.cnt]; omega) hg]
  unfold valS
  dsimp only
  rw [if_neg (by omega), if_pos ⟨rfl, hp⟩]
theorem b_dealt {n : Nat} (hn : n < baseW R.task) : bW R A ω key sd n = d1 R ω n 0 := by
  have b := (base_lt H).2
  exact secW_of H (by unfold nW; omega) (d_poly H n).2.1 fun j hj => atW_dealt H (if_pos hn) (by omega) hj
theorem b_ret {p g : Nat} (hp : p < R.task.b) (hg : g < R.kap) : bW R A ω key sd (baseW R.task + R.task.κ * p + g) = op R A ω key sd 6 p g := by
  have κ := (task_eq H.ok H.pk).2.2.1
  have lt : R.kap * p + g < R.kap * R.task.b :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left R.kap (Nat.succ_le_of_lt hp))
  rw [κ, Nat.add_assoc, secW_of H (by unfold nW; rw [κ]; omega) (rp_poly (sepW H) (Nat.le_refl _) _ _ _) fun j hj => atW_ret H lt hj,
    ← slP_zero, rp_slot (sepW H) (Nat.le_refl _) _ _ _ Nat.one_pos, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hg, Nat.add_zero]
end E2E.Hon.P
