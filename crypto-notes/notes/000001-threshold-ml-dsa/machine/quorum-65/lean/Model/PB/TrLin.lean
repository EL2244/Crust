import Model.PB.Alg
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB
open MM.Share (openLong fit_sound)
attribute [local instance] Semiring.natCast Ring.intCast

theorem mem_hon {R : Par} {l : List Id} {i : Id} : i ∈ R.hon l ↔ i ∈ l ∧ R.C i = false := by simp [Par.hon]
theorem hon_sub (R : Par) (l : List Id) : R.hon l ⊆ l := List.filter_sublist.subset
theorem nodup_of_lt {l : List Id} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun h e => by subst e; exact Nat.lt_irrefl _ h
theorem hon_len {R : Par} (hR : R.Ok) : R.f + 1 ≤ (R.hon R.S).length := by
  have h1 : (R.S.filter R.C).length ≤ R.cOld.length :=
    ((nodup_of_lt hR.S_sorted).sublist List.filter_sublist).length_le_of_subset fun a ha => by
      have := List.mem_filter.1 ha
      simp only [Par.cOld, Par.cor, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hR.S_old a this.1, this.2⟩
  have h2 := List.length_eq_countP_add_countP R.C (l := R.S)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h2
  have h3 : (R.S.filter fun a => decide ¬ (R.C a = true)) = R.hon R.S := by
    unfold Par.hon; congr 1; funext a; cases R.C a <;> rfl
  rw [h3] at h2
  have := hR.S_len; have := hR.S_cor; omega
theorem hon_distP {R : Par} (hR : R.Ok) : Distinct ptP (R.hon R.S) :=
  (placePt_distinct (lt_P_q (Nat.le_refl 256)).1 (nodup_of_lt hR.S_sorted) (.inl hR.S_old)).filter _
theorem hon_distQ {R : Par} (hR : R.Ok) : Distinct ptQ (R.hon R.S) :=
  (placePt_distinct (lt_P_q (Nat.le_refl 256)).2 (nodup_of_lt hR.S_sorted) (.inl hR.S_old)).filter _
theorem hon_ne {R : Par} (hR : R.Ok) : ∃ i, i ∈ R.hon R.S := by
  have := hon_len hR
  cases e : R.hon R.S with
  | nil => rw [e] at this; simp at this
  | cons a l => exact ⟨a, List.mem_cons_self⟩

theorem Sec.ext' {a b : Sec} (hp : ∀ n, a.p n = b.p n) (hq : ∀ n, a.q n = b.q n) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [Sec.mk.injEq]; exact ⟨funext hp, funext hq⟩
theorem FitS.add {f H} {o o' : Id → Sec} {a a' : Sec} (h : FitS f H o a) (h' : FitS f H o' a') :
    FitS f H (fun j => (o j).add (o' j)) (a.add a') := ⟨fun n => (h.1 n).add (h'.1 n), fun n => (h.2 n).add (h'.2 n)⟩
theorem FitS.congr {f H} {o o' : Id → Sec} {a : Sec} (h : FitS f H o a) (e : ∀ j ∈ H, o' j = o j) : FitS f H o' a :=
  ⟨fun n => (h.1 n).congr fun j hj => by rw [e j hj], fun n => (h.2 n).congr fun j hj => by rw [e j hj]⟩
theorem fit_ell {F : Type} [Field F] {pt : Id → F} (hz : ∀ c, pt c ≠ 0) {f : Nat} {C : List Id} (hC : C.length ≤ f) (H : List Id)
    (c : F) : Fit pt f H (fun j => c * ell pt C (pt j)) c :=
  ⟨fun x => c * ell pt C x, ((ell_isPoly pt C).smul c).mono (by omega), fun _ _ => rfl, by
    show c * ell pt C 0 = c; rw [ell_zero fun c _ => hz c]; grind⟩
theorem fitS_at {f : Nat} {C : List Id} (hC : C.length ≤ f) (H : List Id) (b : Sec) : FitS f H (fun j => b.at C j) b :=
  ⟨fun n => fit_ell (placePt_ne (lt_P_q (Nat.le_refl 256)).1) hC H (b.p n),
   fun n => fit_ell (placePt_ne (lt_P_q (Nat.le_refl 256)).2) hC H (b.q n)⟩
theorem fitS_nil (f : Nat) (H : List Id) : FitS f H (fun _ => Vec.nil.sec) .zero :=
  ⟨fun _ => Fit.const _ _ _ _, fun _ => Fit.const _ _ _ _⟩
theorem FitS.move {f : Nat} {G H : List Id} {o o' : Id → Sec} {a : Sec} (h : FitS f G o a)
    (e : ∀ j ∈ H, ∃ j' ∈ G, j'.val % 128 = j.val % 128 ∧ o' j = o j') : FitS f H o' a := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨g, h1, h2, h3⟩ := h.1 n
    refine ⟨g, h1, fun j hj => ?_, h3⟩
    obtain ⟨j', a, b, c⟩ := e j hj
    show (o' j).p n = g (placePt j)
    rw [c]; refine (h2 j' a).trans ?_; show g (placePt j') = _; unfold placePt; rw [b]
  · obtain ⟨g, h1, h2, h3⟩ := h.2 n
    refine ⟨g, h1, fun j hj => ?_, h3⟩
    obtain ⟨j', a, b, c⟩ := e j hj
    show (o' j).q n = g (placePt j)
    rw [c]; refine (h2 j' a).trans ?_; show g (placePt j') = _; unfold placePt; rw [b]

theorem tab_len {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem tab_getD {α : Type} {n t : Nat} (g : Nat → α) (z : α) : (tab n g).getD t z = if t < n then g t else z := by
  unfold tab
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : t < n
  · rw [List.getElem?_range h, if_pos h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h), if_neg h]; rfl
theorem ext_getD {α : Type} {l l' : List α} (z : α) (hl : l.length = l'.length)
    (h : ∀ t, t < l.length → l.getD t z = l'.getD t z) : l = l' :=
  List.ext_getElem hl fun t h1 h2 => by
    have := h t h1
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
theorem zip_getD {F : Type} [Add F] {a b : List F} (z : F) {t : Nat} (ha : t < a.length) (hb : t < b.length) :
    (List.zipWith (· + ·) a b).getD t z = a.getD t z + b.getD t z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]; rfl
theorem flat_getD {α β : Type} (c : Nat) (g : α → Nat → β) (z : β) (I : List α) {u m : Nat} {a : α} (hu : I[u]? = some a)
    (hm : m < c) : (I.flatMap fun a => tab c (g a)).getD (c * u + m) z = g a m := by
  induction I generalizing u with
  | nil => cases hu
  | cons b I ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases u with
    | zero =>
      cases hu
      rw [List.getElem?_append_left (by rw [tab_len]; omega), ← List.getD_eq_getElem?_getD, tab_getD, if_pos (by omega)]; simp
    | succ u =>
      rw [List.getElem?_append_right (by rw [tab_len, Nat.mul_succ]; omega), tab_len,
        show c * (u + 1) + m - c = c * u + m by rw [Nat.mul_succ]; omega, ← List.getD_eq_getElem?_getD]
      exact ih hu
theorem flat_len {α β : Type} (c : Nat) (g : α → Nat → β) (I : List α) : (I.flatMap fun a => tab c (g a)).length = c * I.length := by
  induction I with
  | nil => simp
  | cons b I ih => rw [List.flatMap_cons, List.length_append, ih, tab_len, List.length_cons, Nat.mul_succ]; omega
theorem map_getD {α β : Type} (g : α → β) (z : β) {L : List α} {t : Nat} (h : t < L.length) : (L.map g).getD t z = g L[t] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
section
variable {R : Par} (hR : R.Ok) {e : Id → Vec} {T : Vec}
include hR
theorem short_true (hf : ∀ t, Fit ptP R.f (R.hon R.S) (fun j => (e j).p.getD t 0) (T.p.getD t 0)) {len : Nat} {out : List FP}
    (h : ShortP R e 0 len out) : out.length = len ∧ ∀ t, t < len → out.getD t 0 = T.p.getD t 0 :=
  ⟨h.1, fun t ht => Fit.unique (hon_distP hR) (hon_len hR) ((h.2 t ht).fit (hon_sub R _)) (by simpa using hf t)⟩
theorem longP_true (hf : ∀ t, Fit ptP R.f (R.hon R.S) (fun j => (e j).p.getD t 0) (T.p.getD t 0)) {len : Nat} {out : List FP}
    (h : LongP R e len out) : out.length = len ∧ ∀ t, t < len → out.getD t 0 = T.p.getD t 0 :=
  ⟨h.1, (openLong (hon_distP hR) (hon_sub R _) (hon_len hR) (fun t _ => hf t) _).1 h.2⟩
theorem longQ_true (hf : ∀ t, Fit ptQ R.f (R.hon R.S) (fun j => (e j).q.getD t 0) (T.q.getD t 0)) {len : Nat} {out : List Fq}
    (h : LongQ R e len out) : out.length = len ∧ ∀ t, t < len → out.getD t 0 = T.q.getD t 0 :=
  ⟨h.1, (openLong (hon_distQ hR) (hon_sub R _) (hon_len hR) (fun t _ => hf t) _).1 h.2⟩
end

theorem getD_take (cs : List Common) {r m : Nat} (h : r < m) : (cs.take m).getD r .nil = cs.getD r .nil := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h, ← List.getD_eq_getElem?_getD]
theorem k_ge (R : Par) : 9 ≤ R.k := by
  unfold Par.k Par.lens
  split
  · omega
  · split
    · simp
    · simp only [List.length_map, Pg.keygenShape, List.length_cons]; omega
theorem cand_take (R : Par) (cs : List Common) : R.cand (cs.take (R.k + 6)) = R.cand cs := by
  have e : R.opened (cs.take (R.k + 6)) = R.opened cs := by
    funext j h; unfold Par.opened; rw [getD_take cs (by have := k_ge R; omega)]
  funext a; unfold Par.cand Par.candP; rw [e]
theorem wpub_take (A : Mat) (R : Par) (cs : List Common) : wpub A R (cs.take (R.k + 6)) = wpub A R cs := by
  funext a m; unfold wpub; rw [getD_take cs (by omega)]
theorem valid_take (R : Par) (cs : List Common) : R.valid (cs.take (R.k + 6)) = R.valid cs := by unfold Par.valid; rw [cand_take]
theorem kits_take (R : Par) (cs : List Common) : R.kits (cs.take (R.k + 6)) = R.kits cs := by
  funext I; unfold Par.kits; rw [valid_take]
theorem nph_take (R : Par) (cs : List Common) : R.nph (cs.take (R.k + 6)) = R.nph cs := by unfold Par.nph; rw [valid_take]
theorem T_le {R : Par} (hR : R.Ok) (c : R.kind = .batch) : R.K ≤ 32 ∧ R.T ≤ 80 := ⟨Nat.le_of_eq (hR.K_ok c).1, nKit_le⟩
theorem nonces_le {I : List Nat} (sh : Shape I) : (nonces I).length ≤ 3 := by
  have := sh.2.2.1
  simp only [nonces, List.length_map, List.length_dropLast]; omega
theorem kits_length {R : Par} {cs : List Common} {I : List Nat} (sh : Shape I) (hp : phNo I < R.nph cs) :
    (R.kits cs I).length = (nonces I).length := by
  have := nonces_le sh
  unfold Par.nph at hp
  simp only [Par.kits, List.length_take, List.length_drop]; omega
theorem mem_kits {R : Par} {cs : List Common} {I : List Nat} {t : Nat} (h : t ∈ R.kits cs I) : t < R.T ∧ (R.cand cs t).isSome := by
  have := List.mem_filter.1 (List.mem_of_mem_drop (List.mem_of_mem_take h))
  exact ⟨List.mem_range.1 this.1, this.2⟩
theorem getD_mem {α : Type} {l : List α} {u : Nat} (h : u < l.length) (z : α) : l.getD u z ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem _
theorem mem_rows {R : Par} {cs : List Common} {I : List Nat} {o : List (Sig.NP Int)} (sh : Shape I) (hp : phNo I < R.nph cs)
    (ho : o.length = 2 * (nonces I).length) {y} (hy : y ∈ withKits I (R.kits cs I) o) : y.1 ∈ nonces I ∧ y.2.1 / 2 ∈ R.kits cs I := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  have hl : z.2 < o.length := by have := (List.mem_zipIdx' (x := z.1) (i := z.2) hz).1; exact this
  refine ⟨getD_mem (by omega) 0, ?_⟩
  show (2 * (R.kits cs I).getD (z.2 / 2) 0 + z.2 % 2) / 2 ∈ _
  rw [show ∀ a : Nat, (2 * a + z.2 % 2) / 2 = a from fun a => by omega]
  exact getD_mem (by rw [kits_length sh hp]; omega) 0
theorem sides_get (ts : List Nat) (j : Nat) : (sides ts)[j]? = if j < 2 * ts.length then some (2 * ts.getD (j / 2) 0 + j % 2) else none := by
  unfold sides
  induction ts generalizing j with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons]
    match j with
    | 0 => simp
    | 1 => simp; omega
    | j + 2 =>
      have e : ([2 * t, 2 * t + 1] ++ List.flatMap (fun t => [2 * t, 2 * t + 1]) ts)[j + 2]? =
        (List.flatMap (fun t => [2 * t, 2 * t + 1]) ts)[j]? := rfl
      rw [e, ih, show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega, List.getD_cons_succ, List.length_cons]
      by_cases c : j < 2 * ts.length
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
theorem with_len (I ts : List Nat) (c : List (Sig.NP Int)) : (withKits I ts c).length = c.length := by
  unfold withKits; rw [List.length_map, List.length_zipIdx]
theorem with_sides {I ts : List Nat} {c : List (Sig.NP Int)} (b : c.length = 2 * ts.length) : (withKits I ts c).map (·.2.1) = sides ts := by
  unfold withKits
  refine List.ext_getElem? fun j => ?_
  rw [sides_get, List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
  by_cases l : j < c.length
  · rw [List.getElem?_eq_getElem l, if_pos (by omega)]; simp
  · rw [List.getElem?_eq_none (by omega), if_neg (by omega)]; rfl
theorem pairs_len {γ : Type} (o : List (γ × γ)) : (flatP o).length = 2 * o.length := by
  unfold flatP
  induction o with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
theorem nonce_lt {I : List Nat} {a : Nat} (h : a ∈ nonces I) : a < 32 := by
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 h; exact Nat.mod_lt _ (by decide)
theorem sec_add_zero (a : Sec) {b : Sec} (hp : ∀ n, b.p n = 0) (hq : ∀ n, b.q n = 0) : a.add b = a :=
  Sec.ext' (fun n => by show a.p n + b.p n = _; rw [hp]; grind) fun n => by show a.q n + b.q n = _; rw [hq]; grind
theorem priv_kg {R : Par} (c : R.kind ≠ .batch) (v : View) (i : Id) (a : Sec) : a.add (R.priv v i) = a :=
  sec_add_zero a (fun n => if_neg c) fun _ => rfl
theorem pickPts_congr (A : Mat) (μ : Y) {wt wt' : Nat → Nat → Int} (h : ∀ i j, i < 6 → j < 256 → wt i j = wt' i j) :
    pickPts A μ wt = pickPts A μ wt' := by
  have e1 : ∀ k i j, i < 6 → j < 256 → Sig.Assemble.pk A wt k i j = Sig.Assemble.pk A wt' k i j := fun k i j hi hj => by
    unfold Sig.Assemble.pk; rw [h i j hi hj]
  have e2 : Sig.Assemble.score A wt = Sig.Assemble.score A wt' := funext fun k =>
    Sig.sumTo_congr fun i hi => Sig.sumTo_congr fun j hj => by rw [e1 k i j hi hj]
  unfold pickPts best32
  rw [e2]
  exact List.map_congr_left fun k _ => by
    rw [Sig.Encode.w1Encode_congr (b := Sig.Assemble.w1Of A wt' k) fun i j hi hj => by
      unfold Sig.Assemble.w1Of; rw [e1 k i j hi hj]]

end E2E.PB.Tr
