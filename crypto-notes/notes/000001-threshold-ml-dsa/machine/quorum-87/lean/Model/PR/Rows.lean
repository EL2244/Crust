import Model.PR.Move
namespace E2E.PR
open Lean.Grind MM Fields Classical Skel
open MM.Reshare (cmb)
set_option linter.unusedSectionVars false
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' Par.step view

section
variable {F E : Type} [Field F] [Field E] (R : Par) (pt : Id → F) (X : Ext F E) (n d : Nat) (s : Id → Val → F)
  (k : Id → Nat → F) (sum : List F)
def Pass (γ : E) : Prop := ∃ vo vn,
  Fit (fun i => X.emb (pt i)) R.f (R.hon R.S) (fun i => cmb X n γ (eltAt X (fun m => s i (.inl m)) d) fun t => k i t) vo ∧
  Fit (fun i => X.emb (pt i)) R.f' (R.hon R.N) (fun j => cmb X n γ (eltAt X (fun m => s j (.inr m)) n) fun t => s j (.inr t)) vn ∧
  vo - vn = cmb X n γ (eltAt X (sum.getD · 0) n) (sum.getD · 0)
def coinOf : E := X.ofCoords fun m => interp pt (R.hon R.S) (fun j => s j (.inl m)) 0
variable {R pt X n d}
theorem fit_rows {f : Nat} {G H : List Id} (hG : Distinct pt G) (hl : f + 1 ≤ G.length) (hs : H ⊆ G) (hd : X.dim = d)
    {e : Id → List F} (h : FitAll pt f G e 0 d) {r : Id → E} (he : ∀ j ∈ H, e j = coords X (r j)) :
    Fit (fun i => X.emb (pt i)) f H r (eltAt X (valAt pt G e) 0) := by
  have := X.fit_ofCoords (pt := pt) (d := f) (S := H) (sh := fun m j => X.coord (r j) m) (v := fun m => valAt pt G e (0 + m))
    fun m hm => by
      rw [Nat.zero_add]
      exact fit_val hG hl hs h (Nat.zero_le _) (hd ▸ hm) fun j hj => by rw [he j hj, coords, tab_getD, if_pos hm]
  exact this.congr fun j _ => (X.ofCoords_coord _).symm
theorem coin_of_fit {G : List Id} (hH : Distinct pt (R.hon R.S)) (hl : R.f + 1 ≤ (R.hon R.S).length) (hd : X.dim = d)
    {e : Id → List F} (h : ∀ m, m < d → Fit pt R.f (R.hon R.S) (fun j => s j (.inl m)) (valAt pt G e m)) :
    eltAt X (valAt pt G e) 0 = coinOf R pt X s :=
  X.ofCoords_congr fun m hm => by rw [Nat.zero_add]; exact (h m (hd ▸ hm)).eq_interp hH hl
theorem Pass.congr {s' : Id → Val → F} {γ : E} (hd : X.dim = d) (h : Pass R pt X n d s k sum γ)
    (h1 : ∀ i ∈ R.hon R.S, ∀ m, d ≤ m → m < d + d → s' i (.inl m) = s i (.inl m))
    (h2 : ∀ j ∈ R.hon R.N, ∀ m, m < n + d → s' j (.inr m) = s j (.inr m)) : Pass R pt X n d s' k sum γ := by
  obtain ⟨vo, vn, a, b, c⟩ := h
  refine ⟨vo, vn, a.congr fun i hi => ?_, b.congr fun j hj => ?_, c⟩
  · rw [eltAt_congr X (v := fun m => s' i (.inl m)) (w := fun m => s i (.inl m)) d fun m hm =>
      h1 i hi (d + m) (by omega) (by omega)]
  · rw [eltAt_congr X (v := fun m => s' j (.inr m)) (w := fun m => s j (.inr m)) n fun m hm =>
      h2 j hj (n + m) (by omega), MM.Reshare.cmb_congr X n γ _ fun t ht => h2 j hj t (by omega)]
end

variable {R : Par} {ω : Om} (hR : R.Ok) (hk : R.kind = .reshare)
include hR hk

theorem pass_of {T : RunSt} (hI : Inv R ω T) {i : Id} (hi : i ∉ R.S) (hl : (T.tr i).length = 5) :
    Pass R ptP XP' 3968 16 (shP R ω T) (fun j => (Par.keyAt T j).p) ((T.tr i).getD 2 .nil).com.sum.p (coinOf R ptP XP' (shP R ω T)) ∧
    Pass R ptQ XQ' 1792 32 (shQ R ω T) (fun j => (Par.keyAt T j).q) ((T.tr i).getD 2 .nil).com.sum.q (coinOf R ptQ XQ' (shQ R ω T)) ∧
    ∀ j ∈ R.hon R.places, ((T.tr j).getD 2 .nil).com = ((T.tr i).getD 2 .nil).com := by
  obtain ⟨J, hJ⟩ := joined hI (i := i) (by omega)
  obtain ⟨tr, x, rest, e, hl4⟩ := cut (T.tr i) (n := 4) (by omega)
  have hN : i ∈ R.N := (List.mem_append.1 (hI.jn i J hJ).1).resolve_left hi
  have hh := hon_len hR hk
  have gd : ∀ (a b : List Reply) (m : Nat), m < a.length → ((a ++ b).getD m .nil).com = (a.map (·.com)).getD m .nil := by
    intro a b m hm
    simp [List.getElem?_append_left hm, hm]
  have gd0 : ∀ (a : List Reply) (m : Nat), m < a.length → (a.getD m .nil).com = (a.map (·.com)).getD m .nil :=
    fun a m hm => by simp [hm]
  have cv := coin_val hR hk hI (i := i) (by omega)
  have e3 : ((T.tr i).getD 3 .nil).com = (tr.map (·.com)).getD 3 .nil := by rw [e]; exact gd _ _ _ (by omega)
  have e2 : ((T.tr i).getD 2 .nil).com = (tr.map (·.com)).getD 2 .nil := by rw [e]; exact gd _ _ _ (by omega)
  have cP : R.coinP' ((tr.map (·.com)).getD 3 .nil) = coinOf R ptP XP' (shP R ω T) := by
    rw [← e3]; exact coin_of_fit _ ((ptsP hR hk).S.filter _) hh.1 dimP cv.1
  have cQ : R.coinQ' ((tr.map (·.com)).getD 3 .nil) = coinOf R ptQ XQ' (shQ R ω T) := by
    rw [← e3]; exact coin_of_fit _ ((ptsQ hR hk).S.filter _) hh.1 dimQ cv.2
  have pe : ∀ j ∈ R.hon R.places, ((T.tr j).getD 2 .nil).com = ((T.tr i).getD 2 .nil).com ∧ x.com.ents j =
      ⟨coords XP' (row R ptP XP' (R.viewAt ω T j).s.p (delP (T.tr j)) (Par.keyAt T j).p 3968 16 (coinOf R ptP XP' (shP R ω T)) j),
       coords XQ' (row R ptQ XQ' (R.viewAt ω T j).s.q (delQ (T.tr j)) (Par.keyAt T j).q 1792 32 (coinOf R ptQ XQ' (shQ R ω T)) j)⟩ := by
    intro j hj
    obtain ⟨J', tr', rest', a, b, c, d, _⟩ := hI.peer hJ e (hl4 ▸ lst4 hk) hN (mem_hon.1 hj).1 (mem_hon.1 hj).2
    have l' : tr'.length = 4 := by simpa [hl4] using congrArg List.length c
    refine ⟨by rw [e2, b, gd _ _ _ (by omega), c], ?_⟩
    rw [d, send4 hk l', gd0 tr' 3 (by omega), c, cP, cQ, viewAt_eq a, b, delP_append (show 0 < tr'.length by omega),
      delQ_append (show 0 < tr'.length by omega)]
    simp only [Par.keyAt, a, Option.map_some, Option.getD_some, Vec.sec]
  have ht := (hI.acc i J tr x rest hJ e).test
  unfold Par.test at ht; rw [if_pos hk] at ht
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht.2 (by simpa using hl4)
  have s1 : R.hon R.S ⊆ R.S := fun j hj => (mem_hon.1 hj).1
  have s2 : R.hon R.N ⊆ R.N := fun j hj => (mem_hon.1 hj).1
  have p2 : ∀ j ∈ R.hon R.N, j ∈ R.hon R.places ∧ j ∉ R.S := fun j hj =>
    ⟨mem_hon.2 ⟨List.mem_append_right _ (s2 hj), (mem_hon.1 hj).2⟩, fun c => hh.2.2.2.2 j c (s2 hj)⟩
  have l1 := hR.S_len
  have l2 := (hR.N_ok hk).2.2.2.1
  rw [cP, ← e2] at t5; rw [cQ, ← e2] at t6
  refine ⟨⟨_, _, fit_rows (ptsP hR hk).S (by omega) s1 dimP t1 fun j hj => ?_,
      fit_rows (ptsP hR hk).N (by omega) s2 dimP t3 fun j hj => ?_, t5⟩,
    ⟨_, _, fit_rows (ptsQ hR hk).S (by omega) s1 dimQ t2 fun j hj => ?_,
      fit_rows (ptsQ hR hk).N (by omega) s2 dimQ t4 fun j hj => ?_, t6⟩, fun j hj => (pe j hj).1⟩
  · rw [(pe j (hon_places hj)).2]; unfold row; rw [if_pos (s1 hj)]; rfl
  · rw [(pe j (p2 j hj).1).2]; unfold row; rw [if_neg (p2 j hj).2]; rfl
  · rw [(pe j (hon_places hj)).2]; unfold row; rw [if_pos (s1 hj), if_pos (s1 hj)]; rfl
  · rw [(pe j (p2 j hj).1).2]; unfold row; rw [if_neg (p2 j hj).2, if_neg (p2 j hj).2]; rfl

theorem sh_fixed {t T : RunSt} (hI : Inv R ω t) (hE : Grows t T) {i : Id} (h : 2 ≤ (t.tr i).length) (ω' : Om) {j : Id}
    (hj : j ∈ R.hon R.places) : shP R ω' T j = shP R ω' t j ∧ shQ R ω' T j = shQ R ω' t j ∧ Par.keyAt T j = Par.keyAt t j := by
  have e := join_fixed hk hI hE h j hj
  obtain ⟨r, er⟩ := hE.tr j
  have h0 := after_dealt hk hI h hj
  simp only [shP, shQ, Par.viewAt, Par.keyAt, e, er, delP_append h0, delQ_append h0, and_self]

noncomputable def mvC (R : Par) (a : EP') (b : EQ') : Om → Om :=
  tr (dlt R ptP (muC R ptP XP' 16 a) fun _ _ _ => 0) (dlt R ptQ (muC R ptQ XQ' 32 b) fun _ _ _ => 0)
omit hR hk in
theorem muC_add {F E : Type} [Field F] [Field E] (pt : Id → F) (X : Ext F E) {d : Nat} (hd : X.dim = d) (a b : E) :
    muC R pt X d (a + b) = fun k n y => muC R pt X d a k n y + muC R pt X d b k n y := by
  funext k n y
  cases k
  · simp only [muC]; split
    · rename_i c; rw [X.coord_add a b n (hd ▸ c)]; grind
    · grind
  · simp only [muC]; grind
omit hR hk in
theorem mvC_add (a a' b b') : mvC R a b (mvC R a' b' ω) = mvC R (a' + a) (b' + b) ω := by
  unfold mvC tr
  rw [muC_add ptP XP' dimP, muC_add ptQ XQ' dimQ]
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) rfl) <;> simp only [dlt_add] <;> grind

theorem send_C (a b) {u : RunSt} (hI : Inv R ω u) {i J} (hJ : u.join i = some J) (h3 : i ∈ R.S → (u.tr i).length ≠ 3) :
    R.send (view R.C (mvC R a b ω) i J) J.key i (u.tr i) = R.send (view R.C ω i J) J.key i (u.tr i) := by
  obtain ⟨h1, h2⟩ := hI.jn i J hJ
  refine send_congr hk (fun _ hi => deal_move hR hk (adm_C hR hk _) (adm_C hR hk _) _ _ (mem_hon.2 ⟨hi, h2⟩) J)
    (fun hl hi => ?_) (fun hl hi => absurd hl (h3 hi)) fun hl => ?_ <;> simp only [view_p, view_q, mvC, tr]
  · exact ⟨fun m hm => term_C hR hk (ptsP hR hk) _ _ _ dimP (by decide) a (mem_hon.2 ⟨hi, h2⟩) _ hm,
      fun m hm => term_C hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) b (mem_hon.2 ⟨hi, h2⟩) _ hm⟩
  · exact ⟨row_C hR hk (ptsP hR hk) _ _ _ dimP (by decide) a (mem_hon.2 ⟨h1, h2⟩) _ _,
      row_C hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) b (mem_hon.2 ⟨h1, h2⟩) _ _⟩

omit hR hk in
theorem coin_shift {F E : Type} [Field F] [Field E] {pt : Id → F} {X : Ext F E} {d : Nat} (hd : X.dim = d)
    (hz : ∀ c, pt c ≠ 0) (hH : Distinct pt (R.hon R.S)) (hl : R.f + 1 ≤ (R.hon R.S).length) (hc : R.cOld.length ≤ R.f)
    {s s' : Id → Val → F} {ε : E} (h : ∀ j ∈ R.hon R.S, ∀ m, m < d → s' j (.inl m) = s j (.inl m) + X.coord ε m * ell pt R.cOld (pt j)) :
    coinOf R pt X s' = coinOf R pt X s + ε := by
  unfold coinOf
  rw [← X.ofCoords_coord ε, ← X.ofCoords_add]
  refine X.ofCoords_congr fun m hm => ?_
  rw [interp_congr (fun j hj => h j hj m (hd ▸ hm)), interp_add, ← (fit_ell hz hc (X.coord ε m)).eq_interp hH hl]

theorem sh_C (a b) (u : RunSt) :
    (∀ j ∈ R.hon R.S, ∀ m, m < 2 ^ 22 → shP R (mvC R a b ω) u j (.inl m) = shP R ω u j (.inl m) +
      if m < 16 then XP'.coord a m * ell ptP R.cOld (ptP j) else 0) ∧
    (∀ j ∈ R.hon R.S, ∀ m, m < 2 ^ 22 → shQ R (mvC R a b ω) u j (.inl m) = shQ R ω u j (.inl m) +
      if m < 32 then XQ'.coord b m * ell ptQ R.cOld (ptQ j) else 0) ∧
    (∀ j ∈ R.hon R.N, ∀ m, m < 3968 + 16 → shP R (mvC R a b ω) u j (.inr m) = shP R ω u j (.inr m)) ∧
    ∀ j ∈ R.hon R.N, ∀ m, m < 1792 + 32 → shQ R (mvC R a b ω) u j (.inr m) = shQ R ω u j (.inr m) := by
  simp only [shP, shQ, Par.viewAt, view_p, view_q, mvC, tr]
  exact ⟨fun j hj m hm => old_C (n := 3968) hR hk (ptsP hR hk) _ _ _ dimP (by decide) a hj hm,
    fun j hj m hm => old_C (n := 1792) hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) b hj hm,
    fun j hj m hm => new_C hR hk (ptsP hR hk) _ _ _ dimP (by decide) a hj hm,
    fun j hj m hm => new_C hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) b hj hm⟩

end E2E.PR
