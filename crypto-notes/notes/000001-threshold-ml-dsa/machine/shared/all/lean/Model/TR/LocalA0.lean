import Model.TR.Face
set_option linter.unusedSectionVars false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
attribute [local irreducible] keygen keygenShape
variable {R : Par} {i : Id}

theorem nodup_of_ltL {l : List Id} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun h => Fin.ne_of_lt h
theorem places_nodup {R : Par} (ok : R.Ok) : R.places.Nodup := by
  unfold Par.places
  by_cases k : R.kind = .reshare
  · obtain ⟨_, h2, h3, _⟩ := ok.N_ok k
    refine List.nodup_append.2 ⟨nodup_of_ltL ok.S_sorted, nodup_of_ltL h2, fun a ha b hb e => ?_⟩
    have := ok.S_old a ha; have := h3 b hb; subst e; omega
  · by_cases p : R.pk
    · exact nodup_of_ltL (ok.P_ok p).2.2.1
    · rw [ok.N_nil k p, List.append_nil]; exact nodup_of_ltL ok.S_sorted
theorem D_subL (R : Par) : R.D ⊆ R.S := by
  unfold Par.D; split
  · exact fun _ h => h
  · exact List.take_subset _ _
theorem D_placesL (R : Par) : R.D ⊆ R.places := fun _ h => List.mem_append_left _ (D_subL R h)
theorem D_nodupL (ok : R.Ok) : R.D.Nodup := by
  unfold Par.D; split
  · exact nodup_of_ltL ok.S_sorted
  · exact (nodup_of_ltL ok.S_sorted).sublist (List.take_sublist _ _)
theorem D_lenL (ok : R.Ok) : 2 * R.f + 1 ≤ R.D.length := by
  have := ok.S_len
  unfold Par.D; split
  · exact this
  · rw [List.length_take]; omega
theorem circle_subL {ι : Type} (L : List ι) (d dg : Nat) : circle L d dg ⊆ L := fun _ hx => by
  obtain ⟨t, _, e⟩ := List.mem_filterMap.1 hx
  exact List.mem_of_getElem? e
theorem seeded_specL (ok : R.Ok) (hi : i ∈ R.D) (kept : Bool) {j : Id} (hj : j ∈ R.seeded kept i) : j ∈ R.places ∧ j ≠ i := by
  unfold Par.seeded Par.deg at hj
  by_cases k : R.kind = .reshare ∧ kept = true
  · simp only [k, and_self, if_true] at hj
    have hN := circle_subL _ _ _ hj
    refine ⟨List.mem_append_right _ hN, fun e => ?_⟩
    have := (ok.N_ok k.1).2.2.1 j hN; have := ok.S_old i (D_subL R hi); subst e; omega
  · simp only [k, if_false] at hj
    refine ⟨D_placesL R (circle_subL _ _ _ hj), fun e => ?_⟩
    have := D_lenL ok; have := ok.f_pos
    exact circle_omits (D_nodupL ok) hi (by omega) (e ▸ hj)
theorem recv_subL (R : Par) (kept : Bool) : R.recv kept ⊆ R.places := fun j hj => by
  unfold Par.recv at hj
  split at hj <;> split at hj
  · exact List.mem_append_right _ hj
  · exact List.mem_append_left _ hj
  · exact List.mem_append_left _ hj
  · exact D_placesL R hj
theorem partner_of_DL (hi : i ∈ R.D) {j : Id} (hj : j ∈ R.places) (hne : j ≠ i) : j ∈ partners R i := by
  unfold partners; rw [if_pos (.inl hi)]; exact List.mem_filter.2 ⟨hj, by simpa using hne⟩
theorem partner_pkL (p : R.pk) {j : Id} (hj : j ∈ R.places) (hne : j ≠ i) : j ∈ partners R i := by
  unfold partners; rw [if_pos (.inr p)]; exact List.mem_filter.2 ⟨hj, by simpa using hne⟩
theorem partner_DL {j : Id} (hj : j ∈ R.D) (hne : j ≠ i) : j ∈ partners R i := by
  unfold partners; split
  · exact List.mem_filter.2 ⟨D_placesL R hj, by simpa using hne⟩
  · exact List.mem_filter.2 ⟨hj, by simpa using hne⟩
theorem partner_neL {j : Id} (hj : j ∈ partners R i) : j ≠ i := by
  unfold partners at hj; simpa using (List.mem_filter.1 hj).2
theorem partners_nodupL (ok : R.Ok) : (partners R i).Nodup := by
  unfold partners; split
  · exact (places_nodup ok).filter _
  · exact (D_nodupL ok).filter _
theorem point_lane (k : Bool) : Lab.point k ∈ laneLabels := by cases k <;> simp [laneLabels]
theorem deal_lane (k : Bool) : Lab.deal k ∈ laneLabels := by cases k <;> simp [laneLabels]
theorem show_pad (r : Nat) : Lab.show r ∈ padLabels :=
  List.mem_cons_of_mem _ (List.mem_map.2 ⟨r % 32, List.mem_range.2 (Nat.mod_lt _ (by decide)), by simp [Lab.show]⟩)
theorem round_pad : Lab.round ∈ padLabels := List.mem_cons_self

section Gen
variable {F : Type} [Field F] {pt : Id → F} {st st' : Lab → Id → Id → Nat → F}
  (ok : R.Ok) (h : ∀ l a b, Used R i l a b → st l a b = st' l a b)
include h
theorem lane_out {j : Id} (hj : j ∈ partners R i) {l : Lab} (hl : l ∈ laneLabels) : st l i j = st' l i j :=
  h _ _ _ (.inl ⟨j, hj, .inl ⟨hl, .inl ⟨rfl, rfl⟩⟩⟩)
theorem lane_in {j : Id} (hj : j ∈ partners R i) {l : Lab} (hl : l ∈ laneLabels) : st l j i = st' l j i :=
  h _ _ _ (.inl ⟨j, hj, .inl ⟨hl, .inr ⟨rfl, rfl⟩⟩⟩)
omit h in
theorem pad_congr {l : Lab} {G : List Id} (H : ∀ j ∈ G, j ≠ i → st l (lo i j) (hi i j) = st' l (lo i j) (hi i j)) (n : Nat) :
    padAt st l G i n = padAt st' l G i n := by
  unfold padAt pad
  refine MM.lsum_congr fun j hj => ?_
  by_cases a : i.val < j.val
  · have e := H j hj (fun e => by subst e; omega)
    simp only [lo, hi, show i < j from a, if_true] at e
    simp only [a, if_true, e]
  · by_cases b : j.val < i.val
    · have e := H j hj (fun e => by subst e; omega)
      simp only [lo, hi, show ¬ i < j from a, if_false] at e
      simp only [a, b, if_true, if_false, e]
    · simp only [a, b, if_false]
theorem padD (hi : i ∈ R.D) {l : Lab} (hl : l ∈ padLabels) (n : Nat) : padAt st l R.D i n = padAt st' l R.D i n :=
  pad_congr (fun j hj ne => h _ _ _ (.inl ⟨j, partner_of_DL hi (D_placesL R hj) ne, .inr ⟨hl, rfl, rfl⟩⟩)) n
theorem addPadD (hi : i ∈ R.D) {l : Lab} (hl : l ∈ padLabels) (v : List F) : addPad st l R.D i v = addPad st' l R.D i v := by
  unfold addPad; simp only [padD h hi hl]
theorem addPadS (hi : i ∈ R.S) (v : List F) : addPad st .late R.S i v = addPad st' .late R.S i v := by
  unfold addPad
  simp only [pad_congr (st := st) (st' := st') (l := .late) (G := R.S) (i := i)
    fun j hj ne => h _ _ _ (.inr ⟨rfl, hi, j, hj, ne, rfl, rfl⟩)]
include ok
theorem dpoly_congr (hi : i ∈ R.D) (kept : Bool) (ι : Nat) (x : F) : R.dpoly pt st kept ι i x = R.dpoly pt st' kept ι i x :=
  interp_congr (fun j hj => by
    rw [lane_out h (partner_of_DL hi (seeded_specL ok hi kept hj).1 (seeded_specL ok hi kept hj).2) (point_lane kept)]) x
theorem piece_congr (kept : Bool) (cnt : Nat) (j : Id) : R.piece pt st kept cnt i j = R.piece pt st' kept cnt i j := by
  unfold Par.piece
  split
  · rename_i s
    simp only [dpoly_congr ok h s.1, lane_out h (partner_of_DL s.1 (recv_subL R kept s.2.1) s.2.2.1) (deal_lane kept)]
  · rfl
theorem share_congr (kept : Bool) (del : Id → List F) (n : Nat) : R.share pt st kept del i n = R.share pt st' kept del i n := by
  unfold Par.share
  refine MM.lsum_congr fun d hd => ?_
  by_cases e : i = d
  · subst e; simp only [if_true, dpoly_congr ok h hd]
  · have p : d ∈ partners R i := partner_DL hd (Ne.symm e)
    simp only [e, if_false, lane_in h p (point_lane kept), lane_in h p (deal_lane kept)]
theorem part_congr (hi : i ∈ R.D) (n : Nat) : R.part pt st i n = R.part pt st' i n := by
  unfold Par.part; rw [dpoly_congr ok h hi]
end Gen

section Pk
open MM.Packed
variable {F : Type} [Field F] {pt : Id → F} {G B S : List Id}
theorem dealPoly_congrL {v v' : Id → F} (H : ∀ j ∈ G, j ≠ i → v j = v' j) : dealPoly pt G B i v = dealPoly pt G B i v' :=
  funext fun x => interp_congr (fun j hj => by
    have := List.mem_filter.1 hj
    exact H j this.1 (_root_.of_decide_eq_true this.2).2) x
theorem corrSet_neL {j : Id} (hG : j ∈ G) (h : j ∈ corrSet G B i) : j ≠ i := fun e => by
  subst e
  unfold corrSet at h
  rw [if_pos hG] at h
  split at h
  · simp at h
  · rename_i n; exact n (List.mem_of_mem_tail h)
theorem corrs_congr {dg wd cnt : Nat} {st st' : Id → Id → Nat → F} (H : ∀ j ∈ G, j ≠ i → st i j = st' i j) :
    corrs pt G dg wd cnt st i = corrs pt G dg wd cnt st' i := by
  unfold corrs List.flatMap
  refine congrArg List.flatten (List.map_congr_left fun j hj => List.map_congr_left fun ι hι => ?_)
  have ne := corrSet_neL hj (_root_.of_decide_eq_true (List.mem_filter.1 hι).2)
  unfold corr
  dsimp only
  rw [dealPoly_congrL (v := fun b => st i b ι) (v' := fun b => st' i b ι) fun b hb nb => congrFun (H b hb nb) ι, H j hj ne]
theorem pshare_congr {dg wd cnt : Nat} {st st' : Id → Id → Nat → F} (H : ∀ j ∈ G, j ≠ i → st i j = st' i j)
    (H' : ∀ j ∈ S, j ≠ i → st j i = st' j i) (got : List F) (n : Nat) :
    pshare pt S G dg wd cnt st got i n = pshare pt S G dg wd cnt st' got i n := by
  unfold pshare Packed.share
  dsimp only
  rw [dealPoly_congrL (v := fun b => st i b (n / wd)) (v' := fun b => st' i b (n / wd)) fun b hb nb => congrFun (H b hb nb) _,
    MM.lsum_congr (f := fun a => pt a ^ (n % wd) * st a i (n / wd)) (g := fun a => pt a ^ (n % wd) * st' a i (n / wd)) fun a ha => by
      have := List.mem_filter.1 ha
      show _ * st a i _ = _ * st' a i _
      rw [H' a this.1 (by simpa using this.2)]]
variable {A D : Type} {X : Sys F Id A D} {ω ω' : Streams F Id A D}
  (h1 : ∀ a, ∀ j ∈ X.G a, j ≠ i → ω.1 a i j = ω'.1 a i j) (h2 : ∀ d, ∀ j ∈ X.S, j ≠ i → ω.2 d i j = ω'.2 d i j)
include h1 in
theorem dp_congrL : X.dp ω i = X.dp ω' i := funext fun a => dealPoly_congrL (h1 a)
include h1 h2 in
theorem zp_congrL (d : D) : X.zp ω d i = X.zp ω' d i := by
  unfold Sys.zp maskPoly pk
  rw [dp_congrL h1]
  refine funext fun x => interp_congr (fun y hy => ?_) x
  rcases List.mem_append.1 hy with m | m <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
  · have := List.mem_filter.1 hj
    exact h2 d j this.1 (by simpa using this.2)
  · rfl
include h1 h2 in
theorem offs_congrL (d : D) (g : Nat) : X.offs ω d i g = X.offs ω' d i g := by
  unfold Sys.offs; rw [zp_congrL h1 h2, dp_congrL h1]
include h1 h2 in
theorem zsh_congrL (h3 : ∀ d, ∀ j ∈ X.S, j ≠ i → ω.2 d j i = ω'.2 d j i) (d : D) (h : Nat) : X.zsh ω d h i = X.zsh ω' d h i := by
  unfold Sys.zsh
  refine MM.lsum_congr fun j hj => ?_
  by_cases e : j = i
  · rw [if_pos e, if_pos e, zp_congrL h1 h2]
  · rw [if_neg e, if_neg e, h3 d j hj e]
end Pk

end E2E.TR
