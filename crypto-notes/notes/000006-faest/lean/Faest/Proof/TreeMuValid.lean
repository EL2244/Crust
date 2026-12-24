import Faest.Proof.TreeMuDefs
/-! The level hybrids make allowed A2 calls, and few queries. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem depth_parent {b : Nat} (h : 0 < b) : depth b = depth ((b - 1) / 2) + 1 := by
  unfold depth
  rw [Nat.log2_def (b + 1), ite_eq_left (by omega)]
  congr 2; omega

theorem depth_le_of_isAnc {a b : Nat} (h : isAnc a b = true) : depth a ≤ depth b := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    rcases (isAnc_iff a b).1 h with rfl | ⟨h1, h2⟩
    · exact Nat.le_refl _
    · have := ih _ (by omega) h2
      rw [depth_parent (b := b) (by omega)]; omega

theorem anc_eq_of_depth {a b x : Nat} (ha : isAnc a x = true) (hb : isAnc b x = true)
    (h : depth a = depth b) : a = b := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rcases (isAnc_iff a x).1 ha with e1 | ⟨h1, h2⟩ <;> rcases (isAnc_iff b x).1 hb with e2 | ⟨h3, h4⟩
    · omega
    · have := depth_le_of_isAnc h4
      have := depth_parent (b := x) (by omega)
      subst e1; omega
    · have := depth_le_of_isAnc h2
      have := depth_parent (b := x) (by omega)
      subst e2; omega
    · exact ih _ (by omega) h2 h4

theorem level_nodup (h : Nat) (δ : C.Chal) : (C.level h δ).Nodup := by
  unfold level; split
  · exact List.nodup_range.filter _
  · exact List.nodup_range

theorem mem_level_lt {h : Nat} (hh : h < C.D) {δ : C.Chal} {a : Nat} :
    a ∈ C.level h δ ↔ a < C.P.L - 1 ∧ C.hidden δ a = true ∧ depth a = h := by
  simp [level, hh]

theorem mem_level_ge {h : Nat} (hh : ¬ h < C.D) {δ : C.Chal} {a : Nat} :
    a ∈ C.level h δ ↔ a < C.P.tau := by
  simp [level, hh]

theorem level_length (h : Nat) (δ : C.Chal) : (C.level h δ).length ≤ C.P.tau := by
  by_cases hh : h < C.D
  · classical
    let g : Nat → Nat := fun i =>
      if e : ∃ a, isAnc a (C.P.pos i (C.idx δ i)) = true ∧ depth a = h then Classical.choose e else 0
    have := (level_nodup h δ).length_le_of_subset (l₂ := (List.range C.P.tau).map g) fun a ha => by
      obtain ⟨_, h2, h3⟩ := (mem_level_lt hh).1 ha
      obtain ⟨i, hi, h4⟩ := (hidden_iff δ a).1 h2
      have e : ∃ a, isAnc a (C.P.pos i (C.idx δ i)) = true ∧ depth a = h := ⟨a, h4, h3⟩
      refine List.mem_map.2 ⟨i, List.mem_range.2 hi, ?_⟩
      have hs := Classical.choose_spec e
      simp only [g, dite_eq_left e]
      exact anc_eq_of_depth hs.1 h4 (hs.2.trans h3.symm)
    simpa using this
  · simp [level, hh]

theorem mem_prgSet {t m : Nat} {x : Nat × Nat} : x ∈ prgSet t m ↔ x.1 = t ∧ x.2 < nblk m := by
  obtain ⟨a, b⟩ := x
  simp only [prgSet, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, h, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨b, h, rfl, rfl⟩

theorem prgSet_length (t m : Nat) : (prgSet t m).length = nblk m := by simp [prgSet]

theorem prgSet_nodup (t m : Nat) : (prgSet t m).Nodup :=
  nodup_map_of_inj List.nodup_range fun _ _ h => (Prod.mk.inj h).2

theorem prgSet_append_nodup {t t' : Nat} (h : t ≠ t') (m m' : Nat) :
    (prgSet t m ++ prgSet t' m').Nodup :=
  List.nodup_append.2 ⟨prgSet_nodup _ _, prgSet_nodup _ _, fun a ha b hb e => by
    rw [mem_prgSet] at ha hb; subst e; omega⟩

theorem levelSet_length (h a : Nat) : (C.levelSet h a).length ≤ C.muBlocks := by
  unfold levelSet muBlocks
  repeat' split
  all_goals simp only [List.length_append, prgSet_length, List.length_nil, nblk, Params.ncom, *, ite_true]
  all_goals omega

theorem level_new_ok (hP : ParamsOK C.P) (h : Nat) (δ : C.Chal) (mu : C.Mu) :
    C.badNew C.muBlocks (.new mu ((C.level h δ).map (C.levelSet h))) = false := by
  have h1 := hP.lam_le; have h2 := hP.w_lt; have h3 := hP.L_lt; have h4 := hP.lhat_lt
  have h5 := Params.L_ge hP; have h6 := hP.tau_ge
  have hc : C.P.ncom ≤ 3 * C.P.lam := by unfold Params.ncom; split <;> omega
  have hmem : ∀ a ∈ C.level h δ, ∀ x ∈ C.levelSet h a, x.2 < 2 ^ 32 ∧
      (if h < C.D then a < C.P.L - 1 ∧ (x.1 = a ∨ a = 0 ∧ x.1 = 2 ^ 31 - 1)
       else a < C.P.tau ∧ (x.1 = a + 2 ^ 31 ∨ x.1 = a + C.P.L - 1)) := by
    intro a ha x hx
    unfold levelSet at hx
    by_cases hh : h < C.D
    · have := ((mem_level_lt hh).1 ha).1
      simp only [hh, ite_true, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · rw [mem_prgSet, nblk] at hx; omega
      · split at hx
        · rw [mem_prgSet, nblk] at hx; omega
        · cases hx
    · have := (mem_level_ge hh).1 ha
      simp only [hh, ite_false] at hx ⊢
      repeat' split at hx
      all_goals simp only [List.mem_append, mem_prgSet, nblk] at hx
      all_goals omega
  have hnd : ∀ a ∈ C.level h δ, (C.levelSet h a).Nodup := by
    intro a ha
    unfold levelSet
    by_cases hh : h < C.D
    · simp only [hh, ite_true]
      split
      · exact prgSet_append_nodup (by omega) _ _
      · simpa using prgSet_nodup _ _
    · have := (mem_level_ge hh).1 ha
      simp only [hh, ite_false]
      repeat' split
      · exact prgSet_nodup _ _
      · exact prgSet_append_nodup (by omega) _ _
      · exact prgSet_nodup _ _
  have hfl : ((C.level h δ).map (C.levelSet h)).flatten.Nodup := by
    rw [List.Nodup, List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl; exact hnd a ha
    · rw [List.pairwise_map]
      refine (level_nodup h δ).imp_of_mem fun {a b} ha hb hab x hx y hy e => ?_
      subst e
      have p1 := (hmem a ha x hx).2
      have p2 := (hmem b hb x hy).2
      split at p1 <;> simp only [*, ite_true, ite_false] at p2 <;> omega
  simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by simpa using level_length h δ, fun l hl => ?_⟩, hfl⟩, fun x hx => ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hl; exact levelSet_length h a
  · obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    have ⟨p1, p2⟩ := hmem a ha x hx
    refine ⟨?_, p1⟩
    split at p2 <;> omega

theorem atMost_fresh {S : Sig} (p : S.Q → Bool) : (C.fresh : Prog S _).AtMost p 0 := by
  rw [← C.lift_fresh (S := Sig.empty) (S' := S) fun (e : Empty) => nomatch e]
  exact atMost_lift_zero (fun (e : Empty) => nomatch e) _

/-- The tree handler: one `new` call, one `H₄` query, at most one `H₀` query. -/
theorem muHandler_tree (p : MuQ C → Bool) (h : Nat) (mu : C.Mu) (δ : C.Chal) {a b c : Nat}
    (ha : p (.new mu ((C.level h δ).map (C.levelSet h))) = true → 1 ≤ a)
    (hb : ∀ z, p (.ro ⟨.H4, z⟩) = true → 1 ≤ b) (hc : ∀ z, p (.ro ⟨.H0, z⟩) = true → 1 ≤ c) :
    AtMost (S := C.MuSig) p (C.muHandler h (.tree mu δ)) (a + (b + c)) := by
  have hq : ∀ (q : MuQ C) n, (p q = true → 1 ≤ n) → AtMost (S := C.MuSig) p (ask (S := C.MuSig) q) n :=
    fun q n hn => (atMost_ask (S := C.MuSig) q).mono (by split <;> simp_all)
  simp only [muHandler, Bind.bind, Pure.pure]
  refine (hq _ _ ha).bind fun r => AtMost.bind ?_ fun iv => AtMost.bind (m := 0) ?_ fun uh =>
    AtMost.map (S := C.MuSig) (atMost_fresh (S := C.MuSig) p) _
  · simp only [hash, lift_bind, lift_pure]
    exact (hq _ _ (hb _)).map _
  · unfold uhash; split
    · trivial
    · simp only [hash, lift_bind, lift_pure]
      exact (hq _ _ (hc _)).map _

theorem muAdv_bounded (hP : ParamsOK C.P) {B : Prog C.TreeSig Bool} {qs} (hB : B.AtMost C.isTree qs) (h : Nat) :
    C.MuBounded (C.muAdv B h) qs C.muBlocks := by
  refine ⟨AtMost.lift (fun q => ?_) hB, atMost_lift_zero (fun q => ?_) B⟩
  · cases q with
    | ro q => exact atMost_ask (S := C.MuSig) (p := C.isNew) (.ro q)
    | tree mu δ =>
      exact muHandler_tree C.isNew h mu δ (a := 1) (b := 0) (c := 0) (by simp) (by simp [isNew])
        (by simp [isNew])
  · cases q with
    | ro q => exact atMost_ask (S := C.MuSig) (p := C.badNew C.muBlocks) (.ro q)
    | tree mu δ =>
      exact muHandler_tree (C.badNew C.muBlocks) h mu δ (a := 0) (b := 0) (c := 0)
        (by simp [level_new_ok hP]) (by simp [badNew]) (by simp [badNew])

/-- `p` selects (at least) the oracle queries with tag `t` of the tree adversary. -/
theorem muAdv_ro {B : Prog C.TreeSig Bool} (t : Tag) {p : TreeQ C → Bool}
    (hp : ∀ q : Query, q.tag = t → p (.ro q) = true) {n qs : Nat} (h₁ : B.AtMost p n)
    (h₂ : B.AtMost C.isTree qs) (h : Nat) :
    AtMost (S := C.MuSig) (isMuRO t) (C.muAdv B h) (n + qs) := by
  unfold muAdv
  induction B generalizing n qs with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i)
  | query q k ih =>
    rw [lift_query]
    rw [atMost_query] at h₁ h₂
    cases q with
    | ro q =>
      refine ((atMost_ask (S := C.MuSig) (p := isMuRO t) (.ro q)).bind
        fun r => ih r (h₁.2 r) (h₂.2 r)).mono ?_
      by_cases e : q.tag = t
      · have := h₁.1 (hp q e); simp [isMuRO, isTree, e, hp q e]; omega
      · simp only [isMuRO, isTree, e, decide_false, Bool.false_eq_true, ite_false]; split <;> omega
    | tree mu δ =>
      have := h₂.1 rfl
      refine ((muHandler_tree (isMuRO t) h mu δ (a := 0) (b := if t = .H4 then 1 else 0)
        (c := if t = .H0 then 1 else 0) (by simp [isMuRO]) (by simp +contextual [isMuRO, eq_comm])
        (by simp +contextual [isMuRO, eq_comm])).bind fun r => ih r (h₁.2 r) (h₂.2 r)).mono ?_
      have : (if t = .H4 then 1 else 0) + (if t = .H0 then 1 else 0) ≤ 1 := by cases t <;> simp
      have h3 : (if p (.tree mu δ) = true then n - 1 else n) ≤ n := by split <;> omega
      simp only [isTree, ite_true]
      omega

end Ctx
end Faest
