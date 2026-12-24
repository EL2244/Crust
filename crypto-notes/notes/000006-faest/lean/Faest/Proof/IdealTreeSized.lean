import Faest.Proof.IdealTreeDefs
import Faest.Proof.MuPrpIdeal
/-! Sizes of a tree call. -/
namespace Faest.Ideal.Tree
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx}

namespace Sz

theorem mem_items {δ : C.Chal} {it : Nat × Nat} : it ∈ items C δ ↔ it.1 < C.nh ∧ it.2 ∈ C.level it.1 δ := by
  obtain ⟨h, a⟩ := it
  simp only [items, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h1, _, h2, e1, e2⟩ => by subst e1 e2; exact ⟨h1, h2⟩, fun h' => ⟨h, h'.1, a, h'.2, rfl, rfl⟩⟩

theorem items_nodup (δ : C.Chal) : (items C δ).Nodup :=
  nodup_flatMap_of List.nodup_range (fun h => nodup_map_of_inj (level_nodup h δ) fun _ _ e => (Prod.mk.inj e).2)
    fun a a' b h h' => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
      obtain ⟨_, -, e⟩ := List.mem_map.1 h'
      exact (Prod.mk.inj e).1.symm

theorem cases {δ : C.Chal} {h a : Nat} (hi : (h, a) ∈ items C δ) :
    (h < C.D ∧ a < C.P.L - 1 ∧ C.hidden δ a = true ∧ depth a = h) ∨ (h = C.D ∧ a < C.P.tau) ∨
      (h = C.D + 1 ∧ C.P.em = false ∧ a < C.P.tau) := by
  obtain ⟨h1, h2⟩ := mem_items.1 hi
  by_cases hh : h < C.D
  · exact .inl ⟨hh, (mem_level_lt hh).1 h2⟩
  · have := (mem_level_ge hh).1 h2
    cases em : C.P.em <;> simp [nh, em] at h1 ⊢ <;> omega

theorem mem_set {δ : C.Chal} {h a : Nat} (hi : (h, a) ∈ items C δ) {x : Nat × Nat} (hx : x ∈ C.levelSet h a) :
    (h < C.D ∧ a < C.P.L - 1 ∧ C.hidden δ a = true ∧ depth a = h ∧
      (x ∈ prgSet a (2 * C.P.lam) ∨ a = 0 ∧ x ∈ prgSet (2 ^ 31 - 1) (10 * C.P.w))) ∨
    (a < C.P.tau ∧ (h = C.D ∧ x ∈ prgSet (a + C.P.L - 1) ((if C.P.em then 2 else 4) * C.P.lam) ∨
      h = C.D + (if C.P.em then 0 else 1) ∧ x ∈ prgSet (a + 2 ^ 31) C.P.lhat)) := by
  unfold levelSet at hx
  rcases cases hi with ⟨h1, h2, h3, h4⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2, h3⟩
  · refine .inl ⟨h1, h2, h3, h4, ?_⟩
    rw [ite_eq_left h1, List.mem_append] at hx
    refine hx.imp id fun hx => ?_
    split at hx
    · exact ⟨‹_›, hx⟩
    · cases hx
  · rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)] at hx
    refine .inr ⟨h2, ?_⟩
    cases em : C.P.em <;> simp [em, Params.ncom] at hx ⊢ <;> simp [hx]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hx
    exact .inr ⟨h3, .inr ⟨by simp [h2], hx⟩⟩

theorem set_nodup (hP : ParamsOK C.P) {δ : C.Chal} {h a : Nat} (hi : (h, a) ∈ items C δ) : (C.levelSet h a).Nodup := by
  have := hP.L_lt; have := Params.L_ge hP; have := hP.tau_ge
  have := cases hi
  unfold levelSet
  repeat' split
  · exact prgSet_append_nodup (by omega) _ _
  · simpa using prgSet_nodup _ _
  · exact prgSet_nodup _ _
  · exact prgSet_append_nodup (by omega) _ _
  · exact prgSet_nodup _ _

def inner (C : Ctx) (δ : C.Chal) : List Nat := (List.range (C.P.L - 1)).filter (C.hidden δ)

theorem inner_length (hP : ParamsOK C.P) {δ : C.Chal} (h : (C.revealed δ).length ≤ C.P.Topen) :
    (inner C δ).length ≤ C.P.Topen + C.P.tau - 1 := by
  have h1 := count_hidden hP δ
  have hn : (inner C δ ++ (List.range C.P.tau).map fun i => C.P.pos i (C.idx δ i)).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_range.filter _, ?_, fun a ha b hb e => ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun ha hb hne e => hne (Params.pos_inj hP (List.mem_range.1 ha) (idx_lt δ _)
        (List.mem_range.1 hb) (idx_lt δ _) e).1) List.nodup_range
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      have := List.mem_range.1 (List.mem_filter.1 ha).1
      have := C.P.pos_ge i (C.idx δ i); omega
  have := hn.length_le_of_subset (l₂ := (List.range (2 * C.P.L - 1)).filter (C.hidden δ)) fun a ha => by
    have hh : C.hidden δ a = true := by
      rcases List.mem_append.1 ha with ha | ha
      · exact (List.mem_filter.1 ha).2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        exact (hidden_pos_iff hP δ (List.mem_range.1 hi) (idx_lt δ i)).2 rfl
    exact List.mem_filter.2 ⟨List.mem_range.2 (hidden_lt hP hh), hh⟩
  rw [List.countP_eq_length_filter] at h1
  simp only [List.length_append, List.length_map, List.length_range] at this
  omega

theorem length_flatMap_const {α β : Type} (l : List α) {f : α → List β} {n : Nat} (h : ∀ a, (f a).length = n) :
    (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, h, Nat.succ_mul]; omega

theorem pts_nodup (iv : Block) {s : List (Nat × Nat)} (h : s.Nodup) (hl : ∀ tj ∈ s, tj.1 < 2 ^ 32 ∧ tj.2 < 2 ^ 32) :
    (pts iv s).Nodup := by
  rw [pts, List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun ha hb hne e => hne ?_) h
  have := pi_ivAdd_inj iv (hl _ ha).1 (hl _ ha).2 (hl _ hb).1 (hl _ hb).2 e
  exact Prod.ext this.1 this.2

theorem ivAdd_left_inj {a b : Block} {t j : Nat} (h : ivAdd a t j = ivAdd b t j) : a = b := by
  unfold ivAdd at h
  obtain ⟨h1, h3⟩ := pi_append_inj h
  obtain ⟨h1, h2⟩ := pi_append_inj h1
  rw [BitVec.add_left_inj] at h1 h3
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases c : i < 32
  · have := congrArg (·.getLsbD i) h3; simpa [c] using this
  by_cases c' : i < 96
  · have := congrArg (·.getLsbD (i - 32)) h2
    simpa [show i - 32 < 64 by omega, show 32 + (i - 32) = i by omega] using this
  · have := congrArg (·.getLsbD (i - 96)) h1
    simpa [show i - 96 < 32 by omega, show 96 + (i - 96) = i by omega] using this

theorem all_grow (D : Draw) (δ : C.Chal) (iv uh) (l : List (Nat × Nat)) (f : Fresh C) (cs : List (Chal C.P.lam)) :
    All (fun r => (r.2.map (·.ins)).reverse = (cs.map (·.ins)).reverse ++ l.map fun it => pts iv (C.levelSet it.1 it.2))
      ((grow C δ iv uh l f).simulate (logged D) cs) := by
  induction l generalizing f cs with
  | nil => simp [grow]
  | cons it l ih =>
    simp only [grow, simulate_query, logged, bind_assoc', pure_bind']
    exact all_bind.2 (all_of_forall (fun ys => (ih _ _).mono fun r h => by simp [h]) _)

theorem atMost_grow {p : (ChalSig C.P.lam).Q → Bool} (δ : C.Chal) (iv uh) {l : List (Nat × Nat)}
    (h : ∀ it ∈ l, ∀ k, p (k, pts iv (C.levelSet it.1 it.2)) = false) (f : Fresh C) : (grow C δ iv uh l f).AtMost p 0 := by
  induction l generalizing f with
  | nil => trivial
  | cons it l ih =>
    refine atMost_query.2 ⟨by simp [h it (by simp)], fun r => ?_⟩
    simpa using ih (fun a ha => h a (by simp [ha])) _

theorem atMost_embed {S : Sig} {α : Type} (P : S.Q → Bool) (p : Prog Sig.empty α) : (p.embed : Prog S α).AtMost P 0 :=
  atMost_lift_zero (fun q => Empty.elim q) p

theorem call_tree (H : HFun C) (D : Draw) (mu δ c) : call (treeH C H) D (.tree mu δ) c = (bits 128).bind fun ivpre =>
      (eager C H (C.hash .H4 (C.zH4 ivpre mu) 128) c).bind fun r =>
      (eager C H (C.uhash r.1) r.2).bind fun u => C.fresh.bind fun f =>
      ((grow C δ r.1 u.1 (items C δ) f).simulate (logged D) []).bind fun g => .pure ((outOf C δ ivpre g.1, u.2), g.2) := by
  have e : (C.fresh : Prog (ChalSig C.P.lam) _) = (C.fresh (S := Sig.empty)).embed := (C.lift_fresh _).symm
  simp only [call, treeH, e, simulate_bind, simulate_bits, pi_simulate_embed, pi_embed_empty, bind_assoc', pure_bind',
    simulate_pure]

theorem call_ro (H : HFun C) (D : Draw) (q c) : call (treeH C H) D (.ro q) c =
    (eagerRO (enc4 C) H q c).bind fun a => .pure (a, []) := by
  simp only [call, treeH, pi_simulate_embed, pi_embed_empty]

theorem all_iv (H : HFun C) (ivpre mu) {c} (hc : Inv C H c) :
    All (fun r => Inv C H r.2 ∧ r.1 = (H (ivpre, mu)).setWidth 128) (eager C H (C.hash .H4 (C.zH4 ivpre mu) 128) c) := by
  refine (eagerRO_consistent enc4_inj _ hc).and ?_
  show All _ ((eagerRO (enc4 C) H (enc4 C (ivpre, mu)) c).bind _)
  cases h : c.lookup (enc4 C (ivpre, mu)) with
  | none => rw [eagerRO_enc enc4_inj _ h]; rfl
  | some a => rw [eagerRO_hit _ h, hc _ _ h]; rfl

theorem flat_perm {cs : List (Chal C.P.lam)} {δ : C.Chal} {iv : Block}
    (h : (cs.map (·.ins)).reverse = (items C δ).map fun it => pts iv (C.levelSet it.1 it.2)) :
    (cs.flatMap (·.ins)).Perm (pts iv (allSets C δ)) := by
  have e : pts iv (allSets C δ) = ((cs.map (·.ins)).reverse).flatten := by
    rw [h, allSets, pts, List.map_flatMap, List.flatMap_def]; rfl
  rw [e, List.flatMap_def]
  exact (List.reverse_perm _).flatten.symm

end Sz
open Sz

theorem allSets_nodup (hP : ParamsOK C.P) (δ : C.Chal) : (allSets C δ).Nodup := by
  have := hP.L_lt; have := Params.L_ge hP; have := hP.tau_ge
  rw [allSets, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun it hi => set_nodup hP hi, (items_nodup δ).imp_of_mem ?_⟩
  rintro ⟨h, a⟩ ⟨h', a'⟩ ha hb hne x hx y hy rfl
  have p1 := mem_set ha hx
  have p2 := mem_set hb hy
  simp only [mem_prgSet] at p1 p2
  have e : a = a' → depth a = depth a' := fun e => by rw [e]
  refine hne ?_
  rw [Prod.mk.injEq]
  cases em : C.P.em <;> simp only [em, ite_true, Bool.false_eq_true, ite_false] at p1 p2 <;> omega

theorem allSets_lt (hP : ParamsOK C.P) (δ : C.Chal) : ∀ tj ∈ allSets C δ, tj.1 < 2 ^ 32 ∧ tj.2 < 2 ^ 32 := by
  intro x hx
  obtain ⟨⟨h, a⟩, hi, hx⟩ := List.mem_flatMap.1 hx
  have := hP.L_lt; have := hP.lam_le; have := hP.w_lt; have := hP.lhat_lt
  have p := mem_set hi hx
  simp only [mem_prgSet, nblk] at p
  cases em : C.P.em <;> simp only [em, ite_true, Bool.false_eq_true, ite_false] at p <;> omega

theorem items_length (hP : ParamsOK C.P) {δ : C.Chal} (h : (C.revealed δ).length ≤ C.P.Topen) :
    (items C δ).length ≤ C.nu := by
  have h1 := inner_length hP h
  have := (items_nodup δ).length_le_of_subset (l₂ := (inner C δ).map (fun a => (depth a, a)) ++
      (List.range C.P.tau).map (fun a => (C.D, a)) ++
      if C.P.em then [] else (List.range C.P.tau).map fun a => (C.D + 1, a)) fun ⟨l, a⟩ hi => by
    rcases cases hi with ⟨-, h2, h3, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2, h3⟩ <;> simp [inner, *]
  unfold nu
  cases em : C.P.em <;> simp [em] at this ⊢ <;> omega

theorem allSets_length (hP : ParamsOK C.P) {δ : C.Chal} (h : (C.revealed δ).length ≤ C.P.Topen) :
    (allSets C δ).length ≤ C.bStar := by
  have h1 := Nat.mul_le_mul_right (nblk (2 * C.P.lam)) (inner_length hP h)
  have := (allSets_nodup hP δ).length_le_of_subset (l₂ := (inner C δ).flatMap (fun a => prgSet a (2 * C.P.lam)) ++
      prgSet (2 ^ 31 - 1) (10 * C.P.w) ++ (List.range C.P.tau).flatMap fun a =>
        prgSet (a + C.P.L - 1) ((if C.P.em then 2 else 4) * C.P.lam) ++ prgSet (a + 2 ^ 31) C.P.lhat) fun x hx => by
    obtain ⟨⟨l, a⟩, hi, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, inner, List.mem_filter]
    rcases mem_set hi hx with ⟨-, h2, h3, -, h4 | h4⟩ | ⟨h2, h3⟩
    · exact .inl (.inl ⟨a, ⟨h2, h3⟩, h4⟩)
    · exact .inl (.inr h4.2)
    · exact .inr ⟨a, h2, h3.imp (·.2) (·.2)⟩
  rw [List.length_append, List.length_append, length_flatMap_const _ fun _ => prgSet_length _ _, prgSet_length,
    length_flatMap_const _ fun _ => by rw [List.length_append, prgSet_length, prgSet_length], List.length_range] at this
  unfold bStar; omega

/-- The IV of a call is `H₄`'s value, and the inputs of the challenges are fixed by it. -/
theorem all_call (H : HFun C) (D : Draw) (mu δ) {c} (hc : Inv C H c) :
    All (fun r => Inv C H r.1.2 ∧ (r.2.map (·.ins)).reverse =
        (items C δ).map fun it => pts ((H (r.1.1.ivpre, mu)).setWidth 128) (C.levelSet it.1 it.2))
      (call (treeH C H) D (.tree mu δ) c) := by
  rw [call_tree]
  refine all_bind.2 (all_of_forall (fun ivpre => (all_iv H ivpre mu hc).bind fun r hr => ?_) _)
  refine (eagerRO_consistent enc4_inj _ hr.1).bind fun u hu => all_bind.2 (all_of_forall (fun f => ?_) _)
  exact (all_grow D δ _ _ _ f []).bind fun g hg => ⟨hu, by simpa [hr.2, outOf] using hg⟩

theorem sized (hP : ParamsOK C.P) (H : HFun C) :
    Sized (treeH C H) (Inv C H) C.isWideTree C.isTree C.nu C.bStar C.muBlocks where
  small q c _ _ := by
    cases q with
    | ro q => exact atMost_embed _ _
    | tree mu δ =>
      refine (atMost_bits _ 0).bind (m := 0) fun ivpre => (atMost_embed _ _).bind (m := 0) fun r =>
        (atMost_embed _ _).bind (m := 0) fun u => (atMost_fresh _).bind (m := 0) fun f =>
        (atMost_grow δ _ _ (fun it hi k => ?_) f).map _
      have h1 := pts_nodup r.1 (set_nodup hP hi) fun tj h => allSets_lt hP δ tj (List.mem_flatMap.2 ⟨it, hi, h⟩)
      have h2 : (pts r.1 (C.levelSet it.1 it.2)).length ≤ C.muBlocks := by simpa [pts] using levelSet_length it.1 it.2
      simp [h1, h2]
  all D q c hw hc := by
    cases q with
    | ro q =>
      rw [call_ro]
      have := eagerRO_consistent enc4_inj (ask (S := C.O) q) hc
      rw [simulate_ask] at this
      exact this.bind fun a ha => ⟨ha, by simp⟩
    | tree mu δ =>
      have hw : (C.revealed δ).length ≤ C.P.Topen := by simpa [isWideTree] using hw
      refine (all_call H D mu δ hc).mono fun r ⟨h1, h2⟩ => ⟨h1, ?_, ?_, ?_⟩
      · exact (flat_perm h2).nodup_iff.2 (pts_nodup _ (allSets_nodup hP δ) (allSets_lt hP δ))
      · have := congrArg List.length h2
        simp only [List.length_reverse, List.length_map] at this
        simpa [isTree, this] using items_length hP hw
      · rw [(flat_perm h2).length_eq]; simpa [pts] using allSets_length hP hw

/-- The law of `iv_pre` in a call. -/
theorem call_iv (H : HFun C) (D : Draw) (mu δ c) (g : Block → Rat) :
    (call (treeH C H) D (.tree mu δ) c).expect (fun r => g r.1.1.ivpre) = avg g := by
  simp only [call_tree, expect_bind, expect_bits, expect_pure, outOf, expect_const]

theorem spread (hP : ParamsOK C.P) {K : Nat} {H : HFun C} (hH : ¬FatK K H) (D : Draw) :
    Spread (treeH C H) D (Inv C H) C.isWideTree (K * C.bStar / 2 ^ 128) := by
  intro q c hw hc x
  have hK : (0 : Rat) ≤ K / 2 ^ 128 := by
    have := div_le_div_right' (c := 2 ^ 128) (by grind) (Rat.natCast_nonneg (a := K))
    simpa [Rat.div_def] using this
  have e (n : Nat) : (n : Rat) * (K / 2 ^ 128) = K * n / 2 ^ 128 := by grind
  cases q with
  | ro q =>
    simp only [call_ro, expect_bind, expect_pure, List.flatMap_nil, List.not_mem_nil, ind_false not_false, expect_const]
    rw [← e]; exact Rat.mul_nonneg Rat.natCast_nonneg hK
  | tree mu δ =>
    have hw : (C.revealed δ).length ≤ C.P.Topen := by simpa [isWideTree] using hw
    refine Rat.le_trans (expect_mono_on (g := fun r => (fun p => ind (∃ tj ∈ allSets C δ,
      ivAdd ((H (p, mu)).setWidth 128) tj.1 tj.2 = x)) r.1.1.ivpre) (all_call H D mu δ hc) fun r h =>
        ind_mono fun hx => List.mem_map.1 ((flat_perm h.2).mem_iff.1 hx)) ?_
    rw [call_iv H D mu δ c fun p => ind (∃ tj ∈ allSets C δ, ivAdd ((H (p, mu)).setWidth 128) tj.1 tj.2 = x)]
    refine Rat.le_trans (avg_ind_exists_le_mul (ε := K / 2 ^ 128) _ _ fun tj _ => ?_) ?_
    · by_cases h : ∃ v, ivAdd v tj.1 tj.2 = x
      · obtain ⟨v, rfl⟩ := h
        exact Rat.le_trans (avg_mono fun p => ind_mono ivAdd_left_inj) (avg_ivK hH mu v)
      · exact avg_le fun p => by rw [ind_false fun h' => h ⟨_, h'⟩]; exact hK
    · rw [← e]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (allSets_length hP hw)) hK

end Faest.Ideal.Tree
