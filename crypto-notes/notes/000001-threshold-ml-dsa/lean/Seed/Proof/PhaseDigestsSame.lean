import Seed.Proof.PhaseDigestsTame
/-! # The translation reads the digest's table at shown inputs alone, and each hidden layer at the layers before -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs}
  {j : F} {ω ω' : Om Sd Cn Hs w} {xs ys : List (DCall w.toCore Hs)} {u : DCall w.toCore Hs} {a : St Hs w} {y : Inbox F (τ w.toCore Hs)}

theorem inId_congr {t : w.τ.Id} (e1 : h' (.run t.1) = h (.run t.1))
    (e2 : dgList h' c .part c.read t.2.2.1 = dgList h c .part c.read t.2.2.1) : inId h' c t = inId h c t := by
  simp only [inId, dgD, e1, e2]
theorem inCounted_congr {t : w.τ.Counted} (e1 : h' (.run t.1) = h (.run t.1))
    (e2 : ∀ i, ∀ v ∈ t.2 i, inId h' c v = inId h c v ∧ h' (inId h c v) = h (inId h c v)) :
    inCounted h' c t = inCounted h c t := by
  have : ∀ i, (t.2 i).map (dgId h' c) = (t.2 i).map (dgId h c) := fun i => Option.map_congr fun v e => by
    simp only [dgId, (e2 i v e).1, (e2 i v e).2]
  simp only [inCounted, e1, this]
theorem plain_congr {t : Option β → In w.toCore Hs} {rd} {v : F → Option β} (h1 : ∀ j ∉ w.base.committee, v j = none)
    (h2 : ∀ j ∈ w.base.committee, h' (t (v j)) = h (t (v j))) (h3 : h' (t none) = h (t none)) :
    dgList h' c t rd v = dgList h c t rd v := by
  rw [dgList_plain h1, dgList_plain h1]
  funext j
  by_cases hj : j ∈ w.base.committee
  · exact h2 j hj
  · rw [h1 j hj, h3]
theorem Ready.same {v o} (rd : Ready h c L v o) (ag : ∀ a ∈ L, h' a = h a) (b0 : .part none ∈ L ∧ .slice none ∈ L)
    (src : ∀ i t b, v .spread i = some (.spread t, b) → BackS h c L t) : shown h' c y o = shown h c y o := by
  have go : ∀ t : w.τ.Go, Neat h c L t.1 → inCounted h c t.1 ∈ L → inGo h' c t = inGo h c t := fun t a b => by
    simp only [inGo, a.same ag b0, ag _ b]
  obtain ⟨k1, k2⟩ := rd
  obtain ⟨l, b, ps, sl⟩ := o
  unfold shown
  congr 1
  · congr 1
    cases l
    case counted => exact congrArg singleton (Neat.same ag b0 k1)
    case go => exact congrArg singleton (go _ k1.1 k1.2)
    all_goals rfl
  · rcases b with _ | _ | _ | _ | (_ | t) | (_ | t) | _ | _ | _ | _ | _ | _
    case state =>
      obtain ⟨r, e, k, -⟩ := k2
      cases e
      simp only [ag _ k]
    case gather.some =>
      have : ∀ i, (t.1.2 i).map (dgList h' c .slice c.read') = (t.1.2 i).map (dgList h c .slice c.read') := fun i =>
        Option.map_congr fun u e => (src _ _ _ (k2.2.2 i u e).choose_spec).same ag b0.2
      have : inRead h' c t.1 = inRead h c t.1 := by simp only [inRead, k2.1.same ag b0, ag _ k2.2.1, this]
      cases l <;> exact congrArg singleton this
    case decide.some => cases l <;> exact congrArg singleton (go _ k2.1 k2.2)
    all_goals cases l <;> rfl

theorem name_mid {τ : Types} {q : Plan F τ} {m : Member F τ} {v : Inbox F τ} : nameOf q (mid q m v) = nameOf q m := by
  unfold mid
  split_ifs
  · rw [noted_catchUp.rest]; rfl
  · rfl
theorem run_hidden {x : Secrets F Bs Sd Cn EK f} {z : Oracles w.toCore} {m : Member F w.τ} {v : Inbox F w.τ} :
    .run (runOf (gO kem x z).plan (mid (gO kem x z).plan m v)) ∈ hidden h c (gO kem x z) m v 0 ∧
      .run (runOf (gO kem x z).plan m) ∈ hidden h c (gO kem x z) m v 0 := by
  have k : .run (runOf (gO kem x z).plan m) ∈ hidden h c (gO kem x z) m v 0 :=
    mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
  refine ⟨?_, k⟩
  by_cases l : m.last = some .join
  · rwa [mid, if_neg (by rw [l]; nofun)]
  · refine mem_union_left _ (mem_union_left _ (mem_insert.2 (.inl (congrArg _
      (Prod.ext (name_mid (q := (gO kem x z).plan)) ?_)))))
    exact (if_neg l).symm
theorem hidden_same {x : Secrets F Bs Sd Cn EK f} {z : Oracles w.toCore} {m : Member F w.τ} {v : Inbox F w.τ} {n : ℕ}
    (hm : Holds h c (gO kem x z).plan L J m) (hv : Fed h c L J v) (ag : ∀ a ∈ L, h' a = h a)
    (b0 : .part none ∈ L ∧ .slice none ∈ L) (lo : ∀ l < n, ∀ a ∈ hidden h c (gO kem x z) m v l, h' a = h a) :
    hidden h' c (gO kem x z) m v n = hidden h c (gO kem x z) m v n := by
  have hm' : Holds h c (gO kem x z).plan L J (mid (gO kem x z).plan m v) := by
    unfold mid
    split_ifs with l
    · exact hm.noted hv noted_catchUp (.inr l)
    · exact hm
  have sub : ∀ m, active (gO kem x z).plan m ⊆ w.base.committee := fun _ => sdiff_subset
  have low := fun (p : 0 < n) i hi l hl a e =>
    lo 0 p a (mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨l, hl, e⟩⟩))
  have rec' : 0 < n → ∀ i, ∀ t ∈ (recorded (gO kem x z).plan (mid (gO kem x z).plan m v)).2 i,
      i ∈ w.base.committee ∧ inId h' c t = inId h c t := fun p i t e => by
    obtain ⟨hi, e'⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨sub _ hi, ?_⟩
    split at e' <;> cases e'
    · rename_i d k
      have k' : BackB h c L (.deal d) := (hm'.seen _ _ _ k).2.1
      exact inId_congr (lo 0 p _ run_hidden.1) (BackL.same (congrArg Prod.fst (Body.deal.inj k')) ag b0.1)
    · exact inId_congr (lo 0 p _ run_hidden.1) (plain_congr (fun _ _ => rfl) (fun _ _ => ag _ b0.1) (ag _ b0.1))
  have c1 : 0 < n → inCounted h' c (countedOf (gO kem x z).plan m) = inCounted h c (countedOf (gO kem x z).plan m) :=
    fun p => inCounted_congr (lo 0 p _ run_hidden.2) fun i t e => by
      obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨inId_congr (lo 0 p _ run_hidden.2) ((hm.held i d e').2.1.same ag b0.1), ag _ (hm.held i d e').2.2⟩
  have c2 : 1 < n → inCounted h' c (recorded (gO kem x z).plan (mid (gO kem x z).plan m v)) =
      inCounted h c (recorded (gO kem x z).plan (mid (gO kem x z).plan m v)) := fun p =>
    inCounted_congr (lo 0 (by omega) _ run_hidden.1) fun i t e => ⟨(rec' (by omega) i t e).2, lo 1 p _
      (mem_biUnion.2 ⟨i, (rec' (by omega) i t e).1, mem_union_right _ (Option.mem_toFinset.2 (congrArg _ e))⟩)⟩
  rcases n with _ | _ | _ | _ | n
  · rfl
  · refine biUnion_congr rfl fun i hi => congrArg₂ _ (congrArg _ (Option.map_congr fun t e => ?_))
      (congrArg _ (Option.map_congr fun t e => (rec' one_pos i t e).2))
    obtain ⟨d, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨s, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    exact inId_congr (lo 0 one_pos _ run_hidden.1) (plain_congr
      (fun l hl => if_neg fun t => hl (sub _ (erase_subset _ _ t)))
      (fun l hl => low one_pos i hi l hl _ (mem_insert_of_mem (Option.mem_toFinset.2 (congrArg _ e2)))) (ag _ b0.1))
  · simp only [hidden, c1 (by omega), c2 (by omega)]
  · have e1 := lo 2 (by omega) _ (mem_insert_self _ _)
    have e2 := lo 2 (by omega) _ (mem_insert_of_mem (mem_singleton_self _))
    have e3 : ∀ t : w.τ.Read, t.1 = recorded (gO kem x z).plan (mid (gO kem x z).plan m v) →
        (∀ i, ∀ u ∈ t.2 i, dgList h' c .slice c.read' u = dgList h c .slice c.read' u) →
          inRead h' c t = inRead h c t := fun t a b => by
      simp only [inRead, a, c2 (by omega), e2, fun i => Option.map_congr (b i)]
    simp only [hidden, inGo, c1 (by omega), e1]
    rw [e3 _ rfl fun i u e => ?_]
    obtain ⟨hi, e'⟩ := Option.ite_none_right_eq_some.1 e
    cases e'
    exact plain_congr (slices_out (sub _)) (fun l hl => low (by omega) i (sub _ hi) l hl _ (mem_insert_self _ _))
      (ag _ b0.2)
  · rfl

/-- The draws with another table of digests. -/
abbrev reh (ω : Om Sd Cn Hs w) (h' : In w.toCore Hs → Hs) : Om Sd Cn Hs w := (ω.1, h', ω.2.2)
theorem clear_barred (hc : Clear ω.2.1 a.2.1 a.2.2) : Clear ω.2.1 a.2.1 (barred ω a u) :=
  ⟨hc.1, fun t b e => (mem_union.1 e).elim (hc.2 t b) fun e => (mem_filter.1 e).2 ⟨t, b, rfl⟩⟩
variable (h0 : (0 : F) ∉ w.base.committee)
include h0
section Step
variable (ht : TameAt kem c ω a) (ag : ∀ t ∈ a.2.1, h' t = ω.2.1 t)
include ht ag
omit h0 in
theorem outOf_same : outOf kem c (reh ω h') a j y = outOf kem c ω a j y := by
  simp only [outOf, upX_same ag ht.base]
theorem step_same (hc : Clear ω.2.1 a.2.1 a.2.2) : hstep kem c (reh ω h') a u = hstep kem c ω a u := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rcases u with (_ | _ | ⟨j, y⟩ | _) | _ | _ | _ | _
    case act.round =>
      exact congrArg (fun t => (gOf kem ω).step a.1 (.round j t)) (congrFun (congrFun (upX_same ag ht.base) j) y)
    all_goals rfl
  · rcases u with (_ | _ | ⟨j, y⟩ | _) | _ | _ | _ | _
    case act.round =>
      simp only [hstep, grown, outOf_same ht ag]
      rcases e : outOf kem c ω a j y with _ | ⟨m', _ | o⟩
      · simp only [Option.map_none, Option.join_none]
      · simp only [Option.map_some, Option.join_some, Option.map_none]
      obtain ⟨-, hr⟩ := out_round e
      rcases round_cases hr with ⟨-, -, k, -⟩ | ⟨k, -⟩ | ⟨n, s, b, ps, sl, mv, -, k⟩ <;> cases k
      have old : Holds ω.2.1 c (gOf kem ω).plan a.2.1 (barred ω a (.act (.round j y))) _ :=
        ((ht.mem j).mono (clear_barred hc) Subset.rfl subset_union_left ht.closed).noted'
          (y := inbox kem c ω a j y) fun s i b e => let ⟨k1, k2, k3, _⟩ := inbox_ok h0 ht e; ⟨k1, k2, k3⟩
      simp only [Option.map_some, Option.join_some, Option.getD_some]
      exact congrArg (a.2.1 ∪ ·) ((ready_move old mv).same ag ht.base fun i t b e =>
        Body.spread.inj (inbox_ok h0 ht (under_eq e)).2.2.1.1)
    all_goals rfl
  · simp only [hstep, barred]
    exact congrArg (a.2.2 ∪ ·) (filter_congr fun δ _ => not_congr (exists_congr fun t => and_congr_right fun b => by
      rw [ag t b]))
theorem unseen_same (hc : Clear ω.2.1 a.2.1 a.2.2) {n} (lo : ∀ l < n, ∀ t ∈ unseen kem c ω a l u, h' t = ω.2.1 t) :
    unseen kem c (reh ω h') a n u = unseen kem c ω a n u := by
  rcases u with (_ | _ | ⟨j, y⟩ | _) | _ | _ | _ | _
  case act.round =>
    simp only [unseen, inbox, upX_same ag ht.base]
    exact congrArg (· ∪ _) (hidden_same ((ht.mem j).mono (clear_barred (u := .act (.round j y)) hc) Subset.rfl
      subset_union_left ht.closed) (fun s i b e => let ⟨k1, k2, k3, _⟩ := inbox_ok h0 ht e; ⟨k1, k2, k3⟩) ag ht.base
      fun l p t e => lo l p t (mem_union_left _ e))
  all_goals rfl
end Step
theorem reply_same (ht : TameAt kem c ω a) (hc : Clear ω.2.1 (grown kem c ω a u) (barred ω a u))
    (ag : ∀ t ∈ grown kem c ω a u, h' t = ω.2.1 t) : hreply kem c (reh ω h') a u = hreply kem c ω a u := by
  have ag' : ∀ t ∈ a.2.1, h' t = ω.2.1 t := fun t b => ag t (le_grown b)
  rcases u with (_ | _ | ⟨j, y⟩ | _) | _ | t | _ | _ <;> try rfl
  · simp only [hreply, outOf_same ht ag']
    refine Option.map_congr fun o e => Option.map_congr fun t e' => ?_
    obtain ⟨-, k1, k2, -⟩ := (round_good h0 ht rfl rfl hc e).2 t e'
    have b0 := And.intro (le_grown (kem := kem) (c := c) (ω := ω) (u := .act (.round j y)) ht.base.1)
      (le_grown (kem := kem) (c := c) (ω := ω) (u := .act (.round j y)) ht.base.2)
    simp only [dgPost, k1.1.same ag b0 h0, k2.same ag b0 h0]
  · exact ag t (mem_insert_self _ _)
  · simp only [hreply, pick_same ag']
  · simp only [hreply, upWeigh, pick_same ag', upList_same ag']
variable (hf : Fair kem c ω xs) (ag : ∀ t ∈ (hafter kem c ω xs).2.1, h' t = ω.2.1 t)
include hf ag
theorem after_same (hy : ys <:+ xs) : hafter kem c (reh ω h') ys = hafter kem c ω ys := by
  induction ys with
  | nil => rfl
  | cons u ys ih =>
    have hy' := (List.suffix_cons u ys).trans hy
    rw [hafter_cons, hafter_cons, ih hy']
    exact step_same h0 (tame_after h0 (hf.mono hy')) (fun t b => ag t ((dict_mono hy').1 b)) (hf.mono hy')
theorem rep_same (hy : u :: ys <:+ xs) : hrep kem c (reh ω h') ys u = hrep kem c ω ys u := by
  have hy' := (List.suffix_cons u ys).trans hy
  rw [hrep, hrep, after_same h0 hf ag hy']
  exact reply_same h0 (tame_after h0 (hf.mono hy')) (hf.mono hy) fun t b => ag t ((dict_mono hy).1 b)
theorem hid_same {n} (lo : ∀ l < n, ∀ t ∈ hid kem c ω l xs, h' t = ω.2.1 t) (hy : ys <:+ xs) :
    hid kem c (reh ω h') n ys = hid kem c ω n ys := by
  induction ys with
  | nil => rfl
  | cons u ys ih =>
    have hy' := (List.suffix_cons u ys).trans hy
    rw [hid, hid, ih hy', after_same h0 hf ag hy', unseen_same h0 (tame_after h0 (hf.mono hy'))
      (fun t b => ag t ((dict_mono hy').1 b)) (hf.mono hy') fun l p t e =>
        lo l p t ((dict_mono hy).2.2 l (mem_union_right _ e))]
end Seed.Phase.Real
