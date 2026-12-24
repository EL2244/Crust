import Sylvanite.Proof.Impl.ReduceExtDefs
import Sylvanite.Proof.Impl.ReduceExtSlot
/-! The extractor finds the committed leaves and picks those that pass the degree test. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl
open Nizk Hash
variable {q n η d B : ℕ} {ι St Msg X : Type} {ix : ι ≃ Fin n} {z : zq.Zq} {p : nizk_decs.Decs}
  {t : trie.Trie VecU} {Λ : Log _ (Ans St Msg (Leaf (ZMod q) ι η) Digest X)}

theorem digest_slice {l : List U64} {a : Digest} {x y : List Word} {o : ℕ} (hx : x.length = o)
    (e : wordsV l = x ++ (List.ofFn a ++ y)) {r : Array U64 num(digestWords)#usize}
    (h : List.ofFn (digestV r) = (wordsV (l.slice o (o + num(digestWords)))).take num(digestWords)) : digestV r = a := by
  apply List.ofFn_injective
  rw [h, List.slice, wordsV, List.map_take, List.map_drop, ← wordsV, e, List.drop_left' hx]
  simp

theorem children_spec (hp : Decs.WF q p B) (hI : IndexRep (Decs.dom p) ix t Λ) (b : Bool) (x)
    (i : Usize) (hi : i.val < 2 ^ 32) :
    extract.children p t b x i ⦃ r => r.map (fun ab => (digestV ab.1, digestV ab.2)) =
      (if b then some (digestV x) else none).bind (firstNode Λ i.val) ⦄ := by
  unfold extract.children params.HW
  have h3 : tags.N_NODE.val = 3 := by unfold tags.N_NODE; rfl
  split
  · simp only [bind_tc_ok, mul_lit (a := 2#usize) (b := num(digestWords)#usize) num(2 * digestWords)#usize (by simp)]
    step with dtag_spec hp as ⟨tg, htg⟩
    step as ⟨s, hs⟩
    step with slot_spec tg s (by simp [hs]) as ⟨k, hk⟩
    step with Trie.get_spec as ⟨o, ho⟩
    have hr := hI.node i hi (digestV x) k.val (by rw [hk, htg, h3, hs, ← wordsV_digest]; simp)
    rw [val_deref] at ho
    rw [← ho] at hr
    rw [Option.bind_some]
    generalize firstNode Λ i.val (digestV x) = y at hr
    cases hr with
    | none => simp
    | @some c ab e =>
      have lc : c.val.length = num(2 * digestWords) := by simpa using congrArg List.length e
      dsimp only
      step as ⟨s2, hs2, ls2⟩
      step with digest_at_spec s2 (by scalar_tac) as ⟨a, ha⟩
      step as ⟨s3, hs3, ls3⟩
      step with digest_at_spec s3 (by scalar_tac) as ⟨a1, ha1⟩
      rw [hs2] at ha; rw [hs3] at ha1
      rw [Option.map_some, digest_slice (x := []) (o := 0) rfl e ha,
        digest_slice (x := List.ofFn ab.1) (y := []) (a := ab.2) (o := num(digestWords)) (by simp) (by simpa using e) ha1]
  · simp

/-- The digests at heap indices below `m` are resolved, the others not yet. -/
structure Res (Λ : Log _ (Ans St Msg (Leaf (ZMod q) ι η) Digest X)) (rt : Digest) (N m : ℕ)
    (dig : List (Array U64 num(digestWords)#usize)) (hv : List Bool) : Prop where
  l1 : dig.length = N
  l2 : hv.length = N
  lo : ∀ j, 1 ≤ j → j < m → digestAt Λ rt j = if hv[j]! then some (digestV dig[j]!) else none
  hi : ∀ j, m ≤ j → hv[j]! = false

theorem digestAt_child (rt : Digest) {i : ℕ} (hi : 1 ≤ i) :
    digestAt Λ rt (2 * i) = ((digestAt Λ rt i).bind (firstNode Λ i)).map Prod.fst ∧
    digestAt Λ rt (2 * i + 1) = ((digestAt Λ rt i).bind (firstNode Λ i)).map Prod.snd := by
  constructor <;> rw [digestAt, dif_neg (by omega)]
  · simp
  · simp [show (2 * i + 1) / 2 = i by omega]

theorem resolve_spec (hp : Decs.WF q p B) (hI : IndexRep (Decs.dom p) ix t Λ) (rt) :
    extract.resolve p t rt ⦃ r =>
      Res Λ (digestV rt) (2 * 2 ^ p.logn.val) (2 * 2 ^ p.logn.val) r.dig.val r.have.val ⦄ := by
  unfold extract.resolve
  have hN := hp.logn
  have h16 : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hN
  have h1 : 1 ≤ 2 ^ p.logn.val := Nat.one_le_two_pow
  step with Merkle.shl_spec p.logn (by omega) as ⟨N, hN⟩
  rw [← hN] at h16 h1 ⊢
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec _ _ i (clone_arr _) as ⟨dig, _, hd⟩
  step with alloc.vec.from_elem_spec core.clone.CloneBool false i rfl as ⟨hv, hh, hh'⟩
  step with vmut_spec as ⟨_, b0, hb0⟩
  step with vmut_spec as ⟨_, b1, hb1⟩
  have key : ∀ dig hv, Res Λ (digestV rt) (2 * N.val) 2 dig.val hv.val →
      extract.resolve_loop p.suite p.sys p.psi p.logn p.lc p.d1 p.nopen p.nr p.eta p.ell p.grind t N
        dig hv 1#usize ⦃ a b => Res Λ (digestV rt) (2 * N.val) (2 * N.val) a.val b.val ⦄ := by
    intro dig hv h0
    unfold extract.resolve_loop
    apply loop.spec_decr_nat (fun s : _ × _ × Usize => N.val - s.2.2.val)
      (fun s => 1 ≤ s.2.2.val ∧ s.2.2.val ≤ N.val ∧
        Res Λ (digestV rt) (2 * N.val) (2 * s.2.2.val) s.1.val s.2.1.val)
    · rintro ⟨dig, hv, i⟩ ⟨i1, i2, R⟩
      dsimp only at i1 i2 R ⊢
      have l1 := R.l1; have l2 := R.l2
      unfold extract.resolve_loop.body
      split
      · step with vidx_spec as ⟨x, hx⟩
        step with vidx_spec as ⟨b, hb⟩
        step with children_spec hp hI b x i (by scalar_tac) as ⟨o, ho⟩
        rw [hb, hx, ← R.lo i i1 (by omega)] at ho
        obtain ⟨c0, c1⟩ := digestAt_child (Λ := Λ) (digestV rt) i1
        rw [← ho] at c0 c1
        rcases o with _ | ⟨a, a'⟩
        · simp only [bind_tc_ok]
          step as ⟨j, hj⟩
          refine ⟨by omega, by scalar_tac, ⟨l1, l2, fun u u1 u2 => ?_, fun u u1 => R.hi u (by omega)⟩, by scalar_tac⟩
          by_cases hu : u < 2 * i.val
          · exact R.lo u u1 hu
          · rw [R.hi u (by omega)]
            obtain rfl | rfl : u = 2 * i.val ∨ u = 2 * i.val + 1 := by omega
            exacts [c0, c1]
        · have hi' : i.val < N.val := by scalar_tac
          refine spec_bind' (p := fun r => r.1.val = (dig.val.set (2 * i.val) a).set (2 * i.val + 1) a' ∧
            r.2.val = (hv.val.set (2 * i.val) true).set (2 * i.val + 1) true) ?_ ?_
          · dsimp only
            step as ⟨k, hk⟩
            step with vmut_spec as ⟨_, f0, hf0⟩
            step as ⟨k1, hk1⟩
            step with vmut_spec as ⟨_, f1, hf1⟩
            step with vmut_spec as ⟨_, g0, hg0⟩
            step as ⟨k2, hk2⟩
            step with vmut_spec as ⟨_, g1, hg1⟩
            simp [hf0, hf1, hg0, hg1, hk, hk1, hk2]
          rintro ⟨dg, hw⟩ ⟨e1, e2⟩
          dsimp only at e1 e2
          step as ⟨j, hj⟩
          have m1 : 2 * i.val < dig.val.length := by omega
          have m2 : 2 * i.val < hv.val.length := by omega
          have m3 : 2 * i.val + 1 < (dig.val.set (2 * i.val) a).length := by simp; omega
          have m4 : 2 * i.val + 1 < (hv.val.set (2 * i.val) true).length := by simp; omega
          refine ⟨by omega, by omega, ⟨by simp [e1, l1], by simp [e2, l2], fun u u1 u2 => ?_,
            fun u u1 => ?_⟩, by omega⟩ <;>
            simp only [e1, e2, get_set' _ _ m1, get_set' _ _ m2, get_set' _ _ m3, get_set' _ _ m4]
          · by_cases hu : u < 2 * i.val
            · simp only [if_neg (by omega : ¬ u = 2 * i.val), if_neg (by omega : ¬ u = 2 * i.val + 1)]
              exact R.lo u u1 hu
            · obtain rfl | rfl : u = 2 * i.val ∨ u = 2 * i.val + 1 := by omega
              · simp [c0]
              · simp [c1]
          · rw [if_neg (by omega), if_neg (by omega)]; exact R.hi u (by omega)
      · obtain e : i.val = N.val := by scalar_tac
        simpa [e] using R
    · exact ⟨by simp, by simpa using h1, by simpa using h0⟩
  have m1 : 1 < dig.val.length := by scalar_tac
  have m2 : 1 < hv.val.length := by scalar_tac
  step with key as ⟨a, b, hab⟩
  · refine ⟨by simp [hb0]; scalar_tac, by simp [hb1]; scalar_tac, fun u u1 u2 => ?_, fun u u1 => ?_⟩
    · obtain rfl : u = 1 := by omega
      rw [digestAt]; simp [hb0, hb1, m1, m2]
    · rw [hb1, get_set' _ _ m2, if_neg (by omega), hh]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  · exact hab

variable [Fact q.Prime] [Fintype ι] {Γ : Fin η → ι → ZMod q} {Cm : Polys (ZMod q) η d}

theorem good_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (hn : p.nr.val = n) (hη : p.eta.val = η)
    (hd : p.d1.val = d + 1) (hI : IndexRep (Decs.dom p) ix t Λ) {gm cm : Slice VecU}
    (hg : IsMat q η n gm.val (ext2 fun j i => Γ j (ix.symm i))) (hc : IsMat q η (d + 1) cm.val (ext2 Cm))
    {rt} {r : extract.Resolved}
    (R : Res Λ rt (2 * 2 ^ p.logn.val) (2 * 2 ^ p.logn.val) r.dig.val r.have.val) (x : Usize)
    (hx : x.val < 2 ^ p.logn.val) :
    extract.good z p t r gm cm x ⦃ o =>
      (o.isSome ↔ ∃ v, committedFirst Λ p.logn.val rt x.val =
        some (fillLeaf Γ Cm (nttPoint p.logn.val (p.psi.val : ZMod q) x.val) v)) ∧
      ∀ c ∈ o, IsVec q n c.val (ext0 fun i => rowVal (committedFirst Λ p.logn.val rt) (ix.symm i) x.val) ⦄ := by
  unfold extract.good
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have hN := hp.logn
  have hd1 : p.d1.val ≤ 2 ^ 14 := hp.d1.2.trans (Nat.pow_le_pow_right (by omega) (by have := hp.lc; omega))
  have h16 : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hN
  have h2 : tags.N_LEAF.val = 2 := by unfold tags.N_LEAF; rfl
  have l1 := R.l1; have l2 := R.l2
  step with Merkle.shl_spec p.logn (by omega) as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with vidx_spec as ⟨b, hb⟩
  have hD := R.lo i1.val (by omega) (by omega)
  simp only [rowVal, committedFirst]
  rw [← hi, ← hi1, hD, ← hb]
  cases b
  · simp
  · simp only [if_true]
    step with dtag_spec hp as ⟨tg, htg⟩
    step with vidx_spec as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step with slot_spec tg s (by simp [hs]) as ⟨k, hk⟩
    step with Trie.get_spec as ⟨o, ho⟩
    have hr := hI.leaf i1 (by omega) (digestV a) k.val (by rw [hk, htg, h2, hs, ← wordsV_digest]; simp)
    rw [val_deref] at ho
    rw [← ho] at hr
    rw [Option.bind_some, ← ha]
    generalize firstLeaf Λ i1.val (digestV a) = y at hr
    cases hr with
    | none => simp
    | @some c l e =>
      have lc := e.len
      dsimp only
      step as ⟨col, hcol, lcol⟩
      have e1 : IsVec q n col.val (ext0 fun i => l.1 (ix.symm i)) := by
        rw [hcol, hn]
        exact (e.slice (lo := 0) (hi := n) (by omega)).congr fun i hi => by
          simp only [zero_add, leafF]; exact if_pos (by omega)
      step with point_powers_spec h hp as ⟨pw, hw⟩
      step with dots_spec h _ p.eta pw.deref hc ((val_deref _).symm ▸ hw) (by omega) (by omega) (by omega) as ⟨v, hv⟩
      step with dots_spec h _ p.eta col hg e1 (by omega) le_rfl (by omega) as ⟨v1, hv1⟩
      step with nvsub_spec h _ _ ((val_deref _).symm ▸ hv) ((val_deref _).symm ▸ hv1) as ⟨m, hm⟩
      step as ⟨i4, hi4⟩
      step as ⟨s6, hs6, ls6⟩
      have e2 : IsVec q p.eta.val s6.val (ext0 l.2) := by
        rw [hs6, hi4, hn, hη]
        exact ((e.slice (lo := n) (hi := n + η) le_rfl).congr fun i hi => by
          simp only [leafF]; rw [if_neg (by omega), Nat.add_sub_cancel_left]).cast (by omega)
      step with same_spec m.deref s6 ((val_deref _).symm ▸ hm) e2 as ⟨b1, hb1⟩
      have key : b1 = true ↔ ∃ v, some l =
          some (fillLeaf Γ Cm (nttPoint p.logn.val (p.psi.val : ZMod q) x.val) v) := by
        have ev : ∀ j : Fin η, (∑ c ∈ Finset.range (d + 1), ext2 Cm j c *
              nttPoint p.logn.val (p.psi.val : ZMod q) x.val ^ c) -
            ∑ c ∈ Finset.range n, ext2 (fun j i => Γ j (ix.symm i)) j c * ext0 (fun i => l.1 (ix.symm i)) c =
            (fillLeaf Γ Cm (nttPoint p.logn.val (p.psi.val : ZMod q) x.val) l.1).2 j := fun j => by
          rw [fillLeaf]
          dsimp only
          congr 1
          · rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Finset.sum_range]
            exact Finset.sum_congr rfl fun c _ => by rw [ext2_fin _ j.2 c.2, Polynomial.eval_monomial]
          · rw [Finset.sum_range, ← ix.symm.sum_comp]
            exact Finset.sum_congr rfl fun c _ => by rw [ext2_fin _ j.2 c.2, ext0_fin _ c.2]
        rw [hb1, hη]
        constructor
        · intro hh
          refine ⟨l.1, congrArg some (Prod.ext rfl (funext fun j => ?_))⟩
          rw [← ev, hh j j.2, ext0_fin _ j.2]
        · rintro ⟨v, hv⟩ j hj
          obtain rfl := Option.some.inj hv
          rw [ext0_fin _ hj]; exact ev ⟨j, hj⟩
      split
      · step with to_vec_u64 as ⟨w, hw⟩
        exact ⟨by simpa [‹b1 = true›] using key, fun c hc => by cases hc; rw [hw]; exact e1⟩
      · rename_i hb1'
        simpa [hb1'] using key

theorem sort_filter_range (N : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    ((Finset.range N).filter g).sort (· ≤ ·) = (List.range N).filter fun i => decide (g i) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    ((List.pairwise_le_range).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_range.filter _)).2 fun a => ?_
  simp

theorem ext_gather_spec : GatherSpec := by
  intro q n η d B _ ι St Msg X _ ix z p t Λ rt gm cm Γ Cm h hp hn hη hd hI hg hc pt g S
  step with resolve_spec hp hI as ⟨r, R⟩
  have hN := hp.logn
  have hd1 : p.d1.val ≤ 2 ^ 14 := hp.d1.2.trans (Nat.pow_le_pow_right (by omega) (by have := hp.lc; omega))
  have h16 : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hN
  obtain ⟨ok, hok, hS⟩ : ∃ ok : ℕ → Bool, (∀ i, ok i ↔ ∃ v, g i = some (fillLeaf Γ Cm (pt i) v)) ∧
      S = ((List.range (2 ^ p.logn.val)).filter ok).take (d + 1) := by
    classical
    refine ⟨fun i => decide (∃ v, g i = some (fillLeaf Γ Cm (pt i) v)), fun i => by simp, ?_⟩
    rw [← sort_filter_range]; unfold S picked goodSet; congr
  let T := fun x => (List.range x).filter ok
  unfold extract.gather extract.gather_loop
  apply loop.spec_decr_nat (fun s : _ × _ × Usize => 2 ^ p.logn.val - s.2.2.val)
    (fun s => s.2.2.val ≤ 2 ^ p.logn.val ∧ (T s.2.2.val).length ≤ d + 1 ∧
      IsVec q (T s.2.2.val).length s.1.val (fun j => pt ((T s.2.2.val).getD j 0)) ∧
      IsMat q (T s.2.2.val).length n s.2.1.val
        fun j => ext0 fun i => rowVal g (ix.symm i) ((T s.2.2.val).getD j 0))
  · rintro ⟨xs, cols, x⟩ ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4 ⊢
    have l3 := i3.len; have l4 := i4.len
    unfold extract.gather_loop.body
    step with Merkle.shl_spec p.logn (by omega) as ⟨N, hN⟩
    split
    · split
      · step with good_spec h hp hn hη hd hI hg hc R x (by scalar_tac) as ⟨o, ho1, ho2⟩
        rw [← hok] at ho1
        rcases o with _ | c
        · simp only [bind_tc_ok]
          step as ⟨y, hy⟩
          have e : T y.val = T x.val := by
            simp only [T, hy, List.range_succ, List.filter_append]; simpa using ho1
          rw [e]
          exact ⟨by scalar_tac, i2, i3, i4, by scalar_tac⟩
        · simp only [bind_assoc]
          step with point_powers_spec h hp as ⟨pw, hw⟩
          have lw := hw.len
          step with vidx_spec as ⟨a, ha⟩
          step as ⟨xs2, hxs⟩
          step as ⟨cols2, hcols⟩
          step as ⟨y, hy⟩
          have e : T y.val = T x.val ++ [x.val] := by
            simp only [T, hy, List.range_succ, List.filter_append]; simpa using ho1
          have e1 : ∀ j < (T x.val).length, (T x.val).getD j 0 = (T x.val ++ [x.val]).getD j 0 :=
            fun j hj => (List.getD_append _ _ _ _ hj).symm
          have e2 : (T x.val ++ [x.val]).getD (T x.val).length 0 = x.val := by simp
          obtain ⟨a1, a2⟩ := hw.get (i := 1) (by simp)
          rw [e, hxs, hcols, List.length_append]
          refine ⟨by scalar_tac, by scalar_tac, (i3.congr fun j hj => by rw [e1 j hj]).push
            (by simpa [ha] using a1) ?_, (i4.congr fun j hj _ _ => by rw [e1 j hj]).push ?_, by scalar_tac⟩
          · rw [e2, ha]; simpa using a2
          · rw [e2]; exact ho2 c rfl
      · have e : S = T x.val := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le i1
          rw [hS, hm, List.range_add, List.filter_append, List.take_left' (by scalar_tac)]
        simpa only [e, WP.spec_ok] using ⟨i3, i4⟩
    · have e : S = T x.val := by
        rw [hS, show x.val = 2 ^ p.logn.val by scalar_tac, List.take_of_length_le]
        rwa [show x.val = 2 ^ p.logn.val by scalar_tac] at i2
      simpa only [e, WP.spec_ok] using ⟨i3, i4⟩
  · exact ⟨by simp, by simp [T], by simpa [T] using IsVec.nil _, by simpa [T] using IsMat.nil _ _⟩

end Sylvanite.Impl
