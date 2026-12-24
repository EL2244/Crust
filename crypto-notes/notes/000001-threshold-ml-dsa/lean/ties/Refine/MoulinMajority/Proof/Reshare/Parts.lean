import Refine.MoulinCore.Proof.Field.Words
import Refine.MoulinMajority.Proof.Engine.Ext
import Refine.MoulinMajority.Proof.Reshare.Base
open MoulinMajority
/-! # The calls of reshare.rs in one field -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {early : Bool} {s : reshare.Reshare} {H : Here G}
  {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)}

theorem coins_eq : reshare.COINS = Array.make 2#usize [16#usize, 32#usize] := by unfold reshare.COINS suite.RESHARE_D suite.RESHARE_DQ; rfl
theorem coin0 : Array.index_usize reshare.COINS 0#usize = ok 16#usize := by rw [coins_eq]; rfl
theorem coin1 : Array.index_usize reshare.COINS 1#usize = ok 32#usize := by rw [coins_eq]; rfl
theorem share_eq : committee.SHARE = 2944#usize := by unfold committee.SHARE; rfl
theorem residual_eq {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem empty_label : (show Slice U8 from Rust.toStr "").val = [] := by
  exact bytes_injective ((toStr_bytes "" (by simp)).trans (by simp))
theorem word_eq {m : Result Usize} {c : Usize} (h : m ⦃ r => r.val = c.val ⦄) : m = ok c := by
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  rw [e]; exact congrArg ok (UScalar.eq_of_val_eq h)
theorem len_eq : fips.LEN_L = ok 1280#usize := word_eq (by unfold fips.LEN_L fips.L fips.N; step*)
theorem sum_p : 2944#usize + 16#usize = ok 2960#usize := word_eq (by step*)
theorem sum_q : 1280#usize + 32#usize = ok 1312#usize := word_eq (by step*)
def plainDeal : deal.Deal := ⟨false, Array.make 2#usize [32#usize, 64#usize]⟩
def keptDeal : deal.Deal := ⟨true, Array.make 2#usize [2960#usize, 1312#usize]⟩
theorem deals_eq : reshare.DEALS = ok (Array.make 2#usize [plainDeal, keptDeal]) := by
  unfold reshare.DEALS
  simp only [coin0, coin1, share_eq, len_eq, bind_tc_ok, sum_p, sum_q, show 2#usize * 16#usize = ok 32#usize from word_eq (by step*),
    show 2#usize * 32#usize = ok 64#usize from word_eq (by step*)]
  rfl
theorem deal0 : Array.index_usize (Array.make 2#usize [plainDeal, keptDeal]) 0#usize = ok plainDeal := rfl
theorem deal1 : Array.index_usize (Array.make 2#usize [plainDeal, keptDeal]) 1#usize = ok keptDeal := rfl
theorem elements_spec : reshare.ELEMENTS ⦃ a => List.Forall₂ FormIs a.to_slice.val [(false, 16), (true, 32)] ⦄ := by
  unfold reshare.ELEMENTS
  simp only [coin0, coin1, bind_tc_ok]
  exact spec_bind (values_spec _) fun v a => spec_bind (values_q_spec _) fun w b => (spec_ok _).2 (by simpa using ⟨a, b⟩)
theorem plus_spec (masks sums : Slice F) (count : Usize) {n : ℕ} {a b : Vals} (hn : count.val ≤ n) (live : Prop)
    (hm : if live then HoldsIn L h masks.val n a else masks.val = []) (hs : HoldsIn L h sums.val n b) :
    reshare.plus I masks sums count ⦃ r => live → HoldsIn L h (show alloc.vec.Vec F from r).val count.val (a + b) ⦄ := by
  have cm : count.val ≤ Usize.max := by clear hm hs; scalar_tac
  unfold reshare.plus reshare.plus_loop
  simp only [secret_new, bind_tc_ok]
  step as ⟨m, em⟩
  have ml : m.val = if live then count.val else 0 := by
    split_ifs at hm ⊢
    · rw [em]; simp [hm.length, hn]
    · rw [em]; simp [hm]
  refine index_loop _ (fun k (out : alloc.vec.Vec F) => HoldsIn L h out.val k (a + b)) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · intro k it it' out hk en I0
    have lv : live := by by_contra u; rw [ml, if_neg u] at hk; omega
    rw [if_pos lv] at hm ml
    obtain ⟨m1, m2⟩ := holdsIn_iff.1 hm; obtain ⟨s1, s2⟩ := holdsIn_iff.1 hs; obtain ⟨i1, i2⟩ := holdsIn_iff.1 I0
    have l1 := hm.length; have l2 := hs.length; have l3 := I0.length
    simp only [reshare.plus_loop.body, en, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    refine spec_bind (L.add x y (ex ▸ m1 _ (List.getElem_mem _)) (ey ▸ s1 _ (List.getElem_mem _))) fun z ⟨gz, ez⟩ => ?_
    refine spec_bind (PointsSym.secret_push' _ out z (by omega)) fun r er => (spec_ok _).2 ⟨_, rfl, holdsIn_iff.2 ⟨fun u hu => ?_, ?_⟩⟩
    · rw [er] at hu; exact (List.mem_append.1 hu).elim (i1 u) fun e => by rw [List.mem_singleton.1 e]; exact gz
    · have a1 : L.val x = half h (a k.val) := by
        rw [ex, ← List.getElem_map L.val (h := by rw [List.length_map]; omega)]; simp only [m2, List.getElem_map, List.getElem_range]
      have a2 : L.val y = half h (b k.val) := by
        rw [ey, ← List.getElem_map L.val (h := by rw [List.length_map]; omega)]; simp only [s2, List.getElem_map, List.getElem_range]
      rw [er, List.map_append, i2, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, ez, a1, a2]; simp
  · intro it it' out en I0
    simp only [reshare.plus_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun lv => by rw [ml, if_pos lv] at I0; exact I0⟩
/-- An old party's term: its weight times its share, less its part of the masks, under a pad. -/
theorem term_spec (S : Side L h) (b : Base X role p early s H) (ho : H.l.party ∈ H.l.task.parties) (hn : H.l.n ≠ 0) (held own : Slice F) {x v : Vals}
    (hx : HoldsIn L h held.val (side h (2960, 1312)) x) (hv : HoldsIn L h own.val (side h (dealings H.l.task true)) v) :
    reshare.term (X := X.ext) I s.ch held own ⦃ r => HoldsIn L h (show alloc.vec.Vec F from r).val (side h (2960, 1312))
      (weightIn H.l.task.parties H.l.party • x - H.l.task.plan.outputs H.l.task true [H.l.party] (fun _ => v) + padOver H.l.party H.l.task.parties H.own.streams .online) ⦄ := by
  have lv := b.live_of_old ho
  have hr : role ≠ .follower := by simp [lv]
  obtain ⟨a1, a2, -, -, a5⟩ := olds_facts b.sound
  have c : H.l.task.plan.count H.l.task true = (2960, 1312) := by rw [b.t]; rfl
  have sm : side h (2960, 1312) ≤ 2960 := by cases h <;> simp [side]
  unfold reshare.term
  refine spec_bind b.ch.group.olds_spec fun o eo => ?_
  simp only [deals_eq, deal1, bind_tc_ok]
  refine spec_bind (deal_part_spec b.ch hr (b.deal true (d := keptDeal) rfl rfl) S own hv) fun out hout => ?_
  rw [c] at hout
  refine spec_bind (b.ch.group.weight_spec L a1 (.inl fun _ u => u) (ps := o.deref) (by rwa [deref_val]) b.ch.member (b.ch.me_eq hr)) fun w ⟨w1, w2⟩ => ?_
  rw [a5] at w2
  generalize H.l.task.plan.outputs H.l.task true [H.l.party] (fun _ => v) = part at *
  generalize side h (2960, 1312) = n at *
  simp only [secret_deref, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  obtain ⟨x1, x2⟩ := holdsIn_iff.1 hx
  have l1 := hx.length
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec F => HoldsIn L h r.val n (weightIn H.l.task.parties H.l.party • x - part)) ?_ fun r hr' => ?_
  · unfold reshare.term_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec F) => HoldsIn L h r.val n fun e => if e < k then (weightIn H.l.task.parties H.l.party • x - part) e else part e)
      _ _ _ _ (by simp) (by simpa using hout) ?_ ?_
    · intro k it it' r hk en I0
      have hk : k.val < n := by have := hout.length; scalar_tac
      obtain ⟨i1, i2⟩ := holdsIn_iff.1 I0
      have l2 := I0.length
      simp only [reshare.term_loop.body, en, bind_tc_ok, secret_deref, secret_deref_mut, uncurry_apply_pair]
      step as ⟨y, ey⟩
      refine spec_bind (L.mul w y w1 (ey ▸ x1 _ (List.getElem_mem _))) fun z ⟨gz, ez⟩ => ?_
      step as ⟨u, eu⟩
      refine spec_bind (L.sub z u gz (eu ▸ i1 _ (List.getElem_mem _))) fun q ⟨gq, eq⟩ => ?_
      step as ⟨old, back, eo', eb⟩
      refine ⟨_, rfl, holdsIn_iff.2 ⟨fun e he => ?_, ?_⟩⟩
      · rw [eb] at he; exact (List.mem_or_eq_of_mem_set (by simpa using he)).elim (i1 e) (· ▸ gq)
      · have a1 : L.val y = half h (x k.val) := by
          rw [ey, ← List.getElem_map L.val (h := by simp; omega)]; simp only [x2, List.getElem_map, List.getElem_range]
        have a2 : L.val u = half h (part k.val) := by
          rw [eu, ← List.getElem_map L.val (h := by simp; omega)]; simp only [i2, List.getElem_map, List.getElem_range, lt_irrefl, if_false]
        rw [eb, alloc.vec.Vec.set_val_eq, List.map_set, i2]
        refine List.ext_getElem (by simp) fun e h1 h2 => ?_
        by_cases c : k.val = e
        · subst c; simp [eq, ez, w2, a1, a2]
        · simp only [List.getElem_set_ne c, List.getElem_map, List.getElem_range, show e < k.val + 1 ↔ e < k.val by omega]
    · intro it it' r en I0
      simp only [reshare.term_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I0.congr fun e he => by rw [if_pos (by have := hout.length; scalar_tac)]⟩
  refine spec_bind (b.ch.pad_holds (X := X) hr (b.named lv hn) S (.late empty_label h) (s := H.l.task.parties) (Subset.refl _) ho
    (by rw [if_pos rfl]; exact ⟨lv, hn, b.keyed lv hn⟩) (by rwa [deref_val]) (values := r.slice) hr' (by omega)) fun q hq => (spec_ok _).2 hq

variable {N : Usize} {K : Type} [_root_.Field K] [Algebra (ZMod (modulus h)) K] {d : ℕ}
  (A : ElemLaws L (extension.Ext.Insts.Moulin_coreFieldElement N I) K d)
/-- The element with the first d values of z, and the random combination of n values with the blind that follows them. -/
def elem (z : Vals) : K := A.coords.symm fun c => half h (z c)
def combo (r : K) (n : ℕ) (x : Vals) : K := A.coords.symm (fun c => half h (x (n + c))) + ∑ k ∈ range n, half h (x k) • r ^ (k + 1)
theorem at_any [moulin_majority.Ext] {v : Slice F} {y : K} (hg : Goods L v.val) (hv : v.val.map L.val = List.ofFn (A.coords y)) :
    extension.Ext.at N I v 0#usize ⦃ e => A.good e ∧ A.val e = y ⦄ := by
  have l : v.val.length = d := by simpa using congrArg List.length hv
  refine spec_mono (A.read v 0#usize (by simp [l]) hg) fun e ⟨a, b⟩ => ⟨a, A.coords.injective (funext fun c => (b c).trans ?_)⟩
  have := congrArg (·[c.val]?) hv
  simpa [List.getElem?_eq_getElem (show c.val < v.val.length by rw [l]; exact c.2)] using this
theorem at_holds [moulin_majority.Ext] {v : Slice F} {z : Vals} (hv : HoldsIn L h v.val d z) :
    extension.Ext.at N I v 0#usize ⦃ e => A.good e ∧ A.val e = elem A z ⦄ :=
  at_any A (holdsIn_iff.1 hv).1 ((holdsIn_iff.1 hv).2.trans (List.ext_getElem (by simp) fun i _ _ => by simp [elem]))
theorem combo_spec [moulin_majority.Ext] (h0 : 0 < d) (hd : d ≤ 32) {e} (he : A.good e) (x : Slice F) {n : ℕ} {z : Vals} (hx : HoldsIn L h x.val (n + d) z) :
    open.fit_sum I (extension.Ext.Insts.Moulin_coreFieldElement N I) e (Std.Array.empty F).to_slice x ⦃ v => Goods L (show alloc.vec.Vec F from v).val ∧
      (show alloc.vec.Vec F from v).val.map L.val = List.ofFn (A.coords (combo A (A.val e) n z)) ⦄ :=
  fit_sum_spec A h0 hd e he _ x (by rw [hx.length]; omega) (by simpa [Std.Array.empty] using hx)
/-- The last tests in one field. -/
theorem agree_spec (h0 : 0 < d) (hd : d ≤ 32) (b : Base X role p early s H) {e : wire.Landed} {v : Usize} {w : Party G → Vals}
    (r1 : RowsAre L e 0#usize v H.l.task H.l.task.partyList d w) (r2 : RowsAre L e 0#usize v H.l.task H.l.task.receiverList d w) (coin sums : Slice F) {c z : Vals} {n : ℕ}
    (hc : HoldsIn L h coin.val d c) (hs : HoldsIn L h sums.val (n + d) z) : reshare.agree N I s.ch e v coin sums ⦃ r => match r with
      | .Err a => a = .Inconsistent ∧ ¬ (FitsIn h H.l.task.parties H.l.task.f d w ∧ FitsIn h H.l.task.receivers (G.f p.ρ) d w)
      | .Ok u => (FitsIn h H.l.task.parties H.l.task.f d w ∧ FitsIn h H.l.task.receivers (G.f p.ρ) d w) ∧ ∀ x y, OnCurve h H.l.task.parties H.l.task.f d w x →
          OnCurve h H.l.task.receivers (G.f p.ρ) d w y → (u = true ↔ elem A (x 0) - elem A (y 0) = combo A (elem A c) n z) ⦄ := by
  letI := X.ext
  have g := b.ch.group
  obtain ⟨ρ, m1, m2, -, m3, -⟩ := seats_roster b.sound.setup b.sound.task true
  rw [b.parties, if_pos rfl] at m1 m3
  have nf : s.ch.group.new_f.val = G.f p.ρ := (b.t ▸ g : GroupIs s.ch.group p.t).newF
  have dg : H.l.task.degree true = G.f p.ρ := by rw [b.t]; rfl
  unfold reshare.agree
  refine spec_bind (listed_spec b.sound.wide g r1 (by omega)) fun x hx => ?_
  cases x with
  | Err a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
    exact ⟨hx.1, fun u => hx.2 u.1⟩
  | Ok x =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind g.news_spec fun nw en => spec_bind (at_zero_spec b.sound.wide g r2 (sort_nodup _ _) (fun j hj => List.mem_append_right _ hj)
    (fun j hj => m1 (List.mem_toFinset.2 hj)) nw.deref (by rwa [deref_val]) _
    (by rw [nf, ← dg, ← List.toFinset_card_of_nodup (l := H.l.task.receiverList) (sort_nodup _ _)]; omega) (by omega)) fun y hy => ?_
  rw [nf, show H.l.task.receiverList.toFinset = H.l.task.receivers from sort_toFinset _ _] at hy
  cases y with
  | Err a =>
    simp only [bind_tc_ok, residual_eq, spec_ok]
    exact ⟨hy.1, fun u => hy.2 u.2⟩
  | Ok y =>
  simp only [bind_tc_ok, Std.lift, secret_deref]
  refine spec_bind (at_holds A hc) fun r ⟨g0, v0⟩ => spec_bind (combo_spec A h0 hd g0 sums hs) fun due ⟨g1, v1⟩ => ?_
  obtain ⟨cx, hcx⟩ := id hx.1; obtain ⟨cy, hcy⟩ := id hy.1
  have same {v : List F} {a a' : Vals} (u : HoldsIn L h v d a) (u' : HoldsIn L h v d a') : elem A a = elem A a' := by
    refine congrArg A.coords.symm (funext fun c => ?_)
    simpa using congrArg (·[c.val]?) ((holdsIn_iff.1 u).2.symm.trans (holdsIn_iff.1 u').2)
  refine spec_bind (at_holds A (v := x.deref) (z := cx 0) (by rw [deref_val]; exact hx.2 cx hcx)) fun e1 ⟨g2, v2⟩ => ?_
  refine spec_bind (at_holds A (v := y.deref) (z := cy 0) (by rw [deref_val]; exact hy.2 cy hcy)) fun e2 ⟨g3, v3⟩ => ?_
  refine spec_bind (A.sub e1 e2 g2 g3) fun e3 ⟨g4, v4⟩ => ?_
  refine spec_bind (at_any A (v := alloc.vec.Vec.deref due) (y := combo A (A.val r) n z) (by rwa [deref_val]) (by rwa [deref_val])) fun e4 ⟨g5, v5⟩ => ?_
  refine spec_bind (A.eq e3 e4) fun u hu => (spec_ok _).2 ⟨⟨hx.1, hy.1⟩, fun x' y' hx' hy' => ?_⟩
  rw [hu, ← same (hx.2 cx hcx) (hx.2 x' hx'), ← same (hy.2 cy hcy) (hy.2 y' hy'), ← v2, ← v3, ← v4, ← v0, ← v5]
  exact ⟨congrArg _, A.inj g4 g5⟩
end Refine.Moulin.Reshare
