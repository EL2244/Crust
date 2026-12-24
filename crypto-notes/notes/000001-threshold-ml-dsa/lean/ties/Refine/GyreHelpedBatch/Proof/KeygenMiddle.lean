import Refine.GyreHelpedBatch.Proof.KeygenEarly
import Refine.GyreHelpedBatch.Proof.KeygenHand
/-! # Between the two batches -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

/-- What shows::apply gives. -/
def Applies : Prop := ∀ (a : mldsa.ring.Matrix) M (v : Slice U32) (y : Vec 5 Fq), Mldsa.IsMatrix a M → Holds v.val (ofFn y) →
  shows.apply a v ⦃ o => Holds o.val (ofFn (Gyre.Circuit.matAct (Fips204.toMat M) y)) ⦄
theorem firsts {β : Type} (v : List Fq) (d : ℕ) : (v.map (·, d)).map (·.1) = v := by simp [List.map_map, Function.comp_def]
theorem fit_iff {w : Member} (v : List Fq) (L : Fin w.c.M → List Fq) :
    Party.Fit w (v.map (·, w.c.h)) L ↔ ∀ i < v.length, FitsOn univ w.c.h fun a => (L a).getD i 0 := by
  unfold Party.Fit
  rw [List.length_map]
  exact forall₂_congr fun i hi => by rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
theorem flat_eleven (f : ℕ → Fq) : ∀ n, (ofFn fun e : Fin n => fun c : Fin 11 => f (e.val * 11 + c.val)).flatMap ofFn = (List.range (n * 11)).map f
  | 0 => rfl
  | n + 1 => by
    rw [List.ofFn_succ_last, List.flatMap_append, Nat.succ_mul, List.range_add, List.map_append, ← flat_eleven f n,
      List.flatMap_singleton, List.map_map, ← ofFn_range]
    rfl
theorem dealtBy_eq (w : Member) (g : ℕ → ℕ → Fq) {p : ℕ} (hp : p < w.c.parties) :
    dealtBy w.c.shared (fun (i : Fin w.c.N) e c => g (w.c.holder i) (e.val * 11 + c.val))
      (fun (a : Fin w.c.M) e => g a ((if w.c.shared then 3124 else 0) + e.val)) p = (List.range (w.c.count p)).map (g p) := by
  have bd := w.bounds
  unfold dealtBy Committee.count Committee.IsHolder Committee.holder
  unfold Committee.parties at hp
  rw [List.range_add, List.map_append, List.map_map]
  cases e : w.c.shared <;> simp only [e, Bool.false_eq_true, if_false, if_true, false_or, true_or, true_and, Nat.sub_zero, forall_const] at hp bd ⊢
  · by_cases c : p < w.c.M
    · rw [dif_neg (by omega), dif_pos c, if_neg (by omega), if_pos c, ofFn_range 16 fun e => g p (0 + e)]; rfl
    · rw [dif_pos ⟨by omega, by omega⟩, dif_neg c, if_pos (by omega), if_neg c, show w.c.M + (p - w.c.M) = p by omega, flat_eleven (g p) 284]; rfl
  · rw [dif_pos hp, dif_pos (by omega), if_pos (by omega), flat_eleven (g p) 284, ofFn_range 16 fun e => g p (3124 + e)]; rfl
theorem taken_eq {O} {w : Member} (y : Party w.c) (j) {p : ℕ} (hp : p < w.c.parties) : takenOf O w y j p =
    ((dealtBy w.c.shared (y.forms O w j).key (y.forms O w j).blind p).zip
      (dealtBy w.c.shared ((y.forms O w j).keyAt w.c.l) ((y.forms O w j).blindAt w.c.l) p)).flatMap fun x => [x.1, x.2] := by
  let form (f : Deal.Form) (p c : ℕ) : Fq :=
    Deal.formTaken [w.c.l] (w.c.seeds p) (w.c.helper p) (w.values O) (fun a => y.stream O w p a) j (y.got p) c f
  refine .trans ?_ (congrArg₂ (fun a b : List Fq => (a.zip b).flatMap fun x => [x.1, x.2]) (dealtBy_eq w (form .share) hp).symm
    (dealtBy_eq w (form (.level w.c.l)) hp).symm)
  rw [List.zip_map', List.flatMap_map]
  rfl
theorem form_fit {w : Member} (s v : Ext Fq) (L : Fin w.c.M → List Fq) :
    Party.Fit w ((ofFn s).map (·, w.c.h) ++ (ofFn v).map (·, w.c.l + w.c.h - 1)) L ↔ FormFits w.c.h w.c.l L := by
  unfold Party.Fit FormFits
  have a (e : ℕ) (he : e < 16) : (((ofFn s).map (·, w.c.h) ++ (ofFn v).map (·, w.c.l + w.c.h - 1)).getD e (0, 0)).2 = w.c.h := by
    rw [List.getD_append _ _ _ _ (by simpa using he), List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map]
  have b (e : ℕ) (he : e < 16) : (((ofFn s).map (·, w.c.h) ++ (ofFn v).map (·, w.c.l + w.c.h - 1)).getD (16 + e) (0, 0)).2 = w.c.l + w.c.h - 1 := by
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map]
  simp only [List.length_append, List.length_map, List.length_ofFn]
  refine ⟨fun h e he => ⟨a e he ▸ h e (by omega), b e he ▸ h (16 + e) (by omega)⟩, fun h i hi => ?_⟩
  by_cases c : i < 16
  · rw [a i c]; exact (h i c).1
  · obtain ⟨e, rfl⟩ : ∃ e, i = 16 + e := ⟨i - 16, by omega⟩
    rw [b e (by omega)]; exact (h e (by omega)).2
theorem extend32 (v : alloc.vec.Vec U32) (s : Slice U32) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s ⦃ r => r.val = v.val ++ s.val ⦄ := extend_spec' _ (fun _ => rfl) v s h
theorem zero_holds {M n : ℕ} (L : Fin M → List Fq) : (polysOf M n L).map (·.eval 0) = ofFn (Key.atZero n (polysOf M n L)) := by
  refine List.ext_getElem (by simp [polys_length]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_ofFn, Key.atZero, List.getD_eq_getElem _ _ (by simpa using h1)]
variable [Wide] [X : Streams] {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} {w : Member} {y : Party w.c}
  {x : keygen.Party}
/-- The step between the batches. -/
def mid (O : Oracles) (w : Member) (y : Party w.c) (j : Fin w.c.M) (b : Bytes) : Except Abort (Bytes × Party w.c) :=
  (y.hear O w j b).bind fun y' => (y'.toss O w j).speak O w j
omit [Wide] X in
theorem Helping.moved {j} (h : Helping O w y x j) {y' : Party w.c} {x' : keygen.Party} (a : x'.committee = x.committee) (b : x'.geo = x.geo)
    (c : x'.me = x.me) (d : x'.task = x.task) (e : x'.run = x.run) (f : x'.values = x.values) (g : bytes x'.dg.val = y'.dg)
    (k : x'.holder_key = x.holder_key) (l : x'.helper_key = x.helper_key) (m : x'.links = x.links) (n : x'.dealt = x.dealt)
    (o : y'.lasting = y.lasting) (p : y'.runKey = y.runKey) (q : y'.got = y.got) : Helping O w y' x' j := by
  refine ⟨⟨⟨a ▸ h.steady.1, b ▸ h.steady.2, c ▸ h.steady.3, d ▸ h.steady.4, e ▸ h.steady.5⟩, by unfold Drawn; rw [f]; exact h.drawn, g,
    k ▸ h.holder, l ▸ h.helper⟩, h.me, by unfold Linked; rw [m, o, p]; exact h.linked, ?_⟩
  unfold Dealt takenOf Party.stream
  rw [n, p, q]
  exact h.dealt
omit [Wide] in
theorem Rel.of_middle (hp : y.phase = .middle) (h : ∃ j o, Helping O w y x j ∧ Awaits O w x ∧ y.drawn O w j = some o ∧
    Holds x.s.val (ofFn o.s1 ++ ofFn o.s2) ∧ Holds x.rho_points.val (ofFn o.rho) ∧ Between O w y x j o x.step) : Rel O w y x := by
  unfold Rel
  rw [hp]
  exact h
variable (hX : Draws X O) {j : Fin w.c.M} {o : Key.Out1 Fq} (hp : y.phase = .middle) (h : Helping O w y x j) (ha : Awaits O w x)
  (dr : y.drawn O w j = some o) (hs : Holds x.s.val (ofFn o.s1 ++ ofFn o.s2)) (hr : Holds x.rho_points.val (ofFn o.rho))
  (b : Slice U8) (hb : Small b.val)
include hX hp h ha dr hs hr hb
theorem coin_step (m : Between O w y x j o .Coin) : x.coin b ⦃ r x' => Steps O w (mid O w y j (bytes b.val)) r x' ⦄ := by
  obtain ⟨s0, sa, op⟩ := m
  have bd := w.bounds
  have sz := h.steady.sizes
  have me := h.steady.me
  have jm := h.me
  unfold keygen.Party.coin mid Party.hear
  rw [show y.node O w j = _ from sa 0, tailC]
  simp only [List.length_map, List.length_ofFn, firsts (β := Unit), fit_iff]
  refine WP.spec_bind (read_lists_spec b _ _ sz.2.2.1 (by omega) (by rw [c_coins]; omega) hb) fun r g => ?_
  rw [c_coins] at g
  cases r <;> cases e : readLists w.c.M 16 (bytes b.val) <;> rw [e] at g <;> try exact g.elim
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
  rename_i a L
  obtain ⟨g1, g2⟩ := g
  have al : a.val.length = w.c.M := by simpa using g1.length
  simp only [branch_Ok, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  step with vec_get a x.me (by omega) as ⟨v, hv⟩
  step with vec_ne_holds v x.opened (by rw [hv, me, ← jm]; exact g1.ofFn_get j) op as ⟨c, hc⟩
  split
  · rw [if_pos (hc.1 ‹_›)]; exact (spec_ok _).2 rfl
  rw [if_neg fun e => ‹¬ _› (hc.2 e)]
  refine WP.spec_bind (interpolate_spec _ _ h.steady (by rwa [deref_val]) (by rwa [c_coins]) (by rw [c_coins]; omega)) fun r g => ?_
  rw [c_coins] at g
  split_ifs at g ⊢ <;> cases r <;> try exact g.elim
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
  rename_i lanes
  simp only [branch_Ok, bind_tc_ok, Std.lift, Except.bind]
  refine WP.spec_bind (party_absorb hX _ b hb h.dg) fun x1 ⟨d, e1, e2⟩ => ?_
  subst e1
  have ll : ((polysOf w.c.M 16 L).map (·.eval 0)).length = 16 := by rw [List.length_map, polys_length]
  step with bytes_of_spec lanes.deref (by rwa [deref_val]) (by rw [GyreHelped.Small, ll]; norm_num) as ⟨u, hu⟩
  have ul : u.val.length = 48 := by rw [← bytes_length, hu, three_length, ll]
  refine WP.spec_bind (hX.stream _ _ ⟨(named "form-coin" rfl (by simp)).1, by simp [GyreHelped.Small, Array.make, ul]⟩) fun s hs' => ?_
  rw [(named "form-coin" rfl (by simp)).2] at hs'
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, deref_val, hu, e2] at hs'
  refine WP.spec_bind (form_coin_spec hX hs') fun ⟨cn, _⟩ hcn => ?_
  generalize hδ : (fun c : Fin 16 => O.values (label "form-coin") _ c.val) = δ at hcn
  generalize hps : polysOf w.c.M 16 L = ps at *
  have st : StandsAt O w j ((y.absorb O w (bytes b.val)).after w [.listed ps]) fun τ => .coin .form fun δ => .echo (tailF w j o (y.forms O w j) τ δ) :=
    sa.next (fun _ => rfl) rfl fun τ => by rw [tailC, Plan.after_list_listed, if_pos (by rw [← hps, polys_length]; simp)]
  have e : Party.toss O w ((y.absorb O w (bytes b.val)).after w [.listed ps]) j =
      ((y.absorb O w (bytes b.val)).after w [.listed ps]).after w [.coin δ] := by
    unfold Party.toss
    rw [show Party.node O w _ j = _ from st 0, show Party.view _ = y.view ++ [_] from rfl, List.getLast?_concat, ← hδ]
    rfl
  have st2 : StandsAt O w j (((y.absorb O w (bytes b.val)).after w [.listed ps]).after w [.coin δ])
      fun τ => .echo (tailF w j o (y.forms O w j) τ δ) := st.next (fun _ => rfl) rfl fun _ => rfl
  rw [e, Party.speak, show Party.node O w _ j = _ from st2 0]
  have mv : ∀ {s f q}, Helping O w (((y.absorb O w (bytes b.val)).after w [.listed ps]).after w [.coin δ])
      { x with dg := d, step := s, form_coin := f, sealed := q } j := h.moved rfl rfl rfl rfl rfl rfl e2 rfl rfl rfl rfl rfl rfl rfl
  refine spec_mono (seal_spec (v := []) hX _ _ mv.steady mv.linked.lasts mv.dg rfl (by simp)) ?_
  rintro ⟨_, _⟩ ⟨m, rfl, f1, rfl⟩
  refine ⟨by simpa [keygen.FORM_COIN_STAGE] using f1, ?_⟩
  exact Rel.of_middle hp ⟨j, o, mv, ha, dr, hs, hr, by rw [seals_after, seals_after]; exact s0, δ, st2, hcn, rfl⟩
theorem coin_echo_step (m : Between O w y x j o .CoinEcho) : x.coin_echo b ⦃ r x' => Steps O w (mid O w y j (bytes b.val)) r x' ⦄ := by
  obtain ⟨s0, δ, sa, hc, se⟩ := m
  have := Wide.max
  have bd := w.bounds
  unfold keygen.Party.coin_echo mid Party.hear
  rw [show y.node O w j = _ from sa 0]
  refine WP.spec_bind (unseal_spec (own := []) hX j b _ _ h.steady h.me h.linked.lasts h.dg (by rw [se]; rfl) rfl (by simp) hb) ?_
  rintro ⟨r, x1⟩ g
  rw [show keygen.FORM_COIN_STAGE.val = 4 by simp [keygen.FORM_COIN_STAGE]] at g
  cases r <;> cases e : y.unsealed O w j 4 [] (bytes b.val) <;> rw [e] at g <;> try exact g.elim
  swap
  · simp only [Std.uncurry_apply_pair, branch_Err, bind_tc_ok, residual_Err, e]
    exact (spec_ok _).2 g
  rename_i a z
  obtain ⟨-, -, d, rfl, hd⟩ := g
  obtain ⟨d', ed⟩ := unsealed_ok e
  rw [ed] at hd
  simp only [Std.uncurry_apply_pair, branch_Ok, bind_tc_ok, e, Except.map, Except.bind, ed, Std.lift]
  have st : StandsAt O w j (Party.after w { y with dg := d' } [.echoed]) fun τ => tailF w j o (y.forms O w j) τ δ :=
    sa.next (fun _ => rfl) rfl fun _ => rfl
  rw [toss_same (fun t k e => by cases (st 0).symm.trans e), Party.speak, show Party.node O w _ j = _ from st 0]
  simp only [tailF]
  step with parties_spec h.steady.shape as ⟨n, hn⟩
  have l0 (u : alloc.vec.Vec Usize) (v : alloc.vec.Vec Bool) (hu : u.val = []) (hv : v.val = []) :
      keygen.Party.coin_echo_loop ⟨0#usize, n⟩ x.committee u v ⦃ u v =>
        nats u.val = (List.range n.val).map (fun p => if w.c.shared ∨ w.c.M ≤ p then 3124 else 0) ∧
        v.val = (List.range n.val).map fun p => decide (p < w.c.M) ⦄ := by
    unfold keygen.Party.coin_echo_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec Usize × alloc.vec.Vec Bool) =>
      nats s.1.val = (List.range k).map (fun p => if w.c.shared ∨ w.c.M ≤ p then 3124 else 0) ∧
      s.2.val = (List.range k).map fun p => decide (p < w.c.M)) _ _ _ _ (by simp) ⟨by rw [hu]; rfl, hv⟩ ?_ ?_
    · rintro i it it' ⟨u, v⟩ hi e ⟨h1, h2⟩
      have l1 : u.val.length = i.val := by simpa using congrArg List.length h1
      have l2 : v.val.length = i.val := by simpa using congrArg List.length h2
      dsimp only at h1 h2
      simp only [keygen.Party.coin_echo_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, is_holder_eq h.steady.shape, is_helper_eq h.steady.shape, decide_eq_true_eq]
      split <;> rename_i c
      · step with k_values as ⟨k, hk⟩
        step as ⟨u', hu'⟩
        step as ⟨v', hv'⟩
        exact ⟨_, rfl, by rw [hu', nats_append, h1, List.range_succ, List.map_append]; simp [nats, hk]; exact c.resolve_left ∘ by simp,
          by rw [hv', h2, List.range_succ, List.map_append]; rfl⟩
      · step as ⟨u', hu'⟩
        step as ⟨v', hv'⟩
        exact ⟨_, rfl, by rw [hu', nats_append, h1, List.range_succ, List.map_append, List.map_singleton, if_neg (show ¬ (w.c.shared = true ∨ w.c.M ≤ i.val) from c)]; rfl,
          by rw [hv', h2, List.range_succ, List.map_append]; rfl⟩
    · rintro it it' ⟨u, v⟩ e h
      simp only [keygen.Party.coin_echo_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with l0 _ _ (with_capacity_val _) (with_capacity_val _) as ⟨u, v, h1, h2⟩
  rw [hn] at h1 h2
  refine WP.spec_bind (Forms.combination_spec w.c.shared (y.forms O w j).key ((y.forms O w j).keyAt w.c.l) (y.forms O w j).blind
    ((y.forms O w j).blindAt w.c.l) _ _ _ bd.2.2.2.2.2.2.2.2.2.2.2.2 hc (n := w.c.parties) rfl
    (by rw [deref_val, ← List.map_congr_left fun p hp => taken_eq y j (List.mem_range.1 hp)]; exact h.dealt) (by rwa [deref_val])
    (by rwa [deref_val])) ?_
  rintro ⟨s, v⟩ ⟨g1, g2⟩
  have bl : levels.BLIND.val = 16 := by simp [levels.BLIND]
  simp only [Std.uncurry_apply_pair]
  step as ⟨i, hi⟩
  refine WP.spec_bind (extend32 _ _ (by simp; omega)) fun p1 e1 => ?_
  refine WP.spec_bind (extend32 _ _ (by simp [e1]; omega)) fun p2 e2 => ?_
  have hp2 : Holds p2.val (ofFn ((y.forms O w j).shareComb δ) ++ ofFn ((y.forms O w j).levelComb w.c.l δ)) := by
    rw [e2, e1, with_capacity_val, List.nil_append, to_slice_val, to_slice_val]; exact Holds.append g1 g2
  step with party_open_spec _ p2 hp2 (by simp [GyreHelped.Small]) as ⟨m, x2, f1, f2⟩
  subst f2
  refine ⟨by simpa [List.map_map, Function.comp_def] using f1, ?_⟩
  exact Rel.of_middle hp ⟨j, o, h.moved rfl rfl rfl rfl rfl rfl hd rfl rfl rfl rfl rfl rfl rfl, ha, dr, hs, hr, by rw [seals_after]; exact s0, δ, st, hp2⟩
theorem form_step (m : Between O w y x j o .Form) : x.form b ⦃ r x' => Steps O w (mid O w y j (bytes b.val)) r x' ⦄ := by
  obtain ⟨s0, δ, sa, op⟩ := m
  have := Wide.max
  have bd := w.bounds
  have sz := h.steady.sizes
  have me := h.steady.me
  have jm := h.me
  have bl : levels.BLIND.val = 16 := by simp [levels.BLIND]
  unfold keygen.Party.form mid Party.hear
  rw [show y.node O w j = _ from sa 0]
  simp only [tailF, List.flatMap_singleton, form_fit]
  simp only [Nat.reduceAdd, List.length_append, List.length_map, List.length_ofFn, List.map_append, firsts (β := Unit)]
  step as ⟨i, hi⟩
  replace hi : i.val = 32 := by omega
  refine WP.spec_bind (read_lists_spec b _ _ sz.2.2.1 (by omega) (by omega) hb) fun r g => ?_
  rw [hi] at g
  cases r <;> cases e : readLists w.c.M 32 (bytes b.val) <;> rw [e] at g <;> try exact g.elim
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
  rename_i a L
  obtain ⟨g1, g2⟩ := g
  have al : a.val.length = w.c.M := by simpa using g1.length
  simp only [branch_Ok, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  step with vec_get a x.me (by omega) as ⟨v, hv⟩
  step with vec_ne_holds v x.opened (by rw [hv, me, ← jm]; exact g1.ofFn_get j) op as ⟨c, hc⟩
  split
  · rw [if_pos (hc.1 ‹_›)]; exact (spec_ok _).2 rfl
  rw [if_neg fun e => ‹¬ _› (hc.2 e)]
  refine WP.spec_bind (Forms.places_spec x.committee.helpers x.committee.level sz.2.2.1 (by omega) (by omega)) fun p hp' => ?_
  rw [show p.slice = p.deref from ((Slice.eq_iff _ _).2 (deref_val p)).symm] at hp'
  refine WP.spec_bind hp' fun tl htl => ?_
  refine WP.spec_bind (Forms.test_spec reads h.steady.geo x.committee.level (by omega) (by omega) _ (by rwa [deref_val]) g2 _
    (by rwa [deref_val])) fun r hr' => ?_
  rw [sz.2.2.2.2.2.1] at hr'
  subst hr'
  by_cases f : FormFits w.c.h w.c.l L
  swap
  · rw [if_pos f, if_neg f]; exact (spec_ok _).2 rfl
  rw [if_neg (not_not.2 f), if_pos f]
  generalize hps : polysOf w.c.M 32 L = ps
  have st : StandsAt O w j ((y.absorb O w (bytes b.val)).after w [.listed ps])
      fun τ => if Key.LaneTest [w.c.l] ps then tailR w j o (y.forms O w j) τ else .stop :=
    sa.next (fun _ => rfl) rfl fun τ => by rw [tailF, Plan.after_list_listed, if_pos (by rw [← hps, polys_length]; simp)]
  simp only [Except.bind]
  rw [toss_same (fun t k e => by have := (st 0).symm.trans e; split_ifs at this <;> cases this), Party.speak,
    show Party.node O w _ j = _ from st 0]
  by_cases c : Key.LaneTest [w.c.l] ps <;> simp only [c, if_true, if_false] at st ⊢
  swap
  · rw [show Party.view _ = y.view ++ [_] from rfl, List.getLast?_concat]
    exact (spec_ok _).2 rfl
  refine WP.spec_bind (party_absorb hX _ b hb h.dg) fun x1 ⟨d, e1, e2⟩ => ?_
  subst e1
  have sl : ((y.absorb O w (bytes b.val)).after w [.listed ps]).seals w = 0 := by rw [seals_after]; exact s0
  simp only [vec_clone32, bind_tc_ok, tailR, sl, zero_ne_one, false_and, if_false, firsts (β := Unit)]
  have mv : ∀ {s q}, Helping O w ((y.absorb O w (bytes b.val)).after w [.listed ps]) { x with dg := d, step := s, sealed := q } j :=
    h.moved rfl rfl rfl rfl rfl rfl e2 rfl rfl rfl rfl rfl rfl rfl
  refine spec_mono (seal_spec hX _ _ mv.steady mv.linked.lasts mv.dg hr (by simp)) ?_
  rintro ⟨_, _⟩ ⟨m, rfl, f1, rfl⟩
  refine ⟨by simpa [keygen.RHO_STAGE] using f1, ?_⟩
  exact Rel.of_middle hp ⟨j, o, mv, ha, dr, hs, hr, sl, st, hr⟩
theorem rho_step (hA : Applies) (m : Between O w y x j o .Rho) :
    keygen.Party.impl.rho x b ⦃ r x' => Steps O w (mid O w y j (bytes b.val)) r x' ⦄ := by
  obtain ⟨s0, sa, se⟩ := m
  have := Wide.max
  have n1 : key.N1.val = 1280 := by simp [key.N1]
  have n2 : key.N2.val = 1536 := by simp [key.N2]
  have sl : x.s.val.length = 2816 := by rw [hs.length, List.length_append, List.length_ofFn, List.length_ofFn]
  unfold keygen.Party.impl.rho mid Party.hear
  rw [show y.node O w j = _ from sa 0, tailR]
  simp only [List.length_map, List.length_ofFn, firsts (β := Unit), fit_iff, s0, if_true]
  refine WP.spec_bind (unseal_spec hX j b _ _ h.steady h.me h.linked.lasts h.dg se (by simp) (by simp) hb) ?_
  rintro ⟨r, x1⟩ g
  rw [show keygen.RHO_STAGE.val = 0 by simp [keygen.RHO_STAGE]] at g
  cases r <;> cases e : y.unsealed O w j 0 (ofFn o.rho) (bytes b.val) <;> rw [e] at g <;> try exact g.elim
  swap
  · simp only [Std.uncurry_apply_pair, branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
  rename_i a z
  obtain ⟨g1, g2, d, rfl, hd⟩ := g
  obtain ⟨d', ed⟩ := unsealed_ok e
  rw [ed] at hd
  simp only [Std.uncurry_apply_pair, branch_Ok, bind_tc_ok, Except.bind, ed]
  have st0 : ∀ {r s q}, Unmoved O w { x with dg := d, rho := r, step := s, sealed := q } := ⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩
  refine WP.spec_bind (interpolate_spec (x := { x with dg := d }) _ _ st0 (by rwa [deref_val]) g2 (by simp)) fun r g => ?_
  rw [show (32#usize).val = 32 from rfl] at g
  split_ifs at g ⊢ <;> cases r <;> try exact g.elim
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
  rename_i by8
  rw [zero_holds] at g
  generalize hps : polysOf w.c.M 32 z.1 = ps at *
  replace g : Holds by8.val (ofFn (Key.atZero 32 ps)) := g
  have bl := g.len
  generalize hy : ({ Party.after w { y with dg := d' } [.sealed ps] with rho := Key.rhoOf (Key.atZero 32 ps) } : Party w.c) = y'
  have st : StandsAt O w j y' fun τ => if ∀ b, (Key.atZero 32 ps b).val < 256 then tailT w j o (y.forms O w j) τ (Key.rhoOf (Key.atZero 32 ps))
      else .stop := hy ▸ sa.next (fun _ => rfl) rfl fun τ => by rw [tailR, Plan.after_sealed_sealed, if_pos (by rw [← hps, polys_length]; simp)]
  have s1 : y'.seals w = 1 := hy ▸ (seals_after (y := { y with dg := d' }) _).trans (congrArg (· + 1) s0)
  have yr : y'.rho = Key.rhoOf (Key.atZero 32 ps) := hy ▸ rfl
  simp only [branch_Ok, bind_tc_ok]
  rw [toss_same (fun t k e => by have := (st 0).symm.trans e; split_ifs at this <;> cases this), Party.speak, show Party.node O w _ j = _ from st 0]
  have l0 : keygen.Party.impl.rho_loop0 ⟨0#usize, 32#usize⟩ { x with dg := d } by8 true ⦃ x' small => ∃ r, x' = { x with dg := d, rho := r } ∧
      bytes r.val = ofFn y'.rho ∧ (small = true ↔ ∀ b, (Key.atZero 32 ps b).val < 256) ⦄ := by
    unfold keygen.Party.impl.rho_loop0
    refine index_loop _ (fun k (s : keygen.Party × Bool) => ∃ r, s.1 = { x with dg := d, rho := r } ∧
      (∀ i : Fin 32, i.val < k → (r.val[i.val]!).val = (y'.rho i).val) ∧ (s.2 = true ↔ ∀ b : Fin 32, b.val < k → (Key.atZero 32 ps b).val < 256))
      _ _ _ _ (by simp) ⟨_, rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨_, c⟩ hi e ⟨r, rfl, k1, k2⟩
      have hi : i.val < 32 := hi
      have gi := g.ofFn_get ⟨i.val, hi⟩
      simp only [keygen.Party.impl.rho_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, Std.lift]
      have : (if c = true then do let u ← by8.index_usize i; ok (decide (u < 256#u32)) else ok false : Result Bool) ⦃ c' =>
          c' = true ↔ c = true ∧ (Key.atZero 32 ps ⟨i.val, hi⟩).val < 256 ⦄ := by
        split
        · step with vec_get by8 i (by omega) as ⟨u, hu⟩
          rw [← gi, ← hu]; simp [*]
        · simp [*]
      step with this as ⟨c', hc⟩
      step with vec_get by8 i (by omega) as ⟨u, hu⟩
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, r', rfl, fun k hk => ?_, ?_⟩
      · rw [hr', Mldsa.set_get r i _ _ (by simpa using hi)]
        split_ifs with q
        · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext q
          rw [yr, UScalar.cast_val_eq, hu, gi]; rfl
        · exact k1 k (by omega)
      · rw [hc, k2]
        refine ⟨fun ⟨p1, p2⟩ k hk => ?_, fun p => ⟨fun k hk => p k (by omega), p _ (by simp)⟩⟩
        by_cases q : k.val < i.val
        · exact p1 k q
        · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext (by simp; omega)
          exact p2
    · rintro it it' ⟨_, c⟩ e ⟨r, rfl, k1, k2⟩
      simp only [keygen.Party.impl.rho_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, r, rfl, List.ext_getElem (by simp) fun i h1 h2 => Fin.ext ?_, k2.trans ⟨fun p k => p k k.2, fun p k _ => p k⟩⟩
      have hi : i < 32 := by simpa using h2
      have := k1 ⟨i, hi⟩ hi
      rw [getElem!_pos _ _ (by simpa using hi)] at this
      rw [List.getElem_ofFn, ← this]
      simp [bytes]
  refine WP.spec_bind l0 ?_
  rintro ⟨_, small⟩ ⟨r, rfl, k1, k2⟩
  simp only [Std.uncurry_apply_pair]
  by_cases c : ∀ b, (Key.atZero 32 ps b).val < 256
  swap
  · rw [if_neg fun e => c (k2.1 e), if_neg c, show y'.view = y.view ++ [.sealed ps] from hy ▸ rfl, List.getLast?_concat]
    exact (spec_ok _).2 rfl
  simp only [if_pos c, ← yr] at st ⊢
  rw [if_pos (k2.2 c), tailT]
  simp only [s1, true_and, firsts (β := Unit)]
  refine WP.spec_bind (Mldsa.try_expand_a_spec key.SET r) ?_
  rintro ⟨A, whole⟩ ⟨-, a1, a2⟩
  rw [show Mldsa.par key.SET = Fips204.ml65 by simp [key.SET]; rfl, k1] at a1
  simp only [Std.uncurry_apply_pair]
  have ex : expand y'.rho = none ↔ ¬ whole = true := by rw [a1, expand, Option.map_eq_none_iff, Option.not_isSome_iff_eq_none]
  split
  swap
  · rw [if_pos (ex.2 ‹_›)]; exact (spec_ok _).2 rfl
  have ne : expand y'.rho ≠ none := fun e => ex.1 e ‹_›
  rw [if_neg ne]
  obtain ⟨M, eM⟩ := Option.isSome_iff_exists.1 (a1.1 ‹_›)
  have iM : Mldsa.IsMatrix A M := by
    have e : key.SET = .MlDsa65 := by simp [key.SET]
    rw [e, k1] at a2
    exact a2 M eM
  have gM : (expand y'.rho).getD 0 = Fips204.toMat M := by rw [expand, eM]; rfl
  step as ⟨s, u1, u2⟩
  have hs1 : Holds s.val (ofFn o.s1) := by
    have := hs.slice 0 1280
    rw [List.drop_zero, List.drop_zero, List.take_left' List.length_ofFn] at this
    rwa [u1, List.slice, List.drop_zero, Nat.sub_zero, n1]
  refine WP.spec_bind (hA A M s o.s1 iM hs1) fun t ht => ?_
  have l1 : keygen.Party.impl.rho_loop1 ⟨0#usize, key.N2⟩ x.s t ⦃ t' =>
      Holds t'.val (ofFn (Gyre.Circuit.matAct (Fips204.toMat M) o.s1 + o.s2)) ⦄ := by
    generalize Gyre.Circuit.matAct (Fips204.toMat M) o.s1 = u at ht
    unfold keygen.Party.impl.rho_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.length = 1536 ∧ ∀ i : Fin (6 * 256),
      Is v.val[i.val]! (if i.val < k then u i + o.s2 i else u i)) _ _ _ _ (by simp) ⟨ht.len, fun i => by simpa using ht.ofFn_get i⟩ ?_ ?_
    · rintro i it it' v hi e ⟨k1, k2⟩
      simp only [keygen.Party.impl.rho_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with vec_get v i (by omega) as ⟨p, hp⟩
      step as ⟨k, hk⟩
      step with vec_get x.s k (by omega) as ⟨q, hq⟩
      have a := k2 ⟨i.val, by omega⟩
      rw [if_neg (lt_irrefl _), ← hp] at a
      have b : Is q (o.s2 ⟨i.val, by omega⟩) := by
        have := (hs.slice 1280 1536)
        rw [List.drop_left' List.length_ofFn, List.take_of_length_le List.length_ofFn.le] at this
        have := this.ofFn_get ⟨i.val, by omega⟩
        rwa [getElem!_pos _ _ (by rw [List.length_take, List.length_drop]; dsimp only; omega), List.getElem_take, List.getElem_drop,
          ← getElem!_pos _ _ (by dsimp only; omega), show 1280 + i.val = k.val by omega, ← hq] at this
      step with add_is a b as ⟨s, hs⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, by simp [hback, k1], fun c => ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega)]
      split_ifs with p1 p2 p2
      · rw [show c = ⟨i.val, by omega⟩ from Fin.ext p1]
        exact hs
      · omega
      · have := k2 c; rwa [if_pos (by omega)] at this
      · have := k2 c; rwa [if_neg (by omega)] at this
    · rintro it it' v e ⟨k1, k2⟩
      simp only [keygen.Party.impl.rho_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, holds_ofFn k1 fun i => by have := k2 i; rwa [if_pos (by have := i.2; omega)] at this⟩
  refine WP.spec_bind l1 fun t1 ht1 => ?_
  rw [← gM] at ht1
  have mv : ∀ {s q}, Helping O w y' { x with dg := d, rho := r, step := s, sealed := q } j :=
    hy ▸ h.moved rfl rfl rfl rfl rfl rfl hd rfl rfl rfl rfl rfl rfl rfl
  refine spec_mono (seal_spec hX _ _ mv.steady mv.linked.lasts mv.dg ht1 (by rw [List.length_ofFn]; norm_num)) ?_
  rintro ⟨_, _⟩ ⟨m, rfl, f1, rfl⟩
  rw [show keygen.T_STAGE.val = 1 by simp [keygen.T_STAGE]] at f1
  refine ⟨f1, ?_⟩
  subst hy
  exact Rel.of_middle hp ⟨j, o, mv, ha, dr, hs, hr, s1, st, ht1, k1, ne⟩
end Refine.GyreHelpedBatch
