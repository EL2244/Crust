import Gyre.Async.Proof.Keys.Map
import Gyre.Async.Quantum.Proof.Hashed.MapDef
open Gyre.Async.Coupling Gyre.Async.Digests Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Map
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
open Gyre.Async.Base.Luck (IsChain)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {T : Finset (In (V L))} {E : Coupling.Env L} {C b} {wit : Wit L}
  {a : Coin.Prog (Call (V L)) Call.Reply Forgery} {d : Forgery} {w w' : Wide I T}

structure Given (E : Coupling.Env L) (I : Idx L) (T : Finset (In (V L))) (C b) (wit : Wit L)
    (a : Coin.Prog (Call (V L)) Call.Reply Forgery) : Prop where
  (lifts : Lifts L) (lifting : Lifting L) (follows : Follows L) (fixed : Fixed L)
  (fit : E.Fit) (plain : Base.Plain a) (caught : Caught E.p E.u I.H wit) (roomy : Roomy E I T C b)
  (calls : a.Calls (· matches .act ..) b) (within : ∀ w : Wide I T, Within C (maskK E w) a (.init, []))
variable (G : Given E I T C b wit a) (hw : ¬ Bad w wit (evalQ (maskK E w) d a (.init, [])).2.2)
include G
theorem fit' : (pair E w a d).E.Fit := ⟨G.fit.ok, G.fit.binds⟩
theorem room : let Z := pair E w a d; (∀ x ∈ (Z.S.at' Z.n).2, x ∈ T ∧ ∀ x', Alike x x' → x' ∈ T) ∧
    Enough Z.E I Z.a ∧ Covers Z.E I Z.a ∧ CoversSim Z.E I Z.a :=
  have h := G.roomy.all w _ (trace_mem a _ (G.within w)) (trace_length a _ _ G.calls)
  ⟨h.1, h.2 _⟩
include hw
theorem playedScene_ok : (playedScene E w a).Ok ∧ (playedScene E w a).cN.NoLuck ((playedScene E w a).N (playedScene E w a).last) := by
  rw [mask_end a d G.plain] at hw
  have h : (playedScene E w a).Ok := ⟨G.fit.ok, G.fit.binds, lies_inField _ _, fun e => hw (.inl e)⟩
  exact ⟨h, G.caught _ rfl rfl rfl h fun D' hD x e => hw (.inr ⟨D', hD, x, e⟩)⟩
theorem real_end : let Z := pair E w a d; (realAt Z.E Z.ω Z.a Z.m).st = Z.S.N Z.S.last ∧ Fine Z.E Z.ω Z.a Z.m := by
  intro Z
  have lt (x) : w.1.ς x < 2 ^ 256 := (table I.R w.1.1.2.2.2.2.1 x).2
  obtain ⟨h1, h2⟩ := (room (d := d) (w := w) G).2.2.1 Z.ω.τ Z.S.τN Z.ω.υ Z.S.υN w.1.ς w.1.ς w.1.π w.1.π
    (fun x hx => (over_tabs.1 x hx).symm) (fun x hx => (over_tabs.2 x hx).symm) (fun _ _ => rfl) (fun _ _ => rfl) lt lt Z.m
  have e : (realAt Z.E Z.ω Z.a Z.m).st = Z.S.N Z.S.last :=
    (congrArg Cfg.st h1).symm.trans ((G.lifts _ (playedScene_ok G hw).1).1 _ Z.f Z.n le_rfl)
  refine ⟨e, h2.1 ?_, fun j _ x hx => ?_⟩
  · exact (show Z.S.N Z.S.last = _ from e.symm) ▸ (playedScene_ok G hw).2
  · obtain ⟨_, rfl⟩ := script_head _ _ _ _ _ x hx
    exact id
theorem linked : let Z := pair E w a d
    Linked Z.E Z.ω Z.ω' (realAt Z.E Z.ω Z.a Z.m).st (made Z.E Z.ω Z.a Z.m) Z.Δ :=
  linked_of (fit' G) (plain_script _ _) (room G).2.1 (real_end G hw).2
omit G hw in
theorem hid_veiled {x} (h : Hid E w (.hash x)) : Veiled E.p x := by
  cases x <;> first | exact h.elim | skip
  · exact ⟨h.2.2.1, h.2.2.2.1⟩
  · exact h.1
theorem leaf_hid {lf n y} (hD : (.leaf lf n, y) ∈ (playedScene E w a).D) (hv : Hidden E.p lf) : Hid E w (.hash (.leaf lf n)) := by
  have ok := (playedScene_ok G hw).1
  have l := G.lifting _ ok
  have := Keep.inj_of l.rel
  obtain ⟨x, hx, Hd, key, item, hm, lf', hl, e, -⟩ := (G.lifts _ ok).2.2.1 lf n y hD hv
  obtain ⟨s, b, i, l', h', part, frag⟩ := lf
  obtain ⟨rfl, rfl, hpt⟩ : b = Hd.b ∧ i = positionOf x s ∧
      (s.f ≤ 128 → nodes.interp (List.range (s.f + 1)) (key.getD · 0) h' = part) := by
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hl
      obtain rfl : h' = h := congrArg Leaf.h e
      exact ⟨congrArg Leaf.b e, congrArg Leaf.i e, fun _ => (congrArg Leaf.part e).symm⟩
    · obtain rfl := List.mem_singleton.1 hl
      obtain rfl : h' = 0 := congrArg Leaf.h e
      refine ⟨congrArg Leaf.b e, congrArg Leaf.i e, fun hf => ?_⟩
      rw [show part = key.headD 0 from congrArg Leaf.part e, interp_node nodes List.nodup_range
        (fun n hn => (Nat.le_of_lt_succ (List.mem_range.1 hn)).trans (hf.trans (by decide))) _ (List.mem_range.2 (Nat.succ_pos _))]
      cases key <;> rfl
  dsimp only at hm
  have hx1 : (playedScene E w a).O.proc x ∈ ((playedScene E w a).O.state (playedScene E w a).last).procs := List.mem_map_of_mem hx
  have X := here_of_reach (rel (t := (playedScene E w a).t) l.blind) (l.reach _ le_rfl) hx1
  have ins := inside (ω := (pair E w a d).ω) (a := (pair E w a d).a) (fit' (d := d) (w := w) G) (pair E w a d).m
  have hI := Dealing.inv_reach (Env.good (fit' G)).1 ins.reach
  rw [(real_end G hw).1] at ins hI
  have hy := List.mem_map_of_mem (f := (mv (playedScene E w a).q (playedScene E w a).t).proc) hx1
  obtain ⟨j, sh, ks, k1, k2, k3, -⟩ := hI.facts _ hy _ (List.mem_map_of_mem (List.mem_map_of_mem hm))
  have k4 := (ins.dealt _ _ _ _ ⟨_, hy, ⟨sh, k1⟩, k2⟩).1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (show (Proc.joinedAt _ s).isSome from List.findSome?_isSome_iff.2 ⟨_, k1, by simp⟩)
  obtain rfl : z.1 = j := ((hI.once _ hy).2 _ _ _ _ _ (Opening.joinedAt_mem hz) k1).1
  rw [joinedAt_proc] at hz
  have mo := X.ok s z hz
  replace hpt := hpt (mo.2.1.le.trans mo.1)
  have st := X.position s z hz
  rw [Keep.joinedAt_proc] at hz
  have e0 : positionOf x s = z.1 := by simp [positionOf, hz]
  have hp : E.p.pair s z.1 l' := e0 ▸ hv.1
  have e2 : Ctx.keyOf (keys (shifted E w.1).τ s Hd.b z.1) l' =
      key.mapIdx fun n v => v + E.p.lag s n • -diag (w.1.τ (.offset s Hd.b z.1 l') 0) := by
    have e1 : keys (pair E w a d).ω.τ s Hd.b z.1 = keys (shifted E w.1).τ s Hd.b z.1 := by
      simp only [keys, show ∀ s b i l, (pair E w a d).ω.τ (.key s b i l) = _ from fun _ _ _ _ => over_tau id]
    refine (congrArg (Ctx.keyOf · l') (k4.trans e1)).symm.trans (k3.symm.trans ?_)
    rw [← t_other (E := E) (l := (playedScene E w a).l) (x := .offset s Hd.b z.1 l') id]
    exact (congrArg (fun n => Mv.key _ s Hd.b n l' key) st).trans (if_pos ((at_iff first_cor).2 ⟨mo, hp⟩))
  have len : key.length = s.f + 1 := by
    obtain ⟨q, hq, -⟩ := (Option.any_eq_true _ _).1 (hp l' (by simp))
    have b1 : l' - 1 < s.n := by
      simp only [Sid.party, Committee.party] at hq
      split at hq
      · cases hq
      · exact (List.getElem?_eq_some_iff.1 hq).1
    simpa [Ctx.keyOf, keys, Sid.positions, List.getD_eq_getElem?_getD, b1] using (congrArg List.length e2).symm
  refine ⟨mo.1, mo.2.1, hv.1, hv.2, ?_⟩
  dsimp only
  rw [e0, e2, shifted_tau (by simp), interp_congr nodes (v' := fun n => key.getD n 0 + E.p.lag s n •
    -diag (w.1.τ (.offset s Hd.b z.1 l') 0)) fun n hn => by simp [List.getD_eq_getElem?_getD, len, List.mem_range.1 hn],
    interp_add, lag_interp (p := E.p) mo List.nodup_range List.length_range
      fun n hn => by have := List.mem_range.1 hn; have := mo.2.1; omega, smul_neg, neg_add_cancel_right]
  exact hpt.symm
theorem veiled_hid {x} (hx : x ∈ ((playedScene E w a).at' (playedScene E w a).l.length).2) (hv : Veiled E.p x) :
    Hid E w (.hash x) ∧ Orb (pre E w a d).moved T x := by
  have hD : (x, w.h x) ∈ (playedScene E w a).D := by
    simp only [Scene.D, Link.graph, List.mem_toFinset]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  have hT := ((room (d := d) (w := w) G).1 x hx).2
  cases x <;> first | exact hv.elim | skip
  · rename_i lf n
    refine ⟨leaf_hid G hw hD hv, {y | Alike (.leaf lf n) y}, ⟨rfl, rfl⟩, hT, fun y hy => ?_⟩
    · cases y <;> first | exact hy.elim | skip
      rename_i lf' _
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := leaf_names (m := mv (playedScene E w a).q (playedScene E w a).t) lf'
      refine ⟨Eq.trans hy.1 ?_, hy.2⟩
      simp only [Leaf.mk.injEq, true_and]
      exact ⟨n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm⟩
  · rename_i y e
    obtain ⟨s, st, j, k⟩ := y
    have h1 := ((G.lifts _ (playedScene_ok G hw).1).2.2.2 s st j k e _ hD hv).1
    refine ⟨⟨hv, h1⟩, {z | Alike (.vec (s, st, j, k) e) z}, ⟨rfl, rfl, .inl rfl⟩, hT, fun z hz => ?_⟩
    cases z <;> first | exact hz.elim | skip
    obtain ⟨rfl, h2, h3⟩ := hz
    refine ⟨rfl, h2.trans (Both.Move₂.vec_length ..).symm, ?_⟩
    simp only [Both.Move₂.entry]
    split_ifs
    · rw [show ((pre E w a d).E.move (pre E w a d).ω (pre E w a d).Δ).salt s st j k = e.2 from h1.symm]
      rcases h3 with h3 | h3 <;> rw [h3]
      · exact .inr (Equiv.swap_apply_left ..)
      · exact .inl (Equiv.swap_apply_right ..)
    · exact h3
theorem pair_ok : (pair E w a d).Ok where
  ok := (playedScene_ok G hw).1
  hash := rfl
  tabs := ⟨over_tabs.1, over_tabs.2, rfl, rfl⟩
  covers := (room G).2.2
  luck := (playedScene_ok G hw).2
  linked := linked G hw
  open' x hx := (build_h x).trans (if_neg fun h => hx (hid_veiled h))
  veiled x hx hv := by
    obtain ⟨h1, h2⟩ := veiled_hid G hw hx hv
    refine (push_moved (moved_inj (pre E w a d)) (fun x => if Hid E w (.hash x.1) then w.2.1 x else w.2.2.1 x) h2).trans ?_
    show _ = table T w.2.1 x
    simp only [table, h2.mem, dif_pos, h1, if_true]
  lies := lies_inField _ _
  keys _ _ _ _ := (build_tau id).trans (if_neg id)
  streams _ _ _ _ _ _ h := (build_tau id).trans (if_neg fun k => h k.1)
theorem runs : evalQ (simK E (psi E w a d)) d a (rec0, ist0) =
      ((pair E w a d).f, (pair E w a d).at' (pair E w a d).n) ∧
    trace (simK E (psi E w a d)) a (rec0, ist0) = (pair E w a d).S.l := by
  have hF := (G.follows I _ (pair_ok G hw)).1
  have k := twin (k' := simK E (psi E w a d)) (z := (playedScene E w a).at') (z' := (pair E w a d).at') (l := (playedScene E w a).l)
    (fun x j hx => ⟨mask_stage.1 x j hx, ?_⟩) (fun j y hy => ⟨congrArg Prod.snd (mask_stage.2 j y hy), ?_⟩)
    d a G.plain 0 (Nat.zero_le _) rfl
  · exact ⟨k.1, k.2.2⟩
  · cases x with
    | stream s b i l key v =>
      refine Prod.ext ((build_tau id).trans ?_) rfl
      unfold maskK
      by_cases h : Hid E w (.stream s b i l key v)
      · rw [if_pos h, if_pos (show HidS E w (.stream s b i l key v) from h)]; rfl
      · rw [if_neg h, if_neg (show ¬ HidS E w (.stream s b i l key v) from h)]
        refine ((linked G hw).rest _ fun s' b' i' l' u' hp e => h ?_).trans ((over_tau id).trans (shifted_tau (by simp)))
        cases e
        exact ⟨hp, congrFun (congrFun (congrFun (congrFun (hid_congr (τ := (shifted E w.1).τ)
          ⟨fun _ _ _ _ => over_tau id, fun _ _ _ _ => over_tau id⟩) _) _) _) _⟩
    | hash x =>
      refine Prod.ext ((build_h x).trans ?_) rfl
      unfold maskK
      split_ifs <;> rfl
    | fips x =>
      rw [maskK, if_neg (show ¬ Hid E w (.fips x) from id)]
      rfl
    | act => cases hx
  · refine Prod.ext ((hF j y hy).trans (congrArg Prod.fst (mask_stage.2 j y hy)).symm) ?_
    unfold Pairing.at'
    rw [List.take_add_one, show (pair E w a d).S.l[j]? = some y from hy, Option.toList_some, List.foldl_append]
    rfl
theorem pays {test} (ht : Allowed test) (h : realPay E w test (evalQ (maskK E w) d a (.init, [])).1
    (evalQ (maskK E w) d a (.init, [])).2.1) : simPay E (psi E w a d) test (pair E w a d).f ((pair E w a d).at' (pair E w a d).n).2 := by
  obtain ⟨e, hF⟩ := real_end G hw
  rw [mask_end a d G.plain] at h
  obtain ⟨f, h1, h2⟩ := carry ht (fit' G) (linked G hw) (rel_all (fit' G) (plain_script _ _) hF (linked G hw) _ le_rfl)
    ⟨_, script_end _ _ _ _, hF.luck, by
      rw [Keyed.keysIn_held (Env.good (fit' G)).1 (inside (fit' G) _).reach hF.luck, e]
      exact (Keyed.keys_same.trans (Keyed.keys_lift (G.lifting _ (playedScene_ok G hw).1) _)).symm ▸ h⟩
  obtain rfl : (pair E w a d).f = f := Coin.Prog.ret.inj ((script_end _ _ _ _).symm.trans h1)
  rw [(G.follows I _ (pair_ok G hw)).2]
  exact h2
end Gyre.Async.Hashed.Map
