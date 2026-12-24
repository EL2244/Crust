import Refine.GyreHelpedBatch.Proof.Play.BatchMoves
/-! # A message as the answer to a node -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {ω : Table c.p lock} {n : ℕ} {pk : Rho × Vec 6 Fq} {g : F11} {T : Tab c} {s s' : Rec c} {e : Entry c} {k : Book c}
  {O' : Oracles} {b : Bytes}
/-- The helper's part under the matrix of its key. -/
abbrev partOf (key : Keys c) (pk : Rho × Vec 6 Fq) (e : Entry c) := e.part key (GyreHelped.expand pk.1)
theorem Up.node (h : Up O key ω n pk s e) (sv : Serves O key ω n e O') : e.y.node O' (partOf key pk e) = nodeOf O key ω pk e :=
  let ⟨hj, hc⟩ := counted_of h.reach h.proc; sv.node hj hc pk
theorem part_me (A) : (e.part key A).me = e.j := rfl
theorem part_key (A) : (e.part key A).key = fun a => ofFn (key e.r (.inl e.j) (.inl a)) := rfl
theorem mac_eq (hs : O'.short = O.short) (y : Helper c.g) (A i j st) : y.mac O' (e.part key A) i j st = y.mac O (e.part key 0) i j st := by
  rw [Helper.mac, Helper.mac, hs, part_me, part_me, part_key, part_key]
theorem route_eq (hs : O'.short = O.short) (y : Helper c.g) (A v st) : y.route O' (e.part key A) v st = y.route O (e.part key 0) v st := by
  rw [Helper.route, Helper.route, part_me, part_me]; simp only [mac_eq hs]
theorem stage_like {g : Geometry} {α β S : Type} {f : Fq → S} {φ : α → β} (y : Helper g) {a a' : Plan g.κ Fq α} (h : a.map f φ = a'.map f φ) :
    y.echoStage a = y.echoStage a' := by
  cases a <;> cases a' <;> simp only [Plan.map, reduceCtorEq] at h <;> try rfl
  rename_i x x'
  replace h := Plan.echo.inj h
  cases x <;> cases x' <;> simp only [Plan.map, reduceCtorEq] at h <;> rfl
theorem shows_like {S : Type} {f : Fq → S} {x x' : List (Show Fq)} (h : x.map (Show.map f) = x'.map (Show.map f)) :
    x.length = x'.length ∧ x.map (·.pairs.length) = x'.map (·.pairs.length) := by
  refine ⟨by simpa using congrArg List.length h, ?_⟩
  have := congrArg (List.map fun z : Show S => z.pairs.length) h
  simpa [List.map_map, Function.comp_def, Show.map] using this
theorem lists_like {S : Type} {f : Fq → S} {x x' : List (Fq × ℕ)} (h : x.map (Prod.map f id) = x'.map (Prod.map f id)) :
    x.length = x'.length ∧ ∀ i, (x.getD i (0, 0)).2 = (x'.getD i (0, 0)).2 := by
  refine ⟨by simpa using congrArg List.length h, fun i => ?_⟩
  have := congrArg (fun l : List (S × ℕ) => (l.map (·.2)).getD i 0) h
  simp only [List.map_map, Function.comp_def, Prod.map_snd, id] at this
  rwa [show (0 : ℕ) = ((0, 0) : Fq × ℕ).2 from rfl, List.getD_map, List.getD_map] at this

/-- The MACs of `O'` differ from the given ones at their inputs, and are those of `O` if none is given. -/
def Forges (O O' : Oracles) (l : List (Inp × Bytes)) : Prop :=
  (∀ z ∈ l, ofFn (O'.short z.1.1 z.1.2) ≠ z.2) ∧ (l = [] → O'.short = O.short)
/-- What a message does: the process follows, and so does the specification under each serving oracle. -/
def Heard (O : Oracles) (key : Keys c) (ω : Table c.p lock) (n : ℕ) (pk : Rho × Vec 6 Fq) (s s' : Rec c) (e : Entry c) (b : Bytes) :
    Except (Abort × List (Inp × Bytes)) (Entry c) → Prop
  | .ok e' => ∃ y', e' = { e with y := y' } ∧ y'.rid = e.y.rid ∧ y'.stage = e.y.stage ∧ Up O key ω n pk s' e' ∧ Moved n s s' [] ∧
      ∀ O', Serves O key ω n e O' → O'.short = O.short → e.y.hear O' (partOf key pk e) b = .ok y'
  | .error a => s' = s ∧ (∀ z ∈ a.2, z.2.length = 32 ∧ ∀ z' ∈ a.2, z'.1 = z.1 → z'.2 = z.2) ∧ ∀ O', Serves O key ω n e O' →
      Forges O O' a.2 → e.y.hear O' (partOf key pk e) b = .error a.1
theorem heard_error {a : Abort} {r} (d : Did g ω T (pure (.error (a, []))) s r s')
    (sp : ∀ O', Serves O key ω n e O' → e.y.hear O' (partOf key pk e) b = .error a) : Heard O key ω n pk s s' e b r := by
  obtain ⟨rfl, rfl⟩ := did_pure.1 d
  exact ⟨rfl, by simp, fun O' sv _ => sp O' sv⟩
theorem absorb_eq (sv : Serves O key ω n e O') (y : Helper c.g) : y.absorb O' b = y.absorb O b := by
  unfold Helper.absorb; rw [sv.common]

theorem hear_spec [Wide] (h : Up O key ω n pk s e) (he : ∀ a rid V, (a, Said.echo rid V) ∈ s.said ↔ (a, rid, V) ∈ k.echoes)
    (ho : ∀ v f, nodeOf O key ω pk e = .list v f → e.own = v.map (·.1))
    (hm : (∃ f, nodeOf O key ω pk e = .echo f) → (e.j, Said.echo e.rid e.y.view) ∈ s.said) {r} (d : Did g ω T (hear O key n e k b) s r s') :
    Heard O key ω n pk s s' e b r := by
  have lk := like (O := O) (key := key) (ω := ω) (pk := pk) e
  have st := stage_like e.y lk
  unfold hear at d
  dsimp only at d
  generalize e.blank O key = K at d lk st
  have other (hK : ∀ O', Serves O key ω n e O' → e.y.hear O' (partOf key pk e) b = .error .Step)
      (d : Did g ω T (pure (.error (.Step, []))) s r s') := heard_error (b := b) d hK
  cases K with
  | take x =>
    obtain ⟨x', hn, -⟩ := Plan.map_eq_take lk
    dsimp only at d
    generalize hr : readDelivery _ b = R at d
    rcases R with _ | ⟨v, t⟩
    · exact heard_error d fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]
    · obtain ⟨e', d1, rfl⟩ := did_map.1 d
      obtain ⟨rfl, u, m⟩ := h.take hn d1
      exact ⟨_, rfl, rfl, rfl, u, m, fun O' sv _ => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]⟩
  | echo x =>
    obtain ⟨x', hn, hx⟩ := Plan.map_eq_echo lk
    have main (len : Fin c.M → ℕ) (next : Entry c → (Fin c.M → List Fq) → Moves c (Entry c)) (f : (Fin c.M → List Fq) → Helper c.g)
        (spec : ∀ O', Serves O key ω n e O' → ∀ R, readDelivery len b = R → e.y.hear O' (partOf key pk e) b = R.elim (.error .Malformed) fun p =>
          if ∀ i, i ≠ e.j → p.2 i = e.y.mac O' (partOf key pk e) i e.j (e.y.echoStage (.echo x)) then .ok (f p.1) else .error .Echo)
        (go : ∀ s₁ v e', Up O key ω n pk s₁ { e with y := e.y.after [.echoed] } → Did g ω T (next { e with y := e.y.after [.echoed] } v) s₁ e' s' →
          e' = { e with y := f v } ∧ (f v).rid = e.y.rid ∧ (f v).stage = e.y.stage ∧ Up O key ω n pk s' e' ∧ Moved n s₁ s' [])
        (d : Did g ω T (match readDelivery len b with
          | some (v, t) => if (∀ i, i ≠ e.j → t i = e.y.mac O (e.part key 0) i e.j (e.y.echoStage (.echo x))) ∧
                ∀ a ∉ c.Ch, (a, e.rid, e.y.view) ∈ k.echoes then
              do let _ ← move (.pass (.inl n)); .ok <$> next { e with y := e.y.after [.echoed] } v
            else pure (.error (.Echo, ((List.finRange c.M).filter fun a => a ∉ c.Ch ∧ (a, e.rid, e.y.view) ∉ k.echoes).map fun a =>
              ((label "echo", [(e.part key 0).key a, e.y.rid, le 4 a, le 4 e.j, le 4 (e.y.echoStage (Plan.echo x)), e.y.dg]), t a)))
          | none => pure (.error (.Malformed, []))) s r s') : Heard O key ω n pk s s' e b r := by
      generalize hr : readDelivery len b = R at d
      replace spec := fun O' sv => spec O' sv R hr
      rcases R with _ | ⟨v, t⟩
      · exact heard_error d spec
      dsimp only [Option.elim] at d spec
      split_ifs at d with ok
      · obtain ⟨_, s₁, d1, d2⟩ := did_bind.1 d
        obtain ⟨e', d3, rfl⟩ := did_map.1 d2
        obtain ⟨u, m⟩ := h.pass hn (fun a ha => (he _ _ _).2 (ok.2 a ha)) d1
        obtain ⟨rfl, f1, f2, u', m'⟩ := go _ _ _ u d3
        exact ⟨_, rfl, f1, f2, u', m.trans m', fun O' sv hs => by
          rw [spec O' sv, if_pos fun i hi => (ok.1 i hi).trans (mac_eq hs ..).symm]⟩
      · obtain ⟨rfl, rfl⟩ := did_pure.1 d
        refine ⟨rfl, fun z hz => ?_, fun O' sv bad => ?_⟩
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
          refine ⟨(readDelivery_some hr a).2, fun z' hz' same => ?_⟩
          obtain ⟨a', -, rfl⟩ := List.mem_map.1 hz'
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at same
          rw [Fin.ext (le4_inj (helper_lt _) (helper_lt _) same.2.1)]
        rw [spec O' sv, if_neg fun all => ?_]
        by_cases said : ∀ a ∉ c.Ch, (a, e.rid, e.y.view) ∈ k.echoes
        · refine ok ⟨fun i hi => (all i hi).trans (mac_eq (bad.2 ?_) ..), said⟩
          rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
          exact fun a _ ha => (of_decide_eq_true ha).2 (said a (of_decide_eq_true ha).1)
        · push Not at said
          obtain ⟨a, ha, no⟩ := said
          have ne : a ≠ e.j := fun z => no (z ▸ (he _ _ _).1 (hm ⟨_, hn⟩))
          refine bad.1 _ (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true ⟨ha, no⟩⟩, rfl⟩) ?_
          rw [all a ne, Helper.mac, if_neg (show ¬ a = (partOf key pk e).me from ne)]
          rfl
    have plain (nt : ∀ z, x ≠ .take z) (d) := main 0 (fun e' _ => pure e') (fun _ => e.y.after [.echoed]) (fun O' sv R hr => by
        unfold Helper.hear
        dsimp only
        rw [h.node sv, st, hn]
        cases x' <;> first
          | (obtain ⟨z, hz, -⟩ := Plan.map_eq_take hx; exact absurd hz (nt z))
          | (dsimp only; erw [hr]; rcases R with _ | ⟨v, t⟩ <;> rfl))
      (fun s₁ v e' u d => by
        obtain ⟨rfl, rfl⟩ := did_pure.1 d
        exact ⟨rfl, rfl, rfl, u, .refl u.proc⟩) d
    cases x with
    | take z =>
      obtain ⟨z', rfl, -⟩ := Plan.map_eq_take hx.symm
      refine main _ (fun e' v => e'.taken O key n v) (fun v => { e.y.after [.echoed, .taken] with got := e.y.got ++ [v] }) (fun O' sv R hr => ?_)
        (fun s₁ v e' u d => ?_) d
      · unfold Helper.hear
        dsimp only
        rw [h.node sv, st, hn]
        dsimp only
        erw [hr]
        rcases R with _ | ⟨v, t⟩ <;> rfl
      · have l2 := node_skel' (O := O) (key := key) (ω := ω) (pk := pk) { e with y := e.y.after [.echoed] }
        rw [show (skel c e.t).run (e.y.after [.echoed]).view = ((skel c e.t).run e.y.view).after .echoed from Plan.run_concat .., ← node_skel', hn] at l2
        obtain ⟨z'', hn', -⟩ := Plan.map_eq_take l2
        obtain ⟨rfl, u', m⟩ := u.take hn' d
        exact ⟨by simp [Helper.after], rfl, rfl, u', m⟩
    | _ => exact plain (fun _ => nofun) d
  | «show» x f =>
    obtain ⟨x', f', hn, hx, -⟩ := Plan.map_eq_show lk
    obtain ⟨l1, l2⟩ := shows_like hx
    dsimp only at d
    rw [l1, l2] at d
    generalize hr : readLanes c.k x'.length b = R at d
    rcases R with _ | o
    · exact heard_error d fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]
    · obtain ⟨_, s₁, d1, d2⟩ := did_bind.1 d
      obtain ⟨rfl, rfl⟩ := did_pure.1 d2
      obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.1 (id hr)
      obtain ⟨u, m⟩ := h.shown hn o'.2 (e.y.absorb O b).dg (e.y.pairs + (x'.map (·.pairs.length)).sum) d1
      exact ⟨_, rfl, rfl, rfl, u, m, fun O' sv _ => by
        unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]; dsimp only; rw [absorb_eq sv]⟩
  | list x f =>
    obtain ⟨x', f', hn, hx, -⟩ := Plan.map_eq_list lk
    obtain ⟨l1, l2⟩ := lists_like hx
    dsimp only at d
    simp only [l1, l2] at d
    have ow := ho _ _ hn
    generalize hr : readLists c.M x'.length b = R at d
    rcases R with _ | L
    · exact heard_error d fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]
    dsimp only at d
    split_ifs at d with h1 h2
    · exact heard_error d fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]; exact if_pos (ow ▸ h1)
    · obtain ⟨_, s₁, d1, d2⟩ := did_bind.1 d
      obtain ⟨rfl, rfl⟩ := did_pure.1 d2
      obtain ⟨u, m⟩ := h.lists hn ⟨readLists_length hr, (not_not.1 h1).trans ow, h2⟩ (e.y.absorb O b).dg d1
      exact ⟨_, rfl, rfl, rfl, u, m, fun O' sv _ => by
        unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]
        exact (if_neg (ow ▸ h1)).trans ((if_pos h2).trans (by rw [absorb_eq sv]))⟩
    · exact heard_error d fun O' sv => by
        unfold Helper.hear; dsimp only; rw [h.node sv, hn]; dsimp only; erw [hr]; exact (if_neg (ow ▸ h1)).trans (if_neg h2)
  | deal _ _ _ => obtain ⟨_, hn, -⟩ := Plan.map_eq_deal lk; exact other (fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]) d
  | coin _ _ => obtain ⟨_, hn, -⟩ := Plan.map_eq_coin lk; exact other (fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]) d
  | sealed _ _ => obtain ⟨_, _, hn, -⟩ := Plan.map_eq_sealed lk; exact other (fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]) d
  | pass _ => obtain ⟨_, hn, -⟩ := Plan.map_eq_pass lk; exact other (fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, hn]) d
  | stop => exact other (fun O' sv => by unfold Helper.hear; dsimp only; rw [h.node sv, Plan.map_eq_stop lk]) d
end Refine.GyreHelpedBatch.Play
