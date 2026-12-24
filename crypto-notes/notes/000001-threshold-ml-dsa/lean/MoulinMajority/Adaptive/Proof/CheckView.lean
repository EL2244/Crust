import MoulinMajority.Adaptive.Proof.CheckHost
import MoulinMajority.Adaptive.Proof.CheckViewA
import MoulinMajority.Adaptive.Proof.SaneNamed
/-! # How the view follows the game -/
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z z' : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a b : PrepRun G} {k : PreCommit G (PrepResult G)}

theorem view_init (hS : S.Ok) : S.Sane (view S Stand.init) := by
  let _ := Bad.of S.C
  have e : view S Stand.init = World.empty := by simp [view, Stand.init, GameState.init, World.empty]
  rw [e]
  exact (keeps G Task.plan hS.ok (planned G hS.ok)).1
theorem owned_bump (hT : (z.w.tables.lookup S.I).isSome) (hD : S.Inner D) (hs : a.transcript.sid = some S.I) {j : Party G}
    (hj : a.party ∉ S.crew ∨ j ∉ S.crew) : (owned (bump z S.I D) a).streams j = (owned z a).streams j := by
  let _ := Bad.of S.C
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hT
  simp only [owned, World.own, corrupt_of, bump, World.bump, Stand.fallen, hs, Option.bind_some, hT, Stop.lookup_map_eq D _ hT,
    Option.getD_some, Pi.add_apply, hD _ _ hj, hD _ _ hj.symm, add_zero]
theorem view_bump (hT : (z.w.tables.lookup S.I).isSome) (hD : S.Inner D) : view S (bump z S.I D) = (view S z).bump S.I D := by
  let _ := Bad.of S.C
  have key {i j : Party G} (hj : j ∉ S.crew) : keys S (bump z S.I D) i j = keys S z i j := by
    show ((z.w.runs.find? _).elim 0 fun b => (owned (bump z S.I D) b).streams) j = ((z.w.runs.find? _).elim 0 fun b => (owned z b).streams) j
    generalize e : z.w.runs.find? _ = o
    cases o with
    | none => rfl
    | some b =>
      have := List.find?_some e
      exact owned_bump hT hD (of_decide_eq_true this).2 (.inr hj)
  have tab : table S (bump z S.I D) = table S z + D := by
    obtain ⟨T, hT'⟩ := Option.isSome_iff_exists.1 hT
    have e : (bump z S.I D).w.tables.lookup S.I = some (T + D) := Stop.lookup_map_eq D _ hT'
    funext i j
    simp only [table, e, hT', Option.getD_some, Pi.add_apply]
    split_ifs with h1 h2 h3
    · rfl
    · have hj : j ∉ S.crew := fun q => h1 ⟨h2, q⟩
      rw [key hj, hD i j (.inr hj), add_zero]
    · rw [key h2, hD i j (.inl h2), add_zero]
    · rw [hD i j (.inl h2), add_zero]
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  · show z.w.runs.mapIdx _ = z.w.runs.mapIdx _
    congr 1
    funext n y
    unfold seen
    refine if_ctx_congr Iff.rfl (fun q => if_ctx_congr Iff.rfl (fun q' => ?_) fun _ => rfl) fun _ => rfl
    simp only [mask]
    congr 3
    funext j
    refine if_ctx_congr Iff.rfl (fun hj => ?_) fun _ => rfl
    rw [owned_bump hT hD q' (.inr fun e => (mem_sdiff.1 e).2 hj)]
  · show (if ∃ a ∈ z.w.runs, a.party ∈ S.crew ∧ a.transcript.sid = some S.I then _ else _) = List.map _ (view S z).tables
    simp only [view, tab]
    split_ifs <;> simp
theorem view_add (ht : Tame z) (hT : z.w.tables.lookup S.I = none) : view S (add z S.I T) = view S z :=
  view_same rfl rfl (fun ⟨_, ha, q⟩ => absurd q.2 (ht.none hT ha)) rfl
/-- Without a table no run of the view has a reply. -/
theorem view_blind (ht : Tame z) (hT : z.w.tables.lookup S.I = none) : S.Blind v (view S z) := by
  rintro b ⟨-, hb, hr, -⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  rw [view_get, Option.map_eq_some_iff] at hn
  obtain ⟨a, ha, rfl⟩ := hn
  rw [seen_sid (ht.none hT (List.mem_of_getElem? ha))] at hr
  cases hr

/-- The spare party is in the crew and does not lead. -/
theorem spare_spec (hS : S.Ok) (d : Party G) : S.spare d ∈ S.crew ∧ ¬ @Task.IsLeader (Bad.of S.C) G S.I.1 (S.spare d) := by
  let _ := Bad.of S.C
  have two : 1 < #S.crew := by
    have h1 := f_bounds hS.ok hS.task
    have h2 := (hS.ok.2 S.I.1.committee).2.1
    rw [corrupt_of] at h2
    have h3 : #(S.I.1.parties ∩ S.C) ≤ #(G.members S.I.1.committee ∩ S.C) := card_le_card (inter_subset_inter hS.task.1 subset_rfl)
    have h4 := card_sdiff_add_card_inter S.I.1.parties S.C
    have h5 : S.I.1.f = G.f S.I.1.committee := rfl
    unfold Spot.crew
    omega
  have ne : S.crew.Nonempty := card_pos.1 (by omega)
  rw [Spot.spare, dif_pos ne]
  refine ⟨max'_mem _ _, fun h => ?_⟩
  rw [Task.IsLeader, corrupt_of] at h
  have e : S.crew.min' ne = S.crew.max' ne := WithTop.coe_injective ((coe_min' ne).trans h)
  exact (min'_lt_max'_of_card _ two).ne e
theorem near_set (hc : z.w.runs[c]? = some a) (e : V' = { view S z with runs := (view S z).runs.set c b })
    (hb : b = seen S z c a ∨ b = { seen S z c a with wait := none }) : S.Near (view S z) V' := by
  have get : (view S z).runs[c]? = some (seen S z c a) := by rw [view_get, hc]; rfl
  rcases hb with rfl | rfl
  · refine .inl (e.trans ?_)
    obtain ⟨hlt, e'⟩ := List.getElem?_eq_some_iff.1 get
    rw [← e', List.set_getElem_self]
  · exact .inr (.inr ⟨c, _, get, e⟩)
theorem near_quiet (hc : z.w.runs[c]? = some a) (hf : z'.falls = z.falls)
    (hw : z'.w = { z.w with runs := z.w.runs.set c { a with wait := none } }) : S.Near (view S z) (view S z') := by
  refine near_set hc (view_set (b := { a with wait := none }) hc (by rw [hw]) (congrArg List.toFinset hf) (fun _ => by rw [hw]) (by rw [hw]) rfl Iff.rfl fun _ => rfl) ?_
  unfold seen
  by_cases hs : S.Seat c a
  · refine .inr ?_
    rw [if_pos hs, if_pos (show S.Seat c { a with wait := none } from hs)]
    by_cases hi : a.transcript.sid = some S.I
    · rw [if_pos hi, if_pos hi]; rfl
    · rw [if_neg hi, if_neg hi, ite_self]; rfl
  · exact .inl (by rw [if_neg hs, if_neg (show ¬ S.Seat c { a with wait := none } from hs)])
theorem near_reply (ht : Tame z) (off : ¬ On S z (.move (.reply c r p))) (hf : z'.falls = z.falls) (μ : Mode G Id)
    (hw : letI := Bad.of z.fallen; z'.w = (answer Task.plan μ (.reply c r (z.names c p)) z.w).2) : S.Near (view S z) (view S z') := by
  let _ := Bad.of z.fallen
  rcases hh : z.w.hears c r (z.names c p) with _ | (e | q)
  · rw [answer_reply_none _ μ z.w hh] at hw
    exact .inl (view_same (by rw [hw]; rfl) (congrArg List.toFinset hf) (fun _ => by rw [hw]; rfl) (by rw [hw]; rfl))
  · obtain ⟨a, ha⟩ := hears_inl hh
    rw [answer_reply_word _ μ z.w ha hh] at hw
    exact near_quiet ha hf hw
  obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
  rw [answer_reply_id μ ha hh] at hw
  set d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩ with hd
  obtain ⟨J, hJ⟩ : ∃ J, d.sid = some J := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
  obtain ⟨d1, d2, -, d4⟩ := drawn_form μ (w := z.w) d J hJ
  generalize z.w.drawn μ d = W at hw d1 d2 d4
  generalize (if Draws a then μ.dither W (took a r) else a.own.2) = u at hw
  obtain ⟨s1, s2, s3, -⟩ := settle_form μ (W := W) (c := c) (b := heard a r (z.names c p) u) q
  obtain ⟨f1, f2, -⟩ := finish_fields W (heard a r (z.names c p) u) q
  have out : ¬ (a.party ∈ S.crew ∧ d.sid = some S.I) := fun h => off ⟨c, r, p, a, q, rfl, h.1, ha, h.2, hh⟩
  have outb : ¬ S.In (finish W (heard a r (z.names c p) u) q) := by rw [Spot.In, f1, f2]; exact out
  have outa : ¬ S.In a := fun h => out ⟨h.1, (Stop.rid_append [r] (Transcript.rid_isSome.1 (by rw [h.2]; rfl))).trans h.2⟩
  refine near_set ha (view_set (b := finish W (heard a r (z.names c p) u) q) ha (by rw [hw, s1, d1]) (congrArg List.toFinset hf) (fun ⟨y, hy, hin⟩ => ?_) ?_ f1
    ⟨fun h => absurd h outb, fun h => absurd h outa⟩ fun h => absurd h outa) ?_
  · rw [hw, s2]
    rcases d4 with ⟨e, -⟩ | ⟨hn, T, e⟩ <;> rw [e]
    have ne : S.I ≠ J := fun e => ht.none (e ▸ hn) hy hin.2
    simp only [List.lookup, show (S.I == J) = false by simpa using ne]
  · rw [hw, s3, d2, List.filter_append, List.filter_eq_nil_iff.2 fun τ hτ => ?_, List.nil_append]
    cases q <;> simp only [addedTags, List.not_mem_nil] at hτ
    split_ifs at hτ
    · rw [List.mem_singleton.1 hτ]
      exact fun h => out (of_decide_eq_true h)
    · cases hτ
  · have iff : S.Seat c (finish W (heard a r (z.names c p) u) q) ↔ S.Seat c a := by rw [Spot.Seat, f1, f2]; rfl
    by_cases hs : S.Seat c a
    · refine .inr ?_
      rw [seen, seen, if_pos hs, if_pos (iff.2 hs), if_neg fun h => outb ⟨(iff.2 hs).1, h⟩, if_neg fun h => outa ⟨hs.1, h⟩, f1, f2,
        if_neg (show (heard a r (z.names c p) u).transcript.past ≠ [] from List.cons_ne_nil _ _)]
      rfl
    · exact .inl (by rw [seen, seen, if_neg hs, if_neg fun h => hs (iff.1 h), f1]; rfl)
theorem near_begun (hS : S.Ok) {j : Party G} {t : Task G} (hl : z.w.runs.length < G.maxRuns) (hf : z'.falls = z.falls)
    (hw : z'.w = z.w.begun Task.plan j t) : S.Near (view S z) (view S z') := by
  let _ := Bad.of S.C
  set a₀ : PrepRun G := idle j t (t.plan.party t j).cont with ha₀
  have hr : z'.w.runs = z.w.runs ++ [a₀] := by rw [hw]; rfl
  have own {y : PrepRun G} (q : S.In y) : owned z' y = owned z y := owned_congr (congrArg List.toFinset hf) q.2 (by rw [hw]; rfl)
  have kin : Twins S z z' := by
    refine ⟨fun n y hy => ⟨y, ?_, rfl, Iff.rfl, fun q => by rw [own q]⟩, fun n y hy hn q => ?_, fun _ => by rw [hw]; rfl, by rw [hw]; rfl⟩
    · rw [hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy]
    · rw [hr, List.getElem?_append_right hn] at hy
      obtain rfl : y = a₀ := List.mem_singleton.1 (List.mem_of_getElem? hy)
      cases q.2
  have e : view S z' = { view S z with runs := (view S z).runs ++ [seen S z z.w.runs.length a₀] } := by
    rw [kin.view]
    show World.mk _ _ _ _ = World.mk _ _ _ _
    congr 1
    rw [hr, show seen S z' = seen S z from funext₂ fun n y => seen_congr fun q => by rw [own q], List.mapIdx_concat]
    rfl
  have len : (view S z).runs.length = z.w.runs.length := List.length_mapIdx
  have seat {i : Party G} (hi : i ∈ S.crew) : i ∈ (S.I.1.parties ∪ S.I.1.receivers) \ G.corrupt := by
    rw [corrupt_of, hS.plain, union_empty]; exact hi
  refine .inr (.inl ?_)
  by_cases hs : S.Seat z.w.runs.length a₀
  · obtain rfl : t = S.I.1 := hs.2.1
    refine ⟨j, ⟨hS.task, seat hs.1, len ▸ hl, rfl, fun lead => ?_⟩, e.trans ?_⟩
    · refine lt_of_eq_of_lt (List.countP_eq_zero.2 fun y hy q => ?_) hS.cap
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
      rw [view_get, Option.map_eq_some_iff] at hn
      obtain ⟨u, hu, rfl⟩ := hn
      have q := (of_decide_eq_true q).1
      by_cases hs' : S.Seat n u
      · have e1 : (seen S z n u).party = u.party := by unfold seen; rw [if_pos hs']; split_ifs <;> rfl
        have e2 : (seen S z n u).transcript.task = S.I.1 := by unfold seen; rw [if_pos hs']; split_ifs <;> first | rfl | exact hs'.2.1
        rw [e1, e2] at q
        have e3 : u.party = j := Option.some.inj (q.symm.trans lead)
        have e4 := hs'.2.2
        rw [e3, show S.I.2.1 j = _ from hs.2.2] at e4
        have := (List.getElem?_eq_some_iff.1 hu).1
        simp only [Option.some.injEq, Sum.inl.injEq] at e4
        omega
      · rw [seen, if_neg hs'] at q
        exact (spare_spec hS u.party).2 q
    · rw [seen, if_pos hs, if_neg (by simp [ha₀, idle, Transcript.sid]), if_pos (by simp [ha₀, idle])]
      rfl
  · refine ⟨S.spare j, ⟨hS.task, seat (spare_spec hS j).1, len ▸ hl, rfl, fun lead => absurd lead (spare_spec hS j).2⟩, e.trans ?_⟩
    rw [seen, if_neg hs]
    rfl
theorem view_without {j : Party G} (hj : j ∉ S.crew) : view S (z.without j) = view S z := by
  have own (y : PrepRun G) : owned (z.without j) (z.leave j y) = owned z y := without_own
  have kin : Twins S z (z.without j) := by
    refine ⟨fun n y hy => ⟨z.leave j y, by rw [without_runs, List.getElem?_map, hy]; rfl, rfl, Iff.rfl, fun _ => by rw [own]⟩,
      fun n y hy hn => ?_, fun _ => rfl, rfl⟩
    have := (List.getElem?_eq_some_iff.1 hy).1
    rw [without_runs, List.length_map] at this
    omega
  rw [kin.view]
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx, without_runs, List.getElem?_map]
  rcases z.w.runs[n]? with _ | y
  · rfl
  refine congrArg some ?_
  unfold seen
  refine if_ctx_congr Iff.rfl (fun q => ?_) fun _ => rfl
  have ne : y.party ≠ j := fun e => hj (e ▸ q.1)
  have wait : (z.leave j y).wait = y.wait := if_neg ne
  refine if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => by rw [wait]; rfl
  have named : (mask S (z.without j) (z.leave j y)).own.1.named = (mask S z y).own.1.named := by
    funext i
    simp only [mask, own]
    refine if_ctx_congr Iff.rfl (fun _ => rfl) fun hi => if_ctx_congr Iff.rfl (fun hi' => if_neg fun e => ?_) fun _ => rfl
    exact e.2.elim (fun e => hj (e ▸ mem_sdiff.2 ⟨hi', hi⟩)) ne
  show Run.mk _ _ (Private.mk (mask S (z.without j) (z.leave j y)).own.1.named _ _, _) _ (z.leave j y).wait _ = _
  rw [named, wait]
  rfl
/-- A move that gives no reply into the session to the crew. -/
theorem view_near (hS : S.Ok) (ht : Tame z) (off : ¬ On S z x) :
    ∀ y ∈ (Host g x z).support, Live S y.2 → S.Near (view S z) (view S y.2) := by
  intro y hy hl
  cases x with
  | move m =>
    obtain ⟨hf, h | ⟨j, t, -, -, hn, h⟩ | ⟨c, a, -, hc, h⟩ | ⟨c, r, p, rfl, μ, h⟩⟩ := host_form y hy
    · exact .inl (view_same (by rw [h]) (congrArg List.toFinset hf) (fun _ => by rw [h]) (by rw [h]))
    · exact near_begun hS hn hf h
    · exact near_quiet hc hf h
    · exact near_reply ht off hf μ h
  | fall j =>
    rcases host_fell y hy with h | ⟨-, h⟩ <;> rw [h] at hl ⊢
    · exact .inl rfl
    · refine .inl (view_without fun hj => ?_)
      exact disjoint_left.1 hl.1 (by rw [Stand.fallen_without]; exact mem_insert_self _ _) hj
theorem host_abort (hc : z.w.runs[c]? = some a) : ∀ y ∈ (Host g (.move (.abort c)) z).support,
    y.2.w = { z.w with runs := z.w.runs.set c { a with wait := none } } := by
  let _ := Bad.of z.fallen
  refine Sure.fixed (p := fun y : (Act.move (.abort c)).Reply × Stand G => y.2.w = _) ?_ g
  refine (sure_host (mode realHooks fun _ _ _ => pure 0) (.abort c) (z.w, z.s)).map fun y ⟨μ', e⟩ => ?_
  rw [answer_stop] at e
  have e' : y.2.1 = _ := (congrArg Prod.snd e).symm
  simp only [hc] at e'
  exact e'
theorem view_tells (hv : S.Sane (view S z)) (ht : Tame z) (h : Tells S z x) : ∀ y ∈ (Host g x z).support, S.Dead (view S y.2) := by
  let _ := Bad.of S.C
  obtain ⟨c, a, rfl, hc, hp, hs, -, -, -, hl⟩ := h
  intro y hy
  have hw := host_abort hc y hy
  have seat := ht.seat hc ⟨hp, hs⟩
  have get : y.2.w.runs[c]? = some { a with wait := none } := by
    rw [hw]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1
  have get' : (view S y.2).runs[c]? = some (mask S y.2 { a with wait := none }) := by
    rw [view_get, get, Option.map_some, seen_in (a := { a with wait := none }) seat hs]
  have old : (view S z).runs[c]? = some (mask S z a) := by rw [view_get, hc, Option.map_some, seen_in seat hs]
  refine ⟨_, List.mem_of_getElem? get', hs, .inl ⟨rfl, fun lock => ?_⟩⟩
  obtain ⟨u, hu, e⟩ := Stop.lock_head hv (List.mem_of_getElem? old) lock
  exact hl u hu e
end MoulinMajority.Adaptive.Chk
