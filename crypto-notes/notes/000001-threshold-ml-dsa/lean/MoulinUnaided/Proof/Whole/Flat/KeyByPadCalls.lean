import MoulinUnaided.Proof.Whole.Flat.KeyByPadTied
open Common.Hop MoulinUnaided.Box MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open Common.Hop (fixed_bind fixed_map)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits)
variable {G : Setup} {gs : Gates G} {x : Lanes} {s : Bool} {r r' : ℕ} {O : (z : Ora) → z.Ans}
  {K K' : ℕ → ComKeys (eng G)} {w : Log G × Inner G} {t : Bool → Log G × Inner G}

theorem took_waive (U : UpNet) (h : Inside gs x w t) (lt : r < gs.length) (j l yq) :
    Couples (served O K (.ask (.waive r j l) fun _ => .ask (.pass (net r j (.opens l yq))) fun m => .ret ((m, []), w.1)) w.2)
      (served O K' (.ask (.waive (gs.rank r) j l) fun _ => .ask (.pass (net (gs.rank r) j (.opens l yq))) fun m =>
        .ret ((m, []), (t (gs.side r)).1)) (t (gs.side r)).2) (Took gs x r j (.opens l yq) w t) := by
  let f (k : ℕ) (w : Log G × Inner G) : Log G × Inner G :=
    (w.1, w.2.1, { w.2.2 with w := (waived w.2.2.w.1 k j l, w.2.2.w.2) })
  have h' : Inside gs x (f r w) (update t (gs.side r) (f (gs.rank r) (t (gs.side r)))) :=
    inside_update ((h.seven.start _).waived (Gates.pick_side lt) j l) (by rw [update_eq_self]; exact h.pads)
      (by rw [update_eq_self]; exact h.logs) (by rw [update_eq_self]; exact h.notes)
  have := took_go (O := O) (K := K) (K' := K') (r := r) U h' j (.opens l yq) (by simp [Gates.tries])
  rw [update_self] at this
  refine this.mono fun a b ⟨e, i, g, v⟩ => ⟨e, by rwa [update_idem] at i, ?_, ?_⟩
  · obtain ⟨e₁, e₂, -⟩ := waived_same w.2.2.w.1 r j l
    simpa only [Grew, f, e₁, e₂] using g
  · obtain ⟨-, -, e₁, e₂⟩ := waived_same w.2.2.w.1 r j l
    simpa only [Waved, f, e₁, e₂] using v
theorem took_takes (U : UpNet) (h : Inside gs x w t) (hK : K' (gs.rank r) = K r) (b j y L P)
    (cap : ¬ ∃ n ∈ gs.tries r j y, G.N < w.2.2.w.1.met + n) (hv : L ≠ [] → r < gs.length)
    (sent : ∀ a : Party G → List ℕ, (∀ i ∈ P \ G.C, (i, gs.rank r, L, a i) ∈ (t (gs.side r)).1) ↔ ∀ i ∈ P \ G.C, (i, r, L, a i) ∈ w.1) :
    Couples (served O K (takes b (K r) r j y L P w.1) w.2)
      (served O K' (takes b (K' (gs.rank r)) (gs.rank r) j y L P (t (gs.side r)).1) (t (gs.side r)).2) (Took gs x r j y w t) := by
  rw [hK]
  cases y with
  | sums d dw a => exact took_commit U h hK j (.sums d dw a) _ rfl
  | opened y yq => exact took_commit U h hK j (.opened y yq) _ rfl
  | coms l =>
    simp only [takes, sent]
    split_ifs
    · refine took_open U h j (CheckLayer.up b (.coms l)) rfl _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
      rintro ⟨_ | m, p⟩ hm
      · exact ⟨rfl, rfl⟩
      · cases m <;> first | exact ⟨rfl, rfl⟩ | exact absurd ⟨_, rfl⟩ hm
    · exact .pure ⟨rfl, h.done⟩
  | opens l yq =>
    simp only [takes, sent]
    split_ifs with c
    · obtain ⟨-, _, _, rfl, -⟩ := c
      exact took_waive U h (hv (List.cons_ne_nil _ _)) j l yq
    · exact .pure ⟨rfl, h.done⟩
  | echo => exact took_go U h j .echo cap
  | request ts m => exact took_go U h j (.request ts m) cap
  | two y => exact took_go U h j (.two y) cap
  | three y => exact took_go U h j (.three y) cap
  | four y => exact took_go U h j (.four y) cap
  | shift y => exact took_go U h j (.shift y) cap

variable {m : Marks G} {z : Post G} {u : Bool → Post G}
theorem Later.inside (h : Later x m z u) : Inside m.gs x z.2 fun s => (u s).2 :=
  ⟨h.1, ⟨h.2.2.pads, h.2.2.pads₁, h.2.2.pads₂⟩, ⟨h.2.2.log, h.2.2.log₁⟩, ⟨h.2.2.notes, h.2.2.notes₁, h.2.2.notes₂⟩⟩
theorem later_of {m : Marks G} (i : Inside m.gs x z.2 fun s => (u s).2) (sees : m.Sees (seven z)) (len : z.1.length = m.gates.length)
    (rings : ∀ s, (u s).1 = z.1.zipIdx.filterMap fun y => (m.gs.pick s y.2).map fun _ => y.1) : Later x m z u :=
  ⟨i.seven, sees, len, i.logs.past, i.notes.past, i.pads.past, rings, i.logs.own, i.notes.own, i.notes.past', i.pads.own, i.pads.past'⟩
theorem Later.done (h : Later x m z u) {relay n a b} (d : Done m.gs x (m.gs.side r) r relay n z.2 (fun s => (u s).2) a b) :
    let m₁ := m.logged (m.gs.side r) r relay b.2.2.w.1.tags
    Later x (n.elim m₁ fun k => { m₁ with waves := m₁.waves ++ [(m.gs.side r, r)], met := m₁.met + k }) (z.1, a)
      (update u (m.gs.side r) ((u (m.gs.side r)).1, b)) := by
  intro m₁
  have sv := part_update (fun y : Log G × Inner G => y.2.2.w.1) _ _ b ▸ d.1.seven
  have sees := sees_logged h.2.1 h.1 sv d.2.1 d.2.2
  have i : Inside m.gs x a fun s => (update u (m.gs.side r) ((u (m.gs.side r)).1, b) s).2 :=
    (part_update (fun y : Post G => y.2) u _ ((u (m.gs.side r)).1, b)).symm ▸ d.1
  have rings (s) : (update u (m.gs.side r) ((u (m.gs.side r)).1, b) s).1 = _ :=
    (congrFun ((part_update (fun y : Post G => y.1) u _ ((u (m.gs.side r)).1, b)).trans (update_eq_self ..)) s).trans (h.2.2.rings₁ s)
  cases n <;> exact later_of i sees h.2.2.rings rings
theorem later_eq (y : Call G) (hy : Outer y) (z : Post G) : later O y hy z =
    (served O (z.1.keys id) (CheckKeys.layer 0 (z.1.keys id) (.up ⟨y, hy⟩) z.2.1) z.2.2).map fun r => (r.1.1, z.1, r.1.2, r.2) :=
  (Hop.fixed_map ..).trans ((congrArg (PMF.map _) (Hop.fixed_map ..)).trans (PMF.map_comp ..))
theorem keys_side (h : Later x m z u) (r : ℕ) : (u (m.gs.side r)).1.keys id (m.gs.rank r) = z.1.keys id r := by
  have : (u (m.gs.side r)).1[m.gs.rank r]? = z.1[r]? := by
    rw [h.2.2.rings₁]
    by_cases lt : r < m.gates.length
    · rw [Gates.getElem?_pick h.2.2.rings (·.1) (Gates.pick_side lt)]; simp
    · rw [List.getElem?_eq_none, List.getElem?_eq_none (by rw [h.2.2.rings]; omega)]
      rw [Gates.length_pick h.2.2.rings (·.1), Gates.side_past (not_lt.1 lt), Gates.rank_past (not_lt.1 lt)]
  funext j
  simp only [Rings.keys, this]
theorem Seven.seen {z : Box.State G} {t} (h : Seven gs x z t) (r : ℕ) :
    (fun j => ((t (gs.side r)).place (gs.rank r) j).seen) = fun j => (z.place r j).seen := by
  by_cases lt : r < gs.length
  · rw [(h.2 _).member _ _ (Gates.pick_side lt)]; rfl
  · rw [h.1.member r (by omega), (h.2 _).member' _ (by rw [Gates.side_past (by omega), Gates.rank_past (by omega)])]
theorem Seven.seats {z : Box.State G} {t} (h : Seven gs x z t) (r : ℕ) :
    (t (gs.side r)).runs[gs.rank r]?.elim ∅ (·.parties) = z.runs[r]?.elim ∅ (·.parties) := by
  by_cases lt : r < gs.length
  · rw [(h.2 _).run h.1 (Gates.pick_side lt)]; cases z.runs[r]? <;> simp
  · rw [List.getElem?_eq_none, List.getElem?_eq_none (by rw [h.1.length]; omega)]
    rw [(h.2 _).length h.1, Gates.side_past (by omega), Gates.rank_past (by omega)]
theorem served_net (r j y) (hj : j ∉ G.C) (l : Log G) (w : Inner G) : served O K (CheckKeys.layer 0 K (net r j y) l) w =
    served O K (takes 0 (K r) r j y (w.2.w.1.place r j).seen (w.2.w.1.runs[r]?.elim ∅ (·.parties)) l) w := by
  simp only [CheckKeys.layer, if_neg hj]; rfl

theorem nets (U : UpNet) : Nets := fun G O x m z u h r j y => by
  have i := h.inside
  refine ⟨fun ⟨k, hk, cap⟩ => ?_, fun cap => ?_⟩
  · refine (later_eq ..).trans ?_
    by_cases hj : j ∈ G.C
    · simp only [CheckKeys.layer, if_pos hj]; exact PMF.pure_map ..
    have e := (U G O m.gs x _ _ h.1 r j y).1 ⟨k, hk, h.2.1.2.2.2 ▸ cap⟩
    cases y <;> try cases hk
    refine (congrArg (PMF.map _) ((served_net r j _ hj ..).trans ((served_pass ..).trans
      (congrArg (PMF.bind · _) (fixed_then (join_up (by exact trivial) e) _))))).trans ?_
    simp only [State.stepped, trip, Option.bind_eq_bind, Option.bind_none, Option.bind_fun_none, Option.elim]
    exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)
  · refine .of_eq (later_eq ..) (later_eq ..) (Couples.map (r := Took m.gs x r j y z.2 fun s => (u s).2) ?_ fun a b ⟨e, d⟩ => ⟨e, ?_⟩)
    · by_cases hj : j ∈ G.C
      · simp only [CheckKeys.layer, if_pos hj]; exact .pure ⟨rfl, i.done⟩
      refine .of_eq (served_net r j y hj ..) (served_net _ j y hj ..) ?_
      rw [congrFun (h.1.seen r) j, h.1.seats r]
      refine took_takes U i (keys_side h r) 0 j y _ _ (h.2.1.2.2.2 ▸ cap) (fun ne => ?_) fun a => ?_
      · by_contra lt
        exact ne (by rw [h.1.1.member r (not_lt.1 lt)])
      · by_cases lt : r < m.gates.length
        · simp only [i.logs.mem (Gates.pick_side lt)]
        · rw [List.getElem?_eq_none (by rw [h.1.1.length]; omega)]; simp
    · have := h.done d
      split_ifs at this ⊢ with c
      exacts [this, this]
theorem relays (U : UpRelay) : Relays := fun G O x m z u h r j L => by
  have i := h.inside
  refine .of_eq (later_eq ..) (later_eq ..) (Couples.map (r := fun a b => a.1.1 = b.1.1 ∧
    Done m.gs x (m.gs.side r) r true none z.2 (fun s => (u s).2) (a.1.2, a.2) (b.1.2, b.2)) ?_ fun a b ⟨e, d⟩ => ⟨e, by exact h.done d⟩)
  exact .of_eq (served_pass ..) (served_pass ..) ((pad_relay U (t := fun s => (u s).2.2.2) i.seven i.pads r j _).bind
    fun _ _ ⟨e, k⟩ => .pure ⟨congrArg (·, []) e, i.below k⟩)
theorem later_turn {c : ℕ} (e : (seven z).requests[c]? = none) (y) : later O (.turn c y) trivial z = .pure (((none, none), []), z) := by
  have e' : fixed O (Box.answer (.turn c y) (seven z)) = .pure (none, seven z) := by simp only [Box.answer, State.inRequest, e, Option.elim]; rfl
  refine (later_eq ..).trans ((congrArg (PMF.map _) ((served_pass ..).trans
    (congrArg (PMF.bind · _) (fixed_then (join_up (by exact trivial) e') _)))).trans ?_)
  simp only [State.stepped, trip, Option.bind_eq_bind, Option.bind_none, Option.bind_fun_none, Option.elim]
  exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)
theorem Later.logged (h : Later x m z u) (s r relay) : m.logged s r relay (seven (u s)).tags = m := by
  have len : (seven (u s)).tags.length = m.tags.countP fun y => m.sides.getD y.2.1 false = s := by
    rw [(h.1.2 s).tags, length_filterMap_side (side := fun y => m.gs.side y.2.1) (s := s)
      (fun a ha => by simp [Gates.pick_isSome, h.1.1.tags a ha]), h.2.1.2.2.1, List.count, List.countP_map]
    congr
  simp only [Marks.logged, len]
  simp
theorem turns (U : UpTurn) : Turns := fun G O x m z u h c y => by
  have i := h.inside
  rcases e : (seven z).requests[c]? with _ | a
  · have hc : m.waves.length ≤ c := by simpa [h.2.1.1] using e
    have w : m.waves.getD c (false, 0) = (false, 0) := by simp [List.getElem?_eq_none hc]
    simp only [w]
    refine .of_eq (later_turn e y) (later_turn (List.getElem?_eq_none ?_) y) (.pure ⟨rfl, ?_⟩)
    · rw [(h.1.2 false).waves, length_filterMap_side (h.1.1.wave_side _), rank_past (by simpa using hc), h.2.1.1, List.map_map]; rfl
    · simp only [h.logged, update_eq_self]; exact h
  · have k := pad_turn (O := O) U (t := fun s => (u s).2.2.2) i.seven i.pads c y
    have w : m.waves.getD c (false, 0) = (m.gs.side a.run, a.run) := by simp [h.2.1.1, e]
    rw [← h.2.1.1] at k
    simp only [w] at k ⊢
    refine .of_eq (later_eq ..) (later_eq ..) (Couples.map (r := fun b b' => b.1.1 = b'.1.1 ∧
      Done m.gs x (m.gs.side a.run) a.run false none z.2 (fun s => (u s).2) (b.1.2, b.2) (b'.1.2, b'.2)) ?_ fun _ _ ⟨e, d⟩ => ⟨e, by exact h.done d⟩)
    exact .of_eq (served_pass ..) (served_pass ..) (k.bind fun _ _ ⟨e, k⟩ => .pure ⟨congrArg (·, []) e, i.below k⟩)
theorem up_zero : CheckLayer.up (-(0 : Reading G)) = id := funext fun y => by cases y <;> simp [CheckLayer.up, CheckLayer.valued]
theorem looks : Looks := by
  refine ⟨fun G O z => (later_eq ..).trans ((PMF.pure_map ..).trans ?_), fun G _ x m z u h => ?_⟩
  · have e : CheckKeys.upTag (-(0 : ℕ → Reading G)) = id := funext fun y => by
      have : (-(0 : ℕ → Reading G)) y.2.1 = -0 := rfl
      simp only [CheckKeys.upTag, CheckLayer.upTag, this, up_zero, List.map_id]; rfl
    simp only [Pi.zero_apply, up_zero, e, List.map_id, List.map_id']; rfl
  · refine Prod.ext (funext fun r => (h.1.seen r).symm) (Prod.ext ?_ h.2.1.2.2.1.symm)
    simp only [State.look, h.2.1.1, List.map_map, List.zipIdx_map, List.filterMap_map]
    rw [← List.filterMap_eq_map', ← List.zipIdx_map_fst 0 (seven z).requests, List.filterMap_map, List.zipIdx_map_fst]
    refine List.filterMap_congr fun ⟨a, c⟩ ha => ?_
    have e := List.mk_mem_zipIdx_iff_getElem?.1 ha
    obtain ⟨g, hg, -⟩ := h.1.1.waves a (List.mem_of_getElem? e)
    have := getElem?_rank (h.1.1.wave_side _) e rfl
    rw [← (h.1.2 _).waves, Gates.pick_side (List.getElem?_eq_some_iff.1 hg).1] at this
    simp [Function.comp_def, this]
end MoulinUnaided.Whole.Marking.Spot.Pairs
