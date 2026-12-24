import Honest.FAlgA
import Honest.FAlgB
import Honest.FAlgC
import Honest.SMain
import Honest.SPost
/-! Rounds after the engine: from messages that leave by emit to the invariant. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}

theorem batch_k {R : Par} (ok : R.Ok) (h : R.kind = .batch) : R.pk ∧ R.k = 10 ∧ R.K = 32 := by
  have p : R.pk := ⟨h, (ok.K_ok h).2⟩
  exact ⟨p, by unfold Par.k; rw [if_pos p], (ok.K_ok h).1⟩
theorem keygen_k {R : Par} (h : R.kind = .keygen) : ¬ R.pk ∧ R.k = 15 := by
  have p : ¬ R.pk := fun x => by have := x.1; rw [h] at this; cases this
  refine ⟨p, ?_⟩
  unfold Par.k Par.lens; rw [if_neg p, if_neg (by rw [h]; decide), List.length_map]; rfl
theorem inner_vals {R : Par} (ok : R.Ok) : (R.kind = .keygen → inner R = 22) ∧ (R.kind = .batch → inner R = 17) ∧ (R.kind = .reshare → inner R = 5) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold inner; rw [if_neg (by rw [h]; decide), (keygen_k h).2]
  · unfold inner; rw [if_neg (by rw [h]; decide), (batch_k ok h).2.1]
  · unfold inner; rw [if_pos h]
theorem grp_ok {R : Par} (ok : R.Ok) : Grp (grp R) (dg R) := by
  unfold grp dg
  by_cases h : R.kind = .reshare
  · rw [if_pos h, if_pos h]; exact grp_N ok h
  · rw [if_neg h, if_neg h]; exact grp_S ok
theorem grp_places {R : Par} {i : Place} (h : i ∈ grp R) : i ∈ R.places := by
  unfold grp at h; unfold Par.places
  split at h
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h
theorem PartySlot.at {n th i P} (h : PartySlot o U C n th i P) : (P.at U).G = grp (U.par C.hd) ∧ (P.at U).f = dg (U.par C.hd) ∧ (P.at U).i = i := by
  have e := h.hd; have m := h.me
  refine ⟨?_, ?_, m⟩
  · show (if P.hd.kind = .reshare then (U.par P.hd).N else (U.par P.hd).S) = _
    rw [e]; rfl
  · show (if P.hd.kind = .reshare then (U.par P.hd).f' else (U.par P.hd).f) = _
    rw [e]; rfl
theorem team_of (g : C.Good o U) {n th} {P : Place → SP} (h : ∀ i ∈ grp (U.par C.hd), PartySlot o U C n th i (P i)) :
    Team U (grp (U.par C.hd)) (dg (U.par C.hd)) P :=
  ⟨fun i hi => ⟨(h i hi).me, (h i hi).at.1, (h i hi).at.2.1⟩, fun i hi j hj ne => by
    rw [(h i hi).pk, (h j hj).pk]; exact pk_symm g (grp_places hi) (grp_places hj) ne⟩
/-- The group has sent the texts T by emit, from the states P. -/
theorem step_emit (g : C.Good o U) {n : Nat} (hn : inner (U.par C.hd) + 1 ≤ n) (rid : (session o U C n).rs.rid = C.rid o U) {T : Place → Text}
    {P : Place → SP} {fl : Place → Option File} (hT : ∀ i, i ∉ grp (U.par C.hd) → T i = {})
    (H : ∀ i ∈ grp (U.par C.hd), PartySlot o U C n (session o U C n).rs.th i (P i) ∧
      (session o U C n).out i = (emit o U (P i) ((T i).m, (T i).tags) (T i).keys (fl i)).1 ∧
      (session o U C n).P i = (emit o U (P i) ((T i).m, (T i).tags) (T i).keys (fl i)).2.1 ∧
      (postForm (grp (U.par C.hd)) (post (U.par C.hd) (n - 1 - inner (U.par C.hd))) i).Fits (T i)) :
    Step o U C n T ∧ ∀ i ∈ grp (U.par C.hd), ∃ sk, (session o U C n).P i = { P i with sk := sk, round := n + 1 } := by
  have ok := g.sound.1.1
  have i5 : 5 ≤ inner (U.par C.hd) := by unfold inner; split <;> omega
  have hk : (U.par C.hd).kind = .batch → (U.par C.hd).k = 10 := fun h => (batch_k ok h).2.1
  refine ⟨⟨by omega, rid, fun i hi => hT i fun x => hi ((post_speaks g hn i).1.2 x), fun i hi => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨s, e1, e2, f⟩ := H i ((post_speaks g hn i).1.1 hi)
    have z := emit_partySlot (by omega) hk s (T i) (fl i)
    rw [e1, e2]
    refine ⟨z.1, z.2.1, ?_⟩
    unfold formAt
    rw [if_neg (by omega), show n + 1 - 2 - inner (U.par C.hd) = n - 1 - inner (U.par C.hd) by omega]
    exact f
  · obtain ⟨s, -, e2, -⟩ := H i hi
    exact ⟨_, e2.trans (emit_partySlot (by omega) hk s (T i) (fl i)).2.2.2⟩
theorem Step.at {m T} (g : C.Good o U) (hm : inner (U.par C.hd) + 1 ≤ m) (h : Step o U C m T) {i : Place} (hi : i ∈ grp (U.par C.hd)) :
    PartySlot o U C (m + 1) (session o U C m).rs.th i ((session o U C m).P i) := (h.partySlot i ((post_speaks g hm i).1.2 hi)).1
theorem len_nil : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
/-- Texts of a sum, and of an echo or a spread, fit. -/
theorem fits_sum (G : List Place) {len : Nat × Nat} {v : Vec} (h : v.Len len) (i : Place) :
    (postForm G (.sum, len) i).Fits ⟨[], { sum := v }, []⟩ := by
  unfold postForm; rw [if_pos rfl]
  exact ⟨rfl, by simp, h, len_nil, len_nil, len_nil, fun _ => ⟨len_nil, len_nil⟩, rfl, rfl, rfl, by simp⟩
theorem fits_ent {G : List Place} {x : Post} (hx : x ≠ .sum) {len : Nat × Nat} {v : Vec} (h : v.Len len) {i : Place} {tg : List (Place × Bytes)}
    (ht : tg.map (·.1) = G.filter (· ≠ i) ∧ ∀ y ∈ tg, Octs 32 y.2) : (postForm G (x, len) i).Fits ⟨[], { ent := v }, tg⟩ := by
  unfold postForm; rw [if_neg hx]
  exact ⟨rfl, by simp, len_nil, h, len_nil, len_nil, fun _ => ⟨len_nil, len_nil⟩, rfl, rfl, ht.1, ht.2⟩
theorem tags_partySlot {n th i P} (h : PartySlot o U C n th i P) (y : Y) (nm : Tn) (x : Place → Vec) :
    (tagsFor o U P y nm x).map (·.1) = (grp (U.par C.hd)).filter (· ≠ i) ∧ ∀ z ∈ tagsFor o U P y nm x, Octs 32 z.2 := by
  unfold Spec.tagsFor Spec.mkTags
  rw [h.at.1, h.me]
  refine ⟨by simp [List.map_map, Function.comp_def], fun z hz => ?_⟩
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
  exact octs_take _ _
/-- The parts of the reply in a round after the engine. -/
theorem got_parts (g : C.Good o U) {m T} (h1 : inner (U.par C.hd) + 1 ≤ m) {j : Place} (hj : j ∈ grp (U.par C.hd)) :
    let R := U.par C.hd; let y := C.got o U m T j; let x := post R (m - 1 - inner R)
    y.1.x.com = postCom (grp R) x (fun i => (T i).m) ∧ y.1.x.prv = postPrv (grp R) (dg R) x (fun i => (T i).m) j ∧ y.1.tags = fun i => (T i).tag j := by
  intro R y x
  have nr : ¬ m + 1 - 2 < inner R := by have : inner R + 1 ≤ m := h1; omega
  have ex : m + 1 - 2 - inner R = m - 1 - inner R := by omega
  have hr := ((post_speaks g h1 j).2).2 hj
  refine ⟨?_, ?_, ?_⟩
  · show comOut .. = _
    unfold comOut comIn
    rw [if_neg fun z => nr z.1]; simp only []; rw [if_neg nr, ex]
  · show prvOf .. = _
    unfold prvOf; simp only []; rw [if_neg fun z => z hr, if_neg nr, ex]
  · funext i; show tagsOf .. = _
    unfold tagsOf; rw [if_pos hr]
theorem tag_of (g : C.Good o U) {m T} (h1 : inner (U.par C.hd) + 1 ≤ m) (h : Step o U C m T) {nm : Tn} {y : Place → Place → Vec}
    (ht : ∀ i ∈ grp (U.par C.hd), let P := (session o U C m).P i; (T i).tags = tagsFor o U P P.th nm (y i)) {i j : Place}
    (hi : i ∈ grp (U.par C.hd)) (hj : j ∈ grp (U.par C.hd)) (ne : i ≠ j) :
    (T i).tag j = tag o ((session o U C m).P i) ((session o U C m).P j).th nm i j j (y i j) := by
  have tm := team_of g fun i hi => h.at g h1 hi
  unfold Text.tag
  rw [ht i hi, tagsFor_look o U tm (grp_ok g.sound.1.1).nodup hi, if_pos ⟨hj, fun e => ne e.symm⟩, (h.at g h1 hi).th, (h.at g h1 hj).th]
/-- An echo and a spread of true shares pass. -/
theorem echo_ok (g : C.Good o U) {m T} (h1 : inner (U.par C.hd) + 1 ≤ m) (h : Step o U C m T) {len : Nat × Nat}
    (hx : post (U.par C.hd) (m - 1 - inner (U.par C.hd)) = (.echo, len)) {nm : Tn} {e : Place → Vec} {v : Vec}
    (ht : ∀ i ∈ grp (U.par C.hd), let P := (session o U C m).P i; (T i).m.ent = e i ∧ (T i).tags = tagsFor o U P P.th nm (fun _ => e i) ∧ (e i).Len len)
    (hf : FitVec (dg (U.par C.hd)) (grp (U.par C.hd)) e v) {j : Place} (hj : j ∈ grp (U.par C.hd)) (k : (Place → Vec) → Res) :
    let P := (session o U C m).P j
    echoIn o U P P.th nm (e j) len (C.got o U m T j).1 k = k fun i => if i ∈ grp (U.par C.hd) then e i else .nil := by
  intro P
  obtain ⟨c1, -, c3⟩ := got_parts (T := T) g h1 hj
  rw [hx] at c1
  have en : (C.got o U m T j).1.x.com.ents = fun i => if i ∈ grp (U.par C.hd) then e i else .nil := by
    rw [c1]; funext i; show (if _ then _ else _) = _
    by_cases c : i ∈ grp (U.par C.hd)
    · rw [if_pos ⟨rfl, c⟩, if_pos c]; exact (ht i c).1
    · rw [if_neg fun z => c z.2, if_neg c]
  rw [← en]
  exact echoIn_ok o U (team_of g fun i hi => h.at g h1 hi) (grp_ok g.sound.1.1) hj hf (fun i hi => (ht i hi).2.2) (by rw [c1]; rfl) (by rw [c1]; rfl)
    (fun i => by rw [en]) (fun i hi ne => by rw [c3]; exact tag_of g h1 h (y := fun i _ => e i) (fun i hi => (ht i hi).2.1) hi hj ne) k
theorem spread_ok (g : C.Good o U) {m T} (h1 : inner (U.par C.hd) + 1 ≤ m) (h : Step o U C m T) {len : Nat × Nat}
    (hx : post (U.par C.hd) (m - 1 - inner (U.par C.hd)) = (.spread, len)) {nm : Tn} {e : Place → Vec} {v : Vec}
    (ht : ∀ i ∈ grp (U.par C.hd), let P := (session o U C m).P i
      (T i).m.ent = e i ∧ (T i).tags = tagsFor o U P P.th nm (syms (dg (U.par C.hd)) (e i)) ∧ (e i).Len len)
    (hf : FitVec (dg (U.par C.hd)) (grp (U.par C.hd)) e v) (hv : v.Len len) {j : Place} (hj : j ∈ grp (U.par C.hd)) (k : (Place → Vec) → Res) :
    let P := (session o U C m).P j
    ∃ e', FitVec (dg (U.par C.hd)) (grp (U.par C.hd)) e' (syms (dg (U.par C.hd)) v j) ∧ spreadIn o U P P.th nm (e j) (C.got o U m T j).1 k = k e' := by
  intro P
  obtain ⟨c1, c2, c3⟩ := got_parts (T := T) g h1 hj
  rw [hx] at c1 c2
  obtain ⟨e', a, b⟩ := spreadIn_ok o U (team_of g fun i hi => h.at g h1 hi) (grp_ok g.sound.1.1) hj (th := P.th) (nm := nm) hf (fun i hi => (ht i hi).2.2) hv
    (x := (C.got o U m T j).1) (by rw [c1]; rfl) (by rw [c1]; rfl) (fun i => by rw [c1]; simp [postCom])
    (fun i hi ne => by rw [c2]; show (if _ then _ else _) = _; rw [if_pos ⟨rfl, hi, ne⟩]; exact congrArg (syms _ · j) (ht i hi).1)
    (fun i hi ne => by rw [c3]; exact tag_of g h1 h (y := fun i => syms (dg (U.par C.hd)) (e i)) (fun i hi => (ht i hi).2.1) hi hj ne) k
  exact ⟨e', fitVec_congr (fitVec_syms hf (fun i hi => (ht i hi).2.2) hv j) a, b⟩
theorem fit_nil (f : Nat) (G : List Place) : FitVec f G (fun _ => .nil) .nil := ⟨fun _ => Fit.const _ _ _ _, fun _ => Fit.const _ _ _ _⟩
/-- The last round: the echo stored, and the report. -/
theorem last_ok (g : C.Good o U) {m T} (h1 : inner (U.par C.hd) + 1 ≤ m) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T)
    (hx : post (U.par C.hd) (m - 1 - inner (U.par C.hd)) = (.echo, 0, 0))
    (ht : ∀ i ∈ grp (U.par C.hd), let P := (session o U C m).P i; (T i).m.ent = .nil ∧ (T i).tags = tagsFor o U P P.th .stored fun _ => .nil)
    {j : Place} (hj : j ∈ grp (U.par C.hd)) {k : Key} (hs : ((session o U C m).P j).sent = .nil) (hk : ((session o U C m).P j).key = some k) :
    let P := (session o U C m).P j; let y := C.got o U m T j
    last o U P y.1 y.2.1 y.2.2 = (.report P.p.1 P.th k P.name, { P with dead := true }, none) := by
  intro P y
  unfold last
  rw [receive_ok g hm h ((post_speaks g h1 j).2.2 hj)]
  have e := echo_ok g h1 h hx (nm := .stored) (e := fun _ => .nil) (fun i hi => ⟨(ht i hi).1, (ht i hi).2, len_nil⟩) (fit_nil _ _) hj
  show echoIn o U P P.th .stored P.sent (0, 0) y.1 _ = _
  rw [show P.sent = .nil from hs, e, show P.key = some k from hk]
theorem PartySlot.move {n th i P} (h : PartySlot o U C n th i P) (th' : Y) (cs : Option (List Common)) (v : Vec) (k : Option Key) :
    PartySlot o U C n th' i { P with cs := cs, th := th', sent := v, key := k } :=
  ⟨h.hd, h.name, h.me, h.party, h.rid, h.pk, h.sv, h.share, h.alive, h.round, rfl, h.phases⟩
theorem Done.pick (h : Done o U C) : let R := U.par C.hd; let s := session o U C (inner R + 1); ∃ P : Place → SP, ∀ i ∈ grp R,
    PartySlot o U C (inner R + 1) s.rs.th i (P i) ∧ (P i).cs = some s.rs.cs ∧ (P i).out = R.out (vw (C.om o U) i) i ((C.play o U (inner R)).tr i) ∧
    (C.hd.kind = .batch → (P i).ω = C.blocks o U i) ∧
    (s.out i, s.P i, s.file i) = passed o U (P i) s.rs.cs (R.conv (vw (C.om o U) i) i (P i).out) := by
  intro R s
  exact ⟨fun i => if hi : i ∈ grp R then choose (h.pass i hi) else s.P i, fun i hi => by
    simp only [dif_pos hi]; exact choose_spec (h.pass i hi)⟩
/-- A round whose reply leads to an echo or a spread of the entries v. -/
theorem go_step (g : C.Good o U) {m T} (h1 : inner (U.par C.hd) + 1 ≤ m) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) {cs : List Common}
    (hc : ∀ j ∈ grp (U.par C.hd), ((session o U C m).P j).cs = some cs) (hl : cs.length + 1 = m) {c : Common} {v : Place → Vec} {nm : Tn}
    {y : Place → Place → Vec} {x : Post} {len : Nat × Nat} (hx : post (U.par C.hd) (m - inner (U.par C.hd)) = (x, len)) (hs : x ≠ .sum)
    (hv : ∀ j ∈ grp (U.par C.hd), (v j).Len len)
    (hr : ∀ j ∈ grp (U.par C.hd), let P := (session o U C m).P j; let z := C.got o U m T j; let th := (C.next o U m T).th
      let P' : SP := { P with cs := some (cs ++ [c]), th := th, sent := v j }
      reply o U P z.1 z.2.1 z.2.2 = emit o U P' ({ ent := v j }, tagsFor o U P' th nm (y j))) :
    ∃ T', Step o U C (m + 1) T' ∧ ∀ j ∈ grp (U.par C.hd), let Q := (session o U C (m + 1)).P j
      (T' j).m.ent = v j ∧ (T' j).tags = tagsFor o U Q Q.th nm (y j) ∧ Q.cs = some (cs ++ [c]) ∧ Q.sent = v j ∧
      Q.out = ((session o U C m).P j).out ∧ Q.ω = ((session o U C m).P j).ω ∧ Q.psk = ((session o U C m).P j).psk := by
  let th := (C.next o U m T).th
  let P' : Place → SP := fun j => { (session o U C m).P j with cs := some (cs ++ [c]), th := th, sent := v j }
  let T' : Place → Text := fun j => if j ∈ grp (U.par C.hd) then ⟨[], { ent := v j }, tagsFor o U (P' j) th nm (y j)⟩ else {}
  have e : (session o U C (m + 1)).rs = C.next o U m T := next_rs g hm h
  have z := step_emit g (n := m + 1) (by omega) (rid_keep g m) (T := T') (P := P') (fl := fun _ => none) (fun i hi => if_neg hi) fun i hi => by
    have s : PartySlot o U C (m + 1) th i (P' i) := (h.at g h1 hi).move th _ _ _
    obtain ⟨a1, a2, -⟩ := post_round g h1 hm h hi (hc i hi) (Or.inr hl)
    have r := hr i hi
    have t : T' i = ⟨[], { ent := v i }, tagsFor o U (P' i) th nm (y i)⟩ := if_pos hi
    rw [e, t, a1, a2, r, show m + 1 - 1 - inner (U.par C.hd) = m - inner (U.par C.hd) by omega, hx]
    exact ⟨s, rfl, rfl, fits_ent hs (hv i hi) (tags_partySlot s _ _ _)⟩
  refine ⟨T', z.1, fun j hj => ?_⟩
  obtain ⟨sk, q⟩ := z.2 j hj
  have t : T' j = ⟨[], { ent := v j }, tagsFor o U (P' j) th nm (y j)⟩ := if_pos hj
  intro Q
  rw [show Q = _ from q, t]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The group has written; the next round is the report. -/
theorem write_step (g : C.Good o U) {n : Nat} (h1 : inner (U.par C.hd) + 1 ≤ n) (hm : n < rounds (U.par C.hd)) (rid : (session o U C n).rs.rid = C.rid o U)
    (hx : post (U.par C.hd) (n - 1 - inner (U.par C.hd)) = (.echo, 0, 0)) {P : Place → SP} {k : Key} {d : Vec} {cs : List Common}
    (hk : C.hd.kind = .reshare ∨ (C.hd.kind = .keygen ∧ cs.length = 26 ∧ n = 27))
    (H : ∀ j ∈ grp (U.par C.hd), PartySlot o U C n (session o U C n).rs.th j (P j) ∧ (P j).cs = some cs ∧
      ((session o U C n).out j, (session o U C n).P j, (session o U C n).file j) = write o U (P j) k d) {j : Place} (hj : j ∈ grp (U.par C.hd)) :
    (session o U C (n + 1)).out j = .report (partyAt C.hd j).1 (session o U C n).rs.th k C.name ∧
    (session o U C (n + 1)).file j = some ⟨(session o U C n).rs.th, k, E2E.stored C.hd.kind (P j).out d,
      fun l => if C.hd.kind = .reshare then C.pk o U j (l + 128) else C.pk o U j l⟩ ∧ ((session o U C (n + 1)).P j).cs = some cs := by
  let P' : Place → SP := fun j => { P j with sent := .nil, key := some k }
  let T : Place → Text := fun j => if j ∈ grp (U.par C.hd) then ⟨[], {}, tagsFor o U (P j) (P j).th .stored fun _ => .nil⟩ else {}
  let fl : Place → Option File := fun j => some ⟨(P j).th, k, E2E.stored (P j).hd.kind (P j).out d,
    fun l => if (P j).hd.kind = .reshare then (P j).pk (l + 128) else (P j).pk l⟩
  have t : ∀ i ∈ grp (U.par C.hd), T i = ⟨[], {}, tagsFor o U (P i) (P i).th .stored fun _ => .nil⟩ := fun i hi => if_pos hi
  have z := step_emit g h1 rid (T := T) (P := P') (fl := fl) (fun i hi => if_neg hi) fun i hi => by
    obtain ⟨s, -, e⟩ := H i hi
    have s' : PartySlot o U C n (session o U C n).rs.th i (P' i) := by have := s.move (P i).th (P i).cs .nil (some k); rw [s.th] at this; rw [← s.th] at this ⊢; exact this
    rw [t i hi, hx]
    exact ⟨s', congrArg (·.1) e, congrArg (·.2.1) e, fits_ent (x := .echo) (by decide) len_nil (tags_partySlot s _ _ _)⟩
  have q : ∀ i ∈ grp (U.par C.hd), let Q := (session o U C n).P i
      Q.cs = some cs ∧ Q.sent = .nil ∧ Q.key = some k ∧ tagsFor o U Q Q.th .stored (fun _ => .nil) = tagsFor o U (P i) (P i).th .stored fun _ => .nil := fun i hi => by
    obtain ⟨sk, e⟩ := z.2 i hi
    intro Q; rw [show Q = _ from e]; exact ⟨(H i hi).2.1, rfl, rfl, rfl⟩
  have s := z.1.at g h1 hj
  have l := last_ok g h1 hm z.1 hx (fun i hi => by rw [t i hi]; exact ⟨rfl, (q i hi).2.2.2.symm⟩) hj (q j hj).2.1 (q j hj).2.2.1
  obtain ⟨a1, a2, a3, -⟩ := post_round g h1 hm z.1 hj (q j hj).1 (hk.imp id fun x => by omega)
  have r : let Q := (session o U C n).P j; let y := C.got o U n T j; reply o U Q y.1 y.2.1 y.2.2 = last o U Q y.1 y.2.1 y.2.2 := by
    intro Q y
    unfold reply
    rw [show Q.rid = _ from s.rid, show Q.cs = _ from (q j hj).1, show Q.hd = _ from s.hd]
    rcases hk with hk | ⟨hk, hl, -⟩
    · simp only [hk]
    · simp only [hk]; unfold keygen; simp only []; rw [if_pos (by omega)]
  have s0 := (H j hj).1
  have f : (session o U C n).file j = fl j := congrArg (·.2.2) (H j hj).2.2
  rw [a1, a2, a3, r, l, f]
  refine ⟨by rw [s.party, s.th, s.name], ?_, (q j hj).1⟩
  show fl j = _
  simp only [fl, s0.th, s0.hd, s0.pk]
end
end Threshold.Moulin.Hon
