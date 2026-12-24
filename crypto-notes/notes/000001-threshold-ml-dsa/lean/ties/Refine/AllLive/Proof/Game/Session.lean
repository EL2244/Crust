import Refine.AllLive.Proof.Game.Sim
import Refine.AllLive.Proof.Party.Wanted
/-! # Commit, Reveal, Flag and Respond, on the code and behind the front -/
noncomputable section
namespace AllLive.Tie
open Classical Function Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer Stage State Req Ora Room answer shown merged rows deal encapsulate load commit reveal flag
  respond)
variable {Y : Setup} [X : all_live.Ext] {O : Oracles} {R : (r : Row) → Links r} (M : Claims Y.φ O R) (hr : Y.r ∈ rows)
  {g : Y.Tables} (hg : ∀ z, Encodable z → oracle O z = g z) (seeds : Y.r.Party → Dig) (raw : Dig) (coins : Coins Y)

omit X in
theorem own {r : Row} (a : Signer r) : ¬ Foreign a a := by simp [Foreign]
omit X in
theorem seed_arr (f : Seed) : seed (arr 48#usize f) = f := fixed_arr 48#usize f
omit X in
theorem dig_arr (f : Dig) : dig (arr 64#usize f) = f := fixed_arr 64#usize f
omit X in
theorem room_iff {R : Links Y.r} {s t m} (h : Sim g R s t m) (i : Y.r.Party) : t.bound.count i < Y.qs ↔ Room (G := Y.G) s.bound i := by
  rw [h.noted, Room, List.count, List.countP_map]
  exact iff_of_eq (congrArg (fun p => List.countP p s.bound < Y.qs) (funext fun b => by simp [Bool.beq_eq_decide_eq]))
omit X in
theorem reveal_cms {a : Signer Y.r} {c ctx msg cms sum e} (h : run (κ := Y.φ) O (reveal a c ctx msg cms sum) = some e) : e.cms = cms := by
  unfold reveal at h
  split at h
  · cases h; rfl
  · cases h
include M hr hg

theorem follows_commit (i : Y.r.Party) : Follows (R Y.r) g seeds raw coins (.commit i) := by
  intro s t m h
  have hs := h.signers i
  have ld := h.loaded i
  rcases e1 : s.signers i with _ | x <;> rcases e2 : m.signers i with _ | a <;> rw [e1, e2] at hs <;> rw [e1] at ld
  · refine ⟨fun _ => (.away, t, m), ?_, fun f => ⟨s, by simp only [serve, e1], h⟩⟩
    simp only [front, ld, Option.isSome_none, Bool.false_eq_true, false_and, if_false, unread]; rfl
  · cases hs
  · cases hs
  obtain ⟨hx, rfl, ha⟩ := Option.rel_some_some.1 hs
  by_cases c : s.states.length < Y.qc
  swap
  · refine ⟨fun _ => (.away, t, m), ?_, fun f => ⟨s, by simp only [serve, e1, if_neg c], h⟩⟩
    simp only [front, h.marks, c, and_false, if_false, unread]; rfl
  let v (f : Seed) := run (κ := Y.φ) O (commit a f)
  refine ⟨fun f => ((v f).elim (.refused .nobody) fun c => .gave [commitBytes (c.1.cm, c.2)],
    { t with states := t.states ++ [(a.i, (v f).elim .spent fun c => .committed c.1.cm)] },
    { m with states := m.states ++ [(a, (v f).elim .spent (.committed ·.1))] }), ?_, fun f => ?_⟩
  · simp only [front, ld, h.marks, c, Option.isSome_some, and_self, if_true]
    refine (below_ask g _ _ _).trans ?_
    simp only [ans, answer, e2, if_pos (h.length ▸ c)]
    rw [Hop.fixed_bind, show Common.fixed g (sample (unif Seed) : Y.G.Code Seed) = unif Seed from PMF.bind_pure _]
    simp only [Hop.fixed_bind, fun f => ((tidy_commit a f).law hg).1, PMF.pure_bind, PMF.map_bind, fixed_pure, PMF.pure_map]
    refine congrArg _ (funext fun f => ?_)
    show PMF.pure _ = PMF.pure _
    simp only [v, run]
    generalize value _ (commit a f) = o
    cases o <;> rfl
  have old (k : ℕ) (hk : k ≠ s.states.length) {γ : Type} (l : List γ) (y : γ) (e : l.length = s.states.length) :
      (l ++ [y])[k]? = l[k]? := by
    rcases lt_or_gt_of_ne hk with c | c
    · exact List.getElem?_append_left (e ▸ c)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  have new {γ : Type} (l : List γ) (y : γ) (e : l.length = s.states.length) : (l ++ [y])[s.states.length]? = some y :=
    e ▸ List.getElem?_concat_length
  have next (u : Held) (k : Mark Y.r) (w : Stage Y.r) (z : HeldIs (R Y.r) a u k w) : Sim g (R Y.r)
      { s with states := s.states ++ [(a.i, x, u)] } { t with states := t.states ++ [(a.i, k)] } { m with states := m.states ++ [(a, w)] } :=
    h.keep s.states.length (by simp [h.length]) (by simp [h.marks]) (fun k hk => old k hk _ _ rfl) (fun k hk => old k hk _ _ h.marks)
      (fun k hk => old k hk _ _ h.length.symm)
      (by rw [new _ _ rfl, new _ _ h.marks, new _ _ h.length.symm]; exact ⟨hx, rfl, rfl, ha, z⟩)
  obtain ⟨res, e, k⟩ := WP.spec_imp_exists (M.commit _ hr x a hx (arr 48#usize f))
  rw [seed_arr] at k
  simp only [serve, e1, if_pos c, e, bind_tc_ok]
  rcases ev : v f with _ | ⟨c', w⟩ <;> rw [show run (κ := Y.φ) O (commit a f) = _ from ev] at k
  · obtain ⟨_, rfl, w⟩ := k
    exact ⟨_, by simp only [w]; rfl, next .spent .spent .spent trivial⟩
  · obtain ⟨⟨y, out⟩, rfl, k1, k2⟩ := k
    exact ⟨_, by rw [Option.elim_some, ← k2], next (.committed y) (.committed c'.cm) (.committed c') ⟨k1, rfl⟩⟩

theorem follows_respond (n : ℕ) (request : Slice U8) : Follows (R Y.r) g seeds raw coins (.respond n request) := by
  refine follows_of fun s t m h => ?_
  obtain ⟨x, f, a, fl, e1, e2, e3, hx, ha, hf⟩ | ⟨n1, n2⟩ := (h.states n).flagged
  swap
  · exact ⟨.away, s, t, m, by simp only [front]; rfl, fun _ => by simp only [serve], h⟩
  obtain ⟨res, e, k⟩ := WP.spec_imp_exists (M.respond _ hr x a f a fl hx hf request)
  rw [if_neg (own a)] at k
  by_cases c : IsWant (bytes request.val) (wantOf Y.r (bytes request.val))
  swap
  · obtain ⟨_, rfl, w⟩ := k.1 fun S w => c (wantOf_eq ((tame hr).K.2.trans (by decide)) w ▸ w)
    exact ⟨.refused .malformed, _, _, m, by simp only [front, e2, if_neg c]; rfl,
      fun _ => by simp only [serve, e1, e, bind_tc_ok, w], h.drop e1 e2 e3 hx ha⟩
  refine ⟨(run (κ := Y.φ) O (respond a fl (wantOf Y.r (bytes request.val)))).elim (.refused .refused)
    fun z => .gave [responsesBytes z], _, _, _, ?_,
    fun _ => ?_, h.step e1 e2 e3 hx ha (u := .spent) (k := .spent) (w := .spent) trivial⟩
  · simp only [front, e2, if_pos c]
    refine (below_ask g _ _ _).trans ?_
    simp only [ans, answer, e3, Hop.fixed_map, ((tidy_respond a fl _).law hg).1, PMF.pure_map]
  · simp only [serve, e1, e, bind_tc_ok]
    have k := k.2 _ c
    split at k
    · next c' =>
      obtain ⟨_, rfl, w⟩ := k
      have no : run (κ := Y.φ) O (respond a fl (wantOf Y.r (bytes request.val))) = none := by
        unfold respond; rw [if_neg fun w => c' w.2.2]; rfl
      simp only [no, w]; rfl
    · obtain ⟨z, ez, out, rfl, k'⟩ := k
      rw [ez, Option.elim_some, ← k']

theorem follows_flag (n : ℕ) (sds : Slice U8) : Follows (R Y.r) g seeds raw coins (.flag n sds) := by
  refine follows_of fun s t m h => ?_
  obtain ⟨x, v, a, c, e, e1, e2, e3, hx, ha, hv⟩ | ⟨n1, n2⟩ := (h.states n).revealed
  swap
  · refine ⟨.away, s, t, m, ?_, fun _ => by simp only [serve], h⟩
    simp only [front]
    split
    · next e _ => exact absurd e (n2 _ _)
    · rfl
  obtain ⟨ds, ed⟩ := id ha
  obtain ⟨res, er, k⟩ := WP.spec_imp_exists (M.flag _ hr x a v a c e hx hv sds)
  rw [if_neg (own a)] at k
  split at k
  · next len =>
    obtain ⟨_, rfl, w⟩ := k
    exact ⟨.refused .malformed, _, _, m, by simp only [front, e2, ed, if_pos len]; rfl,
      fun _ => by simp only [serve, e1, er, bind_tc_ok, w], h.drop e1 e2 e3 hx ha⟩
  next len =>
  have step : Common.fixed g (ans seeds coins (.flag n (seedsOf Y.r (bytes sds.val))) m) = let o := run (κ := Y.φ) O (flag a c e (seedsOf Y.r (bytes sds.val)))
      PMF.pure (o.map (·.bits), { m with states := m.states.set n (a, o.elim .spent .flagged) }) := by
    simp only [ans, answer, e3, Hop.fixed_map, ((tidy_flag a c e _).law hg).1, PMF.pure_map]
  have refused (eo : run (κ := Y.φ) O (flag a c e (seedsOf Y.r (bytes sds.val))) = none) (k : Refuses res ((firstFalseSeed Y.φ O a.g.gid (seedsOf Y.r (bytes sds.val)) e.cms).elim .nobody
      fun _ => .coordinator)) :
      ∃ said s' t' m', below g (front (shown (G := Y.G) (ekOf seeds)) (.inr (.flag n sds)) t) (seeds, coins, m) =
        PMF.pure ((said, t'), seeds, coins, m') ∧ (∀ f, serve seeds raw f (.flag n sds) s = ok (said, s')) ∧
        Sim g (R Y.r) s' t' m' := by
    obtain ⟨err, rfl, w⟩ := k
    rw [eo] at step
    refine ⟨.refused (why err), _, _, _, ?_, fun _ => by simp only [serve, e1, er, bind_tc_ok],
      h.step e1 e2 e3 hx ha (u := .spent) (k := .spent) (w := .spent) trivial⟩
    simp only [front, e2, ed, if_neg len]
    rw [below_then, step, PMF.pure_bind]
    show below g (Prog.bind _ _) _ = _
    rw [below_bind, below_each g _ _ _ (fun j => oracle O (.inr (.commit a.g.gid j (seedsOf Y.r (bytes sds.val) j)) : Ora Y.r Y.φ.kem))
      fun j => by rw [hg (.inr (.commit ..)) trivial]; rfl, PMF.pure_bind, w]
    rfl
  split at k
  · next j ej =>
    refine refused ?_ (by rw [ej]; exact k)
    have bad := List.find?_some ej
    unfold flag
    rw [run, value_bind, value_each, value_ite, if_neg fun w => of_decide_eq_true bad (congrFun w j)]
    rfl
  · next ej =>
    split at k
    · next eo => exact refused eo (by rw [ej]; exact k)
    · next f eo =>
      obtain ⟨⟨y, out⟩, rfl, k1, k2⟩ := k
      rw [eo] at step
      refine ⟨.gave [bitsBytes f.bits], _, _, _, ?_, fun _ => by simp only [serve, e1, er, bind_tc_ok, ← k2],
        h.step e1 e2 e3 hx ha (u := .flagged y) (k := .flagged) (w := .flagged f) k1⟩
      simp only [front, e2, ed, if_neg len]
      rw [below_then, step, PMF.pure_bind]; rfl

theorem follows_reveal (n : ℕ) (request ctx msg : Slice U8) : Follows (R Y.r) g seeds raw coins (.reveal n request ctx msg) := by
  refine follows_of fun s t m h => ?_
  obtain ⟨x, c, a, cm, e1, e2, e3, hx, ha, hc⟩ | ⟨n1, n2⟩ := (h.states n).committed
  swap
  · exact ⟨.away, s, t, m, by simp only [front]; rfl, fun _ => by simp only [serve], h⟩
  by_cases room : Room (G := Y.G) s.bound a.i
  swap
  · exact ⟨.away, s, t, m, by simp only [front, e2, room_iff h, if_neg room]; rfl, fun _ => by simp only [serve, e1, if_neg room], h⟩
  obtain ⟨res, er, k⟩ := WP.spec_imp_exists (M.reveal _ hr x a c a cm hx hc request ctx msg)
  rw [if_neg (own a)] at k
  split at k
  · next len =>
    obtain ⟨_, rfl, w⟩ := k
    exact ⟨.refused .malformed, _, _, m, by simp only [front, e2, room_iff h, if_pos room, if_pos len]; rfl,
      fun _ => by simp only [serve, e1, if_pos room, er, bind_tc_ok, w], h.drop e1 e2 e3 hx ha⟩
  next len =>
  dsimp only at k
  have refused (no : ¬ ((bytes ctx.val).length < 256 ∧ (revealOf Y.r (bytes request.val)).1 a.i = cm.cm))
      (k : Refuses res (if (revealOf Y.r (bytes request.val)).1 a.i ≠ cm.cm then .coordinator else .refused)) :
      ∃ said s' t' m', below g (front (shown (G := Y.G) (ekOf seeds)) (.inr (.reveal n request ctx msg)) t) (seeds, coins, m) =
        PMF.pure ((said, t'), seeds, coins, m') ∧ (∀ f, serve seeds raw f (.reveal n request ctx msg) s = ok (said, s')) ∧
        Sim g (R Y.r) s' t' m' := by
    obtain ⟨err, rfl, w⟩ := k
    refine ⟨.refused (why err), _, _, _, ?_, fun _ => by simp only [serve, e1, if_pos room, er, bind_tc_ok],
      h.step e1 e2 e3 hx ha (u := .spent) (k := .spent) (w := .spent) trivial⟩
    simp only [front, e2, room_iff h, if_pos room, if_neg len]
    refine (below_ask g _ _ _).trans ?_
    simp only [ans, answer, e3, if_pos (h.bound ▸ room), Hop.fixed_map, reveal]
    rw [if_neg no, w]
    exact (congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
  split at k
  · next ne => exact refused (fun w => ne w.2) (by rw [if_pos ne]; exact k)
  next eq =>
  split at k
  · next long => exact refused (fun w => by have := w.1; rw [bytes_length] at this; exact absurd long (not_le.2 this)) (by rw [if_neg eq]; exact k)
  obtain ⟨e, ee, ⟨v, out⟩, rfl, k1, k2, k3⟩ := k
  have next := h.at n (bound := (a.i, e.ssid, bytes ctx.val, bytes msg.val) :: s.bound) (by simp [h.length]) (by simp [h.marks])
    (set_other _ n (a.i, x, .revealed v)) (set_other _ n (a.i, .revealed (revealOf Y.r (bytes request.val)).1)) (set_other _ n (a, .revealed cm e))
    (by rw [set_here e1, set_here e2, set_here e3]; exact ⟨hx, rfl, rfl, ha, k1, (reveal_cms ee).symm⟩)
  refine ⟨.gave [bs cm.sd], _, _, _, ?_, fun _ => ?_, next⟩
  · simp only [front, e2, room_iff h, if_pos room, if_neg len]
    refine (below_ask g _ _ _).trans ?_
    simp only [ans, answer, e3, if_pos (h.bound ▸ room), Hop.fixed_map, ((tidy_reveal a cm _ _ _ _).law hg).1, PMF.pure_map]
    rw [show value (oracle O) _ = some e from ee, List.map_cons, ← h.noted, h.bound]; rfl
  · simp only [serve, e1, if_pos room, er, bind_tc_ok, ← k2, ← k3]
end AllLive.Tie
