import Refine.GyreHelpedBatch.Proof.SoundWalk
import GyreHelped.Engine.Proof.Correct
/-! # What the rounds of one helper keep -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Function Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open gyre_helped.wire (Abort)

variable {O : Oracles} {g : Geometry} {S α β : Type} {w : Part g α} {y y' y'' : Helper g} {b r : Bytes}

/-! ## The cases of a round -/

/-- The MACs `t` of the other helpers hold. -/
def Tested (O : Oracles) (w : Part g α) (y : Helper g) (t : Fin g.M → Bytes) : Prop :=
  ∀ i, i ≠ w.me → t i = y.mac O w i w.me (y.echoStage (y.node O w))
theorem hear_cases (h : y.hear O w b = .ok y') :
    (∃ k v t, y.node O w = .take k ∧ readDelivery (fun i => sentCount (y.counts.getLastD ⟨0, 0⟩) i w.me) b = some (v, t) ∧
      y' = { y.after [.taken] with got := y.got ++ [v] }) ∨
    (∃ k v t, y.node O w = .echo (.take k) ∧ readDelivery (fun i => sentCount (y.counts.getLastD ⟨0, 0⟩) i w.me) b = some (v, t) ∧
      Tested O w y t ∧ y' = { y.after [.echoed, .taken] with got := y.got ++ [v] }) ∨
    (∃ k v t, y.node O w = .echo k ∧ (∀ k', k ≠ .take k') ∧ readDelivery 0 b = some (v, t) ∧ Tested O w y t ∧ y' = y.after [.echoed]) ∨
    (∃ v k o, y.node O w = .show v k ∧ readLanes g.κ v.length b = some o ∧
      y' = { (y.absorb O b).after [.shown o] with pairs := y.pairs + (v.map (·.pairs.length)).sum }) ∨
    ∃ v k L, y.node O w = .list v k ∧ readLists g.M v.length b = some L ∧ L w.me = v.map (·.1) ∧
      (∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (L a).getD i 0) ∧
      y' = (y.absorb O b).after [.listed (polysOf g.M v.length L)] := by
  unfold Helper.hear at h
  dsimp only at h
  split at h
  · split at h
    · exact .inl ⟨_, _, _, ‹_›, ‹_›, (Except.ok.inj h).symm⟩
    · cases h
  · split at h
    · split_ifs at h with ht
      exact .inr (.inl ⟨_, _, _, ‹_›, ‹_›, ht, (Except.ok.inj h).symm⟩)
    · cases h
  · split at h
    · split_ifs at h with ht
      exact .inr (.inr (.inl ⟨_, _, _, ‹_›, fun k' e => ‹∀ k', _ = Plan.take k' → False› k' e, ‹_›, ht, (Except.ok.inj h).symm⟩))
    · cases h
  · split at h
    · exact .inr (.inr (.inr (.inl ⟨_, _, _, ‹_›, ‹_›, (Except.ok.inj h).symm⟩)))
    · cases h
  · split at h
    · split_ifs at h with h1 h2
      exact .inr (.inr (.inr (.inr ⟨_, _, _, ‹_›, ‹_›, not_not.1 h1, h2, (Except.ok.inj h).symm⟩)))
    · cases h
  · cases h
theorem toss_cases (y : Helper g) : (∃ t k, y.node O w = .coin t k ∧ y.toss O w = y.after [.coin (y.coin O t)]) ∨
    ((∀ t k, y.node O w ≠ .coin t k) ∧ y.toss O w = y) := by
  unfold Helper.toss
  split
  · exact .inl ⟨_, _, ‹_›, rfl⟩
  · exact .inr ⟨‹_›, rfl⟩
theorem speak_cases (h : y.speak O w = .ok (r, y')) :
    (∃ a c k, y.node O w = .deal a c k ∧ y' = { y.after [.dealt] with counts := y.counts ++ [⟨a, c⟩] } ∧
      r = y.route O w (Deal.sent g ⟨a, c⟩ (y.streams O w y.counts.length) w.me) (match k with | .echo _ => some 0 | _ => none)) ∨
    (∃ v k, y.node O w = .show v k ∧ y' = y ∧
      r = 3 :: wire (v.mapIdx fun i s => s.value - (y.held O w (takesIn y.view - 1)).2 (coversUsed y.view + i))) ∨
    (∃ k, y.node O w = .echo k ∧ y' = y ∧ r = y.route O w (fun _ => []) (some (y.echoStage (.echo k)))) ∨
    (∃ v k, y.node O w = .list v k ∧ y' = y ∧ r = 4 :: wire (v.map (·.1))) ∨
    ∃ a, y.node O w = .pass a ∧ y' = { y with stage := .passed } ∧ r = [] := by
  unfold Helper.speak at h
  split at h
  · split_ifs at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact .inl ⟨_, _, _, ‹_›, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact .inr (.inl ⟨_, _, ‹_›, rfl, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact .inr (.inr (.inl ⟨_, ‹_›, rfl, rfl⟩))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact .inr (.inr (.inr (.inl ⟨_, _, ‹_›, rfl, rfl⟩)))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact .inr (.inr (.inr (.inr ⟨_, ‹_›, rfl, rfl⟩)))
  · cases h
/-- The helper as it names its batch. -/
def namedAs (O : Oracles) (w : Part g α) (y : Helper g) (b : Bytes) : Helper g :=
  { y with stage := .running, rid := ofFn (O.digest (label "batch") [w.kid, w.task, b]),
           dg := ofFn (O.digest (label "batch") [w.kid, w.task, b]) }
theorem round_cases (O : Oracles) (w : Part g α) (y : Helper g) (b : Bytes) :
    (∃ e, y.round O w b = (.error e, { y with stage := .failed })) ∨
    (y.stage = .passed ∧ y.round O w b = (.error .Step, y)) ∨
    (y.stage = .start ∧ y.round O w b = (.ok (1 :: w.nonce O), { y with stage := .nonces })) ∨
    (y.stage = .nonces ∧ ∃ r y', (namedAs O w y b).speak O w = .ok (r, y') ∧ y.round O w b = (.ok r, y')) ∨
    (y.stage = .running ∧ ∃ y₁ r y', y.hear O w b = .ok y₁ ∧ (y₁.toss O w).speak O w = .ok (r, y') ∧ y.round O w b = (.ok r, y')) := by
  unfold Helper.round
  dsimp only
  cases hs : y.stage with
  | start => dsimp only; split_ifs; exacts [.inr (.inr (.inl ⟨rfl, rfl⟩)), .inl ⟨_, rfl⟩]
  | nonces =>
    dsimp only
    split_ifs
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · cases e : (namedAs O w y b).speak O w with
      | error x => exact .inl ⟨x, by unfold namedAs at e; rw [e]⟩
      | ok x => exact .inr (.inr (.inr (.inl ⟨rfl, x.1, x.2, rfl, by unfold namedAs at e; rw [e]⟩)))
  | running =>
    dsimp only
    cases e : y.hear O w b with
    | error x => exact .inl ⟨x, rfl⟩
    | ok y₁ => cases e' : (y₁.toss O w).speak O w with
      | error x => exact .inl ⟨x, by simp only [Except.bind, e']⟩
      | ok x => exact .inr (.inr (.inr (.inr ⟨rfl, y₁, x.1, x.2, rfl, e', by simp only [Except.bind, e']⟩)))
  | passed => exact .inr (.inl ⟨rfl, rfl⟩)
  | failed => exact .inl ⟨.Step, by cases y; cases hs; rfl⟩

/-! ## One round on the skeleton -/

def Part.plan (w : Part g α) (τ τ' : ℕ → Fq) : Plan g.κ Fq α :=
  batch g (At g.κ (helperPt w.me)) w.z.randoms w.z.covers τ τ' (w.c τ)
/-- The plan on the tapes that the helper holds. -/
def Helper.plan (O : Oracles) (w : Part g α) (y : Helper g) : Plan g.κ Fq α := w.plan (y.held O w 0).1 (y.held O w 1).1
theorem node_plan : y.node O w = (y.plan O w).run y.view := rfl
/-- On all tapes the plan has the shape `K`. -/
def Skel (w : Part g α) (K : Plan g.κ S β) (f : Fq → S) (h : α → β) : Prop := ∀ τ τ', (w.plan τ τ').map f h = K
variable {K : Plan g.κ S β} {f : Fq → S} {fα : α → β}
theorem Skel.run (hK : Skel w K f fα) (y : Helper g) : K.run y.view = (y.node O w).map f fα := by
  rw [← hK (y.held O w 0).1 (y.held O w 1).1, Plan.run_map]; rfl

theorem snoc_prefix {γ : Type} {V W U : List γ} {e : γ} (h : V ++ [e] <+: W ++ U) : V ++ [e] <+: W ∨ ∃ U', V = W ++ U' ∧ U' ++ [e] <+: U := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append W U) with h1 | ⟨Z, hZ⟩
  · exact .inl h1
  · rcases List.eq_nil_or_concat' Z with rfl | ⟨Z', z, rfl⟩
    · exact .inl (by rw [← hZ]; simp)
    · rw [← List.append_assoc] at hZ
      obtain ⟨rfl, e1⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.1 e1
      exact .inr ⟨Z', rfl, by rwa [List.append_assoc, List.prefix_append_right_inj] at h⟩
/-- The helper's plan lists values at `V`, and lists through its own values that fit their degrees give `ps`. -/
def Took (w : Part g α) (c : Plan g.κ Fq α) (V : List (Input g.κ)) (ps : List Fq[X]) : Prop :=
  ∃ v k L, c.run V = .list v k ∧ ((∀ a, (L a).length = v.length) ∧ L w.me = v.map (·.1) ∧
    ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (L a).getD i 0) ∧ ps = polysOf g.M v.length L
/-- A step from `y` to `y'` that took the broadcasts `bs`. -/
structure Adv (O : Oracles) (w : Part g α) (K : Plan g.κ S β) (y y' : Helper g) (bs : List Bytes) : Prop where
  rid : y'.rid = y.rid
  got : y.got <+: y'.got
  view : y.view <+: y'.view
  takes : y.got.length = takesIn y.view → y'.got.length = takesIn y'.view
  walk : Treks O K y.view y.dg bs y'.view y'.dg
  lists : ∀ V ps, V ++ [.listed ps] <+: y'.view → V ++ [.listed ps] <+: y.view ∨ V = y.view ∧ Took w (y.plan O w) V ps
/-- A step that took nothing. -/
structure Quiet (O : Oracles) (K : Plan g.κ S β) (y y' : Helper g) : Prop where
  rid : y'.rid = y.rid
  got : y'.got = y.got
  dg : y'.dg = y.dg
  view : ∃ U, y'.view = y.view ++ U ∧ ∀ e ∈ U, e = .dealt ∨ ∃ r, e = .coin r
  walk : Treks O K y.view y.dg [] y'.view y'.dg
theorem Quiet.refl : Quiet O K y y := ⟨rfl, rfl, rfl, ⟨[], by simp, by simp⟩, .refl⟩
theorem Adv.refl : Adv O w K y y [] := ⟨rfl, List.prefix_rfl, List.prefix_rfl, id, .refl, fun _ _ => .inl⟩
theorem takes_append {κ : ℕ} (V U : List (Input κ)) : takesIn (V ++ U) = takesIn V + takesIn U := by simp [takesIn]
theorem Adv.quiet {bs} (h : Adv O w K y y' bs) (h' : Quiet O K y' y'') : Adv O w K y y'' bs := by
  obtain ⟨U, hU, hq⟩ := h'.view
  have h0 : takesIn U = 0 := by
    unfold takesIn
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e he
    rcases hq e he with rfl | ⟨r, rfl⟩ <;> simp
  refine ⟨h'.rid.trans h.rid, h'.got ▸ h.got, h.view.trans (hU ▸ List.prefix_append _ _),
    fun e => by rw [h'.got, hU, takes_append, h0, h.takes e]; rfl, by simpa using h.walk.trans h'.walk, fun V ps hV => ?_⟩
  rcases snoc_prefix (hU ▸ hV) with h1 | ⟨U', -, h1⟩
  · exact h.lists V ps h1
  · rcases hq (.listed ps) (h1.subset (by simp)) with e | ⟨r, e⟩ <;> cases e
theorem quiet_toss (hK : Skel w K f fα) (y : Helper g) : Quiet O K y (y.toss O w) ∧ (y.toss O w).stage = y.stage := by
  rcases toss_cases (O := O) (w := w) y with ⟨t, k, hn, e⟩ | ⟨-, e⟩ <;> rw [e]
  · refine ⟨⟨rfl, rfl, rfl, ⟨_, rfl, by simp⟩, .one fun r => ?_⟩, rfl⟩
    rw [coin_eq]
    exact walk_coin (by rw [hK.run (O := O), hn]; rfl)
  · exact ⟨.refl, rfl⟩
theorem quiet_speak (hK : Skel w K f fα) (h : y.speak O w = .ok (r, y')) : Quiet O K y y' ∧
    (y'.stage = y.stage ∨ y'.stage = .passed ∧ y'.view = y.view ∧ ∃ a, y.node O w = .pass a) := by
  rcases speak_cases h with ⟨a, c, k, hn, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨a, hn, rfl, -⟩
  · exact ⟨⟨rfl, rfl, rfl, ⟨_, rfl, by simp⟩, .one fun r => walk_deal (by rw [hK.run (O := O), hn]; rfl)⟩, .inl rfl⟩
  · exact ⟨.refl, .inl rfl⟩
  · exact ⟨.refl, .inl rfl⟩
  · exact ⟨.refl, .inl rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, ⟨[], by simp, by simp⟩, .refl⟩, .inr ⟨rfl, rfl, a, hn⟩⟩
theorem readLists_length {M n : ℕ} {L} (h : readLists M n b = some L) (a : Fin M) : (L a).length = n := by
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact x.2 a
theorem adv_hear (hK : Skel w K f fα) (h : y.hear O w b = .ok y') : y'.stage = y.stage ∧
    ((Adv O w K y y' [] ∧ y'.dg = y.dg) ∨ (Adv O w K y y' [b] ∧ y'.dg = nextDg O y.dg b)) := by
  have no {U : List (Input g.κ)} (hU : ∀ ps, .listed ps ∉ U) (V ps) (hV : V ++ [.listed ps] <+: y.view ++ U) :
      V ++ [.listed ps] <+: y.view ∨ V = y.view ∧ Took w (y.plan O w) V ps :=
    (snoc_prefix hV).imp_right fun ⟨_, _, h1⟩ => absurd (h1.subset (by simp)) (hU ps)
  have hr := hK.run (O := O) y
  rcases hear_cases h with ⟨k, v, t, hn, -, rfl⟩ | ⟨k, v, t, hn, -, -, rfl⟩ | ⟨k, v, t, hn, -, -, -, rfl⟩ | ⟨v, k, o, hn, ho, rfl⟩ |
    ⟨v, k, L, hn, hL, h1, h2, rfl⟩ <;> rw [hn] at hr <;> refine ⟨rfl, ?_⟩
  · exact .inl ⟨⟨rfl, List.prefix_append _ _, List.prefix_append _ _, fun e => by simp [Helper.after, takes_append, e]; rfl,
      .one fun r => walk_take hr, no (by simp)⟩, rfl⟩
  · refine .inl ⟨⟨rfl, List.prefix_append _ _, List.prefix_append _ _, fun e => by simp [Helper.after, takes_append, e]; rfl,
      ?_, no (by simp)⟩, rfl⟩
    have := (Treks.one (O := O) (d := y.dg) (bs := []) fun r => walk_echo hr).trans
      (Treks.one (bs := []) fun r => walk_take (by rw [run_snoc, hr]; rfl))
    simpa [Helper.after] using this
  · exact .inl ⟨⟨rfl, List.prefix_rfl, List.prefix_append _ _, fun e => by simp [Helper.after, takes_append, e]; rfl,
      .one fun r => walk_echo hr, no (by simp)⟩, rfl⟩
  · exact .inr ⟨⟨rfl, List.prefix_rfl, List.prefix_append _ _, fun e => by simp [Helper.after, Helper.absorb, takes_append, e]; rfl,
      Treks.shown hr (by simpa using ho), no (by simp)⟩, rfl⟩
  · refine .inr ⟨⟨rfl, List.prefix_rfl, List.prefix_append _ _, fun e => by simp [Helper.after, Helper.absorb, takes_append, e]; rfl,
      by have := Treks.listed (O := O) (d := y.dg) hr (by simpa using hL); rwa [List.length_map] at this, fun V ps hV => (snoc_prefix hV).imp_right ?_⟩, rfl⟩
    rintro ⟨U, rfl, hU⟩
    obtain ⟨rfl, e⟩ : U = [] ∧ ps = polysOf g.M v.length L := by
      cases U with
      | nil => exact ⟨rfl, by simpa using hU⟩
      | cons _ _ => simpa using hU.length_le
    exact ⟨List.append_nil _, v, k, L, by rw [List.append_nil]; exact hn, ⟨readLists_length hL, h1, h2⟩, e⟩

/-- Once both takes are made, the plan stays. -/
theorem plan_stays (h1 : y'.rid = y.rid) (h2 : y.got <+: y'.got) (h3 : y.view <+: y'.view) (h4 : y.got.length = takesIn y.view)
    (h : 2 ≤ takesIn y.view) : y'.plan O w = y.plan O w := by
  have e (k) (hk : k < 2) : (y'.held O w k).1 = (y.held O w k).1 := by
    obtain ⟨Z, hZ⟩ := h2
    unfold Helper.held Helper.streams
    rw [if_pos (by have := takesIn_mono h3; omega), if_pos (by omega), h1, ← hZ, List.getD_append _ _ _ _ (by omega)]
  unfold Helper.plan
  rw [e 0 (by omega), e 1 (by omega)]

/-! ## All rounds -/

theorem after_snoc (l : List Bytes) : w.after O (l ++ [b]) = ((w.after O l).round O w b).2 := by simp [Part.after]
theorem round_adv (hK : Skel w K f fα) {y₁} (h : y.hear O w b = .ok y₁) (h' : (y₁.toss O w).speak O w = .ok (r, y')) :
    (y'.stage = y.stage ∨ y'.stage = .passed) ∧
      ((Adv O w K y y' [] ∧ y'.dg = y.dg) ∨ (Adv O w K y y' [b] ∧ y'.dg = nextDg O y.dg b)) := by
  obtain ⟨s1, a1⟩ := adv_hear hK h
  obtain ⟨q2, s2⟩ := quiet_toss (O := O) hK y₁
  obtain ⟨q3, s3⟩ := quiet_speak hK h'
  exact ⟨s3.imp (fun e => e.trans (s2.trans s1)) (·.1), a1.imp (fun a => ⟨(a.1.quiet q2).quiet q3, q3.dg.trans (q2.dg.trans a.2)⟩)
    fun a => ⟨(a.1.quiet q2).quiet q3, q3.dg.trans (q2.dg.trans a.2)⟩⟩
/-- What holds of a running helper. -/
structure Going (O : Oracles) (w : Part g α) (K : Plan g.κ S β) (H : Bytes × List Bytes → Prop) (y : Helper g) : Prop where
  takes : y.got.length = takesIn y.view
  walk : ∃ bs, Chain O H bs y.dg ∧ Treks O K [] y.rid bs y.view y.dg
  lists : ∀ V ps, V ++ [.listed ps] <+: y.view → Took w (y.plan O w) V ps
theorem Going.adv {H bs} (h : Going O w K H y) (a : Adv O w K y y' bs) (hc : ∀ l, Chain O H l y.dg → Chain O H (l ++ bs) y'.dg) :
    Going O w K H y' := by
  obtain ⟨l, c, hw⟩ := h.walk
  refine ⟨a.takes h.takes, ⟨_, hc l c, a.rid ▸ hw.trans a.walk⟩, fun V ps hV => ?_⟩
  obtain ⟨hv, ht⟩ : V <+: y.view ∧ Took w (y.plan O w) V ps := (a.lists V ps hV).elim
    (fun h1 => ⟨(List.prefix_append _ _).trans h1, h.lists V ps h1⟩) fun h1 => ⟨h1.1 ▸ List.prefix_rfl, h1.2⟩
  obtain ⟨v, k, L, hn, -⟩ := id ht
  rwa [plan_stays a.rid a.got a.view h.takes ((Shape.batch_list_takes _ _ _ _ _ _ _ hn).trans (takesIn_mono hv))]
/-- Before the batch has a name nothing is held, and a running helper keeps `Going`. -/
theorem after_inv (hK : Skel w K f fα) {H : Bytes × List Bytes → Prop} (l : List Bytes)
    (hH : ∀ l₀ b, l₀ ++ [b] <+: l → H (label "batch", [w.kid, w.task, b]) ∧ H (label "common", [(w.after O l₀).dg, b])) :
    ((w.after O l).stage = .start ∨ (w.after O l).stage = .nonces → (w.after O l).view = [] ∧ (w.after O l).got = []) ∧
      ((w.after O l).stage = .running → Going O w K H (w.after O l)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  | append_singleton l b ih =>
    obtain ⟨i1, i2⟩ := ih fun l₀ b' h => hH l₀ b' (h.trans (List.prefix_append _ _))
    obtain ⟨h1, h2⟩ := hH l b List.prefix_rfl
    rw [after_snoc]
    generalize w.after O l = y at i1 i2 h2 ⊢
    rcases round_cases O w y b with ⟨e, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, r, y', h, hr⟩ | ⟨hs, y₁, r, y', h, h', hr⟩ <;> rw [hr]
    · exact ⟨fun h => by simp at h, fun h => by cases h⟩
    · exact ⟨i1, i2⟩
    · exact ⟨fun _ => i1 (.inl hs), fun h => by cases h⟩
    · obtain ⟨q, s⟩ := quiet_speak hK h
      obtain ⟨v0, g0⟩ := i1 (.inr hs)
      refine ⟨fun e => ?_, fun _ => Going.adv (y := namedAs O w y b) ⟨by simp [namedAs, v0, g0, takesIn], ⟨[], .start h1, ?_⟩, fun V ps hV => ?_⟩
        (Adv.refl.quiet q) fun l c => by rw [List.append_nil, q.dg]; exact c⟩
      · rcases s with s | s <;> simp_all [namedAs]
      · show Treks O K [] _ [] y.view _
        rw [v0]; exact .refl
      · simp [namedAs, v0] at hV
    · obtain ⟨s, a⟩ := round_adv hK h h'
      refine ⟨fun e => by rcases s with s | s <;> simp_all, fun _ => ?_⟩
      rcases a with ⟨a, e⟩ | ⟨a, e⟩
      · exact (i2 hs).adv a fun l c => by rw [List.append_nil]; exact e ▸ c
      · exact (i2 hs).adv a fun l c => e ▸ .next c h2
/-- A later state of a running helper. -/
structure Far (O : Oracles) (K : Plan g.κ S β) (y y' : Helper g) : Prop where
  rid : y'.rid = y.rid
  got : y.got <+: y'.got
  view : y.view <+: y'.view
  walk : ∃ bs, Treks O K y.view y.dg bs y'.view y'.dg
  late : y'.stage ≠ .start ∧ y'.stage ≠ .nonces
theorem after_far (hK : Skel w K f fα) {l l' : List Bytes} (hl : l <+: l') (hs : (w.after O l).stage = .running) :
    Far O K (w.after O l) (w.after O l') := by
  obtain ⟨Z, rfl⟩ := hl
  induction Z using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨rfl, List.prefix_rfl, List.prefix_rfl, ⟨_, .refl⟩, by simp [hs]⟩
  | append_singleton Z b ih =>
    rw [← List.append_assoc, after_snoc]
    generalize w.after O (l ++ Z) = y' at ih ⊢
    rcases round_cases O w y' b with ⟨e, hr⟩ | ⟨hs', hr⟩ | ⟨hs', hr⟩ | ⟨hs', -⟩ | ⟨hs', y₁, r, y'', h, h', hr⟩
    · rw [hr]; exact ⟨ih.rid, ih.got, ih.view, ih.walk, by simp⟩
    · rw [hr]; exact ih
    · exact absurd hs' ih.late.1
    · exact absurd hs' ih.late.2
    · obtain ⟨s, a⟩ := round_adv hK h h'
      obtain ⟨bs, a⟩ : ∃ bs, Adv O w K y' y'' bs := a.elim (fun a => ⟨_, a.1⟩) fun a => ⟨_, a.1⟩
      obtain ⟨bs', hw⟩ := ih.walk
      rw [hr]
      exact ⟨a.rid.trans ih.rid, ih.got.trans a.got, ih.view.trans a.view, ⟨_, hw.trans a.walk⟩, by rcases s with s | s <;> simp_all⟩
/-- A helper passes in a round that accepts its last echo. -/
theorem after_passed (hK : Skel w K f fα) (l : List Bytes) (hs : (w.after O l).stage = .passed) :
    ∃ l₀ b k o, l₀ ++ [b] <+: l ∧ (w.after O l₀).stage = .running ∧ (w.after O l₀).node O w = .echo k ∧
      ((w.after O l₀).round O w b).1.isOk ∧ (w.after O l).view = (w.after O l₀).view ++ [.echoed] ∧ (w.after O l).node O w = .pass o := by
  induction l using List.reverseRecOn with
  | nil => cases hs
  | append_singleton l b ih =>
    have i1 := (after_inv (O := O) hK (H := fun _ => True) l fun _ _ _ => ⟨trivial, trivial⟩).1
    rw [after_snoc] at hs ⊢
    have last {y : Helper g} {o} (h : y.node O w = .pass o) : ∃ V, y.view = V ++ [.echoed] :=
      (Shape.batch_pass_echo _ _ _ _ _ _ _ h).imp fun _ h => h.1
    rcases round_cases O w (w.after O l) b with ⟨e, hr⟩ | ⟨hs', hr⟩ | ⟨hs', hr⟩ | ⟨hs', r, y', h, hr⟩ | ⟨hs', y₁, r, y', h, h', hr⟩ <;>
      rw [hr] at hs
    · cases hs
    · obtain ⟨l₀, b', k, o, h1, h2⟩ := ih hs'
      exact ⟨l₀, b', k, o, h1.trans (List.prefix_append _ _), by rw [hr]; exact h2⟩
    · cases hs
    · rcases (quiet_speak hK h).2 with s | ⟨-, -, o, s⟩
      · cases s.symm.trans hs
      · obtain ⟨V, hV⟩ := last s
        simp [namedAs, (i1 (.inr hs')).1] at hV
    · obtain ⟨-, s | ⟨-, hv, o, s⟩⟩ := quiet_speak hK h'
      · cases hs'.symm.trans (((adv_hear hK h).1.symm.trans ((quiet_toss (O := O) hK y₁).2.symm.trans s.symm)).trans hs)
      obtain ⟨V, hV⟩ := last s
      have hn : y'.node O w = .pass o := by
        rcases speak_cases h' with ⟨_, _, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, -, rfl, -⟩
        all_goals first | exact s | cases e.symm.trans s
      rcases toss_cases (O := O) (w := w) y₁ with ⟨t, k, -, e⟩ | ⟨-, e⟩ <;> rw [e] at hV hv
      · cases List.singleton_inj.1 (List.append_inj' hV rfl).2
      rcases hear_cases h with ⟨k, v, t, -, -, rfl⟩ | ⟨k, v, t, -, -, -, rfl⟩ | ⟨k, v, t, he, -, -, -, rfl⟩ | ⟨v, k, o, -, -, rfl⟩ |
        ⟨v, k, L, -, -, -, -, rfl⟩
      · cases List.singleton_inj.1 (List.append_inj' hV rfl).2
      · simpa [Helper.after] using congrArg List.getLast? hV
      · exact ⟨l, b, k, o, List.prefix_rfl, hs', he, by rw [hr]; rfl, by rw [hr]; exact hv, by rw [hr]; exact hn⟩
      · cases List.singleton_inj.1 (List.append_inj' hV rfl).2
      · cases List.singleton_inj.1 (List.append_inj' hV rfl).2
end Refine.GyreHelpedBatch
