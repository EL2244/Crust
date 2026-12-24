import RimeCapped.Levers.Proof.Any.End.Sound
/-! # Any T of N: what the moves keep of one team -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some hro_none mem_hro Loaded ball)
open Levers.End (Tidy fill fill_off len_input ball_update)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {shown : Key G} {c : Core.Call G} {u : Joint S} {T : Table}
  {x : Joint S × Table} {m : Name G} {t : Team G} {i : Party G}

theorem Sound.name_lt (h : Sound (u, T)) (e : u.s.log.teams m = some t) : m.2 < (u.b.books m.1).att :=
  let ⟨_, hv, _⟩ := (h.member m t e).2 m (h.member m t e).1; h.drawn m _ hv
theorem teams_drawn (l : Log G) {n : Name G} (h : m ≠ n) (ℓ join k keys v w) : (l.drawn n ℓ join k keys v w).teams m = l.teams m := by
  cases join
  · rfl
  · exact update_of_ne h _ _
theorem stage_drawn (l : Log G) {n n' : Name G} (h : n' ≠ n) (ℓ join k keys v w) :
    ((l.drawn n ℓ join k keys v w).attempts n').map (·.stage) = (l.attempts n').map (·.stage) := by
  cases join
  · exact congrArg _ (update_of_ne h _ _)
  · simp only [Core.Record.drawn, Core.Record.put, Option.elim_some, update_of_ne h, Option.map_map]
    congr 1; funext v; simp only [comp_apply]; split_ifs <;> rfl
/-- The count of attempts of i stays, or rises by one at a draw. -/
theorem Move.att (mv : Move shown c u T x) (i : Party G) : (x.1.b.books i).att = (u.b.books i).att ∨
    (x.1.b.books i).att = (u.b.books i).att + 1 ∧ ∃ ℓ join, c = .draw i ℓ join := by
  cases mv with
  | idle _ _ e => exact .inl (e i)
  | draw j ℓ join _ _ _ _ e =>
    by_cases h : i = j
    · subst h; exact .inr ⟨by simp only [Joint.drawn, drawnBox, update_self]; rfl, _, _, e⟩
    · exact .inl (by simp only [Joint.drawn, drawnBox, update_of_ne h])
  | put n v v' b _ _ _ _ _ e => obtain rfl | ⟨_, _, -, rfl⟩ := e <;> exact .inl rfl
  | respond => exact .inl (att_update (b := u.b.books) (by rfl) i)
  | _ => exact .inl rfl
theorem Move.att_le (mv : Move shown c u T x) (i : Party G) : (u.b.books i).att ≤ (x.1.b.books i).att := by
  obtain e | ⟨e, -⟩ := mv.att i <;> omega
theorem Move.lost (mv : Move shown c u T x) (h : u.s.lost) : x.1.s.lost := by
  cases mv with
  | lose => rfl
  | fail => rfl
  | _ => exact h
/-- The record of a team that was drawn stays, unless the step aims it. -/
theorem Move.team (mv : Move shown c u T x) (h : m.2 < (u.b.books m.1).att) : x.1.s.log.teams m = u.s.log.teams m ∨
    ∃ n aim z q coins, c = .reveal n aim ∧ aimedAt u.s n aim = some z ∧ z.m = m ∧ x.1.s.log.teams m = some (z.team q coins) := by
  cases mv with
  | draw => exact .inl (teams_drawn _ (by rintro rfl; exact lt_irrefl _ h) ..)
  | aim n aim z q coins p os e ea =>
    by_cases hz : z.m = m
    · exact .inr ⟨n, aim, z, q, coins, e, ea, hz, hz ▸ update_self ..⟩
    · exact .inl (update_of_ne (Ne.symm hz) _ _)
  | _ => exact .inl rfl
/-- The stage of an attempt after a move: it stays, or the old and the new stage are related as the moves allow. -/
theorem Move.stage (mv : Move shown c u T x) (hs : Sound (u, T)) {n v} (ev : u.s.log.attempts n = some v) : ∃ v', x.1.s.log.attempts n = some v' ∧
    (v'.stage = v.stage ∨ (Early v'.stage → Early v.stage) ∧ (Sent v.stage → Sent v'.stage) ∧ (Sent v'.stage → Sent v.stage ∨
      c = .flag n ∧ ∃ y, u.s.log.member n .shown = some y ∧ flagOf y.2.2.1.1 y.2.1.val n.1)) := by
  have set {n' v₀ w} (e : u.s.log.attempts n' = some v₀) (f : n' = n → (Early w.stage → Early v₀.stage) ∧ (Sent v₀.stage → Sent w.stage) ∧
      (Sent w.stage → Sent v₀.stage ∨ c = .flag n ∧ ∃ y, u.s.log.member n .shown = some y ∧ flagOf y.2.2.1.1 y.2.1.val n.1)) :
      ∃ v', update u.s.log.attempts n' (some w) n = some v' ∧ (v'.stage = v.stage ∨ (Early v'.stage → Early v.stage) ∧ (Sent v.stage → Sent v'.stage) ∧
        (Sent v'.stage → Sent v.stage ∨ c = .flag n ∧ ∃ y, u.s.log.member n .shown = some y ∧ flagOf y.2.2.1.1 y.2.1.val n.1)) := by
    by_cases d : n' = n
    · subst d; cases e.symm.trans ev; exact ⟨w, update_self .., .inr (f rfl)⟩
    · exact ⟨v, (update_of_ne (Ne.symm d) _ _).trans ev, .inl rfl⟩
  cases mv with
  | draw j ℓ join keys k o =>
    have e := stage_drawn u.s.log (n := (j, (u.b.books j).att)) (n' := n) (by rintro rfl; exact lt_irrefl _ (hs.drawn _ v ev))
      ℓ join (Row.low k) keys k (fresh o)
    rw [ev] at e
    obtain ⟨v', e', e⟩ := Option.map_eq_some_iff.1 e
    exact ⟨v', e', .inl e⟩
  | put n' v₀ v' b e _ f f' g => exact set e fun _ => ⟨g, fun s => (f s).elim, fun s => (f' s).elim⟩
  | fail n' v₀ v' e _ f f' g => exact set e fun _ => ⟨fun s => (g s).elim, fun s => (f s).elim, fun s => (f' s).elim⟩
  | aim n' aim z _ _ _ _ _ e =>
    have := (aiming_some (aimedAt_some e).1).2.1
    refine set (aiming_some (aimedAt_some e).1).1 fun _ => ⟨fun _ => this, fun f => ?_, by simp [Sent]⟩
    revert this f; unfold Sent; cases z.v.stage <;> simp
  | flag n' y ec e =>
    refine set (member_some e).1 fun d => ⟨?_, by rw [(member_some e).2.1]; simp [Sent], fun s => .inr ⟨d ▸ ec, y, d ▸ e, ?_⟩⟩
    · dsimp only; split_ifs <;> simp [Early]
    · subst d; revert s; dsimp only; split_ifs with f
      exacts [fun _ => f, by simp [Sent]]
  | respond n' y _ _ _ e => exact set (member_some e).1 fun _ => ⟨by simp [Early], by simp [Sent], fun _ => .inl (by rw [(member_some e).2.1]; simp [Sent])⟩
  | _ => exact ⟨v, ev, .inl rfl⟩
theorem Move.sent (mv : Move shown c u T x) (hs : Sound (u, T)) {n} (h : ∃ v, u.s.log.attempts n = some v ∧ Sent v.stage) :
    ∃ v, x.1.s.log.attempts n = some v ∧ Sent v.stage :=
  let ⟨_, ev, s⟩ := h; let ⟨v', e, f⟩ := mv.stage hs ev; ⟨v', e, f.elim (· ▸ s) (·.2.1 s)⟩
theorem Move.ball (mv : Move shown c u T x) (hs : Sound (u, T)) : ball x.2 = ball T := by
  cases mv with
  | hash y T' e =>
    obtain rfl | ⟨e, o, rfl⟩ := e
    exacts [rfl, ball_update (fun l => by simpa [e] using hs.loaded y l) _]
  | aim n aim z _ _ _ os _ e =>
    exact funext fun o => congrArg (fun z : Option Out => sampleInBall (z.getD default))
      (fill_off (fun j c => len_input (aiming_some (aimedAt_some e).1).2.2.2.2.2.1 _ ((congrArg List.length c).trans (length_take48 o))) T os)
  | _ => rfl

/-- No member of the team t may be revealed any more. -/
def Shut (t : Team G) (u : Joint S) : Prop := ∀ n, Member t n → ∃ v, u.s.log.attempts n = some v ∧ ¬ Early v.stage
theorem Shut.move (h : Shut t u) (hs : Sound (u, T)) (mv : Move shown c u T x) : Shut t x.1 := fun n hn =>
  let ⟨_, ev, s⟩ := h n hn; let ⟨v', e, f⟩ := mv.stage hs ev; ⟨v', e, f.elim (· ▸ s) fun f => mt f.1 s⟩
theorem Shut.not_aimed (h : Shut t u) (hs : Sound (u, T)) (ht : u.s.log.teams m = some t) {n aim z} (e : aiming u.s.log n aim = some z) : z.m ≠ m := by
  rintro rfl
  obtain ⟨h1, h2, h3, -⟩ := aiming_some e
  obtain ⟨t', e1, e2⟩ := hs.team n _ _ h1 h3
  cases ht.symm.trans e1
  obtain ⟨v, ev, s⟩ := h n e2
  cases h1.symm.trans ev; exact s h2
theorem Shut.team (h : Shut t u) (hs : Sound (u, T)) (ht : u.s.log.teams m = some t) (mv : Move shown c u T x) : x.1.s.log.teams m = some t := by
  obtain e | ⟨_, _, _, _, _, -, e, em, -⟩ := mv.team (hs.name_lt ht)
  exacts [e.trans ht, (h.not_aimed hs ht (aimedAt_some e).1 em).elim]
/-- After its aim a team is shut. -/
theorem shut_aimed (hs : Sound (u, T)) {n aim z} (e : aiming u.s.log n aim = some z) (t' p) : Shut z.t (u.aimed n z t' p) := fun k hk => by
  obtain ⟨h1, -, h3, h4, -, -, h7⟩ := aiming_some e
  by_cases d : k = n
  · subst d; exact ⟨{ z.v with stage := .shown }, update_self .., by simp [Early]⟩
  obtain ⟨t', e1, e2⟩ := hs.team n _ _ h1 h3
  cases h4.symm.trans e1
  obtain ⟨v, ev, s⟩ := h7 k.1 hk.1 fun c => d (Prod.ext c (hk.2.trans (c ▸ e2.2.symm)))
  exact ⟨v, (update_of_ne d _ _).trans (by rw [← hk.2] at ev; exact ev), by simp [Early, s]⟩

/-- The team m writes no more, and each input that it owns and that was written lies in Y. -/
def Only (m : Name G) (Y : Set Bytes) (u : Joint S) : Prop := u.s.lost ∨ m.2 < (u.b.books m.1).att ∧
  (∀ t, u.s.log.teams m = some t → t.val.arm = none ∨ Shut t u) ∧ ∀ y, u.owner y = some m → (u.s.written y).isSome → y ∈ Y
theorem Only.move {Y} (h : Only m Y u) (hs : Sound (u, T)) (mv : Move shown c u T x) : Only m Y x.1 := by
  obtain h | ⟨h1, h2, h3⟩ := h
  · exact .inl (mv.lost h)
  refine .inr ⟨h1.trans_le (mv.att_le _), fun t e => ?_, ?_⟩
  · obtain e' | ⟨n, aim, z, q, coins, -, ea, rfl, e'⟩ := mv.team h1
    · exact (h2 t (e'.symm.trans e)).imp id (·.move hs mv)
    · cases e'.symm.trans e
      have ht := (aiming_some (aimedAt_some ea).1).2.2.2.1
      exact .inl (by have := (h2 _ ht).resolve_right fun s => s.not_aimed hs ht (aimedAt_some ea).1 rfl; cases q <;> exact this)
  cases mv with
  | aim n aim z q coins p os _ ea hp =>
    intro y hy hw
    by_cases hm : z.m = m
    · subst hm
      have ht := (aiming_some (aimedAt_some ea).1).2.2.2.1
      obtain rfl : p = none := Option.eq_none_iff_forall_ne_some.2 fun w e => by
        have := (hp w e).1; rw [(h2 _ ht).resolve_right fun s => s.not_aimed hs ht (aimedAt_some ea).1 rfl] at this; cases this
      exact h3 y ((owner_off fun j (e : z.y j = y) => (aimedAt_some ea).2 j (e ▸ (hs.written y hw).1)).symm.trans hy) hw
    · obtain ⟨ez, hz⟩ := owner_aimed hm hy
      exact h3 y hz (written_aimed (fun w hw => (hp w hw).2) ez ▸ hw)
  | _ => exact h3
/-- A value at an input that was met stays as it is, and so does its owner. -/
theorem Move.met (mv : Move shown c u T x) {y} (h : y ∈ u.s.met) : y ∈ x.1.s.met ∧ x.1.s.written y = u.s.written y ∧ x.1.owner y = u.owner y := by
  cases mv with
  | hash => exact ⟨List.mem_cons_of_mem _ h, rfl, rfl⟩
  | aim n aim z q coins p os _ ea hp =>
    have ne (j) : z.y j ≠ y := fun e => (aimedAt_some ea).2 j (e ▸ h)
    exact ⟨met_off h, written_aimed (fun w hw => (hp w hw).2) ne, owner_off ne⟩
  | _ => exact ⟨h, rfl, rfl⟩
/-- The inputs in Y belong to the team m, were met and were not written. -/
def Owned (m : Name G) (Y : Set Bytes) (u : Joint S) : Prop := ∀ y ∈ Y, u.owner y = some m ∧ u.s.written y = none ∧ y ∈ u.s.met
theorem Owned.move {Y} (h : Owned m Y u) (mv : Move shown c u T x) : Owned m Y x.1 := fun y hy =>
  let k := mv.met (h y hy).2.2; ⟨k.2.2.trans (h y hy).1, k.2.1.trans (h y hy).2.1, k.1⟩
theorem Move.owner (mv : Move shown c u T x) (hc : ∀ n aim z, c = .reveal n aim → aimedAt u.s n aim = some z → z.m ≠ m) (h : ∀ y, u.owner y ≠ some m) :
    ∀ y, x.1.owner y ≠ some m := by
  cases mv with
  | aim n aim z q coins p os e ea => exact fun y hy => h y (owner_aimed (hc n aim z e ea) hy).2
  | _ => exact h

theorem rearm_rearm {t' : Team G} (e : t'.S = t.S) (e' : t'.num = t.num) (arm arm') (b : Box.State S) :
    rearm m t' arm (rearm m t arm' b) = rearm m t arm b := by
  have h (n) : Member t' n ↔ Member t n := by rw [Member, e, e', Member]
  simp only [rearm, update_idem, Option.map_map]
  congr 1; funext n; congr 1; funext v
  by_cases hn : Member t n <;> simp only [comp_apply, relead, h, hn, if_true, if_false]
/-- The toss and the arm of the team that was just drawn. -/
theorem arms_drawn_self (hs : Sound (u, T)) {ℓ} {j : Join G} (h : u.s.log.MayJoin (i, (u.b.books i).att) j) (keys k τ τ' v o) :
    arms (i, (u.b.books i).att) ⟨j.S, j.num, Row.low k + j.base, j.offsets, keys, none, τ'⟩ τ (armOf shown v i (some j) o)
      (u.drawn i ℓ (some j) keys k τ' none) = u.drawn i ℓ (some j) keys k τ (armOf shown v i (some j) o) := by
  simp only [arms, retoss, rearm, Joint.drawn, drawnBox, Core.Record.drawn, Option.elim_some, update_idem, Option.map_map]
  congr 2; funext n
  refine Option.map_congr fun e he => ?_
  simp only [comp_apply, Option.not_mem_none, false_and, exists_false, if_false, relead]
  by_cases hn : Member ⟨j.S, j.num, Row.low k + j.base, j.offsets, keys, none, τ'⟩ n
  all_goals rcases ea : armOf shown v i (some j) o with _ | y
  · simp only [if_pos hn, Option.not_mem_none, false_and, exists_false, if_false, Option.map_none]
    by_cases en : n = (i, (u.b.books i).att)
    · subst en; cases (update_self _ _ _).symm.trans he; rfl
    rw [update_of_ne en] at he
    obtain ⟨w, hw, -, ew⟩ := h.2.2 n.1 (mem_erase.2 ⟨fun e => en (Prod.ext e (hn.2.trans (by rw [e]; exact h.2.1))), hn.1⟩)
    obtain ⟨e1, e2, _ | m', e4, e5⟩ := e
    · rfl
    · obtain ⟨w', hw', ew'⟩ := hs.lead n _ m' he rfl
      rw [show j.num n.1 = n.2 from hn.2.symm] at hw
      cases hw'.symm.trans hw
      cases ew.symm.trans ew'
  rotate_left
  · simp only [if_neg hn, Option.not_mem_none, false_and, exists_false, if_false]
  all_goals
    obtain ⟨j', c', hj, rfl⟩ := mem_armOf ea
    cases hj
    have e := members_iff (n := (i, (u.b.books i).att)) h.1 h.2.1 shown v c' n
  · rw [if_neg hn, if_neg fun ⟨_, e1, e2⟩ => hn (e.1 (Option.some.inj e1 ▸ e2))]
  · rw [if_pos hn, if_pos ⟨_, rfl, e.2 hn⟩]; rfl
end RimeCapped.Levers.Any.End
