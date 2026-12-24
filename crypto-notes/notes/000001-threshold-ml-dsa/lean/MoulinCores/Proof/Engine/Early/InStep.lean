import MoulinCores.Proof.Engine.Early.InStepInv

/-! # Beside the simulator, rounds that were sent show in the record -/
noncomputable section
namespace MoulinCores.Run.InStep
open Common Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread LateLeft Soon
variable [Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') (key : KeyOnly.Key) {α : Type}
variable (F C C') in
abbrev St := (Steps p × Prop) × Left F C C' × Tab (ZV F C C')
/-- The client beside the left host. -/
abbrev below (strict : Prop) := under (soonL N X key) (step strict)
theorem below_act (strict : Prop) (c) (u : St F C C') :
    below N X key strict c u = (lawWith (soonL N X key) (act strict c u.1.1) u.2).map fun r => (r.1.1, (r.1.2, u.1.2 ∨ ¬ True), r.2) := by
  rw [below, under, step, lawWith_seq, Soon.more, lawWith_call]
  show PMF.map _ (PMF.bind (PMF.map _ (PMF.pure _)) _) = _
  rw [PMF.pure_map, PMF.pure_bind, lawWith_map, PMF.map_comp]; rfl
theorem law_front {β : Type} (k : F.Front → Prog (Soon.Q F C C') (Soon.QV F C C') β) (u) :
    lawWith (soonL N X key) (Soon.front >>= k) u = lawWith (soonL N X key) (k u.1.1.toFront) u := by
  rw [lawWith_seq, Soon.front, lawWith_call]
  show PMF.bind (PMF.map _ (PMF.pure _)) _ = _
  rw [PMF.pure_map, PMF.pure_bind]
theorem law_weights (strict : Prop) (a v k) (u) : lawWith (soonL N X key) (act strict (.inl (.inr (.weights a v))) k) u =
    lawWith (soonL N X key) (if u.1.1.Ready C k a ∧ (strict → u.1.1.Fixed u.1.2 a) then (fun y => (some y, k)) <$> Soon.more (.peek a v) else pure (none, k)) u := by
  rw [act, law_front, lawWith_seq, Soon.more, lawWith_call]
  show PMF.bind (PMF.map _ (PMF.pure _)) _ = _
  rw [PMF.pure_map, PMF.pure_bind]
variable {N X key}
/-- A move of the game. -/
theorem mem_turn {x} {u : St F C C'} {r} (h : r ∈ (below N X key True (.inl (.inl (.inl (.inr x)))) u).support) :
    r.2.1.1 = u.1.1 ∧ ((r.1, r.2.2.1), r.2.2.2) ∈ (law (Over.left N X key x u.2.1) u.2.2).support := by
  rw [below_act, act, lawWith_map, PMF.map_comp, Soon.core, Heard.lower, via_call, lawWith_call] at h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨rfl, hz⟩
/-- The memory and the counts stay, and the table grows. -/
def Rest (u u' : St F C C') : Prop := u'.1.1 = u.1.1 ∧ u'.2.1.1 = u.2.1.1 ∧ Grows u.2.2 u'.2.2
/-- The simulator's calls. -/
def acted (x : (F.setting C C').Acts α) : F.RunEager C C' α := (x.via fun z =>
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z))).via fun z => call (R := RunCall.Reply) (.inl (.inl (.inl z)))
theorem mem_acts {P : α → Abs (F.setting C C') → Prop} {x : (F.setting C C').Acts α} {u : St F C C'} (h : Wp P x (abs u.2.1.2)) :
    ∀ r ∈ (lawWith (below N X key True) (acted x) u).support, P r.1 (abs r.2.2.1.2) ∧ Rest u r.2 := by
  induction x generalizing u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨h, rfl, rfl, .refl _⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) r hb
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨e, hy⟩ := mem_turn hy
    have g := law_grows _ _ hy
    rw [LateLeft.left_engine] at hy
    have := lawWith_leaves (P := fun r : _ × Left F C C' => r.2.1 = u.2.1.1 ∧ Eff z (abs u.2.1.2) (abs r.2.2)) (leaves_map (leaves_via (leaves_mono (eff_adv z _) fun _ e => ⟨rfl, e⟩) _)) _ _ hy
    obtain ⟨a, b, c, d⟩ := ih y.1 (u := y.2) (h _ _ this.2) r hb
    exact ⟨a, b.trans e, c.trans this.1, Grows.trans g d⟩
variable (X) in
/-- The invariant on all memory. -/
abbrev Ok (w : (F.setting C C').Sim × St F C C') : Prop := Inv X w.1 w.2.1.1 w.2.2.1.1.toFront (abs w.2.2.1.2) w.2.2.2
theorem join_front {s s' : F.Front} {j o} (e : s.join N C j o = some s') : s'.salts = s.salts ∧ (∀ (n : ℕ) o, s.orders[n]? = some o → s'.orders[n]? = some o) ∧
    s'.orders[s.number o]? = some o ∧ s'.runs = update s.runs j (update (s.runs j) (s.salts j) (some (s.number o))) := by
  simp only [Front.join] at e
  split_ifs at e
  cases e
  by_cases h : o ∈ s.orders <;> simp only [Front.book, Front.list, Front.number, h, if_true, if_false, and_true, true_and]
  · exact ⟨fun _ _ => id, List.getElem?_idxOf h⟩
  · refine ⟨fun n o e => ?_, by rw [List.idxOf_eq_length h]; simp⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem start_ok {S k s s' f T j o w} (h : Inv X S k s (abs f) T) (c : s'.salts = s.salts) (od : ∀ (n : ℕ) o, s.orders[n]? = some o → s'.orders[n]? = some o)
    (ru : s'.runs = s.runs ∨ ∃ n : ℕ, s'.orders[n]? = some o ∧ s'.runs = put (G := F.setting C C') s.runs j (f.count j) (some n)) :
    ∀ r ∈ (law (port (user X.profile (.start j (.inl o) w) f)) T).support, r.1.1.elim (Inv X S k s (abs r.1.2) r.2)
      fun y => Wp (fun z a => ∀ T', Grows r.2 T' → Inv X z.2 k s' a T') (simulator X.profile X.matching (.started j y.2 (.inl o) y.1) S) (abs r.1.2) := by
  intro r hr
  have g := law_grows _ _ hr
  rw [user_start] at hr
  split_ifs at hr with can
  swap
  · rw [mem_lawWith_pure.1 hr]; exact h
  rw [Over.port_map, port_call] at hr
  obtain ⟨⟨rid, T₁⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
  rw [engineHash, lawWith_call] at hy
  have t := (ro_grows hy).2
  dsimp only [startAt] at g t ⊢
  generalize hB : (f.records rid).getD (newRecord X f o) = B
  split_ifs with z
  swap
  · exact h.salt j g
  have old (b₀) (e : (abs f).file rid = some b₀) : b₀ = lite B := by
    obtain ⟨B₀, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [← hB, e']; rfl
  have q : X.profile.parse B.x = some B.req ∧ B.stage = (abs f).stage rid := by
    rcases e : f.records rid with _ | B₀ <;> rw [e] at hB <;> subst hB
    · exact ⟨if_pos can.1, by simp [Abs.stage, abs, e, newRecord]⟩
    · exact ⟨(h.names rid _ (congrArg (Option.map lite) e)).2, by simp [Abs.stage, abs, e, lite]⟩
  have rq : B.req = o.request (X.layout o) := Option.some.inj (q.1.symm.trans (by rw [z.1]; exact if_pos can.1))
  let b := lite (withPriv (update B.priv j (some w)) B)
  have pr : b.priv j := by simp [b, lite, withPriv]
  have fl := congrArg (·.file) (abs_note f rid (withPriv (update B.priv j (some w)) B))
  have m {a' : Abs _} (fl : a'.file = update (abs f).file rid (some b)) : Mono (abs f) a' := fun rid' b₀ e => by
    rw [fl]
    by_cases d : rid' = rid
    · subst d
      rw [old b₀ e]
      refine ⟨b, update_self .., rfl, rfl, fun l (u : (B.priv l).isSome) => ?_, le_rfl, fun _ _ => id⟩
      by_cases d : l = j
      · exact d ▸ pr
      · simpa [b, lite, withPriv, update_of_ne d] using u
    · exact ⟨b₀, (update_of_ne d ..).trans e, rfl, rfl, fun _ => id, le_rfl, fun _ _ => id⟩
  refine (started_ok h.sync _ _ j (f.count j) (b := b) (rid := rid)
    (a₁ := { abs (f.note rid (withPriv (update B.priv j (some w)) B)) with salt := update f.salt j none, stand := put f.stand j (f.count j) (.joined rid) }) (m fl) (fun rid' => ?_) (others_put _ _ _ _) (put_self ..) ((congrFun fl rid).trans (by simp [b])) (z.1 ▸ q.1) pr
    (by show j ∈ B.req.prog.preparers; rw [rq]; exact can.2.1)).mono fun y a ⟨e, sy, ot, ps⟩ T' g' => ?_
  · refine (congrArg (Option.elim · 0 Lite.stage) (congrFun fl rid')).trans ?_
    by_cases d : rid' = rid
    · subst d; simp only [update_self]; exact q.2
    · simp only [update_of_ne d]; rfl
  · subst e
    exact h.start (Grows.trans g g') (g' _ _ t) (by rw [show (abs f).salt j = _ from can.2.2.1]; nofun)
      (fun b₀ e => by rw [old b₀ e]; exact ⟨z.1, by simp [lite, z.2]⟩) z.1 q.1 pr fl (m fl) rfl rfl sy ot ps c od ru
theorem late_front (x marks) (s : F.Home C C') : Leaves (fun r => r.2.orders = s.orders ∧ r.2.runs = s.runs ∧ r.2.salts = s.salts) (lateCode N key x marks s) := by
  unfold lateCode
  split_ifs
  · refine leaves_bind (leaves_true _) fun _ _ => ?_
    dsimp only
    split
    · exact leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
/-- The moves that leave the simulator alone. -/
def Plain {Z : Type} : F.Turn Z → Prop | .start .. | .engine _ => False | _ => True
theorem plain_ok {S k s f T} (h : Inv X S k s.toFront (abs f) T) (x) (hx : Plain x) :
    ∀ r ∈ (law (Over.left N X key x (s, f)) T).support, Inv X S k r.1.2.1.toFront (abs r.1.2.2) r.2 := by
  intro r hr
  have g := law_grows _ _ hr
  suffices Leaves (fun y => ∀ T', Grows T T' → Inv X S k y.2.1.toFront (abs y.2.2) T') (Over.left N X key x (s, f)) from lawWith_leaves this _ _ hr _ g
  have calm (T') (g : Grows T T') := h.calm rfl rfl rfl g
  cases x with
  | hash z => rw [left_hash]; split_ifs; exacts [leaves_map (leaves_all _ fun _ => calm), calm]
  | key a b => rw [left_key]; intro T' g; dsimp only; split_ifs <;> exact h.calm rfl rfl rfl g
  | draw j =>
    rw [left_draw]
    split_ifs
    · exact calm
    · refine leaves_map (leaves_via ?_ _)
      simp only [user]
      split_ifs
      exacts [fun a T' g => h.draw j a g, calm]
  | collect j m => rw [left_collect]; intro T' g; dsimp only; split; split_ifs; all_goals exact h.calm rfl rfl rfl g
  | fail j m => rw [left_fail]; intro T' g; dsimp only; cases s.runs j m <;> exact h.calm rfl rfl rfl g
  | late x m => rw [LateLeft.left_late]; exact leaves_map (leaves_via (leaves_mono (late_front x m s) fun _ e T' g => h.calm e.1 e.2.1 e.2.2 g) _)
  | start | engine => exact hx.elim
/-- The calls that change no memory. -/
def Still : F.RunCall C C' → Prop | .inl (.inl (.inl (.inr _))) | .inr _ => False | _ => True
theorem still_ok {c} (hc : Still c) {u : St F C C'} :
    ∀ r ∈ (below N X key True c u).support, r.2.1.1 = u.1.1 ∧ r.2.2.1 = u.2.1 ∧ Grows u.2.2 r.2.2.2 := by
  intro r h
  rw [below_act] at h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have look {β : Type} {x : O F C C' β} {v : Left F C C' × Tab (ZV F C C')} {z} (hz : z ∈ (law ((·, v.1) <$> x) v.2).support) : z.1.2 = v.1 ∧ Grows v.2 z.2 := by
    refine ⟨?_, law_grows _ _ hz⟩
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hz; rfl
  rcases c with (((z | x) | y) | a | ⟨a, v⟩) | y
  · rw [act, lawWith_map, Soon.core, Heard.lower, via_call, lawWith_call] at hy
    obtain ⟨y, hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
    exact ⟨rfl, look hz⟩
  · exact hc.elim
  · rw [act, lawWith_map, Soon.core, Heard.lower, via_map, via_call, lawWith_map, lawWith_call, PMF.map_comp] at hy
    obtain ⟨y, hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
    rw [mem_lawWith_pure.1 hz]
    exact ⟨rfl, rfl, .refl _⟩
  · rw [act, map_eq_pure_bind, law_front] at hy
    rw [mem_lawWith_pure.1 hy]
    exact ⟨rfl, rfl, .refl _⟩
  · rw [law_weights] at hy
    split_ifs at hy
    · rw [lawWith_map, Soon.more, lawWith_call] at hy
      obtain ⟨y, hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
      exact ⟨rfl, look hz⟩
    · rw [mem_lawWith_pure.1 hy]
      exact ⟨rfl, rfl, .refl _⟩
  · exact hc.elim
theorem mem_took {y} {u : St F C C'} {r} (h : r ∈ (below N X key True (.inr y) u).support) : r.2.1.1 = u.2.1.1.took u.1.1 y.1 y.2 ∧ r.2.2 = u.2 := by
  rw [below_act, act, map_eq_pure_bind, law_front] at h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rw [mem_lawWith_pure.1 hy]
  exact ⟨rfl, rfl⟩
section Keeps
variable {S : (F.setting C C').Sim} {u : St F C C'} (h : Ok X (S, u))
include h
theorem keeps_still {c} (hc : Still c) {r} (hr : r ∈ (lawWith (below N X key True) ((·, S) <$> call (R := RunCall.Reply) c) u).support) : Ok X (r.1.2, r.2) := by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_call] at hy
  obtain ⟨a, b, d⟩ := still_ok hc y hy
  unfold Ok; dsimp only; rw [a, b]; exact h.calm rfl rfl rfl d
theorem keeps_plain (x) (hx : Plain x) {r} (hr : r ∈ (lawWith (below N X key True) ((·, S) <$> call (R := RunCall.Reply) (.inl (.inl (.inl (.inr x))))) u).support) :
    Ok X (r.1.2, r.2) := by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_call] at hy
  obtain ⟨a, b⟩ := mem_turn hy
  unfold Ok; dsimp only; rw [a]; exact plain_ok h x hx _ b
theorem keeps_sim {β : Type} {x : (F.setting C C').Acts (β × _)} {i n} {sent : β → Prop} {mark : β → Option (p.Party × ℕ)}
    (hm : ∀ a, (sent a → mark a = some (i, n)) ∧ (¬ sent a → mark a = none)) (w : Wp (fun r a' => After i n S (abs u.2.1.2) (sent r.1) r.2 a') x (abs u.2.1.2)) {r}
    (hr : r ∈ (lawWith (below N X key True) (acted x >>= fun r => (mark r.1).elim (pure r) fun y => (fun _ => r) <$> call (R := RunCall.Reply) (.inr y)) u).support) :
    Ok X (r.1.2, r.2) := by
  obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr
  obtain ⟨a, b, d, g⟩ := mem_acts w y hy
  by_cases q : sent y.1.1
  · rw [(hm _).1 q] at hr'
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr'
    rw [lawWith_call] at hz
    obtain ⟨e, e'⟩ := mem_took hz
    unfold Ok; dsimp only; rw [e, e', b, d]; exact h.after a g (fun _ => rfl) fun z => (z q).elim
  · rw [(hm _).2 q] at hr'
    rw [mem_lawWith_pure.1 hr']
    unfold Ok; dsimp only; rw [b, d]; exact h.after a g (fun z => (q z).elim) fun _ => rfl
theorem keeps_quiet {β : Type} {z} (hz : loud z = false) {g : _ → β × (F.setting C C').Sim} (hg : ∀ a, (g a).2.tracks = S.tracks ∧ (g a).2.runs = S.runs) {r}
    (hr : r ∈ (lawWith (below N X key True) (acted (g <$> call z) >>= pure) u).support) : Ok X (r.1.2, r.2) := by
  rw [bind_pure] at hr
  obtain ⟨⟨a, e⟩, b, d, gr⟩ := mem_acts (Wp.still (P := fun r => r.2.tracks = S.tracks ∧ r.2.runs = S.runs) (hush hz).map (leaves_map (leaves_all _ hg)) _) r hr
  unfold Ok; dsimp only; rw [b, d, e]; exact (h.calm rfl rfl rfl gr).sim a.1 a.2
theorem keeps_start (j x) : ∀ r ∈ (lawWith (below N X key True) (throughCall X (.inl (.inl (.inr (.start j x)))) S) u).support, Ok X (r.1.2, r.2) := by
  intro r hr
  simp only [throughCall, throughMove, via_bind, via_call] at hr
  obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at hy
  obtain ⟨a, hy'⟩ := mem_turn hy
  clear hr hy
  obtain ⟨⟨k, l⟩, ⟨s, f⟩, T⟩ := u
  obtain ⟨o, ⟨k', l'⟩, ⟨s', f'⟩, T'⟩ := y
  obtain rfl : k' = k := a
  suffices w : Option.elim o (Inv X S k' s'.toFront (abs f') T')
      fun y => Wp (fun z a => ∀ T'', Grows T' T'' → Inv X z.2 k' s'.toFront a T'') (simulator X.profile X.matching (.started j y.2 x y.1) S) (abs f') by
    rcases o with _ | ⟨rid, n⟩
    · rw [mem_lawWith_pure.1 hr']; exact w
    · dsimp only at hr'
      rw [via_map] at hr'
      obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr'
      obtain ⟨a, b, d, g⟩ := mem_acts (u := ((k', l'), (s', f'), T')) w z hz
      unfold Ok; dsimp only; rw [b, d]; exact a _ g
  clear hr'
  dsimp only at hy'
  rcases x with o' | x
  swap
  · rw [left_other] at hy'; cases mem_lawWith_pure.1 hy'; exact h
  by_cases sg : j ∈ p.signers o'.crew
  · rw [left_signer _ _ _ _ _ sg] at hy'
    rcases e : s.join N C j o' with _ | s₁ <;> rw [e] at hy'
    · cases mem_lawWith_pure.1 hy'; exact h
    obtain ⟨e₁, e₂, e₃, e₄⟩ := join_front e
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy'
    obtain ⟨z, hz, e⟩ := mem_lawWith_map.1 hy
    clear hy hy'
    cases e
    have := start_ok h e₁ e₂ (.inr ⟨_, e₃, by rw [e₄, show s.salts = f.count from h.salts]; rfl⟩) z hz
    obtain ⟨⟨_ | _, _⟩, _⟩ := z <;> exact this
  · rw [left_helper _ _ _ _ _ sg] at hy'
    obtain ⟨z, hz, e⟩ := mem_lawWith_map.1 hy'
    clear hy'
    cases e
    have := start_ok h rfl (fun _ _ => id) (.inl rfl) z hz
    obtain ⟨⟨_ | _, _⟩, _⟩ := z <;> exact this
theorem keeps_engine (z) : ∀ r ∈ (lawWith (below N X key True) (throughCall X (.inl (.inl (.inr (.engine z)))) S) u).support, Ok X (r.1.2, r.2) := by
  intro r hr
  rcases z with z | k | ⟨j, n, y⟩ | ⟨j, n, y⟩ | ⟨j, n, y⟩ <;> simp only [throughCall, throughMove] at hr
  · exact keeps_quiet h (z := .hash z) rfl (g := (·, S)) (fun _ => ⟨rfl, rfl⟩) hr
  · exact keeps_quiet h (z := .fix fun P => (k P).src) rfl (g := fun _ => ((), { S with known := some (S.known.getD k) })) (fun _ => ⟨rfl, rfl⟩) hr
  · exact keeps_sim h (β := (F.setting C C').Sent) (i := j) (n := n) (sent := (· ≠ .stop)) (mark := Mail.sent (.join j n y))
      (fun a => by cases a <;> first | exact ⟨fun e => (e rfl).elim, fun _ => rfl⟩ | exact ⟨fun _ => rfl, fun e => (e nofun).elim⟩) (join_ok h.sync _ _ j n y) hr
  · exact keeps_sim h (β := (F.setting C C').Sent) (i := j) (n := n) (sent := (· ≠ .stop)) (mark := Mail.sent (.reply j n y))
      (fun a => by cases a <;> first | exact ⟨fun e => (e rfl).elim, fun _ => rfl⟩ | exact ⟨fun _ => rfl, fun e => (e nofun).elim⟩) (reply_ok h.sync _ _ j n y) hr
  · exact keeps_sim h (sent := fun _ => False) (mark := Mail.sent (.verdict j n y)) (fun _ => ⟨False.elim, fun _ => rfl⟩) (verdict_ok h.sync _ _ j n y) hr
theorem keeps (c) : ∀ r ∈ (lawWith (below N X key True) (throughCall X c S) u).support, Ok X (r.1.2, r.2) := by
  intro r hr
  rcases c with ((z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) | y) | e
  case inl.inl.inr.start => exact keeps_start h j x r hr
  case inl.inl.inr.engine => exact keeps_engine h z r hr
  case inl.inr => exact keeps_still h (by trivial) hr
  case inr => exact keeps_still h (by cases e <;> trivial) hr
  all_goals simp only [throughCall, throughMove, via_map, via_call] at hr
  · exact keeps_still h (by trivial) hr
  all_goals exact keeps_plain h _ (by trivial) hr
end Keeps
theorem agrees (c) (S) (u : St F C C') (h : Ok X (S, u)) :
    lawWith (below N X key True) (throughCall X c S) u = lawWith (below N X key False) (throughCall X c S) u := by
  have move {β : Type} (x : F.RunPlayer C C' β) (u) : lawWith (below N X key True) (x.via fun z => call (R := RunCall.Reply) (.inl (.inl (.inl z)))) u =
      lawWith (below N X key False) (x.via fun z => call (R := RunCall.Reply) (.inl (.inl (.inl z)))) u := by
    simp only [lawWith_via, lawWith_call]; rfl
  rcases c with ((z | z | _ | _ | _ | _ | _ | _ | z) | y) | a | ⟨a, v⟩
  any_goals exact move _ _
  · simp only [throughCall, lawWith_seq, move]
    congr; funext r
    cases Mail.sent z r.1.1
    · rfl
    · simp only [Option.elim, lawWith_map, lawWith_call]; rfl
  iterate 2 simp only [throughCall, lawWith_map, lawWith_call]; rfl
  · simp only [throughCall, lawWith_map, lawWith_call, below_act]
    rw [law_weights, law_weights]
    by_cases e : u.2.1.1.Ready C u.1.1 a
    · rw [if_pos ⟨e, fun _ => h.fixed e⟩, if_pos ⟨e, False.elim⟩]
    · rw [if_neg fun z => e z.1, if_neg fun z => e z.1]
end InStep
open Common Common.Prog Frame InStep Soon Over

theorem inStep : InStep := fun D p F C C' X N key P pk t g => by
  have e := lawWith_congr (h := under (below N X key True) (throughCall X)) (h' := under (below N X key False) (throughCall X)) (Inv := Ok X)
    (fun c w h => congrArg (PMF.map _) (agrees c w.1 w.2 h)) (fun c w h r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact keeps (S := w.1) (u := w.2) h c y hy) P
    (s := (⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, (0, False), ({}, first t), fun _ => none))
    ⟨⟨fun _ => rfl, nofun, fun _ _ => trivial⟩, nofun, rfl, nofun, nofun, nofun, fun _ _ h => (lt_irrefl _ h).elim⟩
  refine le_of_eq ?_
  simp only [Soon.odds, client, throughEarly]
  rw [mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  exact congrArg (mean · _) e.symm

end MoulinCores.Run
