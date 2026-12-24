import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleCalls
/-! # Triples for the moves of the game -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {s : St G}

theorem host_down (u : Shelf G × Used G) (x : Move G) (n : ∀ c r p, x ≠ .reply c r p) (z : Stand G) :
    (z.late (.move x)).move (hooksL (down drawWideMask)) (@fed G (Bad.of z.fallen) true u none) x = down (z.answer (.move x)) := by
  let _ := Bad.of z.fallen
  rw [show z.late (.move x) = z by cases x <;> first | rfl | exact (n _ _ _ rfl).elim]
  cases x with
  | reply => exact (n _ _ _ rfl).elim
  | online x =>
    have onl (x : OnlineMove G) : host (fed true u none) (.online x) (z.w, z.s) = down (host (modeX G) (.online x) (z.w, z.s)) := by
      unfold host
      rw [down_map]
      refine congrArg _ ?_
      show (_ <$> State.answer (hooksL _) x : StateT _ _ _).run _ = down ((_ <$> State.answer realHooks x : StateT _ _ _).run _)
      simp only [StateT.run_map, down_map]; exact congrArg _ (online_down ..)
    cases x with
    | sign c ts m => simp only [Stand.answer, Stand.move, down_map, open_down]
    | _ => simp only [Stand.answer, Stand.move, down_map, onl]
  | look => rfl
  | start j t =>
    simp only [Stand.answer, Stand.move, down_map]
    refine congrArg _ ?_
    unfold begin
    show (ite _ _ _ : StateT _ _ _).run _ = down ((ite _ _ _ : StateT _ _ _).run _)
    split_ifs
    exacts [rfl, rfl]
  | abort c => simp only [Stand.answer, Stand.move, host, answer]; cases z.w.runs[c]? <;> rfl
/-- The shelf and the falls stay. -/
def Kept (s s' : St G) : Prop := s'.u = s.u ∧ s'.z.falls = s.z.falls
theorem Kept.trans {s s' s'' : St G} (h : Kept s s') (h' : Kept s' s'') : Kept s s'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
theorem tc_move {x : Move G} (n : ∀ c r p, x ≠ .reply c r p) {E : x.Reply × Stand G → Prop} (e : Ends E (s.z.answer (.move x))) :
    Tc (move x) s fun y s' => E (y, s'.z) ∧ Kept s s' ∧ s'.γ = s.γ := tc_ask (.inl (.move x, none)) <| by
  show Sim _ (_ <$> Stand.move _ _ _ _) (_ <$> down (Stand.answerLate _ _)) _
  have e' : Stand.answerLate (.move x) s.z = s.z.answer (.move x) := by cases x <;> first | rfl | exact (n _ _ _ rfl).elim
  rw [host_down _ _ n, e']
  exact Sim.map _ _ ((Sim.down (e.and (ends_falls x s.z))).mono (fun _ _ t => t) fun _ _ _ _ q =>
    ⟨s.γ, by rw [q.1]; simp, q.2.2, q.1 ▸ q.2.1.1, ⟨rfl, q.1 ▸ q.2.1.2⟩, rfl⟩)
theorem tc_fell (j : Party G) : Tc (.ask (.inl (.fall j, none)) .ret) s fun y s' =>
    y = none ∧ s' = s ∨ j ∉ s.z.falls ∧ y = some (s.z.history j) ∧ s' = { s with z := s.z.without j } := tc_ask (.inl (.fall j, none)) <| by
  show Sim _ (_ <$> down (pure (if s.z.May j then (some (s.z.history j), s.z.without j) else (none, s.z))))
    (_ <$> down (pure (if s.z.May j then (some (s.z.history j), s.z.without j) else (none, s.z)))) _
  by_cases m : s.z.May j
  · simp only [if_pos m]; exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, .inr ⟨fun u => m.1 (List.mem_toFinset.2 u), rfl, rfl⟩⟩
  · simp only [if_neg m]; exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, .inl ⟨rfl, rfl⟩⟩
theorem ends_count (z : Stand G) : Ends (fun r => r.1.2 = z.w.runs.length ∧ r.2 = z) (z.answer (.move .look)) := ⟨rfl, rfl⟩
theorem ends_late (z : Stand G) : Ends (fun r => r.1.2.1.length = (lates z.s).length ∧ r.2 = z) (z.answer (.move (.online .look))) :=
  ⟨(List.length_map _).trans (List.length_map _).symm, rfl⟩
theorem ends_ora (x) (z : Stand G) : Ends (·.2 = z) (z.answer (.move (.online (.ora x)))) := fun _ => rfl
theorem ends_next (c r p) (z : Stand G) : Ends (fun y => y.2.w = z.w ∧ lates y.2.s = lates z.s) (z.answer (.move (.online (.next c r p)))) := by
  let _ := Bad.of z.fallen
  refine (ends_online _ z).and (Ends.map _ (Ends.map _ ?_))
  show Ends _ ((_ <$> State.answer realHooks (.next c r p) : StateT _ _ _).run _)
  rw [StateT.run_map]; exact Ends.map _ (next_lates ..)
theorem ends_sign (c ts m) (z : Stand G) : Ends (fun y => y.2.w = z.w ∧ (lates y.2.s = lates z.s ∨ ∃ x ∈ (lates z.s)[c]?, lates y.2.s = lates z.s ++ [x]))
    (z.answer (.move (.online (.sign c ts m)))) := (ends_online _ z).and (Ends.map _ (open_lates ..))
/-- A new run that has sent its first message. -/
def Started (z : Stand G) (j : Party G) (t : Task G) (w' : World G) : Prop := w' = z.w ∨ t.Ok ∧ w'.committed = z.w.committed ∧
  w'.tables = z.w.tables ∧ ∃ a, w'.runs = z.w.runs ++ [a] ∧ a.party = j ∧ a.transcript = ⟨t, []⟩ ∧ (∀ k, a.own.1.named k = none) ∧ a.log ≠ [] ∧
    ∀ κ ∈ a.wait, ∀ r l, Shows t j (κ r l) ∧ Speaks 2 (κ r l) ∧ Clean t (κ r l)
theorem ends_start (j t) (z : Stand G) : Ends (fun r => Started z j t r.2.w ∧ r.2.s = z.s) (z.answer (.move (.start j t))) := by
  refine Ends.map _ ?_
  unfold begin
  show Ends _ ((ite _ _ _ : StateT _ _ _).run _)
  split_ifs with h
  swap; · exact ⟨.inl rfl, rfl⟩
  have sh := shows_party (i := j) h.1
  have cl := clean_party t j
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t j = .send {} k := ⟨_, rfl⟩
  obtain ⟨_, k', e', sp⟩ := speaks_party (t := t) (i := j)
  cases e.symm.trans e'
  rw [e] at sh cl ⊢
  exact ⟨.inr ⟨h.1, rfl, rfl, ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], some k, none⟩,
    by show List.set _ _ _ = _; simp; rfl, rfl, rfl, fun _ => rfl, nofun, fun κ e => by cases e; exact fun r l => ⟨sh.2 r l, sp r l, fun g => cl g r l⟩⟩, rfl⟩
theorem ends_stop (c) (z : Stand G) : Ends (fun r => Aborted z c r.1 r.2.w ∧ r.2.s = z.s) (z.answer (.move (.abort c))) := by
  refine (ends_abort c z).and (Ends.map _ (Ends.map _ ?_))
  simp only [answer]
  cases z.w.runs[c]? <;> exact rfl
/-- The seeds and the salt of a move in a batch. -/
def batchOf (o : Sown G × Dig × Bool) : Option (Sown G × Dig) := if o.2.2 then none else some (o.1, o.2.1)
/-- What the game did with a reply that the run a took: the table, the dithers and the next step. -/
def Took (s : St G) (c : ℕ) (r : Broadcast G) (p : Private G) (o : Sown G × Dig × Bool) (y : Response G) (s' : St G) : Prop :=
  ∃ a κ l w v, s.z.w.runs[c]? = some a ∧ a.wait = some κ ∧
    (∀ I ∈ (moved a r).transcript.sid, w = s.z.w ∧ (w.tables.lookup I).isSome ∧ s'.γ.tab = s.γ.tab ∧ s'.γ.flow = s.γ.flow ∨ s.z.w.tables.lookup I = none ∧
      ∃ τ, w = { s.z.w with tables := (I, τ) :: s.z.w.tables } ∧ s'.γ.tab = update s.γ.tab o.1.rid (some τ) ∧
        ∀ rid ∈ s'.γ.flow, rid ∈ s.γ.flow ∨ rid = o.1.rid ∧ o.2.2) ∧
    ((¬ Draws a ∧ v = a.own.2 ∨ Draws a ∧ ∀ x ∈ batchOf o, s.u.sown.lookup x.1 = none) ∧ s'.γ.eat = s.γ.eat ∨
      Draws a ∧ ∃ x ∈ batchOf o, ∃ v', v = nth v' ∧ s'.γ.eat = update s.γ.eat x (some v')) ∧
    s'.γ.opened = s.γ.opened ∧ Settled w c (@owned G (Bad.of s.z.fallen) a r (s.z.names c p) v) (κ r l) y s'.z.w
/-- The draw and the hash of a move. -/
abbrev trip (o : Sown G × Dig × Bool) : Party G × Source × Dig := (o.1.i, o.1.s, o.2.1)
/-- The draws and hashes in use after a move. -/
def usedBy (o : Sown G × Dig × Bool) (u : Used G) : Used G := (((some o).filter (·.2.2)).map trip).toList ++ u
/-- The move is the first under its draw and hash in a key run. -/
def First (o : Sown G × Dig × Bool) (u : Used G) : Prop := o.2.2 ∧ trip o ∉ u
/-- What a reply does after the commit point: it opens a run or none, and the first one under its draw and hash reads wide integers from the cell. -/
def Widened (s : St G) (c : ℕ) (o : Sown G × Dig × Bool) (s' : St G) : Prop := s'.γ.used = usedBy o s.γ.used ∧ (Zero s.z.w → Zero s'.z.w) ∧
  (lates s'.z.s = lates s.z.s ∧ s'.γ.wide = s.γ.wide ∨ ∃ a ∈ s.z.w.runs[c]?, ∃ x, lates s'.z.s = lates s.z.s ++ [(a.party, x)] ∧
    (Zero s.z.w → s'.γ.wide = if a.transcript.task matches .keygen _ ∧ First o s.γ.used then update s.γ.wide (trip o) (some x) else s.γ.wide))
theorem Tie.use {γ : Ghost G} {u T T'} (h : Tie γ u T T') (o) : Tie { γ with used := usedBy o γ.used } u T T' :=
  { h with giv := fun i s v w e => ⟨List.mem_append_right _ (h.giv i s v w e).1, (h.giv i s v w e).2⟩ }
theorem avg_map {A B : Type} (p : PMF A) (f : A → B) (φ : B → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := by
  rw [← PMF.bind_pure_comp]; exact (avg_bind ..).trans (congrArg (avg p) (funext fun a => avg_pure ..))
theorem sim_wide {γ : Ghost G} {u} (o : Sown G × Dig × Bool) (st : o.1.i ∉ u.fallen) : Sim (Tie γ u) (wideAt γ.used (some o)) (down drawWideMask) fun a b T T' =>
    a = b ∧ Tie { γ with used := usedBy o γ.used, wide := if First o γ.used then update γ.wide (trip o) (some a) else γ.wide } u T T' := by
  unfold wideAt
  by_cases n : First o γ.used
  swap
  · rw [Option.filter_some, if_neg fun q => n (by simpa [First] using q)]
    exact (Sim.down (Ends.any _)).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨q.1, by rw [if_neg n]; exact q.2.2.use o⟩
  rw [Option.filter_some, if_pos (decide_eq_true (by exact n))]
  simp only [if_pos n]
  intro T T' W W' t v
  have no : γ.wide (trip o) = none := Option.eq_none_iff_forall_ne_some.2 fun w e => n.2 (t.giv _ _ _ w e).1
  have law := t.law (ex (.wide o.1.i o.1.s o.2.1)) (by simp [Bent, no])
  refine (fresh_map (ex (.wide o.1.i o.1.s o.2.1)) wideOf T W ((t.wide _ _ _ no).1 st)).trans_le ?_
  rw [law]
  refine le_trans (avg_le_avg (F' := fun d => run' (W' d) T') fun d _ => v d d _ T' ⟨rfl, ?_⟩) (le_of_eq ?_)
  swap
  · refine (congrArg (avg · _) wide_law).trans ?_
    rw [avg_map]; exact (lazy_drawn _ _ _).symm
  have other {x} (e : x ≠ trip o) : update γ.wide (trip o) (some d) x = γ.wide x := update_of_ne e ..
  have grow {x} (e : (γ.wide x).isSome) : (update γ.wide (trip o) (some d) x).isSome := by rwa [other fun c => by rw [c, no] at e; cases e]
  refine { t with
    same := fun z m => t.same z fun e => m ?_
    wide := fun i x y e => t.wide _ _ _ ((other fun c => by rw [c] at e; simp at e).symm.trans e)
    giv := fun i x y w e => ?_
    law := fun z m => (update_of_ne (fun c => m (by subst c; simp [Bent])) ..).trans (t.law z fun e => m ?_) }
  · rcases z with (z | z) | z
    · cases z <;> exact e
    · cases z <;> first | exact e | exact grow e
    · exact e
  · by_cases q : (i, x, y) = trip o
    · cases q
      obtain rfl : d = w := by simpa using e
      exact ⟨by simp only [usedBy, Option.filter_some, n.1, if_true]; exact .head _, ((t.wide _ _ _ no).1 st).trans ((t.wide _ _ _ no).2 d).symm, update_self ..⟩
    · obtain ⟨a, b, c⟩ := t.giv _ _ _ _ ((other q).symm.trans e)
      exact ⟨List.mem_append_right _ a, b, (update_of_ne (fun c => q (by cases c; rfl)) ..).trans c⟩
  · rcases z with (z | z) | z
    · cases z <;> exact e
    · cases z <;> first | exact e | exact grow e
    · exact e
/-- The ghosts agree but for the draws in use. -/
structure Same (γ γ' : Ghost G) : Prop where (tab : γ'.tab = γ.tab) (eat : γ'.eat = γ.eat) (opened : γ'.opened = γ.opened) (flow : γ'.flow = γ.flow)
/-- The state in which a reply is answered. -/
def St.late (s : St G) (x : Move G) : St G := { s with z := s.z.late (.move x) }
theorem exit_zero {w w' : World G} {c y} (h : Exit w c y w') (z : Zero w) : Zero w' := by
  obtain ⟨-, ⟨rfl, -⟩ | ⟨_, -, rfl⟩⟩ := h <;> exact z
theorem tc_reply {c r p o} {s₀ : St G} (e₀ : s = s₀.late (.reply c r p)) (h : ∀ a ∈ s.z.w.runs[c]?, a.wait.isSome →
      (∀ I ∈ (moved a r).transcript.sid, s.z.w.tables.lookup I = none → s.γ.tab o.1.rid = none ∧ (s.u.listed.lookup o.1.rid).isSome) ∧
      (Draws a → ∀ x ∈ batchOf o, s.γ.eat x = none ∧ (x.1.i, x.1.rid) ∉ s.γ.opened ∧ G.committee x.1.i = a.transcript.task.committee) ∧
      o.1.i ∉ s.u.fallen ∧ ∀ κ ∈ a.wait, ∀ r l, Clean a.transcript.task (κ r l)) :
    Tc (move (.reply c r p) (some o)) s₀ fun y s' => Kept s s' ∧ (s'.γ.real = s.γ.real ∧ Widened s c o s') ∧
      (Exit s.z.w c y s'.z.w ∧ Same s.γ s'.γ ∨ Took s c r p o y s') := tc_ask (.inl (.move (.reply c r p), some o)) <| by
  have z₀ : s₀.z.late (.move (.reply c r p)) = s.z := by rw [e₀]; rfl
  have u₀ : s₀.u = s.u := by rw [e₀]; rfl
  have g₀ : s₀.γ = s.γ := by rw [e₀]; rfl
  have f₀ : s₀.z.fallen = s.z.fallen := by rw [e₀]; rfl
  show Sim _ (_ <$> Stand.move _ (@fed G (Bad.of s₀.z.fallen) _ _ _) _ _) (_ <$> down (Stand.answer _ _)) _
  rw [z₀, u₀, g₀, f₀]
  let _ := Bad.of s.z.fallen
  show Sim _ (_ <$> _ <$> host _ _ _) (_ <$> down (_ <$> host (modeX G) _ _)) _
  unfold host
  rw [down_map, down_map]
  refine Sim.map _ _ (Sim.map _ _ (Sim.map _ _ ?_))
  obtain ⟨y, w', ex', e⟩ | ⟨a, κ, l, ha, hw, -, e⟩ := reply_cases s.z.w c r (s.z.names c p)
  · rw [e, e]; exact Sim.ret fun _ _ t => ⟨_, rfl, t.use o, ⟨rfl, rfl⟩, ⟨rfl, rfl, exit_zero ex', .inl ⟨rfl, rfl⟩⟩, .inl ⟨ex', rfl, rfl, rfl, rfl⟩⟩
  rw [e, e]
  replace h := h a ha (by simp [hw])
  obtain ⟨I, hI⟩ : ∃ I, (moved a r).transcript.sid = some I := by simp [moved, Transcript.sid, List.getLast?_cons]
  simp only [rest, StateT.run_bind, down_bind]
  refine Sim.bind (Q := fun x x' T T' => x = x' ∧ x.2 = s.z.s ∧ ∃ γ, Tie γ s.u T T' ∧ γ.eat = s.γ.eat ∧ (γ.opened = s.γ.opened ∧ γ.used = s.γ.used ∧ γ.real = s.γ.real ∧ γ.wide = s.γ.wide) ∧
    (x.1 = s.z.w ∧ (x.1.tables.lookup I).isSome ∧ γ.tab = s.γ.tab ∧ γ.flow = s.γ.flow ∨ s.z.w.tables.lookup I = none ∧
      ∃ τ, x.1 = { s.z.w with tables := (I, τ) :: s.z.w.tables } ∧ γ.tab = update s.γ.tab o.1.rid (some τ) ∧
        ∀ rid ∈ γ.flow, rid ∈ s.γ.flow ∨ rid = o.1.rid ∧ o.2.2)) ?_ fun x x' => ?_
  · simp only [tabling, hI]
    split_ifs with k
    · exact Sim.ret fun _ _ t => ⟨rfl, rfl, s.γ, t, rfl, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, k, rfl, rfl⟩⟩
    have k := Option.not_isSome_iff_eq_none.1 k
    simp only [StateT.run_map, down_map]
    refine Sim.map _ _ ?_
    obtain ⟨no, li⟩ := h.1 I hI k
    show Sim _ (((some o).filter fun o => (s.u.listed.lookup o.1.rid).isSome).elim _ _) (down (_ <$> _)) _
    rw [down_map, Option.filter_some, if_pos li, Option.elim_some]
    refine Sim.map _ _ fun T T' W W' t v => ?_
    have nf : o.1.rid ∉ s.γ.flow := fun m => by have := t.flowed _ m; rw [no] at this; cases this
    have other {τ rid} (e : rid ≠ o.1.rid) : update s.γ.tab o.1.rid (some τ) rid = s.γ.tab rid := update_of_ne e ..
    have grow {τ rid} (e : (s.γ.tab rid).isSome) : (update s.γ.tab o.1.rid (some τ) rid).isSome := by rwa [other fun c => by rw [c, no] at e; cases e]
    have ne {τ rid} (e : update s.γ.tab o.1.rid (some τ) rid = none) : rid ≠ o.1.rid := fun c => by subst c; simp at e
    have more {τ fl z} (m : Eaten s.γ s.u z) : Eaten { s.γ with tab := update s.γ.tab o.1.rid (some τ), flow := fl } s.u z := by
      rcases z with (z | z) | z
      · cases z <;> first | exact m | exact grow m
      · cases z <;> first | exact m | exact ⟨grow m.1, m.2⟩
      · exact m
    by_cases fl : o.2.2
    · simp only [fl, if_true]
      refine (fresh_flow o.1.rid (fun a b => (blank s.u).Listed o.1.rid (pairOf a b) ∧ ¬ Opened (blank s.u).fallen (pairOf a b)) T W (fun τ => run' (W' τ) T')
        (fun a b => ⟨fun q => (t.flow _ _ _ no).1 q.2, (t.flow _ _ _ no).2⟩) (fun a b => ⟨t.law _ id, t.law _ id⟩) fun τ T₁ e₂ => v τ τ ⟨T.ν, T₁⟩ T'
        ⟨rfl, rfl, { s.γ with tab := update s.γ.tab o.1.rid (some τ), flow := insert o.1.rid s.γ.flow }, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩,
          .inr ⟨k, τ, rfl, rfl, fun rid m => m.elim (fun e => .inr ⟨e, fl⟩) .inl⟩⟩).trans (lazy_drawn _ _ _).ge
      have off {z} (n : ∀ a b, z ≠ ex (.idle o.1.rid a b) ∧ z ≠ ex (.flow o.1.rid a b)) : T₁ z = T z := e₂ z fun _ _ => ⟨(n _ _).1, fun _ => (n _ _).2⟩
      refine { t with
        same := fun z n => (e₂ z fun a b => ⟨fun e => n (by subst e; trivial), fun q e => n (by subst e; exact ⟨by simp, q.1⟩)⟩).trans (t.same z fun m => n (more m))
        tab := fun rid a b f => ?_
        flowed := fun rid m => m.elim (fun e => by subst e; simp) fun m => grow (t.flowed rid m)
        flow := fun rid a b f => ⟨fun q => (off (z := ex (.flow rid a b)) fun _ _ => ⟨nofun, fun c => ne f (by cases c; rfl)⟩).trans ((t.flow _ _ _ ((other (ne f)).symm.trans f)).1 q),
          (off (z := ex (.idle rid a b)) fun _ _ => ⟨fun c => ne f (by cases c; rfl), nofun⟩).trans (t.flow _ _ _ ((other (ne f)).symm.trans f)).2⟩
        wide := fun i s v f => ⟨fun q => (off (by intros; constructor <;> (intro k; cases k))).trans ((t.wide _ _ _ f).1 q), (t.wide _ _ _ f).2⟩
        giv := fun i s v w f => ⟨(t.giv _ _ _ _ f).1, (off (by intros; constructor <;> (intro k; cases k))).trans (t.giv _ _ _ _ f).2.1, (t.giv _ _ _ _ f).2.2⟩
        eat := fun x salt v c e => ⟨(off (by intros; constructor <;> (intro k; cases k))).trans (t.eat _ _ _ _ e).1, (t.eat _ _ _ _ e).2⟩
        unread := fun x salt c e o f => (off (by intros; constructor <;> (intro k; cases k))).trans (t.unread _ _ _ e o f)
        setS := fun rid a b y e => ?_ }
      · have e : rid ≠ o.1.rid := fun e => f (.inl e)
        show T₁ _ = _
        rw [off (z := cl (.streams rid a b)) fun _ _ => ⟨nofun, nofun⟩, t.tab _ _ _ fun m => f (.inr m)]; simp [update_of_ne e]
      · obtain ⟨nf', τ', e', e''⟩ := t.setS _ _ _ _ e
        have ne : rid ≠ o.1.rid := fun c => by rw [c, no] at e'; cases e'
        exact ⟨fun m => m.elim ne nf', τ', (other ne).trans e', e''⟩
    simp only [fl, Bool.false_eq_true, if_false, true_or, if_true]
    refine (fresh_table o.1.rid T W (fun τ => run' (W' τ) T') (fun a b => by rw [t.tab _ _ _ nf, no]; rfl) (fun a b => t.law _ id) fun τ T₁ e₁ e₂ => v τ τ ⟨T.ν, T₁⟩ T'
      ⟨rfl, rfl, { s.γ with tab := update s.γ.tab o.1.rid (some τ) }, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨k, τ, rfl, rfl, fun _ => .inl⟩⟩).trans (lazy_drawn _ _ _).ge
    refine { t with
      same := fun z n => (e₂ z fun a b e => n (by subst e; simp [Eaten])).trans (t.same z fun m => n (more m))
      tab := fun rid a b f => ?_
      flowed := fun rid m => grow (t.flowed rid m)
      flow := fun rid a b f => ⟨fun q => (e₂ _ (by intros; intro k; cases k)).trans ((t.flow _ _ _ ((other (ne f)).symm.trans f)).1 q),
        (e₂ _ (by intros; intro k; cases k)).trans (t.flow _ _ _ ((other (ne f)).symm.trans f)).2⟩
      wide := fun i s v f => ⟨fun q => (e₂ _ (by intros; intro k; cases k)).trans ((t.wide _ _ _ f).1 q), (t.wide _ _ _ f).2⟩
      giv := fun i s v w f => ⟨(t.giv _ _ _ _ f).1, (e₂ _ (by intros; intro k; cases k)).trans (t.giv _ _ _ _ f).2.1, (t.giv _ _ _ _ f).2.2⟩
      eat := fun x salt v c e => ⟨(e₂ _ (by intros; intro k; cases k)).trans (t.eat _ _ _ _ e).1, (t.eat _ _ _ _ e).2⟩
      unread := fun x salt c e o f => (e₂ _ (by intros; intro k; cases k)).trans (t.unread _ _ _ e o f)
      setS := fun rid a b y e => ?_ }
    · by_cases e : rid = o.1.rid
      · subst e; simp [e₁]
      · show T₁ _ = _
        rw [e₂ _ fun _ _ k => e (Cell.streams.inj (cl_inj k)).1, t.tab _ _ _ f]; simp [update_of_ne e]
    · obtain ⟨nf', τ', e', e''⟩ := t.setS _ _ _ _ e
      exact ⟨nf', τ', (other fun c => by rw [c, no] at e'; cases e').trans e', e''⟩
  refine Sim.of fun T₀ T₀' ⟨e, e', γ, t₀, g₁, ⟨g₂, g₅, g₆, g₁₀⟩, tb⟩ => ?_
  subst e
  obtain ⟨w, z⟩ := x
  subst e'
  refine Sim.mono (P := Tie γ s.u) ?_ (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => q
  have split {m : Type → Type 1} [Monad m] (x y : m (ℕ → Pair)) (f : (ℕ → Pair) → m (Response G × World G)) :
      (if Draws a then x >>= f else y >>= f) = (if Draws a then x else y) >>= f := by split_ifs <;> rfl
  rw [split, split, StateT.run_bind, StateT.run_bind, down_bind]
  refine Sim.bind (Q := fun (x x' : (ℕ → Pair) × State G) T T' => x = x' ∧ x.2 = s.z.s ∧ ∃ γ', Tie γ' s.u T T' ∧ γ'.tab = γ.tab ∧ (γ'.opened = γ.opened ∧ γ'.used = γ.used ∧ γ'.real = γ.real ∧ γ'.flow = γ.flow ∧ γ'.wide = γ.wide) ∧
    ((¬ Draws a ∧ x.1 = a.own.2 ∨ Draws a ∧ ∀ x ∈ batchOf o, s.u.sown.lookup x.1 = none) ∧ γ'.eat = γ.eat ∨
      Draws a ∧ ∃ y ∈ batchOf o, ∃ v', x.1 = nth v' ∧ γ'.eat = update γ.eat y (some v'))) ?_ fun x x' => ?_
  · split_ifs with d
    swap; · exact Sim.ret fun _ _ t => ⟨rfl, rfl, γ, t, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl ⟨.inl ⟨d, rfl⟩, rfl⟩⟩
    show Sim _ (((some o).filter fun o => ¬ o.2.2 ∧ (s.u.sown.lookup o.1).isSome).elim (_ <$> down _) _) (down (_ <$> _)) _
    rw [down_map]
    generalize f : Option.filter _ (some o) = o'
    rcases o' with _ | x₀
    · refine Sim.map _ _ ((Sim.down (Ends.any _)).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨by rw [q.1], rfl, γ, q.2.2, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl ⟨.inr ⟨d, fun x m => ?_⟩, rfl⟩⟩)
      by_cases fl : o.2.2
      · simp [batchOf, fl] at m
      obtain rfl : x = (o.1, o.2.1) := by simpa [batchOf, fl] using m.symm
      exact Option.not_isSome_iff_eq_none.1 fun k => by rw [Option.filter_some, if_pos (decide_eq_true ⟨fl, k⟩)] at f; cases f
    obtain ⟨e₁, reg⟩ := Option.filter_eq_some_iff.1 f
    cases e₁
    obtain ⟨fl, reg⟩ : ¬ o.2.2 ∧ (s.u.sown.lookup o.1).isSome := by simpa using reg
    obtain ⟨x, hx⟩ : ∃ x, x = (o.1, o.2.1) := ⟨_, rfl⟩
    have bx : x ∈ batchOf o := by rw [hx]; exact if_neg fl
    obtain ⟨n₁, n₂, n₃⟩ := h.2.1 d x bx
    rw [show o.1 = x.1 by rw [hx]] at reg
    dsimp only [Option.elim]
    rw [show o.2.1 = x.2 by rw [hx], show o.1 = x.1 by rw [hx]]
    rw [← g₁] at n₁; rw [← g₂] at n₂
    refine Sim.map _ _ fun T T' W W' t v => ?_
    have e (c) : up ((ditherAt x.1.i ·.1) <$> (Aid.dither x.1 x.2 c).under true (blank s.u)) = ditherAt x.1.i <$> look (.dither x.1 x.2 c) := by
      simp only [Aid.under, Aid.serve, if_true, show (blank s.u).sown = s.u.sown from rfl, reg]; rfl
    simp only [up_each, e]
    refine (fresh_dithers x.1 x.2 64 id T W (fun τ => run' (W' τ) T') injective_id (fun c => ⟨t.unread _ _ _ n₁ n₂ (t.free reg), t.law _ (by simp [Bent, n₁])⟩)
      fun τ ν e₁ e₂ => v τ τ ⟨ν, T.T⟩ T'
      ⟨rfl, rfl, { γ with eat := update γ.eat x (some τ) }, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨d, x, bx, τ, rfl, rfl⟩⟩).trans (le_of_eq ?_)
    swap
    · have e : G.roundingRow (G.committee x.1.i) = (moved a r).transcript.task.roundingRow := congrArg G.roundingRow n₃
      rw [e]; generalize (each 64 fun _ => dither (moved a r).transcript.task.roundingRow) = q; exact (lazy_drawn _ _ _).symm
    have other {y salt} (e : (γ.eat (y, salt)).isSome) : (y, salt) ≠ x := fun c => by rw [c, n₁] at e; cases e
    have off {y salt} (c) (e : (y, salt) ≠ x) : ν (cl (.dither y salt c)) = T.ν (cl (.dither y salt c)) :=
      e₂ _ fun _ k => e (Prod.ext (Cell.dither.inj (cl_inj k)).1 (Cell.dither.inj (cl_inj k)).2.1)
    refine { t with
      same := fun z n => t.same z fun m => n ?_
      giv := fun i y v w f => ⟨(t.giv _ _ _ _ f).1, (t.giv _ _ _ _ f).2.1, (e₂ _ (by intros; intro k; cases k)).trans (t.giv _ _ _ _ f).2.2⟩
      law := fun z n => (e₂ z fun c e => n (by subst e; simp [Bent])).trans (t.law z fun m => n ?_)
      eat := fun y salt v c e => ?_
      unread := fun y salt c e o f => ?_
      setD := fun y salt c d e => (t.setD _ _ _ _ e).imp_right fun m => by simpa only [update_of_ne (other m)] using m
      rel := fun i rid c m => ⟨(t.rel _ _ _ m).1, fun y salt e e₃ e₄ => (t.rel _ _ _ m).2 y salt ?_ e₃ e₄⟩
      reg := fun y salt e => ?_
      down := fun i m => ⟨(t.down i m).1, fun y salt c e e₃ => (t.down i m).2 y salt c ?_ e₃⟩ }
    · rcases z with (z | z) | z
      · cases z with
        | dither y salt c => simpa [Eaten, update_of_ne (other m)] using m
        | _ => exact m
      · cases z <;> exact m
      · exact m
    · rcases z with (z | z) | z
      · cases z with
        | dither y salt c => simpa [Bent, update_of_ne (other m)] using m
        | _ => exact m
      · cases z <;> exact m
      · exact m
    · by_cases k : (y, salt) = x
      · subst k; simp only [update_self, Option.some.injEq] at e; subst e
        refine ⟨(t.unread _ _ _ n₁ n₂ (t.free reg)).trans (Eq.symm (Option.not_isSome_iff_eq_none.1 fun m => ?_)), fun _ => e₁ c⟩
        obtain ⟨_, m⟩ := Option.isSome_iff_exists.1 m
        exact (t.setD _ _ _ _ m).elim (· (t.free reg)) fun q => by simp [n₁] at q
      · have := t.eat _ _ _ c ((update_of_ne k ..).symm.trans e); exact ⟨this.1, fun q => (off c k).trans (this.2 q)⟩
    · have k : (y, salt) ≠ x := fun k => by subst k; simp at e
      exact t.unread _ _ _ ((update_of_ne k ..).symm.trans e) o f
    · have k : (y, salt) ≠ x := fun k => by subst k; subst e₃ e₄; exact n₂ (t.rel _ _ _ m).1
      simpa only [update_of_ne k] using e
    · by_cases k : (y, salt) = x
      · subst k; exact ⟨t.free reg, reg⟩
      · exact t.reg y salt (by simpa only [update_of_ne k] using e)
    · have k : (y, salt) ≠ x := fun k => by subst k; subst e₃; exact n₂ ((t.down _ m).1 _)
      simpa only [update_of_ne k] using e
  refine Sim.of fun T₀ T₀' ⟨e, e', γ', t₀, g₃, ⟨g₄, g₇, g₈, g₉, g₁₁⟩, dt⟩ => ?_
  subst e
  obtain ⟨v, z⟩ := x
  subst e'
  refine Sim.mono (P := Tie γ' s.u) ?_ (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => q
  rw [settle_low (like_fed ..), settle_real, down_bind]
  have us : γ'.used = s.γ.used := g₇.trans g₅
  have wd : γ'.wide = s.γ.wide := g₁₁.trans g₁₀
  generalize hb : owned a r (s.z.names c p) v = b
  obtain ⟨b₁, b₂⟩ : b.party = a.party ∧ b.transcript.task = a.transcript.task := hb ▸ ⟨rfl, rfl⟩
  have zw : Zero s.z.w → Zero w := by obtain ⟨rfl, -⟩ | ⟨-, _, rfl, -⟩ := tb <;> exact id
  refine Sim.bind (Q := fun y y' T T' => y = y' ∧ Tie { γ' with
    used := usedBy o γ'.used, wide := if Wides b (κ r l) ∧ First o γ'.used then update γ'.wide (trip o) (some y) else γ'.wide } s.u T T') ?_
    fun y y' => Sim.of fun T₀ T₀' ⟨e, t₀⟩ => ?_
  · by_cases q : Wides b (κ r l)
    · have := sim_wide (γ := γ') (u := s.u) o h.2.2.1
      simp only [q, true_and, if_true]
      rwa [us] at this ⊢
    · simp only [q, false_and, if_false]
      exact Sim.ret fun _ _ t => ⟨rfl, t.use o⟩
  subst e
  refine (Sim.down (γ := { γ' with
    used := usedBy o γ'.used, wide := if Wides b (κ r l) ∧ First o γ'.used then update γ'.wide (trip o) (some y) else γ'.wide }) (u := s.u)
    (settledV ..)).mono (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q =>
    ⟨_, by rw [q.1, us]; rfl, q.2.2, ⟨rfl, rfl⟩, ⟨g₈.trans g₆, by rw [us], fun z => (q.1 ▸ q.2.1.2).1 (zw z), ?_⟩,
    .inr ⟨a, κ, l, w, v, ha, hw, fun I' m => ?_, by rw [← g₁]; exact dt, g₄.trans g₂, by rw [hb]; exact q.1 ▸ q.2.1.1⟩⟩
  · obtain ⟨e₁, n⟩ | ⟨x, e₁, e₂⟩ := (q.1 ▸ q.2.1.2).2
    · exact .inl ⟨e₁, (if_neg fun u => n u.1).trans wd⟩
    refine .inr ⟨a, ha, x, b₁ ▸ e₁, fun z => ?_⟩
    dsimp only
    rw [us, wd]
    by_cases g : a.transcript.task matches .keygen _
    · obtain ⟨e₃, e₄⟩ := e₂ (b₂ ▸ g)
      rw [e₄ (b₂ ▸ h.2.2.2 κ hw r l) (zw z)]
      simp only [e₃, g]
    · rw [if_neg fun u => g (b₂ ▸ u.1.2.2), if_neg fun u => g u.1]
  cases hI.symm.trans m
  simpa only [g₃, g₉] using tb
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
