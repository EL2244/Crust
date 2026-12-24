import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SettleCalls
/-! # Triples for the moves of the game -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open MoulinHelped.Sealed.OnBytes.Settle (Shows shows_party modeX tabling Draws owned rest Exit reply_cases Settled settled)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {s : St G}

theorem host_down (u : Shelf G × Used G) (x : Move G) (n : ∀ c r p, x ≠ .reply c r p) (z) : hostLate (fed true u none) x z = down (Sessions.core x z) := by
  have e : hostLate (fed true u none) x z = host (fed true u none) x z := by cases x <;> first | rfl | exact (n _ _ _ rfl).elim
  rw [e]
  unfold Sessions.core coreProbed host
  rw [down_map]
  refine congrArg _ ?_
  cases x with
  | reply => exact (n _ _ _ rfl).elim
  | online x =>
    show (_ <$> State.answerProbed (hooksL _) x : StateT _ _ _).run _ = down ((_ <$> State.answerProbed realHooks x : StateT _ _ _).run _)
    simp only [StateT.run_map, down_map]; exact congrArg _ (online_down ..)
  | look => rfl
  | start j t =>
    simp only [answer]
    show (ite _ _ _ : StateT _ _ _).run _ = down ((ite _ _ _ : StateT _ _ _).run _)
    split_ifs
    exacts [rfl, rfl]
  | abort c => simp only [answer]; cases z.1.runs[c]? <;> rfl
theorem tc_move {x : Move G} (n : ∀ c r p, x ≠ .reply c r p) {E : x.Reply × GameState G → Prop} (e : OnBytes.Settle.Ends E (Sessions.core x s.z)) :
    Tc (move x) s fun y s' => E (y, s'.z) ∧ s'.u = s.u ∧ s'.γ = s.γ := tc_ask (.inl (x, none)) <| by
  show Sim _ (_ <$> hostLate _ _ _) (_ <$> down (coreL _ _)) _
  have e' : coreL x s.z = Sessions.core x s.z := by cases x <;> first | rfl | exact (n _ _ _ rfl).elim
  rw [host_down _ _ n, e']
  exact Sim.map _ _ ((Sim.down e).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, by rw [q.1]; simp, q.2.2, q.1 ▸ q.2.1, rfl, rfl⟩)
theorem ends_online (x : OnlineMove G) (z : GameState G) : OnBytes.Settle.Ends (·.2.1 = z.1) (Sessions.core (.online x) z) :=
  OnBytes.Settle.Ends.map _ (by show OnBytes.Settle.Ends _ ((_ <$> State.answerProbed realHooks x : StateT _ _ _).run _); rw [StateT.run_map]; exact OnBytes.Settle.Ends.map _ ((OnBytes.Settle.Ends.any _).mono fun _ _ => rfl))
theorem ends_look (z : GameState G) : OnBytes.Settle.Ends (fun r => r.1.2 = z.1.runs.length ∧ r.2.1 = z.1) (Sessions.core .look z) := ⟨rfl, rfl⟩
/-- A new run that has sent its first message. -/
def Started (w : World G) (j : Party G) (t : Task G) (w' : World G) : Prop := w' = w ∨ t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧
  w'.tables = w.tables ∧ ∃ a, w'.runs = w.runs ++ [a] ∧ a.party = j ∧ a.transcript = ⟨t, []⟩ ∧ (∀ k, a.own.1.named k = none) ∧ a.log ≠ [] ∧
    ∀ κ ∈ a.wait, ∀ r l, Shows t j (κ r l)
theorem ends_start (j t) (z : GameState G) : OnBytes.Settle.Ends (fun r => Started z.1 j t r.2.1) (Sessions.core (.start j t) z) := by
  refine OnBytes.Settle.Ends.map _ ?_
  simp only [answer]
  show OnBytes.Settle.Ends _ ((ite _ _ _ : StateT _ _ _).run _)
  split_ifs with h
  swap; · exact .inl rfl
  have sh := shows_party (i := j) h.1
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t j = .send {} k := ⟨_, rfl⟩
  rw [e] at sh ⊢
  exact .inr ⟨h.1, h.2.1, rfl, ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], some k, none⟩, by show List.set _ _ _ = _; simp; rfl,
    rfl, rfl, fun _ => rfl, nofun, fun κ e => by cases e; exact sh.2⟩
def Aborted (w : World G) (c : ℕ) (y : Response G) (w' : World G) : Prop := w.runs[c]? = none ∧ w' = w ∧ y = .quiet ∨ ∃ a ∈ w.runs[c]?,
  w' = { w with runs := w.runs.set c { a with wait := none } } ∧ ∀ keys d, y = .disclosed keys d →
    a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ keys = (w.own a).streams ∧ d = a.own.2
theorem ends_abort (c) (z : GameState G) : OnBytes.Settle.Ends (fun r => Aborted z.1 c r.1 r.2.1) (Sessions.core (.abort c) z) := by
  refine OnBytes.Settle.Ends.map _ ?_
  simp only [answer]
  rcases e : z.1.runs[c]? with _ | a
  · exact .inl ⟨e, rfl, rfl⟩
  refine .inr ⟨a, e, rfl, fun keys d h => ?_⟩
  dsimp only at h
  split_ifs at h with k
  cases h; exact ⟨k.1, k.2.1, rfl, rfl⟩
/-- The seeds and the salt of a move in a batch. -/
def batchOf (o : Sown G × Dig × Bool) : Option (Sown G × Dig) := if o.2.2 then none else some (o.1, o.2.1)
/-- What the game did with a reply that the run a took: the table, the dithers and the next step. -/
def Took (s : St G) (c : ℕ) (r : Broadcast G) (p : Private G) (o : Sown G × Dig × Bool) (y : Response G) (s' : St G) : Prop :=
  ∃ a κ l w v, s.z.1.runs[c]? = some a ∧ a.wait = some κ ∧ (a.transcript.past = [] → ∀ j i, r.nonces j = .inl i → i < s.z.1.runs.length) ∧
    (∀ I ∈ (Settle.moved a r).transcript.sid, w = s.z.1 ∧ (w.tables.lookup I).isSome ∧ s'.γ.tab = s.γ.tab ∧ s'.γ.flow = s.γ.flow ∨ s.z.1.tables.lookup I = none ∧
      ∃ τ, w = { s.z.1 with tables := (I, τ) :: s.z.1.tables } ∧ s'.γ.tab = update s.γ.tab o.1.rid (some τ) ∧
        ∀ rid ∈ s'.γ.flow, rid ∈ s.γ.flow ∨ rid = o.1.rid ∧ o.2.2) ∧
    ((¬ Draws a ∧ v = a.own.2 ∨ Draws a ∧ ∀ x ∈ batchOf o, s.u.sown.lookup x.1 = none) ∧ s'.γ.eat = s.γ.eat ∨
      Draws a ∧ ∃ x ∈ batchOf o, ∃ v', v = nth v' ∧ s'.γ.eat = update s.γ.eat x (some v')) ∧
    s'.γ.opened = s.γ.opened ∧ Settled w c (owned a r p v) (κ r l) y s'.z.1
/-- The draws and hashes in use after a move. -/
def usedBy (o : Sown G × Dig × Bool) (u : Used G) : Used G := (((some o).filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ u
theorem Tie.use {γ : Ghost G} {u T T'} (h : Tie γ u T T') (o) : Tie { γ with used := usedBy o γ.used } u T T' :=
  { h with wide := fun i s v n => h.wide i s v fun m => n (List.mem_append_right _ m) }
theorem avg_map {A B : Type} (p : PMF A) (f : A → B) (φ : B → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := by
  rw [← PMF.bind_pure_comp]; exact (avg_bind ..).trans (congrArg (avg p) (funext fun a => avg_pure ..))
theorem sim_wide {γ : Ghost G} {u} (o : Sown G × Dig × Bool) : Sim (Tie γ u) (wideAt γ.used (some o)) (down drawWideMask)
    fun a b T T' => a = b ∧ Tie { γ with used := usedBy o γ.used } u T T' := by
  unfold wideAt
  generalize f : Option.filter _ (some o) = o'
  rcases o' with _ | x
  · exact (Sim.down (OnBytes.Settle.Ends.any _)).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨q.1, q.2.2.use o⟩
  obtain ⟨e, n⟩ := Option.filter_eq_some_iff.1 f
  cases e
  have n : o.2.2 = true ∧ (o.1.i, o.1.s, o.2.1) ∉ γ.used := by simpa using n
  intro T T' W W' t v
  have law := t.law (ex (.wide o.1.i o.1.s o.2.1)) nofun
  refine (lazy_new (ν := T.ν) (z := ex (.wide o.1.i o.1.s o.2.1)) (fun s => W (wideOf s)) (t.wide _ _ _ n.2)).trans_le ?_
  rw [law]
  refine le_trans (avg_le_avg (F' := fun s => run' (W' (wideOf s)) T') fun y _ => v (wideOf y) (wideOf y) (T.put (ex (.wide o.1.i o.1.s o.2.1)) y) T' ⟨rfl, ?_⟩) ?_
  · have off {z} (e : z ≠ ex (.wide o.1.i o.1.s o.2.1)) : (T.put (ex (.wide o.1.i o.1.s o.2.1)) y) z = T z := put_ne _ _ e
    exact { t with
      same := fun z m => (off fun q => m (by subst q; trivial)).trans (t.same z m)
      bare := fun rid a b q => ⟨(off (z := cl (.streams rid a b)) nofun).trans (t.bare _ a b q).1,
        (off (z := cl (.lane rid (a, b))) nofun).trans (t.bare _ a b q).2.1, (t.bare _ a b q).2.2⟩
      tab := fun rid a b τ' f q => (t.tab _ a b _ f q).imp fun _ y => ⟨y.1, (off (z := cl (.streams rid a b)) nofun).trans y.2⟩
      setS := fun rid a b _ q o => (off (z := cl (.streams rid a b)) nofun).trans (t.setS _ _ _ _ q o)
      flow := fun rid a b f => (off (z := ex (.flow rid a b)) nofun).trans (t.flow _ _ _ f)
      wide := fun i s v m => (off fun q => m (by cases q; simp only [usedBy, Option.filter_some, n.1, if_true]; exact .head _)).trans (t.wide _ _ _ fun k => m (List.mem_append_right _ k))
      eat := fun x salt v c e => ⟨(off (z := cl (.dither x salt c)) nofun).trans (t.eat _ _ _ _ e).1, (t.eat _ _ _ _ e).2⟩
      unread := fun x salt c e o f => (off (z := cl (.dither x salt c)) nofun).trans (t.unread _ _ _ e o f) }
  · refine le_of_eq ((avg_map (unif (Fin 4 → Stream)) wideOf fun v => run' (W' v) T').symm.trans ?_)
    rw [wide_law, avg_map]
    exact (lazy_drawn _ _ _).symm
/-- The ghosts agree but for the draws in use. -/
structure Same (γ γ' : Ghost G) : Prop where (tab : γ'.tab = γ.tab) (eat : γ'.eat = γ.eat) (opened : γ'.opened = γ.opened) (flow : γ'.flow = γ.flow)
theorem Same.of {γ γ' : Ghost G} (e : γ' = γ) : Same γ γ' := e ▸ ⟨rfl, rfl, rfl, rfl⟩
/-- The state in which a reply is answered. -/
def St.late (s : St G) (x : Move G) : St G := { s with z := (s.z.1.late Task.plan x, s.z.2) }
theorem tc_reply {c r p o} {s₀ : St G} (e₀ : s = s₀.late (.reply c r p)) (h : ∀ a ∈ s.z.1.runs[c]?, a.wait.isSome →
      (∀ I ∈ (Settle.moved a r).transcript.sid, s.z.1.tables.lookup I = none → s.γ.tab o.1.rid = none) ∧
      (Draws a → ∀ x ∈ batchOf o, s.γ.eat x = none ∧ (x.1.i, x.1.rid) ∉ s.γ.opened ∧ G.committee x.1.i = a.transcript.task.committee)) :
    Tc (move (.reply c r p) (some o)) s₀ fun y s' => s'.u = s.u ∧ s'.γ.real = s.γ.real ∧
      (Exit s.z.1 c y s'.z.1 ∧ Same s.γ s'.γ ∨ Took s c r p o y s') := tc_ask (.inl (.reply c r p, some o)) <| by
  have z₀ : (s₀.z.1.late Task.plan (.reply c r p), s₀.z.2) = s.z := by rw [e₀]; rfl
  have u₀ : s₀.u = s.u := by rw [e₀]; rfl
  have g₀ : s₀.γ = s.γ := by rw [e₀]; rfl
  show Sim _ (_ <$> host _ _ _) (_ <$> down (host _ _ _)) _
  rw [z₀, u₀, g₀]
  unfold host
  rw [down_map]
  refine Sim.map _ _ (Sim.map _ _ ?_)
  obtain ⟨y, w', ex', e⟩ | ⟨a, κ, l, ha, hw, bl, e⟩ := reply_cases s.z.1 c r p
  · rw [e, e]; exact Sim.ret fun _ _ t => ⟨_, rfl, t.use o, rfl, rfl, .inl ⟨ex', rfl, rfl, rfl, rfl⟩⟩
  rw [e, e]
  replace h := h a ha (by simp [hw])
  obtain ⟨I, hI⟩ : ∃ I, (Settle.moved a r).transcript.sid = some I := by simp [Settle.moved, Transcript.sid, List.getLast?_cons]
  simp only [rest, StateT.run_bind, down_bind]
  refine Sim.bind (Q := fun x x' T T' => x = x' ∧ x.2 = s.z.2 ∧ ∃ γ, Tie γ s.u T T' ∧ γ.eat = s.γ.eat ∧ (γ.opened = s.γ.opened ∧ γ.used = s.γ.used ∧ γ.real = s.γ.real) ∧
    (x.1 = s.z.1 ∧ (x.1.tables.lookup I).isSome ∧ γ.tab = s.γ.tab ∧ γ.flow = s.γ.flow ∨ s.z.1.tables.lookup I = none ∧
      ∃ τ, x.1 = { s.z.1 with tables := (I, τ) :: s.z.1.tables } ∧ γ.tab = update s.γ.tab o.1.rid (some τ) ∧
        ∀ rid ∈ γ.flow, rid ∈ s.γ.flow ∨ rid = o.1.rid ∧ o.2.2)) ?_ fun x x' => ?_
  · simp only [tabling, hI]
    split_ifs with k
    · exact Sim.ret fun _ _ t => ⟨rfl, rfl, s.γ, t, rfl, ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, k, rfl, rfl⟩⟩
    have k := Option.not_isSome_iff_eq_none.1 k
    simp only [StateT.run_map, down_map]
    refine Sim.map _ _ ?_
    show Sim _ (_ <$> each _ _) (down (_ <$> _)) _
    rw [down_map]
    refine Sim.map _ _ fun T T' W W' t v => ?_
    have no := h.1 I hI k
    by_cases fl : o.2.2
    · simp only [fl, if_true]
      refine (fresh_flow o.1.rid T W (fun τ => run' (W' τ) T') (fun a b => t.flow _ _ _ no) (fun a b => t.law _ nofun) fun τ T₁ e₁ e₂ => v τ τ ⟨T.ν, T₁⟩ T'
        ⟨rfl, rfl, { s.γ with tab := update s.γ.tab o.1.rid (some τ), flow := insert o.1.rid s.γ.flow }, ?_, rfl, ⟨rfl, rfl, rfl⟩,
          .inr ⟨k, τ, rfl, rfl, fun rid m => m.elim (fun e => .inr ⟨e, fl⟩) .inl⟩⟩).trans (lazy_drawn _ _ _).ge
      have off {z} (n : ∀ rid a b, z ≠ ex (.flow rid a b)) : T₁ z = T z := e₂ z fun _ _ => n _ _ _
      refine { t with
        same := fun z n => (e₂ z fun a b e => n (by subst e; trivial)).trans (t.same z fun m => n ?_)
        bare := fun rid a b f => ?_
        tab := fun rid a b τ' f q => ?_
        flowed := fun rid m => ?_
        flow := fun rid a b f => ?_
        wide := fun i s v f => (off (by intros; intro k; cases k)).trans (t.wide _ _ _ f)
        eat := fun x salt v c e => ⟨(off (by intros; intro k; cases k)).trans (t.eat _ _ _ _ e).1, (t.eat _ _ _ _ e).2⟩
        unread := fun x salt c e o f => (off (by intros; intro k; cases k)).trans (t.unread _ _ _ e o f)
        setS := fun rid a b y e k => (off (by intros; intro k; cases k)).trans (t.setS _ _ _ _ e k) }
      · rcases z with (z | z) | z
        · cases z with
          | streams rid a b =>
            by_cases e : rid = o.1.rid
            · subst e; simp [Ghost.Eaten]
            · simpa [Ghost.Eaten, update_of_ne e] using m
          | _ => exact m
        · cases z <;> exact m
        · exact m
      · have e : rid ≠ o.1.rid := fun e => by subst e; simp at f
        have y := t.bare _ a b ((update_of_ne e ..).symm.trans f)
        exact ⟨(off (by intros; intro k; cases k)).trans y.1, (off (by intros; intro k; cases k)).trans y.2.1, y.2.2⟩
      · have e : rid ≠ o.1.rid := fun e => f (.inl e)
        exact (t.tab _ a b _ (fun m => f (.inr m)) ((update_of_ne e ..).symm.trans q)).imp fun _ y => ⟨y.1, (off (by intros; intro k; cases k)).trans y.2⟩
      · by_cases e : rid = o.1.rid
        · subst e; simp
        · simpa [update_of_ne e] using t.flowed rid (m.resolve_left e)
      · have e : rid ≠ o.1.rid := fun e => by subst e; simp at f
        exact (e₂ _ fun _ _ q => e (by cases q; rfl)).trans (t.flow _ _ _ ((update_of_ne e ..).symm.trans f))
    have e (a b : Party G) : up (read (.streams o.1.rid a b) >>= fun y => if a < b then update y .online <$> read (.lane o.1.rid (a, b)) else pure y) =
        look (.streams o.1.rid a b) >>= fun y => if a < b then update y .online <$> look (.lane o.1.rid (a, b)) else pure y := by
      split_ifs <;> rfl
    simp only [fl, Bool.false_eq_true, if_false, true_or, if_true, e]
    refine (fresh_table o.1.rid T T' W W' (fun a b => (t.bare _ a b no).1) (fun a b => (t.bare _ a b no).2.1) (fun a b => (t.bare _ a b no).2.2)
      (fun z n => t.law z fun _ _ _ e => (n _ _ _ e).elim)
      fun τ σ T₁ T₁' e₁ e₂ e₃ e₄ => v τ τ ⟨T.ν, T₁⟩ T₁'
      ⟨rfl, rfl, { s.γ with tab := update s.γ.tab o.1.rid (some τ) }, ?_, rfl, ⟨rfl, rfl, rfl⟩, .inr ⟨k, τ, rfl, rfl, fun _ => .inl⟩⟩).trans (lazy_drawn _ _ _).ge
    have off {rid} (n : rid ≠ o.1.rid) (a b) : T₁ (cl (.streams rid a b)) = T (cl (.streams rid a b)) ∧
        T₁ (cl (.lane rid (a, b))) = T (cl (.lane rid (a, b))) ∧ T₁' (cl (.spare rid a b)) = T' (cl (.spare rid a b)) :=
      ⟨e₂ _ (fun _ _ k => n (Cell.streams.inj (cl_inj k)).1) (by intros; intro k; cases k),
        e₂ _ (by intros; intro k; cases k) fun _ _ k => n (Cell.lane.inj (cl_inj k)).1, e₄ _ fun _ _ k => n (Cell.spare.inj (cl_inj k)).1⟩
    refine { t with
      same := fun z n => (e₂ z (fun a b e => n (by subst e; simp [Ghost.Eaten])) fun a b e => n (by subst e; trivial)).trans
        ((t.same z fun m => n ?_).trans (e₄ z fun a b e => n (by subst e; trivial)).symm)
      bare := fun rid a b f => ?_
      tab := fun rid a b τ' f q => ?_
      flowed := fun rid m => ?_
      flow := fun rid a b f => ?_
      wide := fun i s v f => (e₂ _ (by intros; intro k; cases k) (by intros; intro k; cases k)).trans (t.wide _ _ _ f)
      eat := fun x salt v c e => ⟨(e₂ _ (by intros; intro k; cases k) (by intros; intro k; cases k)).trans (t.eat _ _ _ _ e).1, (t.eat _ _ _ _ e).2⟩
      unread := fun x salt c e o f => (e₂ _ (by intros; intro k; cases k) (by intros; intro k; cases k)).trans (t.unread _ _ _ e o f)
      setS := fun rid a b y e k => ?_ }
    · rcases z with (z | z) | z
      · cases z with
        | streams rid a b =>
          by_cases e : rid = o.1.rid
          · subst e; simp [Ghost.Eaten]
          · simpa [Ghost.Eaten, update_of_ne e] using m
        | _ => exact m
      · cases z <;> exact m
      · exact m
    · have n : rid ≠ o.1.rid := fun c => by subst c; simp at f
      obtain ⟨x₁, x₂, x₃⟩ := off n a b
      have y := t.bare _ a b ((update_of_ne n ..).symm.trans f)
      exact ⟨x₁.trans y.1, x₂.trans y.2.1, x₃.trans y.2.2⟩
    · by_cases n : rid = o.1.rid
      · subst n; simp only [update_self, Option.some.injEq] at q; subst q; exact ⟨_, e₃ a b, e₁ a b⟩
      · obtain ⟨x₁, -, x₃⟩ := off n a b
        obtain ⟨σ', y₁, y₂⟩ := t.tab _ a b _ f ((update_of_ne n ..).symm.trans q)
        exact ⟨σ', x₃.trans y₁, x₁.trans y₂⟩
    · by_cases e : rid = o.1.rid
      · subst e; simp
      · simpa [update_of_ne e] using t.flowed rid m
    · have e : rid ≠ o.1.rid := fun e => by subst e; simp at f
      exact (e₂ _ (by intros; intro k; cases k) (by intros; intro k; cases k)).trans (t.flow _ _ _ ((update_of_ne e ..).symm.trans f))
    · have x := t.setS _ _ _ _ e k
      exact (off (fun c => by rw [c, (t.bare _ a b no).1] at x; cases x) a b).1.trans x
  refine Sim.of fun T₀ T₀' ⟨e, e', γ, t₀, g₁, ⟨g₂, g₅, g₆⟩, tb⟩ => ?_
  subst e
  obtain ⟨w, z⟩ := x
  subst e'
  refine Sim.mono (P := Tie γ s.u) ?_ (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => q
  have split {m : Type → Type 1} [Monad m] (x y : m (ℕ → Pair)) (f : (ℕ → Pair) → m (Response G × World G)) :
      (if Draws a then x >>= f else y >>= f) = (if Draws a then x else y) >>= f := by split_ifs <;> rfl
  rw [split, split, StateT.run_bind, StateT.run_bind, down_bind]
  refine Sim.bind (Q := fun (x x' : (ℕ → Pair) × State G) T T' => x = x' ∧ x.2 = s.z.2 ∧ ∃ γ', Tie γ' s.u T T' ∧ γ'.tab = γ.tab ∧ (γ'.opened = γ.opened ∧ γ'.used = γ.used ∧ γ'.real = γ.real ∧ γ'.flow = γ.flow) ∧
    ((¬ Draws a ∧ x.1 = a.own.2 ∨ Draws a ∧ ∀ x ∈ batchOf o, s.u.sown.lookup x.1 = none) ∧ γ'.eat = γ.eat ∨
      Draws a ∧ ∃ y ∈ batchOf o, ∃ v', x.1 = nth v' ∧ γ'.eat = update γ.eat y (some v'))) ?_ fun x x' => ?_
  · split_ifs with d
    swap; · exact Sim.ret fun _ _ t => ⟨rfl, rfl, γ, t, rfl, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨.inl ⟨d, rfl⟩, rfl⟩⟩
    show Sim _ (((some o).filter fun o => ¬ o.2.2 ∧ (s.u.sown.lookup o.1).isSome).elim (_ <$> down _) _) (down (_ <$> _)) _
    rw [down_map]
    generalize f : Option.filter _ (some o) = o'
    rcases o' with _ | x₀
    · refine Sim.map _ _ ((Sim.down (OnBytes.Settle.Ends.any _)).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨by rw [q.1], rfl, γ, q.2.2, rfl, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨.inr ⟨d, fun x m => ?_⟩, rfl⟩⟩)
      by_cases fl : o.2.2
      · simp [batchOf, fl] at m
      obtain rfl : x = (o.1, o.2.1) := by simpa [batchOf, fl] using m.symm
      exact Option.not_isSome_iff_eq_none.1 fun k => by rw [Option.filter_some, if_pos (decide_eq_true ⟨fl, k⟩)] at f; cases f
    obtain ⟨e₁, reg⟩ := Option.filter_eq_some_iff.1 f
    cases e₁
    obtain ⟨fl, reg⟩ : ¬ o.2.2 ∧ (s.u.sown.lookup o.1).isSome := by simpa using reg
    obtain ⟨x, hx⟩ : ∃ x, x = (o.1, o.2.1) := ⟨_, rfl⟩
    have bx : x ∈ batchOf o := by rw [hx]; exact if_neg fl
    obtain ⟨n₁, n₂, n₃⟩ := h.2 d x bx
    rw [show o.1 = x.1 by rw [hx]] at reg
    dsimp only [Option.elim]
    rw [show o.2.1 = x.2 by rw [hx], show o.1 = x.1 by rw [hx]]
    rw [← g₁] at n₁; rw [← g₂] at n₂
    refine Sim.map _ _ fun T T' W W' t v => ?_
    have e (c) : up ((ditherAt x.1.i ·.1) <$> (Aid.dither x.1 x.2 c).under true (bare s.u)) = ditherAt x.1.i <$> look (.dither x.1 x.2 c) := by
      simp only [Aid.under, Aid.serve, if_true, show (bare s.u).sown = s.u.sown from rfl, reg]; rfl
    simp only [up_each, e]
    refine (fresh_dithers x.1 x.2 64 id T W (fun τ => run' (W' τ) T') injective_id (fun c => ⟨t.unread _ _ _ n₁ n₂ (t.free reg), t.law _ fun _ _ _ q => by cases q; exact n₁⟩)
      fun τ ν e₁ e₂ => v τ τ ⟨ν, T.T⟩ T'
      ⟨rfl, rfl, { γ with eat := update γ.eat x (some τ) }, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨d, x, bx, τ, rfl, rfl⟩⟩).trans (le_of_eq ?_)
    swap
    · have e : G.roundingRow (G.committee x.1.i) = (Settle.moved a r).transcript.task.roundingRow := congrArg G.roundingRow n₃
      rw [e]; generalize (each 64 fun _ => dither (Settle.moved a r).transcript.task.roundingRow) = q; exact (lazy_drawn _ _ _).symm
    have other {y salt} (e : (γ.eat (y, salt)).isSome) : (y, salt) ≠ x := fun c => by rw [c, n₁] at e; cases e
    have off {y salt} (c) (e : (y, salt) ≠ x) : ν (cl (.dither y salt c)) = T.ν (cl (.dither y salt c)) :=
      e₂ _ fun _ k => e (Prod.ext (Cell.dither.inj (cl_inj k)).1 (Cell.dither.inj (cl_inj k)).2.1)
    refine { t with
      same := fun z n => t.same z fun m => n ?_
      law := fun z n => (e₂ z fun c e => by simpa using n _ _ _ e).trans (t.law z fun y salt c e => ?_)
      eat := fun y salt v c e => ?_
      unread := fun y salt c e o f => ?_
      setD := fun y salt c d e => (t.setD _ _ _ _ e).imp_right fun m => by simpa only [update_of_ne (other m)] using m
      rel := fun i rid c m => ⟨(t.rel _ _ _ m).1, fun y salt e e₃ e₄ => (t.rel _ _ _ m).2 y salt ?_ e₃ e₄⟩
      reg := fun y salt e => ?_ }
    · rcases z with (z | z) | z
      · cases z with
        | dither y salt c => simpa [Ghost.Eaten, update_of_ne (other m)] using m
        | _ => exact m
      · cases z <;> exact m
      · exact m
    · by_cases k : (y, salt) = x
      · rw [k]; exact n₁
      · exact (update_of_ne k ..).symm.trans (n _ _ _ e)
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
  refine Sim.of fun T₀ T₀' ⟨e, e', γ', t₀, g₃, ⟨g₄, g₇, g₈, g₉⟩, dt⟩ => ?_
  subst e
  obtain ⟨v, z⟩ := x
  subst e'
  refine Sim.mono (P := Tie γ' s.u) ?_ (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => q
  rw [settle_low (like_fed ..), settle_real, down_bind]
  refine Sim.bind (Q := fun a b T T' => a = b ∧ Tie { γ' with used := usedBy o γ'.used } s.u T T') ?_ fun y y' => Sim.of fun T₀ T₀' ⟨e, t₀⟩ => ?_
  · split_ifs
    · have := sim_wide (γ := γ') (u := s.u) o
      rwa [g₇, g₅] at this ⊢
    · exact Sim.ret fun _ _ t => ⟨rfl, t.use o⟩
  subst e
  refine (Sim.down (γ := { γ' with used := usedBy o γ'.used }) (u := s.u) (settledV ..)).mono (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q =>
    ⟨_, by rw [q.1, g₇, g₅]; rfl, q.2.2, rfl, g₈.trans g₆,
    .inr ⟨a, κ, l, w, v, ha, hw, bl, fun I' m => ?_, by rw [← g₁]; exact dt, g₄.trans g₂, q.1 ▸ q.2.1⟩⟩
  cases hI.symm.trans m
  simpa only [g₃, g₉] using tb
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
