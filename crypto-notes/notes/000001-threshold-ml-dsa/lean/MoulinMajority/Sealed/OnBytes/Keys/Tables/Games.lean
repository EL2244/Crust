import MoulinMajority.Sealed.OnBytes.Keys.Tables.GamesLeft
/-! # The same program under the relay -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem}
/-- The private tables of the relay first, and then the oracles of the process. -/
abbrev Turned (G : Setup) := Own G ⊕ Oracle G
abbrev Turned.Ans (G : Setup) : Turned G → Type := Two (Own.Ans G) (Oracle.Ans G)
def unturn : (z : Wide G) → Turned.Ans G z.swap → Wide.Ans G z | .inl _, y => y | .inr _, y => y
def turning (z : Wide G) : Prog (Turned G) (Turned.Ans G) (Wide.Ans G z) := unturn z <$> call z.swap
abbrev turnedLaw (G : Setup) : (z : Turned G) → PMF (Turned.Ans G z) := laws (laws (laws Fun.law Point.law) More.law) (Oracle.law G)
theorem lazy_turning (p : Wides G α) : lazy (turnedLaw G) (p.via turning) (fun _ => none) = lazy (Wide.law G) p fun _ => none :=
  tools.tables.1 _ _ _ _ _ _ _ Sum.swap unturn p Sum.swap_leftInverse.injective fun z => by cases z <;> exact PMF.map_id _
abbrev realModel (T : Site) (K : MoulinMajority.Kem) (G : Setup) : Model (RealKem.real K (T.wire (G := G))) := Model.static fun c => c.T - 1
abbrev beneath (T : Site) (K : MoulinMajority.Kem) (G : Setup) := Hop.under (Own.Ans G) (realModel T K G).answer
theorem serve_moves (p : Wides G α) (c) : (p.via (asMove T K)).serve (beneath T K G) c = (·, c) <$> p.via turning := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with z | z
    · exact congrArg (Prog.ask (Sum.inr z)) (funext ih)
    · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem serve_then (p : Wides G α) (f : α → Relayed T K G β) (c) :
    (p.via (asMove T K) >>= f).serve (beneath T K G) c = p.via turning >>= fun a => (f a).serve (beneath T K G) c := by
  rw [Common.serve_seq, serve_moves, bind_map_left]
abbrev Kept (G : Setup) := (Party G → Bytes) × Bytes × (Party G → List (Bytes × KeyInfo))
theorem host_oracle (z) (s : Kept G) (c) : Law.nest (relay T K G α).host (beneath T K G) (.oracle z) (s, c) =
    (back T s.1 s.2.1 z).via turning >>= fun y => pure (y, s, c) :=
  (congrArg (Functor.map _) (serve_then (back T s.1 s.2.1 z) (fun y => pure (y, s)) c)).trans (_root_.map_bind ..)
/-- The relay after an answer of machine i. -/
def noted (s : Kept G) (i : Party G) (y : Option (Said G × List (Note (types G Unit)))) : Kept G :=
  (s.1, s.2.1, update s.2.2 i (s.2.2 i ++ (y.bind fun z => z.1.stored.map (z.1.name, ·)).toList))
theorem host_step (i run x) (w : Pinned G) (l : Party G → List (Bytes × KeyInfo)) (c) :
    Law.nest (relay T K G α).host (beneath T K G) (.step i run x) ((w.1, List.ofFn w.2, l), c) =
    ((ordered T w (l i) x).via (back T w.1 (List.ofFn w.2))).via turning >>= fun o =>
      (fun r => (r.1, noted (w.1, List.ofFn w.2, l) i r.1, r.2)) <$> second ((realModel T K G).answer (.step i run o) c) := by
  have : (relay T K G α).host (.step i run x) (w.1, List.ofFn w.2, l) = ((ordered T w (l i) x).via (back T w.1 (List.ofFn w.2))).via (asMove T K) >>= fun o =>
      (.ask (.inl (.step i run o)) fun y => .ret (y, noted (w.1, List.ofFn w.2, l) i y) : Relayed T K G _) := by
    cases x with
    | inl => rfl
    | inr b => simp only [ordered, Sum.elim_inr, Hop.via_map]; rfl
  refine (congrArg (fun p => Functor.map _ (Prog.serve _ p c)) this).trans ((congrArg (Functor.map _) (serve_then ..)).trans ((_root_.map_bind ..).trans ?_))
  exact congrArg _ (funext fun o => _root_.map_bind ..)
/-- How both kinds of calls are read. -/
def reading (T : Site) (w : Pinned G) (z : Mixed G) : Prog (Turned G) (Turned.Ans G) (Mixed.Ans G z) := (onRight T w.1 (List.ofFn w.2) z).via turning
theorem reading_right {w : Pinned G} (p : Prog (Oracle G) (Oracle.Ans G) α) : (toRight p).via (reading T w) = second p := by
  rw [right_via]; rfl
theorem reading_left {w : Pinned G} (p : Octets G α) : (toLeft p).via (reading T w) = (p.via (back T w.1 (List.ofFn w.2))).via turning := by
  rw [left_via, Common.via_via]; rfl
/-- The order keeps a command, and no order hands over an input that is read. -/
def Follows (x : Command (types G Unit) ⊕ Bid) (o : Command (types G Unit) ⊕ Order G) : Prop :=
  o.map id (fun _ => (.copy 0 0 : Order G)) = x.map id (fun _ => .copy 0 0) ∧ ∀ p y, o ≠ .inr (.give p y)
theorem leaves_ordered (w : Pinned G) (l x) : Leaves (Follows x) (ordered T w l x) := by
  rcases x with c | b
  · exact ⟨rfl, nofun⟩
  refine Rule.leaves_bind (P := fun o => ∀ p y, o ≠ .give p y) (leaves_via ?_ _) fun o h => ⟨rfl, fun p y e => h p y (Sum.inr.inj e)⟩
  cases b with
  | copy => exact nofun
  | feed => exact nofun
  | «open» p task period seed =>
    simp only [Site.order]
    split
    · split
      · split
        · exact nofun
        · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ _ => ?_
          beta_reduce
          split <;> exact nofun
        · exact nofun
      · exact nofun
    · exact nofun
def Joined (c : Config (onBytes T K G) × Pinned G) (t : Kept G × Config (RealKem.real K (T.wire (G := G)))) : Prop :=
  asRead c.1 = blank t.2 ∧ Fed (RealKem.plain t.2).log ∧ t.1 = (c.2.1, List.ofFn c.2.2, fun i => namesOf (c.1.state i).1.2)
theorem countable_turned : ∀ z, Countable (Turned.Ans G z) := fun z => by
  rcases z with ((f | x) | x) | (z | x) | x
  exacts [by cases f <;> infer_instance, countable_point x, by cases x <;> infer_instance, by cases z <;> infer_instance, countable_point x,
    by cases x <;> infer_instance]
theorem asRead_bad (c : Config (onBytes T K G)) (i) : (asRead c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem asRead_started (c : Config (onBytes T K G)) (i run t) : (asRead c).log.Started i run t ↔ c.log.Started i run t := by
  refine ⟨fun ⟨o, n, u⟩ => ?_, fun ⟨o, n, u⟩ => ⟨o, n, List.mem_map.2 ⟨_, u, rfl⟩⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q; exact ⟨_, _, m⟩
theorem serve_directory {n : ℕ} (f : Fin n → Party G) (c : Config (RealKem.real K (T.wire (G := G)))) :
    (each n fun j => (.ask (.inl (.ideal none (f j))) fun y => .ret (y.getD []) : Relayed T K G Bytes)).serve (beneath T K G) c = pure (fun j => c.shared (f j), c) := by
  induction n with
  | zero => exact congrArg (fun v => (pure (v, c) : Prog _ _ _)) (Subsingleton.elim ..)
  | succ n ih =>
    have one (j : Party G) : (.ask (.inl (.ideal none j)) fun y => .ret (y.getD []) : Relayed T K G Bytes).serve (beneath T K G) c = pure (c.shared j, c) := by
      show (second ((realModel T K G).answer (.ideal none j) c) >>= _) = _
      rw [Model.answer, if_pos nofun]; rfl
    rw [each, Common.serve_seq, one, pure_bind, Common.serve_seq, ih, pure_bind]
    exact congrArg (fun v => (pure (v, c) : Prog _ _ _)) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
abbrev pinTurned (T : Site) (pk : Party G → Bytes) : Prog (Turned G) (Turned.Ans G) Dig := .ask (.inl (.inl (.inl (T.cohortIn pk)))) .ret
theorem right_le {win : Goal (layered (T.wire (G := G))) α} (sw : Seemly win) (A) :
    (parGame T K win (turnedLaw G) (pinTurned T) (reading T)).chance A ≤ RealKem.reach K T.wire win ((relay T K G α).run A) := by
  have := countable_turned (G := G)
  have r : RealKem.reach K T.wire win ((relay T K G α).run A) =
      (Game.on (Oracle.law G) (begun (RealKem.real K T.wire) G.corrupt <$> (RealKem.real K T.wire).setup) (realModel T K G).answer
        fun a g => (fun b => decide b) <$> ((· ∨ RealKem.Twice K T.wire g) <$> win a (RealKem.plain g))).chance ((relay T K G α).run A) := by
    rw [RealKem.reach, Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]
  rw [r, comp_on]
  refine on_le _ (fun _ => Joined) (fun g F F' h => ?_) (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · show _ ≤ avg (fixed g (drawn T K fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((relay T K G α).first (begun (RealKem.real K T.wire) G.corrupt y).1).serve (beneath T K G) (begun (RealKem.real K T.wire) G.corrupt y).2)) F'
    simp only [drawn, Sessions.mean_draw]
    refine avg_le_avg fun u _ => avg_le_avg fun hedge _ => avg_le_avg fun x _ => (avg_pure ..).trans_le ?_
    refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g (Functor.map _ p)) F') ((Common.serve_seq ..).trans
      (congrArg (· >>= _) (serve_directory (fun j => j) _)))).symm
    refine (h _ (_, _, _) (_, _) ⟨?_, fun i run p x y notes u => ?_, rfl⟩).trans_eq (avg_pure ..).symm
    · simp only [asRead, blank, begun, List.map_map]; rfl
    · simp [begun, RealKem.plain] at u
  · obtain ⟨s, c'⟩ := t
    obtain ⟨c, w⟩ := c
    obtain ⟨e₁, e₂, e₃⟩ := e
    dsimp only at e₁ e₂ e₃; subst e₃
    have st : c.state = c'.state := congrArg Config.state e₁
    have sh : c.shared = c'.shared := congrArg Config.shared e₁
    have bad (i) : c.log.Corrupt i ↔ c'.log.Corrupt i := by rw [← asRead_bad, e₁, blank_bad]
    rw [parHost, Sessions.mean_map]
    cases x with
    | oracle z =>
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (host_oracle z _ c')).trans (Sessions.mean_bind ..)).symm
      refine le_of_eq_of_le (Sessions.mean_bind g ((back T w.1 (List.ofFn w.2) z).via turning) _ _) ?_
      exact avg_le_avg fun y _ => (avg_pure ..).trans_le ((h _ (_, _) (_, _) ⟨e₁, e₂, rfl⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      show avg (PMF.pure _) _ ≤ avg (fixed g (_ <$> (second ((realModel T K G).answer (.corrupt i) c') >>= _))) F'
      rw [Model.answer, if_neg fun u => u.1]
      exact (avg_pure ..).trans_le ((h _ (_, _) (_, _) ⟨e₁, e₂, rfl⟩).trans_eq (avg_pure ..).symm)
    | ideal b j =>
      show avg (PMF.pure _) _ ≤ avg (fixed g (_ <$> (second ((realModel T K G).answer (.ideal b j) c') >>= _))) F'
      rw [Model.answer]
      simp only [bad, sh]
      split_ifs <;> exact (avg_pure ..).trans_le ((h _ (_, _) (_, _) ⟨e₁, e₂, rfl⟩).trans_eq (avg_pure ..).symm)
    | step i run x =>
      have started (t) : c.log.Started i run t ↔ c'.log.Started i run t := by rw [← asRead_started, e₁, blank_started]
      have left {o} (f : Follows x o) : o.isLeft = x.isLeft := by
        have := congrArg Sum.isLeft f.1; simpa only [Sum.isLeft_map] using this
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (host_step i run x w _ c')).trans (Sessions.mean_bind ..)).symm
      rw [answering]
      have lv := leaves_at (g := g) (leaves_via (leaves_via (leaves_ordered (T := T) w (namesOf (c.state i).1.2) x) (back T w.1 (List.ofFn w.2))) turning)
      by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
      swap
      · rw [if_neg u]
        refine (avg_pure ..).trans_le ((avg_const _ _).symm.trans_le (avg_le_avg fun o m => ?_))
        rw [Model.answer, if_neg fun v => u ⟨fun b => v.1 ((bad i).1 b), fun l t b => v.2.2 (left (lv o m) ▸ l) t ((started t).1 b)⟩]
        refine (h _ (_, _) (_, _) ⟨e₁, e₂, ?_⟩).trans_eq (avg_pure ..).symm
        simp [noted]
      rw [if_pos u]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      show avg (fixed g (Prog.via _ (_ >>= _))) _ ≤ _
      rw [Hop.via_bind, reading_left, Sessions.mean_bind]
      refine avg_le_avg fun o m => ?_
      rw [Model.answer, if_pos ⟨fun b => u.1 ((bad i).2 b), trivial, fun l t b => u.2 (left (lv o m) ▸ l) t ((started t).2 b)⟩, Hop.via_map, reading_right,
        Sessions.mean_map, Sessions.mean_map]
      refine le_of_le_of_eq ?_ ((avg_bind ..).trans (avg_pure ..)).symm
      show _ ≤ avg (fixed g (second (Prog.serve _ (onOracles (_ <$> acting K T.wire i (c'.state i) o)) _ >>= _))) _
      rw [serve_link, bind_map_left, bind_map_left, second, second, Hop.via_bind, Sessions.mean_bind]
      rw [show acting K T.wire i (c'.state i) o = acting K T.wire i (c.state i) o by rw [st]]
      refine avg_le_avg fun y my => (h _ (_, _) (noted (w.1, List.ofFn w.2, fun i => namesOf (c.state i).1.2) i (some (y.1.1, [])),
        stepped c' i run o (y.1.1, []) (((c'.state i).1.1, y.1.2), y.2) c'.shared)
        ⟨?_, fun j k p z v notes u => ?_, ?_⟩).trans_eq (avg_pure (some (y.1.1, []), stepped c' i run o (y.1.1, []) (((c'.state i).1.1, y.1.2), y.2) c'.shared)
          fun a => F' (a.1, noted (w.1, List.ofFn w.2, fun i => namesOf (c.state i).1.2) i a.1, a.2)).symm
      · have ev : c.log.events.map _ = c'.log.events.map blankEvent := congrArg (·.log.events) e₁
        have pb : c.log.pub = c'.log.pub := congrArg (·.log.pub) e₁
        simp only [asRead, blank, stepped, Log.add, List.map_cons, blankEvent, (lv o m).1, ev, pb, st, sh]
      · rcases List.mem_cons.1 (mem_plain.1 u) with v | v
        · cases v; exact (lv _ m).2 _ _ rfl
        · exact e₂ _ _ _ _ _ _ (mem_plain.2 v)
      · refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        by_cases q : j = i
        · subst q; simp only [noted, stepped, update_self]
          exact (leaves_at (leaves_via (acting_keeps j (c.state j) o) _) y my).2.symm
        · simp only [noted, stepped]; rw [update_of_ne q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]
  · obtain ⟨s, c'⟩ := t
    obtain ⟨e₁, e₂, -⟩ := e
    show fixed g (_ <$> _) true ≤ fixed g (second _) true
    rw [ending, Hop.via_map, reading_right, e₁, sw.same a _ _ (blank_like c' e₂) rfl, second, second, Hop.via_map, Hop.via_map]
    exact le_rfl
theorem lazy_none {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : Leaves (¬ ·) p) (t) : lazy ν p t True = 0 := by
  induction p generalizing t with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw q k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask z k ih =>
    unfold lazy
    cases t z with
    | some v => exact ih v (h v) t
    | none => simp only [PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
theorem bind_le {p : PMF β} {f f' : β → PMF Prop} {ε : ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε) : p.bind f True ≤ p.bind f' True + ε := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _).trans_eq ?_
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem pin_turned (pk : Party G → Bytes) (P : Dig → Mixeds G Prop) :
    Prog.via turning (.ask (.inr (.inl (.inl (T.cohortIn pk)))) fun c => (P c).via (onRight T pk (List.ofFn c)) : Wides G Prop) =
      pinTurned T pk >>= fun c => (P c).via (reading T (pk, c)) :=
  congrArg (Prog.ask (R := Turned.Ans G) (.inl (.inl (.inl (T.cohortIn pk))))) (funext fun _ => Common.via_via ..)
theorem reach_le (h : Swaps) (hG : G.Ok) {win : Goal (layered (T.wire (G := G))) α} (sw : Seemly win) (A) :
    reach T K win A ≤ RealKem.reach K T.wire win ((relay T K G α).run A) + 1 / 2 ^ 1900 := by
  refine (reach_left sw A).trans (le_trans ?_ (add_le_add (right_le sw A) le_rfl))
  rw [chance_par, chance_par, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 ^ 1900 by positivity), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (bind_le fun u => bind_le fun hedge => bind_le fun x => ?_)
  by_cases a : (T.setting (RealKem.publicKeys K x)).Apart
  · refine (h G T _ hG a _).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [← lazy_turning]
    exact congrArg (fun p => lazy (turnedLaw G) p (fun _ => none) True) (pin_turned _ _)
  · refine le_trans (le_of_eq (lazy_none _ ?_ _)) zero_le
    refine fun c => leaves_via (idle_mixed sw A c a ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun i r x y n m => ?_⟩) _
    simp [begun] at m
theorem toProcess_of (h : Swaps) : ToProcess := fun _ _ _ hG =>
  ⟨reach_le h hG seemly_forged, reach_le h hG seemly_here, reach_le h hG seemly_exposed⟩
end MoulinMajority.Sealed.OnBytes.Keys.Making
