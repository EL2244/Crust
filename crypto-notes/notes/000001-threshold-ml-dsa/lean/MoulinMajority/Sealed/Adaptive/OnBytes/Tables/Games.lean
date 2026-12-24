import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.GamesLeft
/-! # The same program under the relay -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

variable {N : Setting G V}
/-- The private tables of the relay first, and then the oracles of the process. -/
abbrev Turned (G : Setup) := (Fun ⊕ Point G) ⊕ Oracle G
abbrev Turned.Ans (G : Setup) : Turned G → Type := Two (Two Fun.Ans Point.Ans) (Oracle.Ans G)
def unturn : (z : Broad G) → Turned.Ans G z.swap → Broad.Ans G z | .inl _, y => y | .inr _, y => y
def turning (z : Broad G) : Prog (Turned G) (Turned.Ans G) (Broad.Ans G z) := unturn z <$> call z.swap
theorem lazy_turning (p : Broads G α) : lazy (laws (laws Fun.law Point.law) (Oracle.law G)) (p.via turning) (fun _ => none) =
    lazy (Broad.law G) p fun _ => none :=
  tools.tables.1 _ _ _ _ _ _ _ Sum.swap unturn p Sum.swap_leftInverse.injective fun z => by cases z <;> exact PMF.map_id _
theorem serve_moves (p : Broads G α) (c : Config (layered N.form)) :
    (p.via (asMove N)).serve (Hop.under (Two Fun.Ans Point.Ans) (model N.form).answer) c = (·, c) <$> p.via turning := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with z | z
    · exact congrArg (Prog.ask (Sum.inr z)) (funext ih)
    · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
abbrev Moved (N : Setting G V) := Prog (Threshold.Move (layered N.form) ⊕ Fun ⊕ Point G) (Two Threshold.Move.Reply (Two Fun.Ans Point.Ans))
theorem serve_then (p : Broads G α) (f : α → Moved N β) (c : Config (layered N.form)) :
    (p.via (asMove N) >>= f).serve (Hop.under (Two Fun.Ans Point.Ans) (model N.form).answer) c =
      p.via turning >>= fun a => (f a).serve (Hop.under (Two Fun.Ans Point.Ans) (model N.form).answer) c := by
  rw [Common.serve_seq, serve_moves, bind_map_left]
theorem host_oracle (z s) (c : Config (layered N.form)) : Law.nest (relay N α).host (Hop.under (Two Fun.Ans Point.Ans) (model N.form).answer) (.oracle z) (s, c) =
    (back N z).via turning >>= fun y => pure (y, s, c) :=
  (congrArg (Functor.map _) (serve_then (back N z) (fun y => pure (y, s)) c)).trans (_root_.map_bind ..)
theorem host_step (i run x) (s : List KeyInfo) (c : Config (layered N.form)) :
    Law.nest (relay N α).host (Hop.under (Two Fun.Ans Point.Ans) (model N.form).answer) (.step i run x) (s, c) =
    ((ordered N s x).via (back N)).via turning >>= fun o => (fun r => (r.1, s, r.2)) <$> second ((model N.form).answer (.step i run o) c) := by
  have : (relay N α).host (.step i run x) s = ((ordered N s x).via (back N)).via (asMove N) >>= fun o =>
      (.ask (.inl (.step i run o)) fun y => .ret (y, s) : Moved N _) := by
    cases x with
    | inl => rfl
    | inr b => simp only [ordered, Sum.elim_inr, Hop.via_map]; rfl
  refine (congrArg (fun p => Functor.map _ (Prog.serve _ p c)) this).trans ((congrArg (Functor.map _) (serve_then ..)).trans ((_root_.map_bind ..).trans ?_))
  exact congrArg _ (funext fun o => _root_.map_bind ..)
/-- How both kinds of calls are read. -/
def reading (N : Setting G V) (z : Mixed G) : Prog (Turned G) (Turned.Ans G) (Mixed.Ans G z) := (onRight N z).via turning
theorem reading_right (p : Prog (Oracle G) (Oracle.Ans G) α) : (toRight p).via (reading N) = second p := by
  rw [right_via]; rfl
theorem reading_left (p : Octets G α) : (toLeft p).via (reading N) = (p.via (back N)).via turning := by
  rw [left_via, Common.via_via]; rfl
theorem leaves_via {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {P : α → Prop} {p : Prog Z W α} (h : Leaves P p) (r : (z : Z) → Prog Z' W' (W z)) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact Rule.leaves_bind (Rule.leaves_true _) fun y _ => ih y (h y)
theorem leaves_at {Z : Type} {W : Z → Type} {P : α → Prop} {p : Prog Z W α} (h : Leaves P p) {g} : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun b m => let ⟨c, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih c (h c) b m
  | ask z k ih => exact ih _ (h _)
/-- The order keeps a command, and no order hands over an input that is read. -/
def Follows (x : Command (types G V) ⊕ Bid) (o : Command (types G V) ⊕ Order G V) : Prop :=
  o.map id (fun _ => (.copy 0 0 : Order G V)) = x.map id (fun _ => .copy 0 0) ∧ ∀ p y, o ≠ .inr (.give p y)
theorem leaves_ordered (pub x) : Leaves (Follows x) (ordered N pub x) := by
  rcases x with c | b
  · exact ⟨rfl, nofun⟩
  refine Rule.leaves_bind (P := fun o => ∀ p y, o ≠ .give p y) ?_ fun o h => ⟨rfl, fun p y e => h p y (Sum.inr.inj e)⟩
  cases b with
  | copy => exact nofun
  | feed => exact nofun
  | «open» p task period seed =>
    simp only [Setting.order]
    split
    · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
      show ∀ p y, _ ≠ _
      split_ifs <;> exact nofun
    · exact nofun
/-- A step keeps the store. -/
def Joined (c : Config (onBytes N)) (t : List KeyInfo × Config (layered N.form)) : Prop :=
  asRead c = blank t.2 ∧ Fed t.2.log ∧ ∀ i, (c.state i).1.1.map (·.2.1) = t.1
theorem countable_turned : ∀ z, Countable (Turned.Ans G z) := fun z => by
  have point : ∀ x : Point G, Countable x.Ans := fun x => by
    cases x with
    | keyed _ u => cases u <;> infer_instance
    | _ => infer_instance
  rcases z with (f | x) | z | x
  · cases f <;> infer_instance
  · exact point x
  · cases z <;> infer_instance
  · exact point x
theorem setup_leaves (D : Form G V) : Leaves (fun r => ∀ i, (r.2.1 i).1.1.map (·.2.1) = r.1.1) (layered D).setup :=
  Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ i => by
    dsimp only; split_ifs <;> simp only [mine, List.map_map]
    · rfl
    exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
theorem pure_mono {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p → q) : PMF.pure (decide p) true ≤ PMF.pure (decide q) true := by
  by_cases v : p
  · rw [decide_eq_true v, decide_eq_true (h v)]
  · rw [decide_eq_false v]; simp
theorem right_le (win : Goal (layered N.form) α) (same : ∀ a c, win a (blank c) = win a c) (A) :
    (lazy (Broad.law G) ((mixed N Budget win A).via (onRight N)) (fun _ => none) True).toReal ≤
      chance N.form (fun a g => do pure ((← win a g) ∧ Budget g.log ∧ Fed g.log)) ((relay N α).run A) := by
  have := countable_turned (G := G)
  have l : (lazy (Broad.law G) ((mixed N Budget win A).via (onRight N)) (fun _ => none) True).toReal =
      (Game.on (laws (laws Fun.law Point.law) (Oracle.law G)) (begun (onBytes N) id <$> second (layered N.form).setup)
        (fun x s => (answering N x s).via (reading N)) fun a s => (fun b => decide b) <$> (ending' N Budget win a s).via (reading N)).chance A := by
    rw [chance_on, ← lazy_turning, ← lazy_decide, Common.via_via, mixed, via_play]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) ?_
    rw [Hop.via_map]
    erw [reading_right]
    simp only [Hop.play, _root_.map_bind]; rfl
  have r : chance N.form (fun a g => do pure ((← win a g) ∧ Budget g.log ∧ Fed g.log)) ((relay N α).run A) =
      (Game.on (Oracle.law G) (begun (layered N.form) id <$> (layered N.form).setup) (model N.form).answer
        fun a g => (fun b => decide b) <$> (do pure ((← win a g) ∧ Budget g.log ∧ Fed g.log))).chance ((relay N α).run A) := by
    rw [chance, Env.Pr, Env.law_random, chance_on, ← lazy_decide]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) ?_
    rw [Hop.play, bind_map_left]
    simp only [begun, id, _root_.map_bind]
  rw [l, r, comp_on]
  refine on_le _ (fun _ => Joined) (fun g F F' h => ?_) (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · refine le_of_eq_of_le (MoulinMajority.Sessions.mean_map ..) (le_of_le_of_eq ?_ ((MoulinMajority.Sessions.mean_bind ..).trans
      ((congrArg (fun p => avg (fixed g p) _) (Hop.via_map ..)).trans (MoulinMajority.Sessions.mean_map ..))).symm)
    refine avg_le_avg fun y m => (h (begun (onBytes N) id y).1 (begun (onBytes N) id y).2 (y.1.1, (begun (layered N.form) id y).2)
      ⟨?_, fun i run p x y notes u => ?_, leaves_at (leaves_via (setup_leaves _) _) y m⟩).trans_eq (avg_pure ..).symm
    · simp only [asRead, blank, begun, List.map_map]; rfl
    · simp [begun] at u
  · obtain ⟨s, c'⟩ := t
    obtain ⟨e₁, e₂, e₃⟩ := e
    have st : c.state = c'.state := congrArg Config.state e₁
    have sh : c.shared = c'.shared := congrArg Config.shared e₁
    have ev : c.log.events.map _ = c'.log.events.map blankEvent := congrArg (·.log.events) e₁
    have pb : c.log.pub = c'.log.pub := congrArg (·.log.pub) e₁
    cases x with
    | oracle z =>
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (host_oracle z s c')).trans (MoulinMajority.Sessions.mean_bind ..)).symm
      refine le_of_eq_of_le (MoulinMajority.Sessions.mean_bind g ((back N z).via turning) _ F) ?_
      exact avg_le_avg fun y _ => (avg_pure ..).trans_le ((h _ _ _ ⟨e₁, e₂, e₃⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      show avg (PMF.pure _) F ≤ avg (fixed g (_ <$> (second ((model N.form).answer (.corrupt i) c') >>= _))) F'
      have bad : c.log.Corrupt i ↔ c'.log.Corrupt i := by rw [← asRead_bad, e₁, (blank_equal c').bad]
      rw [Model.answer]
      by_cases u : c.log.Corrupt i
      · rw [if_neg (not_not.2 u), if_neg fun v => v.2 (bad.1 u)]
        exact (avg_pure ..).trans_le ((h _ _ _ ⟨e₁, e₂, e₃⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos u, if_pos ⟨trivial, fun v => u (bad.2 v)⟩]
      refine (avg_pure ..).trans_le ((h _ { c with log := c.log.add (.corrupt i) } (s, { c' with log := c'.log.add (.corrupt i) }) ⟨?_, fun j k p z w notes v => ?_, e₃⟩).trans_eq ?_)
      · simp only [asRead, blank, Log.add, List.map_cons, blankEvent, ev, pb, st, sh]
      · exact e₂ _ _ _ _ _ _ ((List.mem_cons.1 v).resolve_left nofun)
      · rw [st]; exact (avg_pure ..).symm
    | ideal _ x => exact x.elim
    | step i run x =>
      have bad : c.log.Corrupt i ↔ c'.log.Corrupt i := by rw [← asRead_bad, e₁, (blank_equal c').bad]
      have started (t) : c.log.Started i run t ↔ c'.log.Started i run t := by rw [← asRead_started, e₁, (blank_equal c').started]
      have left {o} (f : Follows x o) : o.isLeft = x.isLeft := by
        have := congrArg Sum.isLeft f.1; simpa only [Sum.isLeft_map] using this
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (host_step i run x s c')).trans (MoulinMajority.Sessions.mean_bind ..)).symm
      rw [answering]
      have lv := leaves_at (g := g) (leaves_via (leaves_via (leaves_ordered (N := N) s x) (back N)) turning)
      by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
      swap
      · rw [if_neg u]
        refine (avg_pure ..).trans_le ((avg_const _ _).symm.trans_le (avg_le_avg fun o m => ?_))
        rw [Model.answer, if_neg fun v => u ⟨fun b => v.1 (bad.1 b), fun l t b => v.2.2 (left (lv o m) ▸ l) t ((started t).1 b)⟩]
        exact (h _ _ _ ⟨e₁, e₂, e₃⟩).trans_eq (avg_pure ..).symm
      rw [if_pos u]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      show avg (fixed g (Prog.via _ (_ >>= _))) F ≤ _
      rw [Hop.via_bind, reading_left, e₃, MoulinMajority.Sessions.mean_bind]
      refine avg_le_avg fun o m => ?_
      rw [Model.answer, if_pos ⟨fun b => u.1 (bad.2 b), trivial, fun l t b => u.2 (left (lv o m) ▸ l) t ((started t).2 b)⟩, Hop.via_map, reading_right,
        MoulinMajority.Sessions.mean_map, MoulinMajority.Sessions.mean_map]
      refine le_of_le_of_eq ?_ ((avg_bind ..).trans (avg_pure ..)).symm
      show _ ≤ avg (fixed g (second (Prog.serve _ (onOracles _) _ >>= _))) _
      rw [serve_link, bind_map_left, bind_map_left, second, second, Hop.via_bind, MoulinMajority.Sessions.mean_bind, acting, st]
      refine avg_le_avg fun y _ => (h _ _ (s, stepped c' i run o (y.1, []) ((c'.state i).1, y.2) c'.shared) ⟨?_, fun j k p z w notes v => ?_, fun j => ?_⟩).trans_eq
        (avg_pure (some (y.1, []), stepped c' i run o (y.1, []) ((c'.state i).1, y.2) c'.shared) fun a => F' (a.1, s, a.2)).symm
      · simp only [asRead, blank, stepped, Log.add, List.map_cons, blankEvent, (lv o m).1, ev, pb, st, sh]
      · rcases List.mem_cons.1 v with v | v
        · cases v; exact (lv _ m).2 _ _ rfl
        · exact e₂ _ _ _ _ _ _ v
      · by_cases q : j = i
        · subst q; simp only [stepped, update_self]; exact st ▸ e₃ j
        · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact e₃ j
  · obtain ⟨s, c'⟩ := t
    obtain ⟨e₁, e₂, -⟩ := e
    show _ ≤ fixed g (second _) true
    rw [ending', Hop.via_bind, reading_right, e₁, same, second, second, Hop.via_map, Hop.via_bind, _root_.map_bind, _root_.map_bind, fixed_bind, fixed_bind,
      bind_true, bind_true]
    refine avg_le_avg fun b _ => ?_
    exact pure_mono fun v => ⟨v.1, blank_budget v.2, e₂⟩
theorem reach_le (h : Swaps) (hG : G.Fit) (hN : N.Apart) (win : Goal (layered N.form) α) (same : ∀ a c, win a (blank c) = win a c) (A) :
    reachIf N Budget win A ≤ chance N.form (fun a g => do pure ((← win a g) ∧ Budget g.log ∧ Fed g.log)) ((relay N α).run A) + 1 / 2 ^ 2000 := by
  rw [reach_left]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (h G V N hG hN _)).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
  exact add_le_add (right_le win same A) le_rfl
theorem toProcess_of (h : Swaps) : ToProcess := fun _ _ _ hG hN =>
  ⟨fun A => reach_le h hG hN _ blank_forges A, fun A => reach_le h hG hN _ blank_found A⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
