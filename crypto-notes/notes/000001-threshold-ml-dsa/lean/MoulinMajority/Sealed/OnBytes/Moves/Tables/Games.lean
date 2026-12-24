import MoulinMajority.Sealed.OnBytes.Moves.Tables.Draws
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Order
/-! # The same program under the relay -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem} {w : Pinned G}
/-- The private tables of the relay first, and then the oracles of the process. -/
abbrev Turned (G : Setup) := Own G ⊕ Oracle G
abbrev Turned.Ans (G : Setup) : Turned G → Type := Two (Own.Ans G) (Oracle.Ans G)
abbrev Turneds (G : Setup) := Prog (Turned G) (Turned.Ans G)
def unturn : (z : Broad G) → Turned.Ans G z.swap → Broad.Ans G z | .inl _, y => y | .inr _, y => y
def turning (z : Broad G) : Turneds G (Broad.Ans G z) := unturn z <$> call z.swap
abbrev turnedLaw (G : Setup) : (z : Turned G) → PMF (Turned.Ans G z) :=
  laws (laws (laws Fun.law (laws Spot.law More.law)) fun _ => unif _) (Oracle.law G)
theorem lazy_turning (p : Broads G α) : lazy (turnedLaw G) (p.via turning) (fun _ => none) = lazy (Broad.law G) p fun _ => none :=
  tools.tables.1 _ _ _ _ _ _ _ Sum.swap unturn p Sum.swap_leftInverse.injective fun z => by cases z <;> exact PMF.map_id _
abbrev realModel (K : MoulinMajority.Kem) (G : Setup) : Model (RealKem.real K (wire G)) := Model.static fun c => c.T - 1
abbrev beneath (K : MoulinMajority.Kem) (G : Setup) := Hop.under (Own.Ans G) (realModel K G).answer
theorem serve_moves (p : Broads G α) (c) : (p.via (asMove K)).serve (beneath K G) c = (·, c) <$> p.via turning := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with z | z
    · exact congrArg (Prog.ask (Sum.inr z)) (funext ih)
    · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem serve_then (p : Broads G α) (f : α → Relayed K G β) (c) :
    (p.via (asMove K) >>= f).serve (beneath K G) c = p.via turning >>= fun a => (f a).serve (beneath K G) c := by
  rw [Common.serve_seq, serve_moves, bind_map_left]
abbrev Known (G : Setup) := (Party G → Bytes) × (ℕ → Bytes) × (Party G → List (Bytes × KeyInfo))
theorem host_oracle (z) (s : Known G) (c) : Law.nest (relay T K G α).host (beneath K G) (.oracle z) (s, c) =
    (back T s.1 s.2.1 z).via turning >>= fun y => pure (y, s, c) :=
  (congrArg (Functor.map _) (serve_then (back T s.1 s.2.1 z) (fun y => pure (y, s)) c)).trans (_root_.map_bind ..)
/-- The relay after an answer of machine i. -/
def noted (s : Known G) (i : Party G) (y : Option (Said G × List (Note (types G Unit)))) : Known G :=
  (s.1, s.2.1, update s.2.2 i (s.2.2 i ++ (y.bind fun z => z.1.stored.map (z.1.name, ·)).toList))
theorem host_step (i run x) (l : Party G → List (Bytes × KeyInfo)) (c) :
    Law.nest (relay T K G α).host (beneath K G) (.step i run x) ((w.1, w.cx, l), c) =
    ((ordered w i (l i) x).via (back T w.1 w.cx)).via turning >>= fun o =>
      (fun r => (r.1, noted (w.1, w.cx, l) i r.1, r.2)) <$> second ((realModel K G).answer (.step i run o) c) := by
  have : (relay T K G α).host (.step i run x) (w.1, w.cx, l) = ((ordered w i (l i) x).via (back T w.1 w.cx)).via (asMove K) >>= fun o =>
      (.ask (.inl (.step i run o)) fun y => .ret (y, noted (w.1, w.cx, l) i y) : Relayed K G _) := by
    cases x with
    | inl => rfl
    | inr b => simp only [ordered, Sum.elim_inr, Hop.via_map]; rfl
  refine (congrArg (fun p => Functor.map _ (Prog.serve _ p c)) this).trans ((congrArg (Functor.map _) (serve_then ..)).trans ((_root_.map_bind ..).trans ?_))
  exact congrArg _ (funext fun o => _root_.map_bind ..)

/-! ## The points for the hashes of the committees stand -/
variable (w) in
def pinned : (z : Turned G) → Turneds G (Turned.Ans G z) | .inl c => .ask (.inl c) .ret | .inr z => (pinRight w (.inl z)).via turning
abbrev cohortCell (ρ : ℕ) : Oracle G := .inl (.inr (.hash (cohort (G := G) ρ).raw))
theorem cohort_raw {ρ ρ' : ℕ} (e : (cohort (G := G) ρ).raw = (cohort (G := G) ρ').raw) : ρ = ρ' := by
  have := congrArg List.length (List.cons.inj (Raw.rid.inj e).1).1
  simpa using this
theorem pinned_cohort (ρ : Manned G) : pinned w (.inr (cohortCell ρ)) = pure (w.2 ρ) := by
  have h : ∃ ρ' : Manned G, (cohort (G := G) ρ').raw = (cohort (G := G) ρ).raw := ⟨ρ, rfl⟩
  rw [pinned, pinRight, dif_pos h, show h.choose = ρ from Subtype.ext (cohort_raw h.choose_spec)]; rfl
theorem at_inj : Injective fun ρ : Manned G => (.inr (cohortCell ρ) : Turned G) := fun _ _ e =>
  Subtype.ext (cohort_raw (Spot.hash.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj e)))))
theorem pinned_eq : pinAll (V := Turned.Ans G) (fun ρ : Manned G => .inr (cohortCell ρ)) (fun _ (y : Dig) => y) w.2 = pinned w := funext fun z => by
  by_cases h : ∃ ρ : Manned G, (.inr (cohortCell ρ) : Turned G) = z
  · obtain ⟨ρ, rfl⟩ := h
    exact (pinAll_in (V := Turned.Ans G) at_inj _ ρ).trans (pinned_cohort ρ).symm
  rw [pinAll_out _ h]
  rcases z with z | (z | x) | x
  · rfl
  · rfl
  · cases x
    case hash x => rw [pinned, pinRight, dif_neg fun u => h (u.elim fun ρ e => ⟨ρ, congrArg (fun x => Sum.inr (Sum.inl (Sum.inr (Spot.hash x)))) e⟩)]; rfl
    all_goals rfl
  · rfl
theorem pinned_first (pk : Party G → Bytes) (p : Turneds G β) : lazy (turnedLaw G) p (fun _ => none) =
    (unif (Manned G → Dig)).bind fun c => lazy (turnedLaw G) (p.via (pinned (pk, c))) fun _ => none := by
  refine (pin_class (V := Turned.Ans G) (e := fun ρ : Manned G => .inr (cohortCell ρ)) (m := fun _ (y : Dig) => y) _ at_inj (fun _ => PMF.map_id _) p).trans ?_
  refine congrArg₂ PMF.bind (unif_eq ..) (funext fun c => ?_)
  rw [pinned_eq (w := (pk, c))]
theorem pinned_turning (p : Broads G β) : (p.via (pinRight w)).via turning = (p.via turning).via (pinned w) := by
  rw [Common.via_via, Common.via_via]
  refine congrArg p.via (funext fun z => ?_)
  cases z with
  | inl z => exact (bind_pure (pinned w (.inr z))).symm
  | inr c => rfl
theorem pinned_second (p : Prog (Oracle G) (Oracle.Ans G) β) : (second p).via (pinned w) = p.via fun z => pinned w (.inr z) :=
  (Common.via_via ..).trans (congrArg p.via (funext fun z => bind_pure (pinned w (.inr z))))
variable (T w) in
/-- How calls on bytes are read. -/
def readTurned (z : Octet G) : Turneds G (Octet.Ans G z) := ((back T w.1 w.cx z).via turning).via (pinned w)
theorem reading_via (p : Octets G β) : p.via (readTurned T w) = ((p.via (back T w.1 w.cx)).via turning).via (pinned w) := by
  rw [Common.via_via (p := p), Common.via_via (p := p)]; rfl
/-- The order keeps a command, and no order hands over an input that is read. -/
def Follows (x : Command (types G Unit) ⊕ Bid) (o : Command (types G Unit) ⊕ Order G) : Prop :=
  o.map id (fun _ => (.copy 0 0 : Order G)) = x.map id (fun _ => .copy 0 0) ∧ ∀ p y, o ≠ .inr (.give p y)
theorem leaves_ordered (i l x) : Leaves (Follows x) (ordered w i l x) := by
  rcases x with c | b
  · exact ⟨rfl, nofun⟩
  refine Rule.leaves_bind (order_leaves i l b) fun o h => ⟨rfl, fun p y e => ?_⟩
  cases Sum.inr.inj e
  obtain ⟨_, _, u⟩ | ⟨_, _, u⟩ | ⟨_, _, _, _, _, _, _, _, -, u, -⟩ := h <;> cases u
variable (w) in
def Joined (c : Config (onBytes T K G)) (t : Known G × Config (RealKem.real K (wire G))) : Prop :=
  asRead c = blank t.2 ∧ Fed (RealKem.plain t.2).log ∧ t.1 = (w.1, w.cx, fun i => namesOf (c.state i).1.1.2) ∧ ∀ i, (c.state i).2 = []
theorem countable_turned : ∀ z, Countable (Turned.Ans G z) := fun z => by
  rcases z with ((f | x | x) | y) | (z | x) | x
  exacts [countable_octet (G := G) (.inr (.inl f)), countable_octet (.inr (.inr (.inl x))), countable_octet (.inr (.inr (.inr x))), inferInstance,
    countable_octet (G := G) (.inl z), countable_octet (.inr (.inr (.inl x))), countable_octet (.inr (.inr (.inr x)))]
theorem asRead_bad (c : Config (onBytes T K G)) (i) : (asRead c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem asRead_started (c : Config (onBytes T K G)) (i run t) : (asRead c).log.Started i run t ↔ c.log.Started i run t := by
  refine ⟨fun ⟨o, n, u⟩ => ?_, fun ⟨o, n, u⟩ => ⟨o, n, List.mem_map.2 ⟨_, u, rfl⟩⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q; exact ⟨_, _, m⟩
theorem serve_directory {n : ℕ} (f : Fin n → Party G) (c : Config (RealKem.real K (wire G))) :
    (each n fun j => (.ask (.inl (.ideal none (f j))) fun y => .ret (y.getD []) : Relayed K G Bytes)).serve (beneath K G) c = pure (fun j => c.shared (f j), c) := by
  induction n with
  | zero => exact congrArg (fun v => (pure (v, c) : Prog _ _ _)) (Subsingleton.elim ..)
  | succ n ih =>
    have one (j : Party G) : (.ask (.inl (.ideal none j)) fun y => .ret (y.getD []) : Relayed K G Bytes).serve (beneath K G) c = pure (c.shared j, c) := by
      show (second ((realModel K G).answer (.ideal none j) c) >>= _) = _
      rw [Model.answer, if_pos nofun]; rfl
    rw [each, Common.serve_seq, one, pure_bind, Common.serve_seq, ih, pure_bind]
    exact congrArg (fun v => (pure (v, c) : Prog _ _ _)) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
theorem cx_eq : (fun ρ => (G.members ρ).min.elim [] fun j => List.ofFn (w.2 ⟨_, mem_image_of_mem G.committee (mem_univ j)⟩)) = w.cx := funext fun ρ => by
  rw [Pinned.cx]
  cases e : (G.members ρ).min with
  | top => rw [dif_neg fun h => (manned_some ⟨ρ, h⟩).ne_empty (Finset.min_eq_top.1 e)]; rfl
  | coe j =>
    have m := Finset.mem_of_min e
    simp only [Setup.members, mem_filter, mem_univ, true_and] at m
    subst m
    rw [dif_pos (mem_image_of_mem _ (mem_univ j))]; rfl
theorem first_pinned (x) (c : Config (RealKem.real K (wire G))) : (((relay T K G α).first x).serve (beneath K G) c).via (pinned w) =
    pure (((x.1, fun i => (x.2 i).map (·, [])), c.shared, w.cx, fun _ => []), c) := by
  have one : ((each G.n fun j => below (cohortCell (G := G) (G.committee j))).via turning).via (pinned w) =
      pure fun j => w.2 ⟨_, mem_image_of_mem G.committee (mem_univ j)⟩ := by
    refine (congrArg (Prog.via _) (Common.via_each ..)).trans ((Common.via_each ..).trans (Eq.trans (congrArg (each G.n) (funext fun j => ?_)) (Common.each_pure _)))
    exact congrArg (Prog.bind · _) (pinned_cohort (w := w) ⟨_, mem_image_of_mem G.committee (mem_univ j)⟩)
  have two : (each G.n fun j => asMove K (.inl (cohortCell (G := G) (G.committee j)))) = (each G.n fun j => below (cohortCell (G := G) (G.committee j))).via (asMove K) :=
    (Common.via_each (asMove K) fun j : Party G => below (cohortCell (G := G) (G.committee j))).symm
  let out (pk : Party G → Bytes) (v : Party G → Dig) : Relayed K G (Start T K G × Known G) :=
    pure ((x.1, fun i => (x.2 i).map (·, [])), pk, fun ρ => (G.members ρ).min.elim [] fun j => List.ofFn (v j), fun _ => [])
  have three : ((relay T K G α).first x).serve (beneath K G) c =
      ((each G.n fun j => asMove K (.inl (cohortCell (G := G) (G.committee j)))) >>= out c.shared).serve (beneath K G) c :=
    (Common.serve_seq ..).trans (congrArg (· >>= _) (serve_directory (fun j => j) c))
  refine (congrArg (Prog.via _) (three.trans ((congrArg (fun p => Prog.serve (beneath K G) (p >>= out c.shared) c) two).trans (serve_then ..)))).trans
    ((Hop.via_bind ..).trans ((congrArg (· >>= _) one).trans ?_))
  rw [← cx_eq]; rfl

/-! ## One run -/
variable (T K) in
/-- The game of the process under the relay, after the set-up y. -/
def underRelay (win : Goal (layered (wire G)) α) (A : Threshold.Adversary (onBytes T K G) α)
    (y : (types G Unit).Pub × (Party G → (RealKem.real K (wire G)).State) × (Party G → Bytes)) : Turneds G Bool :=
  play ((fun r => (r.1.1, r.1.2, r.2)) <$> ((relay T K G α).first (begun (RealKem.real K (wire G)) G.corrupt y).1).serve (beneath K G) (begun (RealKem.real K (wire G)) G.corrupt y).2)
    (Law.nest (relay T K G α).host (beneath K G))
    (fun a s => second ((fun b => decide b) <$> ((· ∨ RealKem.Twice K (wire G) s.2) <$> win a (RealKem.plain s.2)))) A
theorem run_le {win : Goal (layered (wire G)) α} (sw : Seemly K win) (A) (s : Party G → (RealKem.real K (wire G)).State) (fresh : ∀ i, namesOf (s i).1.2 = []) :
    lazy (turnedLaw G) (parRun T K win w (readTurned T w) (fun z l => (·, l) <$> pinned w (.inr z)) A (([], ()), fun i => (s i, []), w.1)) (fun _ => none) True ≤
      lazy (turnedLaw G) ((underRelay T K win A (([], ()), s, w.1)).via (pinned w)) (fun _ => none) true := by
  have := countable_turned (G := G)
  rw [← lazy_decide, ← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), underRelay, via_play, ← chance_on, parRun, _root_.map_bind]
  refine le_of_eq_of_le (chance_on (turnedLaw G) (pure (begun (onBytes T K G) G.corrupt (([], ()), fun i => (s i, []), w.1)))
    (answering T K w (readTurned T w) fun z l => (·, l) <$> pinned w (.inr z)) (fun a c => (fun b => decide b) <$> ending T K w (readTurned T w) win a c) A).symm ?_
  refine on_le _ (fun _ => Joined w) (fun g F F' h => ?_) (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · rw [Hop.via_map, first_pinned]
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    refine le_of_le_of_eq (h _ _ ((w.1, w.cx, fun _ => []), (begun (RealKem.real K (wire G)) G.corrupt (([], ()), s, w.1)).2)
      ⟨?_, fun i run p x y notes u => ?_, ?_, fun _ => rfl⟩) (congrArg (fun z => F' ((([], ()), z), _)) (funext fun i => ?_))
    · simp only [asRead, blank, begun, List.map_map]; rfl
    · simp [begun, RealKem.plain] at u
    · exact Prod.ext rfl (Prod.ext rfl (funext fun i => (fresh i).symm))
    · simp only [begun]; split_ifs <;> rfl
  · obtain ⟨s, c'⟩ := t
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e
    dsimp only at e₁ e₂ e₃; subst e₃
    have st (i) : (c.state i).1 = c'.state i := congrFun (congrArg Config.state e₁) i
    have sh : c.shared = c'.shared := congrArg Config.shared e₁
    have bad (i) : c.log.Corrupt i ↔ c'.log.Corrupt i := by rw [← asRead_bad, e₁, blank_bad]
    cases x with
    | oracle z =>
      refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g (Prog.via _ p)) F') (host_oracle z _ c')).symm
      rw [Hop.via_bind, Sessions.mean_bind, answering, Sessions.mean_map]
      exact avg_le_avg fun y _ => (h _ _ (_, _) ⟨e₁, e₂, rfl, e₄⟩).trans_eq (avg_pure ..).symm
    | corrupt i =>
      show avg (PMF.pure _) _ ≤ avg (fixed g (Prog.via _ (_ <$> (second ((realModel K G).answer (.corrupt i) c') >>= _)))) F'
      rw [Model.answer, if_neg fun u => u.1]
      exact (avg_pure ..).trans_le ((h _ _ (_, _) ⟨e₁, e₂, rfl, e₄⟩).trans_eq (avg_pure ..).symm)
    | ideal b j =>
      show avg (PMF.pure _) _ ≤ avg (fixed g (Prog.via _ (_ <$> (second ((realModel K G).answer (.ideal b j) c') >>= _)))) F'
      rw [Model.answer]
      simp only [bad, sh]
      split_ifs <;> exact (avg_pure ..).trans_le ((h _ _ (_, _) ⟨e₁, e₂, rfl, e₄⟩).trans_eq (avg_pure ..).symm)
    | step i run x =>
      have started (t) : c.log.Started i run t ↔ c'.log.Started i run t := by rw [← asRead_started, e₁, blank_started]
      have left {o} (f : Follows x o) : o.isLeft = x.isLeft := by
        have := congrArg Sum.isLeft f.1; simpa only [Sum.isLeft_map] using this
      refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g (Prog.via _ p)) F') (host_step i run x _ c')).symm
      rw [Hop.via_bind, ← reading_via, Sessions.mean_bind, answering]
      have lv := leaves_at (g := g) (leaves_via (leaves_ordered (w := w) i (namesOf (c.state i).1.1.2) x) (readTurned T w))
      by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
      swap
      · rw [if_neg u]
        refine (avg_pure ..).trans_le ((avg_const _ _).symm.trans_le (avg_le_avg fun o m => ?_))
        rw [Model.answer, if_neg fun v => u ⟨fun b => v.1 ((bad i).1 b), fun l t b => v.2.2 (left (lv o m) ▸ l) t ((started t).1 b)⟩]
        refine (h _ _ (_, _) ⟨e₁, e₂, ?_, e₄⟩).trans_eq (avg_pure ..).symm
        simp [noted]
      rw [if_pos u, Sessions.mean_bind]
      refine avg_le_avg fun o m => ?_
      rw [Model.answer, if_pos ⟨fun b => u.1 ((bad i).2 b), trivial, fun l t b => u.2 (left (lv o m) ▸ l) t ((started t).2 b)⟩, Hop.via_map, pinned_second,
        Sessions.mean_map, Sessions.mean_map, Rule.serve_via, Sessions.mean_map]
      refine le_of_le_of_eq ?_ ((avg_bind ..).trans (avg_pure ..)).symm
      show _ ≤ avg (fixed g (Prog.via _ (Prog.serve _ (onOracles (_ <$> acting K (wire G) i (c'.state i) o)) _ >>= _))) _
      rw [serve_link, bind_map_left, bind_map_left, Hop.via_bind, Sessions.mean_bind, ← st i]
      refine avg_le_avg fun y my => (h _ _ (noted (w.1, w.cx, fun i => namesOf (c.state i).1.1.2) i (some (y.1.1, [])),
        stepped c' i run o (y.1.1, []) (((c.state i).1.1.1, y.1.2), y.2) c'.shared)
        ⟨?_, fun j k p z v notes u => ?_, ?_, fun j => ?_⟩).trans_eq (avg_pure (some (y.1.1, []), stepped c' i run o (y.1.1, []) (((c.state i).1.1.1, y.1.2), y.2) c'.shared)
          fun a => F' (a.1, noted (w.1, w.cx, fun i => namesOf (c.state i).1.1.2) i a.1, a.2)).symm
      · have ev : c.log.events.map _ = c'.log.events.map blankEvent := congrArg (·.log.events) e₁
        have pb : c.log.pub = c'.log.pub := congrArg (·.log.pub) e₁
        simp only [asRead, blank, stepped, Log.add, List.map_cons, blankEvent, (lv o m).1, ev, pb, sh]
        congr 1
        funext j
        by_cases q : j = i
        · subst q; simp only [update_self]
        · rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q, st]
      · rcases List.mem_cons.1 (mem_plain.1 u) with v | v
        · cases v; exact (lv _ m).2 _ _ rfl
        · exact e₂ _ _ _ _ _ _ (mem_plain.2 v)
      · refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        by_cases q : j = i
        · subst q; simp only [noted, stepped, update_self]
          exact (leaves_at (leaves_via (acting_keeps j (c.state j).1 o) _) y my).2.symm
        · simp only [noted, stepped]; rw [update_of_ne q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]
      · by_cases q : j = i
        · subst q; simp only [stepped, update_self]; exact e₄ j
        · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact e₄ j
  · obtain ⟨s, c'⟩ := t
    obtain ⟨e₁, e₂, -, e₄⟩ := e
    obtain ⟨p, u⟩ := sw.calls a (RealKem.plain c')
    have tw : RealKem.Twice K (wire G) (blank c') = RealKem.Twice K (wire G) c' := rfl
    rw [pinned_second, ending, e₁, sw.blank a c' e₂, tw, u, Hop.via_map, Hop.via_map, Common.via_via (p := p), Common.via_via (p := p), Common.via_via (p := p), Functor.map_map, Functor.map_map,
      fixed_map, fixed_map, PMF.map, PMF.map, bind_true, bind_true]
    refine avg_le_avg fun b _ => pure_mono fun v => v.2.imp_right fun v => v.resolve_right ?_
    rintro ⟨i, -, x, m, -⟩
    rw [e₄] at m; cases m
theorem relayed : Relayed' := fun G T K α win A sw => by
  let start (u : Party G × Party G → Dig) (hedge x : Party G → Dig) (i : Party G) : (RealKem.real K (wire G)).State :=
    (((fun j => u (pairOf i j), hedge i), {}), { seed := x i, pk := RealKem.publicKeys K x })
  have r : RealKem.reach K (wire G) win ((relay T K G α).run A) =
      (Game.on (Oracle.law G) (begun (RealKem.real K (wire G)) G.corrupt <$> (RealKem.real K (wire G)).setup) (realModel K G).answer
        fun a g => (fun b => decide b) <$> ((· ∨ RealKem.Twice K (wire G) g) <$> win a (RealKem.plain g))).chance ((relay T K G α).run A) := by
    rw [RealKem.reach, Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]
  rw [r, comp_on, chance_on, chance_run, ← lazy_turning]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  show _ ≤ lazy (turnedLaw G) (.draw (unif (Party G × Party G → Dig)) fun u => .draw (unif (Party G → Dig)) fun hedge => .draw (unif (Party G → Dig)) fun x =>
    underRelay T K win A (([], ()), start u hedge x, RealKem.publicKeys K x)) (fun _ => none) true
  refine (PMF.bind_apply ..).trans_le (le_of_le_of_eq (avg_le_avg fun u _ => ?_) (PMF.bind_apply ..).symm)
  refine (PMF.bind_apply ..).trans_le (le_of_le_of_eq (avg_le_avg fun hedge _ => ?_) (PMF.bind_apply ..).symm)
  refine (PMF.bind_apply ..).trans_le (le_of_le_of_eq (avg_le_avg fun x _ => ?_) (PMF.bind_apply ..).symm)
  refine le_of_le_of_eq ?_ (congrArg (fun p : PMF Bool => p true) (pinned_first (RealKem.publicKeys K x) _)).symm
  refine (PMF.bind_apply ..).trans_le (le_of_le_of_eq (avg_le_avg fun c _ => ?_) (PMF.bind_apply ..).symm)
  refine le_of_eq_of_le (congrArg (fun p => lazy (turnedLaw G) p (fun _ => none) True) ((via_parRun ..).trans ?_))
    (run_le (w := (RealKem.publicKeys K x, c)) sw A (start u hedge x) fun _ => rfl)
  congr 1
  · exact funext fun z => pinned_turning _
  · exact funext fun z => funext fun l => Hop.via_map ..
end MoulinMajority.Sealed.OnBytes.Moves.Making
