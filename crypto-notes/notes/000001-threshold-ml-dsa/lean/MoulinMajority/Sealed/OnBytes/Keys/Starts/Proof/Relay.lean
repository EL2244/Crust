import MoulinMajority.Sealed.OnBytes.Keys.Starts.Proof.Kem
import MoulinMajority.Sealed.OnBytes.Keys.Main
/-! # The step from bytes to the process, for goals that count identifiers -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.Keys.Starts
open RealKem (rootTerm' addedTerm' kemTerm exposed)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem}
/-- The goal calls H and ExpandA alone, reads no input of the network, and needs a stored share. -/
structure Blind (K : MoulinMajority.Kem) {W : Wire G} (win : Goal (layered W) α) : Prop where
  calls : ∀ a c, ∃ p : X Prop, win a c = p.via fun z => .ask (.inl (.inl z)) .ret
  same : ∀ a (c : Config (RealKem.real K W)), Fed (RealKem.plain c).log → win a (RealKem.plain (blank c)) = win a (RealKem.plain c)
  dead : ∀ a (c : Config (layered W)), (∀ key, ¬ Stored c.log key) → (∀ i, (c.state i).2.records = []) → Leaves (¬ ·) (win a c)
theorem Seemly.few {W : Wire G} {win : Goal (layered W) α} (h : Seemly win) (n U) : Blind K (few n U win) := by
  refine ⟨fun a c => let ⟨p, e⟩ := h.calls a c; ⟨(· ∧ Scarce n U c.log) <$> p, by rw [Hop.via_map, ← e]; rfl⟩, fun a c f => ?_,
    fun a c s r => Rule.leaves_bind (h.dead a c s r) fun _ u v => u v.1⟩
  have e (P) : Starts.marked P (RealKem.plain (blank c)).log = Starts.marked P (RealKem.plain c).log := by
    simp only [Starts.marked, RealKem.plain, blank, List.filterMap_map]
    refine congrArg (fun f => (List.filterMap f _).toFinset) (funext fun e => ?_)
    cases e <;> rfl
  simp only [Starts.few, Scarce, e, h.same a _ _ (blank_like c f) rfl]
variable {win : Goal (layered (T.wire (G := G))) α}
theorem left_blind (s : Blind K win) (A) : reach T K win A ≤ (parGame T K win (Octet.law G) (pinLeft T) fun w => onLeft T w.1 (List.ofFn w.2)).chance A := by
  have := countable_octet (G := G)
  have l : reach T K win A = (Game.on (Octet.law G) (begun (onBytes T K G) G.corrupt <$> (onBytes T K G).setup)
      (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer fun a g => (fun b => decide b) <$>
        ((· ∨ RealKem.Twice K T.wire (asRead g)) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) []))).chance A := by
    rw [reach, Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]
  rw [l]
  refine on_le _ (fun g c t => t.1 = c ∧ (∀ i, (c.state i).2.pk = t.2.1) ∧ t.2.2 = g (.inl (.inr (.inl (T.cohortIn t.2.1))))) (fun g F F' h => ?_)
    (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · show avg (fixed g (drawn T K fun y => pure (begun (onBytes T K G) G.corrupt y))) F ≤ _
    simp only [drawn, Sessions.mean_draw]
    exact avg_le_avg fun _ _ => avg_le_avg fun _ _ => avg_le_avg fun _ _ => (avg_pure ..).trans_le ((h _ _ (_, _, _) ⟨rfl, fun _ => rfl, rfl⟩).trans_eq (avg_pure ..).symm)
  · obtain ⟨_, w⟩ := t
    obtain ⟨rfl, e₁, e₂⟩ := e
    rw [answer_left g w _ e₁ e₂, parHost, Sessions.mean_map]
    exact avg_le_avg fun y m => h _ _ (_, _) ⟨rfl, leaves_at (leaves_via (leaves_answering w x _ e₁) _) y m, e₂⟩
  · obtain ⟨_, w⟩ := t
    obtain ⟨rfl, -⟩ := e
    obtain ⟨p, u⟩ := s.calls a (RealKem.plain (asRead _))
    refine le_of_eq (congrArg (fun q => fixed g ((fun b => decide b) <$> q) true) ?_)
    rw [ending, Hop.via_map, right_via, u, Common.via_via, Common.via_via]; rfl
theorem idle_blind (s : Blind K win) (A) {y : Dealt T K G} (c) (n : ¬ (T.setting y.2.2).Apart) (h : Idle (begun (onBytes T K G) G.corrupt y).2) :
    Leaves (¬ ·) (mixed T K win A y c) := by
  refine Rule.leaves_bind (Hop.leaves_serve (Inv := Idle) _ (fun x g h => ?_) _ _ h) fun r v => ?_
  · cases x with
    | oracle z => exact fun _ => h
    | corrupt i => exact h
    | ideal b j => exact h
    | step i run x =>
      rw [answering]; split_ifs
      swap; · exact h
      refine fun _ => Rule.leaves_bind (leaves_via (idle_order n _ x) _) fun o u => Rule.leaves_bind (leaves_via (idle_acting i (g.state i) (h.1 i).1 u) _) fun y v =>
        ⟨fun j => ?_, fun j r x' y' n' m => ?_⟩
      · by_cases q : j = i
        · subst q; simp only [stepped, update_self]; exact ⟨v.2.1, v.2.2.1.trans (h.1 j).2.1, v.2.2.2 ▸ (h.1 j).2.2⟩
        · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h.1 j
      · rcases List.mem_cons.1 m with m | m
        · cases m; exact v.1
        · exact h.2 _ _ _ _ _ m
  · refine Rule.leaves_bind (leaves_via (s.dead r.1 _ ?a fun i => (v.1 i).2.1) _) fun b u w => w.elim u ?b
    case a =>
      rintro key ⟨i, run, x, y, n, m, e⟩
      obtain ⟨z, m, q⟩ := List.mem_map.1 (mem_plain.1 m)
      cases z <;> cases q
      cases (v.2 _ _ _ _ _ m).symm.trans e
    case b =>
      rintro ⟨i, -, x, m, -⟩
      rw [show ((asRead r.2).state i).2.made = [] from (v.1 i).2.2] at m; cases m
theorem right_blind (sw : Blind K win) (A) :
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
    rw [ending, Hop.via_map, reading_right, e₁, sw.same a c' e₂, second, second, Hop.via_map, Hop.via_map]
    exact le_rfl
theorem reach_blind (h : Swaps) (hG : G.Ok) (sw : Blind K win) (A) :
    reach T K win A ≤ RealKem.reach K T.wire win ((relay T K G α).run A) + 1 / 2 ^ 1900 := by
  refine (left_blind sw A).trans (le_trans ?_ (add_le_add (right_blind sw A) le_rfl))
  rw [chance_par, chance_par, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 ^ 1900 by positivity), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (bind_le fun u => bind_le fun hedge => bind_le fun x => ?_)
  by_cases a : (T.setting (RealKem.publicKeys K x)).Apart
  · refine (h G T _ hG a _).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [← lazy_turning]
    exact congrArg (fun p => lazy (turnedLaw G) p (fun _ => none) True) (pin_turned _ _)
  · refine le_trans (le_of_eq (lazy_none _ ?_ _)) zero_le
    refine fun c => leaves_via (idle_blind sw A c a ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun i r x y n m => ?_⟩) _
    simp [begun] at m
variable {n₁ U : ℕ}
theorem forgery_few {n M S A} (s : RealKem.Sized K) (f : Suffices G n₁ U (n + 4 * M) (M + G.n)) (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (p : Paced A M S) :
    let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
    reach T K (few n₁ U forgedHere) A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
      (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K T.wire (few n₁ U forgedHere) m S B + 1 / 2 ^ 1900 := by
  intro _ _ _
  have k := (relays G T K _).2.2 n M S A p
  exact (reach_blind swaps f.1.1 (seemly_here.few _ _) A).trans (add_le_add (RealKem.forgery_few s f (k.2.2 a) k.2.1) le_rfl)
theorem secret_few {n M S A} (pre) (s : RealKem.Sized K) (f : Suffices G n₁ U (n + 4 * M) (M + G.n)) (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (p : Paced A M S) :
    let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
    reach T K (few n₁ U (exposed T.wire)) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + fixedPoint c (moves m)) +
      addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K T.wire (few n₁ U (exposed T.wire)) m S B + 1 / 2 ^ 1900 := by
  intro _ _ _
  have k := (relays G T K _).2.2 n M S A p
  exact (reach_blind swaps f.1.1 (seemly_exposed.few _ _) A).trans (add_le_add (RealKem.secret_few pre s f (k.2.2 a) k.2.1) le_rfl)
theorem forgery_few_by {n d h M S} {A : Threshold.Adversary (onBytes T K G) Claim} (s : RealKem.Sized K) (f : Suffices G n₁ U (2 * (n + d + h) + 4 * M) (M + G.n))
    (hv : (Gains.quantum n d h).Bounds Threshold.Move.isOracle A) (hb : (Gains.quantum n d h).Back Threshold.Move.isOracle A) (p : Paced A M S) :
    let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
    Near (reach T K (few n₁ U forgedHere) A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
      v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
      (addedTerm' v G c m + kemTerm K T.wire (few n₁ U forgedHere) m S B + 1 / 2 ^ 1900) := by
  intro m N v c B
  have g := relay_gains relays hv hb p
  refine near_add (reach_blind swaps f.1.1 (seemly_here.few _ _) A) (RealKem.forgery_few_under s f g.1 g.2 ((relays G T K _).2.2 0 M S A p).2.1) ?_ (root_nonneg ..) (by positivity)
  exact add_nonneg (add_nonneg (add_nonneg (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg ..)) (collide_nonneg ..))
    (by unfold checkError; positivity)) (add_nonneg (added_nonneg ..) (kem_nonneg ..))
theorem secret_few_by {n d h M S} {A : Threshold.Adversary (onBytes T K G) (Guess G)} (pre) (s : RealKem.Sized K) (f : Suffices G n₁ U (2 * (n + d + h) + 4 * M) (M + G.n))
    (hv : (Gains.quantum n d h).Bounds Threshold.Move.isOracle A) (hb : (Gains.quantum n d h).Back Threshold.Move.isOracle A) (p : Paced A M S) :
    let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
    Near (reach T K (few n₁ U (exposed T.wire)) A) (loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
      (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K T.wire (few n₁ U (exposed T.wire)) m S B + 1 / 2 ^ 1900) := by
  intro m N v c B
  have g := relay_gains relays hv hb p
  refine near_add (reach_blind swaps f.1.1 (seemly_exposed.few _ _) A) (RealKem.secret_few_under pre s f g.1 g.2 ((relays G T K _).2.2 0 M S A p).2.1) ?_ (root_nonneg ..) (by positivity)
  exact add_nonneg (loss_nonneg fun _ => add_nonneg (add_nonneg (nma_nonneg _) (by positivity)) (search_nonneg ..)) (add_nonneg (added_nonneg ..) (kem_nonneg ..))
end MoulinMajority.Sealed.OnBytes.Keys.Making
