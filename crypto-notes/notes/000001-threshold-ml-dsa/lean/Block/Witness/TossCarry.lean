import Block.Witness.Main
import Block.Proof.Tossed.Plain
import MoulinUnaided.Proof.First.Logs
/-! # Paths of the scheme with trusted coins, carried to the scheme with tossed coins -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot)
open MoulinUnaided.EngineWire
open Witness (caps Can)
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
variable [kit : Kit] {Q : Caps} {C : Finset ℕ} {α β : Type}

abbrev Net (Q : Caps) (C : Finset ℕ) := Prog (Move (tossed Q C)) Move.Reply
/-- The chance to meet a goal, as in `tossedForgery`. -/
def chance (win : Goal (tossed Q C) α) (A : Adversary (tossed Q C) α) : ℝ :=
  (wins (Tosses.host true) (.init _) (aside Oracle.law ((capped (tossed Q C) Q).game C win A))).toReal
/-- A move against the scheme with trusted coins, as the same move against the scheme with tossed coins. -/
def carry : (x : Move (scheme Q)) → Net Q C x.Reply
  | .oracle z => call (Move.oracle (S := tossed Q C) (.inr z))
  | .step i n x => Option.map (Prod.map (Sum.elim id fun _ => none) id) <$> call (Move.step (S := tossed Q C) i n (x.map id .inl))
  | .corrupt _ => pure none
  | .ideal c y => call (Move.ideal (S := tossed Q C) c (.inl y))
def isCoin : Move (scheme Q) → Bool | .ideal _ (.inl (.coin _)) => true | _ => false

/-! ## Steps as programs -/
section
variable {bad : ℕ → Prop} {i : ℕ} {L : Ledger}
  {f : (y : Oracle ⊕ (scheme Q).Ask) → Prog (Hashes C ⊕ (tossed Q C).Ask) (Two (Hashes.Ans C) (tossed Q C).Ans) (Two Oracle.Answer (scheme Q).Ans y)}
theorem plain_eq (f₁ : ∀ z, f (.inl z) = .ask (.inl (.inr z)) .ret) (f₂ : ∀ y, f (.inr y) = .ask (.inr (.inl y)) .ret)
    {p : Party α} (hp : Avoids odd p) (sh) : ((p.via (protocol Q).route).via f).serve ((tossed Q C).link bad i) (sh, L) =
      (fun r => (r.1, r.2, L)) <$> lift C ((p.via (protocol Q).route).serve ((scheme Q).link bad i) sh) := by
  induction p generalizing sh with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (hp b) sh)
  | ask y k ih =>
    have one (w : (scheme Q).Ask) (h : Even w) (k : (scheme Q).Ans w → Prog (Oracle ⊕ (scheme Q).Ask) (Two Oracle.Answer (scheme Q).Ans) α)
        (ih : ∀ r sh, ((k r).via f).serve ((tossed Q C).link bad i) (sh, L) =
          (fun r => (r.1, r.2, L)) <$> lift C ((k r).serve ((scheme Q).link bad i) sh)) :
        ((Prog.ask (.inr w) k).via f).serve ((tossed Q C).link bad i) (sh, L) =
          (fun r => (r.1, r.2, L)) <$> lift C ((Prog.ask (.inr w) k).serve ((scheme Q).link bad i) sh) := by
      rw [Prog.via, f₂]
      show (tossed Q C).ideal bad (some i) (.inl w) (sh, L) >>= (fun r => ((k r.1).via f).serve ((tossed Q C).link bad i) r.2) =
        _ <$> Prog.via _ ((scheme Q).ideal bad (some i) w sh >>= fun r => (k r.1).serve ((scheme Q).link bad i) r.2)
      rw [ideal_lift h, via_bind, _root_.map_bind, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    rcases y with (x | y) | y
    · show ((Prog.ask (.inl x) fun r => (k r).via (protocol Q).route).via f).serve _ _ = _
      rw [Prog.via, f₁]
      exact congrArg (Prog.ask (R := Hashes.Ans C) (.inr x)) (funext fun r => ih r (hp.2 r) sh)
    · exact one (.inl y) (by cases y <;> first | trivial | cases hp.1) _ fun r => ih r (hp.2 r)
    · exact one (.inr (.inl y)) trivial _ fun r => ih r (hp.2 r)
theorem step_plain (n) (x : Command τ ⊕ In) (s : Machine × (ℕ → Stage)) (sh) :
    ((tossed Q C).step i n (x.map id .inl) () s).serve ((tossed Q C).link bad i) (sh, L) =
      (fun r => (((.inl r.1.1.1, r.1.1.2), r.1.2, joins x r.1.1.2 s.2), r.2, L)) <$>
        lift C (((scheme Q).step i n x () s.1).serve ((scheme Q).link bad i) sh) := by
  have h := avoids_of_calls (step_even i n s.1 x)
  cases x
  all_goals
    refine (serve_map ..).trans ((congrArg (_ <$> ·) (plain_eq (fun _ => rfl) (fun _ => rfl) h sh)).trans ?_)
    rw [Functor.map_map]; try rfl
theorem ideal_plain {c y} (h : isCoin (.ideal c y) = false) (sh) : (tossed Q C).ideal bad c (.inl y) (sh, L) =
    (fun r => (r.1, r.2, L)) <$> lift C ((scheme Q).ideal bad c y sh) := by
  rcases y with (_ | _ | _ | _) | y | y <;> first | rfl | cases h
end

/-! ## The real toss beside a fixed table -/
variable (C) in
def real (g : Middle.Table) : (x : Hashes C) → Tosses.State (plan C) → PMF (Hashes.Ans C x × Tosses.State (plan C))
  | .inl x, z => Tosses.host true x z
  | .inr y, z => .pure (g y, z)
variable {g : Middle.Table} {z : Tosses.State (plan C)}
theorem real_lift (p : Prog Oracle Oracle.Answer α) : lawWith (real C g) (lift C p) z = (fixed g p).map (·, z) := by
  induction p with
  | ret a => symm; exact PMF.pure_map ..
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
theorem mem_aside {p : Prog (Hashes C) (Hashes.Ans C) α} {r} (m : r ∈ (lawWith (real C g) p z).support) (T) (hT : ∀ y v, T y = some v → v = g y) :
    ∃ T', ((r.1, T'), r.2) ∈ (lawWith (Tosses.host true) (p.serve (keeps Oracle.law) T) z).support := by
  induction p generalizing z T with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨T, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw d k ih =>
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨T', h⟩ := ih b m T hT
    exact ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, h⟩⟩
  | ask x k ih =>
    obtain ⟨y, hy, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rcases x with x | x
    · obtain ⟨T', h⟩ := ih y.1 m T hT
      exact ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, h⟩⟩
    · cases (PMF.mem_support_pure_iff ..).1 hy
      show ∃ T', _ ∈ (lawWith _ ((keeps Oracle.law (.inr x) T).bind _) z).support
      cases e : T x with
      | some v =>
        obtain rfl := hT x v e
        simp only [keeps, e]; exact ih _ m T hT
      | none =>
        obtain ⟨T', h⟩ := ih _ m (update T x (some (g x))) fun y v e => by
          by_cases c : y = x
          · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
          · exact hT y v ((update_of_ne c ..).symm.trans e)
        simp only [keeps, e]
        exact ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨g x, by cases x <;> exact Witness.mem_unif _, h⟩⟩

variable (g) in
/-- A path of the network `p` that ends in `P`. -/
def Goes (p : Net Q C α) (d : Config (tossed Q C)) (z : Tosses.State (plan C))
    (P : α → Config (tossed Q C) → Tosses.State (plan C) → Prop) : Prop :=
  ∃ r ∈ (lawWith (under (real C g) (capped (tossed Q C) Q).answer) p (d, z)).support, P r.1 r.2.1 r.2.2
variable {d : Config (tossed Q C)}
theorem Goes.bind {p : Net Q C α} {f : α → Net Q C β} {P} (h : Goes g p d z fun a d' z' => Goes g (f a) d' z' P) : Goes g (p >>= f) d z P :=
  let ⟨r, hr, r', hr', h⟩ := h
  ⟨r', by rw [lawWith_seq]; exact (PMF.mem_support_bind_iff ..).2 ⟨r, hr, hr'⟩, h⟩
theorem Goes.pure {a : α} {P} (h : P a d z) : Goes g (pure a) d z P := ⟨(a, d, z), (PMF.mem_support_pure_iff ..).2 rfl, h⟩
theorem Goes.mono {p : Net Q C α} {P P' : α → _ → _ → Prop} (h : Goes g p d z P) (i : ∀ a d z, P a d z → P' a d z) : Goes g p d z P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ _ h⟩
theorem Goes.map {p : Net Q C α} {f : α → β} {P} (h : Goes g p d z fun a => P (f a)) : Goes g (f <$> p) d z P := by
  rw [map_eq_pure_bind]; exact .bind (h.mono fun _ _ _ => .pure)
theorem Goes.call {x : Move (tossed Q C)} {P} (r) (h : r ∈ (under (real C g) (capped (tossed Q C) Q).answer x (d, z)).support)
    (p : P r.1 r.2.1 r.2.2) : Goes g (call x) d z P := ⟨r, by rwa [lawWith_call], p⟩
/-- The first state of the game, for the key `s`. -/
def start (s : Pair) : Config (tossed Q C) :=
  ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => .idle), ((.empty, s), .init _), ⟨fun _ => none, 0, fun _ _ => none⟩⟩
theorem chance_pos {win : Goal (tossed Q C) α} {A : Adversary (tossed Q C) α}
    (h : ∀ w, Goes g (A w) (start 0) (.init _) fun a d z => ∃ z', (True, z') ∈ (lawWith (real C g) (win a d) z).support) : 0 < chance win A := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  have one (i) : ∃ z', (True, z') ∈ (lawWith (real C g) ((A i).serve (capped (tossed Q C) Q).answer (start 0) >>= fun x => win x.1 x.2)
      (.init _)).support := by
    obtain ⟨r, hr, z', w⟩ := h i
    rw [lawWith_seq, lawWith_serve]
    exact ⟨z', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩, w⟩⟩
  obtain ⟨z', m⟩ : ∃ z', (True, z') ∈ (lawWith (real C g) ((capped (tossed Q C) Q).game C win A) (.init _)).support :=
    (one _).imp fun _ m => (PMF.mem_support_bind_iff ..).2 ⟨0, Witness.zero_key, m⟩
  obtain ⟨T', m⟩ := mem_aside m (fun _ => none) nofun
  exact (PMF.mem_support_map_iff ..).2 ⟨(True, z'), mem_lawWith_map.2 ⟨_, m, rfl⟩, rfl⟩

/-! ## The link of the two games -/
def raise : Event (scheme Q) → Event (tossed Q C)
  | .step i n x o l => .step i n (x.map id .inl) (.inl o) l
  | .corrupt i => .corrupt i
structure Carried (c : Config (scheme Q)) (d : Config (tossed Q C)) : Prop where
  up : ∀ e ∈ c.log.events, raise e ∈ d.log.events
  down : ∀ e ∈ d.log.events, (∃ e₀ ∈ c.log.events, e = raise e₀) ∨ ∃ i n t o, e = .step i n (.inr (.inr t)) o []
  state : ∀ i, (d.state i).1 = c.state i
  shared : d.shared.1 = c.shared
variable {c : Config (scheme Q)}
theorem Carried.back (R : Carried c d) {i n y o l} (h : .step i n y o l ∈ d.log.events) (k : y.isLeft ∨ l ≠ []) :
    ∃ x o', .step i n x o' l ∈ c.log.events ∧ y = x.map id .inl := by
  rcases R.down _ h with ⟨_ | _, m, e⟩ | ⟨_, _, _, _, e⟩ <;> cases e
  · exact ⟨_, _, m, rfl⟩
  · simp at k
theorem Carried.agree (R : Carried c d) : MoulinUnaided.Agree c.log d.log := by
  refine ⟨rfl, rfl, funext fun i => propext ⟨R.up _, fun h => ?_⟩, ?_, ?_⟩
  · rcases R.down _ h with ⟨_ | _, m, e⟩ | ⟨_, _, _, _, e⟩ <;> cases e; exact m
  · funext i n t
    refine propext ⟨fun ⟨o, l, h⟩ => ⟨_, l, R.up _ h⟩, fun ⟨o, l, h⟩ => ?_⟩
    obtain ⟨x, o', m, e⟩ := R.back h (.inl rfl)
    cases x <;> cases e; exact ⟨o', l, m⟩
  · funext i n y
    refine propext ⟨fun ⟨x, o, l, h, q⟩ => ⟨_, _, l, R.up _ h, q⟩, fun ⟨x, o, l, h, q⟩ => ?_⟩
    obtain ⟨x, o', m, -⟩ := R.back h (.inr (List.ne_nil_of_mem q))
    exact ⟨x, o', l, m, q⟩
/-- No toss has begun. -/
def Calm (st : ℕ → Stage) : Prop := ∀ sid, st sid = .idle ∨ st sid = .joined
theorem Calm.joins {st} (h : Calm st) (x l) : Calm (joins x l st) := by
  unfold Tossed.joins
  split
  · split_ifs
    · intro s
      rename_i sid _ _
      by_cases e : s = sid
      · subst e; exact .inr (update_self ..)
      · rw [update_of_ne e]; exact h s
    · exact h
  · exact h
/-- The ledger stays, and no toss begins. -/
def Keeps (d d' : Config (tossed Q C)) : Prop := d'.shared.2 = d.shared.2 ∧ ∀ i, Calm (d.state i).2 → Calm (d'.state i).2
theorem Carried.ok (R : Carried c d) (i n) (x : Command τ ⊕ In) :
    (¬ d.log.Corrupt i ∧ (capped (tossed Q C) Q).allows d.log i n (x.map id .inl) ∧ ((x.map id (Sum.inl (β := Toss))).isLeft → ∀ t, ¬ d.log.Started i n t)) ↔
      ¬ c.log.Corrupt i ∧ (model Q).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
  rw [R.agree.corrupt, R.agree.started]
  cases x <;> simp [model, capped, R.agree.started]

variable {c : Config (scheme caps)} {d : Config (tossed caps C)}
theorem carry_step (R : Carried c d) (i n x) {r} (hr : r ∈ (fixed g ((model caps).answer (.step i n x) c)).support) :
    Goes g (carry (.step i n x)) d z fun a d' z' => a = r.1 ∧ z' = z ∧ Carried r.2 d' ∧ Keeps d d' ∧
      ∀ o ∈ a, (d'.state i).2 = joins x o.2 (d.state i).2 := by
  refine .map ?_
  by_cases ok : ¬ c.log.Corrupt i ∧ (model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
  swap
  · rw [show (model caps).answer (.step i n x) c = _ from if_neg ok] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact .call (none, d, z) (by rw [answer_refused _ _ _ _ (mt (R.ok i n x).1 ok)]; exact Witness.mem_pure _)
      ⟨rfl, rfl, R, ⟨rfl, fun _ => id⟩, nofun⟩
  rw [Witness.step_law c i n x ok] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, st, sh, L⟩ := d
  obtain rfl : sh = c.shared := R.shared
  refine .call (some (.inl y.1.1.1, y.1.1.2), ⟨w.add (.step i n (x.map id .inl) (.inl y.1.1.1) y.1.1.2),
    update st i (y.1.2, joins x y.1.1.2 (st i).2), y.2, L⟩, z) ?_ ⟨rfl, rfl, ⟨fun e h => ?_, fun e h => ?_, fun j => ?_, rfl⟩, ⟨rfl, fun j h => ?_⟩, fun o e => ?_⟩
  · rw [answer_step _ _ _ _ () rfl ((R.ok i n x).2 ok), step_plain, lawWith_map, real_lift, ← show c.log.Corrupt = w.Corrupt from R.agree.corrupt,
      show (st i).1 = c.state i from R.state i, PMF.map_comp, PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩
  · exact (List.mem_cons.1 h).elim (fun e' => e' ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (R.up e h)
  · exact (List.mem_cons.1 h).elim (fun e' => .inl ⟨_, List.mem_cons_self, e'⟩) fun h =>
      (R.down e h).imp_left fun ⟨e₀, m, q⟩ => ⟨e₀, List.mem_cons_of_mem _ m, q⟩
  · by_cases e : j = i
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]; exact R.state j
  · by_cases e : j = i
    · subst e; simp only [update_self]; exact h.joins _ _
    · simp only [update_of_ne e]; exact h
  · cases e; simp only [update_self]; rfl
theorem carry_move (R : Carried c d) {x} (hx : isCoin x = false) {r} (hr : r ∈ (fixed g ((model caps).answer x c)).support) :
    Goes g (carry x) d z fun a d' z' => a = r.1 ∧ z' = z ∧ Carried r.2 d' ∧ Keeps d d' := by
  cases x with
  | oracle y =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    refine .call (g y, d, z) ?_ ⟨rfl, rfl, R, rfl, fun _ => id⟩
    exact (PMF.mem_support_map_iff ..).2 ⟨((g y, d), z), (PMF.mem_support_bind_iff ..).2 ⟨(g y, z), Witness.mem_pure _, Witness.mem_pure _⟩, rfl⟩
  | step i n y => exact (carry_step R i n y hr).mono fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  | corrupt i =>
    have := (PMF.mem_support_pure_iff ..).1 hr
    rw [if_neg fun h => h.1] at this; cases this
    exact .pure ⟨rfl, rfl, R, rfl, fun _ => id⟩
  | ideal k y =>
    have a := R.agree.corrupt
    by_cases ok : ∀ i ∈ k, c.log.Corrupt i
    swap
    · rw [show (model caps).answer (.ideal k y) c = _ from if_neg ok] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      exact .call (none, d, z) (by rw [answer_ideal, if_neg (a ▸ ok)]; exact Witness.mem_pure _) ⟨rfl, rfl, R, rfl, fun _ => id⟩
    rw [show (model caps).answer (.ideal k y) c = _ from if_pos ok, Middle.fixed_map] at hr
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨w, st, sh, L⟩ := d
    obtain rfl : sh = c.shared := R.shared
    refine .call (some u.1, ⟨w, st, u.2, L⟩, z) ?_ ⟨rfl, rfl, ⟨R.up, R.down, R.state, rfl⟩, rfl, fun _ => id⟩
    rw [answer_ideal, if_pos (a ▸ ok), ideal_plain hx, lawWith_map, real_lift, ← show c.log.Corrupt = w.Corrupt from a, PMF.map_comp, PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨u, hu, rfl⟩
/-- **A path that asks for no coin carries over.** -/
theorem carries {p : Witness.Relay α} (hp : p.Calls isCoin 0) {P} (h : Can g p c P) (R : Carried c d) :
    Goes g (p.via carry) d z fun a d' z' => z' = z ∧ Keeps d d' ∧ ∃ c', Carried c' d' ∧ P a c' := by
  replace hp := avoids_of_calls hp
  induction p generalizing c d with
  | ret a =>
    obtain ⟨r, hr, h⟩ := h
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact .pure ⟨rfl, ⟨rfl, fun _ => id⟩, c, R, h⟩
  | draw μ k ih =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', hr', h⟩ := ih y ⟨r, hr, h⟩ R (hp y)
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr'⟩, h⟩
  | ask x k ih =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 (Middle.fixed_bind' g ((model caps).answer x c) _ ▸ hr :)
    refine Goes.bind (p := carry x) ((carry_move R hp.1 hy).mono ?_)
    rintro _ d' _ ⟨rfl, rfl, R', K⟩
    exact (ih y.1 ⟨r, hr, h⟩ R' (hp.2 _)).mono fun _ _ _ ⟨e, K', q⟩ => ⟨e, ⟨K'.1.trans K.1, fun i h => K'.2 i (K.2 i h)⟩, q⟩
end Block.Tossed
