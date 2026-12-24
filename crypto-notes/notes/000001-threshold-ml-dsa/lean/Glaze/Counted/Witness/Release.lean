import Glaze.Centred.Game.Proof.Honest.Path
import Glaze.Joined.Proof.Check.Main
import Glaze.Joined.Proof.Figures.Main
import Glaze.Counted.Witness.Runs
import Glaze.Counted.Witness.Through
/-! # A release under the rules -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {J : Job Γ} {x : Party Γ.ρ} {α : Type}

/-- The joined form with no caps. -/
abbrev free (Γ : Setting) : Model (scheme Γ) := .static fun c => c.T - 1
/-! ## A signature follows a response of each honest member -/
def Responded (w : Log (scheme Γ)) (i : Party Γ.ρ) (id : Sid) (b : ℕ) : Prop := ∃ run ls z, .step i run (.inr (.answer id b ls)) (.response z) [] ∈ w.events
theorem free_step {i run y r} {g g' : Config (scheme Γ)} (u : Reach (r, g') ((free Γ).answer (.step i run y) g)) : r = none ∧ g' = g ∨ ∃ o, r = some (o, []) ∧ g'.log = g.log.add (.step i run y o []) := by
  rw [Model.answer] at u
  split_ifs at u
  · obtain ⟨_, -, u⟩ := reach_bind.1 u
    obtain ⟨⟨⟨_, _⟩, z⟩, v, u⟩ := reach_bind.1 u
    obtain ⟨_, -, ⟨⟩⟩ := via_map.1 v
    cases reach_pure.1 u
    exact .inr ⟨_, rfl, rfl⟩
  · cases reach_pure.1 u; exact .inl ⟨rfl, rfl⟩
theorem free_events {p : Prog (Move (scheme Γ)) Move.Reply α} {a g g'} (u : Via (free Γ).answer p g a g') : g.log.events ⊆ g'.log.events :=
  ((calm_all p).via (E := fun g g' : Config (scheme Γ) => g.log.events ⊆ g'.log.events) (fun _ => List.Subset.refl _) List.Subset.trans (fun y g r g' _ u => by
    cases y with
    | oracle => obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 u; exact .refl _
    | corrupt => have := reach_pure.1 u; rw [if_neg fun c => c.1] at this; cases this; exact .refl _
    | ideal =>
      rw [Model.answer] at u
      split_ifs at u
      · obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 u; exact .refl _
      · cases reach_pure.1 u; exact .refl _
    | step =>
      obtain ⟨-, rfl⟩ | ⟨_, -, e⟩ := free_step u
      exacts [.refl _, e ▸ List.subset_cons_self ..]) u).2
abbrev Carried (Γ : Setting) := Captured (scheme Γ) × Config (scheme Γ)
/-- `x` stays honest, and the log grows. -/
def Onward (x : Party Γ.ρ) (u u' : Carried Γ) : Prop := (u.1 x = none → u'.1 x = none) ∧ u.2.log.events ⊆ u'.2.log.events
theorem Onward.trans {u u' u'' : Carried Γ} (a : Onward x u u') (b : Onward x u' u'') : Onward x u u'' := ⟨b.1 ∘ a.1, List.Subset.trans a.2 b.2⟩
theorem round_each {n} {f : Fin n → StateT (Captured (scheme Γ)) (Prog (Move (scheme Γ)) Move.Reply) α} (one : ∀ i st g a st' g', Via (free Γ).answer (f i st) g (a, st') g' → st x = none → st' x = none)
    {st g v st' g'} (u : Via (free Γ).answer (each n f st) g (v, st') g') : Onward x (st, g) (st', g') ∧ ∀ i, ∃ t t', Onward x (st, g) t ∧ Via (free Γ).answer (f i t.1) t.2 (v i, t'.1) t'.2 ∧ Onward x t' (st', g') := by
  induction n generalizing st g st' g' with
  | zero => obtain ⟨⟨⟩, rfl⟩ := via_pure.1 u; exact ⟨⟨id, .refl _⟩, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨⟨a, s₁⟩, g₁, u₁, u⟩ := via_bind.1 u
    obtain ⟨⟨w, s₂⟩, g₂, u₂, u⟩ := via_bind.1 u
    obtain ⟨⟨⟩, rfl⟩ := via_pure.1 u
    have e : Onward x (st, g) (s₁, g₁) := ⟨one 0 _ _ _ _ _ u₁, free_events u₁⟩
    obtain ⟨e', all⟩ := ih (fun i => one i.succ) u₂
    exact ⟨e.trans e', Fin.cases ⟨(st, g), (s₁, g₁), ⟨id, .refl _⟩, u₁, e'⟩ fun i => have ⟨t, t', c, d⟩ := all i; ⟨t, t', e.trans c, d⟩⟩
variable {code : Codes (scheme Γ)} {S : Finset (Party Γ.ρ)}
theorem deliver_keeps {y i st g a st' g'} (u : Via (free Γ).answer ((if i ∈ S then deliver code y i else pure none) st) g (a, st') g') (h : st x = none) : st' x = none := by
  split_ifs at u
  swap; · obtain ⟨⟨⟩, -⟩ := via_pure.1 u; exact h
  rw [deliver] at u
  cases e : st i <;> rw [e] at u
  · obtain ⟨_, -, ⟨⟩⟩ := via_map.1 u; exact h
  · obtain ⟨_, _, -, u⟩ := via_bind.1 u
    obtain ⟨_, _, -, u⟩ := via_bind.1 u
    obtain ⟨⟨⟩, -⟩ := via_pure.1 u
    rwa [update_of_ne (by rintro rfl; rw [h] at e; cases e)]
abbrev Leads (code : Codes (scheme Γ)) (S : Finset (Party Γ.ρ)) (p : Lead (scheme Γ) α) (u : Carried Γ) (a : α) (u' : Carried Γ) : Prop := Via (both (carry code S) (free Γ).answer) p.run u (some a) u'
theorem carried_onward {p : Prog (Act (scheme Γ)) Act.Ans α} {u a u'} (h : Via (both (carry code S) (free Γ).answer) p u a u') : Onward x u u' :=
  ((calm_all p).via (E := Onward x) (fun _ => ⟨id, .refl _⟩) .trans (fun y u r u' _ w => by
    obtain ⟨⟨⟨_, _⟩, _⟩, w', ⟨⟩⟩ := reach_map.1 w
    refine ⟨fun h => ?_, free_events w'⟩
    cases y with
    | oracle | net => obtain ⟨_, -, ⟨⟩⟩ := via_map.1 w'; exact h
    | round => exact (round_each (fun _ _ _ _ _ _ => deliver_keeps) w').1.1 h) h).2
theorem leads_bind {β : Type} {p : Lead (scheme Γ) α} {f : α → Lead (scheme Γ) β} {u b u'} (h : Leads code S (p >>= f) u b u') : ∃ a t, Leads code S p u a t ∧ Leads code S (f a) t b u' := by
  obtain ⟨o, t, v, w⟩ := via_bind.1 (show Via _ (p.run >>= fun o => o.elim (pure none) fun a => (f a).run) u (some b) u' by rw [← Run.run_bind p f]; exact h)
  cases o
  · cases (via_pure.1 w).1
  · exact ⟨_, t, v, w⟩
/-- Any first part, and the rest. -/
theorem leads_skip {β : Type} {p : Lead (scheme Γ) α} {f : α → Lead (scheme Γ) β} {u b u'} (h : Leads code S (p >>= f) u b u') (c : u.1 x = none) : ∃ a t, t.1 x = none ∧ Leads code S (f a) t b u' :=
  have ⟨a, t, v, w⟩ := leads_bind h; ⟨a, t, (carried_onward v).1 c, w⟩
theorem leads_last {β : Type} {p : Lead (scheme Γ) α} {f : α → Lead (scheme Γ) β} {u b u'} (x : Party Γ.ρ) (h : Leads code S (p >>= f) u b u') : ∃ a t, Leads code S p u a t ∧ t.2.log.events ⊆ u'.2.log.events :=
  have ⟨a, t, v, w⟩ := leads_bind h; ⟨a, t, v, (carried_onward (x := x) w).2⟩
theorem round_replied [Zero α] {y} {read : Said Γ → Option α} {u a u'} (mem : x ∈ J.S) (h : Leads code J.S (J.round y read) u a u') (c : u.1 x = none) :
    ∃ o, (read o).isSome ∧ .step x 0 y o [] ∈ u'.2.log.events := by
  obtain ⟨_, t'', v, w⟩ := leads_bind h
  split_ifs at w with all
  swap; · cases (via_pure.1 w).1
  cases (via_pure.1 w).2
  obtain ⟨_, _, v₁, e⟩ := via_ask.1 v
  obtain ⟨⟨⟩, rfl⟩ := via_pure.1 e
  obtain ⟨⟨⟨_, _⟩, _⟩, v₂, ⟨⟩⟩ := reach_map.1 v₁
  obtain ⟨t₁, t₂, a, v, d⟩ := (round_each (x := x) (fun _ _ _ _ _ _ => deliver_keeps) v₂).2 x
  rw [if_pos mem, deliver, a.1 c] at v
  obtain ⟨r, v, e⟩ := via_map.1 v
  have e := (Prod.mk.inj e).1
  have ok := all x mem
  dsimp only at ok
  obtain ⟨rfl, -⟩ | ⟨o, rfl, l⟩ := free_step (via_call.1 v) <;> rw [← e] at ok
  · cases ok
  exact ⟨o, ok, d.2 (l ▸ List.mem_cons_self)⟩
theorem block_responded {pub b u σ u'} (mem : x ∈ J.S) (h : Leads code J.S (J.block pub b) u σ u') (c : u.1 x = none) : Responded u'.2.log x J.id b := by
  rw [Job.block] at h
  dsimp only at h
  iterate 9 obtain ⟨_, _, c, h⟩ := leads_skip h c
  split at h
  swap; · cases (via_pure.1 h).1
  obtain ⟨ls, t, c, h⟩ := leads_skip h c
  obtain ⟨_, t', v, last⟩ := leads_last x h
  obtain ⟨o, ok, m⟩ := round_replied mem v c
  cases o <;> try cases ok
  exact ⟨0, ls, _, last m⟩
theorem network_responded {C σ g} (mem : x ∈ J.S) (hx : x ∉ C) (one : J.B.blocks = 1) (u : Reach (some σ, g) ((free Γ).play C J.network)) : Responded g.log x J.id 0 := by
  obtain ⟨⟨pub, st, z⟩, -, u⟩ := reach_bind.1 u
  obtain ⟨⟨_, st'⟩, u, ⟨⟩⟩ := via_map.1 u
  have h : Leads _ J.S (J.lead pub) _ σ (st', g) := via_both u
  rw [Job.lead, one] at h
  obtain ⟨_, _, c, h⟩ := leads_skip (x := x) h (if_neg hx)
  iterate 4 obtain ⟨_, _, c, h⟩ := leads_skip h c
  obtain ⟨o, t, v, w⟩ := via_bind.1 (show Via _ ((J.block pub 0).run >>= _) _ _ _ from h)
  cases o
  · cases (via_pure.1 w).1
  · obtain ⟨⟨⟩, rfl⟩ := via_pure.1 w
    exact block_responded mem v c

/-! ## The run passes to the game with counts -/
def plainly (g : Config (counted Γ κ)) : Config (scheme Γ) := ⟨⟨g.log.pub, g.log.events.filterMap fun
  | .step i run (.inl c) y n => some (.step i run (.inl c) y n) | .step i run (.inr (.step x)) y n => some (.step i run (.inr x) y n) | .step .. => none | .corrupt i => some (.corrupt i)⟩,
  fun i => (g.state i).1, g.shared⟩
def lift : (y : Move (scheme Γ)) → Moves Γ κ y.Reply
  | .oracle z => call (Q := Move (counted Γ κ)) (.oracle z) | .step i run y => call (Q := Move (counted Γ κ)) (.step i run (y.map id .step))
  | .ideal c y => call (Q := Move (counted Γ κ)) (.ideal c y) | .corrupt _ => pure none
def Within (J : Job Γ) (g : Config (counted Γ κ)) : Prop := Good g ∧ ∀ i, ¬ g.log.Corrupt i → Single J (side g i) ∧ ∀ id b, Responded (plainly g).log i id b → answer g id b i ≠ none
def Fair (J : Job Γ) : Move (scheme Γ) → Prop | .step _ _ y => Asked J y | _ => True
variable {g : Config (counted Γ κ)}
theorem plainly_corrupt : (plainly g).log.Corrupt = g.log.Corrupt := funext fun i => propext ⟨fun h => by
  obtain ⟨e, m, c⟩ := List.mem_filterMap.1 h
  rcases e with ⟨_, _, _ | _ | _, _, _⟩ | _ <;> cases c
  exact m, fun h => List.mem_filterMap.2 ⟨_, h, rfl⟩⟩
theorem plainly_started {i run t} : (plainly g).log.Started i run t ↔ g.log.Started i run t := ⟨fun ⟨_, _, h⟩ => by
  obtain ⟨e, m, c⟩ := List.mem_filterMap.1 h
  rcases e with ⟨_, _, _ | _ | _, _, _⟩ | _ <;> cases c
  exact ⟨_, _, m⟩, fun ⟨_, _, h⟩ => ⟨_, _, List.mem_filterMap.2 ⟨_, h, rfl⟩⟩⟩
theorem plainly_add {i run y o n s z} : plainly ⟨g.log.add (.step i run (Sum.map id .step y) o n), update g.state i s, z⟩ = ⟨(plainly g).log.add (.step i run y o n), update (plainly g).state i s.1, z⟩ := by
  simp only [plainly, Log.add, Config.mk.injEq, and_true]
  exact ⟨by cases y <;> rfl, funext fun j => by by_cases e : j = i <;> simp [e]⟩
theorem lift_move (ad : Admits κ J.S J.B) (one : J.B.blocks = 1) (big : κ.tests → 557 ≤ κ.bound) (h : Within J g) {y} (ok : Fair J y) :
    (fun r => (r.1, plainly r.2)) <$> (lift y).serve (model Γ κ).answer g = (free Γ).answer y (plainly g) ∧ ∀ r g', Via (model Γ κ).answer (lift y) g r g' → Within J g' := by
  have calling (m : Move (counted Γ κ)) : (call m).serve (model Γ κ).answer g = (model Γ κ).answer m g := (bind_pure ((model Γ κ).answer m g) :)
  cases y with
  | corrupt => exact ⟨by rw [Model.answer, if_neg fun c => c.1]; rfl, fun _ _ u => (via_pure.1 u).2 ▸ h⟩
  | oracle z => exact ⟨(congrArg _ (calling _)).trans (Functor.map_map ..), fun _ _ u => by obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 (via_call.1 u); exact h⟩
  | ideal c z =>
    refine ⟨(congrArg _ (calling _)).trans ?_, fun _ _ u => ?_⟩
    · simp only [Model.answer, plainly_corrupt]
      split_ifs
      exacts [Functor.map_map .., rfl]
    · have u := (via_call (x := Move.ideal (S := counted Γ κ) c z)).1 u
      have := (answer_good (x := .ideal c z) h.1 u).1
      rw [Model.answer] at u
      split_ifs at u
      · obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 u; exact ⟨this, h.2⟩
      · cases reach_pure.1 u; exact h
  | step i run y =>
    refine ⟨(congrArg _ (calling _)).trans ?_, fun _ _ u => ?_⟩
    · rw [Model.answer, Model.answer]
      by_cases c : ¬ g.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ g.log.Started i run t)
      swap
      · rw [if_neg fun d => c ⟨d.1, fun a => d.2.2 (by simpa using a)⟩, if_neg fun d => c ⟨plainly_corrupt (g := g) ▸ d.1, fun a t => mt plainly_started.2 (d.2.2 a t)⟩]; rfl
      rw [if_pos ⟨c.1, trivial, fun a => c.2 (by simpa using a)⟩, if_pos ⟨plainly_corrupt (g := g) ▸ c.1, trivial, fun a t => mt plainly_started.1 (c.2 a t)⟩]
      have e := (through (z := g.shared) (run := run) ok ad one big (h.1.own i c.1) (h.2 i c.1).1).1
      rw [show (counted Γ κ).link g.log.Corrupt i = link i from funext fun x => funext fun z => by cases x <;> rfl,
        show (scheme Γ).link (plainly g).log.Corrupt i = link i from funext fun x => funext fun z => by cases x <;> rfl]
      refine congrArg (Prog.draw _) (funext fun _ => ?_)
      show _ <$> (Prog.serve _ (_ <$> _) _ >>= _) = Prog.serve _ ((scheme Γ).step i run y () (g.state i).1) g.shared >>= _
      rw [← e, serve_mapped, bind_map_left, bind_map_left, map_bind]
      refine congrArg _ (funext fun r => congrArg (fun c => Prog.ret (some (r.1.1, []), c)) ?_)
      convert plainly_add
    · have u := (via_call (x := Move.step (S := counted Γ κ) i run (y.map id .step))).1 u
      obtain ⟨good, -, -, stays⟩ := answer_good (x := .step i run (y.map id .step)) h.1 u
      obtain ⟨-, rfl, -⟩ | ⟨hi, o, s, z, v, -, rfl⟩ := reach_step u
      · exact h
      obtain ⟨a, noted⟩ := (through (run := run) ok ad one big (h.1.own i hi) (h.2 i hi).1).2 _ _ _ v
      refine ⟨good, fun j hj => ⟨?_, fun id b ⟨run', ls, w, m⟩ => ?_⟩⟩
      · by_cases e : j = i
        · subst e; simp only [side, update_self]; exact ⟨a.books, a.marks, a.sums⟩
        · simp only [side, update_of_ne e]; exact have b := (h.2 j fun c => hj (List.mem_cons_of_mem _ c)).1; ⟨b.books, b.marks, b.sums⟩
      · rw [plainly_add] at m
        have hj' : ¬ g.log.Corrupt j := fun c => hj (List.mem_cons_of_mem _ c)
        obtain m | m := List.mem_cons.1 m
        · cases m; simpa only [answer, update_self] using noted _ _ _ _ rfl rfl
        · obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 ((h.2 j hj').2 id b ⟨_, _, _, m⟩)
          exact ne_none ((stays j id b ((h.1.own j hj').answered id b _ e).2.2).2.trans e)
theorem lift_run {E : Env (Bytes ⊕ Ora Γ) (Hashes Γ)} (ad : Admits κ J.S J.B) (one : J.B.blocks = 1) (big : κ.tests → 557 ≤ κ.bound) {p : Prog (Move (scheme Γ)) Move.Reply α} (ok : Only (Fair J) p) (h : Within J g) {s a g₀ s'}
    (m : ((a, g₀), s') ∈ (lawWith E.answer (p.serve (free Γ).answer (plainly g)) s).support) :
    ∃ g', ((a, g'), s') ∈ (lawWith E.answer ((p.via lift).serve (model Γ κ).answer g) s).support ∧ plainly g' = g₀ ∧ Within J g' := by
  induction p generalizing g s with
  | ret b => cases mem_lawWith_pure.1 m; exact ⟨g, mem_lawWith_pure.2 rfl, rfl, h⟩
  | draw l k ih =>
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih b (ok b hb) h m).imp fun _ c => ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, c.1⟩, c.2⟩
  | ask y k ih =>
    obtain ⟨e, keep⟩ := lift_move ad one big h ok.1
    obtain ⟨r, hr, m⟩ := mem_lawWith_seq.1 m
    rw [← e] at hr
    obtain ⟨⟨⟨b, g₁⟩, s₁⟩, hr', rfl⟩ := mem_lawWith_map.1 hr
    refine (ih b (ok.2 b) (keep b g₁ (lawWith_leaves (leaves_iff.2 fun _ c => c) _ _ hr')) m).imp fun _ c => ⟨?_, c.2⟩
    exact (serve_then (model Γ κ).answer (lift y) (fun r => (k r).via lift) g).symm ▸ mem_lawWith_seq.2 ⟨_, hr', c.1⟩
theorem fair_network (y) : Only (Fair J) (J.network y) := by
  have obey {β : Type} (i) (p : Prog ((Bytes ⊕ Ora Γ) ⊕ Ask Γ) (Two (Hashes Γ) Ask.Ans) β) : Only (Fair J) (Rounds.obey (S := scheme Γ) i p) := by
    induction p with
    | ret => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask z k ih => cases z <;> rw [Rounds.obey]; exacts [⟨trivial, ih⟩, ⟨trivial, fun | some r => ih r | none => trivial⟩]
  have each' {n} {β : Type} {f : Fin n → StateT (Captured (scheme Γ)) (Prog (Move (scheme Γ)) Move.Reply) β} (h : ∀ i st, Only (Fair J) (f i st)) (st) : Only (Fair J) (each n f st) := by
    induction n generalizing st with
    | zero => trivial
    | succ n ih => exact Run.only_bind (h 0 st) fun _ => Run.only_bind (ih (fun i => h i.succ) _) fun _ => trivial
  have lead : Only (fun | .round z => Asked J z | _ => True) (J.lead y.1).run := Joined.Run.only_seq (Joined.Run.only_round trivial) fun _ => Joined.Run.only_seq (Joined.Run.only_round ⟨rfl, rfl, rfl⟩) fun _ =>
    Joined.Run.only_seq ⟨trivial, fun _ => trivial⟩ fun _ => Joined.Run.only_seq ⟨trivial, fun _ => trivial⟩ fun _ => Joined.Run.only_seq (Joined.Run.only_round trivial) fun _ =>
      Joined.Run.only_blocks fun b _ => Joined.Run.only_block (fun _ => trivial) (fun z e => by cases z <;> first | trivial | exact e.elim) (fun _ => trivial) _
  refine Run.only_bind (Run.only_serve lead (fun z st ok => ?_) _) fun _ => trivial
  cases z with
  | oracle | net => exact ⟨trivial, fun _ => trivial⟩
  | round z =>
    refine each' (fun i st => ?_) st
    split_ifs
    swap; · trivial
    rw [deliver]
    cases st i
    exacts [⟨ok, fun _ => trivial⟩, fun _ _ => Run.only_bind (p := Rounds.obey ..) (obey ..) fun _ => trivial]
theorem free_law {Qa Qs} (row : Γ.OnLines) (fits : J.Fits Qa Qs) (C) : (world Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (free Γ).play C J.network) = (world Γ).env.law J.plain := (Joined.Run.law_of_fixed _ _ fun g => by
  refine (fixed_map ..).trans ?_
  rw [← Joined.Run.setup_law _ _ (fun x => lawWith (Joined.Run.host g (· ∈ C) J (Joined.Run.own Γ)) (J.lead x.1).run x.2) fun k d K =>
    Joined.Run.afterStart_tail row fits.1 _ 0 ▸ Joined.Run.lead_cpl row fits Joined.Run.starts_own (Joined.Run.ends_plain row fits.1)]
  have := Joined.Run.play_cpl g (free Γ) C (S := J.S) (code := Joined.Run.own Γ) (fun _ => (ite_self _).symm) (ok := fun _ => Joined.Run.Sent J) (fun _ _ _ _ _ _ => trivial) _ Joined.Run.led_lead
  refine (Run.Cpl.map_eq (f' := id) ((this.trans (Rel₂ := fun a b => b = (a.1.1, a.2)) (Run.Cpl.draw _ fun x _ => Coupled.map ((Run.Cpl.self _).imp ?_))).imp ?_)).trans (PMF.map_id _)
  · rintro r _ ⟨rfl, -⟩; rfl
  · rintro r _ ⟨a, ⟨e, e', h⟩, rfl⟩; rw [e, e']; rfl).1
theorem releases : Releases := by
  intro Γ R Z tail fail κ J x row sound chances half ad one mem big
  have fits : J.Fits J.B.size J.B.blocks := ⟨ad.2.1, ad.2.2.2.1, le_rfl, le_rfl, ad.2.2.1⟩
  obtain ⟨A, even⟩ := Path.exists_even
  obtain ⟨d, hd⟩ := (given (deal Γ.ρ) Γ.Δ.pass).support_nonempty
  obtain ⟨σ, m⟩ := Joined.Run.plain_mem (a := (0, A)) row sound chances half fits ad.2.2.2.2.1 even hd Joined.Run.keeps_untested
  rw [← free_law row fits (J.S.erase x)] at m
  obtain ⟨s, hs, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, m, e⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨⟨⟨r, g₀⟩, s'⟩, m₀, rfl⟩ := mem_lawWith_map.1 m
  obtain rfl : r = some σ := (Prod.mk.inj e).2
  have sent := network_responded mem (notMem_erase x J.S) one (lawWith_leaves (leaves_iff.2 fun _ c => c) _ _ m₀)
  obtain ⟨⟨_, s₁⟩, h₀, m⟩ := mem_lawWith_seq.1 m₀
  obtain ⟨⟨⟨pub, st⟩, s₂⟩, h₁, ⟨⟩⟩ := mem_lawWith_map.1 h₀
  obtain ⟨a, d, K, e⟩ : Reach (pub, st) dealing := lawWith_leaves (leaves_iff.2 fun _ c => c) _ _ h₁
  cases e
  have start : Within J (first κ (J.S.erase x) (a, image a.2 d.secret) d K) := ⟨first_good, fun i _ => ⟨⟨nofun, fun c => (c rfl).elim, fun c => (c rfl).elim⟩, fun _ _ ⟨_, _, _, c⟩ => by simp [plainly, first] at c⟩⟩
  obtain ⟨g, m', rfl, h⟩ := lift_run (E := (world Γ).env) (a := some σ) (g₀ := g₀) (s := s₂) (s' := s') ad one big
    (fair_network (((a, image a.2 d.secret), d.estimate ∅), fun i => if i ∈ J.S.erase x then some (dealt (a, image a.2 d.secret) d K i) else none)) start (by
      rw [show plainly (first κ (J.S.erase x) (a, image a.2 d.secret) d K) = ⟨⟨((a, image a.2 d.secret), d.estimate ∅), (J.S.erase x).toList.map .corrupt⟩, dealt (a, image a.2 d.secret) d K, fun _ => none⟩ by simp [plainly, first, List.filterMap_map]]
      dsimp only at m
      convert m
      exact congrArg (fun f => lawWith _ (Prog.serve _ (J.network (_, f)) _) _) (funext fun i => by congr))
  have played : ((some σ, g), s') ∈ (lawWith (world Γ).env.answer ((model Γ κ).play (J.S.erase x) (lifted J.network)) s).support := by
    refine mem_lawWith_seq.2 ⟨_, mem_lawWith_map.2 ⟨_, h₁, rfl⟩, ?_⟩
    have e : lifted (κ := κ) J.network (((a, image a.2 d.secret), d.estimate ∅), fun i => if i ∈ J.S.erase x then some (dealt (a, image a.2 d.secret) d K i, {}) else none) =
        (J.network (((a, image a.2 d.secret), d.estimate ∅), fun i => if i ∈ J.S.erase x then some (dealt (a, image a.2 d.secret) d K i) else none)).via lift := by
      rw [lifted]; congr 3
      funext i; dsimp only; split_ifs <;> rfl
    rw [← e, first] at m'
    dsimp only
    convert m'
    exact congrArg (fun f => lawWith _ (Prog.serve _ (lifted J.network (_, f)) _) _) (funext fun i => by congr)
  have bad := (play_good (lawWith_leaves (leaves_iff.2 fun _ c => c) _ _ played)).2
  have hx := mt (bad x).1 (notMem_erase x J.S)
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 ((h.2 x hx).2 _ _ sent)
  obtain ⟨-, -, p, hp, -⟩ := (h.1.own x hx).answered _ _ _ e
  obtain ⟨q, hq, s, -⟩ := h.1.tie x hx _ p hp
  have c := crew_eq bad mem hq (s.trans ((h.2 x hx).1.books _ p hp).2.1)
  refine ENNReal.toReal_pos (show True ∈ PMF.support _ from (PMF.mem_support_bind_iff ..).2 ⟨_, hs, (PMF.mem_support_map_iff ..).2 ⟨(_, s'), mem_lawWith_seq.2 ⟨_, played, mem_lawWith_pure.2 rfl⟩, eq_true ?_⟩⟩) (PMF.apply_ne_top _ _)
  exact ⟨y.1, c ▸ singleton_nonempty x, fun i m => mem_singleton.1 (c ▸ m) ▸ ⟨y.2, e⟩⟩
theorem weaker {L R Z tail} (c : Chances L R Z tail (2⁻¹ ^ 163)) : Chances L R Z tail (1 / 2) :=
  { c with ranges := ⟨c.ranges.1, c.ranges.2.1, by norm_num⟩, fail := fun κ y a b d => (c.fail κ y a b d).trans (ENNReal.ofReal_le_ofReal (by norm_num)) }
theorem met : Met := by
  intro r hr
  obtain ⟨ρ, row, n, t, k, col, lt⟩ := (by decide +kernel : ∀ r ∈ [211, 212, 213], ∃ ρ ∈ rows, (lineAt ρ r).number = r ∧ (lineAt ρ r).T' = ρ.T ∧ 3 * (lineAt ρ r).K ≤ 8190 ∧ (columns ρ r).isSome ∧ 0 < ρ.T ∧ ρ.T ≤ ρ.N) r hr
  have checks : Listing.Checks (ρ := ρ) ⟨[r], []⟩ := ⟨by simp, by simp, by simpa using col, .nil, fun _ m => nomatch m⟩
  refine ⟨ρ, ⟨[r], []⟩, fun heavy => ?_⟩
  have lines := (listSound ρ row _ checks ρ.cut (Listing.tests ⟨[r], []⟩ ρ.cut) heavy).1
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T) (by simpa using lt.2)
  have c := specFigured _ (lines.2 r)
  have admits (b : ℕ) (b1 : 1 ≤ b) (b3 : b ≤ 3) : Admits (Γ := Listing.setting ⟨[r], []⟩ ρ.cut (Listing.tests ⟨[r], []⟩ ρ.cut) heavy) { early := true, pools := 1, most := 8190, lanes := 2, bound := 22900 } S ⟨b, r, 0, []⟩ :=
    have : b * (lineAt ρ r).K ≤ 8190 := (Nat.mul_le_mul_right _ b3).trans k
    ⟨hS, hS.trans t.symm, ⟨by simp, .inl rfl⟩, this.trans_lt (by norm_num), b1, this, one_pos⟩
  exact ⟨lines, testsMet ρ row _ checks heavy, n, ⟨_, _, weaker c⟩, S, card_pos.1 (hS ▸ lt.1),
    admits 1 le_rfl (by norm_num), admits 3 (by norm_num) le_rfl⟩

end Glaze.Game.Joined.Counted
