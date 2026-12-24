import MoulinMajority.Adaptive.Proof.SplitRareEarly
import MoulinMajority.Adaptive.Proof.SplitRareOpen
/-! # A hit is rare -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
open Common.Hop (val_ret val_draw val_ask val_le_falls)
set_option exponentiation.threshold 700
variable {G : Setup} {α : Type} {g : Oracles} {D D' S : Finset (Party G)} {I : SessionId G} {key : KeyInfo} {ρ k : ℕ} {e : Coin}
  {z z' : Stand G}
attribute [local irreducible] fintypeP fintypeq

section
variable {β γ : Type} (p : PMF β)
theorem av_comm (p' : PMF γ) (φ : β → γ → ℝ≥0∞) : avg p (fun a => avg p' (φ a)) = avg p' fun b => avg p fun a => φ a b :=
  Moulin.Base.mean_comm p p' φ
theorem av_le {φ : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ c) : avg p φ ≤ c := Moulin.Base.mean_le p h
theorem av_mono {φ ψ : β → ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ ψ a) : avg p φ ≤ avg p ψ := Moulin.Base.mean_mono p h
theorem av_map (f : β → γ) (φ : γ → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := Moulin.Base.mean_map p f φ
theorem av_const (c : ℝ≥0∞) : avg p (fun _ => c) = c := Moulin.Base.mean_const p c
end

variable (g k D D') in
/-- The chance of a hit, from the state z and the flag b. -/
def chance (A : Prog (Act G) Act.Reply α) (z : Stand G) (b : Bool) : ℝ≥0∞ :=
  Hop.val (flagBy (Hit k D D') (realHost g)) (fun _ z => if z.2 then 1 else 0) A ((z, ()), b)
theorem flag_avg (x : Act G) (b : Bool) (φ : x.Reply × (Stand G × Unit) × Bool → ℝ≥0∞) :
    avg (flagBy (Hit k D D') (realHost g) x ((z, ()), b)) φ =
      avg (plays g z x) fun y => φ (y.1, (y.2, ()), b || decide (Hit k D D' z y.2)) := by
  rw [flagBy, realHost_eq, av_map, av_map]
theorem chance_ask (x : Act G) (κ : x.Reply → Prog (Act G) Act.Reply α) (b : Bool) : chance g D D' k (.ask x κ) z b =
    avg (plays g z x) fun y => chance g D D' k (κ y.1) y.2 (b || decide (Hit k D D' z y.2)) := by
  rw [chance, val_ask, flag_avg]; rfl
theorem chance_draw {β : Type} (q : PMF β) (κ : β → Prog (Act G) Act.Reply α) (b : Bool) :
    chance g D D' k (.draw q κ) z b = avg q fun y => chance g D D' k (κ y) z b := val_draw ..
theorem chance_ret (a : α) : chance g D D' k (.ret a : Prog (Act G) Act.Reply α) z false = 0 := val_ret ..

variable (k D) in
/-- No hit can come: session k is no resharing, an old party outside D has fallen, or the coin has been shown. -/
def Dead (z : Stand G) : Prop := ∃ I, sessionAt z.w k = some I ∧ ∀ S key ρ, I.1 = .reshare S key ρ → ¬ z.fallen ∩ S ⊆ D ∨ Opened z.s I (S \ D)
theorem Dead.step (h : Dead D k z) (w : Went g z z') : Dead D k z' ∧ ¬ Hit k D D' z z' := by
  obtain ⟨I, hI, h⟩ := h
  have out {S : Finset (Party G)} (x : ¬ z.fallen ∩ S ⊆ D) : ¬ z'.fallen ∩ S ⊆ D := fun y => x ((inter_subset_inter_right w.fallen).trans y)
  refine ⟨⟨I, w.session hI, fun S key ρ ht => (h S key ρ ht).imp out fun ⟨τ, hτ, x⟩ => ⟨τ, w.tags hτ, x⟩⟩, ?_⟩
  rintro ⟨J, hJ, S, key, ρ, ht, ins, cl, -⟩
  obtain rfl : I = J := Option.some.inj ((w.session hI).symm.trans hJ)
  exact (h S key ρ ht).elim (fun x => out x ins) cl
theorem chance_dead (h : Dead D k z) (A : Prog (Act G) Act.Reply α) (b : Bool) : chance g D D' k A z b ≤ if b then 1 else 0 := by
  refine (val_le_falls (fun y : (Stand G × Unit) × Bool => if y.2 = true ∨ ¬ Dead D k y.1.1 then 1 else 0) (fun _ y => ?_) (fun x y => ?_) A _).trans ?_
  · split_ifs with h1 h2
    exacts [le_rfl, absurd (.inl h1) h2, zero_le, le_rfl]
  · obtain ⟨⟨y, ⟨⟩⟩, b⟩ := y
    rw [flag_avg]
    refine av_le _ fun r hr => ?_
    split_ifs with h1 h2
    · rfl
    · push Not at h2
      obtain ⟨d, no⟩ := h2.2.step (D' := D') (went_of hr)
      simp only [no, d, decide_false, Bool.or_false, not_true, or_false] at h1
      exact absurd h1 h2.1
    all_goals exact zero_le
  · cases b <;> simp [h]

theorem session_bump : sessionAt (bump D I e z).w k = sessionAt z.w k := by
  simp only [sessionAt, bump, bumpW, ← List.map_reverse, List.map_map]; rfl
theorem mem_of_session (h : sessionAt z.w k = some I) : I ∈ z.w.tables.map (·.1) := by
  have := List.mem_of_getElem? h
  rwa [List.map_reverse, List.mem_reverse] at this
theorem no_hit (ht : I.1 = .reshare S key ρ) (hk : sessionAt z'.w k = some I) (cl : ¬ Opened z'.s I (S \ D)) : ¬ Hit k D D' z z' := by
  rintro ⟨J, hJ, S', key', ρ', ht', -, -, τ, hτ, x, -⟩
  obtain rfl : I = J := Option.some.inj (hk.symm.trans hJ)
  cases ht.symm.trans ht'
  exact cl ⟨τ, hτ, x⟩
theorem share_congr {s s' : State G} (h : s'.stored = s.stored) (t j) : s'.share t j = s.share t j := by unfold State.share; rw [h]

theorem family (H : Setting D I S key ρ) (hD' : G.Bears D') (A : Prog (Act G) Act.Reply α) : ∀ z, Shut g D I S z → sessionAt z.w k = some I →
    avg (unif Coin) (fun e => chance g D D' k A (bump D I e z) false) ≤ 1 / 2 ^ 690 := by
  induction A with
  | ret a => exact fun z _ _ => av_le _ fun e _ => chance_ret a ▸ zero_le
  | draw q κ ih =>
    intro z sh hk
    simp only [chance_draw]
    rw [av_comm]
    exact av_le _ fun b _ => ih b z sh hk
  | ask x κ ih =>
    intro z sh hk
    simp only [chance_ask, Bool.false_or]
    by_cases fall : ∃ j ∈ S \ D, x = .fall j ∧ z.May j
    · obtain ⟨j, hj, rfl, may⟩ := fall
      refine av_le _ fun e _ => av_le _ fun y hy => le_trans ?_ zero_le
      obtain rfl : y = (some ((bump D I e z).history j), (bump D I e z).without j) :=
        ((PMF.mem_support_pure_iff ..).1 hy).trans (if_pos may)
      have out : ¬ ((bump D I e z).without j).fallen ∩ S ⊆ D := fun h => (mem_sdiff.1 hj).2
        (h (mem_inter.2 ⟨by rw [Stand.fallen_without]; exact mem_insert_self .., (mem_sdiff.1 hj).1⟩))
      have hk' : sessionAt ((bump D I e z).without j).w k = some I := session_bump.trans hk
      refine (chance_dead ⟨I, hk', fun S' _ _ ht => by cases H.task.symm.trans ht; exact .inl out⟩ _ _).trans_eq (if_neg ?_)
      rw [decide_eq_true_eq]
      rintro ⟨J, hJ, S', _, _, ht, ins, -⟩
      obtain rfl : I = J := Option.some.inj (hk'.symm.trans hJ)
      cases H.task.symm.trans ht
      exact out ins
    by_cases op : ∃ c r p, x = .move (.online (.next c r p)) ∧ Opening z.fallen D I S z.s c r p
    · obtain ⟨c, r, p, rfl, op⟩ := op
      obtain ⟨l, -, B⟩ := sh.good
      refine le_trans (av_mono _ fun e _ => av_le _ fun y hy => ?_)
        (root_rare H hD' sh op (fun j => (z.s.share I.1 j).getD 0) r.sum)
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
      obtain ⟨st, opened, tags⟩ := next_opening (g := g) (e := e) H B.told op
      have hk' : sessionAt (bump D I e z).w k = some I := session_bump.trans hk
      refine le_trans (chance_dead ⟨I, by exact hk', fun S' _ _ ht => by cases H.task.symm.trans ht; exact .inr opened⟩ _ _) ?_
      split_ifs with h1 h2
      · rfl
      · obtain ⟨J, hJ, S', _, _, ht, -, -, τ, hτ, x, root⟩ := of_decide_eq_true h1
        obtain rfl : I = J := Option.some.inj (hk'.symm.trans hJ)
        cases H.task.symm.trans ht
        rw [(tags τ hτ).resolve_left fun old => sh.closed ⟨τ, old, x⟩] at root
        refine absurd ?_ h2
        have e' : (fun j => (z.s.share I.1 j).getD 0) = fun j =>
            ((@nextOf (Bad.of z.fallen) G g (bumpS D I e z.s) c r p).2.share I.1 j).getD 0 := funext fun j => by rw [share_congr st]
        rw [e']
        exact root
      all_goals exact zero_le
    have fall' : ∀ j ∈ S \ D, x = .fall j → ¬ z.May j := fun j hj e m => fall ⟨j, hj, e, m⟩
    have op' : ∀ c r p, x = .move (.online (.next c r p)) → ¬ Opening z.fallen D I S z.s c r p := fun c r p e m => op ⟨c, r, p, e, m⟩
    simp only [plays_bump H sh x fall' op', av_map]
    rw [av_comm]
    refine av_le _ fun y hy => ?_
    have sh' := plays_shut H sh x fall' op' y hy
    have hk' := (went_of hy).session hk
    refine le_trans (av_mono _ fun e _ => le_of_eq ?_) (ih y.1 y.2 sh' hk')
    rw [decide_eq_false (no_hit H.task (session_bump.trans hk') sh'.closed)]

/-- A move keeps the tables, or is the first reply of a session and draws its streams. -/
def Draws' (z : Stand G) (x : Act G) (I : SessionId G) : Prop := ∃ c r p a P, x = .move (.reply c r p) ∧ z.w.runs[c]? = some a ∧
  @World.hears (Bad.of z.fallen) G z.w c r (z.names c p) = some (.inr P) ∧
  (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧ ¬ (z.w.tables.lookup I).isSome
theorem plays_tables {x : Act G} {y} (h : y ∈ (plays g z x).support) :
    y.2.w.tables = z.w.tables ∨ ∃ I T, Draws' z x I ∧ y.2.w.tables = (I, T) :: z.w.tables := by
  have one {β : Type} {y y' : β × Stand G} (h : y ∈ (PMF.pure y').support) (w : y'.2.w.tables = z.w.tables) : y.2.w.tables = z.w.tables :=
    (PMF.mem_support_pure_iff ..).1 h ▸ w
  match x with
  | .fall j => exact .inl (one h (by split_ifs <;> rfl))
  | .move (.start j t) => exact .inl (one h (by split_ifs <;> rfl))
  | .move .look => exact .inl (one h rfl)
  | .move (.abort c) => exact .inl (one h (by cases z.w.runs[c]? <;> rfl))
  | .move (.reply c r p) =>
    unfold plays at h
    dsimp only at h
    split at h
    · rename_i a P ha hk
      obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      rw [(landed_keeps h).2.1]
      rcases draw_tables hw with rfl | ⟨I, T, hI, new, rfl⟩
      exacts [.inl rfl, .inr ⟨I, T, ⟨c, r, p, a, P, rfl, ha, hk, hI, new⟩, rfl⟩]
    all_goals exact .inl (one h rfl)
  | .move (.online (.ora _)) => exact .inl (one h rfl)
  | .move (.online .look) => exact .inl (one h rfl)
  | .move (.online (.next c r p)) => exact .inl (one h rfl)
  | .move (.online (.sign c ts msg)) => exact .inl (one h rfl)
theorem session_none (h : z.w.tables.length ≤ k) : sessionAt z.w k = none := List.getElem?_eq_none (by simpa using h)
theorem task_of {d : Transcript G} (h : d.sid = some I) : d.task = I.1 := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl
/-- Before its streams are drawn a resharing has no run and no tag after the commit point. -/
theorem undrawn (good : Good g z) (ht : I.1 = .reshare S key ρ) (new : I ∉ z.w.tables.map (·.1)) :
    bumpS D I e z.s = z.s ∧ ¬ Opened z.s I (S \ D) := by
  obtain ⟨l, F, B⟩ := good
  have no (h : I ∈ l.cm) : False := let ⟨_, _, x⟩ := F.place h; new (mem_of_session x)
  refine ⟨?_, fun ⟨τ, hτ, _, sid, _⟩ => ?_⟩
  · have : z.s.runs.map (bumpRun D I e) = z.s.runs := (List.map_congr_left fun a ha => by
      have ne : a.transcript.sid ≠ some I := fun sid => by
        obtain ⟨J, hJ, sid'⟩ := (B.told.hands a ha S key ρ ((task_of sid).trans ht)).1
        exact no (Option.some.inj (sid'.symm.trans sid) ▸ hJ)
      simp only [bumpRun, if_neg ne, add_zero]; rfl).trans (List.map_id _)
    rw [bumpS, this]
  · obtain ⟨J, hJ, sid'⟩ := (B.told.tags τ hτ (by simp [task_of sid, ht])).1
    exact no (Option.some.inj (sid'.symm.trans sid) ▸ hJ)
theorem bumpW_new {w : World G} (new : I ∉ w.tables.map (·.1)) (T : Table G) :
    bumpW D I e { w with tables := (I, T) :: w.tables } = { w with tables := (I, T + lift D e I.1) :: w.tables } := by
  have : w.tables.map (fun y => (y.1, if y.1 = I then y.2 + lift D e I.1 else y.2)) = w.tables :=
    (List.map_congr_left fun y hy => by rw [if_neg fun x : y.1 = I => new (x ▸ List.mem_map_of_mem hy)]; rfl).trans (List.map_id _)
  simp only [bumpW, List.map_cons, if_true, this]
theorem landed_same {w : World G} (h : bumpS D I e z.s = z.s) (c a P) : landed g (bump D I e z) w c a P = landed g z w c a P := by
  have : bump D I e z = { z with w := bumpW D I e z.w } := by rw [bump, h]
  rw [this]; cases P <;> rfl

theorem drawing (hG : G.Fit) (hD : G.Bears D) (hD' : G.Bears D') (good : Good g z) (hk : z.w.tables.length = k) {x : Act G} (h : Draws' z x I)
    (κ : x.Reply → Prog (Act G) Act.Reply α) : chance g D D' k (.ask x κ) z false ≤ 1 / 2 ^ 690 := by
  have tidy : z.Tidy := let ⟨_, F, _⟩ := good; F.tidy
  obtain ⟨c, r, p, a, P, rfl, ha, hP, hI, new⟩ := h
  have new' : I ∉ z.w.tables.map (·.1) := fun x => new ((@Hand.lookup_isSome (Bad.of z.fallen) _ _ _ _ _ _).2 x)
  have draw : z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩ = (unif _).map fun T => { z.w with tables := (I, T) :: z.w.tables } := by
    simp only [World.draw, hI, if_neg new]
  have play : plays g z (.move (.reply c r p)) = (unif (Table G)).bind fun T => (dithers a).bind fun v =>
      landed g z { z.w with tables := (I, T) :: z.w.tables } c (@heard (Bad.of z.fallen) G a r (z.names c p) v) P := by
    simp only [plays, ha, hP, draw, PMF.bind_map]; rfl
  have mem (T) : { z.w with tables := (I, T) :: z.w.tables } ∈ (z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩).support :=
    draw ▸ (PMF.mem_support_map_iff ..).2 ⟨T, PMF.mem_support_uniformOfFintype T, rfl⟩
  have at' {T v y} (hy : y ∈ (landed g z { z.w with tables := (I, T) :: z.w.tables } c (@heard (Bad.of z.fallen) G a r (z.names c p) v) P).support) :
      sessionAt y.2.w k = some I := by
    rw [sessionAt, (landed_keeps hy).2.1, ← hk]; simp
  rw [chance_ask, play]
  simp only [avg_bind, Bool.false_or]
  by_cases live : ∃ S key ρ, I.1 = .reshare S key ρ ∧ z.fallen ∩ S ⊆ D
  swap
  · refine av_le _ fun T _ => av_le _ fun v _ => av_le _ fun y hy => le_trans ?_ zero_le
    have fl : y.2.fallen = z.fallen := congrArg List.toFinset (landed_keeps hy).1
    refine (chance_dead ⟨I, at' hy, fun S key ρ ht => .inl fun x => live ⟨S, key, ρ, ht, fl ▸ x⟩⟩ _ _).trans_eq (if_neg ?_)
    rw [decide_eq_true_eq]
    rintro ⟨J, hJ, S, key, ρ, ht, ins, -⟩
    obtain rfl : I = J := Option.some.inj ((at' hy).symm.trans hJ)
    exact live ⟨S, key, ρ, ht, fl ▸ ins⟩
  obtain ⟨S, key, ρ, ht, ins⟩ := live
  have H : Setting D I S key ρ := ⟨hG, hD, ht, task_of hI ▸ (@World.FineF.task G (Bad.of z.fallen) _ _ _ _ (@World.TidyF.runs G (Bad.of z.fallen) _ _ tidy.tidy c a ha)).1⟩
  refine le_trans (le_of_eq ((av_const (unif Coin) _).symm.trans (congrArg (avg (unif Coin)) (funext fun e =>
    (Moulin.Base.mean_flat_add (lift D e I.1) _).symm)))) ?_
  refine le_trans (le_of_eq (av_comm ..)) (av_le _ fun T _ => ?_)
  refine le_trans (le_of_eq (av_comm ..)) (av_le _ fun v hv => ?_)
  have cl := (undrawn (D := D) (e := 0) good ht new').2
  have step (e : Coin) := (landed_same (w := bumpW D I e { z.w with tables := (I, T) :: z.w.tables }) (undrawn (e := e) good ht new').1 ..).symm.trans
    (landed_bump (g := g) (e := e) (v := v) H tidy ins ha hP (mem T) List.mem_cons_self)
  simp only [← bumpW_new new', step, av_map]
  refine le_trans (le_of_eq (av_comm ..)) (av_le _ fun y hy => ?_)
  have went : Went g z y.2 := .reply c r p a P _ v y ha hP (mem T) hv hy
  have fl : y.2.fallen = z.fallen := congrArg List.toFinset (landed_keeps hy).1
  have sh : Shut g D I S y.2 := ⟨good.step hG went, mem_of_session (at' hy), fl ▸ ins, landed_closed H cl y hy⟩
  refine le_trans (av_mono _ fun e _ => le_of_eq ?_) (family H hD' (κ y.1) y.2 sh (at' hy))
  rw [decide_eq_false (no_hit ht (session_bump.trans (at' hy)) sh.closed)]

theorem before (hG : G.Fit) (hD : G.Bears D) (hD' : G.Bears D') (A : Prog (Act G) Act.Reply α) : ∀ z, Good g z → z.w.tables.length ≤ k →
    chance g D D' k A z false ≤ 1 / 2 ^ 690 := by
  induction A with
  | ret a => exact fun z _ _ => chance_ret a ▸ zero_le
  | draw q κ ih => exact fun z good hk => chance_draw q κ false ▸ av_le _ fun b _ => ih b z good hk
  | ask x κ ih =>
    intro z good hk
    by_cases h : z.w.tables.length = k ∧ ∃ I, Draws' z x I
    · obtain ⟨e, I, h⟩ := h
      exact drawing hG hD hD' good e h κ
    rw [chance_ask]
    refine av_le _ fun y hy => ?_
    have hk' : y.2.w.tables.length ≤ k := by
      rcases plays_tables hy with e | ⟨I, T, d, e⟩ <;> rw [e]
      · exact hk
      · exact Nat.succ_le_of_lt (lt_of_le_of_ne hk fun e => h ⟨e, I, d⟩)
    rw [decide_eq_false fun ⟨I, hI, _⟩ => by rw [session_none hk'] at hI; cases hI]
    exact ih y.1 y.2 (good.step hG (went_of hy)) hk'

theorem hit_rare (hG : G.Fit) (k : ℕ) (hD : G.Bears D) (hD' : G.Bears D') (A : Prog (Act G) Act.Reply α) :
    Hop.val (flagBy (Hit k D D') (realHost g)) (fun _ z => if z.2 then 1 else 0) A ((.init, ()), false) ≤ 1 / 2 ^ 690 :=
  before hG hD hD' A _ good_init (Nat.zero_le _)
end MoulinMajority.Adaptive.Apart
