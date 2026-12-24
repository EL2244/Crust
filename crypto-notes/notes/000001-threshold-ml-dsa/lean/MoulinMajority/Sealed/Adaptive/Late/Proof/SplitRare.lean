import MoulinMajority.Sealed.Adaptive.Late.Proof.Redraw
import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
import MoulinMajority.Adaptive.Proof.Split
/-! # A hit is rare, with late names -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common Apart
open MoulinMajority.Adaptive.Hand (nextOf)
open scoped ENNReal
open Common.Hop (val_ret val_draw val_ask val_le_falls)
set_option exponentiation.threshold 700
variable {G : Setup} {α : Type} {g : Oracles} {D D' S : Finset (Party G)} {I : SessionId G} {key : KeyInfo} {ρ k : ℕ} {e : Apart.Coin}
  {z z' : Stand G} {x : Act G} {l : Ledger G}
attribute [local irreducible] fintypeP fintypeq

/-! ## The names keep the ledger and the family -/
theorem front_late (hG : G.Fit) (F : Front z l) : Front (z.late x) l := by
  have T := late_tidy' (x := x) F.tidy
  rw [late_eq] at T ⊢
  let _ := Bad.of z.fallen
  have same {a : PrepRun G} (ha : a ∈ z.w.runs) (kept : a.result.isSome) : a ∈ (z.w.late Task.plan (naming x)).runs := by
    obtain ⟨c, -, f⟩ := Fallen.fine_of_mem F.tidy.tidy ha
    obtain ⟨b, hb, r⟩ := late_mem (ρ := Task.plan) (x := naming x) ha
    exact r.eq_of (.inr (.inl (Fallen.idle_of_kept f kept))) ▸ hb
  refine ⟨T, F.cm.trans (congrArg _ late_committed.symm), fun y hy => F.zero y (late_committed (ρ := Task.plan) (x := naming x) ▸ hy),
    fun I hI nb => ?_, fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a, ha, κ, kept, sid, len, E⟩ := F.seats I hI nb
    refine ⟨a, same ha (by rw [kept]; rfl), κ, kept, sid, len, fun j hj => ?_⟩
    rw [E j hj, hold_eq sid, hold_eq sid]
    rw [front_task sid] at hj
    obtain ⟨b, m⟩ := F.tidy.tidy.locked (F.tidy.ok hG) ha kept (honest_of hj)
    exact congrArg _ (holds_named m.mate (by have := m.long.1; have := m.past; omega)).symm
  · obtain ⟨ne, k⟩ := F.link a ha
    exact ⟨ne, fun nb => let ⟨b, hb, h⟩ := k nb; ⟨b, same hb h.2.2, h⟩⟩
  · obtain ⟨a, ha, r⟩ := late_mem_back hb
    rw [r.transcript, r.party]; exact F.holds a ha
theorem good_late_split (hG : G.Fit) (h : Good g z) : Good g (z.late x) :=
  let ⟨l, F, B⟩ := h; ⟨l, front_late hG F, by rwa [late_fallen, late_s]⟩
theorem shut_late (hG : G.Fit) (h : Shut g D I S z) : Shut g D I S (z.late x) :=
  ⟨good_late_split hG h.good, by rw [late_w_tables]; exact h.drawn, by rw [late_fallen]; exact h.inside, by rw [late_s]; exact h.closed⟩
theorem bump_late_split : (bump D I e z).late x = bump D I e (z.late x) := by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem session_late : sessionAt (z.late x).w k = sessionAt z.w k := by simp only [sessionAt, late_w_tables]
theorem hit_late : Hit k D D' (z.late x) z' ↔ Hit k D D' z z' := by simp only [Hit, HitAt, late_s]
theorem dead_late_split (h : Dead D k z) : Dead D k (z.late x) := by simpa only [Dead, session_late, late_fallen, late_s] using h

variable (g k D D') in
/-- The chance of a hit, from the state z and the flag b. -/
def chanceL (A : Prog (Act G) Act.Reply α) (z : Stand G) (b : Bool) : ℝ≥0∞ :=
  Hop.val (flagBy (Hit k D D') (lateOf (realHost g))) (fun _ z => if z.2 then 1 else 0) A ((z, ()), b)
theorem flag_avgL (x : Act G) (b : Bool) (φ : x.Reply × (Stand G × Unit) × Bool → ℝ≥0∞) :
    avg (flagBy (Hit k D D') (lateOf (realHost g)) x ((z, ()), b)) φ =
      avg (plays g (z.late x) x) fun y => φ (y.1, (y.2, ()), b || decide (Hit k D D' (z.late x) y.2)) := by
  rw [← flag_avg]; simp only [flagBy, lateOf, hit_late]
theorem chanceL_ask (x : Act G) (κ : x.Reply → Prog (Act G) Act.Reply α) (b : Bool) : chanceL g D D' k (.ask x κ) z b =
    avg (plays g (z.late x) x) fun y => chanceL g D D' k (κ y.1) y.2 (b || decide (Hit k D D' (z.late x) y.2)) := by
  rw [chanceL, val_ask, flag_avgL]; rfl
theorem chanceL_draw {β : Type} (q : PMF β) (κ : β → Prog (Act G) Act.Reply α) (b : Bool) :
    chanceL g D D' k (.draw q κ) z b = avg q fun y => chanceL g D D' k (κ y) z b := val_draw ..
theorem chanceL_ret (a : α) : chanceL g D D' k (.ret a : Prog (Act G) Act.Reply α) z false = 0 := val_ret ..
theorem chanceL_dead (h : Dead D k z) (A : Prog (Act G) Act.Reply α) (b : Bool) : chanceL g D D' k A z b ≤ if b then 1 else 0 := by
  refine (val_le_falls (fun y : (Stand G × Unit) × Bool => if y.2 = true ∨ ¬ Dead D k y.1.1 then 1 else 0) (fun _ y => ?_) (fun x y => ?_) A _).trans ?_
  · split_ifs with h1 h2
    exacts [le_rfl, absurd (.inl h1) h2, zero_le, le_rfl]
  · obtain ⟨⟨y, ⟨⟩⟩, b⟩ := y
    rw [flag_avgL]
    refine av_le _ fun r hr => ?_
    split_ifs with h1 h2
    · rfl
    · push Not at h2
      obtain ⟨d, no⟩ := (dead_late_split h2.2).step (D' := D') (went_of hr)
      simp only [no, d, decide_false, Bool.or_false, not_true, or_false] at h1
      exact absurd h1 h2.1
    all_goals exact zero_le
  · cases b <;> simp [h]

theorem familyL (H : Setting D I S key ρ) (hD' : G.Bears D') (A : Prog (Act G) Act.Reply α) : ∀ z, Shut g D I S z → sessionAt z.w k = some I →
    avg (unif Apart.Coin) (fun e => chanceL g D D' k A (bump D I e z) false) ≤ 1 / 2 ^ 690 := by
  induction A with
  | ret a => exact fun z _ _ => av_le _ fun e _ => chanceL_ret a ▸ zero_le
  | draw q κ ih =>
    intro z sh hk
    simp only [chanceL_draw]
    rw [av_comm]
    exact av_le _ fun b _ => ih b z sh hk
  | ask x κ ih =>
    intro z sh hk
    simp only [chanceL_ask, Bool.false_or, bump_late_split]
    replace sh := shut_late (x := x) H.fit sh
    replace hk := (session_late (x := x)).trans hk
    generalize z.late x = z at sh hk ⊢
    by_cases fall : ∃ j ∈ S \ D, x = .fall j ∧ z.May j
    · obtain ⟨j, hj, rfl, may⟩ := fall
      refine av_le _ fun e _ => av_le _ fun y hy => le_trans ?_ zero_le
      obtain rfl : y = (some ((bump D I e z).history j), (bump D I e z).without j) :=
        ((PMF.mem_support_pure_iff ..).1 hy).trans (if_pos may)
      have out : ¬ ((bump D I e z).without j).fallen ∩ S ⊆ D := fun h => (mem_sdiff.1 hj).2
        (h (mem_inter.2 ⟨by rw [Stand.fallen_without]; exact mem_insert_self .., (mem_sdiff.1 hj).1⟩))
      have hk' : sessionAt ((bump D I e z).without j).w k = some I := session_bump.trans hk
      refine (chanceL_dead ⟨I, hk', fun S' _ _ ht => by cases H.task.symm.trans ht; exact .inl out⟩ _ _).trans_eq (if_neg ?_)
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
      refine le_trans (chanceL_dead ⟨I, by exact hk', fun S' _ _ ht => by cases H.task.symm.trans ht; exact .inr opened⟩ _ _) ?_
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

theorem drawingL (hG : G.Fit) (hD : G.Bears D) (hD' : G.Bears D') (good : Good g z) (hk : z.w.tables.length = k) {x : Act G} (h : Draws' z x I)
    (κ : x.Reply → Prog (Act G) Act.Reply α) :
    (avg (plays g z x) fun y => chanceL g D D' k (κ y.1) y.2 (false || decide (Hit k D D' z y.2))) ≤ 1 / 2 ^ 690 := by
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
  rw [play]
  simp only [avg_bind, Bool.false_or]
  by_cases live : ∃ S key ρ, I.1 = .reshare S key ρ ∧ z.fallen ∩ S ⊆ D
  swap
  · refine av_le _ fun T _ => av_le _ fun v _ => av_le _ fun y hy => le_trans ?_ zero_le
    have fl : y.2.fallen = z.fallen := congrArg List.toFinset (landed_keeps hy).1
    refine (chanceL_dead ⟨I, at' hy, fun S key ρ ht => .inl fun x => live ⟨S, key, ρ, ht, fl ▸ x⟩⟩ _ _).trans_eq (if_neg ?_)
    rw [decide_eq_true_eq]
    rintro ⟨J, hJ, S, key, ρ, ht, ins, -⟩
    obtain rfl : I = J := Option.some.inj ((at' hy).symm.trans hJ)
    exact live ⟨S, key, ρ, ht, fl ▸ ins⟩
  obtain ⟨S, key, ρ, ht, ins⟩ := live
  have H : Setting D I S key ρ := ⟨hG, hD, ht, task_of hI ▸ (@World.FineF.task G (Bad.of z.fallen) _ _ _ _ (@World.TidyF.runs G (Bad.of z.fallen) _ _ tidy.tidy c a ha)).1⟩
  refine le_trans (le_of_eq ((av_const (unif Apart.Coin) _).symm.trans (congrArg (avg (unif Apart.Coin)) (funext fun e =>
    (Moulin.Base.mean_flat_add (lift D e I.1) _).symm)))) ?_
  refine le_trans (le_of_eq (av_comm ..)) (av_le _ fun T _ => ?_)
  refine le_trans (le_of_eq (av_comm ..)) (av_le _ fun v hv => ?_)
  have cl := (undrawn (D := D) (e := 0) good ht new').2
  have step (e : Apart.Coin) := (landed_same (w := bumpW D I e { z.w with tables := (I, T) :: z.w.tables }) (undrawn (e := e) good ht new').1 ..).symm.trans
    (landed_bump (g := g) (e := e) (v := v) H tidy ins ha hP (mem T) List.mem_cons_self)
  simp only [← bumpW_new new', step, av_map]
  refine le_trans (le_of_eq (av_comm ..)) (av_le _ fun y hy => ?_)
  have went : Went g z y.2 := .reply c r p a P _ v y ha hP (mem T) hv hy
  have fl : y.2.fallen = z.fallen := congrArg List.toFinset (landed_keeps hy).1
  have sh : Shut g D I S y.2 := ⟨good.step hG went, mem_of_session (at' hy), fl ▸ ins, landed_closed H cl y hy⟩
  refine le_trans (av_mono _ fun e _ => le_of_eq ?_) (familyL H hD' (κ y.1) y.2 sh (at' hy))
  rw [decide_eq_false (no_hit ht (session_bump.trans (at' hy)) sh.closed)]

theorem beforeL (hG : G.Fit) (hD : G.Bears D) (hD' : G.Bears D') (A : Prog (Act G) Act.Reply α) : ∀ z, Good g z → z.w.tables.length ≤ k →
    chanceL g D D' k A z false ≤ 1 / 2 ^ 690 := by
  induction A with
  | ret a => exact fun z _ _ => chanceL_ret a ▸ zero_le
  | draw q κ ih => exact fun z good hk => chanceL_draw q κ false ▸ av_le _ fun b _ => ih b z good hk
  | ask x κ ih =>
    intro z good hk
    rw [chanceL_ask]
    replace good := good_late_split (x := x) hG good
    rw [← late_w_tables (x := x)] at hk
    generalize z.late x = z at good hk ⊢
    by_cases h : z.w.tables.length = k ∧ ∃ I, Draws' z x I
    · obtain ⟨e, I, h⟩ := h
      exact drawingL hG hD hD' good e h κ
    refine av_le _ fun y hy => ?_
    have hk' : y.2.w.tables.length ≤ k := by
      rcases plays_tables hy with e | ⟨I, T, d, e⟩ <;> rw [e]
      · exact hk
      · exact Nat.succ_le_of_lt (lt_of_le_of_ne hk fun e => h ⟨e, I, d⟩)
    rw [decide_eq_false fun ⟨I, hI, _⟩ => by rw [session_none hk'] at hI; cases hI]
    exact ih y.1 y.2 (good.step hG (went_of hy)) hk'

theorem hit_rareL (hG : G.Fit) (k : ℕ) (hD : G.Bears D) (hD' : G.Bears D') (A : Prog (Act G) Act.Reply α) :
    Hop.val (flagBy (Hit k D D') (lateOf (realHost g))) (fun _ z => if z.2 then 1 else 0) A ((.init, ()), false) ≤ 1 / 2 ^ 690 :=
  beforeL hG hD hD' A _ good_init (Nat.zero_le _)
end MoulinMajority.Adaptive.Late
