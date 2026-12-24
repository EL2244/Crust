import MoulinMajority.Proof.All
import MoulinMajority.Proof.Correct.Rounding
open Common.Hop Moulin.Engine
noncomputable section
namespace MoulinMajority.Correct
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {α : Type}

structure Carried (g : Oracles) (Q : State G → List (Crowd G) → Prop) : Prop where
  start : Q GameState.init.2 []
  answer : ∀ w s ds x, Well w g s ds → Q s (w.crowds ds) → ∀ r ∈ (fixed g (State.answer realHooks x s)).support, Well w g r.2 ds → Q r.2 (w.crowds ds)
  enter : ∀ s cs e C, Q s cs → cs[e.runNo]? = some C → C.at e.transcript = 0 → ∀ r ∈ (fixed g (State.enter realHooks e s)).support, r.2.Tidy g cs → Q r.2 cs
  append : ∀ s cs C, (∀ a ∈ s.runs, a.own.1 < cs.length) → Q s cs → Q s (cs ++ [C])
theorem logged_carried : Carried (G := G) g (Logged g) := ⟨nofun, fun _ _ _ x W L r hr W' => logged_answer W.tidy L _ x r hr W'.tidy,
  fun _ _ e _ L _ _ => logged_enter L _ e, fun _ _ _ lt L b hb C hC => L b hb C (by rwa [List.getElem?_append_left (lt b hb)] at hC)⟩
def Inv (g : Oracles) (Q : State G → List (Crowd G) → Prop) (z : St (later G g)) : Prop :=
  z.2.2 = false → ∃ ds, Well z.1 g z.2.1 ds ∧ Q z.2.1 (z.1.crowds ds) ∧ ∀ D ∈ ds, Drawn D
theorem entry_at (hG : G.Ok) {w : World G} {s ds a κ I} (R : Ready w g s ds a κ I) :
    ∃ C, (w.crowds ds)[(w.entryAt I a κ).runNo]? = some C ∧ C.at (w.entryAt I a κ).transcript = 0 := by
  obtain ⟨no, D, v, hD, -, en, len, up, -⟩ := enters_holds G w _ a κ I hG R.well.sane R.well.owes R.run.1 R.run.2.1 R.run.2.2
  obtain ⟨len', -⟩ := Transcript.after_step len up fun h => by have := (Up.owes_get R.well.owes hD).packed h; omega
  rw [en]
  exact ⟨Up.crowdOf w no D, by rw [Up.crowds_get, hD]; rfl, by show a.transcript.afterCommit.past.length - (D.base.afterCommit.past.length + 1) = 0; omega⟩
theorem strict_plain : (strict G g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem added_zero (w : World G) (a : PrepRun G) (κ : PrepResult G) :
    (w.added a κ (w.secrets a κ) 0 + fun _ => Pi.single .wideMask 0 : Party G → OutputShares) = 0 := by
  funext j x
  have p : padOver j (a.transcript.task.parties \ G.corrupt) (fun i => ((0 : Table G) j i, (0 : Table G) i j)) .online = 0 := by
    unfold padOver; split_ifs
    · refine sum_eq_zero fun i _ => ?_
      have : nth ((0 : Table G) j i .online) = 0 := funext fun k => by unfold nth; split <;> rfl
      split_ifs
      · exact this
      · exact neg_eq_zero.2 this
    · rfl
  have m : shiftTo a.transcript.task (w.secrets a κ) (w.secrets a κ) j x = 0 := by unfold shiftTo; split <;> simp
  rw [Pi.add_apply, World.added, p, Pi.single_zero, Pi.single_zero, add_zero, add_zero, m]; rfl
theorem drawn_due (hG : G.Ok) {w : World G} {a κ I} (s : State G) (sane : (w.with I 0).Sane Task.plan) (ha : a ∈ w.runs) (hκ : a.result = some κ)
    (sound : w.Sound Task.plan a.transcript) (P : (w.with I 0).Pays (w.due a κ s)) : Drawn (w.due a κ s) := fun τ hτ => by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have lt := P.told τ hτ
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, a.transcript.task = .batch S key K := by
    change τ < a.transcript.task.attempts at lt
    rcases e : a.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · rw [e] at lt; cases lt
    · exact ⟨_, _, _, rfl⟩
    · rw [e] at lt; cases lt
  obtain ⟨β, i, h⟩ := totals_nonce (w := w.with I 0) hG sane hc hκ ht sound hτ
  refine ⟨β, i, fun k hk => ?_⟩
  have ok := (sane.runs c a hc).task.1
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have at' : (w.due a κ s).base.afterCommit.task = a.transcript.task.afterCommit := Transcript.after_t _
  have core : a.transcript.task.afterCommit.core true = a.transcript.task.core true := by
    by_cases h0 : a.transcript.task.slots = 0
    · rw [Task.after_plain h0]
    · exact (Packed.core_true ⟨hG, ok, h0⟩).2.1
  have ok' : a.transcript.task.afterCommit.Ok := at' ▸ (Up.pays_after hG P).1
  rw [← h k hk, at', (total_fst hG ok' (by rw [Task.after_new, hn]) _ _ _).1, core, World.secrets, if_neg (by simp), (total_fst hG ok hn _ _ _).1]
  refine sum_congr rfl fun j _ => ?_
  show _ * (((w.peerRun a.transcript j).elim 0 _ : OutputShares) (.nonce τ) k).1 = _ * (((w.peerRun a.transcript j).elim 0 _ : OutputShares) (.nonce τ) k).1
  cases w.peerRun a.transcript j with
  | none => rfl
  | some b => simp only [Option.elim, Pi.add_apply, Pi.single_eq_of_ne (show Output.nonce τ ≠ .pad from nofun), Pi.zero_apply, add_zero]; rfl
theorem inv_steady (hG : G.Ok) {Q} (hQ : Carried g Q) : Steady (strict G g) (Inv g Q) := by
  rintro x ⟨w, s, l⟩ h r hr kept
  obtain rfl : l = false := (Glob.step_above hr).2 kept
  obtain ⟨ds, W, L, N⟩ := h rfl
  obtain ⟨k1, k2, k3, k4⟩ := (kept_holds G g hG).2 w s ds W
  replace hr := ((parts G).1 (later G g) _ x w (s, false) strict_plain) ▸ hr
  rw [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨ds, k1 w' F.1 F.2.1, by rw [Up.crowds_congr F.2.1.passed]; exact L, N⟩
  | late y f =>
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    have W' := k4 y _ v hv
    exact ⟨ds, W', hQ.answer _ _ _ y W L v hv W', N⟩
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have R := k2 w' a κ I P
    have sane := P.sane
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim, pw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, u, hu, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    split_ifs at hz R sane with lk
    · cases (PMF.mem_support_pure_iff ..).1 hz
      have W' := ((kept_holds G g hG).2 w' s ds R.well).2.2.1 a κ I _ R v hv
      obtain ⟨C, hC, h0⟩ := entry_at hG R
      exact ⟨ds, W', hQ.enter _ _ _ C (by rw [Up.crowds_congr pw]; exact L) hC h0 v hv W'.tidy, N⟩
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
      by_cases sound : w'.Sound Task.plan a.transcript
      · simp only [strict, mode', sound, not_true, and_false, if_false, Nat.not_lt_zero, exists_false] at hq
        cases name_laws_pure.1 hq
        have R' := R sound (w'.secrets a κ) 0 0
        rw [show (w'.added a κ (w'.secrets a κ) 0 + fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from added_zero w' a κ] at R'
        have W' := ((kept_holds G g hG).2 _ s _ R'.well).2.2.1 a κ I _ R' v hv
        have len : ds.length = w'.committed.length := by rw [pw]; exact W.owes.length_eq
        obtain ⟨C, hC, h0⟩ := entry_at hG R'
        refine ⟨_, W', hQ.enter _ _ _ C ?_ hC h0 v hv W'.tidy, fun D hD => ?_⟩
        · rw [Up.crowds_with len, Up.crowds_congr pw]
          exact hQ.append _ _ _ (fun b hb => by rw [Up.crowds_length]; exact W.lt hb) L
        · rcases List.mem_append.1 hD with hD | hD
          · exact N D hD
          · cases List.mem_singleton.1 hD
            exact drawn_due hG s (sane 0) P.run.1 P.run.2.1 sound (Up.owes_get R'.well.owes List.getElem?_concat_length)
      · simp only [strict, mode', sound, not_false_eq_true, and_self, if_true] at hq
        cases (PMF.mem_support_pure_iff ..).1 hq
        cases kept
theorem inv (hG : G.Ok) {Q} (hQ : Carried g Q) {z : St (later G g)} (h : Reached g z) : Inv g Q z :=
  (inv_steady hG hQ).free h fun _ => ⟨[], (kept_holds G g hG).1, hQ.start, nofun⟩

def drop (z : St (later G g)) : GameState G := (z.1, z.2.1)
theorem val_proj {Q β σ τ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (fin : β → σ → ℝ≥0∞) (π : τ → σ) (hh : ∀ x t, (h' x t).map (fun r => (r.1, π r.2)) = h x (π t)) (p : Prog Q R β) (t : τ) :
    Hop.val h' (fun a t => fin a (π t)) p t = Hop.val h fin p (π t) := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b t)
  | ask x k ih => rw [val_ask, val_ask, ← hh, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
abbrev loose (G : Setup) (g : Oracles) := mode' Task.plan (later G g) false World.ideal 0
theorem loose_step (x : Move G) (z : GameState G) : step Task.plan (loose G g) x (z.1, z.2, false) =
    (fixed g (host (mode realHooks fun _ _ _ => pure 0) x z)).map fun r => (r.1, r.2.1, r.2.2, false) := by
  simp only [step, host, fixed_map, StateT.run]
  rw [(fixHom_carries g).answer Task.plan x z.1]
  simp only [fixHom, PMF.map_comp]
  rfl
theorem strict_drop (x : Move G) (z : St (later G g)) : (step Task.plan (strict G g) x z).map (fun r => (r.1, drop r.2)) =
    fixed g (host (mode realHooks fun _ _ _ => pure 0) x (drop z)) := by
  obtain ⟨w, s, l⟩ := z
  have e := congrArg (PMF.map fun r : x.Reply × St (later G g) => (r.1, drop r.2)) (loose_step (g := g) x (w, s))
  refine Eq.trans ?_ ((e.trans (PMF.map_comp ..)).trans (PMF.map_id _))
  refine (congrArg (PMF.map _) ((parts G).1 (later G g) _ x w (s, l) strict_plain)).trans (Eq.trans ?_ (congrArg (PMF.map _)
    ((parts G).1 (later G g) (loose G g) x w (s, false) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩)).symm)
  refine (PMF.map_bind ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  cases y with
  | said b w' => simp only [MoveOutcome.rest, pure, PMF.pure_map]; rfl
  | late y f => simp only [MoveOutcome.rest, later, PMF.map_comp]; rfl
  | pass w' a κ f =>
    simp only [MoveOutcome.rest]
    cases a.transcript.sid with
    | none => simp only [Option.elim, pure, PMF.pure_map]; rfl
    | some I =>
      simp only [Option.elim]
      split_ifs
      · simp only [pure, PMF.pure_bind, later, PMF.map_comp]; rfl
      · by_cases sound : w'.Sound Task.plan a.transcript
        all_goals
          simp only [strict, loose, mode', sound, not_true, not_false_eq_true, and_false, and_self, if_false, if_true, Nat.not_lt_zero,
            exists_false, Bool.false_eq_true, false_and]
          simp only [pure, StateT.pure, PMF.pure_map, PMF.pure_bind, later, PMF.map_comp]
          rfl
theorem play_strict (last : α → GameState G → X Bool) (A : Adversary G α) : fixed g ((watched last).play A) true =
    Hop.val (step Task.plan (strict G g)) (fun a z => fixed g (last a (drop z)) true) (A ()) (.empty, GameState.init.2, false) := by
  rw [show (watched last).play A = _ from play_on Ora.law _ _ _ A]
  rw [show ∀ (H : (x : Move G) → GameState G → X (x.Reply × GameState G)) (L : α → GameState G → X Bool),
    play (pure ((), (GameState.init : GameState G))) H L A = (A ()).serve H GameState.init >>= fun r => L r.1 r.2 from fun _ _ => rfl]
  exact (fixed_run g _ last (A ()) GameState.init).trans
    (val_proj _ _ (fun a z => fixed g (last a z) true) drop strict_drop (A ()) (.empty, GameState.init.2, false)).symm
theorem lost_le (hG : G.Ok) (A : Adversary G α) : Hop.val (step Task.plan (strict G g)) (fun _ z => if z.2.2 then 1 else 0) (A ())
    (.empty, GameState.init.2, false) ≤ G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) := by
  obtain ⟨hU, he⟩ := ends G α g (fun _ _ => pure true) A hG fun _ _ _ => rfl
  have stop := stops_holds G _ Task.plan (later G g) _ (A ()) (GameState.init.2, false) hG (planned G hG) hU World.ideal
  have one : fixed g ((game fun (_ : α) (_ : State G) => pure true).play A) true = 1 := by
    refine (play_strict (fun _ _ => pure true) A).trans ?_
    simp only [fixed_pure, PMF.pure_apply, if_true, Hop.val]; exact avg_const ..
  replace stop := (he.symm.trans one).symm.trans_le stop
  have sum : worth Task.plan (strict G g) (paid g fun (_ : α) (_ : State G) => pure true) (A ()) (GameState.init.2, false) +
      Hop.val (step Task.plan (strict G g)) (fun _ z => if z.2.2 then 1 else 0) (A ()) (.empty, GameState.init.2, false) = 1 := by
    simp only [worth, Hop.val]
    rw [← avg_add']
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (avg_const _ 1)
    simp only [paid, fixed_pure, PMF.pure_apply]; split_ifs <;> simp
  have fin : worth Task.plan (strict G g) (paid g fun (_ : α) (_ : State G) => pure true) (A ()) (GameState.init.2, false) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (sum ▸ le_self_add)
  exact (ENNReal.add_le_add_iff_left fin).1 (sum.trans_le stop)
theorem reached_ends (p : Prog (Move G) Move.Reply α) : ∀ z, Reached g z → ∀ r ∈ (lawWith (step Task.plan (strict G g)) p z).support, Reached g r.2 := by
  induction p with
  | ret a => intro z h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw q k ih => intro z h r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b z h r hr
  | ask x k ih => intro z h r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ _ (reached_steady x z h y hy) r hr
theorem avg_mul_left' {β : Type} (q : PMF β) (c : ℝ≥0∞) (φ : β → ℝ≥0∞) : avg q (fun a => c * φ a) = c * avg q φ := by
  unfold avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => mul_left_comm ..
theorem chance_le (hG : G.Ok) (last : α → GameState G → X Bool) (A : Adversary G α) (key : Bool)
    (h : ∀ g a z, Reached g z → z.2.2 = false → (key → ¬ z.2.1.BrokenAt g) → fixed g (last a (drop z)) true = 0) :
    (watched last).chance A ≤ checkError G + if key then checkError G + G.maxKeys / 2 ^ 146 else 0 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> A () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((watched last).play A) true ≤
      (if key then 1 else 0) * fixed g ((game inconsistent).play A') true + fixed g (pure false : X Bool) true + d := by
    rw [play_strict, show (game inconsistent).play A' = (watched fun a z => inconsistent a z.2).play A' from rfl, play_strict]
    refine le_trans ?_ (add_le_add le_self_add (lost_le (g := g) hG A))
    simp only [Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_mul_left', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    have := h g r.1 r.2 (reached_ends _ _ .refl r hr)
    have le := PMF.coe_le_one (fixed g (last r.1 (drop r.2))) true
    simp only [fixed_broken, drop] at this le ⊢
    by_cases l : r.2.2.2 <;> by_cases b : r.2.2.1.BrokenAt g <;> cases key <;> simp_all
    exact le.trans le_self_add
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := keyConsistent G A' hG
  rw [chance_eq] at w
  rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg (show ¬ true = false from nofun), add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have hd' : d.toReal ≤ checkError G := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), checkError, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) nb0
  rw [chance_eq]
  cases key
  · simp only [Bool.false_eq_true, if_false, zero_mul, zero_add, add_zero] at l ⊢
    exact (ENNReal.toReal_mono dt l).trans hd'
  · simp only [if_true, one_mul] at l ⊢
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt] at this
    exact this.trans ((add_le_add w hd').trans_eq (add_comm ..))

theorem opens : Opens := fun G A hG => by
  refine (chance_le hG _ A true fun g v z hz kept whole => by_contra fun h => ?_).trans_eq (by simp only [if_true]; ring)
  obtain ⟨p, wt, ok, hp, hw, tk, acc, a, o, H, bad⟩ := fails_spec h
  obtain ⟨ds, W, L, -⟩ := inv hG logged_carried hz kept
  exact bad (signs_of hG W L (glob hG (planned G hG) hz).single (whole rfl) H hp hw tk acc)
theorem rounds : Rounds := fun G A hG => by
  refine (chance_le hG _ A false fun g v z hz kept _ => by_contra fun h => ?_).trans_eq (by simp)
  obtain ⟨p, wt, ok, hp, hw, tk, acc, a, o, H, bad⟩ := fails_spec h
  obtain ⟨ds, W, L, N⟩ := inv hG logged_carried hz kept
  obtain ⟨D, T⟩ := held_tied hG W L H
  exact bad (lifts_of hG W T (glob hG (planned G hG) hz) kept N H.toReady (List.mem_filter.1 (List.mem_filter.1 tk).1).1)
theorem claims : Claims := ⟨assembles, honest, opens, rounds⟩
end MoulinMajority.Correct
