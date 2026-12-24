import MoulinHelped.LateNames.Main
import MoulinHelped.LateNames.More.Statement
import MoulinHelped.Proof.Tight
/-! # Key consistency and stored shares with late names -/
open Common.Hop
noncomputable section
namespace MoulinHelped.LateNames.Consistent
open MoulinMajority
set_option exponentiation.threshold 700
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Later (fine_of_mem task_of_rid mate_of_passed)
open scoped ENNReal
variable {G : Setup} {w : World G} {x : Move G}

/-- In a session where a party has passed the commit point, no run takes late names. -/
theorem keepAt_late (hG : G.Ok) (hw : w.Sane Task.plan) (d : Transcript G) : (w.late Task.plan x).keepAt d = w.keepAt d := by
  funext j
  unfold World.keepAt
  rw [late_committed]
  have := find_renames (late_forall (ρ := Task.plan) (x := x) (w := w)) (fun b => decide (b.transcript.sid = d.sid ∧ b.result.isSome))
    fun a b r => by rw [r.transcript, r.result]
  rcases e : w.runs.find? fun b => decide (b.transcript.sid = d.sid ∧ b.result.isSome) with _ | a <;> rw [e] at this <;>
    simp only [e] <;> generalize (w.late Task.plan x).runs.find? _ = u at this <;> cases this
  · rfl
  rename_i b r
  simp only [Option.bind_some, r.result]
  rcases k : a.result with _ | κ
  · rfl
  show κ.out j _ + _ = κ.out j _ + _
  refine congrArg (· + _) (congrArg (κ.out j) ?_)
  have p := List.find?_some e
  rw [decide_eq_true_eq] at p
  have ma := List.mem_of_find?_eq_some e
  rcases m : w.peerRun d j with _ | c
  · have := late_peer (ρ := Task.plan) (x := x) (w := w) d j
    rw [m] at this
    unfold World.holds
    rw [m]; generalize (w.late Task.plan x).peerRun d j = u at this; cases this; rfl
  obtain ⟨mc, s1, s2, s3⟩ := mate_spec m
  obtain ⟨n, -, f⟩ := fine_of_mem hw.toTidy mc
  have t : c.transcript.task = a.transcript.task := task_of_rid (s3.trans p.1.symm) s2
  obtain ⟨c', M⟩ := mate_of_passed passed hG (planned G hG) hw ma k (j := j) (by have := f.task.2; rw [t, s1] at this; exact this)
  have : w.peerRun a.transcript j = w.peerRun d j := by simp only [World.peerRun, p.1]
  cases (this.symm.trans M.mate).symm.trans m
  exact holds_named m (by have := M.long.1; have := M.past; omega)
theorem tots_late (hG : G.Ok) (hw : w.Sane Task.plan) (d : Transcript G) : (w.late Task.plan x).tots d = w.tots d := by
  rw [World.tots, keepAt_late hG hw, World.tots]
def lateUp (x : Move G) (z : Upst G) : Upst G := (z.1.late Task.plan x, z.2)
theorem inv_late (hG : G.Ok) {g} {z : Upst G} (h : z.Inv g) : (lateUp x z).Inv g := by
  refine ⟨late_sane h.1, by simpa only [Upst.makes, lateUp, late_committed] using h.2.1, h.2.2.imp_right fun c => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [lateUp, late_committed, tots_late hG h.1] using c.tots
  · simpa only [lateUp, late_committed, tots_late hG h.1, keepAt_late hG h.1] using c.fit
  · simpa only [lateUp, Upst.Pending, late_committed, tots_late hG h.1] using c.zero
  · exact c.well.imp fun _ W => late_well hG W
  · intro no I v e k d u
    obtain ⟨b, m, r⟩ := c.first no I v (by simpa only [lateUp, late_committed] using e) k d u
    obtain ⟨b', m', s⟩ := late_member (ρ := Task.plan) (x := x) m
    exact ⟨b', m', by rwa [s.transcript, s.result]⟩
theorem pot_late (hG : G.Ok) {g} {z : Upst G} (h : z.1.Sane Task.plan) (R) : (lateUp x z).pot g R = z.pot g R := by
  have e : (z.1.late Task.plan x).tots = z.1.tots := funext (tots_late hG h)
  have f (m) : (lateUp x z).Fooled g m ↔ z.Fooled g m := by unfold Upst.Fooled Upst.keyNo lateUp; dsimp only; rw [late_committed, e]
  have l (m) : (lateUp x z).Listed m ↔ z.Listed m := by unfold Upst.Listed Upst.keyNo lateUp; dsimp only; rw [late_committed]
  simp only [Upst.pot, f, l]
theorem plant_late (z : Upst G) (n) : lateUp x (z.plant n) = (lateUp x z).plant n := by cases x <;> rfl
theorem family (g) (A : Adversary G Unit) (ok : G.Ok) (good : G.maxKeys = 0 ∨ Up.Good g) :
    afterL g A (fun s => s.BrokenAt g ∧ ¬ s.Split) ≤ G.maxKeys * (3 / 2 ^ 148) := by
  have lost : UpLost G g := upLost g
  have inv (x : Move G) (z : Upst G) (a : ℕ → Omega) (hz : Upst.Inv g z) (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
      ∀ r ∈ (upStep0 g x (z.plant a)).support, Upst.Inv g r.2 :=
    Key.inv_kept keeps planned passed parts fronts_holds firsts_holds kept_holds ok x z a hz ha
  have hk : Key.KP.HkReply G g := fun z hz c r p a k hc hh => Key.SW.hk_reply hz.1 a k hc hh
  have rest : MovesRest G g := ⟨fun x z a n m hz hl h hn => Key.KP.reveal_commutes g Key.wellLate ok x z a n m hz hl h hn, inv,
    fun x z a m hz hl h => Key.reveal_listed ok a hz hl h, fun x z a m hz hl h => Key.reveal_settled ok a hz hl h⟩
  have one (x : Move G) (z : Upst G) (F : x.Reply × Upst G → ℝ≥0∞) (hz : z.Inv g) (hv : ∀ a (y : Upst G), y.2.2 = true → F (a, y) = 0)
      (hF : ∀ a z', Upst.Inv g z' → avg (unif (Fin G.maxKeys → Omega)) (fun n => F (a, z'.fam G.maxKeys n)) ≤ z'.pot g G.maxKeys) :
      avg (unif (Fin G.maxKeys → Omega)) (fun n => avg (upStep g x (z.fam G.maxKeys n)) F) ≤ z.pot g G.maxKeys := by
    by_cases hr : Reveals g x z
    · exact famReveal_rest ok good lost rest x z F hz hr hv hF
    have eq' : ∀ n, avg (upStep g x (z.fam G.maxKeys n)) F = avg (upStep0 g x z) fun r => avg (unif Omega) fun ω =>
        F (r.1, r.2.plant (update (fun k => if h : k < G.maxKeys then n ⟨k, h⟩ else 0) z.makes ω)) :=
      fun n => Key.KP.commute_first g Key.wellLate ok hk x z hz hr _ F hv
    simp only [eq']
    rw [Key.avg_comm]
    refine (avg_le_avg fun r hr' => ?_).trans ((avg_le_avg fun r hr' => Key.famKeeps_pot keeps planned passed ok x z hz hr r hr').trans_eq (Key.avg_const _ _))
    have i := inv x z 0 hz (fun m h => absurd rfl h) r (by rw [Key.plant_zero]; exact hr')
    have b := famBelow (g := g) r.2 i; have bz := famBelow (g := g) z hz
    rw [redraw_eq r.2 z.makes (by omega) fun y => F (r.1, y)]
    exact hF r.1 r.2 i
  have := mixedDead (unif (Fin G.maxKeys → Omega)) (h := fun x z => stepL (leftMode g) (tests g) x z)
    (fin := fun a z => payOn g (fun s => s.BrokenAt g ∧ ¬ s.Split) a z.2) (fun z => z.2.2 = true)
    (fun a z d => by simp [payOn, d]) ?dead (fun z n => z.fam G.maxKeys n) (Upst.Inv g)
    (fun z => z.pot g G.maxKeys) ?last (fun x z F hz hv hF => ?step) (A ()) _ (famInit (g := g) kept_holds ok)
  · have e : ∀ n, Upst.fam (G := G) (World.empty, GameState.init.2, false) G.maxKeys n = (World.empty, GameState.init.2, false) := fun _ => rfl
    simp only [e, Key.avg_const] at this
    exact this.trans_eq (pot_init g G.maxKeys)
  case last =>
    intro a z hz
    rw [show (fun n => payOn g (fun s => s.BrokenAt g ∧ ¬ s.Split) a (z.fam G.maxKeys n).2) =
      fun _ => payOn g (fun s => s.BrokenAt g ∧ ¬ s.Split) a z.2 from
        funext fun n => by
          have e1 : (z.fam G.maxKeys n).2.2 = z.2.2 := rfl
          have e2 : (z.fam G.maxKeys n).2.1.BrokenAt g ↔ z.2.1.BrokenAt g := Iff.rfl
          have e3 : (z.fam G.maxKeys n).2.1.Split ↔ z.2.1.Split := Fast.Key.split_plant z _
          simp only [payOn, e1, e2, e3]
          split_ifs <;> rfl, Key.avg_const]
    unfold payOn
    split_ifs with h1 h2
    · exact zero_le
    · obtain ⟨m, hm⟩ := famLast (g := g) keyTested (Key.wellRecs_of passed planned enters_holds) ok z hz ⟨h1, h2.1, h2.2⟩
      rw [Upst.pot, if_pos ⟨m, hm⟩]
      exact le_self_add
    · exact zero_le
  case dead =>
    intro x z d r hr
    obtain ⟨c, y, rfl⟩ | h := peek_or x
    · rw [show stepL (leftMode g) (tests g) (.online (.peek c y)) z = _ from stepP_peek (U := later G g) ..] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact d
    · rw [show stepL (leftMode g) (tests g) x z = _ from stepP_other (U := later G g) _ _ h _] at hr
      exact lost x (lateUp x z) d r hr
  case step =>
    obtain ⟨c, y, rfl⟩ | h := peek_or x
    · refine le_trans (avg_le_avg fun n _ => le_of_eq ?_) (hF (tests g z.2 c y) z hz)
      rw [show stepL (leftMode g) (tests g) (.online (.peek c y)) (z.fam G.maxKeys n) = _ from stepP_peek (U := later G g) ..]
      have pr : tests g (z.fam G.maxKeys n).2 c y = tests g z.2 c y := by
        simp only [tests, State.probed, Upst.fam, Upst.plant, List.getElem?_map]
        cases z.2.1.runs[c]? <;> cases List.lookup c z.2.1.fast.waits <;> rfl
      refine (avg_pure ..).trans ?_
      exact congrArg (fun s => F (s, z.fam G.maxKeys n)) pr
    have e (n) : stepL (leftMode g) (tests g) x (z.fam G.maxKeys n) = upStep g x (lateUp x (z.fam G.maxKeys n)) := stepP_other (U := later G g) _ _ h _
    simp only [e]
    simp only [Upst.fam, plant_late]
    exact (one x (lateUp x z) F (inv_late ok hz) (fun a y d => hv (a, y) d) hF).trans_eq (pot_late ok hz.1 _)
theorem fixed_broken_le (A : Adversary G Unit) (ok : G.Ok) (g : Oracles) (h : G.maxKeys = 0 ∨ Up.Good g) :
    fixed g ((gameLate inconsistent).play A) true ≤ (G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) := by
  have en := engineLate checkSound redrawsLate ((later G g).probe (tests g)) (paid g inconsistent) (A ()) (GameState.init.2, false) ok (endsP G Unit g inconsistent A ok (broken_outer G)).1
  refine (endsLate g _ A).trans_le (((worthLate_probe (U := later G g) ..).symm.trans_le en).trans (add_le_add ((worthLate_probe (U := later G g) ..).trans_le
    (le_trans ?_ (add_le_add (handsSplitL G g A ok) (family g A ok h)))) le_rfl))
  simp only [afterL, worthL, Hop.val, leftMode]
  rw [← avg_add']
  refine avg_le_avg fun r _ => ?_
  simp only [paid, payOn, fixed_broken]
  by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : r.2.2.1.Split <;> simp [l, a, b]
theorem keyConsistent : KeyConsistent := fun G A ok => by
  have e : (gameLate (G := G) inconsistent).chance A = (lazy Ora.law ((gameLate inconsistent).play A) (fun _ => none) true).toReal := by
    have := chance_on Ora.law (pure ((), GameState.init)) (hostLate (modeProbed realHooks fun _ _ _ => pure 0)) (fun a z => inconsistent a z.2) A
    rw [← play_on] at this
    exact this
  set D : ℝ≥0∞ := (G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) with hD
  have bound : lazy Ora.law ((gameLate inconsistent).play A) (fun _ => none) true ≤ D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) := by
    by_cases z : G.maxKeys = 0
    · have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
      have := lazy_le Ora.law ((gameLate inconsistent).play A) (pure false) (pure false) 0 D fun g =>
        (fixed_broken_le A ok g (.inl z)).trans (by rw [zero_mul, zero_add]; exact le_add_self)
      rw [if_pos z, add_zero]
      refine this.trans (le_of_eq ?_)
      rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun]
      simp
    · rw [if_neg z]
      exact Up.rarely _ D fun g good => fixed_broken_le A ok g (.inr good)
  have fin : D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) ≠ ⊤ := by
    split_ifs <;> simp [hD, ENNReal.div_eq_top, ENNReal.mul_eq_top]
  have real := ENNReal.toReal_mono fin bound
  rw [← e] at real
  refine real.trans ?_
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have h := half_le
  by_cases z : G.maxKeys = 0
  · simp only [z, if_true, add_zero, hD, Nat.cast_zero, zero_mul] at real ⊢
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, add_zero,
      zero_div]
    nlinarith
  · have one : (1 : ℝ) ≤ G.maxKeys := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
    simp only [z, if_false, hD]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    nlinarith
open Moulin.Proof.Box MoulinHelped.Fast Shared.Gauss.Tool in
theorem stored : StoredShares := fun G A ok => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : Unit → State G → X Bool := fun _ s => pure (decide (Tight.Apart s)) with hl
  set d : ℝ≥0∞ := G.maxRuns / 2 ^ 336 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((gameLate last).play A) true ≤ 0 * fixed g (pure false : X Bool) true + fixed g (pure false : X Bool) true + d := by
    have hU := (endsP G Unit g last A ok (fun _ _ _ => rfl)).1
    have en := engineLate checkSound redrawsLate ((later G g).probe (tests g)) (paid g last) (A ()) (GameState.init.2, false) ok hU
    have up : upperL g last A ≤ G.maxRuns / 2 ^ 336 := by
      refine le_trans ?_ (handsSplitL G g A ok)
      simp only [upperL, afterL, worthL, Hop.val]
      refine avg_le_avg fun r _ => ?_
      have imp : Tight.Apart r.2.2.1 → r.2.2.1.Split := fun ⟨of, h⟩ => ⟨of, fun ⟨v, a, _, c⟩ => h ⟨v, a, c⟩⟩
      show (if r.2.2.2 = true then 0 else (PMF.pure (decide (Tight.Apart r.2.2.1)) : PMF Bool) true) ≤ payOn g State.Split () r.2.2
      unfold payOn
      by_cases l : r.2.2.2 = true
      · rw [if_pos l]; exact bot_le
      · rw [if_neg l, if_neg l]
        by_cases b : Tight.Apart r.2.2.1
        · rw [if_pos (imp b)]; exact PMF.coe_le_one _ _
        · rw [decide_eq_false b]; simp
    refine (endsLate g _ A).trans_le (((worthLate_probe (U := later G g) ..).symm.trans_le en).trans
      ((add_le_add (((worthLate_probe (U := later G g) ..).trans_le up)) le_rfl).trans ?_))
    exact le_add_self
  have l := lazy_le Ora.law _ _ _ _ _ fix
  have lf : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, mul_zero, zero_add, zero_add] at l
  rw [chance_eq]
  refine (ENNReal.toReal_mono (by rw [hd]; finiteness) l).trans ?_
  rw [hd, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have h := half_le
  nlinarith
end MoulinHelped.LateNames.Consistent
