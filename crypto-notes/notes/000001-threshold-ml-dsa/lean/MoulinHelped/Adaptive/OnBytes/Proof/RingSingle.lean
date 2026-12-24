import MoulinHelped.Adaptive.OnBytes.Single
import MoulinHelped.Proof.ManyKeys.Law
/-! # The hybrid from r challenges to one -/
open Common.Hop Shared.Gauss
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Single
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb MoulinHelped.KemHyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable (K : Kem) (r : ℕ)

abbrev St := (Unit → Common.Dig) × List (Unit × Bytes)
def mix (own : ℕ → Bool) : (x : ManyKeys.Ask Unit) → St → PMF (x.Reply × St)
  | .enc i, s => if s.2.length < r then (unif (Coins × Coins)).map fun c => let y := K.enc (K.gen (s.1 i)).1 c.1
      (some (y.1, if own s.2.length then y.2 else c.2), s.1, s.2 ++ [(i, y.1)]) else .pure (none, s)
  | .dec i ct, s => .pure (if (i, ct) ∈ s.2 then none else some (K.dec (K.gen (s.1 i)).2 ct), s)
variable (D : (Unit → Bytes) → Prog (ManyKeys.Ask Unit) ManyKeys.Ask.Reply Bool)
def hyb (own : ℕ → Bool) : ℝ≥0∞ :=
  avg (unif Common.Dig) fun d => Hop.val (mix K r own) (fun b _ => indB b) (D fun _ => (K.gen d).1) (fun _ => d, [])

theorem chance_many (own : Bool) : (ManyKeys.game K Unit r own).chance D = (hyb K r D fun _ => own).toReal := by
  have m : ManyKeys.gameLaw K r own = mix K r fun _ => own := by
    funext x s
    rcases x with i | ⟨i, ct⟩
    · rfl
    · simp only [mix, ManyKeys.gameLaw]
      by_cases c : (i, ct) ∈ s.2 <;> simp only [c, if_true, if_false]
  rw [ManyKeys.chance_many, m, hyb, ← avg_update ()]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun d => ?_))
  have u {e : DecidableEq Unit} (w : Unit → Common.Dig) : update w () d = fun _ => d := funext fun _ => update_self ..
  simp only [u]
  exact Tool.Hyb.avg_const ..

abbrev Solving := (Bytes × List Bytes) × KemHyb.Held
variable (n : ℕ)
def solving : (x : ManyKeys.Ask Unit) → Solving → PMF (x.Reply × Solving)
  | .enc _, (s, q) => if s.2.length < r then
      if s.2.length = n then .pure (some q.2.1, (s.1, s.2 ++ [q.2.1.1]), q.1, q.2.1, true)
      else (unif (Coins × Coins)).map fun m => let e := K.enc s.1 m.1
        (some (e.1, if n < s.2.length then e.2 else m.2), (s.1, s.2 ++ [e.1]), q)
    else .pure (none, s, q)
  | .dec _ ct, (s, q) => .pure (if ct ∈ s.2 then none else if q.2.2 ∧ ct = q.2.1.1 then none else some (K.dec q.1 ct), s, q)

theorem toOne_step (x : ManyKeys.Ask Unit) (s : Bytes × List Bytes) (t : KemHyb.Held × Tab Nothing) (F : x.Reply × Solving → ℝ≥0∞) :
    Hop.val (Tool.Hyb.both (gameLaw K) (toOne K r n).ν) (fun z t' => F (z.1, (z.2, t'.1))) ((toOne K r n).host x s) t =
      avg (solving K r n x (s, t.1)) F := by
  obtain ⟨q, T⟩ := t
  rcases x with i | ⟨i, ct⟩ <;> dsimp only [toOne, solving]
  · by_cases g : s.2.length < r
    · rw [if_pos g, if_pos g]
      by_cases e : s.2.length = n
      · simp only [if_pos e, val_map, Tool.Hyb.val_ask, Tool.Hyb.both, gameLaw, Tool.Hyb.avg_map, avg_pure, Tool.Hyb.val_ret]
      · simp only [if_neg e, val_map, val_sample, Tool.Hyb.avg_map]
    · rw [if_neg g, if_neg g, val_pure, avg_pure]
  · by_cases g : ct ∈ s.2
    · rw [if_pos g, if_pos g, val_pure, avg_pure]
    · rw [if_neg g, if_neg g]
      simp only [Tool.Hyb.val_ask, Tool.Hyb.both, gameLaw, Tool.Hyb.avg_map, avg_pure, Tool.Hyb.val_ret]

theorem run_toOne (y : Bytes) (q : KemHyb.Held) : Hop.val (gameLaw K) (fun b _ => indB b) ((toOne K r n).run D y) q =
    Hop.val (solving K r n) (fun b _ => indB b) (D fun _ => y) ((y, []), q) := by
  rw [Layer.run, val_aside, val_bind]
  dsimp only [toOne]
  rw [val_pure]
  refine (val_bind ..).trans ?_
  simp only [val_pure]
  exact val_project (h' := solving K r n) (fun s t => (s, t.1)) (fun x s t F => toOne_step K r n x s t F) (fun b _ => indB b) _ _ _

variable {K r n} (p : Prog (ManyKeys.Ask Unit) ManyKeys.Ask.Reply Bool)
def tagged (l : List Bytes) : List (Unit × Bytes) := l.map ((), ·)
theorem tagged_len (l : List Bytes) : (tagged l).length = l.length := List.length_map _
theorem tagged_add (l : List Bytes) (y : Bytes) : tagged l ++ [((), y)] = tagged (l ++ [y]) := by simp [tagged]
theorem tagged_mem (l : List Bytes) (y : Bytes) : ((), y) ∈ tagged l ↔ y ∈ l := by simp [tagged]
theorem after (β : Bool) (d : Common.Dig) {q : KemHyb.Held} (hsk : q.1 = (K.gen d).2) {l : List Bytes} (hlen : n < l.length) (hm : q.2.1.1 ∈ l) :
    Hop.val (solving K r n) (fun b _ => indB b) p (((K.gen d).1, l), q) =
      Hop.val (mix K r (ownAt n β)) (fun b _ => indB b) p (fun _ => d, tagged l) := by
  induction p generalizing l with
  | ret a => simp only [Tool.Hyb.val_ret]
  | draw r f ih => simp only [Tool.Hyb.val_draw]; exact congrArg _ (funext fun b => ih b hlen hm)
  | ask z f ih =>
    have o : ownAt n β l.length = true := by simp [ownAt, hlen]
    rcases z with ⟨⟨⟩⟩ | ⟨⟨⟩, ct⟩ <;> simp only [Tool.Hyb.val_ask, solving, mix, tagged_len, tagged_add, tagged_mem]
    · by_cases c : l.length < r
      · simp only [if_pos c, if_neg hlen.ne', Tool.Hyb.avg_map, o, hlen, if_true]
        exact congrArg _ (funext fun m => ih _ (by simp; omega) (List.mem_append_left _ hm))
      · simp only [if_neg c, avg_pure]; exact ih _ hlen hm
    · simp only [avg_pure]
      by_cases g : ct ∈ l
      · simp only [if_pos g]; exact ih _ hlen hm
      · have hc : ¬ (q.2.2 = true ∧ ct = q.2.1.1) := fun e => g (e.2 ▸ hm)
        simp only [if_neg g, if_neg hc, hsk]; exact ih _ hlen hm
theorem before (β : Bool) (d : Common.Dig) {l : List Bytes} (hlen : l.length ≤ n) :
    avg (unif (Coins × Coins)) (fun c => Hop.val (solving K r n) (fun b _ => indB b) p (((K.gen d).1, l), (start K β (d, c)).2)) =
      Hop.val (mix K r (ownAt n β)) (fun b _ => indB b) p (fun _ => d, tagged l) := by
  induction p generalizing l with
  | ret a => simp only [Tool.Hyb.val_ret, Tool.Hyb.avg_const]
  | draw r f ih => simp only [Tool.Hyb.val_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b hlen)
  | ask z f ih =>
    rcases z with ⟨⟨⟩⟩ | ⟨⟨⟩, ct⟩ <;> simp only [Tool.Hyb.val_ask, solving, mix, tagged_len, tagged_add, tagged_mem]
    · by_cases c : l.length < r
      · by_cases e : l.length = n
        · simp only [if_pos c, if_pos e, avg_pure, Tool.Hyb.avg_map]
          refine congrArg _ (funext fun m => ?_)
          refine (after _ β d (q := ((start K β (d, m)).2.1, (start K β (d, m)).2.2.1, true)) rfl (by simp; omega)
            (List.mem_append_right _ (List.mem_singleton_self _))).trans ?_
          simp only [start, ownAt, e, lt_irrefl, decide_false, decide_true, Bool.false_or, Bool.true_and]
        · have nl : ¬ n < l.length := by omega
          have o : ownAt n β l.length = false := by simp [ownAt]; omega
          simp only [if_pos c, if_neg e, Tool.Hyb.avg_map, nl, o, if_false, Bool.false_eq_true]
          rw [avg_comm]
          exact congrArg _ (funext fun m => ih _ (by simp; omega))
      · simp only [if_neg c, avg_pure]; exact ih _ hlen
    · simp only [avg_pure, start_asked, start_secret, Bool.false_eq_true, false_and, if_false]
      exact ih _ hlen
theorem chance_toOne (K : Kem) (r n : ℕ) (D) (β : Bool) : (K.game β).chance ((toOne K r n).run D) = (hyb K r D (ownAt n β)).toReal := by
  rw [chance_game, avg_prod, hyb]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun d => ?_))
  simp only [run_toOne, start_pk]
  exact before _ β d (l := []) (Nat.zero_le n)
theorem mix_last (K : Kem) (r : ℕ) : mix K r (fun l => decide (r ≤ l)) = mix K r fun _ => false := by
  funext x s
  rcases x with i | ⟨i, ct⟩
  · simp only [mix]
    by_cases c : s.2.length < r
    · simp only [if_pos c, show ¬ r ≤ s.2.length by omega, decide_false]
    · simp only [if_neg c]
  · rfl
end MoulinHelped.Adaptive.OnBytes.Single
namespace MoulinHelped.Adaptive.OnBytes
open Classical Finset MoulinHelped.KemHyb Single
theorem oneChallenge : OneChallenge := fun K r D => by
  have step (n : ℕ) : K.cca ((toOne K r n).run D) =
      |(hyb K r D fun l => decide (n ≤ l)).toReal - (hyb K r D fun l => decide (n + 1 ≤ l)).toReal| := by
    have o1 : (fun l => decide (n ≤ l)) = ownAt n true := funext fun l => by
      by_cases h1 : n < l <;> by_cases h2 : l = n <;> simp [ownAt, h1, h2] <;> omega
    have o2 : (fun l => decide (n + 1 ≤ l)) = ownAt n false := funext fun l => by simp [ownAt]
    rw [o1, o2, Kem.cca, chance_toOne, chance_toOne]
  have last : (hyb K r D fun _ => false) = hyb K r D fun l => decide (r ≤ l) := by rw [hyb, hyb, mix_last]
  have first : (fun _ : ℕ => true) = fun l => decide (0 ≤ l) := funext fun l => by simp
  rw [ManyKeys.cca, chance_many, chance_many, last, first]
  simp only [step]
  rw [← Finset.sum_range_sub' (fun n => (hyb K r D fun l => decide (n ≤ l)).toReal) r]
  exact Finset.abs_sum_le_sum_abs ..
end MoulinHelped.Adaptive.OnBytes
