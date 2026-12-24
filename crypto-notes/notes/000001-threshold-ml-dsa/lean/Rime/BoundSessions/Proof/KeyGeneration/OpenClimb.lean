import Rime.BoundSessions.Proof.KeyGeneration.OpenFactor
import Rime.BoundSessions.Proof.KeyGeneration.OpenFrame
import Rime.Proof.KeyGeneration.OpenClimb
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Opening
export Rime.Keygen.Opening (avg_plus hit_key init unit unmade)
end Rime.BoundSessions.Keygen.Opening
noncomputable section
namespace Rime.BoundSessions.Keygen.Opening
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
abbrev ν (T : Signer G) : (z : Low' T) → PMF (Below T z) := laws Ora.law Cell.law
abbrev Held' (T : Signer G) := Box' T × Tab (Below T)
def host (lv : ℕ) (x : Op T) (s : Held' T) : PMF (x.Reply × Held' T) :=
  (lazyT (ν T) (answer C' ld lv x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def final (c : Win) (a : Option Dealt.Output) (s : Held' T) : ℝ≥0∞ := lazy (ν T) (ending c a s.1) s.2 true
theorem boxed_val (lv c) (B : Caller T) : (boxed C' ld lv T c).chance B =
    (avg (unif _) fun x => Hop.val (host C' ld lv) (final c) (B ()) (init x, fun _ => none)).toReal := by
  rw [boxed_eq, chance_on]
  exact congrArg _ ((bind_true ..).trans (congrArg _ (funext fun x => lazy_run ..)))
def Dead (s : Held' T) : Prop := s.1.lost ∧ s.1.won = false
theorem dead_final (c a) (s : Held' T) (d : Dead s) : final c a s = 0 := by simp [final, ending, d.1, d.2, lazy_pure]
theorem dead_stay (lv) (x : Op T) (s : Held' T) (d : Dead s) : ∀ r ∈ (host C' ld lv x s).support, Dead r.2 := by
  have : ∃ p : Low T x.Reply, answer C' ld lv x s.1 = (·, s.1) <$> p := by
    cases x
    · exact ⟨_, rfl⟩
    all_goals exact ⟨pure none, if_pos (.inl d.1)⟩
  obtain ⟨p, e⟩ := this
  intro r hr
  rw [host, e, lazyT_map, PMF.map_comp] at hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact d
def Fresh' (s : Held' T) : Prop := ∀ m V, s.1.made m = none → s.2 (.inr (.draw m V .nonce)) = none
def Made (s s' : Held' T) : Prop := Fresh' s' ∧ s'.1.won = false ∧ s'.1.watched.length = s.1.watched.length + 1 ∧
  (s'.1.si, s'.1.kidded, s'.1.star, s'.1.seen, s'.1.image, s'.1.group) = (s.1.si, s.1.kidded, s.1.star, s.1.seen, s.1.image, s.1.group) ∧
  ∀ z, (∀ m V, z ≠ .inr (.draw m V .nonce)) → s'.2 z = s.2 z
theorem make_step {lv lv' M : ℕ} (l : 2 ≤ lv) (l' : 2 ≤ lv') (e : ℝ≥0∞) (m i pid mine) (s : Held' T) (fr : Fresh' s)
    (few : s.1.watched.length ≤ M) (won : s.1.won = false) (F F' : Option Key × Held' T → ℝ≥0∞) (one : ∀ r, F r ≤ 1)
    (dead : ∀ r, Dead r.2 → F r = 0) (next : ∀ r, Made s r.2 → F r ≤ F' r + (unmade r.2.1 * (M * unit) + e)) :
    avg (host C' ld lv (.make m i pid mine) s) F ≤ avg (host C' ld lv' (.make m i pid mine) s) F' + (unmade s.1 * (M * unit) + e) := by
  obtain ⟨s, U⟩ := s
  simp only [host, answer, refuse, avg_map]
  split_ifs with d
  · rw [lazyT_pure, avg_pure]; exact (dead _ ⟨by simpa [show s.won = false from won] using d, won⟩).le.trans zero_le
  by_cases b : s.made m = none ∧ m < G.W.qRun ∧ pid ∉ s.roots ∧ (∀ p ∈ s.pid, p = pid) ∧ (mine → s.mine = none ∧ i = G.W.h)
  swap
  · simp only [act, must, if_neg b]
    refine (avg_pure ((none, { s with lost := true }), U) _).le.trans ?_
    exact (dead (none, { s with lost := true }, U) ⟨rfl, won⟩).le.trans zero_le
  let s' (lv : ℕ) (r k : Key) : Box' T := { s with
    pid := pid, made := update s.made m (some (i, r)), mine := if mine then m else s.mine
    watched := k :: s.watched, won := s.won || (lv < 13 ∧ k ∈ s.watched) }
  have run (lv) (l : 2 ≤ lv) (F : Option Key × Held' T → ℝ≥0∞) : avg (lazyT (ν T) ((fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$>
      (act C' ld lv s (.make m i pid mine)).run) U) (F ∘ fun r => (r.1.1, r.1.2, r.2)) = avg (unif Key) fun r => avg (unif Key) fun k =>
        F (some k, s' lv r k, update U (.inr (.draw m pid .nonce)) (some k)) := by
    simp only [act, must, if_pos b, drawOf, if_pos l, update_self]
    refine (avg_bind ..).trans (congrArg (avg _) (funext fun r => ?_))
    exact (congrArg (avg · _) (lazyT_ask_none _ (fr m pid b.1))).trans ((avg_bind ..).trans (congrArg (avg _) (funext fun k => by
      show avg (PMF.pure (_, _)) _ = _
      rw [avg_pure]; simp only [s', comp, Option.map_some, Option.getD_some]; congr!)))
  refine (run lv l F).le.trans (le_trans ?_ (add_le_add (run lv' l' F').ge le_rfl))
  have cut (r k) : unmade (s' lv' r k) + 1 = unmade s := by
    have : ({x ∈ range G.W.qRun | (s' lv' r k).made x = none} : Finset ℕ) = ({x ∈ range G.W.qRun | s.made x = none} : Finset ℕ).erase m := by
      ext x; by_cases e : x = m <;> simp [s', e]
    rw [unmade, this]; exact card_erase_add_one (by simp [b.1, b.2.1])
  rw [← avg_const (unif Key) (_ + e), ← avg_plus]
  refine avg_le_avg fun r _ => ?_
  refine (avg_le_avg (F' := fun k => (F' (some k, s' lv' r k, update U (.inr (.draw m pid .nonce)) (some k)) +
    ((unmade s - 1 : ℕ) * (M * unit) + e)) + indB (decide (k ∈ s.watched))) fun k _ => ?_).trans ?_
  · by_cases hk : k ∈ s.watched
    · exact (one _).trans (by simp [indB, hk])
    have same : s' lv r k = s' lv' r k := by simp [s', hk]
    rw [same, ← cut r k, Nat.add_sub_cancel]
    refine (next _ ⟨fun x V hx => ?_, by simp [s', hk, show s.won = false from won], rfl, rfl, fun z hz => update_of_ne (hz _ _) ..⟩).trans le_self_add
    have : x ≠ m := by rintro rfl; simp [s'] at hx
    exact (update_of_ne (by simp [this]) ..).trans (fr x V (by simpa [s', this] using hx))
  · rw [avg_plus, avg_plus, avg_const, add_assoc, ← cut r r, Nat.add_sub_cancel, Nat.cast_succ, add_mul, one_mul, add_right_comm _ (_ * unit)]
    exact add_le_add le_rfl (add_le_add le_rfl (hit_key _ few))
end Rime.BoundSessions.Keygen.Opening
