import Ogive.Proof.Core.ExactStep
import Rime.Proof.Box.Renyi
/-! # Exact draws, in one step of order 2^14 -/
noncomputable section
namespace Ogive.Core.Exact
open Classical Function Common Common.Hop
open Finset hiding image
open scoped ENNReal
open Rime.Core (xp xp_add xp_mono xp_pow xp_zero)
open Rime.Constants (Good)
variable {ρ : Row} {M : Model ρ} (Λ Λ' : Laws M) (Even : Table → Prop) (w : Start) (n v : ℝ)

abbrev order : ℝ := 2 ^ 14
theorem one_lt : 1 < order := by norm_num
def host (w : Start) (c : Call M) (σ : State M) : P (c.Reply × State M) := (answer Λ w.a.2 w.s c σ).via (base w.g)
def last (w : Start) (o : Bytes × Sig) (σ : State M) : P Bool :=
  σ.key.elim (pure false) fun r => forged (base w.g) (.of w.a (vector w.a.2 w.s r)) σ.placed o
structure Inv (σ : State M) : Prop where
  key : ∀ r ∈ σ.key, Good w.a.2 ∧ M.check r w.s
  need : σ.attempts ≠ [] → σ.key.isSome
  cap : σ.attempts.length ≤ M.cap
  drawn : ∀ k x y u, (k, x, Stage.complete y u) ∈ σ.attempts → ∀ i ∈ M.hidden k, y i ∈ (Λ.nonce w.a.2).support
/-- What an attempt may still cost, where n is the price of its nonces and v that of its verdict. -/
def cost : M.Kind × M.Known × Stage → ℝ
  | (_, _, .tossed) => n + v
  | (_, _, .complete ..) => v
  | _ => 0
def left (σ : State M) : ℝ := (σ.attempts.map (cost n v)).sum + (M.cap - σ.attempts.length) * (n + v)
def weigh (σ : State M) : ℝ≥0∞ := xp ((order - 1) * left n v σ)
variable {Λ Λ' Even w n v} {σ : State M}
theorem left_nonneg (n0 : 0 ≤ n) (v0 : 0 ≤ v) (i : Inv Λ w σ) : 0 ≤ left n v σ := by
  have : (σ.attempts.length : ℝ) ≤ M.cap := by exact_mod_cast i.cap
  refine add_nonneg (List.sum_nonneg fun x hx => ?_) (mul_nonneg (by linarith) (by linarith))
  obtain ⟨⟨k, x, s⟩, -, rfl⟩ := List.mem_map.1 hx
  cases s <;> simp only [cost] <;> linarith
theorem Inv.set (i : Inv Λ w σ) {j k x s} (h : σ.attempts[j]? = some (k, x, s)) (s' : Stage) (l : List Bytes)
    (d : ∀ y u, s' = .complete y u → ∀ i ∈ M.hidden k, y i ∈ (Λ.nonce w.a.2).support) :
    Inv Λ w { σ with attempts := σ.attempts.set j (k, x, s'), placed := l } := by
  refine ⟨i.key, fun _ => i.need fun e => by simp [e] at h, by simpa using i.cap, fun k' x' y u m => ?_⟩
  rcases List.mem_or_eq_of_mem_set m with m | m
  · exact i.drawn _ _ _ _ m
  · cases m; exact d y u rfl
theorem weigh_set {j k x s} (h : σ.attempts[j]? = some (k, x, s)) (s' : Stage) (l : List Bytes) (d : ℝ)
    (e : cost (M := M) n v (k, x, s') + d = cost (M := M) n v (k, x, s)) :
    weigh n v { σ with attempts := σ.attempts.set j (k, x, s'), placed := l } = xp ((order - 1) * (left n v σ - d)) := by
  have := sum_set (f := cost (M := M) n v) h (k, x, s')
  simp only [weigh, left, List.length_set]
  congr 2; linarith
theorem weigh_split (d : ℝ) : xp ((order - 1) * d) * xp ((order - 1) * (left n v σ - d)) = weigh n v σ := by
  rw [← xp_add, weigh]; congr 1; ring

variable {χ : PMF Pair} {h : ℕ} {δp δn δv : ℝ}
theorem step (near : Nearby Λ Λ' χ h δp δn δv) (c : Call M) (i : Inv Λ w σ) (fair : Fair Even w σ.key.isSome c) :
    Step order (host Λ w c σ) (host Λ' w c σ) (fun y => Inv Λ w y.2) (fun y => weigh (h * δn) δv y.2) (weigh (h * δn) δv σ) := by
  have stay (r : c.Reply) : Step order (pure (r, σ)) (pure (r, σ)) (fun y => Inv Λ w y.2) (fun y => weigh (h * δn) δv y.2)
      (weigh (h * δn) δv σ) := Step.pure one_lt i le_rfl
  cases c with
  | hash y =>
    simp only [host, answer, Common.via_map, map_eq_bind, Common.via_bind, Common.via_pure]
    exact Step.first one_lt _ stay
  | deal r =>
    simp only [host, answer, Common.via_pure]
    split_ifs with k
    · exact stay _
    · obtain ⟨g, -, ch⟩ := fair.resolve_left k
      exact Step.pure one_lt ⟨fun r' e => by cases e; exact ⟨g, ch⟩, fun _ => rfl, i.cap, i.drawn⟩ le_rfl
  | toss k =>
    simp only [host, answer, Common.via_ite, Common.via_pure, Common.via_bind, Common.via_sample, map_eq_bind]
    split_ifs with room
    · refine Step.first one_lt _ fun x => Step.pure one_lt ⟨i.key, fun _ => room.1, by simpa using room.2, fun k' x' y u m => ?_⟩ (le_of_eq ?_)
      · rcases List.mem_append.1 m with m | m
        · exact i.drawn _ _ _ _ m
        · cases List.mem_singleton.1 m
      · simp only [weigh, left, List.map_append, List.sum_append, List.length_append, List.map_singleton, List.sum_singleton, cost,
          List.length_singleton]
        congr 2; push_cast; ring
    · exact stay _
  | complete j off =>
    simp only [host, answer]
    rcases e : σ.attempts[j]? with _ | ⟨k, x, _ | _ | _ | _⟩ <;> try exact stay _
    simp only [Common.via_bind, Common.via_sample, Common.via_pure]
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (i.need fun z => by simp [z] at e)
    have cl := near.nonce _ (i.key r hr).1
    have big : xp ((order - 1) * δn) ^ #(M.hidden k) ≤ xp ((order - 1) * (h * δn)) := by
      have : (#(M.hidden k) : ℝ) ≤ h := by exact_mod_cast near.few k
      rw [xp_pow]; refine xp_mono ?_
      have : 0 ≤ (order - 1) * δn := mul_nonneg (by linarith [one_lt]) cl.1
      nlinarith
    rw [← weigh_split (h * δn)]
    refine (Step.draw one_lt ((renyi_hidden one_lt _ cl.2).trans big) _).bind one_lt fun y hy => Step.pure one_lt
      (i.set e _ σ.placed fun y' u z g hg => ?_) (weigh_set e _ σ.placed _ (by simp only [cost]; ring)).le
    cases z
    simpa only [if_pos hg] using Ladder.each_support hy g
  | place j mu =>
    simp only [host, answer]
    rcases hr : σ.key with _ | r
    · exact stay _
    rcases e : σ.attempts[j]? with _ | ⟨k, x, _ | ⟨y, u⟩ | _ | _⟩ <;> try exact stay _
    simp only [Common.via_ite, Common.via_bind, Common.via_sample, Common.via_pure]
    split_ifs
    swap
    · exact stay _
    have pick (u' : Option (Vec 5 ℤ)) := (show Step order ((u'.elim (pure none) (ρ.steer M.f call w.a.2 (vector w.a.2 w.s r) mu u)).via (base w.g))
        ((u'.elim (pure none) (ρ.steer M.f call w.a.2 (vector w.a.2 w.s r) mu u)).via (base w.g)) (fun p => ∀ x ∈ p, Picked ρ M.f x.c)
        (fun _ => weigh (h * δn) δv σ) (weigh (h * δn) δv σ) by
      cases u' with
      | none => exact Step.pure one_lt (fun _ z => by cases z) le_rfl
      | some u' => exact steer_picked one_lt _ _ _ _ _ _ _ _ _)
    refine Step.first one_lt _ fun u' => (pick u').bind one_lt fun p hp => ?_
    have cl : renyi order (p.elim (pure false) fun p => Λ.verdict w.a.2 r w.s k x p.c y) (p.elim (pure false) fun p => Λ'.verdict w.a.2 r w.s k x p.c y) ≤
        xp ((order - 1) * δv) := by
      cases p with
      | none => exact (renyi_self one_lt _).trans_le (xp_zero ▸ xp_mono (mul_nonneg (by linarith [one_lt]) near.verdict.1))
      | some p => exact (near.verdict.2 _ r _ k x _ y (i.key r hr).1 (i.key r hr).2 (hp p rfl) (i.drawn k x y u (List.mem_of_getElem? e))).2
    rw [← weigh_split δv]
    refine (Step.draw one_lt cl _).bind one_lt fun b _ => Step.pure one_lt ?_ ?_
    · rw [← hr]; exact i.set e _ _ fun y' u z => by split at z <;> cases z
    · rw [← hr]; exact (weigh_set e _ _ _ (by split <;> simp only [cost, zero_add])).le
  | release j => simp only [host, answer, Common.via_pure]; exact stay _
theorem runs (near : Nearby Λ Λ' χ h δp δn δv) (n0 : 0 ≤ δn) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (i : Inv Λ w σ) :
    Step order (run Even true (·.key.isSome) (host Λ) last w p σ) (run Even true (·.key.isSome) (host Λ') last w p σ) (fun _ => True) (fun _ => 1)
      (weigh (h * δn) δv σ) := by
  have one {σ : State M} (i : Inv Λ w σ) : 1 ≤ weigh (h * δn) δv σ :=
    xp_zero ▸ xp_mono (mul_nonneg (by linarith [one_lt]) (left_nonneg (by positivity) near.verdict.1 i))
  induction p generalizing σ with
  | ret o => exact (Step.same one_lt _ 1).mono (one i)
  | draw q k ih => exact Step.first one_lt (sample q) fun b => ih b i
  | ask c k ih =>
    simp only [run]
    split_ifs with f
    · exact (step near c i (f trivial)).bind one_lt fun y hy => ih y.1 hy
    · exact Step.pure one_lt trivial (one i)
/-- With no good matrix no deal is fair. -/
theorem runs_zero (near : Nearby Λ Λ' χ h δp δn δv) (bad : ∀ A, ¬ Good A) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (i : Inv Λ w σ)
    (T : Tab fun _ : Bytes => Out) : lazy ro (run Even true (·.key.isSome) (host Λ) last w p σ) T true = 0 := by
  have no : lazy ro (pure false : P Bool) T true = 0 := by show (PMF.pure false) true = 0; simp
  induction p generalizing σ T with
  | ret o =>
    rcases hr : σ.key with _ | r
    · simpa only [run, last, hr, Option.elim] using no
    · exact absurd (i.key r hr).1 (bad _)
  | draw q k ih => exact (bind_true _ _).trans (le_antisymm ((avg_le_avg fun b _ => (ih b i T no).le).trans (avg_const ..).le) zero_le)
  | ask c k ih =>
    simp only [run]
    split_ifs with f
    · rw [lazy_bind, bind_true]
      exact le_antisymm ((avg_le_avg fun y hy => (ih y.1.1 ((step near c i (f trivial) T).1 y hy) y.2
        (by show (PMF.pure false) true = 0; simp)).le).trans (avg_const ..).le) zero_le
    · exact no
end Exact
open Exact Common Common.Hop
theorem exacts : Exacts := by
  intro ρ M Λ Λ' Even χ h δp δn δv B near
  have start0 (w : Start) : Inv Λ w (⟨none, [], []⟩ : State M) := ⟨fun _ e => (by cases e), fun e => absurd rfl e, Nat.zero_le _, fun _ _ _ _ e => by cases e⟩
  by_cases good : ∃ A, Rime.Constants.Good A
  swap
  · have z := onTable_mean Even (RimeCapped.sure Λ.piece) true (⟨none, [], []⟩ : State M) (·.key.isSome) (host Λ) last B
    have z' := z.trans_le ((avg_le_avg fun w _ => (runs_zero near (not_exists.1 good) _ (start0 w) _).le).trans (avg_const ..).le)
    exact le_trans (ENNReal.ofReal_eq_zero.1 (le_antisymm z' zero_le)) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (chance_nonneg _ _) _))
  obtain ⟨A, good⟩ := good
  have n0 := (near.nonce A good).1
  have v0 := near.verdict.1
  have p0 := near.piece.2.2.1
  have first : renyi order (start (RimeCapped.sure Λ.piece)) (start χ) ≤ Rime.Core.xp ((order - 1) * δp) :=
    renyi_bind_right one_lt _ fun _ _ => renyi_bind_right one_lt _ fun _ _ => (renyi_map one_lt ..).trans near.piece.2.2.2
  have all := ((Step.draw one_lt first (weigh (h * δn) δv (⟨none, [], []⟩ : State M))).bind one_lt fun w _ =>
    runs (Even := Even) near n0 (B w.a) (start0 w)).renyi_le one_lt fun _ => none
  rw [weigh, ← Rime.Core.xp_add] at all
  have fin := toReal_apply_le_renyi one_lt (Real.exp_pos _).le all true
  rw [strict, strict, onTable_whole, onTable_whole]
  refine fin.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← Real.exp_mul, Real.exp_le_exp]
  have : 0 ≤ (M.cap : ℝ) * (h * δn + δv) := by positivity
  simp only [left, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, sub_zero, zero_add]
  norm_num; linarith
end Ogive.Core
