import Aggregate.RandomSet.Statement.OnDemand
import Aggregate.RandomSet.Proof.Bounds
import Aggregate.Proof.LazyShown
/-! The reductions for a random set keep their advantages when they read the table by calls. -/
noncomputable section
namespace Aggregate.RandomSet.OnDemand.Proof
open Classical Common Function Form Finset Aggregate.Lazy.Proof
open Aggregate.Lazy (Pointwise Reader gap)
open Aggregate.Quantum (ans)
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  {E : Pointwise D} {names : F.Sub → List Place} (B : Reader F U) (addr : Γ.PK → Place) (coin : PMF Bool)

theorem shifts_over (hE : E.Lawful) (P : Finset Place) (T) : shifts D P T = fun β => atSet E P β (T β) := by
  have all (l : List Place) (hl : l.Nodup) : (l.map D.shift).prod T = fun β => if β ∈ l then E.bump (T β) else T β := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih h2, hE.2]
      funext β
      by_cases h : β = a
      · subst h; simp [Pointwise.at, h1]
      · simp [Pointwise.at, h]
  rw [shifts, all _ P.nodup_toList]
  simp only [mem_toList, atSet]

theorem tester_on (hE : E.Lawful) (hL : Lazy.Local names) :
    onTable (tester E names B addr coin) = RandomSet.tester B.whole.machine addr coin := by
  funext T₀
  simp only [onTable, tester, RandomSet.tester, Aggregate.bind_eq, pure_eq, Quantum.via_bind, via_inside, inside_closed,
    Lazy.Proof.via_sample, Lazy.Proof.via_ret]
  refine congrArg _ (funext fun keys => congrArg _ (funext fun P => congrArg _ (funext fun s => ?_)))
  rw [run_via B hL _ keys s (T := shifts D P T₀) fun β => by rw [shifts_over hE]; rfl]
  simp only [bind_assoc', ret_bind, via_inside, Lazy.Proof.via_sample, inside_closed]
  refine congrArg _ (funext fun r => ?_)
  rw [(hL _ _ _ fun β hβ => only_eq _ hβ).1]

theorem player_eq (hL : Lazy.Local names) : player names B addr coin = RandomSet.player B.whole.machine addr coin := by
  unfold player RandomSet.player
  congr 1
  funext z _ T s
  simp only [playing, Aggregate.bind_eq, pure_eq, Quantum.via_bind, Lazy.Proof.via_ret]
  rw [run_via B hL _ z.1 s (T := T) fun β => by simp [Lazy.given]]
  simp only [bind_assoc', ret_bind, via_inside, Lazy.Proof.via_call, Lazy.given]

theorem forger_eq [Inhabited Γ.Sig] (hE : E.Lawful) (hL : Lazy.Local names) (u) :
    Γ.euf .closed (RandomSet.forger B.whole.machine addr coin u) = Γ.euf .closed (forger E names B addr coin u) := by
  have e : ∀ A, Γ.euf .closed A = chance _ := fun _ => rfl
  rw [e, e, chance_eq, chance_eq]
  congr 1
  simp only [RandomSet.forger, forger, Aggregate.bind_eq, pure_eq, wp_bind, sample_bind, serve_draw, wp_draw, aside_serve,
    Aggregate.serve_bind, serve_inside, inside_closed, wp_ret, hE.1, Lazy.Proof.tsum_map, Lazy.Proof.unif_prod, forging, Quantum.via_bind,
    via_inside, via_draw, Lazy.Proof.via_ret, ← wp_tsum]
  refine congrArg _ (funext fun k => congrArg _ (funext fun made => ?_))
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => tsum_congr fun P => tsum_congr fun s => ?_
  rw [run_via B hL _ _ s (T := shifts D (insert (addr k.1) P) fun β => E.make x (c β)) fun β => by rw [shifts_over hE]; rfl]
  simp only [Aggregate.serve_bind, wp_bind, serve_ret, wp_ret, Lazy.Proof.via_sample, apply_ite (Prog.via (ans c)),
    Lazy.Proof.via_call, via_inside, ans, mul_left_comm (picks _ _ _ P)]
  refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (funext fun r => ?_)))))
  cases hy : target r.1 (insert (addr k.1) P) _ with
  | none => rfl
  | some y =>
    simp only [Option.elim]
    rw [(hL _ _ _ fun β hβ => only_eq _ hβ).2.2 _ _ _ (RandomSet.Proof.target_spec hy).1.2.1]

variable [Inhabited Γ.Sig]
theorem bound (hE : E.Lawful) {hides} (hh : ∀ test, gap E.make test ≤ hides test) : Bound E names B addr coin hides := by
  intro W n ε hL hc he hn h0 h1
  have := RandomSet.Proof.twoLayer B.whole.machine addr coin W hc h0 h1
  rw [← tester_on B addr coin hE hL, gap_on hE, ← player_eq B addr coin hL,
    sum_congr rfl fun u _ => forger_eq B addr coin hE hL u] at this
  exact this.trans (add_le_add_left (add_le_add (tabled B.whole n ε he hn).1
    (mul_le_mul_of_nonneg_left (add_le_add_left (hh _) _) (RandomSet.Proof.loss_nonneg h0 h1 W U))) _)
theorem twoLayer : TwoLayer E names B addr coin := fun hE => bound B addr coin hE fun _ => le_rfl
theorem lattices : Lattices U addr coin :=
  ⟨fun _ _ B => bound B addr coin (streams_lawful Digest.Main.moduleAgrees) module_hides,
    fun p _ _ B => bound B addr coin family_lawful (family_hides (Digest.Main.familyHides p))⟩

theorem counts : Counts E names B addr coin := by
  refine ⟨fun t L hB => ⟨?_, fun u pk k => ?_, fun keys P s => ?_⟩, fun n => ⟨fun h u pk k => calls_aside _ ?_,
    fun h keys P s => calls_bind (b := 0) (salts B h _ _ _ keys s _ _ _ (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ _ => calls_inside _ _) fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial⟩⟩
  · unfold tester
    simp only [Aggregate.bind_eq, sample_bind]
    exact calls_mono (calls_bind (b := t + L + 0) (calls_inside _ _) fun keys P s => calls_bind (run_calls B hB _ _
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => calls_inside _ _) fun _ _ => trivial) fun _ => trivial) (by omega)
  · unfold forging
    simp only [Aggregate.bind_eq, sample_bind]
    refine calls_mono (calls_bind (b := t + L + 0) (calls_inside _ _) fun made P s => calls_bind (run_calls B hB _ _
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun i m => ?_) fun _ _ => trivial) fun _ => trivial) (by omega)
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_inside _ _
  · exact calls_bind (b := 0) (run_calls B hB _ _ (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => calls_inside _ _)
      fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
  · unfold forging
    simp only [Aggregate.bind_eq, sample_bind]
    refine calls_mono (calls_bind (b := n + 0) (calls_inside _ _) fun made P s => calls_bind (run_parties B h _ _
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun i m => ?_) fun _ _ => trivial) fun _ => trivial) (by omega)
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_mono (calls_inside _ _) (Nat.zero_le _)
end Aggregate.RandomSet.OnDemand.Proof
