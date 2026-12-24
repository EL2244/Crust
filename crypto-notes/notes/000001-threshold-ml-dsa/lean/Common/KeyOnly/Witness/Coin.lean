import Common.KeyOnly.Proof.Stages
import Common.KeyOnly.Statement.OneMore
/-! # A hidden verdict, and one that shows too early

The signer opens one attempt, and tosses a fair coin when it is asked to finish. Its simulator tosses the coin at the
opening, and writes the hash only on heads. The control shows the coin at the opening, and no factor is enough. -/
noncomputable section
namespace Common.KeyOnly.Witness
open Classical Function
open scoped ENNReal
abbrev Answer : Option Bytes → Type | none => Option Bool | some _ => Option Opened
def single {S : Type} (ν : High → PMF S) : PMF (List High × S) := (unif High).bind fun w => (ν w).map ([w], ·)
theorem allow_single (C : Caps) {S : Type} (ν : High → PMF S) (n : ℕ) :
    C.Allow n (single ν) ↔ n < C.Q ∧ 1 ≤ C.m ∧ ∀ w, unif High w ≤ .ofReal C.ε := by
  refine and_congr_right fun _ => and_congr ⟨fun h => ?_, fun h z hz => ?_⟩ (forall_congr' fun w => ?_)
  · obtain ⟨s, hs⟩ := (ν 0).support_nonempty
    exact (h ([0], s) ((PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _,
      (PMF.mem_support_map_iff ..).2 ⟨s, hs, rfl⟩⟩)).2
  · obtain ⟨w, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact ⟨List.nodup_singleton w, h⟩
  · rw [← mean_ind_true, KeyOnly.mean_map', single, mean_bind, ← mean_ind_eq]
    simp only [KeyOnly.mean_map', mean_const, List.mem_singleton, eq_comm]
@[reducible] def toss : Signer where
  Call := Option Bytes
  State := Option ((Bytes × High) × Option Bool)
  Side := High
  Sim := Unit
  Reply := Answer
  key := ideal Stock.key
  start := none
  step _
    | some m, none => .ask (.attempt m (single PMF.pure)) fun r => .ret (r.map Prod.fst, r.map fun e => ((m, e.2), none))
    | some _, some s => .ret (none, some s)
    | none, none => .ret (none, none)
    | none, some (e, none) => .draw (unif Bool) fun b => .ret (some b, some (e, some b))
    | none, some (e, some b) => .ret (some b, some (e, some b))
  valid _ := True
  simStart := ()
  sim _
    | some _, s => .ret ((none, []), s)
    | none, s => .ret ((none, []), s)
@[reducible] def early : Sparing toss where
  Sim := Option Bool
  Side := Bool × Out
  start := none
  step _
    | some m, none => .ask (.attempt m (single fun _ => unif _)) fun r => .ret (r.map Prod.fst, r.map (·.2.1))
    | some _, some b => .ret (none, some b)
    | none, s => .ret (s, s)
  fix x o := .ret (if x.1 then o.map fun e => (e.1, x.2) else [])
def after (e : Bytes × High) (n : ℕ) (b : Bool) : Option Bool × ℕ × Armed := (some b, n, if b then [e] else [])
def complete : toss.State × ℕ → PMF (Option Bool × ℕ × Armed)
  | (none, n) => .pure (none, n, [])
  | (some (e, none), n) => (unif Bool).map (after e n)
  | (some (e, some b), n) => .pure (after e n b)
theorem defers (C : Caps) (ball) (k : Key) : Defers (detached toss C ball k) (spared C early ball k.pub) complete fun _ => 1 := by
  refine ⟨fun _ => le_rfl, fun x u φ => le_of_eq ?_⟩
  simp only [one_mul]
  rcases x with _ | m <;> rcases u with ⟨_ | ⟨e, _ | b⟩, n⟩
  on_goal 4 =>
    simp only [detached, spared, lawWith, complete, mean_pure, KeyOnly.mean_map', mean_bind, detach, spare]
    by_cases h : C.Allow n (single PMF.pure)
    · rw [if_pos h, if_pos ((allow_single ..).2 ((allow_single ..).1 h))]
      show mean (PMF.bind _ fun z => PMF.bind _ fun y => PMF.pure _) _ =
        mean (PMF.bind _ fun z => PMF.bind _ fun y => PMF.bind _ fun f => PMF.pure _) _
      simp only [single, mean_bind, KeyOnly.mean_map', mean_pure, fixed, Option.map, complete, mean_unif_prod]
      refine mean_congr _ fun w _ => (mean_comm ..).trans (mean_congr _ fun b _ => ?_)
      cases b with
      | false =>
        refine Eq.symm ((mean_congr _ fun o _ => ?_).trans (mean_const (unif Out) _))
        exact mean_congr _ fun y _ => by simp [patch, after]
      | true =>
        refine (mean_unif_congr (Equiv.funUnique (Fin 1) Out) fun o =>
          φ ((some [(w, o)], [(m, [(w, o)])]), after (m, w) (n + 1) true)).trans (mean_congr _ fun o _ => ?_)
        exact ((mean_congr _ fun y _ => by simp [patch, after]).trans (mean_const ..)).symm
    · rw [if_neg h, if_neg fun a => h ((allow_single ..).2 ((allow_single ..).1 a))]
      exact (mean_pure ..).trans ((mean_pure ..).trans (Eq.symm (mean_pure ..)))
  all_goals simp only [detached, spared, lawWith, complete, mean_pure, KeyOnly.mean_map', mean_bind, after]
/-- The premise of the claim on released signatures holds with the factor 2. -/
theorem hidden_coin (C : Caps) : CloseStrict C early (fun st m w => st = some ((m, w), some true)) (fun _ => True)
    (chain [⟨1 / (1 / 2), 1, 0⟩]) := by
  refine (stacked.2.1 ..).2 fun ball k _ => (hidden _ _ _ ⟨_, detached toss C ball k, _, _⟩ ⟨_, spared C early ball k.pub, _, _⟩
    complete (fun _ => 1) (fun _ => False) (1 / 2) 1 0 (by norm_num) one_pos le_rfl (defers C ball k) rfl (by simp)
    (fun a u ⟨w, _, new⟩ _ => ?_) fun _ => by simp).2
  have half : ENNReal.ofReal (1 / 2) ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)
  have sure {t : Option Bool × ℕ × Armed} (h : a.2 ∉ t.2.2) :
      ENNReal.ofReal (1 / 2) ≤ mean (PMF.pure t) fun t => ind (a.1 ∧ a.2 ∉ t.2.2) := by rw [mean_pure, ind_pos ⟨w, h⟩]; exact half
  rw [← mean_ind]
  rcases u with ⟨_ | ⟨e, _ | _ | _⟩, n⟩
  · exact sure List.not_mem_nil
  · refine le_trans (le_of_eq ?_) ((mean_ind_eq (unif Bool) false).ge.trans (le_trans (mean_mono _ fun b _ => ind_mono ?_)
      (Eq.ge (KeyOnly.mean_map' ..))))
    · rw [unif_apply, Fintype.card_bool, one_div, ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    · rintro rfl; exact ⟨w, List.not_mem_nil⟩
  · exact sure List.not_mem_nil
  · exact sure fun h => new (by rw [← List.mem_singleton.1 h])
def shows (_ : Unit) (_ : Bool) : PMF (Bool × Bool) := (unif Bool).map fun b => (b, b)
/-- The reply shows the coin, which the state keeps. The environment claims a win on heads alone, and stops. No attempt
is released, and each win is at a written point. -/
theorem shown_coin (f : ℝ) : ¬ Bounded (R := fun _ : Unit => Bool) ⟨_, shows, false, fun r => r.1 = true⟩
    ⟨_, shows, false, fun r => r.1 = true ∧ r.2 = false⟩ (chain [⟨f, 1, 0⟩]) := fun h => by
  have := h (.ask () .ret)
  simp only [Run.odds, chain, ← mean_ind, lawWith, shows, mean_bind, mean_pure, KeyOnly.mean_map', mean_ind_eq] at this
  rw [(mean_ind_eq_zero ..).2 (by rintro (_ | _) - <;> simp), unif_apply, Fintype.card_bool] at this
  norm_num at this
/-- The verdict and the opened attempt, as a reply that announces a release would hold them. -/
@[reducible] def telling : Signer where
  Call := Option Bytes
  State := Option ((Bytes × High) × Option Bool)
  Side := High
  Sim := Unit
  Reply _ := Option (Bytes × High)
  key := ideal Stock.key
  start := none
  step _
    | some m, none => .ask (.attempt m (single PMF.pure)) fun r => .ret (none, r.map fun e => ((m, e.2), none))
    | none, some (e, none) => .draw (unif Bool) fun b => .ret (if b then some e else none, some (e, some b))
    | _, s => .ret (none, s)
  valid _ := True
  simStart := ()
  sim _ _ s := .ret ((none, []), s)
theorem releases_public : Notes.Public (F := telling)
    ⟨fun | some (e, some true) => [e] | _ => [], fun _ r => r.toList⟩ := by
  refine ⟨rfl, fun k x s => ?_⟩
  rcases x with _ | m <;> rcases s with _ | ⟨e, _ | _ | _⟩ <;> try rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end Common.KeyOnly.Witness
