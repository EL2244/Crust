import Sylvanite.Witness.TagKeyGame
import Sylvanite.Witness.ServerLive
import Sylvanite.Proof.Math.Passwords.ToolsAvg
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Proof.Math.Protocol.PoprfStep
/-!
The tag key is needed. If TagLift hashes one fixed tag, while H1, H2, CHECK and the proof keep the
true tag, then a client that is answered under that tag forges under any other.
-/
open ENNReal
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.TagKey
open Final Final.Model Suite Seeding Bridge Function
open Sylvanite.Comp hiding pure

section typed
variable {S : Suite} (Z : Seeding S) (t₀ t₁ : S.H.Tag)

/-- TagLift hashes `t₀`, whatever the tag. -/
def fix : ∀ q : Z.Q, Z.M (Z.R q)
  | .inl (.inl (.ht kid _)) => ask (Q := Z.Q) (R := Z.R) (.inl (.inl (.ht kid t₀)))
  | q => ask q

/-- H1 and H2 exchange the tags `t₀` and `t₁`. -/
def swap : ∀ q : Z.Q, Z.M (Z.R q)
  | .inl (.inl (.h1 kid t x)) => ask (Q := Z.Q) (R := Z.R) (.inl (.inl (.h1 kid (Equiv.swap t₀ t₁ t) x)))
  | .inl (.inl (.h2 kid t x F)) =>
    ask (Q := Z.Q) (R := Z.R) (.inl (.inl (.h2 kid (Equiv.swap t₀ t₁ t) x F)))
  | q => ask q

def swapQ : Z.Q → Z.Q
  | .inl (.inl (.h1 kid t x)) => .inl (.inl (.h1 kid (Equiv.swap t₀ t₁ t) x))
  | .inl (.inl (.h2 kid t x F)) => .inl (.inl (.h2 kid (Equiv.swap t₀ t₁ t) x F))
  | q => q

def swapR : ∀ q, Z.R (swapQ Z t₀ t₁ q) → Z.R q
  | .inl (.inl (.h1 ..)), r | .inl (.inl (.h2 ..)), r | .inl (.inl (.ht ..)), r
  | .inl (.inl (.hc ..)), r | .inl (.inl (.kid ..)), r | .inl (.inl (.expA _)), r
  | .inl (.inr _), r | .inr _, r => r

theorem out_swap {α} (c : Z.M α) :
    out (unif Z.R) (c.subst (swap Z t₀ t₁)) [] = out (unif Z.R) c [] := by
  have inv : Involutive (swapQ Z t₀ t₁) := by
    rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> simp [swapQ]
  rw [← Pw.out_reindex inv.injective (swapR Z t₀ t₁) ?_ c]
  · congr 2; funext q
    rcases q with ((_ | _ | _ | _ | _ | _) | _) | _ <;> rfl
  · rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> exact PMF.map_id _

/-- The queries that `fix` or `swap` may change. -/
def moved : Z.Q → ℕ
  | .inl (.inl (.ht _ t)) => if t = t₀ then 0 else 1
  | .inl (.inl (.h1 ..)) | .inl (.inl (.h2 ..)) => 1
  | _ => 0

variable {Z t₀ t₁}
theorem fix_eq_swap {α} {c : Z.M α} (h : c.Cost (moved Z t₀) 0) :
    c.subst (fix Z t₀) = c.subst (swap Z t₀ t₁) := by
  rw [h.subst_quiet, h.subst_quiet] <;>
    rintro (((_ | _ | _ | _ | _ | _) | _) | _) e <;> first | rfl | cases e | skip
  obtain rfl : _ = t₀ := by simpa [moved] using e
  rfl

theorem moved_lift {α} {c : S.M α} (h : c.Cost (moved Z t₀ ∘ .inl) 0) : (Z.lift c).Cost (moved Z t₀) 0 := by
  refine Cost.subst (fun q => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | q
  case inl.kid =>
    have a := fun x => Cost.ask (R := Z.R) (w := moved Z t₀) (.inr x)
    exact (a _).bind0 fun _ => (a _).bind0 fun _ => a _
  all_goals exact Cost.ask _

theorem moved_keyGen (s) : (Z.keyGen s).Cost (moved Z t₀) 0 := by
  refine .bind0 (.bind0 (cost_forFin (m := 0) fun _ => Cost.ask _) fun _ =>
    cost_forFin (m := 0) fun _ => Cost.ask _) fun ts => moved_lift (Fresh.cost_firstSome (m := 0) (fun a => .map ?_ _) _)
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  split; swap; · exact .pure _ _
  dsimp only; split_ifs; swap; · exact .pure _ _
  split; swap; · exact .pure _ _
  refine .bind0 (Poprf.cost_liftPk (fun _ => rfl) _) fun r => ?_
  split; swap; · exact .pure _ _
  exact .bind0 (quiet_hash _ rfl) fun _ => .pure _ _

theorem moved_evaluate (sk r) : (Z.lift (S.evaluate sk t₀ r)).Cost (moved Z t₀) 0 := by
  refine moved_lift (.bind0 (quiet_hash _ (if_pos rfl)) fun r => ?_)
  split; swap; · exact .pure _ _
  refine .bind0 (Poprf.cost_liftCl (fun _ => rfl) _) fun r => ?_
  split_ifs; swap; · exact .pure _ _
  refine .map ?_ _
  unfold respond; split_ifs; · exact .pure _ _
  exact .bind0 (quiet_hash _ rfl) fun _ => .pure _ _

theorem prf_fix (kid k x) : (Z.lift (S.prf kid k t₁ x)).subst (fix Z t₀) =
    (Z.lift (S.prf kid k t₀ x)).subst (swap Z t₀ t₁) := by
  simp only [Seeding.lift, prf, Suite.hash, subst_bind, subst_ask, base, fix, swap]
  congr 1; funext r
  split; swap; · rfl
  simp only [subst_bind, subst_ask, base, fix, swap]
  rw [Equiv.swap_apply_left]
  congr 1; funext r
  split_ifs; · rfl
  simp only [subst_map, subst_ask, base, fix, swap]
  rw [Equiv.swap_apply_left]
end typed

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- Strings are passed on; typed queries go through `h`, then to strings. -/
noncomputable def through (h : ∀ q, (C.seeding N).M ((C.seeding N).R q)) :
    ∀ q : TQ C N, Comp Bytes (RB Bytes Block) (TR C N q)
  | .inl b => ask (R := RB Bytes Block) b
  | .inr q => (h q).subst T.β.read

/-- The specification, with `h` applied to every typed hash query of every party. -/
noncomputable abbrev routed (h) := (typed T.W (attempts T.W) T.Good).lower (through T h)

variable (t₀ t₁ : (C.suite N).H.Tag)
/-- The weakened scheme. -/
noncomputable abbrev fixedKey := routed T (fix _ t₀)
/-- The attacker's client. -/
noncomputable abbrev swapped := routed T (swap _ t₀ t₁)

theorem routed_ask : routed T ask = Live.spec T := by
  have : through T ask = T.β.lower := funext fun | .inl _ => rfl | .inr _ => subst_ask ..
  rw [routed, this]; rfl

theorem through_liftR (h) {α} (c : (C.seeding N).M α) :
    (liftR c).subst (through T h) = (c.subst h).subst T.β.read := by
  rw [liftR, subst_subst, subst_subst]; simp only [subst_ask, through]

theorem out_read {α} (c : (C.seeding N).M α) :
    out (unif _) (c.subst T.β.read) [] = out (unif _) c [] := by
  have := T.β.law (liftR c)
  rw [liftR_lower, liftR_raise, run_map, PMF.map_comp] at this
  exact this

theorem exists_liftR {Q Q' R R' α} {c : Comp (Q ⊕ Q') (SumR R R') α}
    (h : c.Cost (Sum.elim (fun _ => 1) fun _ => 0) 0) : ∃ d, c = liftR d := by
  induction c with
  | pure a => exact ⟨.pure a, rfl⟩
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    rcases q with q | q; · simp at h1
    choose d hd using fun r => ih r ((h2 r).mono (by omega))
    exact ⟨.query q d, congrArg _ (funext hd)⟩
  | sample p k ih =>
    choose d hd using fun b => ih b (h.of_sample b)
    exact ⟨.sample p d, congrArg _ (funext hd)⟩

theorem correct_swapped (t xss) : out (unif _) (Omu.correct (swapped T t₀ t₁) t xss) [] =
    out (unif _) (Omu.correct (Live.spec T) t xss) [] := by
  have l : ∀ {α} (c : (C.seeding N).M α), (liftR c : Comp (TQ C N) (TR C N) _).Cost
      (Sum.elim (fun _ => 1) fun _ => 0) 0 := fun c =>
    Cost.subst (w := fun _ => 0) (fun q => Cost.ask (R := TR C N) (Sum.inr q)) (Cost.zero c)
  obtain ⟨d, hd⟩ := exists_liftR (correct_cost (S := typed T.W (attempts T.W) T.Good)
    (fun s => by simp only [Final.typed]; split; exacts [.pure _ _, l _]) (fun _ _ => (l _).map _)
    (fun _ _ _ => (Cost.coin _ _).bind0 fun _ => (l _).map _) (fun _ _ _ => l _)
    (fun | none, _ => .pure _ _ | some _, _ => (l _).map _) (fun _ _ _ _ => l _) t xss)
  rw [← routed_ask, correct_lower, correct_lower, hd, through_liftR, through_liftR, out_read, out_read,
    out_swap, subst_ask_id]

/-- One request under `t₀` gives a valid pair under `t₁`. -/
theorem fixedKey_broken (hW : Injective T.W.tag) (ht : t₁ ≠ t₀) {xs} (hn : xs.Nodup)
    (hl : 0 < xs.length) :
    (Final.rom _ _).run (hon (Omu.correct (Live.spec T) (T.W.tag t₀) [xs])) true ≤
      (fixedKey T t₀).omuAdv
        (Omu.client (swapped T t₀ t₁) (Final.rom _ _) (T.W.tag t₀) (T.W.tag t₁) [xs] 1) := by
  refine le_trans (le_of_eq ?_) (cross_wins (hW.ne ht) hn hl (fun s => ?_) (fun sk r => ?_) fun sk x y => ?_)
  · rw [rom_hon, rom_hon, correct_swapped]
  · simp only [Final.typed]; split; · rfl
    rw [through_liftR, through_liftR, fix_eq_swap]
    refine .bind0 ((moved_keyGen _).map _) fun ⟨_, o⟩ => ?_
    rcases o with _ | _; · exact .pure _ _
    exact .bind0 (Cost.ask _) fun _ => .pure _ _
  · simp only [Final.typed]
    rw [through_liftR, through_liftR, fix_eq_swap]
    refine .map ?_ _
    simp only [wEvaluate, partialInv_left hW]
    cases partialInv T.W.req (Final.cut r)
    exacts [.pure _ _, (moved_evaluate ..).map _]
  · simp only [Final.typed, attempts]
    rw [through_liftR, through_liftR]
    simp only [wPrf, partialInv_left hW, subst_map]
    cases partialInv T.W.input x
    · rfl
    · simp only [prf_fix]

end Sylvanite.Witness.TagKey
