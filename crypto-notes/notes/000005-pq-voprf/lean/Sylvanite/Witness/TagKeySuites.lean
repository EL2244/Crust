import Sylvanite.Spec.Suite
import Sylvanite.Witness.TagKey
import Sylvanite.Witness.ServerSuites
import Sylvanite.Witness.ClientSuites
import Sylvanite.Proof.Math.Final.ClientSuites
import Sylvanite.Spec.Final.Claims
/-!
Without the tag key the tagged suites lose the one-more game to one request.
-/
open ENNReal
namespace Sylvanite.Witness.TagKey
open Final Final.Model Suites Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (t₀ t₁ : (C.suite N).H.Tag)

/-- The forger: an honest client that hashes its input and output under `t₁`. -/
noncomputable abbrev forger (xs : List Bytes) : Rom.Adv Srv (Srv.Ans ℕ) Scheme.Forgery :=
  Omu.client (swapped T t₀ t₁) Rom (T.W.tag t₀) (T.W.tag t₁) [xs] 1

/-- One key, one request, and at most 2^71 hash calls. -/
def oneRequest : Count := ⟨2 ^ 71, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩

theorem forger_within {b} (h : T.ClientCores b) (hc : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32) (xs) :
    AtServers (forger T t₀ t₁ xs) oneRequest := by
  obtain ⟨cF, hF, k⟩ := h.costs
  have r : ∀ q, (T.β.read q).QBound (2 ^ 32) := fun q => (read_cost _ q).mono (hc q)
  have l : ∀ {α} {c : Comp (TQ C N) (TR C N) α} {n}, c.QBound n →
      (c.subst (through T (swap _ t₀ t₁))).QBound (2 ^ 32 * n) := fun hc =>
    Cost.subst (w := fun _ => 2 ^ 32 * 1) (by
      rintro (b | ((_ | _ | _ | _ | _ | _) | _) | _)
      · exact (Cost.ask _).mono (by norm_num)
      all_goals (simp only [through, swap, subst_ask]; exact r _)) (hc.smul _)
  have c := fun (w : Srv → ℕ) e he => Omu.client_calls (S := swapped T t₀ t₁) (M := Rom) w (e := e) he
    (T.W.tag t₀) (T.W.tag t₁) [xs] 1
  refine ⟨(Omu.client_hashes (fun _ _ => l (k.validate ..)) (fun _ _ _ => l (k.blind ..))
    (fun _ _ => l (k.finalize ..)) ..).mono (by simp only [oneRequest, List.length_singleton]; omega),
    ?_, ?_, c _ 1 fun _ _ => le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact c _ 0 fun _ _ => le_rfl

theorem tag_inj : Function.Injective T.W.tag := fun _ _ e => Subtype.ext (Subtype.ext e)

set_option maxRecDepth 8000

/-- TagLift hashes `t₀` for every tag. A request under `t₀` wins under `t₁`. -/
protected theorem _root_.Sylvanite.SuiteId.fixedKey_won (s : SuiteId) (ht : s.tagged) {t₀ t₁ xs} (ht' : t₁ ≠ t₀) (h : Allowed 1 true (s.setting.W.tag t₀) xs) :
    AtServers (forger s.setting t₀ t₁ xs) oneRequest ∧
    1 - 1 / 2 ^ 70 ≤ (fixedKey s.setting t₀).omuAdv (forger s.setting t₀ t₁ xs) := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h.2.2.1
  refine ⟨forger_within _ _ _ s.clientCores s.small_clientsuites.card _,
    (tsub_le_tsub_left (Live.small_of s.err_le).2.2.1 _).trans (le_trans ?_
      (fixedKey_broken _ _ _ (tag_inj _) ht' (by simp) (by simp)))⟩
  simpa using s.witCorrect (xss := [[x]]) (by simp) (by simpa using s.allowed_tagged ht h)

end Sylvanite.Witness.TagKey
