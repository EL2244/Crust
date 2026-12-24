import LedgerRules.ProfileRefine
import LedgerRules.SafeMeets
import LedgerRules.DesignLaws
import LedgerRules.PackProfiles
/-! PostLaw for profile W (up to a collision of the two shift calls) and for the pool profiles. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
variable (o) in
def postC : FactW W × WitW W → List (Call W)
  | (.l x _, .l w t) => [shC o w.au t x] | (.row x _, .row k t) => [shC o k t x] | _ => []
theorem post_W {op} {a : List (FactW W × WitW W)} {f} (nc : NC o.H (zero o) (a.flatMap (postC o)))
    (hR : ∀ x ∈ a, (RW o P Hs x.1 x.2).isSome) (hp : postFW o P op (a.map (·.1)) = some f) :
    ∃ x s, postW o P op a = some (f, x) ∧ RW o P Hs f x = some s ∧ ∀ y ∈ s, ∃ z ∈ a, y ∈ (RW o P Hs z.1 z.2).getD [] := by
  unfold postFW at hp; split at hp
  · next x v y t e =>
    obtain ⟨⟨_, w1⟩, a, rfl, ⟨⟩, e1⟩ := map_eq_cons_iff.1 e
    obtain ⟨⟨_, w2⟩, rfl, ⟨⟩⟩ := map_eq_singleton_iff.1 e1
    obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hp
    obtain ⟨s0, r1⟩ := Option.isSome_iff_exists.1 (hR _ (.head _))
    obtain ⟨s, r2⟩ := Option.isSome_iff_exists.1 (hR _ (.tail _ (.head _)))
    cases w1 with
    | k => cases r1
    | row => cases r1
    | l => cases w2 with
      | k => cases r2
      | l => cases r2
      | row =>
        obtain ⟨s', r, sub⟩ := strip_sound nc r1 r2 (.head _) (.tail _ (.head _))
        exact ⟨_, s', by simp [postW, postFW], r, fun y m => ⟨_, .tail _ (.head _), by rw [r2]; exact sub m⟩⟩
  · next y g e0 =>
    obtain ⟨⟨_, w⟩, rfl, ⟨⟩⟩ := map_eq_singleton_iff.1 e0
    obtain ⟨f', e, rfl⟩ := Option.map_eq_some_iff.1 hp
    have r := hR _ (.head _)
    cases g with
    | s => cases e
    | d => cases e
    | v => cases w with
      | l => cases r
      | row => cases r
      | k =>
        obtain ⟨x, s, p, q, u⟩ := core_post o P Hs (fun _ => 0) (arch o P Hs) y [(_, _)] f' (forall_mem_singleton.2 r) e
        obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
        exact ⟨.k x, s, congrArg (Option.map _) p, q, fun z m => let ⟨_, a, b⟩ := u z m; ⟨_, .head _, by cases mem_singleton.1 a; exact b⟩⟩
  · cases hp
theorem designW_post (P two K full lt) : PostLaw (designW P two K full Term (symOps lt)) := fun _ _ _ => post_W (nc_sym lt _)
theorem designWf_post (P two K full form lt) : PostLaw (designWf P two K full form Term (symOps lt)) := by
  unfold designWf; split <;> exact fun _ _ _ => post_W (nc_sym lt _)
theorem prof_post {c : Core W} (h : PostLaw c) (cap) : PostLaw (prof o c cap) := h
theorem designP_post (P two K cap) : PostLaw (designP P two K cap W o) := design_post o P two K
end LedgerRules.Safe
#print axioms LedgerRules.Safe.designW_post
