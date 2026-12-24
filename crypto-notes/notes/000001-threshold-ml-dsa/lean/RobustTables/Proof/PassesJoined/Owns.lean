import RobustTables.Proof.PassesJoined.OwnsHost

/-! # Each order keeps the two records of the ideal run together -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Owned
open Blame.Owning (upon Keeping path_safe peep_still Sub.refl)
open Backing (Back.refl either mapped safely_talk Shy shy_peer shy_peeping)
open Blame.Watching (safely_via)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C}
variable {Z : J.Cheats C} {b : Keys J.Y} {N N' : X.Net (cheats U w Z (extras g) b).σ} {v v' : Ideal X}
/-- The cheaters act under a word. -/
theorem told_after {x : X.Word} {r} (h : Path (moving U Q key g) (Firm.tell (cheats U w Z (extras g) b) x N) v (r, N') v') (own : Own U w g Z b N) :
    N'.fixed = N.fixed ∧ N'.roots = N.roots ∧ Fixed.Holds (low g) N'.asked ∧ Like N'.own.1.asked N'.asked ∧ After' N.own.1 N'.own.1 x r := by
  obtain ⟨y, h₁, e⟩ := path_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨y', h₂, e₂⟩ := path_map.1 (path_serve.1 h₁)
  obtain ⟨z, h₃, rfl⟩ := path_map.1 h₂
  have h₄ : Path (acting U w Q key g (extras g) N.own.1.front N.own.2.2 (Blame.toldBy x) N.fixed) (clerk Z x N.own.1) _ _ _ :=
    path_serve.1 (path_serve.1 (path_serve.1 (path_serve.1 h₃)))
  have k := clerk_after (notes _ _ _ _ _) x _ h₄ own.holds ⟨own.asked, own.back.1⟩
  have k' := grows (notes _ _ _ _ _) h₄ own.holds
  obtain ⟨⟨x₁, x₂⟩, x₃⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  exact ⟨rfl, rfl, k'.1, k.1, k.2⟩
/-- A word that keeps the fixed items and the roots. -/
theorem own_told {x : X.Word} {r} (h : Path (moving U Q key g) (Firm.tell (cheats U w Z (extras g) b) x N) v r v') (own : Own U w g Z b N)
    (plain : After' N.own.1 r.2.own.1 x r.1 → r.2.own.1.fixed = N.own.1.fixed ∧ r.2.own.1.roots = N.own.1.roots) : Own U w g Z b r.2 := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := told_after (r := r.1) (N' := r.2) h own
  obtain ⟨b₁, b₂⟩ := plain a₅
  exact ⟨by rw [a₁, b₁]; exact own.fixed, a₃, a₄.1, by rw [a₂, b₂]; exact own.roots, a₄.2, by rw [a₂, b₂]; exact own.back.2⟩
theorem own_aloud {x r} (h : Path (moving U Q key g) (Firm.aloud (cheats U w Z (extras g) b) x N) v r v') (own : Own U w g Z b N) : Own U w g Z b r.2 := by
  obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
  obtain ⟨y, _, h₂, rfl, -⟩ := path_bind.1 h₁
  exact own_told h₂ own id
theorem own_naming {y r} (h : Path (moving U Q key g) (Firm.naming (cheats U w Z (extras g) b) y N) v r v') (own : Own U w g Z b N) : Own U w g Z b r.2 := by
  obtain ⟨⟨m, N₁⟩, _, h₁, h₂⟩ := path_bind.1 h
  obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h₂
  obtain ⟨a₁, a₂, a₃, a₄, b₁, b₂⟩ := told_after h₁ own
  refine ⟨?_, a₃, a₄.1, fun n => ?_, a₄.2, fun n => ?_⟩
  · show N₁.fixed ∪ _ = N₁.own.1.fixed
    rw [a₁, b₁, own.fixed]
  · show (N₁.roots n).1 = (N₁.own.1.roots n).1 ∧ Sub (N₁.own.1.roots n).2 (N₁.roots n).2
    rw [a₂, b₂]; exact own.roots n
  · show Back (N₁.roots n).2 (N₁.own.1.roots n).2
    rw [a₂, b₂]; exact own.back.2 n
theorem own_making {y r} (h : Path (moving U Q key g) (Firm.making (cheats U w Z (extras g) b) y N) v r v') (own : Own U w g Z b N) : Own U w g Z b r := by
  cases y with
  | coin n => obtain ⟨x, h', rfl⟩ := path_map.1 h; exact own_aloud h' own
  | _ =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨x', h', rfl⟩ := path_map.1 h₂
    exact own_aloud h' (own_told h₁ own id)
theorem own_fold {β γ : Type} {f : γ × X.Net (cheats U w Z (extras g) b).σ → β → X.Player (γ × X.Net (cheats U w Z (extras g) b).σ)}
    (k : ∀ s y v r v', Path (moving U Q key g) (f s y) v r v' → Own U w g Z b s.2 → Own U w g Z b r.2) {l : List β} {s r}
    (h : Path (moving U Q key g) (l.foldlM f s) v r v') (i : Own U w g Z b s.2) : Own U w g Z b r.2 := by
  induction l generalizing s v with
  | nil => obtain ⟨rfl, -⟩ := h; exact i
  | cons y l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s', _, h₁, h₂⟩ := path_bind.1 h
    exact ih h₂ (k _ _ _ _ _ h₁ i)
theorem own_round {S x r} (h : Path (moving U Q key g) (Firm.network C (cheats U w Z (extras g) b) (.inr (.round S x)) N) v r v') (own : Own U w g Z b N) :
    Own U w g Z b r.2 := by
  obtain ⟨seen, _, -, h₁⟩ := path_bind.1 h
  obtain ⟨⟨c, N₁⟩, _, h₂, rfl, -⟩ := path_bind.1 h₁
  cases x with
  | lock n =>
    obtain ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃⟩ := told_after h₂ own
    refine ⟨a₁.trans (own.fixed.trans b₁.symm), a₃, a₄.1, fun n' => ?_, a₄.2, fun n' => ?_⟩
    · show (update N₁.roots n _ n').1 = (N₁.own.1.roots n').1 ∧ Sub (N₁.own.1.roots n').2 (update N₁.roots n _ n').2
      rw [b₂, a₂]
      by_cases e : n' = n
      · subst e
        rw [update_self, update_self]
        exact ⟨funext fun j => by dsimp only; split_ifs with m; exacts [rfl, (b₃ j m).symm], a₄.1⟩
      · rw [update_of_ne e, update_of_ne e]; exact own.roots n'
    · show Back (update N₁.roots n _ n').2 (N₁.own.1.roots n').2
      rw [b₂, a₂]
      by_cases e : n' = n
      · subst e; rw [update_self, update_self]; exact a₄.2
      · rw [update_of_ne e, update_of_ne e]; exact own.back.2 n'
  | _ =>
    have k := own_told h₂ own id
    exact k
theorem own_make {n r} (h : Path (moving U Q key g) (Firm.network C (cheats U w Z (extras g) b) (.inr (.make n)) N) v r v') (own : Own U w g Z b N) :
    Own U w g Z b r.2 := by
  refine own_fold (fun s y v r v' h i => ?_) h own
  obtain ⟨N₁, _, h₃, h₄⟩ := path_bind.1 h
  obtain ⟨t, _, h₅, rfl, -⟩ := path_bind.1 h₄
  exact own_naming h₅ (own_making h₃ i)
theorem own_settle {n K r} (h : Path (moving U Q key g) (Firm.network C (cheats U w Z (extras g) b) (.inr (.settle n K)) N) v r v') (own : Own U w g Z b N) :
    Own U w g Z b r.2 := by
  obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
  have k := own_told h₁ own id
  rcases path_ite.1 h₂ with ⟨-, h₃⟩ | ⟨-, rfl, -⟩
  · obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h₃; exact k
  · exact k
theorem own_account {S c r} (h : Path (moving U Q key g) (Firm.network C (cheats U w Z (extras g) b) (.inr (.account S c)) N) v r v') (own : Own U w g Z b N) :
    Own U w g Z b r.2 := by
  obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
  obtain ⟨x, _, h₂, h₃⟩ := path_bind.1 h₁
  obtain ⟨_, -, rfl⟩ := path_map.1 h₃
  exact own_told h₂ own id
theorem own_pair {j l d ψ ψ' r} (h : Path (moving U Q key g) (Firm.network C (cheats U w Z (extras g) b) (.inr (.pair j l d ψ ψ')) N) v r v') (own : Own U w g Z b N) :
    Own U w g Z b r.2 := by
  obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
  obtain ⟨x, _, h₂, rfl, -⟩ := path_bind.1 h₁
  exact own_told h₂ own id
theorem own_order {x r} (h : Path (moving U Q key g) (Firm.network C (cheats U w Z (extras g) b) x N) v r v') (own : Own U w g Z b N) : Own U w g Z b r.2 := by
  have still {β γ : Type} {c : X.Player β} {f : β → γ} {r : γ × _} (h : Path (moving U Q key g) ((fun y => (f y, N)) <$> c) v r v') : Own U w g Z b r.2 := by
    obtain ⟨_, -, rfl⟩ := path_map.1 h; exact own
  rcases x with z | x
  · exact still h
  cases x with
  | key =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨y, _, h₃, rfl, -⟩ := path_bind.1 h₂
    exact own_naming h₃ (own_aloud h₁ own)
  | plus | early | late | hash | pads => exact still h
  | make n => exact own_make h own
  | settle n K => exact own_settle h own
  | round S x => exact own_round h own
  | notice S x => obtain ⟨_, _, -, h₁⟩ := path_bind.1 h; exact own_told h₁ own id
  | account S c => exact own_account h own
  | pair j l d ψ ψ' => exact own_pair h own
end Owned

theorem owns : Owns := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ own _ hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact Owned.own_order (Blame.mem_path.1 hy) own

end RobustTables.Passes.Onward
