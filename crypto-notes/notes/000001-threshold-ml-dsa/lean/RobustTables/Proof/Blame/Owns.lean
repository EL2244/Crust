import RobustTables.Proof.Blame.OwnsCode
import RobustTables.Proof.Sound.Small

/-! # Each order keeps the two records of the ideal run together -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Owning
section Layers
variable {Q₁ Q₂ σ τ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- The steps of a host over the steps below it. -/
def upon (step : (y : Q₂) → τ → R₂ y → τ → Prop) (k : (x : Q₁) → σ → Prog Q₂ R₂ (R₁ x × σ)) (x : Q₁) (w : σ × τ) (r : R₁ x) (w' : σ × τ) : Prop :=
  Path step (k x w.1) w.2 (r, w'.1) w'.2
/-- Each step keeps the record `π`. -/
def Keeping (a : X.Fixed) (π : τ → X.Asked) (step : (y : Q₂) → τ → R₂ y → τ → Prop) : Prop :=
  ∀ x s r s', step x s r s' → Fixed.Holds a (π s) → Fixed.Holds a (π s') ∧ Sub (π s) (π s')
theorem Keeping.upon {a : X.Fixed} {π : τ → X.Asked} {step : (y : Q₂) → τ → R₂ y → τ → Prop} (h : Keeping a π step) (k : (x : Q₁) → σ → Prog Q₂ R₂ (R₁ x × σ)) :
    Keeping a (fun w : σ × τ => π w.2) (upon step k) := fun _ _ _ _ w i =>
  Path.keeps (I := fun s => Fixed.Holds a (π s)) (L := fun s t => Sub (π s) (π t)) (fun _ => Sub.refl _) (fun _ _ _ => Sub.trans) h w i
end Layers

variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C}
variable (C' Q key g) in
/-- A move in the ideal run. -/
abbrev moving (x : Bytes ⊕ X.Move) (v : Ideal X) (r : Two (fun _ => Out) Firm.Move.Reply x) (v' : Ideal X) : Prop := (r, v') ∈ (onMove C' Q key g x v).support
theorem moving_ask {z : X.Early} {v r v'} (h : moving C' Q key g (.inr (.ask z)) v r v') : r = Fixed.early (low g) z := by
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨w, hw, rfl⟩ := mem_fixed_map.1 (show y ∈ (fixed (low g) ((·, v.2) <$> early z)).support from hy)
  exact (Prod.mk.inj e).1.symm.trans (mem_early.1 hw)
theorem peep_early {M z} {w w' : X.Asked × Ideal X} {r} (h : upon (moving C' Q key g) (Firm.peep M) (.inr (.early z)) w r w') :
    r = Fixed.early (low g) z ∧ w'.1 = update w.1 z (some r) := by
  obtain ⟨y, t, k, e, -⟩ := h
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  exact ⟨moving_ask k, e⟩
theorem path_safe {Z σ β : Type} {V : Z → Type} {step : (x : Z) → σ → V x → σ → Prop} {P : β → Prop} {c : Prog Z V β} (k : Safely (fun _ => True) P c) {s b s'}
    (w : Path step c s b s') : P b := by
  induction c generalizing s with
  | ret x => exact w.1 ▸ k
  | draw l c ih => obtain ⟨x, -, w⟩ := w; exact ih x (k x) w
  | ask x c ih => obtain ⟨r, t, -, w⟩ := w; exact ih r (k.2 r) w
theorem keeping_peep (M : Set Item) : Keeping (low g) Prod.fst (upon (moving C' Q key g) (Firm.peep M)) := fun x w r w' h i => by
  have still (e : w'.1 = w.1) : Fixed.Holds (low g) w'.1 ∧ Sub w.1 w'.1 := by rw [e]; exact ⟨i, Sub.refl _⟩
  rcases x with z | x
  · obtain ⟨_, -, e⟩ := path_map.1 h; exact still (Prod.mk.inj e).2
  by_cases e : ∃ z, x = .early z
  · obtain ⟨z, rfl⟩ := e
    obtain ⟨rfl, e⟩ := peep_early h
    rw [e]
    refine ⟨fun y b k => ?_, fun y b k => ?_⟩ <;> by_cases c : y = z
    · subst c; rw [update_self] at k; exact (Option.some.inj k).symm
    · rw [update_of_ne c] at k; exact i y b k
    · subst c; rw [update_self, i y b k]
    · rw [update_of_ne c, k]
  · exact still (path_safe (peep_still M (fun z c => e ⟨z, c⟩) w.1) h)
variable (e : Extras Y C) (F : X.Front) (told : p.Party → Prop) (M : Set Item)
variable (C' Q key g) in
/-- A call of the network, answered by the cheaters of the ideal run. -/
abbrev acting := upon (upon (upon (upon (moving C' Q key g) (Firm.peep M)) (logged (Y := Y))) (feignedActs fun z => pure (e z))) (inside C' e F told)
theorem notes : Notes (low g) (fun w => w.2.2.2.1) (acting C' Q key g e F told M) where
  grow := (((keeping_peep M).upon _).upon _).upon _
  early z s r s' h y hy := by
    obtain ⟨r₁, s₁, ⟨r₂, s₂, ⟨r₃, s₃, h₃, e₃, e₃'⟩, e₂, e₂'⟩, e₁, e₁'⟩ := h
    obtain ⟨-, k⟩ := peep_early h₃
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₁
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₂
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₃
    rw [e₁', e₂', e₃', k, update_self, hy]

variable {Z : Y.Cheats C} {b : Keys Y} {N N' : X.Net (cheats C' Z (extras g) b).σ} {v v' : Ideal X}
/-- The cheaters act under a word. -/
theorem told_after {w : X.Word} {r} (h : Path (moving C' Q key g) (Firm.tell (cheats C' Z (extras g) b) w N) v (r, N') v') (own : Own C' g Z b N) :
    N'.fixed = N.fixed ∧ N'.roots = N.roots ∧ Fixed.Holds (low g) N'.asked ∧ Sub N'.own.1.asked N'.asked ∧ After' N.own.1 N'.own.1 w r := by
  obtain ⟨x, h₁, e⟩ := path_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨y, h₂, e₂⟩ := path_map.1 (path_serve.1 h₁)
  obtain ⟨z, h₃, rfl⟩ := path_map.1 h₂
  have h₄ : Path (acting C' Q key g (extras g) N.own.1.front (toldBy w) N.fixed) (clerk Z w N.own.1) _ _ _ := path_serve.1 (path_serve.1 (path_serve.1 h₃))
  have k := clerk_after (notes _ _ _ _) w _ h₄ own.holds own.asked
  have k' := grows (notes _ _ _ _) h₄ own.holds
  obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  exact ⟨rfl, rfl, k'.1, k.1, k.2⟩
/-- A word that keeps the fixed items and the roots. -/
theorem own_told {w : X.Word} {r} (h : Path (moving C' Q key g) (Firm.tell (cheats C' Z (extras g) b) w N) v r v') (own : Own C' g Z b N)
    (plain : After' N.own.1 r.2.own.1 w r.1 → r.2.own.1.fixed = N.own.1.fixed ∧ r.2.own.1.roots = N.own.1.roots) : Own C' g Z b r.2 := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := told_after (r := r.1) (N' := r.2) h own
  obtain ⟨b₁, b₂⟩ := plain a₅
  exact ⟨by rw [a₁, b₁]; exact own.fixed, a₃, a₄, by rw [a₂, b₂]; exact own.roots⟩
theorem own_aloud {x r} (h : Path (moving C' Q key g) (Firm.aloud (cheats C' Z (extras g) b) x N) v r v') (own : Own C' g Z b N) : Own C' g Z b r.2 := by
  obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
  obtain ⟨y, _, h₂, rfl, -⟩ := path_bind.1 h₁
  exact own_told h₂ own id
theorem own_naming {y r} (h : Path (moving C' Q key g) (Firm.naming (cheats C' Z (extras g) b) y N) v r v') (own : Own C' g Z b N) : Own C' g Z b r.2 := by
  obtain ⟨⟨m, N₁⟩, _, h₁, h₂⟩ := path_bind.1 h
  obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h₂
  obtain ⟨a₁, a₂, a₃, a₄, b₁, b₂⟩ := told_after h₁ own
  refine ⟨?_, a₃, a₄, fun n => ?_⟩
  · show N₁.fixed ∪ _ = N₁.own.1.fixed
    rw [a₁, b₁, own.fixed]
  · show (N₁.roots n).1 = (N₁.own.1.roots n).1 ∧ Sub (N₁.own.1.roots n).2 (N₁.roots n).2
    rw [a₂, b₂]; exact own.roots n
theorem own_making {y r} (h : Path (moving C' Q key g) (Firm.making (cheats C' Z (extras g) b) y N) v r v') (own : Own C' g Z b N) : Own C' g Z b r := by
  cases y with
  | coin n => obtain ⟨x, h', rfl⟩ := path_map.1 h; exact own_aloud h' own
  | _ =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨x', h', rfl⟩ := path_map.1 h₂
    exact own_aloud h' (own_told h₁ own id)
theorem own_fold {β γ : Type} {f : γ × X.Net (cheats C' Z (extras g) b).σ → β → X.Player (γ × X.Net (cheats C' Z (extras g) b).σ)}
    (k : ∀ s y v r v', Path (moving C' Q key g) (f s y) v r v' → Own C' g Z b s.2 → Own C' g Z b r.2) {l : List β} {s r}
    (h : Path (moving C' Q key g) (l.foldlM f s) v r v') (i : Own C' g Z b s.2) : Own C' g Z b r.2 := by
  induction l generalizing s v with
  | nil => obtain ⟨rfl, -⟩ := h; exact i
  | cons y l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s', _, h₁, h₂⟩ := path_bind.1 h
    exact ih h₂ (k _ _ _ _ _ h₁ i)
theorem own_order {x r} (h : Path (moving C' Q key g) (Firm.network C (cheats C' Z (extras g) b) x N) v r v') (own : Own C' g Z b N) : Own C' g Z b r.2 := by
  have still {β γ : Type} {c : X.Player β} {f : β → γ} {r : γ × _} (h : Path (moving C' Q key g) ((fun y => (f y, N)) <$> c) v r v') : Own C' g Z b r.2 := by
    obtain ⟨_, -, rfl⟩ := path_map.1 h; exact own
  rcases x with z | x
  · exact still h
  cases x with
  | key =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨y, _, h₃, rfl, -⟩ := path_bind.1 h₂
    exact own_naming h₃ (own_aloud h₁ own)
  | plus | early | late | hash | pads => exact still h
  | make n =>
    refine own_fold (fun s y v r v' h i => ?_) h own
    obtain ⟨N₁, _, h₃, h₄⟩ := path_bind.1 h
    obtain ⟨t, _, h₅, rfl, -⟩ := path_bind.1 h₄
    exact own_naming h₅ (own_making h₃ i)
  | settle n K =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    have k := own_told h₁ own id
    rcases path_ite.1 h₂ with ⟨-, h₃⟩ | ⟨-, rfl, -⟩
    · obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h₃; exact k
    · exact k
  | round S x =>
    obtain ⟨seen, _, -, h₁⟩ := path_bind.1 h
    obtain ⟨⟨c, N₁⟩, _, h₂, rfl, -⟩ := path_bind.1 h₁
    cases x with
    | lock n =>
      obtain ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃⟩ := told_after h₂ own
      refine ⟨a₁.trans (own.fixed.trans b₁.symm), a₃, a₄, fun n' => ?_⟩
      show (update N₁.roots n _ n').1 = (N₁.own.1.roots n').1 ∧ Sub (N₁.own.1.roots n').2 (update N₁.roots n _ n').2
      rw [b₂, a₂]
      by_cases e : n' = n
      · subst e
        rw [update_self, update_self]
        exact ⟨funext fun j => by dsimp only; split_ifs with m; exacts [rfl, (b₃ j m).symm], a₄⟩
      · rw [update_of_ne e, update_of_ne e]; exact own.roots n'
    | _ => exact own_told h₂ own id
  | notice S x => obtain ⟨_, _, -, h₁⟩ := path_bind.1 h; exact own_told h₁ own id
  | account S c =>
    obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
    obtain ⟨x, _, h₂, h₃⟩ := path_bind.1 h₁
    obtain ⟨_, -, rfl⟩ := path_map.1 h₃
    exact own_told h₂ own id
  | pair j l d ψ ψ' =>
    obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
    obtain ⟨x, _, h₂, rfl, -⟩ := path_bind.1 h₁
    exact own_told h₂ own id
end Owning

theorem owns : Owns := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ own _ hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact Owning.own_order (mem_path.1 hy) own

end RobustTables.Blame
