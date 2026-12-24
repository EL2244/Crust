import SeedEngine.Specified.Proof.CipherHeedsTools
import SeedEngine.Specified.Proof.JoinCallsSet
/-! The solvers depend only on the blocks that the rules ask for. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open Setup.Setting (Serves Gate Look Draw hiddenSets)
open Setup.Proof.Sets (calls_draws)
open Keyed.Proof (Inv Ends.map Ends.map' Ends.via)
open Join JoinSets
namespace Heeding

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}

section Code
variable {Q β : Type} {R : Q → Type} {same : (c : Q) → R c → R c → Prop} {hash : (z : Y.Raw) → Prog Q R (Y.Ans z)}
  {rel : (l : S.short.Label) → S.short.Ans l → S.short.Ans l → Prop} (hh : ∀ z, Heeds same (hash z))
include hh

omit [E.Chosen] in
theorem heeds_code (p : Y.Code β) : Heeds same (p.via hash) :=
  Heeds.via (bad := fun _ => false) (fun z _ => hh z) (Prog.Calls.none p 0)

variable {under : E.H → (l : S.short.Label) → Prog Q R (S.short.Ans l)}

omit [E.Chosen] in
/-- A stream under a label of the engine, and a value that depends on it through the keys and the blocks that are read. -/
theorem heeds_use {j : E.H} {u : E.Use} (hu : Guards same (rel (.inl u)) (fun _ => True) (under j (.inl u))) (f : S.long.Raw u → β)
    (hf : ∀ a a', rel (.inl u) a a' → a.1 = a'.1 ∧ ∀ w, f (w, a.2) = f (w, a'.2)) :
    Heeds same (f <$> stream S hash under j (.inl u)) := by
  refine hu.assoc _ (fun v => pure (f v)) (fun a a' e => ?_) fun a _ => (heeds_code hh _).bind fun _ => trivial
  obtain ⟨κ, p⟩ := a
  obtain ⟨κ', p'⟩ := a'
  obtain ⟨rfl, e₂⟩ : κ = κ' ∧ ∀ w, f (w, p) = f (w, p') := hf _ _ e
  exact (via_map_bind hash (Y.pages _ κ) (·, p) _).trans
    ((congrArg _ (funext fun w => congrArg pure (e₂ w))).trans (via_map_bind hash (Y.pages _ κ) (·, p') fun v => pure (f v)).symm)

omit [E.Chosen] in
/-- A stream under a label of another step. -/
theorem guards_other {j : E.H} {y : E.KeyName × S.Other} (hu : Guards same (rel (.inr y)) (fun _ => True) (under j (.inr y)))
    (keys : ∀ a a', rel (.inr y) a a' → a.1 = a'.1) :
    Guards same (fun r r' : S.long.Out y.2 => r.1 = r'.1 ∧ ∃ κ, rel (.inr y) (κ, r.2) (κ, r'.2)) (fun _ => True)
      (stream S hash under j (.inr y)) := by
  intro γ f h₁ h₂
  refine hu.assoc _ f (fun a a' e => ?_) fun a _ => (heeds_code hh _).bind fun v => h₂ v trivial
  obtain ⟨κ, p⟩ := a
  obtain ⟨κ', p'⟩ := a'
  obtain rfl : κ = κ' := keys _ _ e
  exact (via_map_bind hash (Y.pages _ κ) (·, p) _).trans
    ((congrArg _ (funext fun w => h₁ (w, p) (w, p') ⟨rfl, κ, e⟩)).trans (via_map_bind hash (Y.pages _ κ) (·, p') _).symm)

variable (X : E.Profile) (I : Intake E)
  (read : ∀ x y, X.parse x = some y → ∀ u a a', rel (.inl u) a a' → a.1 = a'.1 ∧
    ∀ w, S.read y.prog u (w, a.2) = S.read y.prog u (w, a'.2) ∧ S.shown y.prog u (w, a.2) = S.shown y.prog u (w, a'.2))
include read

theorem heeds_step (hu : ∀ j l, Guards same (rel l) (fun _ => True) (under j l)) (c : E.Call) {s : E.Real} (hs : Inv X s) :
    Heeds same (step X I S hash under c s) := by
  refine Heeds.via ?_ (taking_ind X I (J := Inv X) (M := fun _ p => p.Calls _ 0) (fun _ _ _ _ _ h => Keyed.Proof.inv_asks h _) hs
    (Keyed.Proof.asks_own hs c) fun _ _ _ _ _ _ _ h => Keyed.Proof.asks_own h _)
  rintro (z | ⟨j, p, u⟩) e
  · exact heeds_code hh _
  · simp only [Sum.elim_inr, decide_eq_false_iff_not, not_or, not_not] at e
    obtain ⟨x, y, hx, rfl⟩ := e.2.2
    exact heeds_use hh (hu j _) _ fun a a' r => ⟨(read x y hx u a a' r).1, fun w => ((read x y hx u a a' r).2 w).1⟩

variable {stored : E.H → P.Id → (l : S.short.Label) → Prog Q R (S.short.Ans l)}
  (hu : ∀ j m l, Guards same (rel l) (fun _ => True) (stored j m l))
include hu

theorem heeds_parties {c : Down S P} (hc : ∀ i m a x, c ≠ .stream i m a x) {s : E.Real} (hs : Inv X s) :
    Heeds same (parties X I hash stored c s) := by
  have from_runs (runs : E.H → Option P.Id) (j l) : Guards same (rel l) (fun _ => True)
      ((runs j).elim (pure (Classical.arbitrary _)) (stored j · l)) := by
    cases runs j
    exacts [Guards.of_heeds trivial trivial, hu j _ l]
  rcases c with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, n, u, r⟩
  · trivial
  · cases c <;> first | trivial | exact heeds_step hh X I read (from_runs r) _ hs
  · simp only [parties, salted]
    split_ifs
    · exact fun _ => (hh _).bind fun _ => trivial
    · trivial
  · exact absurd rfl (hc i m a x)
  · exact (hh z).map _
  · refine Heeds.map _ ?_
    rcases clocked_cases (S := S) (realStage s i n) i u with e | ⟨t, a, -, e⟩ <;> rw [e]
    · trivial
    · obtain ⟨L, g, rfl⟩ := realStage_some a
      obtain ⟨-, -, x, hx⟩ := hs.runs i n L g
      exact heeds_use hh (from_runs r i _) _ fun a a' k =>
        ⟨(read x _ hx u a a' k).1, fun w => congrArg some ((read x _ hx u a a' k).2 w).2⟩
end Code

variable (X : E.Profile) (I : Intake E) (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets) {L : Form S P} {N : Probes L.counter}

variable (L N) in
/-- The relation on streams that the code between the levels hands up. -/
def below : (c : (B ⊕ P.Look) ⊕ Down S P) → Two (Two RB Look.Ans) Down.Ans c → Two (Two RB Look.Ans) Down.Ans c → Prop
  | .inr (.stream _ _ a x), r, r' => r.1 = r'.1 ∧ ∃ n κ, L.Alike N (n, .inr (a, x)) (κ, r.2) (κ, r'.2)
  | _, _, _ => False

/-- The reads under labels of other steps. -/
def isRead : S.Act → Bool
  | .read .. => true
  | _ => false

theorem heeds_gated {A : Joint S P B RB α} (hA : Heeds (L.Unread N) A) : Heeds (below (RB := RB) L N) (gated T A) := by
  refine Heeds.map _ (Heeds.serve (fun c t => ?_) hA _)
  by_cases hc : Top.mark isRead c = false
  · refine Guards.of_heeds (Heeds.of_calls (o := mark isRead) ?_ (by simpa [hc] using gate_mark T isRead (fun _ _ _ => rfl) c t))
      (Heeds.leaves_true _)
    rintro (_ | _ | _ | _ | _ | _ | _) e <;> first | exact fun _ _ => False.elim | cases e
  · obtain ⟨i, a, x, rfl⟩ : ∃ i a x, c = .inr (.stream i a x) := by
      rcases c with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd rfl hc
    rcases gate_top (RB := RB) T (c := .stream i a x) nofun t with ⟨_, e⟩ | ⟨d, f, p, e⟩ <;> rw [e]
    · exact Guards.of_heeds trivial trivial
    · cases p
      exact Guards.ask (R := Two (Two RB Look.Ans) Down.Ans) (.inr (.stream i _ a x)) _ (fun _ _ k => ⟨k, rfl⟩) fun _ => trivial

theorem guards_request (s : P.Func) (j m l) : Guards (onLeft (onLabels (L.Alike N))) (fun a a' => ∃ n, L.Alike N (n, l) a a')
    (fun _ => True) (request T F C s j m l) := by
  unfold request
  split_ifs
  · exact Guards.ask (R := Two (Two Y.Ans fun z : P.Dg × S.short.Label => S.short.Ans z.2) (Draw.Ans P)) (.inl (.inr (_, l))) id
      (fun _ _ k => ⟨_, k⟩) fun _ => trivial
  · refine Guards.of_heeds (Heeds.of_calls (o := Sum.elim (fun _ => true) fun _ => false) ?_
      ((Setup.Proof.Gated.calls_fromRun T F (k := 0) (fun _ => calls_draws _ _ 0) (fun _ _ _ => calls_draws _ _ 0) ..).mono (by simp)))
      (Heeds.leaves_true _)
    rintro (_ | _) e
    · cases e
    · exact fun _ _ => False.elim

variable {β : ℝ} {γ : S.Other → ℝ} (h : L.Spares X N β γ)
include h

theorem guards_both (c) (u : (Z.σ × P.Func) × E.Real) (hs : Inv X u.2) :
    Guards (onLeft (onLabels (L.Alike N))) (fun r r' => below L N c r.1 r'.1 ∧ r.2 = r'.2) (fun r => Inv X r.2.2)
      (both X I T F opens Z C c u) := by
  have hh (z : Y.Raw) : Heeds (onLeft (onLabels (L.Alike N))) (.ask (.inl (.inl z)) .ret : Open S P (Y.Ans z)) :=
    ⟨fun _ _ => False.elim, fun _ => trivial⟩
  rcases c with c | c
  · refine Guards.of_heeds (Heeds.map _ (Heeds.of_calls (o := Sum.elim (fun _ => true) fun _ => false) ?_ (calls_draws _ _ 0)))
      (Ends.map _ fun _ => hs)
    rintro (_ | _) e
    · cases e
    · exact fun _ _ => False.elim
  · by_cases hc : ∀ i m a x, c ≠ .stream i m a x
    · refine Guards.of_heeds (Heeds.map _ (heeds_parties (rel := fun l a a' => ∃ n, L.Alike N (n, l) a a') hh X I
        (fun x y hx w a a' ⟨n, k⟩ => h.read x y hx n w a a' k) (guards_request T F C _) hc hs)) ?_
      refine Ends.map' (P := fun r => Inv X r.2) ?_ fun _ => id
      rw [parties_eq]
      exact Ends.via (inv_code X I hs) _
    · simp only [ne_eq, not_forall, not_not] at hc
      obtain ⟨i, m, a, x, rfl⟩ := hc
      intro δ f h₁ h₂
      simp only [both, parties, bind_map_left]
      exact guards_other (rel := fun l a a' => ∃ n, L.Alike N (n, l) a a') hh (guards_request T F C _ i m _)
        (fun a a' ⟨n, k⟩ => h.keys n _ a a' k) _ _ (fun r r' ⟨e, κ, n, k⟩ => h₁ _ _ ⟨⟨e, n, κ, k⟩, rfl⟩) fun r _ => h₂ _ hs

theorem heeds_revealed {A : Joint S P B RB α} (hA : Heeds (L.Unread N) A) :
    Heeds (onLabels (L.Alike N)) (revealed T X I F opens Z C A) := by
  rw [revealed_eq]
  exact fun z => Heeds.aside _ (Heeds.map _ (Heeds.serve_inv (J := fun u => Inv X u.2) (guards_both X I T F opens Z C h)
    (heeds_gated T hA) (Inv.first _)))
end Heeding

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B : Type} {RB : B → Type}

/-- The solver with the table, read by parts, depends only on blocks that the rules ask for. -/
theorem table_heeds (T : Serves E S.short P) (X : E.Profile) (I : Intake E) (opens : B → Option (P.Id × P.H × P.Terms))
    (Z : P.Simulator B RB) (C : Finset E.Sets) {L : Form S P} {N : Probes L.counter} {β : ℝ} {γ : S.Other → ℝ} (h : L.Spares X N β γ)
    {A : Joint S P B RB Prop} (hA : Heeds (L.Unread N) A) (a : E.KeyName) :
    Heeds N.Unseen ((tableSolver T X I opens Z C L.fn a A).via L.π.asking) := by
  rw [N.unseen_eq]
  exact Heeds.asking L.π N.agree_refl (Heeds.toKey _ _ _ _ a (Heeding.heeds_revealed X I T L.fn opens Z C h hA).noted)

omit [E.Chosen] in
/-- If the rules at all long parts of labels of other steps ask for all blocks, related streams are equal. -/
theorem unread_eq {L : Form S P} {N : Probes L.counter}
    (all : ∀ n y i, ∀ h : L.long (L.π.part (n, .inr y) i), ∀ t, (N.probe ⟨_, h⟩).asked t = univ)
    (c : (B ⊕ P.Look) ⊕ Top S P) (r r' : Two (Two RB Look.Ans) Top.Ans c) (e : L.Unread N c r r') : r = r' := by
  rcases c with _ | _ | _ | _ | ⟨i, a, x⟩ | _ | _ <;> try exact False.elim e
  rcases r with _ | ⟨w, p⟩ <;> rcases r' with _ | ⟨w', p'⟩ <;> try exact False.elim e
  obtain ⟨rfl, n, κ, k⟩ : w = w' ∧ ∃ n κ, L.Alike N (n, .inr (a, x)) (κ, p) (κ, p') := e
  have := (L.π.join (n, .inr (a, x))).symm.injective (funext fun j => N.eq_of_agree (all n _ j) (k j))
  cases this
  rfl

omit [E.Chosen] in
/-- Then each environment meets the premise. -/
theorem heeds_of_all {α : Type} {L : Form S P} {N : Probes L.counter}
    (all : ∀ n y i, ∀ h : L.long (L.π.part (n, .inr y) i), ∀ t, (N.probe ⟨_, h⟩).asked t = univ) (A : Joint S P B RB α) :
    Heeds (L.Unread N) A := Heeds.of_eq (unread_eq all) A

end SeedEngine.Specified.Proof
