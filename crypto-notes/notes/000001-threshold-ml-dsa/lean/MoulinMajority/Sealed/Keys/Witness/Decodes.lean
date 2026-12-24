import MoulinMajority.Sealed.Keys.Witness
import MoulinMajority.Sealed.Witness.Decodes
/-! # A code that decodes the messages of sealed rounds of key runs -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Shared.Games Moulin.Proof MoulinMajority.Check
open MoulinMajority.Sessions (Mac)
open Moulin.Engine (nth)
open Moulin (Fp)
variable {G : Setup} {α β O Q : Type} {R : Q → Type}

theorem slim_iff {b : Message G} : Slim b ↔ RunsOut (2 ^ 21, 2 ^ 11) b.sum ∧ RunsOut (2 ^ 18, 2 ^ 18) b.toCoordinator ∧
    (∀ j, RunsOut (2 ^ 12, 2 ^ 12) (b.entry j)) ∧ b.deal = 0 ∧ b.covered = 0 := by simp only [Slim, cut_iff]
theorem slim_of_narrow {b : Message G} (h : Narrow b) : Slim b :=
  let ⟨h₁, h⟩ := narrow_iff.1 h; slim_iff.2 ⟨h₁.mono le_rfl (Nat.zero_le _), h⟩

/-! ## The code -/
def packs (a d b c : ℕ) (x : Inner G) : (Fin d → Fq) × Packed G a b c := (fun k => (x.1.sum k).2, pack a b c x)
def unpacks {a d b c : ℕ} (y : (Fin d → Fq) × Packed G a b c) : Inner G :=
  ({ (unpack y.2).1 with sum := fun k => (nth y.2.1 k, nth y.1 k) }, (unpack y.2).2)
theorem nth_short {γ : Type} [Zero γ] {n : ℕ} {v : ℕ → γ} (h : ∀ k, n ≤ k → v k = 0) (k : ℕ) : nth (fun k : Fin n => v k) k = v k := by
  unfold nth; split_ifs with u
  exacts [rfl, (h k (Nat.not_lt.1 u)).symm]
theorem unpacks_packs {a d b c : ℕ} {x : Inner G} (h₁ : RunsOut (a, d) x.1.sum) (h₂ : RunsOut (b, b) x.1.toCoordinator)
    (h₃ : ∀ j, RunsOut (c, c) (x.1.entry j)) (h₄ : x.1.deal = 0) (h₅ : x.1.covered = 0) (h₆ : x.1.seeds = fun _ => none) :
    unpacks (packs a d b c x) = x := by
  obtain ⟨⟨s, m, e, d', z, w⟩, u, v⟩ := x
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆
  subst h₄ h₅ h₆
  have e₁ : (fun k => (nth (fun k : Fin a => (s k).1) k, nth (fun k : Fin d => (s k).2) k)) = s := funext fun k =>
    Prod.ext (nth_short (v := fun k => (s k).1) (fun k => (h₁ k).1) k) (nth_short (v := fun k => (s k).2) (fun k => (h₁ k).2) k)
  simp only [unpacks, packs, unpack, pack, e₁, nth_ends h₂, fun j => nth_ends (h₃ j)]
theorem wire_by {γ : Type} [Nonempty γ] {n : ℕ} (h : Sealed.Short γ n) (fits : 48 + n ≤ 2 ^ 25) (f : Inner G → γ) (g : γ → Inner G) :
    ∃ (W : Wire G) (dec : Bytes → Inner G), ∀ t i past x, g (f x) = x → dec (List.ofFn (W.code t i past x)) = x := by
  obtain ⟨e⟩ := h.code
  refine ⟨⟨fun _ _ _ => n, fun _ _ _ x => e (f x), fun _ _ _ => fits⟩, fun y => g (invFun e fun k : Fin n => y.getD k 0), fun t i past x u => ?_⟩
  have : (fun k : Fin n => (List.ofFn (e (f x))).getD k 0) = e (f x) := funext fun k => by simp [List.getD_eq_getElem?_getD]
  show g (invFun e fun k : Fin n => (List.ofFn (e (f x))).getD k 0) = x
  rw [this, leftInverse_invFun e.injective, u]
theorem undoes (h : G.n ≤ 128) : ∃ (W : Wire G) (dec : _), Undoes W dec := by
  have : Nonempty ((Fin (2 ^ 11) → Fq) × Packed G (2 ^ 21) (2 ^ 18) (2 ^ 12)) := ⟨(0, 0, 0, 0, fun _ => none, 0)⟩
  obtain ⟨W, dec, u⟩ := wire_by ((short_q.pi (2 ^ 11)).prod (short_packed (G := G) (2 ^ 21) (2 ^ 18) (2 ^ 12))) (by omega) (packs _ _ _ _) unpacks
  refine ⟨W, dec, fun t i past x n s => u t i past x ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := slim_iff.1 n
  exact unpacks_packs h₁ h₂ h₃ h₄ h₅ s
theorem Undoes.narrow {W : Wire G} {dec} (h : Undoes W dec) : W.Undoes dec := fun t i past x n s => h t i past x (slim_of_narrow n) s

/-! ## The messages are slim -/
variable {B : O → Prop} {P P' : Message G → Prop}
theorem each_mono {p : PartySteps G O Q R α} (h : Each P p) (l : ∀ b, P b → P' b) : Each P' p := by
  induction p with
  | send m k ih => exact ⟨fun o => l _ (h.1 o), fun r x => ih r x (h.2 r x)⟩
  | ask x k ih => exact fun y => ih y (h y)
  | _ => trivial
theorem EachOn.bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : EachOn B P p) (h' : ∀ a, EachOn B P (f a)) : EachOn B P (p >>= f) := by
  show EachOn B P (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem on_exchange {m : Outgoing G O} (h : ∀ o, B o → P (m.body o)) : EachOn B P (exchange m : PartySteps G O Q R _) := ⟨h, fun _ _ => trivial⟩
theorem on_require (p : Prop) : EachOn B P (require p : PartySteps G O Q R Unit) := by unfold require; split <;> trivial
theorem on_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : EachOn B P (fitted s f l : PartySteps G O Q R _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem slim_of {s m : Vals} {e : Party G → Vals} {z} (h₁ : RunsOut (2 ^ 21, 2 ^ 11) s) (h₂ : RunsOut (2 ^ 18, 2 ^ 18) m) (h₃ : ∀ j, RunsOut (2 ^ 12, 2 ^ 12) (e j)) :
    Slim ({ sum := s, toCoordinator := m, entry := e, seeds := z } : Message G) := slim_iff.2 ⟨h₁, h₂, h₃, rfl, rfl⟩
variable (t : Task G) (i : Party G)
theorem on_listing (s e : Finset (Party G)) {x : O → Vals} (st : MoulinMajority.Step) (h : ∀ o, B o → RunsOut (2 ^ 12, 2 ^ 12) (x o)) :
    EachOn B Slim (listing i s e x st : PartySteps G O Q R _) :=
  EachOn.bind (p := exchange _) (on_exchange fun o u => slim_of (ends_zero _) (ends_zero _) fun _ => .ite _ (h o u) (ends_zero _)) fun _ => trivial
theorem on_storing (s key share) : EachOn Brief Slim (MoulinMajority.storing (G := G) s key share) := fun _ =>
  ⟨fun _ _ => slim_of (ends_zero _) (ends_zero _) fun _ => ends_zero _, fun _ _ _ => trivial⟩
theorem on_finish (sid no of) : EachOn Brief Slim (keygenFinish t i sid no of) := by
  unfold keygenFinish openChecked openBatched
  refine (on_exchange fun o _ => slim_of ((ends_cut _ _).mono (by norm_num) (by norm_num)) (ends_zero _) fun _ => ends_zero _).bind fun ⟨r, _⟩ => ?_
  refine EachOn.bind ((on_listing i _ _ _ fun o u => (cut_iff.1 u.1).mono (by norm_num) (by norm_num)).bind fun _ => (on_fitted ..).bind fun _ => trivial) fun ω => ?_
  refine EachOn.bind (fun _ => trivial) fun A => EachOn.bind (fun _ => trivial) fun g => EachOn.bind (EachOn.bind (on_exchange fun o _ => slim_of (ends_zero _) ((ends_cut _ _).mono (by norm_num) (by norm_num)) fun j =>
    .ite _ (ends_codeword ((ends_cut _ _).mono (by norm_num) (by norm_num)) _ _) (ends_zero _)) fun ⟨_, l⟩ => ?_) fun ⟨_, _⟩ =>
      (on_require _).bind fun _ => (on_require _).bind fun _ => on_storing _ _ _
  refine (on_fitted ..).bind fun own => (on_listing i _ _ _ fun o _ => (ends_cat _ _ (ends_cat (2, 0) _ (ends_cut (21, 21) _))).mono ?_ ?_).bind fun _ =>
    (on_fitted ..).bind fun _ => trivial
  · have := ceil_le 1536 t.f; dsimp only; omega
  · have := ceil_le 0 t.f; dsimp only; omega
theorem ends_wider (x) : RunsOut (16, 32) (ResharingField.narrow x) := fun _ => ⟨fun u => dif_neg (Nat.not_lt.2 u), fun u => dif_neg (Nat.not_lt.2 u)⟩
theorem on_resharing (key ρ no) : EachOn Brief Slim (resharing t i key ρ no) := by
  unfold resharing
  refine (on_exchange fun o _ => slim_of (.ite _ ((ends_cut _ _).mono (by norm_num) (by norm_num)) (ends_zero _)) (ends_zero _) fun _ => ends_zero _).bind fun ⟨d, _⟩ => ?_
  refine (on_listing i _ _ _ fun o u => (cut_iff.1 u.2).mono (by norm_num) (by norm_num)).bind fun _ => (on_fitted ..).bind fun _ => ?_
  refine (on_listing i _ _ _ fun o _ => (ends_wider _).mono (by norm_num) (by norm_num)).bind fun _ => ?_
  exact (on_require _).bind fun _ => (on_fitted ..).bind fun _ => (on_fitted ..).bind fun _ => (on_require _).bind fun _ => on_storing _ _ _

/-! ## The coins are short -/
variable {S : α → Prop} {S' : β → Prop}
theorem Yields.bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Yields S p) (h' : ∀ a, S a → Yields S' (f a)) : Yields S' (p >>= f) := by
  show Yields S' (p.bind f)
  induction p with
  | done a => exact h' a h
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact fun y => ih y (h y)
theorem yields_any (p : PartySteps G O Q R α) : Yields (fun _ => True) p := by
  induction p with
  | send m k ih => exact ih
  | ask x k ih => exact ih
  | _ => trivial
/-- Each result of the program meets S. -/
def Gives (S : α → Prop) : Program Affine α → Prop
  | .done b => S b
  | .fail => True
  | .step _ k => ∀ r, Gives S (k r)
theorem gives_bind (p : Program Affine α) {f : α → Program Affine β} (h : ∀ a, Gives S' (f a)) : Gives S' (p >>= f) := by
  show Gives S' (p.bind f)
  induction p with
  | done a => exact h a
  | fail => trivial
  | step c k ih => exact ih
theorem yields_openings (L : Plan) : ∀ (F : Program Affine α) n seen m x, Gives S F → Yields (fun y => S y.1) (L.openings t i F n seen m x) := by
  intro F
  induction F with
  | done b => intro _ _ _ _ h; exact h
  | fail => intro _ _ _ _ _; trivial
  | step c k ih => intro n seen m x h; simp only [Plan.openings]; exact fun r _ => ih _ _ _ _ _ (h _)
theorem gives_pure {a : α} (h : S a) : Gives S (pure a) := h
attribute [local irreducible] Gives
theorem gives_keygen (r kept e) : Gives (fun out : Outputs Affine => (∀ k, 16 ≤ k → out.shared .seedCoin k = 0) ∧ ∀ k, out.shared .checkCoin k = 0)
    (keygenProgram r kept e) := by
  unfold keygenProgram
  dsimp only
  refine gives_bind _ fun ⟨⟨_, _, _⟩, _⟩ => ?_
  refine gives_bind _ fun _ => ?_
  refine gives_bind _ fun _ => ?_
  exact gives_pure ⟨fun k h => if_neg (by omega), fun _ => rfl⟩
theorem yields_plan (L : Plan) (h : ∀ e live, Gives (fun out : Outputs Affine => (∀ k, 16 ≤ k → out.shared .seedCoin k = 0) ∧
    ∀ k, out.shared .checkCoin k = 0) (L.program e live)) : Yields (fun κ => ∀ j o, Brief (κ.out j o)) (L.engine t i) := by
  unfold Plan.engine
  refine (yields_any _).bind fun ⟨r, _⟩ _ => ?_
  refine (yields_any _).bind fun _ _ => ?_
  refine (yields_openings t i L _ _ _ _ _ (h _ _)).bind fun ⟨out, seen, n⟩ u => ?_
  refine (yields_any _).bind fun _ _ => ?_
  refine (yields_any _).bind fun _ _ j o => ⟨cut_iff.2 fun k => ⟨fun v => ?_, fun _ => rfl⟩, cut_iff.2 fun k => ⟨fun _ => ?_, fun _ => rfl⟩⟩
  · show L.eval t j o (out.shared .seedCoin k) = 0
    rw [u.1 k v]; rfl
  · show L.eval t j o (out.shared .checkCoin k) = 0
    rw [u.2 k]; rfl
theorem yields_engine (ρ : ℕ) : let t : Task G := .keygen ρ; Yields (fun κ => ∀ j o, Brief (κ.out j o)) (t.plan.engine t i) :=
  yields_plan _ i _ fun e _ => gives_keygen (Task.keygen ρ : Task G).row (MoulinMajority.cell true) e

theorem decodes : Decodes := fun G hG hn => ⟨undoes hn, fun _ => slim_of_narrow, fun ρ i ok =>
  ⟨each_mono (each_engine _ i _ (planned G hG _ ok rfl) (Nat.zero_le 64)) fun _ => slim_of_narrow,
    yields_engine i ρ, on_finish _ i⟩, fun _ key ρ i no => on_resharing _ i key ρ no⟩
end MoulinMajority.Sealed.Keys
