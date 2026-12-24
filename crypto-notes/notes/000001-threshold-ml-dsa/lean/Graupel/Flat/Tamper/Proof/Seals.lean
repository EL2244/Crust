import Graupel.Flat.Proof.Seals.Count
import Graupel.Flat.Proof.Seals.Drawn
import Graupel.Flat.Tamper.Proof.Plan
/-! # Flat Graupel after a choice and a change: late openers, and noise that is read once -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Hop
open Graupel.Proof
open Graupel.Proof.Up (Counts calls_narrow once_le drawing)
open Graupel.Tamper (Change Named Short any late counts_late)
open Graupel.IdealKeygen (profile_drawn steps_drawn)
namespace Sealing

set_option exponentiation.threshold 600 in
theorem sealed_of {I Q α : Type} {R : Q → Type} {L : Layer I R α Unit (Commit.Call.Reply seals) Bool} {o : Q → Bool}
    (c : Counts L o Commit.Call.isOra id 8 1) {B} {n M : ℕ} (few : Few o B n M) : let k : ℝ := n + 9 * (M + 2) + 2 ^ 64
    (Commit.real seals).chance (L.run B) ≤ (Commit.last seals).chance (L.run B) + (k / 2 ^ 319 + k ^ 2 / 2 ^ 512 + 1 / 2 ^ 257) := by
  intro k
  have sends : Sends o B M := fun x => (few x).2
  have gains := c.gains sends le_rfl ((Pass.meets _ _ _ _ _).1 B n fun x => (few x).1)
  have tests : Law.Calls Commit.Call.tests (L.run B ()) (M + 2) :=
    calls_narrow (fun y hy => by cases y <;> first | rfl | cases hy) (Law.calls_mono (c.sent sends ()) (one_mul _).le)
  have μ : 0 ≤ Commit.eSeed seals := by unfold Commit.eSeed; positivity
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = n + 9 * (M + 2) := ⟨_, rfl⟩
  have e : ((1 : ℕ) * n + (M + 2 + 1 * (8 * (M + 2)) : ℕ) : ℝ) = j := by rw [hj]; push_cast; ring
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  have two : 2 ≤ j := by linarith
  have near := Commit.bound seals _ _ _ _ _ tests gains ((Commit.parted _ _ _ _ _).1 _ _ gains)
    (by simp only [Gains.under, Gains.counted]; positivity) le_rfl
    (by simp only [Gains.under, Gains.counted, id, e]; have : 0 ≤ j - 1 := by linarith
        positivity)
  have card : (Fintype.card (Commit.Handle seals) : ℝ) = 2 ^ 64 := by simp; norm_num
  simp only [Gains.under, Gains.counted, id, e, add_zero, Commit.eSeed, Commit.twoSeeds, Commit.eSeal, Commit.twoSeals, card,
    Nat.cast_pow, Nat.cast_ofNat] at near
  have main := chains.2.2.2 _ _ _ _ (chance_nonneg ..) near
  have terms := seal_terms two (y := (M + 2 : ℕ)) (Nat.cast_nonneg _) (by push_cast; linarith)
  rw [add_zero, Real.sq_sqrt (add_nonneg (chance_nonneg ..) terms.1)] at main
  exact main.trans (add_le_add_right (terms.2.trans_eq (by rw [hj])) _)
section
variable (G : Drawing) {E : Evaluator} (F : Primitives E) (C : Finset Party) {Q α Q' Q'' σ Z Z' : Type} {R : Q → Type}
  {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type} [∀ x, Nonempty (R x)] {ν : (z : Z) → PMF (V z)}
  {f : Unit → Prog (Q' ⊕ Z) (Two R' V) ((Table × (Party → RQ)) × Dealt × σ)}
  {h : (x : Q) → Dealt × σ → Prog (Q' ⊕ Z) (Two R' V) (R x × Dealt × σ)} {l : α → Dealt × σ → Prog (Q' ⊕ Z) (Two R' V) Bool}
  {o : Q → Bool} {up : (z : Top) → Prog (Q' ⊕ Z) (Two R' V) z.Ans}
theorem counts_renewing {o' k w m} (c : Counts ⟨Dealt × σ, Z, V, ν, f, h, l⟩ o o' k w m)
    (calls : ∀ z, Law.Calls (onBelow o') (up z) w) (sends : ∀ z, Law.Calls (onBelow (!o' ·)) (up z) m) :
    Counts (renewing G F C (ν := ν) (f := f) (h := h) (l := l) o up) (onBelow (onBelow o)) o' k w m := by
  have a := counts_late (no := any) (lost := false) (move := fun (d : Change) (s : Dealt × σ) =>
    (fun W => (decide (Short (d.moved s.1.κ)), moveDealt C d W s.1, s.2)) <$> up (.inr (place d F.name s.1.table))) c
    (fun _ _ => Law.calls_map.2 (calls _)) fun _ _ => Law.calls_map.2 (sends _)
  refine ⟨a.some.elim fun s => ⟨(none, s)⟩, profile_drawn a.profile,
    steps_drawn a.calls (fun i => Law.spends_map.2 (c.calls.first i)) ?_,
    steps_drawn a.sends (fun i => Law.spends_map.2 (c.sends.first i)) ?_⟩ <;> exact fun _ _ _ _ _ _ => trivial
/-- The layer L on other calls. -/
abbrev routed {I I' α' : Type} (L : Layer I R α I' R' α') (r : (y : Q' ⊕ L.Z) → Prog (Q'' ⊕ Z') (Two R'' V') (Two R' L.V y))
    (ν' : (z : Z') → PMF (V' z)) : Layer I R α I' R'' α' :=
  ⟨L.σ, Z', V', ν', fun i => (L.first i).via r, fun x s => (L.host x s).via r, fun a s => (L.last a s).via r⟩
omit [∀ x, Nonempty (R x)] in
theorem routed_late {I I' α' D : Type} (L : Layer I R α I' R' α') (r) (ν' : (z : Z') → PMF (V' z)) (no lost) (move : D → _) :
    routed (R'' := R'') (late L o no lost move) r ν' = late (routed L r ν') o no lost fun d s => (move d s).via r := by
  unfold late routed
  congr 1
  · exact funext fun _ => Common.via_map ..
  · funext x s
    rcases x with x | d <;> dsimp only <;> split_ifs <;> first | rfl | exact Common.via_map ..
  · funext a ⟨b, s⟩
    cases b
    exacts [rfl, Common.via_map ..]
omit [∀ x, Nonempty (R x)] in
theorem routed_drawn {I I' I₀ α' D τ ρ : Type} (L : Layer I R α I' R' α') (r) (ν' : (z : Z') → PMF (V' z)) (no) (first : I₀ → _)
    (move : D → τ → L.σ → Prog _ _ (ρ × L.σ)) : routed (R'' := R'') (IdealKeygen.drawn L o no first move) r ν' =
      IdealKeygen.drawn (routed L r ν') o no (fun i => (first i).via r) fun d t s => (move d t s).via r := by
  unfold IdealKeygen.drawn routed
  congr 1
  · exact funext fun _ => Common.via_map ..
  · funext x ⟨t, s⟩
    rcases x with x | d
    · dsimp only; split_ifs <;> first | rfl | exact Common.via_map ..
    · cases t
      exacts [rfl, Common.via_map ..]
theorem renewing_via (r) (ν' : (z : Z') → PMF (V' z)) {f' h' l' up'} (first : ∀ i, (f i).via r = f' i)
    (host : ∀ x s, (h x s).via r = h' x s) (last : ∀ a s, (l a s).via r = l' a s) (ora : ∀ z, (up z).via r = up' z) :
    routed (R'' := R'') (renewing G F C (ν := ν) (f := f) (h := h) (l := l) o up) r ν' =
      renewing G F C (ν := ν') (f := f') (h := h') (l := l') o up' := by
  obtain rfl := funext first; obtain rfl := funext₂ host; obtain rfl := funext₂ last; obtain rfl := funext ora
  have same {L L' : Layer (Table × (Party → RQ)) (Named R Change) α Unit R'' Bool} (e : L = L') {a a' b b'} (u : HEq a a') (v : HEq b b') :
      IdealKeygen.drawn (I'' := Unit) (D := G.X) (τ := Unit) (ρ := Bodies) L (onBelow o) any a b =
        IdealKeygen.drawn (τ := Unit) L' (onBelow o) any a' b' := by
    subst e; cases u; cases v; rfl
  exact (routed_drawn ..).trans (same ((routed_late ..).trans (congrArg _ (funext₂ fun _ _ => Common.via_map ..)))
    (heq_of_eq (funext fun _ => Common.via_map ..)) (heq_of_eq (funext₃ fun _ _ _ => Common.via_map ..)))
end
end Sealing
open Sealing
theorem seals_holds : Seals := fun G E F T C B n M few => by
  refine sealed_of (L := shares G F T C) ?_ few
  unfold shares
  refine counts_renewing G F C (counts_shares F T C) (fun _ => ?_) fun _ => ?_
  exacts [⟨show 1 ≤ 8 by decide, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩]
theorem drawn_holds : Drawn' := fun G E F T C B => by
  let r (y : PrfCall ⊕ Top) : Prog (Empty ⊕ Top) (Two Nothing Top.Ans) (Two PrfCall.Ans Top.Ans y) :=
    (drawing (V := PrfCall.Ans) (fun c => c.2.dist) y).via fun z => call (Sum.inr z)
  have parts : (∀ i, ((Flat.holders F T C).first i).via r = (Flat.sums F T C).first i) ∧
      (∀ x s, ((Flat.holders F T C).host x s).via r = (Flat.sums F T C).host x s) ∧
      ∀ a s, ((Flat.holders F T C).last a s).via r = (Flat.sums F T C).last a s := by
    simp only [r, Flat.holders, Flat.sums, summer, Common.via_map, via_dealing, via_code, via_summing, via_added,
      via_forges, via_call, drawing, via_sample, implies_true, and_self]
  refine (once_le (V := PrfCall.Ans) (fun c => c.2.dist) (holders G F T C) B).trans (le_of_eq (congrArg (Game.chance · B) ?_))
  simp only [Game.on, lower, via_via]
  show routed (holders G F T C) r _ = _
  unfold holders sums
  exact renewing_via G F C r _ parts.1 parts.2.1 parts.2.2 fun _ => rfl
end Graupel.Flat.Tamper
