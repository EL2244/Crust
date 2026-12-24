import Glaze.Game.Quantum.Proof.Pool.FoyerCut
import Glaze.Game.Quantum.Proof.Pool.FoyerGains
import Glaze.Game.Quantum.Proof.Sessions.CutStep
import Glaze.Game.Proof.Sessions.StepsCosts
/-! # The keys of honest pairs stay hidden -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Foyer
open Common hiding Vec box
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Point)
open Sessions.Desks (Hid hid won)
open Sess (update_on update_off)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)}
open Common.Hop Sessions.Desks
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)

section General
variable {Q G Z₀ Z₁ Z₂ σ σ₁ : Type} {R : Q → Type} {RG : G → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type}
/-- A host that keeps private cells, against the same host with these cells as oracles. -/
theorem won_keeps {ν : (x : G) → PMF (RG x)} {ν₀ : (z : Z₀) → PMF (V₀ z)} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    {h₁ : (x : Q) → σ₁ → Prog (G ⊕ Z₀) (Two RG V₀) (R x × σ₁)} {Rel : σ → σ₁ → Tab V₀ → Prop}
    (step : ∀ x s u T, Rel s u T → Abreast (fun r r' => r.1 = r'.1.1 ∧ Rel r.2 r'.1.2 r'.2) (h x s) ((h₁ x u).serve (keeps ν₀) T))
    (p : Prog Q R Bool) {s u T} (r : Rel s u T) : won ν h (fun _ => True) p s =
      lazy (Common.laws ν ν₀) (rest h₁ (fun _ => True) p u) (beside (fun _ => none) T) true := by
  refine Eq.trans (Abreast.lazy_true ?_ ..) (congrArg (· true) ((lazy_keeps ν ν₀ _ T).trans (congrArg _ (funext fun c => by cases c <;> rfl))))
  simp only [rest, serve_seq, _root_.map_bind]
  exact (Abreast.nest step p r).bind fun _ _ e => .pure (by rw [e.1])
theorem won_aside {ν : (x : G) → PMF (RG x)} {ν₀ : (z : Z₀) → PMF (V₀ z)} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    {h₁ : (x : Q) → σ₁ → Prog (G ⊕ Z₀) (Two RG V₀) (R x × σ₁)} {Rel : σ → σ₁ → Tab V₀ → Prop}
    (step : ∀ x s u T, Rel s u T → Abreast (fun r r' => r.1 = r'.1.1 ∧ Rel r.2 r'.1.2 r'.2) (h x s) ((h₁ x u).serve (keeps ν₀) T))
    (p : Prog Q R Bool) {s u} (r : Rel s u fun _ => none) : won ν h (fun _ => True) p s = won (Common.laws ν ν₀) h₁ (fun _ => True) p u :=
  (won_keeps step p r).trans (congrArg (lazy _ _ · true) (funext fun c => by cases c <;> rfl))
/-- A program on the first family of oracles. -/
def first (V₀ : Z₀ → Type) (p : Prog G RG α) : Prog (G ⊕ Z₀) (Two RG V₀) α := p.via fun y => call (R := Two RG V₀) (.inl y)
theorem first_keeps (ν₀ : (z : Z₀) → PMF (V₀ z)) (p : Prog G RG α) (T) : (first V₀ p).serve (keeps ν₀) T = (·, T) <$> p :=
  Sessions.Cutting.still_via (fun _ => rfl) p
def join {e e'} (m : (z : Z₀) → V₂ (e z) → V₀ z) (m' : (z : Z₁) → V₂ (e' z) → V₁ z) : (z : Z₀ ⊕ Z₁) → V₂ (Sum.elim e e' z) → Two V₀ V₁ z
  | .inl z => m z | .inr z => m' z
theorem embeds_sum {ν₀ : (z : Z₀) → PMF (V₀ z)} {ν₁ : (z : Z₁) → PMF (V₁ z)} {ν₂ : (z : Z₂) → PMF (V₂ z)} {e m e' m'} (u : Embeds ν₀ ν₂ e m)
    (u' : Embeds ν₁ ν₂ e' m') (apart : ∀ a b, e a ≠ e' b) : Embeds (Common.laws ν₀ ν₁) ν₂ (Sum.elim e e') (join m m') :=
  ⟨u.inj.sumElim u'.inj apart, fun | .inl z => u.law z | .inr z => u'.law z⟩
end General

/-! ## The box -/
abbrev Rim (Γ : Setting) := Bare × Option (Party Γ.ρ × Party Γ.ρ)
abbrev KeyCall (C : Finset (Party Γ.ρ)) := Keyed.Call (H := Hid C) (X := Rim Γ) B32 fun _ _ => True
abbrev KeyReply : KeyCall C → Type := Keyed.Call.Reply (fun x => x.1.Ans) _
abbrev KeyCell (C : Finset (Party Γ.ρ)) := Keyed.Cell B32 (Hid C) (Rim Γ)
abbrev KeyAns (V : Z → Type) : Spot Γ Z ⊕ KeyCell C → Type := Two (Spot.Ans V) (Keyed.Cell.Ans fun x => x.1.Ans)
abbrev Veiled (V : Z → Type) : Spot Γ Z ⊕ Hid C × Bare → Type := Two (Spot.Ans V) fun c => c.2.Ans
instance (y : Bare) : Countable y.Ans := by cases y <;> infer_instance
def rim (h : Hid C) : Bare → Rim Γ | .mask ct n => (.mask ct n, none) | y => (y, some h.1)
/-- The desk with a cell for each read under the key of an honest pair. -/
def veiling : (x : Desk C Z) → Shelf C → Prog _ (Veiled (C := C) V) (x.Ans V × Shelf C)
  | .veil h y, t => (·, t) <$> call (R := Veiled V) (.inr (h, y))
  | x, t => first _ (desk 0 0 x t)
def toKeys : (z : Spot Γ Z ⊕ Hid C × Bare) → Prog (KeyCall C ⊕ Spot Γ Z) (Two KeyReply (Spot.Ans V)) (Veiled V z)
  | .inl (.inl (.inr (.inr (.inl (.inr (.pads k id a b n)))))) => call (R := Two KeyReply (Spot.Ans V)) (.inl (.ask k (.pads id n, some (a, b))))
  | .inl (.inl (.inr (.inr (.inl (.inr (.checkPad k id v a b)))))) => call (R := Two KeyReply (Spot.Ans V)) (.inl (.ask k (.check id v, some (a, b))))
  | .inl (.inl (.inr (.inr (.inl (.inl (.mask k ct n)))))) => call (R := Two KeyReply (Spot.Ans V)) (.inl (.ask k (.mask ct n, none)))
  | .inl y => call (R := Two KeyReply (Spot.Ans V)) (.inr y)
  | .inr (h, .pads id n) => call (R := Two KeyReply (Spot.Ans V)) (.inl (.eval h (.pads id n, some h.1) trivial))
  | .inr (h, .check id v) => call (R := Two KeyReply (Spot.Ans V)) (.inl (.eval h (.check id v, some h.1) trivial))
  | .inr (h, .mask ct n) => call (R := Two KeyReply (Spot.Ans V)) (.inl (.eval h (.mask ct n, none) trivial))
def place : Spot Γ Z → Spot Γ Z ⊕ KeyCell C
  | .inl (.inr (.inr (.inl (.inr (.pads k id a b n))))) => .inr (.base k (.pads id n, some (a, b)))
  | .inl (.inr (.inr (.inl (.inr (.checkPad k id v a b))))) => .inr (.base k (.check id v, some (a, b)))
  | .inl (.inr (.inr (.inl (.inl (.mask k ct n))))) => .inr (.base k (.mask ct n, none))
  | y => .inl y
def placed (y : Spot Γ Z) : KeyAns V (place (C := C) y) → y.Ans V := by
  rcases y with (_ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _ <;> exact id
def back : Spot Γ Z ⊕ KeyCell C → Option (Spot Γ Z)
  | .inl y => some y | .inr (.base k (y, some (a, b))) => some (.inl (y.point k a b))
  | .inr (.base k (.mask ct n, none)) => some (.inl (.inr (.inr (.inl (.inl (.mask k ct n)))))) | _ => none
theorem back_place (y : Spot Γ Z) : back (place (C := C) y) = some y := by
  rcases y with (_ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _ <;> rfl
variable (ν : (z : Z) → PMF (V z))
abbrev keyLaw : (z : Spot Γ Z ⊕ KeyCell C) → PMF (KeyAns V z) := Common.laws (Spot.law ν) (Keyed.Cell.law fun x => x.1.law)
theorem embeds_place : Embeds (Spot.law ν) (keyLaw (C := C) ν) place placed where
  inj := fun a b e => Option.some.inj ((back_place a).symm.trans (e ▸ back_place b))
  law y := by rcases y with (_ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _ <;> exact PMF.map_id _
theorem embeds_early : Embeds (Common.laws (Spot.law ν) fun _ : Hid C => Common.unif B32) (keyLaw ν) (Sum.elim place fun h => .inr (.name h))
    (join placed fun _ v => v) :=
  embeds_sum (embeds_place ν) ⟨fun _ _ e => by cases e; rfl, fun _ => PMF.map_id _⟩ fun a _ e => by cases (back_place a).symm.trans (congrArg back e)
def owned (c : Hid C × Bare) : KeyAns V (.inr (.own c.1 (rim c.1 c.2)) : Spot Γ Z ⊕ _) → c.2.Ans := by
  rcases c with ⟨_, _ | _ | _⟩ <;> exact id
theorem embeds_late : Embeds (Common.laws (Spot.law ν) fun c : Hid C × Bare => c.2.law) (keyLaw ν) (Sum.elim place fun c => .inr (.own c.1 (rim c.1 c.2)))
    (join placed owned) :=
  embeds_sum (embeds_place ν) ⟨by rintro ⟨_, _ | _ | _⟩ ⟨_, _ | _ | _⟩ e <;> simp_all [rim], by rintro ⟨_, _ | _ | _⟩ <;> exact PMF.map_id _⟩
    fun a _ e => by cases (back_place a).symm.trans (congrArg back e)
/-- The cell of an honest pair is the point under its key. -/
def keying : (z : Spot Γ Z ⊕ Hid C × Bare) → Prog (Spot Γ Z ⊕ Hid C) (Two (Spot.Ans V) fun _ => B32) (Veiled V z)
  | .inl y => call (R := Two (Spot.Ans V) fun _ => B32) (.inl y)
  | .inr (h, y) => .ask (.inr h) fun k => y.value <$> call (R := Two (Spot.Ans V) fun _ => B32) (.inl (.inl (y.point k h.1.1 h.1.2)))

/-! ## The two ends -/
theorem early_eq (D : At V C Bool) : deskly C 0 ν D = won (Common.laws (Spot.law ν) fun _ : Hid C => Common.unif B32)
    (fun x s => (veiling x s).via keying) (fun _ => True) D {} := by
  rw [won, ← Moment.fill_all (V := Two (Spot.Ans V) fun _ : Hid C => B32) (e := Sum.inr) Sum.inr_injective (fun _ => rfl) (fun _ => rfl)
    (fun f => beside (fun _ => none) fun h => some (f h)) (fun _ _ => rfl) (fun g z c => by rcases z with z | h; exacts [rfl, absurd rfl (c h)]), bind_true]
  refine mean_congr _ fun (f : Hid C → B32) _ => won_keeps (V₀ := fun _ : Hid C => B32)
    (h₁ := fun x s => (veiling x s).via keying) (Rel := fun s u T => s = u ∧ T = fun h => some (f h)) ?_ D ⟨rfl, rfl⟩
  rintro x s _ _ ⟨rfl, rfl⟩
  have other (p : On V Γ (x.Ans V × Shelf C)) : Abreast (fun r r' => r.1 = r'.1.1 ∧ r.2 = r'.1.2 ∧ r'.2 = fun h => some (f h)) p
      (((first _ p).via keying).serve (keeps fun _ : Hid C => Common.unif B32) fun h => some (f h)) := by
    rw [first, via_via]
    exact first_keeps _ p _ ▸ .map_right (.same p fun _ => ⟨rfl, rfl, rfl⟩)
  rcases x with (y | p) | ⟨h, y⟩ | _ | _
  case veil => exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  all_goals exact other _
theorem late_eq (D : At V C Bool) : deskly C 1 ν D = won (Common.laws (Spot.law ν) fun c : Hid C × Bare => c.2.law) veiling (fun _ => True) D {} := by
  refine Eq.trans (mean_congr _ fun f _ => ?_) (mean_const ..)
  refine won_aside (Rel := fun s (u : Shelf C) T => s = { u with veiled := T }) ?_ D rfl
  rintro x _ u T rfl
  rcases x with (y | p) | ⟨h, y⟩ | ⟨h, x⟩ | h
  case veil =>
    simp only [desk, le_refl, if_true, Shelf.hidden, veiling, serve_map, serve_call, keeps]
    cases T (h, y) with
    | some v => exact .pure ⟨rfl, rfl⟩
    | none => exact .draw _ fun _ _ => .ret ⟨rfl, by dsimp only; congr!⟩
  all_goals simp only [veiling, first_keeps, desk, Nat.reduceLeDiff, if_false, _root_.map_bind, Functor.map_map]
  · exact .maps _ fun _ => ⟨rfl, rfl⟩
  · exact .maps _ fun _ => ⟨rfl, rfl⟩
  · exact (Abreast.same _ fun _ => rfl).bind fun _ _ e => e ▸ .maps _ fun _ => ⟨rfl, rfl⟩
  · exact .maps _ fun _ => ⟨rfl, rfl⟩
theorem forwards_veiling : Forwards Desk.isRead Sum.isLeft (veiling (V := V) (C := C)) := by
  rintro ((y | p) | _ | _ | _) s hx <;> try cases hx
  · exact .inr ⟨.inl (.inl y), id, rfl, rfl⟩
  · simp only [veiling, desk, Shelf.commit]
    cases (s.opened p.1).filter (·.1 = p.2.2) with
    | none => exact .inr ⟨.inl (.inr _), id, rfl, rfl⟩
    | some y => rw [Option.elim_some]; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨.inl (.inr _), id, rfl, rfl⟩]
theorem calls_commit {c : Spot Γ Z → Bool} (e : ∀ y, c (.inr y) = false) (t : Shelf C) (h x s) : Law.Calls c (t.commit (V := V) h x s) 0 := by
  unfold Shelf.commit
  cases (t.opened h).filter (·.1 = s) with
  | none => exact calls_call _ (by rw [e]; rfl)
  | some y => rw [Option.elim_some]; split_ifs; exacts [trivial, calls_call _ (by rw [e]; rfl)]
theorem calls_cell {Q ι β : Type} {R : Q → Type} {c : Q → Bool} (T : ι → Option β) (i : ι) (l : PMF β) : Law.Calls c (cell T i (sample l : Prog Q R β)) 0 := by
  unfold cell; cases T i; exacts [fun _ _ => trivial, trivial]
theorem keys_near (D : Caller (Desk.Ans (C := C) V)) (v : Gains) (b : v.Bounds Desk.isRead D) : let μ : ℝ := Γ.ρ.N.choose 2 / 2 ^ 256
    Near (deskly C 0 ν (D ())).toReal (deskly C 1 ν (D ())).toReal (v.hideX 1 0 μ) (v.hideE 1 0 μ + Fintype.card (Hid C) ^ 2 / 2 ^ 257) := by
  have := keys B32 (Hid C) (Rim Γ) (fun x => x.1.Ans) (fun _ _ => True) (fun x => x.1.law) (Γ.ρ.N.choose 2) _ _
    (fun _ => by simpa [card_hid] using Nat.choose_le_choose 2 ((card_le_univ _).trans (Fintype.card_fin _).le)) <|
    bounds_layer (ν₀ := Spot.law ν) (s := {}) (ok := fun _ => True) (r := toKeys) (k := Sum.elim Sum.isLeft fun _ => false) (cost := fun _ => 0)
    forwards_veiling (by
      rintro (((_ | _ | ((_ | _ | _ | ⟨k, ct, n⟩) | (_ | _ | _ | _ | _ | _ | _ | _ | ⟨k, j, x, y, n⟩ | ⟨k, j, w, x, y⟩ | _)) | _) | _) | _) hz <;> first
        | exact ⟨.inr _, id, nofun, rfl⟩ | exact ⟨.inl (.ask k (.mask ct n, none)), id, by simp, rfl⟩
        | exact ⟨.inl (.ask k (.pads j n, some (x, y))), id, by simp, rfl⟩ | exact ⟨.inl (.ask k (.check j w, some (x, y))), id, by simp, rfl⟩ | cases hz)
    (by
      rintro (_ | _ | ⟨h, x⟩ | h) s hx
      · cases hx rfl
      · exact ⟨le_rfl, fun _ => trivial⟩
      · exact calls_via (k := 1) (c := Sum.isLeft) (calls_add (calls_cell ..) fun _ => Law.calls_map.2 (calls_commit (fun _ => rfl) ..))
          fun y => calls_call _ (one_mul _).ge
      · exact calls_via (k := 1) (c := Sum.isLeft) (Law.calls_map.2 (calls_cell ..)) fun y => calls_call _ (one_mul _).ge)
    (by
      rintro (((_ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _) | ⟨_, _ | _ | _⟩) <;>
        exact ⟨by first | exact le_rfl | exact Nat.zero_le _, fun _ => trivial⟩) (Sess.Costs.free _) b
  rw [Keyed.early, Keyed.late, through_still (embeds_early ν) keying (by
      rintro (((_ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _) | ⟨_, _ | _ | _⟩) <;> rfl) trivial,
    through_still (embeds_late ν) call (by
      rintro (((_ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _) | _) | ⟨_, _ | _ | _⟩) <;> rfl) trivial, card_B32] at this
  simp only [via_self, Gains.under, max_self, add_zero, mul_zero] at this
  rw [← pow_succ'] at this
  rw [early_eq, late_eq]
  exact this
end Glaze.Game.Quantum.Pool.Foyer
namespace Glaze.Game.Quantum.Pool
open Common Foyer
theorem keyed : Keyed := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row _ cnt
  rw [truly_eq (by norm_num), truly_eq (by norm_num)]
  refine chains.2.2.1 _ _ _ _ _ _ _ (add_le_add le_rfl ?_) (le_of_eq ?_) (keys_near ν _ _ (gains row cnt))
  · have a : (Fintype.card (Sessions.Desks.Hid C) : ℝ) ≤ Γ.ρ.N ^ 2 := by
      have := Fintype.card_subtype_le fun p : Party Γ.ρ × Party Γ.ρ => p.1 < p.2 ∧ p.1 ∉ C ∧ p.2 ∉ C
      rw [Fintype.card_prod, Fintype.card_fin, ← sq] at this
      exact_mod_cast this
    simp only [Gains.under, Gains.quantum, poolReads, id]
    rw [mul_div_assoc, show (Γ.ρ.N : ℝ) ^ 4 = (Γ.ρ.N ^ 2) ^ 2 by ring]
    gcongr
    norm_cast; omega
  · simp only [Gains.under, Gains.quantum, id, Nat.cast_one, one_mul, mul_div_assoc]

end Glaze.Game.Quantum.Pool
