import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.CostsLayers
import Graupel.Turns.Whole.Proof.Pass.SignTokens
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the layer toTokens plays the signer with tokens until its flag is up -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common
open Common (Game Layer)
open Graupel.Proof.Hops Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign.Tokens (Spread off_clash eMask flag out above Carry carry_step carry_last above_up ending_flag)
open Graupel.Turns.Whole.Pass.Flag (kept above_kept forging_eq)
open Graupel.Release (Freed read)
open scoped ENNReal

namespace Played
section
variable {I Q α Z β γ : Type} {R : Q → Type} {V : Z → Type} {E : Two.Sign.Engine}
/-- A bound at each table on which no two strings have masks that agree holds for drawn tables, up to eMask. -/
theorem compare_off {Γ Γ' : Game I R α} (P : Up.Part Γ (Sign.Top.dist E)) (P' : Up.Part Γ' (Sign.Top.dist E)) (A : I → Prog Q R α)
    (h : ∀ g, Spread g → (Γ.fix (P.pull g)).worth A ≤ (Γ'.fix (P'.pull g)).worth A) : Γ.chance A ≤ Γ'.chance A + eMask := by
  have : ∀ z : Sign.Top, Countable (z.Ans E) := by rintro ((z | _ | _ | _) | _ | _ | _) <;> infer_instance
  rw [Common.Hop.chance_eq, Common.Hop.chance_eq, ← Moment.tables.1 _ _ _ _ _ _ _ P.e P.m _ P.inj P.law,
    ← Moment.tables.1 _ _ _ _ _ _ _ P'.e P'.m _ P'.inj P'.law]
  exact off_clash fun g s => by
    rw [Up.fixed_via, Up.fixed_via]; exact (Up.worth_on ..).symm.trans_le ((h g s).trans_eq (Up.worth_on ..))
/-- The first step of a game, from a program on its oracles. -/
theorem avg_lowered (g : (z : Z) → V z) (p : Prog Z V β) (f : β → γ) (F : γ → ℝ≥0∞) :
    avg (fixed g (raise (f <$> p.via fun z => call (Sum.inr z) : Prog (Empty ⊕ Z) (Two Nothing V) γ))) F = avg (fixed g p) fun b => F (f b) :=
  (congrArg (avg · F) ((congrArg (fixed g) ((raise_map ..).trans (congrArg _ (raise_lower p)))).trans (fixed_map ..))).trans (avg_map ..)
end
section
variable {C : Sign.Caps} {E : Two.Sign.Engine} {g : (z : Sign.Top) → z.Ans E}
open Graupel.Proof.Sign in
/-- From the start of the attempts, the layer toTokens plays the signer with tokens until its flag is up. -/
theorem carry_from (spread : Spread g) (p : Prog Tokens.Call (Tokens.Call.Reply E) Sign.Output) (k : Holder × GeneratorSeed) :
    val (fun x s => fixed g ((fun r => (r.1, (s.1.1, r.2), Whole.Pass.noted s.2 s.1.2.1.1 r.2.1.1 x)) <$> Tokens.answer C E s.1.1 x s.1.2))
      (fun o s => fixed g (Up.Held.forging o s.1.1.1.pk s.2.freed) true) p ((k, (Tries.start, ()), fun _ => none), Freed.start) ≤
    val (above (kept C E g)) (fun o u => fixed g (Tokens.Listed.wins (signing C E u.2.1.1) u.2.1.1.1.pk (out flag o u.1.2) (read u.2)) true) p
      ((fun _ => none, false), (k, Tries.start, ()), Freed.start) := by
  refine Tokens.Tool.val_le_won (h' := above (kept C E g))
    (fun (s : _ × Freed) u => Carry g s.1 (u.1, u.2.1) ∧ s.2 = u.2.2) (fun u => u.1.2 = true) (fun _ _ => PMF.coe_le_one ..)
    (fun a u w => ?_) (above_up _) ?_ ?_ p _ _ ⟨⟨rfl, fun _ => ⟨none, rfl, nofun⟩⟩, rfl⟩
  · rw [w]; exact (ending_flag (C := C) (g := g) (μ := id) ((u.2.1.1, read u.2))).ge
  · rintro o ⟨s, n⟩ ⟨c, t, _⟩ ⟨rel, rfl⟩
    exact carry_last (μ := fun s => ({ s.1 with mus := n.freed }, s.2)) (v := fun o pk _ => Up.Held.forging o pk n.freed)
      (fun k o s => forging_eq k o _ s) o s (c, t) rel
  · rintro x ⟨s, n⟩ ⟨c, t, _⟩ F F' ⟨rel, rfl⟩ one won next
    have same : t.2.1 = s.2.1.1 := congrArg (·.2.1) rel.1
    rw [above_kept, same]
    refine le_of_eq_of_le ?_ (carry_step spread x s (c, t) (fun r => F (r.1, r.2, Whole.Pass.noted n s.2.1.1 r.2.2.1.1 x)) _ rel
      (fun _ => one _) (fun r w => won _ w) fun r s' u' k => next _ _ _ ⟨k, ?_⟩)
    · rw [fixed_map, fixed_map, mean_map, mean_map]
    · exact congrArg (Whole.Pass.noted n s.2.1.1 · x) (congrArg (·.2.1) k.1).symm
end
section
variable {C : Sign.Caps} {E : Two.Sign.Engine} (g : (z : Sign.Top) → z.Ans E)
/-- An oracle call keeps the state, in both games. -/
theorem tokens_ora (z s) : ((Whole.Pass.tokens C E).fix g).host (.ora z) s = .pure (g z, s) := rfl
theorem sign_ora (e : (z : Empty) → Nothing z) (z s t F) :
    avg ((((Whole.Pass.sign C E).fix g).under (Sign.Tokens.toTokens E flag) e).host (.ora z) (s, t)) F = F (g z, s, t) := by
  refine (Up.avg_under ..).trans ((val_ask ..).trans ?_)
  have h : ((Whole.Pass.sign C E).fix g).host (.ora z) t = PMF.pure (g z, t) := (Up.host_on ..).trans rfl
  exact (congrArg (avg · _) h).trans ((avg_pure _ _).trans (val_ret ..))
/-- The two games at a fixed table, in the terms of the proof on a pass. -/
theorem val_tokensAt (q : Prog Sign.Tokens.Call (Sign.Tokens.Call.Reply E) Sign.Output) (s) :
    val ((Whole.Pass.tokens C E).fix g).host ((Whole.Pass.tokens C E).fix g).fin q s =
      val (fun x s => fixed g ((fun r => (r.1, (s.1.1, r.2), Whole.Pass.noted s.2 s.1.2.1.1 r.2.1.1 x)) <$>
        Sign.Tokens.answer C E s.1.1 x s.1.2)) (fun o s => fixed g (Up.Held.forging o s.1.1.1.pk s.2.freed) true) q s :=
  congrArg₂ (val · · q s) (funext₂ fun _ _ => Up.host_on ..) (funext₂ fun _ _ => Up.fin_on ..)
theorem val_signAt (e : (z : Empty) → Nothing z) (q : Prog Sign.Tokens.Call (Sign.Tokens.Call.Reply E) Sign.Output) (u) :
    val (((Whole.Pass.sign C E).fix g).under (Sign.Tokens.toTokens E flag) e).host
      (((Whole.Pass.sign C E).fix g).under (Sign.Tokens.toTokens E flag) e).fin q u =
    val (above (kept C E g)) (fun o u => fixed g (Sign.Tokens.Listed.wins (Sign.signing C E u.2.1.1) u.2.1.1.1.pk (out flag o u.1.2)
      (read u.2)) true) q u := by
  have e' : Up.beside e ((Whole.Pass.sign C E).fix g).host = Sign.Tokens.beneath (kept C E g) := by
    funext y t; rcases y with x | z
    · exact Up.host_on ..
    · exact z.elim
  refine congrArg₂ (val · · q u) (funext₂ fun x u => ?_) (funext₂ fun a u => ?_)
  · exact congrArg (fun h => (lawWith h ((Sign.Tokens.toTokens E none).host x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) e'
  · exact (val_ret ..).trans (Up.fin_on ..)
theorem ora_carry (e : (z : Empty) → Nothing z) (x s s' u F F') (hx : x.isOra) (h : ∀ r, F (r, s) ≤ F' (r, s', u)) :
    avg (((Whole.Pass.tokens C E).fix g).host x s) F ≤
      avg ((((Whole.Pass.sign C E).fix g).under (Sign.Tokens.toTokens E flag) e).host x (s', u)) F' := by
  rcases x with z | _ | _ | _ | _ <;> try cases hx
  rw [tokens_ora, sign_ora, avg_pure]; exact h _
end
end Played
open Played in
/-- The layer toTokens plays the signer with tokens until its flag is up, for both origins. -/
theorem carries : Carried := fun o B => by
  have : IsEmpty (Sign.Tokens.toTokens engine flag).Z := inferInstanceAs (IsEmpty Empty)
  unfold tokens sign toTokens both
  refine le_of_le_of_eq ?_ (congrArg (· + eMask) (IdealKeygen.chance_relayed (Sign.Tokens.toTokens engine flag)
    (Whole.Pass.sign caps engine) (o := Sign.Tokens.Call.isOra) (o' := Sign.Call.isOra) (no := Tamper.any) (no' := Tamper.any)
    (Two.Whole.Wide.Tokens.counts_toTokens flag).profile (fun _ => trivial) (fun _ _ => trivial) none (id : GeneratorSeed × Tamper.Near → _)
    (fun _ s => s) (fun d s => (true, (Tamper.shifted d s.1.1, s.1.2), s.2)) id id (fun _ s => s) _ (fun (c : o.Choice) κ _ => low o c κ)
    (fun κ s => (IdealKeygen.halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)) B).symm)
  refine compare_off (IdealKeygen.partTwice (Up.Part.self _) _ _ _ _ _ _) (IdealKeygen.partTwice ((Up.Part.self _).bare _) _ _ _ _ _ _)
    B fun g spread => ?_
  refine le_of_eq_of_le (IdealKeygen.worth_twice rfl _ _ _ _ .rfl .rfl .rfl .rfl B)
    (le_of_le_of_eq ?_ (IdealKeygen.worth_twice (Up.fix_comp ..) _ _ _ _ .rfl .rfl .rfl .rfl B).symm)
  refine (avg_lowered ..).trans_le (le_of_le_of_eq ?_ ((IdealKeygen.avg_first _ _ rfl _ _ _ _ _ _ .rfl .rfl _).trans
    (avg_lowered ..)).symm)
  refine avg_le_avg fun κ _ => le_of_le_of_eq ?_ (val_ret ..).symm
  refine IdealKeygen.ahead_all ?_ ?_ ?_ _
  · exact fun x F F' hx u => ora_carry _ _ x _ _ _ F F' hx u
  · exact fun _ => rfl
  · exact fun c k _ => ⟨rfl, fun q => Tamper.early_all (fun x F F' hx u => ora_carry _ _ x _ _ _ F F' hx u)
      (fun d q h => ⟨h, (val_tokensAt _ q _).trans_le ((carry_from spread q _).trans_eq (val_signAt _ _ q _).symm)⟩) q⟩
end Graupel.Turns.Keys.WithTokens
