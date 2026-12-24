import Graupel.Proof.Strong.Release.SignBase
import Graupel.Turns.Keys.Proof.Tokens.Carried
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the layer toTokens plays the signer with tokens until its flag is up -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common
open Common (Game Layer)
open Graupel.Proof.Hops Graupel.Proof.Hops.Tool
open Graupel.Release.Marks (Points noting yields_beaten)
open scoped ENNReal

namespace Played
open Graupel.Proof.Sign
open Graupel.Proof.Sign.Tokens hiding Points
variable {C : Caps} {E : Two.Sign.Engine} {g : (z : Top) → z.Ans E}
variable (C E g) in
/-- Graupel's signer with the record, at a fixed table. -/
def kept (x : Sign.Call Top Sign.Batch) (t : ((Holder × GeneratorSeed) × Tries E.Block × Unit) × Points) :=
  fixed g (noting C (signing C E) (·.1.pk) x t)
theorem mean_kept (x t n F) : mean (kept C E g x (t, n)) F =
    mean (signed C E g x t) fun r => F (r.1, r.2, n.next t.1.1.pk.A t.2.1 r.2.2.1 x r.1) := by
  rw [kept, noting, fixed_map, mean_map]; rfl
theorem pointing_same {β : Type} (n : Points) (A) (t : Tries β) (x : Sign.Tokens.Shut) (r) : pointing (E := E) n A t t (.lock x) r = n := by
  rw [pointing]; split
  · next a b => exact nomatch a.symm.trans b
  · rfl
/-- The record below the layer follows the calls to the layer. -/
theorem above_kept (x c t n F) : mean (above (kept C E g) x (c, t, n)) F =
    mean (above (signed C E g) x (c, t)) fun r => F (r.1, r.2.1, r.2.2, pointing n t.1.1.pk.A t.2.1 r.2.2.2.1 x r.1) := by
  obtain ⟨e, up⟩ := c
  rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, w⟩
  · rw [above_ora, above_ora, mean_kept]; rfl
  · rw [above_more, above_more, mean_kept]; rfl
  · rw [above_moment, above_moment, mean_kept]
    refine congrArg _ (funext fun ⟨r, u⟩ => ?_)
    have moment (r) : n.next (V := Top.Ans E) (ρ := Common.Dig) t.1.1.pk.A t.2.1 u.2.1 (.use (.moment x) : Sign.Call Top Sign.Batch) r =
      pointing (E := E) n t.1.1.pk.A t.2.1 u.2.1 (.moment x A j) r := by rw [Points.next, pointing]
    cases r <;> simp only [Option.elim, moment]
  · by_cases c : ∀ o ∈ e x.τ, ¬ lockLength #o.A ≤ 10380
    · rw [above_unlocked _ _ _ c, above_unlocked _ _ _ c, pointing_same]
    simp only [not_forall, not_not] at c
    obtain ⟨o, a, c⟩ := c
    obtain ⟨k, t, ⟨⟩⟩ := t
    rw [above_lock _ _ _ a c, above_lock _ _ _ a c, mean_kept, mean_signed, mean_signed]
    by_cases r : ∀ m b z, t.stage x.τ ≠ .ready m b z
    · rw [serve_locked _ _ _ _ (y := o.close x c) r]
      refine (mean_pure ..).trans (Eq.trans ?_ (mean_pure ..).symm)
      have : n.used k.1.pk.A t t (.lock (o.close x c)) none = n := by
        rw [Points.used]; split
        exacts [(r _ _ _ ‹_›).elim, rfl]
      exact congrArg (fun m => F (none, (e, up), (k, t, ()), m)) (this.trans (pointing_same ..).symm)
    simp only [not_forall, not_not] at r
    obtain ⟨m, b, z, r⟩ := r
    rw [serve_lock _ _ _ _ (y := o.close x c) r, fixed_map, mean_map, mean_map]
    refine congrArg _ (funext fun y => congrArg (fun m => F (some _, _, _, m)) ?_)
    have r' : t.stage (o.close x c).τ = .ready m b z := r
    have shut : (t.closed (o.close x c)).stage x.τ = .over := update_self ..
    simp only [Points.next, Points.used, pointing, r, r', shut]; exact if_congr Iff.rfl rfl rfl
  · by_cases c : ∀ o ∈ e τ, o.tested
    · rw [above_untested _ _ _ c, above_untested _ _ _ c]; rfl
    simp only [not_forall] at c
    obtain ⟨o, a, c⟩ := c
    by_cases p : o.Passes w
    swap; · rw [above_fails _ _ _ a c p, above_fails _ _ _ a c p]; rfl
    cases y : o.y with
    | none => rw [above_bare _ _ _ a c p y, above_bare _ _ _ a c p y]; rfl
    | some v => rw [above_spare _ _ _ a c p y, above_spare _ _ _ a c p y, mean_kept]; rfl
theorem won_flag (n : Points) (pk y) : fixed g (won (· = flag) n (Up.hashing call) pk (out flag y true)) true = 1 :=
  (congrArg (fixed g · true) (if_pos rfl)).trans (PMF.pure_apply_self _)
/-- The flag lists no signature. Any other output meets the same test below. -/
theorem last_le (n : Points) (pk y up) : fixed g (n.beaten (Up.hashing call) pk y) true ≤
    fixed g (won (· = flag) n (Up.hashing call) pk (out flag y up)) true := by
  cases up
  swap; · exact (PMF.coe_le_one ..).trans_eq (won_flag ..).symm
  by_cases c : y = flag
  · rw [(yields_beaten n pk (fun y => .call g _) y).fixed, c, decide_eq_false, PMF.pure_apply_of_ne false true nofun]
    · exact zero_le
    · rintro ⟨f, hf, -⟩; cases hf
  · simp only [won, out, if_neg c, Bool.false_eq_true, if_false, le_refl]
/-- From the start of the attempts, the layer toTokens plays the signer with tokens until its flag is up. -/
theorem carry_from (spread : Sign.Tokens.Spread g) (p : Prog Sign.Tokens.Call (Sign.Tokens.Call.Reply E) Sign.Output) (k : Holder × GeneratorSeed) :
    val (fun x s => fixed g ((fun r => (r.1, (s.1.1, r.2), pointing s.2 s.1.1.1.pk.A s.1.2.1.1 r.2.1.1 x r.1)) <$> answer C E s.1.1 x s.1.2))
      (fun y s => fixed g (s.2.beaten (Up.hashing call) s.1.1.1.pk y) true) p ((k, (Tries.start, ()), fun _ => none), Points.start) ≤
    val (above (kept C E g)) (fun y u => fixed g (won (· = flag) u.2.2 (Up.hashing call) u.2.1.1.1.pk (out flag y u.1.2)) true) p
      ((fun _ => none, false), (k, Tries.start, ()), Points.start) := by
  refine Sign.Tokens.Tool.val_le_won (h' := above (kept C E g))
    (fun (s : _ × Points) u => Carry g s.1 (u.1, u.2.1) ∧ s.2 = u.2.2) (fun u => u.1.2 = true) (fun _ _ => PMF.coe_le_one ..)
    (fun a u w => ?_) (above_up _) ?_ ?_ p _ _ ⟨⟨rfl, fun _ => ⟨none, rfl, nofun⟩⟩, rfl⟩
  · rw [w]; exact (won_flag ..).ge
  · rintro y ⟨s, n⟩ ⟨c, t, _⟩ ⟨⟨rfl, -⟩, rfl⟩
    exact last_le ..
  · rintro x ⟨s, n⟩ ⟨c, t, _⟩ F F' ⟨rel, rfl⟩ one top next
    obtain rfl : t = (s.1, s.2.1) := rel.1
    rw [above_kept]
    refine le_of_eq_of_le ?_ (carry_step spread x s _ (fun r => F (r.1, r.2, pointing n s.1.1.pk.A s.2.1.1 r.2.2.1.1 x r.1)) _ rel
      (fun _ => one _) (fun r w => top _ w) fun r s' u' k => next _ _ _ ⟨k, ?_⟩)
    · rw [fixed_map, fixed_map, mean_map, mean_map]
    · exact congrArg (pointing n s.1.1.pk.A s.2.1.1 · x r) (congrArg (·.2.1) k.1).symm
variable (C E) in
/-- The game with one ideal signer, in which the flag is a win. -/
abbrev flagged := Strong.raised (· = flag) (Graupel.Release.Marks.sign C E)
variable (g)
theorem flagged_host (x t) : ((flagged C E).fix g).host x t = kept C E g x t := congrArg (fixed g) (raise_lower _)
/-- An oracle call keeps the state, in both games. -/
theorem tokens_ora (z s) : ((tokens₀ C E).fix g).host (.ora z) s = .pure (g z, s) := rfl
theorem sign_ora (e : (z : Empty) → Nothing z) (z s t F) :
    avg ((((flagged C E).fix g).under (Sign.Tokens.toTokens E flag) e).host (.ora z) (s, t)) F = F (g z, s, t) := by
  refine (Up.avg_under ..).trans ((val_ask ..).trans ?_)
  have h : ((flagged C E).fix g).host (.ora z) t = PMF.pure (g z, t) := (flagged_host ..).trans rfl
  exact (congrArg (avg · _) h).trans ((avg_pure _ _).trans (val_ret ..))
/-- The two games at a fixed table. -/
theorem val_tokensAt (q : Prog Sign.Tokens.Call (Sign.Tokens.Call.Reply E) Sign.Output) (s) :
    val ((tokens₀ C E).fix g).host ((tokens₀ C E).fix g).fin q s =
      val (fun x s => fixed g ((fun r => (r.1, (s.1.1, r.2), pointing s.2 s.1.1.1.pk.A s.1.2.1.1 r.2.1.1 x r.1)) <$>
        answer C E s.1.1 x s.1.2)) (fun y s => fixed g (s.2.beaten (Up.hashing call) s.1.1.1.pk y) true) q s :=
  congrArg₂ (val · · q s) (funext₂ fun _ _ => Up.host_on ..) (funext₂ fun _ _ => Up.fin_on ..)
theorem val_signAt (e : (z : Empty) → Nothing z) (q : Prog Sign.Tokens.Call (Sign.Tokens.Call.Reply E) Sign.Output) (u) :
    val (((flagged C E).fix g).under (Sign.Tokens.toTokens E flag) e).host (((flagged C E).fix g).under (Sign.Tokens.toTokens E flag) e).fin q u =
    val (above (kept C E g)) (fun y u => fixed g (won (· = flag) u.2.2 (Up.hashing call) u.2.1.1.1.pk (out flag y u.1.2)) true) q u := by
  have e' : Up.beside e ((flagged C E).fix g).host = beneath (kept C E g) := by
    funext y t; rcases y with x | z
    · exact flagged_host ..
    · exact z.elim
  refine congrArg₂ (val · · q u) (funext₂ fun x u => ?_) (funext₂ fun a u => ?_)
  · exact congrArg (fun h => (lawWith h ((Sign.Tokens.toTokens E none).host x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) e'
  · refine (val_ret ..).trans (congrArg (fixed g · true) ?_)
    by_cases c : out flag a u.1.2 = flag
    exacts [(congrArg raise (if_pos c)).trans (if_pos c).symm, (congrArg raise (if_neg c)).trans ((raise_lower _).trans (if_neg c).symm)]
theorem ora_carry (e : (z : Empty) → Nothing z) (x s s' u F F') (hx : x.isOra) (h : ∀ r, F (r, s) ≤ F' (r, s', u)) :
    avg (((tokens₀ C E).fix g).host x s) F ≤ avg ((((flagged C E).fix g).under (Sign.Tokens.toTokens E flag) e).host x (s', u)) F' := by
  rcases x with z | _ | _ | _ | _ <;> try cases hx
  rw [tokens_ora, sign_ora, avg_pure]; exact h _
end Played
open Played WithTokens.Played Graupel.Proof.Sign.Tokens in
/-- The layer toTokens plays the signer with tokens until its flag is up, for both origins. -/
theorem carries : Carried := fun o B => by
  have : IsEmpty (Sign.Tokens.toTokens engine flag).Z := inferInstanceAs (IsEmpty Empty)
  unfold Tokens.tokens Strong.sign WithTokens.toTokens WithTokens.both
  refine le_of_le_of_eq ?_ (congrArg (· + eMask) (IdealKeygen.chance_relayed (Sign.Tokens.toTokens engine flag)
    (flagged caps engine) (o := Sign.Tokens.Call.isOra) (o' := Sign.Call.isOra) (no := Tamper.any) (no' := Tamper.any)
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
  · exact fun x F F' hx u => Played.ora_carry _ _ x _ _ _ F F' hx u
  · exact fun _ => rfl
  · exact fun c k _ => ⟨rfl, fun q => Tamper.early_all (fun x F F' hx u => Played.ora_carry _ _ x _ _ _ F F' hx u)
      (fun d q h => ⟨h, (Played.val_tokensAt _ q _).trans_le ((Played.carry_from spread q _).trans_eq (Played.val_signAt _ _ q _).symm)⟩) q⟩
end Graupel.Turns.Keys.Strong.Tokens
