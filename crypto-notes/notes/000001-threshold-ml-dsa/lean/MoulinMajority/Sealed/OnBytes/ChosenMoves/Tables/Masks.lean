import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Veils
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Pins
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
/-! # The first bytes of hashes of committees come from a mask, which is drawn first -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem}
variable (T) in
/-- The hashes of committees. -/
def cohorts (G : Setup) : Cloak (T := T) G where
  at' w := cohortAt w.1
  base _ := fn
  hashed w f ρ e := by obtain ⟨y, rfl, -⟩ := cohort_form e; exact ⟨rfl, _, rfl⟩
  outside w f _ := ⟨id, rfl⟩
  free _ _ h := h.2
theorem lazy_open (p : Octets G β) : lazy (Veiled.law G) (open' p) (fun _ => none) = lazy (Octet.law G) p fun _ => none :=
  tools.tables.1 _ _ _ _ _ (Octet.law G) (Veiled.law G) Sum.inl (fun _ => id) p Sum.inl_injective fun _ => PMF.map_id _
/-- The cells of the mask may be drawn first. -/
theorem pin_masks (pk : Party G → Bytes) (c₀ : Low → Mask) (P : Askeds G Prop) : lazy (Veiled.law G) (P.via ((cohorts T G).after (pk, c₀))) (fun _ => none) =
    (unif (Low → Mask)).bind fun c => lazy (Octet.law G) (P.via (asBytes T (pk, c))) fun _ => none := by
  refine (pin_class (V := Veiled.Ans G) (e := Sum.inr) (m := fun _ (y : Mask) => y) _ Sum.inr_injective (fun _ => PMF.map_id _) _).trans (congrArg₂ PMF.bind (unif_eq ..) (funext fun c => ?_))
  let pin := pinAll (V := Veiled.Ans G) Sum.inr (fun _ (y : Mask) => y) c
  have left (z : Octet G) : pin (.inl z) = call (R := Veiled.Ans G) (.inl z) := pinAll_out c (by rintro ⟨_, e⟩; cases e)
  have right (y : Low) : pin (.inr y) = .ret (c y) := pinAll_in (V := Veiled.Ans G) Sum.inr_injective c y
  have plain {γ} (p : Octets G γ) : (open' p).via pin = open' p := by
    rw [open', Common.via_via]; exact congrArg p.via (funext fun z => (bind_pure _).trans (left z))
  have one (f : Fun) : ((cohorts T G).veil (pk, c₀) f).via pin = open' (pinLeft T (pk, c) (.inr (.inl f))) := by
    rw [Cloak.veil, pinLeft]
    show Prog.via pin (match cohortAt pk f with | some ρ => _ | none => _) = open' ((cohortAt pk f).elim _ _)
    cases cohortAt pk f with
    | none => exact plain _
    | some ρ =>
      show pin (.inl _) >>= _ = _
      rw [left]
      exact congrArg (Prog.ask (R := Veiled.Ans G) (.inl (.inr (.inl f)))) (funext fun y => by show pin (.inr _) >>= _ = _; rw [right]; rfl)
  rw [← lazy_open, Common.via_via, open', Common.via_via]
  refine congrArg (fun r => lazy (Veiled.law G) (P.via r) fun _ => none) (funext fun z => ?_)
  rcases z with (z | f | z) | x | y
  exacts [(bind_pure _).trans (left _), one f, (bind_pure _).trans (left _), plain _, one _]
theorem kept_same (pk : Party G → Bytes) (c c' : Low → Mask) (win : Goal (layered (wire K G)) α) (A y) : kept K (pk, c) win A y = kept K (pk, c') win A y := by
  have a : answering K (pk, c) (fun z => (.ask (.inl z) .ret : Askeds G _)) (keeping pk) = answering K (pk, c') (fun z => .ask (.inl z) .ret) (keeping pk) :=
    funext fun x => funext fun g => by cases x <;> rfl
  simp only [wholly, a]; rfl
set_option exponentiation.threshold 600 in
theorem masking : Masks := fun G T K _ win _ _ A sw hv hM => by
  have a : asPlain = fun w => (cohorts T G).before w := funext fun w => funext fun z => by rcases z with (z | f | z) | x | y <;> rfl
  rw [a]
  refine (veils_at (cohorts T G) _ (Nat.two_pow_pos _) card_low sw hv hM).trans_eq (congrArg (· + _) ?_)
  rw [chance_kept, chance_kept]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ?_
  simp only [drawn, lazy]
  refine congrArg _ (funext fun u => congrArg _ (funext fun hedge => congrArg _ (funext fun x => ?_)))
  refine (congrArg _ (funext fun c₀ => pin_masks _ c₀ _)).trans ?_
  refine Eq.trans (congrArg _ (funext fun c₀ => congrArg _ (funext fun c => ?_))) (PMF.bind_const (unif (Low → Mask)) _)
  exact congrArg (fun p => lazy (Octet.law G) (Prog.via (asBytes T (RealKem.publicKeys K x, c)) p) fun _ => none) (kept_same ..)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
