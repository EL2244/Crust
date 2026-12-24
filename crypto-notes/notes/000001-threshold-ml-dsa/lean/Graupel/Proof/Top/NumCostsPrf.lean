import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Top.NumThrough
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Statement.Costs
open Graupel.Proof
/-! # Graupel: the calls in a party's step, and the reductions to the PRF and to the hash -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via costs_serve costs_drawn costs_sample)
variable {E : Evaluator} {β γ : Type} {n k d e : ℕ}

/-- A call of an oracle weighs d, a call of the PRF weighs e, and a call of the hash is free. -/
def callRate (d e : ℕ) : Call E → ℕ | .oracle _ => d | .prf .. => e | .hash _ => 0
abbrev Rated (d e : ℕ) (p : Code E β) (n : ℕ) : Prop := Whole.Costs (callRate d e) p n
theorem rated_next {p : Code E β} {f : β → Code E γ} (h : Rated d e p n) (l : n ≤ k) (h' : ∀ a, Rated d e (f a) (k - n)) :
    Rated d e (p >>= f) k := (costs_add h h').mono (by omega)
theorem rated_oracle (z : Oracle) : Rated d e (oracle (E := E) z) d := costs_call _ le_rfl
theorem rated_hash (x : HashInput E) : Rated d e (hash x) 0 := costs_call _ le_rfl
theorem rated_forEach {m : ℕ} {L : Fin m → Option β} {f : Fin m → β → Code E γ} (h : ∀ a v, Rated d e (f a v) n) :
    Rated d e (forEach L f) (m * n) := costs_each fun _ => costs_elim costs_pure fun _ => costs_map (h ..)
theorem rated_digest (pk msg) : Rated (E := E) d e (digest shake pk msg) (d + d) :=
  costs_add (rated_oracle _) fun _ => costs_add (m := 0) (rated_oracle _) fun _ => costs_pure
theorem rated_streams (coin) (extra : Fin 8) : Rated (E := E) d e
    (each (extra + 1) fun b => oracle (.blockId coin (b.castLE extra.2)) >>= fun id => oracle (.streams id)) (8 * (d + d)) :=
  Whole.Costs.mono (costs_each fun _ => costs_add (rated_oracle _) fun _ => rated_oracle _) (Nat.mul_le_mul_right _ extra.2)
variable (p : Secrets) (S : Finset Party)
theorem rated_coins (string u x) : Rated (E := E) d e (coins p string u x) e := costs_call _ le_rfl
theorem rated_pad (m x) : Rated (E := E) d e (pad p S m x) (128 * e) :=
  costs_map (costs_each fun _ => costs_ite (fun _ => costs_call _ le_rfl) costs_pure)
theorem rated_openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Rated d e (commit j o) d) (L r) :
    Rated d e (openAll S commit L r) (128 * d) := costs_map (costs_each fun _ => costs_ite (fun _ => costs_map (h ..)) costs_pure)
theorem rated_commitW (string rid a b) : Rated d e (commitW (E := E) p S string rid a b) (d + 131 * e) := by
  unfold commitW; dsimp only
  repeat' first
    | exact costs_pure
    | (apply rated_next; · first | exact rated_oracle _ | exact rated_coins .. | exact rated_pad ..
       · omega
       intro _)
theorem rated_gated (view r) : Rated d e (gated (E := E) p S view r) (56 * d + 256 * e) := by
  unfold gated; dsimp only
  exact rated_next (rated_forEach (n := e) fun _ _ => costs_call _ le_rfl) (by omega) fun _ =>
    rated_next (rated_forEach (n := e) fun _ _ => costs_call _ le_rfl) (by omega) fun _ =>
    costs_then (rated_forEach fun _ _ => costs_map (rated_oracle _)) (by omega)
theorem rated_pick (A μ w) : Rated d e (pickChallenge (E := E) A μ w) (32 * d) :=
  rated_next (costs_each fun _ => rated_oracle _) (by omega) fun _ =>
    rated_next (costs_each fun _ => costs_map (rated_oracle _)) (by omega) fun _ => costs_pure
theorem rated_shareValue (view a k) : Rated d e (shareValue (E := E) p S view a k) (129 * e) :=
  rated_next (rated_hash _) (by omega) fun _ => rated_next (rated_coins ..) (by omega) fun _ => costs_then (rated_pad ..) (by omega)
theorem rated_shareResponse (rid view a k) : Rated d e (shareResponse (E := E) p S rid view a k) (6 * d + 259 * e) := by
  unfold shareResponse; dsimp only
  repeat' first
    | exact costs_pure
    | (apply rated_next
       · first
         | exact rated_oracle _ | exact rated_hash _ | exact rated_coins .. | exact rated_pad ..
         | exact costs_each fun _ => rated_oracle _ | exact costs_each fun _ => rated_hash _
       · omega
       intro _)
/-- A step makes at most 8,960 calls of oracles and 14,504 calls of the PRF. -/
theorem rated_step (s : State E) (r x) : Rated d e (step s r x) (8960 * d + 14504 * e) := by
  unfold step; dsimp only
  repeat' first
    | exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible apply costs_drawn; intro _)
    | (with_reducible first | apply rated_next | apply costs_then
       · first
         | exact rated_oracle _ | exact rated_hash _ | exact rated_digest .. | exact rated_coins ..
         | exact rated_openAll _ (fun _ _ => rated_oracle _) _ _
         | exact costs_mapM fun _ => rated_hash _
         | exact rated_forEach fun _ _ => rated_commitW ..
         | exact rated_gated ..
         | exact rated_forEach fun _ _ => rated_shareValue ..
         | exact rated_forEach fun _ _ => rated_shareResponse ..
         | exact rated_streams ..
         | exact rated_forEach fun _ _ => costs_add (rated_openAll _ (fun _ _ => rated_oracle _) ..) fun y =>
             Option.rec costs_pure (fun _ => costs_map (rated_pick ..)) y
       · omega
       try intro _)
    | split

/-! ## The two outer reductions -/
variable (F : Primitives E) (T N : ℕ) (mo : Moment) (C : Finset Party) {Z σ : Type} {V : Z → Type} {w : Z → ℕ} {ora : (z : Oracle) → Prog Z V z.Ans}
theorem costs_opening (h : ∀ z, Whole.Costs w (ora z) d) : Whole.Costs w (opening F T N C ora) (d * 3) :=
  costs_map (costs_via (w := fun _ => d) h (Whole.costs_of_calls (c := fun _ => true)
    (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one d).ge))
theorem costs_verdict (h : ∀ z, Whole.Costs w (ora z) d) (f g) : Whole.Costs w (verdict F T N mo ora f g) (d * 4) :=
  costs_map (costs_via (w := fun _ => d) h (Whole.costs_of_calls (c := fun _ => true)
    ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩ fun _ => (mul_one d).ge))
theorem costs_hosting {answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)} (h : ∀ z, Whole.Costs w (ora z) d)
    (h' : ∀ p x u, Whole.Costs w (answer p x u) (callRate d e x)) (x g) :
    Whole.Costs w (hosting F T N ora answer x g) (if x.isOracle then d else 8960 * d + 14504 * e) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (h z)
  · exact costs_ite (fun _ => costs_map (costs_elim trivial fun y => costs_serve (h' _) (rated_step ..) _)) trivial
  · trivial
  · exact x.elim
theorem costs_keyed {hidden : (c : PrfCall) → Prog Z V c.Ans} (h : ∀ c, Whole.Costs w (hidden c) e) (p j x) :
    Whole.Costs w (keyed F C hidden p j x) e := costs_ite (fun _ => costs_pure) (h _)
theorem pays_toPrf : Pays (toPrf F T N mo C) (fun _ => e) d (fun x => if x.isOracle then d else 8960 * d + 14504 * e) (d * 3) (d * 4) := by
  have side (z : Oracle) : Whole.Costs (sided (fun _ : PrfCall => e) d)
      (call (Sum.inr z) : Prog _ (Two PrfCall.Ans Oracle.Ans) _) d := costs_call _ le_rfl
  refine ⟨fun _ => costs_map (costs_opening F T N C side), fun x s => ?_, fun _ _ => costs_verdict F T N mo side ..⟩
  dsimp only [toPrf]
  refine costs_hosting F T N side ?_ x s
  rintro p (z | x | ⟨j, x⟩) u
  exacts [costs_map (side z), trivial, costs_map (costs_keyed F C (fun c => costs_call (Sum.inl c) le_rfl) ..)]
theorem pays_toCollision :
    Pays (toCollision F T N C) (fun _ => 0) d (fun x => if x.isOracle then d else 8960 * d + 14504 * d) (d * 3) 0 := by
  have side (z : Cell) : Whole.Costs (sided (fun _ : Empty => 0) d)
      (call (Sum.inr z) : Prog _ (Two Nothing Cell.Ans) _) d := costs_call _ le_rfl
  refine ⟨fun _ => costs_map (costs_opening F T N C fun z => side (.inl z)), costs_hosting F T N (fun z => side (.inl z)) ?_,
    fun _ _ => trivial⟩
  rintro p (z | x | ⟨j, x⟩) u
  exacts [costs_map (side (.inl z)), trivial, costs_map (costs_keyed F C (fun c => side (.inr c)) ..)]
theorem profile_toPrf : (toPrf F T N mo C).Profile Move.isOracle (fun _ => false) fun _ => 1 := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨_, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem profile_toCollision : (toCollision F T N C).Profile Move.isOracle (fun _ => false) fun _ => 1 := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨_, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem asks_prf (A : Adversary F T N) (M : ℕ) (sends : Sends Move.isOracle A M) :
    Asks ((toPrf F T N mo C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N mo C) ((pays_toPrf F T N mo C (d := 0) (e := 1)).own (k := 2 ^ 14) sends
    (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)) ()
end Graupel
