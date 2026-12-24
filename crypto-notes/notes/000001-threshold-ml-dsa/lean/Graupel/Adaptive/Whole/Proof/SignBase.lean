import Graupel.Adaptive.Whole.Proof.SignPlan
import Graupel.Proof.Release.Counts
import Graupel.Proof.Release.SignBase
import Graupel.Proof.SignLabelTie
import Graupel.Proof.SignTableAsked
open Common.Hop
/-! # Graupel under adaptive corruption: the rules of the ideal signer, step by step -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Common Graupel.Lock Graupel.Adaptive Graupel.Proof
open Common (Game Layer)
open Graupel.Proof.Sign.Table (routed via_code via_forges)
open scoped ENNReal
variable {Q Q' Z I α β β' γ δ ρ σ κ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {C : Caps}

/-- The strings after a call of the static rules, which leads from the tries t to the tries t'. -/
def Strings.note (n : Strings) (t t' : Tries β) (y : Sign.Call Z γ) : Strings := { n with record := n.record.next t t' y }
theorem Strings.note_congr (n : Strings) {t u : Tries β} {t' u' : Tries β'} (h : t.stage = t'.stage) (m : u.mus = u'.mus)
    (y : Sign.Call Z γ) : n.note t u y = n.note t' u' y := congrArg (fun r => { n with record := r }) (n.record.next_congr h m y)
theorem Strings.note_ora (n : Strings) (t t' : Tries β) {y : Sign.Call Z γ} (h : y.isOra) : n.note t t' y = n :=
  congrArg (fun r => { n with record := r }) (n.record.next_ora t t' h)
/-- The tries that the last step reads. -/
def listed (rel : Bool) (s : (Tries β × σ) × Strings) : Tries β := if rel then { s.1.1 with mus := s.2.record.freed } else s.1.1
theorem forges_eq (c : Code R V β γ ρ σ) (pk rel o) (s : (Tries β × σ) × Strings) :
    forges c pk rel o s = c.forges pk o (listed rel s, s.1.2) := rfl
variable (C) (code : κ → Code R V β γ ρ σ) (last : κ → Last C R) (key : κ → PK)
/-- A call of the static rules, with the strings. -/
def noting (y : Sign.Call Z γ) (s : State κ β σ) : Prog Q R (y.Reply V ρ × State κ β σ) :=
  (fun r => (r.1, s.1, r.2, s.2.2.note s.2.1.1 r.2.1 y)) <$> (code s.1).serve C (key s.1) y s.2.1
theorem hosting_ora (z : Z) (s) : hosting C code last key (.ora z : Call Z γ) s = noting C code key (.ora z) s := Functor.map_map ..
theorem hosting_more (x : γ) (s) : hosting C code last key (.more x : Call Z γ) s = noting C code key (.more x) s := Functor.map_map ..
theorem hosting_moment (x) (s) : hosting C code last key (.moment x : Call Z γ) s = noting C code key (.use (.moment x)) s :=
  Functor.map_map ..
theorem hosting_round (x) (s) : hosting C code last key (.round x : Call Z γ) s =
    (fun r => (r.1, s.1, s.2.1, r.2)) <$> (last s.1).serve s.2.1.1.stage x s.2.2 := Functor.map_map ..
variable {C}

/-! ## Routes -/
/-- The code of the last round with its calls sent through r. -/
def Last.routed (r : (x : Q) → Prog Q' R' (R x)) (e : Last C R) : Last C R' :=
  ⟨fun τ j sd => (e.hide τ j sd).via r, fun τ h l' => (e.centres τ h l').via r⟩
theorem via_round (r : (x : Q) → Prog Q' R' (R x)) (e : Last C R) (stage x s) :
    (e.serve stage x s).via r = (e.routed r).serve stage x s := by
  rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩ <;> simp only [Last.serve] <;> split <;> (try split_ifs) <;> try rfl
  · simp only [Hop.via_bind, Hop.via_pure, Sign.Table.via_sample, Sign.Table.via_each]
    refine congrArg _ (funext fun sd => congrArg (· >>= _) (congrArg _ (funext fun j => ?_)))
    split_ifs <;> rfl
  all_goals exact Hop.via_map ..
theorem routed_real (E : Engine) (r : (x : Q) → Prog Q' R' (R x)) (up : (z : Inner) → Prog Q R z.Ans) (D) :
    (real C E up D).routed r = real C E (fun z => (up z).via r) D := by
  simp only [Last.routed, real, Hop.via_bind, Sign.Table.via_sample, Sign.Table.via_each]
theorem real_round (E : Engine) (up : (z : Inner) → Prog Q R z.Ans) (D stage x s) :
    (real C E up D).serve stage x s = ((real C E call D).serve stage x s).via up := by
  rw [via_round, routed_real]; simp only [Sign.Table.via_call]
theorem via_hosting (r : (x : Q) → Prog Q' R' (R x)) (last : κ → Last C R) (x : Call Z γ) (s) :
    (hosting C code last key x s).via r = hosting C (fun k => routed r (code k)) (fun k => (last k).routed r) key x s := by
  have old (y : Sign.Call Z γ) : (noting C code key y s).via r = noting C (fun k => routed r (code k)) key y s :=
    (Hop.via_map ..).trans (congrArg _ (via_code ..))
  rcases x with z | x | x | x
  · rw [hosting_ora, hosting_ora]; exact old _
  · rw [hosting_more, hosting_more]; exact old _
  · rw [hosting_moment, hosting_moment]; exact old _
  · simp only [hosting_round, Hop.via_map, via_round]
theorem via_forged (r : (x : Q) → Prog Q' R' (R x)) (c : Code R V β γ ρ σ) (pk rel o s) :
    (forges c pk rel o s).via r = forges (routed r c) pk rel o s := via_forges ..

/-- The law of a call of the last round at fixed tables reads the laws of the two parts of the code alone. -/
theorem fixed_round {e : Last C R} {e' : Last C R'} {G : (x : Q) → R x} {G' : (x : Q') → R' x}
    (hide : ∀ τ j sd, fixed G (e.hide τ j sd) = fixed G' (e'.hide τ j sd))
    (centres : ∀ τ h l', fixed G (e.centres τ h l') = fixed G' (e'.centres τ h l')) (stage x s) :
    fixed G (e.serve stage x s) = fixed G' (e'.serve stage x s) := by
  rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩ <;> simp only [Last.serve] <;> split
  · split
    · rw [fixed_bind, fixed_bind]
      refine congrArg₂ _ rfl (funext fun sd => ?_)
      rw [fixed_bind, fixed_bind, Sign.Labels.fixed_each, Sign.Labels.fixed_each]
      refine congrArg₂ _ (congrArg _ (funext fun j => ?_)) rfl
      split; exacts [hide .., rfl]
    · rfl
  · rfl
  · split <;> rfl
  · rfl
  · split
    · rw [fixed_map, fixed_map, centres]
    · rfl
  · rfl

/-! ## Counts -/
section
variable {mark : Q → Bool} {d w : ℕ} {e : Last C R}
/-- A call of the last round reads at most 128 masks, or the centres once. -/
theorem calls_round (hide : ∀ τ j sd, Law.Calls mark (e.hide τ j sd) d) (centres : ∀ τ h l', Law.Calls mark (e.centres τ h l') w)
    (stage x s) : Law.Calls mark (e.serve stage x s) (128 * d + w) := by
  rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩ <;> simp only [Last.serve] <;> split <;> (try split_ifs) <;> try trivial
  · refine calls_le (n := 0) (m := 128 * d) (calls_sample _) (fun sd => calls_le (m := 0) (calls_each (n := d) fun j => ?_)
      (fun _ => trivial) le_rfl) (by omega)
    split_ifs; exacts [hide .., trivial]
  all_goals exact Law.calls_mono (Law.calls_map.2 (centres ..)) (by omega)
theorem calls_real (E : Engine) {up : (z : Inner) → Prog Q R z.Ans} (h : ∀ z, Law.Calls mark (up z) 0) (D stage x s) :
    Law.Calls mark ((real C E up D).serve stage x s) 0 := by
  rw [real_round]; exact Lock.calls_none h _
end
/-- A layer whose steps make at most k marked calls each, around a caller with n calls of any kind. -/
theorem calls_all {I' α' : Type} (L : Layer I R α I' R' α') {d : Q' → Bool} {A : I → Prog Q R α} {a k b n : ℕ}
    (first : ∀ i, Law.Calls (onBelow d) (L.first i) a) (host : ∀ x s, Law.Calls (onBelow d) (L.host x s) k)
    (last : ∀ y s, Law.Calls (onBelow d) (L.last y s) b) (h : ∀ i, Law.Calls (fun _ => true) (A i) n) (i) :
    Law.Calls d (L.run A i) (a + k * n + b) := by
  have own : L.Own (fun _ => false) (onBelow d) A (a + k * n + b) :=
    (Pass.owns _ _ _ _ _ _ _ _ L (fun _ => false) _ A n h).2.1 (fun _ j => k * j + b) _
      ⟨fun i => Law.spends_of_calls (first i) (by omega) fun _ _ u => by omega,
        fun x t j _ => Law.spends_of_calls (host x t) (by rw [Nat.mul_succ]; omega) fun _ _ u => by rw [Nat.mul_succ] at u; omega,
        fun y t j => Law.calls_mono (last y t) (by omega)⟩
  simpa only [zero_add] using calls_layer (o := fun _ => false) (o' := d) (c := id) (k := 1) (q := 0) (fun _ _ e => nomatch e) (by decide) own
    (fun _ => calls_none _) i
end Graupel.Falls.Signer
