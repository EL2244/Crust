import Graupel.Moves.Quantum.Proof.WalkCountPlay
import Graupel.Moves.Quantum.Proof.WalkRead
/-! # Across resharing, with calls in superposition: the counts of the player of the box -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common Common.Threshold Graupel.Proof Adaptive.Tables
open Graupel.Proof.Whole (sided costs_call costs_map costs_add costs_le costs_ite costs_elim costs_via costs_serve)
variable {E : Evaluator} {L : Line} {kem : Kem} {G α : Type} {σ : Seeded kem} {n : L.Place → ℕ} {c : ℕ}
namespace Count

/-- A call that holds a string weighs 1. -/
abbrev strung (x : (box L σ n).Call G) : ℕ := (Box.strings x).toNat
/-- One query at most, which holds a string only if c is not 0. -/
def One (p : Boxed σ n α) (c : ℕ) : Prop := Law.Plain (Box.queried fun _ => true) p 1 ∧ Whole.Costs strung p c
theorem One.map {β} {p : Boxed σ n α} (h : One p c) (f : α → β) : One (f <$> p) c := ⟨(Quantum.plain_map f).2 h.1, costs_map h.2⟩
theorem one_spot (z : Spot L kem.CT) : One (spot (σ := σ) (n := n) z) c := ⟨⟨rfl, one_pos, fun _ => trivial⟩, costs_call _ (Nat.zero_le _)⟩
theorem one_hash (p) (x : Twin kem) : One (hash (σ := σ) (n := n) p x) 1 :=
  One.map (p := call _) ⟨⟨rfl, one_pos, fun _ => trivial⟩, costs_call _ (Bool.toNat_le _)⟩ _
variable (pub : (box L σ n).Public) (back : Bool) (t : Shell kem n)
theorem one_plain (k x) : One (plain pub t k x) 1 := by
  unfold plain; cases (t.noted.find? _).map _; exacts [one_hash .., one_spot _]
theorem one_reading (v : Vault L kem) (k x r) : One (reading (shelled pub t) v k x r) (paired x) := by
  have pub' : One ((shelled pub t).pub k x) (paired x) := by cases x <;> first | exact one_plain .. | exact one_spot (.own (.inl (.inl k, _)))
  have tab (h y) : One ((tabled (spot (σ := σ) (n := n))).secret v h k y) (paired y) := tabled_secret spot v h k y ▸ (one_spot _).map _
  rcases r with _ | h
  · exact pub'
  show One (ite _ _ _) _
  split
  · cases x <;> try exact tab h _
    dsimp only; cases (t.used.find? _).bind _; exacts [tab h (.capsule ..), ⟨trivial, trivial⟩]
  · exact pub'
theorem costs_named (e p x) : Whole.Costs strung (named pub back t e p x) 1 :=
  costs_ite (fun _ => costs_map (one_spot _).2) (costs_map (one_hash ..).2)
theorem costs_needs (s ek y u) : Whole.Costs strung (needs pub back s ek y u) (Need.paired y) := by
  obtain ⟨t, last⟩ := u
  have prf (u k x) : Whole.Costs strung (supply (shelled pub t) s ek (.prf u k x) t.v) (paired x) :=
    supply_eq t.v s ek u k x (unlogged_shelled pub t) ▸ costs_map (one_reading ..).2
  rcases y with ⟨u, k, x⟩ | _ | _
  · cases u <;> cases x <;> try exact costs_map (prf ..)
    · simp only [needs]; split; exacts [costs_map (costs_named ..), costs_map (one_plain ..).2]
    · refine ⟨Nat.zero_le _, ?_⟩
      rintro (_ | _); exacts [costs_map (costs_named ..), costs_map (one_plain ..).2]
  · show Whole.Costs _ (dite _ _ _) _
    split_ifs <;> trivial
  · trivial
variable (F : Prims E L kem.CT)
theorem costs_shells (x) : Whole.Costs strung (shells pub back F x t) (hatches x) := by
  rcases x with (⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _) | z
  · exact costs_map ((costs_serve (costs_needs pub back s ek) (costs_store (E := E) F s.2 x _) _).mono (by cases x <;> exact le_rfl))
  · exact costs_map (costs_map (one_reading ..).2)
  · refine costs_add (n := 0) (m := 0) (costs_call _ le_rfl) fun _ => costs_add (n := 0) (m := 0) ?_ fun _ => trivial
    generalize t.coins = c
    induction t.used generalizing c with
    | nil => trivial
    | cons y l ih => exact costs_add (n := 0) (m := 0) (costs_ite (fun _ => costs_map (costs_call _ le_rfl)) trivial) ih
  · trivial
  · trivial
  · exact costs_map (one_reading ..).2
theorem plain_widen {p : Boxed σ n α} {j} (h : Law.Plain (Box.queried fun _ => true) p j) :
    Law.Plain (Box.queried fun _ => true) (p.via (widen σ n)) j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact h
  | ask x k ih => cases x <;> exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
/-- The host below the players. -/
def beneath : (y : Hatch L kem ⊕ Oracles) → St kem n → Wider σ n (Two Hatch.Reply Oracles.Ans y × St kem n)
  | .inl x, t => (booked F (shells pub back F) x t).via (widen σ n) | .inr y, t => (·, t) <$> call (Box.Call.other (Sum.inr y))
theorem costs_low (y s) : Whole.Costs strung (beneath pub back F y s) (sided hatches 0 y) := by
  rcases y with x | y
  · refine costs_via (w := strung) (fun c => by cases c <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_
    cases x <;> exact costs_map (costs_shells ..)
  · exact costs_map (costs_call _ le_rfl)
theorem pointwise_low (S rel) : Law.Pointwise (isOracle F) (Box.queried fun _ => true) 1 (Law.nest (checked F S rel).host (beneath pub back F)) := by
  rintro ((((z | z) | _ | _ | _) | _) | _) ⟨s, u⟩ o <;> try cases o
  · exact ⟨call (Box.Call.other (Sum.inr z)), ⟨rfl, one_pos, fun _ => trivial⟩, by rcases s with s | s <;> rfl⟩
  · refine ⟨(u.1.v.peek (shelled pub u.1) z.1 z.2).via (widen σ n), plain_widen (one_reading ..).1, ?_⟩
    refine (congrArg _ ((serve_map _ (call (Sum.inl (Sum.inr z))) (·, s) u).trans (congrArg _ (serve_call ..)))).trans ?_
    simp only [beneath, booked, shells, via_map, Functor.map_map]
theorem skel_serve {Q Q' β τ : Type} {R : Q → Type} {R' : Q' → Type} {S : Quantum.Regs} (h : (x : Q) → τ → Prog Q' R' (R x × τ))
    (fin : α → τ → Prog Q' R' β) (p : Quantum.Tree S Q R α) (s : τ) : (p.serve h fin s).skel = p.skel.serve h s >>= fun r => fin r.1 r.2 := by
  induction p generalizing s with
  | ret a => exact (Quantum.skel_after ..).trans (bind_pure (fin a s))
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (Quantum.skel_after ..).trans ((congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (Law.bind_assoc ..).symm)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o s)
  | layer l f k ih => exact ih s
theorem costs_skel {I Q Q' β γ τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {S : Quantum.Regs} {w : G → ℕ} {w' : Q' → ℕ}
    {first : Prog Q' R' (I × τ)} {host : (x : Q) → τ → Prog Q' R' (R x × τ)} {last : α → τ → Prog Q' R' β}
    {low : (y : Q') → τ' → Prog G RG (R' y × τ')} (a : ∀ y s, Whole.Costs w (low y s) (w' y)) {p : I → Quantum.Tree S Q R α}
    (b : Whole.Costs w' (first >>= fun y => (p y.1).skel.serve host y.2 >>= fun r => last r.1 r.2) c) (out : β × τ' → γ) (u : τ') :
    Whole.Costs w (first.serve low u >>= fun y => ((p y.1.1).serve (Law.nest host low)
      (fun a s => out <$> (last a s.1).serve low s.2) (y.1.2, y.2)).skel) c := by
  have := costs_map (f := out) (costs_serve a b u)
  simp only [serve_seq, _root_.map_bind] at this
  simpa only [skel_serve, Law.serve_serve, bind_map_left] using this
end Count
attribute [local irreducible] rings in
open Walk.Count in
theorem counts : Counts := fun S E L kem F B q d h _ n _ _ cap σ rel back => ⟨cap.1.1, fun pub => by
  let P := checked F S rel
  suffices ∀ low, low = beneath pub back F → (Quantum.after (closed (rings L kem) >>= fun k => (P.first pub.1).serve low
      (fresh (.first pub.1 k.2))) fun y => (B.tree y.1.1).serve (Law.nest P.host low)
        (fun a s => (fun r => Won F true r.1 r.2.2 ∨ ¬ Box.Distinct pub) <$> (P.last a s.1).serve low s.2) (y.1.2, y.2)).Caps Box.strings
          (Law.Plain (Box.queried fun _ => true) · 1) q d (h + 2 ^ 10 * ∑ r, n r) from this _ (funext fun y => by cases y <;> rfl)
  rintro _ rfl
  refine Quantum.caps_of_skel (Quantum.caps_after_none fun y => Quantum.caps_serve _ (cap.1.2 _)
    (fun f s u => by simpa using Quantum.plain_served (pointwise_low pub back F S rel) u s) _) (Whole.Costs.calls (w := strung) ?_ fun _ => le_rfl)
  rw [Quantum.skel_after, ← Prog.bind_eq, LawfulMonad.bind_assoc]
  exact costs_le (n := 0) (costs_via (w := fun _ => 0) (·.elim) (Moves.Count.costs_none _)) (fun k => costs_skel (costs_low pub back F)
    (costs_players (A := fun x => (B.tree x).skel) _ _ _ _ (fun x => (cap.1.2 x).skel) (fun x => (cap.2 x).2.1) pub.1) _ _) (zero_add _).le⟩
end Graupel.Reshare.Moves.Steady.Walk
