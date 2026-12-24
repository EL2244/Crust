import MoulinUnaided.Carries.Proof.Joined.PathGame
import MoulinUnaided.Carries.Witness.ReleasedJoined
import MoulinUnaided.Proof.Released.PathGame
/-! # Paths in the joined game, for any answers of the scheme's game -/
noncomputable section
namespace MoulinUnaided.Joined.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed Top Outputs)
open MoulinUnaided.Engine.Witness (relaysAtC Used Tosses)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table com request oracle sig0 mem_pure mem_then mem_unif mem_true mem_of_eq party)
open _root_.MoulinUnaided.Joined.Path (pair made loaded keygen sign go round vow str start play_realC pos_ofC fixed_draws fixed_map' still law_still Can At
  Told Fresh clean upto two keyOn Keyed Tried cmd hold bat reheard bump)
variable {α β γ : Type} {h : Answers} {win : Goal (scheme caps) γ}
attribute [local irreducible] Prog.Same handed Engine.crs relaysAtC

/-! ## The real game as a host -/
def realC (h : Answers) (win : Goal (scheme caps) γ) (s : Crs (pair.setup ∅ 2)) (y : Engine.Move (restBy h win).face) (t : Under caps pair ∅ 2) :
    Prog Oracle Oracle.Answer (y.Reply × Under caps pair ∅ 2) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answerC (rules 4) s (Engine.realC (rules 4) s) y t.1)).serve ((restBy h win).after layout).around t.2
theorem below_realC (s x) (t : Under caps pair ∅ 2) : (below x).serve (realC h win s) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate caps t.2.1.2 h x t.2.1.1 := by
  rw [below, serve_call, realC, Engine.answerC_base, Engine.answer, if_pos (show (restBy h win).face.outer (Sum.inl x) from rfl)]
  show _ <$> (((restBy h win).functionality layout (.inl x) t.2).bind _) = _
  simp only [Engine.Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl

/-! ## What the relays call -/
theorem session_callsC {c : Engine.Move (restBy h win).face → Bool} {k : ℕ} (hc : ∀ y, (∀ x, y ≠ .base x) → (c y).toNat ≤ k)
    (o) (t : Job pair ∅ 2) (v) : (sessionC (h := h) (win := win) o t v).Calls c (k * 100) := by
  let T {β : Type} (p : Coin.Prog (Engine.Move (restBy h win).face) Engine.Move.Reply β) (n : ℕ) := (ofCoins p).Calls c n
  have bind {β γ : Type} {p : Coin.Prog _ _ β} {g : β → Coin.Prog _ _ γ} {a b} (u : T p a) (h' : ∀ x, T (g x) b) : T (p >>= g) (a + b) := by
    show (ofCoins (p >>= g)).Calls c _
    rw [ofCoins_bind']; exact u.bind h'
  have one (y) (u : ∀ x, y ≠ .base x) : T (Coin.call y) k := ⟨hc y u, fun _ => trivial⟩
  have each {β γ : Type} {g : β → Coin.Prog _ _ γ} (u : ∀ x, T (g x) k) (l : List β) : T (l.mapM g) (k * l.length) := by
    induction l with
    | nil => trivial
    | cons x l ih =>
      rw [List.mapM_cons]
      exact Prog.Calls.mono (bind (u x) fun _ => bind (b := 0) ih fun _ => trivial) (by simp only [List.length_cons]; nlinarith)
  have roll {β : Type} (d : β) {g} (u : ∀ x y, T (g x y) k) :
      T (Engine.Witness.roll (t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)) d g) (k * 4) := by
    refine Prog.Calls.mono (bind (b := 0) (each (fun x => u _ _) _) fun _ => trivial) (Nat.mul_le_mul_left k ?_)
    rw [List.length_zipIdx, List.length_append, length_sort, length_sort]
    exact add_le_add (card_le_univ _) (card_le_univ _)
  have fold {β : Type} {g : β → ℕ → Coin.Prog _ _ β} (u : ∀ r x, T (g r x) (k * 4)) (l : List ℕ) (r) : T (l.foldlM g r) (k * 4 * l.length) := by
    induction l generalizing r with
    | nil => trivial
    | cons x l ih =>
      rw [List.foldlM_cons]
      exact Prog.Calls.mono (bind (u r x) ih) (by simp only [List.length_cons]; nlinarith)
  unfold sessionC relaysAtC
  refine Prog.Calls.mono (bind (a := k * 4) (b := k * 4 * 21 + k) (roll _ fun _ _ => ?_) fun first => bind ?_ fun _ => ?_) (by omega)
  · exact one _ nofun
  · refine Prog.Calls.mono (fold (fun _ _ => ?_) _ first) (by
      rw [List.length_range]; exact Nat.mul_le_mul_left _ (by cases Layout.kindOf t <;> simp [Layout.Kind.last]))
    refine roll _ fun _ _ => ?_
    exact one _ nofun
  · exact one _ nofun
end MoulinUnaided.Joined.Late.Witness
