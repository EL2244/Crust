import Graupel.Keygen.Links.Statement.Committees
import Graupel.Keygen.Links.Proof.CommitteesFull
import Graupel.Keygen.Links.Proof.Effects
import MoulinUnaided.Proof.Active.EngineReads
import MoulinUnaided.Proof.Active.EngineCalls
import MoulinUnaided.Proof.WireKeys.Streams
import Common.Hops.Proof.Logged
/-! # The calls of a move in the game of all rounds -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Function Common Common.Threshold Whole MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs Top)
open Program (rest rules)
open Common.Hop (leaves_bind leaves_map leaves_true)

theorem calls_off {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {c c' : Q → Bool} {o : Q' → Bool} {m : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, c x = false → (h x s).Calls o (c' x).toNat) {p : Prog Q R α}
    (u : p.Calls c 0) (v : p.Calls c' m) (s) : (p.serve h s).Calls o m := by
  induction p generalizing m s with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (u b) (v b) s
  | ask x k ih =>
    have e : c x = false := by simpa using u.1
    exact (hh x s e).bind_le (fun r => ih r.1 (by simpa using u.2 r.1) (v.2 r.1) r.2) (by have := v.1; omega)
theorem both_ways {β : Type _} {P : β → Prop} {c : Prop} {i : Decidable c} {a b : β} (h : c → P a) (h' : P b) : P (@ite _ c i a b) := by
  cases i; exacts [h', h ‹_›]
section
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
theorem host_base (x : F.Q) (t) : Named.host (RX := RX) Φ ρ L s K (.inl (.inl (.base x))) t = if F.outer x then
    (fun r => (some r.1, t.1, r.2)) <$> (K.answer x t.2).via (fun y => .ask (.inl y) .ret) else pure (none, t) := by
  have g (h : EngineWire.Held Γ) : Named.ground ρ s (.inl (.inl (.base x))) h =
      if F.outer x then .ask (.inl (Top.base x)) fun r => .ret (some r, h) else pure (none, h) := by
    rw [Named.ground, parties, Moulin.Engine.answer]; split_ifs <;> rfl
  have e : Named.lines Φ ρ L s (.inl (.base x)) t.1 =
      if F.outer x then .ask (.inl (Top.base x)) fun r => .ret (some r, t.1) else pure (none, t.1) := by
    show _ <$> ((_ <$> ((Named.ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _) = _
    rw [g]; split_ifs <;> rfl
  rw [Named.host, e]; split_ifs
  · exact _root_.map_bind _ ((K.answer x t.2).via _) _
  · rfl
theorem calls_other {o : K.Z ⊕ X ⊕ EngineWire.Read G → Bool} (hK : ∀ v e k, (K.enter v e k).Calls (fun _ => true) 0) {y m} (hy : ∀ x, y ≠ .inl (.base x))
    (t : EngineWire.Whole Γ × K.σ) (h : (Named.lines Φ ρ L s y t.1).Calls (Sum.elim (fun _ => false) fun r => o (.inr (.inr r))) m) :
    (Named.host (RX := RX) Φ ρ L s K (.inl y) t).Calls o m := by
  refine Prog.Calls.map (calls_off (fun x k e => ?_) (quiet_lines (e := (· matches .base _)) Φ ρ L s (fun _ _ => rfl) (fun _ _ => rfl) hy _) h _)
  rcases x with (x | _ | ⟨v, a⟩) | x
  · exact nomatch e
  · exact fun _ => trivial
  · refine Prog.Calls.via (k := 1) (m := 0) (fun _ => ?_) (hK ..)
    exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem leaves_host {I : K.σ → Prop} (h : ∀ x k, I k → Leaves (fun r => I r.2) (K.around x k)) (y t) (i : I t.2) :
    Leaves (fun r => I r.2.2) (Named.host (RX := RX) Φ ρ L s K y t) := by
  rcases y with y | y
  · refine leaves_bind (Hop.leaves_serve (Named.atop K) (Inv := I) (fun x k i => ?_) _ _ i) fun _ => id
    cases x; exacts [WireKeys.leaves_via (h _ k i) _, fun _ => i]
  · exact fun _ => i
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {L : Limits} {n : ℕ} {X : Type} {RX : X → Type}
/-- The layer of kept, for one move. -/
def layer : (y : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → Record J →
    Prog _ (Two (Asking (J.face loads F Q) J.engine) RX) (Two (Asking (J.face loads F Q) J.engine) RX y × Record J)
  | .inl m, b => (keeping J loads F Q m b).via fun z => .ask (.inl z) .ret
  | .inr z, b => .ask (.inr z) fun r => .ret (r, b)
theorem kept_eq (A : Player J loads F Q RX) (y) : kept A y = Prod.fst <$> (A y).serve layer (.init J) :=
  congrArg (fun h => Prod.fst <$> (A y).serve h _) (funext₂ fun x _ => by cases x <;> rfl)
variable {o : (Own.Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R) → Bool}
theorem few_sessions (x k) (i : k.1.2.length ≤ Q) : Leaves (fun r => r.2.1.2.length ≤ Q) ((Own.Later J loads F Q).around x k) := by
  have hand (v a) : Leaves (fun r => r.2.1.2.length ≤ Q) ((rest (many J.late T N C loads F Q) T N C R).handOver v a k) := by
    unfold Engine.Rest.handOver; dsimp only
    split_ifs with _ u
    exacts [show (_ ++ [_]).length ≤ Q by simpa using u.1, i, i]
  rcases x with (((z | _ | ⟨a, x⟩) | ⟨_ | v, _ | _⟩)) | _ | ⟨v, a⟩
  · exact fun _ => i
  · exact i
  · refine leaves_bind (P := fun r => r.2.2.length ≤ Q) ?_ fun _ => id
    dsimp only; split
    exacts [both_ways (fun _ => leaves_map _ fun _ => (List.length_map _).trans_le i) i, i]
  · exact both_ways (P := Leaves _) (fun _ _ => i) i
  · exact i
  · exact i
  · exact both_ways (P := Leaves _) (fun _ _ => hand ..) i
  · exact fun _ => i
  · exact hand ..
theorem calls_closing {l} (h : ∀ z, (o (.inl (.inl z))).toNat ≤ l) (a k) :
    (((Own.Later J loads F Q).last a k).via fun y => (.ask (.inl y) .ret : Named.Open _ J.engine RX _)).Calls o (k.1.2.length * (l * 4)) :=
  (Prog.Calls.via (k := 1) (o := fun z => o (.inl z)) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
    (.map (.map (WireKeys.calls_mapM (fun _ => calls_last h ..) _)))).mono (one_mul _).le
attribute [local irreducible] constants Named.host Program.Fixed.start
theorem opened_eq (B : Player J loads F Q RX) : Cut.opened J.wider (rules T N C R n) L (Own.Later J loads F Q) B = constants >>= fun s =>
    (B ((), s)).serve (Named.host J.wider (rules T N C R n) L s (Own.Later J loads F Q)) (Program.Fixed.start L s, (J.late.neN.default, []), []) >>= fun r =>
      (· = true) <$> ((Own.Later J loads F Q).last r.1 r.2.2).via fun y => .ask (.inl y) .ret := rfl
end Graupel.Keygen.Links.Counts
