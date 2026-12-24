import Refine.Freshet.Proof.Game.Joint
/-! # The calls that the reduction's run makes under a host -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (o : Q' → Bool)
/-- Under the host h, from any state, the program makes at most n marked calls. -/
def Uses (p : Prog Q R α) (n : ℕ) : Prop := ∀ s, (p.serve h s).Calls o n
variable {h o}
theorem Uses.mono {p : Prog Q R α} {a b : ℕ} (hp : Uses h o p a) (l : a ≤ b) : Uses h o p b := fun s => (hp s).mono l
theorem Uses.pure (a : α) (n : ℕ) : Uses h o (pure a : Prog Q R α) n := fun _ => trivial
theorem Uses.bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : Uses h o p a) (hf : ∀ x, Uses h o (f x) b) :
    Uses h o (p >>= f) (a + b) := fun s => by rw [serve_seq]; exact (hp s).bind fun r => hf _ _
theorem Uses.map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : Uses h o p a) : Uses h o (f <$> p) a := fun s => by
  rw [serve_map]; exact (hp s).map
theorem Uses.call {x : Q} {a : ℕ} (hx : ∀ s, (h x s).Calls o a) : Uses h o (call x : Prog Q R (R x)) a := fun s => by
  rw [serve_call]; exact hx s
theorem Uses.ite {c : Prop} [Decidable c] {p p' : Prog Q R α} {a : ℕ} (hp : Uses h o p a) (hp' : Uses h o p' a) :
    Uses h o (if c then p else p') a := by split <;> assumption
theorem Uses.each {n a : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, Uses h o (f i) a) : Uses h o (each n f) (n * a) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    rw [show (n + 1) * a = a + (n * a + 0) by ring]
    exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => .pure _ _
theorem Uses.via {g : Bytes → Prog Q R Out} {w k : ℕ} (hg : ∀ x, Uses h o (g x) w) {p : P α} (hp : p.Calls (fun _ => true) k) :
    Uses h o (p.via g) (w * k) := fun s => by
  rw [serve_via]; exact Prog.Calls.serve (fun x s => by simpa using hg x s) hp s
end General

variable [Lock] {Y : Setting}
/-- The weight of a move of the model's game. -/
def weigh (wH wG wE wV : ℕ) : Views.Move Y.St → ℕ
  | .hash _ => wH | .oracle _ => wG | .entry .. => wE | .notarize .. | .finalize .. => wV | _ => 0
/-- The host makes at most these numbers of marked calls for the moves and for a signature, and c bounds the cost of a request to
an honest party. -/
structure Weighs {Q' σ : Type} {R' : Q' → Type} (Y : Setting) (h : (c : Views.Move Y.St ⊕ Party Y × Bytes) → σ →
    Prog Q' R' (Two Views.Move.Reply (fun _ => Option Bytes) c × σ)) (o : Q' → Bool) (k wH wG wE wV wS c : ℕ) : Prop where
  (move : ∀ y s, (h (.inl y) s).Calls o (weigh wH wG wE wV y)) (sign : ∀ x s, (h (.inr x) s).Calls o wS)
  (keys : Y.K.Calls k) (hold : wG + (Y.count * wE + wS) ≤ c) (first : wG + (wG + (wV + wS)) ≤ c)
  (second : (Y.s.n + 2) * wG + (Y.s.n * k + 4) * wH + wV ≤ c)
namespace Weighs
variable {Q' σ : Type} {R' : Q' → Type} {h : (c : Views.Move Y.St ⊕ Party Y × Bytes) → σ →
    Prog Q' R' (Two Views.Move.Reply (fun _ => Option Bytes) c × σ)} {o : Q' → Bool} {k wH wG wE wV wS c : ℕ}
  (W : Weighs Y h o k wH wG wE wV wS c) (base : Oracles) (a : Rho × Mat)
include W
theorem ask (y : Views.Move Y.St) : Uses h o (ask y) (weigh wH wG wE wV y) := .call (W.move y)
theorem askG (z : Views.GIn Y.St) : Uses h o (askG z) wG := W.ask (.oracle z)
theorem askH (b : Bytes) : Uses h o (askH (Y := Y) b) wH := W.ask (.hash b)
theorem askSign (i : Party Y) (b reply : Bytes) (t : Notes Y) : Uses h o (askSign i b reply t) wS := (Uses.call (W.sign (i, b))).map
theorem verifyAll (m list who body t) : Uses h o (verifyAll a m list who body t) (Y.s.n * (wH * k)) :=
  (Uses.each fun _ => (Uses.via W.askH (W.keys.2.2 ..)).ite (.pure _ _)).bind (b := 0) fun _ => .pure _ _
omit W in
theorem cast {i n final p M v t first send} {x y : ℕ} (hf : Uses h o first x) (hs : ∀ u t, Uses h o (send u t) y) :
    Uses h o (cast (Y := Y) i n final p M v t first send) (x + y) := by
  unfold Code.cast
  split
  · exact .pure _ _
  · split
    · exact ((hs _ _).mono (by omega)).ite (.pure _ _)
    · exact .ite (.pure _ _) (hf.bind fun _ => hs _ _)
theorem relay (pub) (y : Move Y) (t : Notes Y) :
    Uses h o (relay base a pub y t) (wH * y.isH.toNat + (wG * y.isG.toNat + c * y.isAsk.toNat)) := by
  rcases y with (b | z) | _ | _ | _ | _ | ⟨i, b, v⟩ | ⟨i, M⟩ | ⟨i, M, b⟩ | _ | ⟨i, b⟩
  · exact (W.askH b).map.mono (by simp [Move.isH, Move.isG, Move.isAsk])
  · exact (W.askG z).map.mono (by simp [Move.isH, Move.isG, Move.isAsk])
  · exact (W.ask _).map.mono (Nat.zero_le _)
  · exact (W.ask _).map.mono (Nat.zero_le _)
  · exact (W.ask _).map.mono (Nat.zero_le _)
  · exact .pure _ _
  all_goals try exact .pure _ _
  all_goals refine Uses.mono (a := c) ?_ (by simp [Move.isH, Move.isG, Move.isAsk])
  · unfold Code.relay; dsimp only
    split
    · refine .ite ?_ (.pure _ _)
      split
      · exact .pure _ _
      · refine .ite (.mono ?_ W.hold) (.pure _ _)
        exact .bind (W.askG _) fun _ => .bind (.each fun _ => W.ask (.entry _ _ _ _)) fun _ => W.askSign _ _ _ _
    · exact .pure _ _
  · unfold Code.relay; dsimp only
    split
    · refine .ite ?_ (.pure _ _)
      split
      · exact .pure _ _
      · exact ((W.askG _).bind fun _ => (W.askG _).bind fun _ => cast (W.ask _).map fun _ _ => W.askSign _ _ _ _).mono W.first
    · exact .pure _ _
  · unfold Code.relay; dsimp only
    split
    · refine .ite ?_ (.pure _ _)
      split
      · refine .mono (a := wG + (Y.s.n * wG + (Y.s.n * (wH * k) + (wG + (wH + (wH + 0) + (wH + (wH + 0) + (wV + 0))))))) ?_
          (le_trans (le_of_eq (by ring)) W.second)
        refine .bind (W.askG _) fun _ => .bind (.each fun _ => W.askG _) fun _ => .bind (W.verifyAll a _ _ _ _ _) fun _ =>
          .ite (.pure _ _) (.ite (.pure _ _) (.ite (.pure _ _) ?_))
        split
        · exact .pure _ _
        · exact (W.askG _).bind fun _ => ((W.askH _).bind fun _ => (W.askH _).bind fun _ => .pure _ _).bind fun _ =>
            ((W.askH _).bind fun _ => (W.askH _).bind fun _ => .pure _ _).bind fun _ => cast (W.ask _).map fun _ _ => .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  · exact .ite ((W.askSign _ _ _ _).mono (by have := W.first; omega)) (.pure _ _)
theorem run (pub) {A : Adversary Y} {qH qG qA : ℕ} (hA : Counted A qH qG qA) :
    Uses h o (run base a pub A) (wH * qH + (wG * qG + c * qA) + Y.s.n * (wH * k)) := by
  refine Uses.bind (fun s => ?_) fun x => ?_
  · rw [serve_serve_pair]
    have := Prog.Calls.serve_sum (o' := o) (Finset.univ : Finset (Fin 3)) ![Move.isH, Move.isG, Move.isAsk] ![wH, wG, c]
      (h := fun x (u : Notes Y × σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (Code.relay base a pub x u.1).serve h u.2)
      (fun x u => by simpa [Fin.sum_univ_succ] using (W.relay base a pub x u.1 u.2).map) (p := A (a, pub)) (m := ![qH, qG, qA])
      (fun i _ => by fin_cases i; exacts [(hA _).1, (hA _).2.1, (hA _).2.2])
    simpa [Fin.sum_univ_succ] using (this _).map
  · dsimp only
    split
    · exact .ite (.pure _ _) (W.verifyAll a _ _ _ _ _).map
    · exact .pure _ _
end Weighs

end Refine.Freshet.Code
