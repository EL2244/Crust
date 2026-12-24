import Common.Channels.Statement.Apart
import MoulinUnaided.Proof.WireKeys.Alone
import MoulinUnaided.Proof.WireKeys.Streams
/-! # Further calls move from the game into the adversary -/
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Classical Function Suite
open WireKeys (square)
variable {τ : Types} [LinearOrder τ.Id] {O X X' α β υ : Type} {RO : O → Type} {RX : X → Type} {RX' : X' → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ} (M : Model P.onBoard) (H : (y : X) → υ → Prog (O ⊕ X') (Two RO RX') (RX y × υ))

def beneath : (y : (O ⊕ X) ⊕ Point Γ) → υ → Reading RO RX' Γ (Two (Two RO RX) (fun _ => Γ.Stream) y × υ)
  | .inl (.inl y), U => .ask (.inl (.inl y)) fun r => .ret (r, U)
  | .inl (.inr y), U => (H y U).via fun z => .ask (.inl z) .ret
  | .inr y, U => .ask (.inr y) fun r => .ret (r, U)
def within : (y : Move (Real P Γ) ⊕ X) → υ → Prog (Move (Real P Γ) ⊕ X') (Two Move.Reply RX') (Two Move.Reply RX y × υ)
  | .inl x, U => .ask (.inl x) fun r => .ret (r, U)
  | .inr y, U => (H y U).via fun | .inl z => .ask (.inl (.oracle z)) .ret | .inr z => .ask (.inr z) .ret
theorem passed {Q Q₁ Q₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {h : (y : Q₁) → υ → Prog Q₂ R₂ (R₁ y × υ)}
    {g : (x : Q) → Prog Q₁ R₁ (R x)} {g' : (x : Q) → Prog Q₂ R₂ (R x)} (e : ∀ x U, (g x).serve h U = (·, U) <$> g' x) (p : Prog Q R β) (U) :
    (p.via g).serve h U = (·, U) <$> p.via g' := by
  rw [serve_via, ← serve_still]; exact congrArg (p.serve · U) (funext₂ e)
theorem read_serve (C win) (A : Beside P Γ RX α) (U) : Prod.fst <$> (readGame M C win A).serve (beneath H) U =
    readGame M C win fun w => Prod.fst <$> (A w).serve (within H) U := by
  have left {β : Type} (p : Prog O RO β) (U) : (p.via fun y => (.ask (.inl (.inl y)) .ret : Reading RO RX Γ _)).serve (beneath H) U =
      (·, U) <$> p.via fun y => (.ask (.inl (.inl y)) .ret : Reading RO RX' Γ _) := passed (fun _ _ => rfl) p U
  simp only [readGame, serve_seq, left, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  rw [serve_map]
  erw [square (g₂ := within H) (h₂ := reading M) id]
  · simp only [bind_map_left, Functor.map_map, id_map', id]
  · rintro (x | y) g U
    · rw [reading, passed (g' := fun | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (mover x, y)) .ret)
        (by rintro (_ | _) _ <;> rfl)]
      simp only [within, Prog.serve, reading, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, id]
      congr! 3
    · rw [within, passed (h := reading M) (g' := fun z => (.ask (.inl z) .ret : Reading RO RX' Γ _)) (by rintro (_ | _) _ <;> rfl), Functor.map_map]; rfl
theorem read_draw {γ : Type} (C win) (d : PMF γ) (B : γ → Beside P Γ RX α) :
    (sample d >>= fun w => readGame M C win (B w)).Same (readGame M C win fun x => sample d >>= fun w => B w x) := by
  simp only [readGame]
  exact Prog.Same.sample_comm d _ _
theorem read_then (C) (win : LogGoal P α) (f : Prop → Prog O RO Prop) (A : Beside P Γ RX α) :
    readGame M C (fun a w => win a w >>= f) A = readGame M C win A >>= fun v => (f v).via fun y => .ask (.inl (.inl y)) .ret := by
  simp only [readGame, via_bind, LawfulMonad.bind_assoc]
/-- Oracle calls that no part of the game makes. -/
theorem read_calls {o : O → Bool} (C) (win : LogGoal P α) (A : Beside P Γ RX α) (setup : P.setup.Calls o 0) (last : ∀ a w, (win a w).Calls o 0)
    (step : ∀ i k x c s, (P.step i k x c s).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) 0)
    (ideal : ∀ bad c y z, (P.ideal bad c y z).Calls o 0)
    (hA : ∀ w, (A w).Calls (Sum.elim (realMoves o false fun _ => false) fun _ => false) 0) :
    (readGame M C win A).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) 0 := by
  have left {β Y : Type} {RY : Y → Type} {p : Prog O RO β} (h : p.Calls o 0) :
      (p.via fun y => (.ask (.inl y) .ret : Prog (O ⊕ Y) (Two RO RY) _)).Calls (Sum.elim o fun _ => false) 0 :=
    Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h
  have left' {β : Type} {p : Prog O RO β} (h : p.Calls o 0) : (p.via fun y => (.ask (.inl (.inl y)) .ret : Reading RO RX Γ _)).Calls
      (Sum.elim (Sum.elim o fun _ => false) fun _ => false) 0 :=
    Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h
  let o₁ : O ⊕ Γ.Handle × Γ.Input → Bool := Sum.elim o fun _ => false
  have ide (bad c y z) : ((Unkeyed P Γ).ideal bad c y z).Calls o₁ 0 := by
    rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
    · exact (left (ideal ..)).map
    · cases c with
      | none => trivial
      | some i => simp only [Suite.serve]; split_ifs; exacts [trivial, trivial, ⟨le_rfl, fun _ => trivial⟩]
    · refine Prog.Calls.map (Prog.Calls.map ?_)
      unfold lookup; split; exacts [trivial, fun _ => trivial]
    · trivial
  let o' : (O ⊕ Γ.Handle × Γ.Input) ⊕ P.Ask ⊕ Γ.Prim → Bool := Sum.elim o₁ fun _ => false
  have code {β : Type} (p : Γ.Code β) : (P.code Γ (RO' := Two RO fun _ : Γ.Handle × Γ.Input => Γ.Stream) p).Calls o' 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine Prog.Calls.bind (a := 0) (b := 0) (left' setup) fun r => Prog.Calls.bind (a := 0) (b := 0)
    (Prog.Calls.serve (k := 1) (fun x g => ?_) (hA _) _) fun _ => left' (last ..)
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine (Prog.Calls.via (o := o₁) (k := 1) (fun y => by rcases y with _ | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, x⟩
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
    rw [Model.answer]; split_ifs
    swap; · trivial
    refine .sample_bind fun c => Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.serve (o := o') (k := 1) (m := 0) (fun y z => ?_)
      (Prog.Calls.bind (a := 0) (b := 0) (code _) fun _ => Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.serve (k := 1)
        (fun y _ => ?_) (step ..) _) fun _ => Prog.Calls.bind (a := 0) (b := 0) (code _) fun _ => .pure _ 0) _) fun _ => .pure _ 0
    · rcases y with y | y
      exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ide ..]
    · rcases y with (y | y) | y
      exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
  · refine Prog.Calls.mono (a := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial) (Nat.zero_le _)
    rw [Model.answer]; split_ifs
    exacts [(ide ..).map, trivial]
end MoulinUnaided.Active
