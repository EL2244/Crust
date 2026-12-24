import MoulinHelped.Counted.Proof.Programs.LawResend
import MoulinHelped.Counted.Proof.Programs.RelayCall
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace MoulinHelped.Counted.Programs.Relay
open Classical Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
open scoped ENNReal
variable {G : Setup} {α Q Z : Type} {R : Q → Type} {V : Z → Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' : Code} {a j n m m' β π : ℕ}

theorem ex_move [Fair G] {φ : Fees} {W : Port Z V} {x : Move G} (h : Ev E v () (fun _ u => moveCall β x u ∧ (u.fst = num 0 ↔ x.isOra)) c m) :
    _root_.Cost.Ex E δ (asking (movePort β φ) W) v (call (.inl x)) (moveReply x) (.comp .ask (.pair (.num 0) c))
                  (m + moveFee ⟨2 ^ 46 + 2 ^ 5 * β, 0, 0, 2 ^ 29 + 2 ^ 3 * β⟩ x + moveFee φ x) := by
  obtain ⟨u, i, e, g, l⟩ := h.out
  have := Resend.move_size g.1
  exact exLe (Safe.asked (J := asking (movePort β φ) W) (x := .inl x) (s := u.size + 2) (f := moveFee φ x) (r := fun _ y => y = pair (num 0) u)
    (y := ()) (Ev.tag 0 (m := m) (x := ()) (r := fun _ y => y = u) ⟨u, i, e, rfl, l⟩ fun _ e => e ▸ rfl)
    fun _ e => e ▸ ⟨⟨u, rfl, u, rfl, g⟩, by simp [Val.size]; omega, le_rfl⟩) (by simp only [Nat.size_zero]; omega)
theorem move_tag {x : Move G} {b : Bool} (g : bareCall β b (.move x) w) : ∃ i, (i < 8 ∨ i = 30) ∧ w.fst = num i := by
  obtain ⟨h, no⟩ := g
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · obtain ⟨_, rfl, -⟩ := h; exact ⟨1, by decide, rfl⟩
  · obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, h.1⟩
  · exact ⟨4, by decide, h ▸ rfl⟩
  · exact ⟨0, by decide, h.1⟩
  · obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨6, by decide, rfl⟩
  · obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨7, by decide, rfl⟩
  · exact ⟨5, by decide, h ▸ rfl⟩
  iterate 2 exact (no rfl).elim
  · obtain ⟨_, _, rfl, -⟩ := h; exact ⟨30, by decide, rfl⟩
abbrev sendCode (c : Code) : Code := .pair (.comp .ask (.pair (.num 0) c)) .snd
theorem ex_keep {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {σ : Type} {s : σ} {S : _root_.Cost.Rep σ} (h : _root_.Cost.Ex E δ J (pair v w) p r c m) (g : S s w) :
    _root_.Cost.Ex E δ J (pair v w) ((·, s) <$> p) (_root_.Cost.both r S) (.pair c .snd) (m + 2) :=
  ⟨h.out.map _ _ fun _ _ _ e => ⟨⟨e.1, g⟩, by have := e.2; simp only; omega⟩⟩
abbrev retag (i : ℕ) : Code := .pair (.num i) (.pair (.comp (placeCode 1) .fst) (.pair (.comp (placeCode 2) .fst)
  (.pair (.comp (placeCode 3) .fst) (.num 0))))

def spread : ℕ → Code | 0 => .snd | n + 1 => .pair (spread n) (.comp (placeCode (n + 1)) .fst)
instance : Sized (spread n) ((n + 3) * (n + 3)) := ⟨by
  induction n with
  | zero => decide
  | succ n ih => have := (inferInstance : Sized (placeCode (n + 1)) _).out; simp only [spread, Code.size]; nlinarith⟩
abbrev whole : Code := .pair .snd (.comp .snd .fst)
theorem ex_lift {f f' : ℕ} (U : Port Q R) (i : Bool) {D F : ℕ} {p : Sp α} {r : _root_.Cost.Rep α} (h : _root_.Cost.Ex E δ (near i D F) v p r c m)
    (e : D = if i then 2 ^ 15 else big β + 2 ^ 13) (e' : F = if i then f else f') :
    _root_.Cost.Ex E δ (asking U (evenPort β f f')) v ((p.via (R' := Two R Even) fun z => .ask (.inr z) .ret).via (marks i)) r c m :=
  ⟨Sim.marks (sim_near U i (e ▸ e' ▸ h.out))⟩
theorem fee_le {A B C : ℕ} {φ φ' : Fees} (h : A + φ.move + C ≤ φ'.move) (h' : B + φ.ora + C ≤ φ'.ora) (x : Move G) :
    moveFee ⟨A, 0, 0, B⟩ x + moveFee φ x + C ≤ moveFee φ' x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> assumption
theorem ev_retag (i : ℕ) {P : Val → Prop} {x a b d y : Val} (h : P (tuple [num i, a, b, d])) (l : i < 2 ^ 3 := by decide) :
    Ev E (pair (pair x (pair a (pair b (pair d y)))) w) () (fun _ => P) (retag i) 30 :=
  ⟨_, i.size + 1 + 25 + 1, rfl, h, by have := Nat.size_le.2 l; omega⟩
end MoulinHelped.Counted.Programs.Relay
