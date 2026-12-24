import Gyre.Keyed.Quantum.Proof.StaysColumn
import Gyre.Engine.Proof.LuckCount
/-! # Classical calls of private oracles, of the signer and of decapsulation in one move -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Gyre.Engine.Luck Classical Finset
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def whole (κ : Kinds p) : ℕ := Fintype.card κ.Slot * (p.N + 1) + 5 * p.N + 3
theorem hash_one (a : Datum κ) : (hash a : Act κ Q R _).Calls Sum.isRight 1 := .call _
theorem look_one (a : In κ) : (look a : Act κ Q R _).Calls Sum.isRight 1 := .call _
theorem step_whole (hook : Hook κ Q R σ) (ω n x sid M mv s z) : (step F Γ H E hook ω n x sid M mv s z).Calls Sum.isRight (whole κ) := by
  have up {β : Type} (c : Prog Q R β) : (c.via fun a => call (R := Two R (Two (fun _ : Datum κ => κ.Digest) (In.Out (κ := κ)))) (.inl a)).Calls Sum.isRight 0 :=
    Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun a => Prog.Calls.call_zero (x := Sum.inl a) rfl _) (.none c 0)
  have one : 1 ≤ whole κ := by unfold whole; omega
  unfold step
  dsimp only
  generalize place Γ H E s x = c
  split
  · trivial
  · trivial
  · refine .ite trivial (Prog.Calls.bind_le (a := p.N * 5) (b := 1) (.each fun i => ?_) (fun _ => .ite (.map (hash_one _)) trivial) (by unfold whole; omega))
    cases (‹Party p → Option (Head κ)› i)
    · trivial
    refine .ite ?_ trivial
    cases (‹Party p → Option (κ.Parcel × κ.Key)› i)
    exacts [trivial, (hash_one _).bind fun _ => (look_one _).bind fun _ => (look_one _).bind fun _ => (hash_one _).bind fun _ => (look_one _).bind fun _ => .pure _ 0]
  · split
    · split
      · split
        · rename_i h
          refine .map (.mono (calls_mapM_le (k := p.N + 1) _ (fun i => ?_) _) ?_)
          · split
            · refine .ite ((hash_one _).bind_le (b := p.N) (fun _ => ?_) (by omega)) trivial
              refine (calls_foldlM_le (k := 1) _ (fun _ _ => .map (look_one _)) _ _).mono ?_
              rw [mul_one, length_toList]; exact (card_le_univ _).trans (by simp)
            · trivial
          · have := card_le_card_of_injOn (s := range _) (t := univ) _ (fun _ _ => mem_univ _) (by simpa using h.2)
            rw [card_range, card_univ] at this
            rw [List.length_range]
            exact (Nat.mul_le_mul_right _ this).trans (by unfold whole; omega)
        · trivial
      · exact .ite (.map (.map ((hash_one _).mono one))) trivial
      · exact (look_one _).bind_le (b := 1) (fun _ => .map (.map (hash_one _))) (by unfold whole; omega)
      · trivial
      · exact .ite (.map (.map ((hash_one _).mono one))) trivial
      · exact .map (.map ((hash_one _).mono one))
      · exact (up _).bind_le (b := 1) (fun _ => (hash_one _).bind_le (b := 0) (fun _ => trivial) le_rfl) (by omega)
      · exact (up _).bind_le (b := 2) (fun _ => (hash_one _).bind_le (b := 1) (fun _ =>
          (Prog.Calls.map (hash_one _)).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl) (by unfold whole; omega)
      · refine Prog.Calls.bind_le (a := p.N * 1) (b := 2) (.each fun _ => hash_one _) (fun _ => .ite trivial ?_) (by unfold whole; omega)
        refine (Prog.Calls.map (hash_one _)).bind_le (b := 1) (fun _ => ?_) le_rfl
        split
        · exact (hash_one _).bind_le (b := 0) (fun _ => trivial) le_rfl
        · trivial
      · trivial
    · trivial
theorem answer_whole (hF : ∀ a, (F.code a).Calls (fun _ => true) 3) (hook : Hook κ Q R σ) (ω x s) :
    (answer F Γ H E hook ω x s).Calls Sum.isRight (if x.isRight then 3 * whole κ else 1) := by
  rcases x with x | mv
  · rcases x with _ | _ | _ | _ | ⟨_ | _, _, _, _, _, _⟩ <;> try exact .map (.call_one _)
    simp only [answer]; split; exacts [.map (.call_one _), trivial]
  refine .map (Prog.Calls.serve (o := Sum.isRight) (k := 3) ?_ ?_ _)
  · rintro (a | a | y) l
    · exact .map (.call_zero rfl _)
    · exact .map (by simpa using Prog.Calls.via (o' := Sum.isRight) (k := 1) (fun _ => .call_one _) (hF a))
    · exact .map ((Prog.Calls.call_one _).mono (by simp))
  · unfold drive
    split
    · trivial
    · exact .ite ((hash_one _).bind_le (fun _ => (hash_one _).bind fun _ => (look_one _).bind fun _ => .pure _ 0) (by unfold whole; omega)) trivial
    · generalize Face.batch _ = M
      cases M
      exacts [trivial, step_whole ..]
    · trivial
end Gyre.Late
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
variable {p : Setup} {π : Primitives} {α β : Type}
abbrev moves : (Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π → Bool := Sum.elim Sum.isRight fun _ => false
/-- At most `a` moves of the late game, and the calls of `b` reads of the oracle. -/
def Load (c : Outer p π α) (a b : ℕ) : Prop := c.Calls moves a ∧ c.Calls (!moves ·) ((2 ^ 25 + 4) * b)
namespace Load
theorem pure (x : α) (a b) : Load (pure x : Outer p π α) a b := ⟨trivial, trivial⟩
theorem bind {c : Outer p π α} {f : α → Outer p π β} {a b a' b' a'' b''} (h : Load c a b) (hf : ∀ x, Load (f x) a' b')
    (l : a + a' ≤ a'' := by omega) (l' : b + b' ≤ b'' := by omega) : Load (c >>= f) a'' b'' :=
  ⟨h.1.bind_le (fun x => (hf x).1) l, h.2.bind_le (fun x => (hf x).2) (by omega)⟩
theorem map {c : Outer p π α} {f : α → β} {a b} (h : Load c a b) : Load (f <$> c) a b := ⟨h.1.map, h.2.map⟩
theorem mono {c : Outer p π α} {a b a' b'} (h : Load c a b) (l : a ≤ a' := by omega) (l' : b ≤ b' := by omega) : Load c a' b' :=
  ⟨h.1.mono l, h.2.mono (by omega)⟩
theorem ite {c : Prop} [Decidable c] {x y : Outer p π α} {a b} (h : Load x a b) (h' : Load y a b) : Load (if c then x else y) a b := by
  split <;> assumption
theorem ideal (mv) (b) : Load (ideal (p := p) (π := π) mv) 1 b := ⟨.call_one _, .call_zero rfl _⟩
theorem lift {c : Tabs p π α} {b} (h : c.Calls (fun _ => true) ((2 ^ 25 + 4) * b)) : Load (lift c) 0 b :=
  ⟨Calls.via (o := fun _ => false) (k := 0) (m := 0) (by rintro (x | x) <;> exact .call_zero rfl _) (.none _ _),
    by simpa [Lifted.lift] using Calls.via (k := 1) (by rintro (x | x) <;> exact .call_one _) h⟩
theorem plain {Z : Type} {V : Z → Type} {o o' : Z → Bool} {c : Prog Z V α} {n} (h : Law.Plain o c n) : c.Calls o' n := by
  induction c generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.2.1, fun r => (ih r (h.2.2 r)).mono (by have := Bool.toNat_le (o' x); omega)⟩
theorem run (z) (m : Mem p π) {c : Code p π α} {n} (ν) (h : Busy c n) : Load (run z m c ν) 0 n := lift (Calls.serve (k := 2 ^ 25 + 4) (by
    rintro (x | x) b
    exacts [calls_service .., (plain (Point.look ..).1).map]) h _)
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem mimic (mv) (m : Mem p π) : Load (mimic z enc mat Γ H E mv m) 1 (3 * busy p) := by
  have hb : 3 * (p.N * p.N) + 11 * p.N + 8 ≤ 3 * busy p := by unfold busy; nlinarith
  refine Load.mono (a := 1) (b := 3 * (p.N * p.N) + 11 * p.N + 8) ?_ le_rfl hb
  have sh (mv : Move p π) (ν) {β} (f : _ → Outer p π β) {a b} (hf : ∀ x, Load (f x) a b) :
      Load (Lifted.run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) ν >>= f) a (3 * (p.N * p.N) + 9 * p.N + 5 + b) :=
    (run z m ν ((Busy.sieve ..).bind fun _ => Busy.drive ..)).bind hf
  unfold Lifted.mimic; dsimp only
  simp only [LawfulMonad.bind_assoc, pure_bind]
  split
  · refine (sh _ _ _ (a := 1) (b := 1) fun _ => ?_).mono
    split; exacts [(ideal _ 0).bind fun _ => (run z m _ (Busy.signOn ..)).bind (a'' := 0) (b'' := 1) fun _ => pure _ 0 0, pure ..]
  · refine (run z m _ (Busy.checkList ..)).bind (a' := 1) (b' := 3 * p.N + 2) fun _ => ?_
    split
    swap; · exact pure ..
    refine (lift (b := 1) (Calls.mono (.call_one _) (by omega))).bind (a' := 1) (b' := 3 * p.N + 1) fun _ => ⟨fun _ => ?_, fun _ => ?_⟩
    · exact ((run z m _ (Busy.parcels ..)).bind (a'' := 1) (b'' := 3 * p.N + 1) fun _ => (ideal _ 0).bind (a'' := 1) (b'' := 1) fun _ =>
        (run z m _ (Busy.signOn ..)).bind (a'' := 0) (b'' := 1) fun _ => pure _ 0 0).1
    · exact ((run z m _ (Busy.parcels ..)).bind (a'' := 1) (b'' := 3 * p.N + 1) fun _ => (ideal _ 0).bind (a'' := 1) (b'' := 1) fun _ =>
        (run z m _ (Busy.signOn ..)).bind (a'' := 0) (b'' := 1) fun _ => pure _ 0 0).2
  · refine (sh _ _ _ (a := 1) (b := p.N * 2) fun _ => ?_).mono
    split
    swap; · exact pure ..
    exact ite (pure ..) (ite (ideal ..).map (ite ((run z m _ (Calls.each (a := 2) fun _ =>
      (Busy.ask _).bind fun _ => (Busy.ask _).bind fun _ => .pure _ 0)).bind fun _ => (ideal _ 0).map) (pure ..)))
  · split; exacts [ite (ideal ..).map (pure ..), pure ..]
  · split
    swap; · exact pure ..
    exact ite ((ideal _ 0).bind fun _ => (run z m _ ((Busy.sharing ..).bind fun _ => Calls.map (.ite (Busy.tagsOn ..) (.pure _ _)))).bind
      (a'' := 0) (b'' := 2 + p.N * 2) fun _ => pure _ 0 0) (pure ..)
  · refine (sh _ _ _ (a := 1) (b := 0) fun _ => ?_).mono
    split; exacts [ite (pure ..) (ite (pure ..) ((ideal _ 0).bind fun _ => pure _ 0 0)), pure ..]
  iterate 7 exact (sh _ _ _ (a := 1) (b := 0) fun _ => ite (ideal ..).map (pure ..)).mono
  exact (sh _ _ _ (a := 1) (b := 0) fun _ => pure ..).mono
end Load

end Gyre.Keyed.Typed.Lifted
