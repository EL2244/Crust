import Graupel.Keygen.Links.Proof.JoinKem
import Graupel.Keygen.Program.Proof.Joined
/-! # The layers between the adversary and the engine pass each move on once -/
noncomputable section
namespace Graupel.Keygen.Links.Join
open Classical Function Common Common.Threshold Common.Channels Whole MoulinUnaided
open MoulinUnaided.EngineWire (Limits Small Asking)
open MoulinUnaided.Joined (serve_calls)
open Program (wireMark)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

variable (J loads F Q) in
abbrev Mark := EngineWire.Move (J.face loads F Q) J.engine ⊕ Small J.engine → Bool
abbrev wide {Y : Type} (o : Mark J loads F Q) : (EngineWire.Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ Y → Bool :=
  Sum.elim o fun _ => false
section
variable {Z Z' α σ : Type} {V : Z → Type} {V' : Z' → Type} {o : Z → Bool} {o' : Z' → Bool}
/-- Each count of p, on all paths or on the paths that can occur, is a count of p'. -/
def Fewer (o : Z → Bool) (o' : Z' → Bool) (p : Prog Z V α) (p' : Prog Z' V' α) : Prop :=
  ∀ k, (p.Calls o k → p'.Calls o' k) ∧ (Law.Calls o p k → Law.Calls o' p' k)
theorem Fewer.serve {h : (x : Z) → σ → Prog Z' V' (V x × σ)} (hh : ∀ x s, (h x s).Calls o' (o x).toNat) (p : Prog Z V α) (s) :
    Fewer o o' p (Prod.fst <$> p.serve h s) := fun k =>
  ⟨fun c => ((Prog.Calls.serve (k := 1) (fun x s => (hh x s).mono (one_mul _).ge) c s).mono (one_mul k).le).map,
    fun c => Law.calls_map.2 (serve_calls (fun x s => (hh x s).law) c s)⟩
theorem asks {x : Z} {k : Bool} {f : V x → α} (h : o x → k) : (Prog.ask x fun r => .ret (f r) : Prog Z V α).Calls o k.toNat :=
  ⟨by revert h; cases o x <;> cases k <;> simp, fun _ => trivial⟩
end
theorem fewer_within {X' υ α : Type} {RX' : X' → Type} (H : (y : X) → υ → Prog X' RX' (RX y × υ)) (o : Mark J loads F Q) (p : Prog _ _ α) (U) :
    Fewer (wide o) (wide o) p (Prod.fst <$> p.serve (within H) U) := by
  refine .serve ?_ p U
  rintro (x | x) U
  exacts [asks id, Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)]
theorem fewer_kept {o o' : Mark J loads F Q} (name : ∀ s, o' (.inl (.base (.inl (.name s)))) = false)
    (begin : ∀ s i a l c d l' d', o' (.inl (ordered J loads F Q s i (.begin s l' (fun _ => some i) d'))) →
      o (.inl (ordered J loads F Q s i (.begin a l c d))))
    (other : ∀ x, (∀ s i a l c d, x ≠ .inl (ordered J loads F Q s i (.begin a l c d))) → o' x → o x) (A : Player J loads F Q RX) (y) :
    Fewer (wide o) (wide o') (A y) (kept A y) := by
  refine .serve ?_ _ _
  rintro (x | x) b
  swap; · exact asks id
  refine (Prog.Calls.via (o := o') (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (m := (o x).toNat) ?_).mono (one_mul _).le
  unfold keeping; split
  iterate 4 exact asks (other _ fun _ _ _ _ _ _ => nofun)
  · split
    · exact (Prog.Calls.call_zero (name _) 0).bind_le (fun _ => asks (other _ fun _ _ _ _ _ _ => nofun)) (Nat.zero_add _).le
    · trivial
  · trivial
  · split
    · exact asks (begin _ _ _ _ _ _ _ _)
    · trivial
  · rename_i no; exact asks (other _ no)
theorem fewer_relabel {o : Mark J loads F Q} (begin : ∀ s i a l c c' d, o (.inl (ordered J loads F Q s i (.begin a l c' d))) →
    o (.inl (ordered J loads F Q s i (.begin a l c d)))) (p : Prog _ _ (Forgery types)) (c) :
    Fewer (wide o) (wide o) p (Prod.fst <$> p.serve relabel c) := by
  refine .serve (fun x c => ?_) _ _
  unfold relabel; split
  exacts [asks id, asks (begin _ _ _ _ _ _ _), asks id]

/-! ## The programs that are left -/
/-- B makes the moves of the layer around A, or fewer. -/
def Lower (A : Player J loads F Q RX) (B : Cutting J loads F Q) : Prop := ∀ o y, Fewer (wide o) (wide o) (kept A y) (B y)
theorem lower_keys (A : Player J loads F Q (Empty.elim : Empty → Type)) : Lower A (OnKeys.alone A) := fun o _ =>
  alone_keys A ▸ fewer_within _ o _ _
theorem lower_kem {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N) (G) (A) :
    Lower A (OnKem.alone (J := J) (loads := loads) (F := F) (Q := Q) (κ := κ) party G A) := fun o y k => by
  rw [alone_eq]
  exact ⟨fun c w => (fewer_within _ o _ _ k).1 c, fun c w _ => (fewer_within _ o _ _ k).2 c⟩
abbrev relabelled (B : Cutting J loads F Q) : Cut.Cutter (J.face loads F Q) J.engine (Forgery types) :=
  fun y => Prod.fst <$> (B y).serve relabel fun _ => False
variable {A : Player J loads F Q RX} {B : Cutting J loads F Q} (h : Lower A B)
include h
theorem Lower.all {o : Mark J loads F Q} (name : ∀ s, o (.inl (.base (.inl (.name s)))) = false)
    (begin : ∀ s i a l c d a' l' c' d', o (.inl (ordered J loads F Q s i (.begin a l c d))) =
      o (.inl (ordered J loads F Q s i (.begin a' l' c' d')))) (y) : Fewer (wide o) (wide o) (A y) (relabelled B y) := fun k =>
  have a := fewer_kept name (fun _ _ _ _ _ _ _ _ => (begin ..).symm.trans) (fun _ _ => id) A y k
  have b := fewer_relabel (o := o) (fun _ _ _ _ _ _ _ => (begin ..).symm.trans) (B y) (fun _ => False) k
  ⟨fun c => b.1 ((h o y k).1 (a.1 c)), fun c => b.2 ((h o y k).2 (a.2 c))⟩
theorem Lower.own (y) : Law.Calls foreign (B y) 0 := by
  let o : Mark J loads F Q := fun x => foreign (X := Unit) (.inl x)
  have a := fewer_kept (o := fun _ => false) (o' := o) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => by simp [o, foreign]) (fun x no => by
    simp only [o]; unfold foreign; split
    · exact absurd (Sum.inl.inj ‹_›) (no _ _ _ _ _ _)
    · exact id) A y 0
  refine (((h o y 0).1 (a.1 ((Prog.Calls.none _ 0).of_le ?_))).of_le ?_).law
  · rintro (_ | _) <;> exact id
  · rintro (x | _)
    · rcases x with ((((_ | _ | ⟨_, _ | _ | _ | ⟨_, _ | _⟩⟩) | _) | _ | _ | _ | _ | _ | _)) | _ <;> exact id
    · exact id
theorem Lower.asks {qH q₂ M m q₁} (b : Bounded A qH q₂ M m q₁) : Cut.Asks (relabelled B) m q₁ := by
  refine ⟨fun y => ((h.all (o := (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..))) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl) y m).1 ((b.messages y).of_le ?_)).of_le ?_, fun y => ((h.all (o := (· matches .inl (.G _) | .inr _))
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) y q₁).1 ((b.hashes y).of_le ?_)).of_le ?_, b.tosses⟩
  all_goals rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id
attribute [local irreducible] Law.Calls EngineWire.parted Cut.guarded in
theorem Lower.lowered (hS : Cut.SameMoves) {c : Call J.late T N F ⊕ Names → Bool} {b k} (named : ∀ σ, c (.inr σ) = b)
    (order : ∀ y y', c (.inl (.inr (.inr (.inr y)))) = c (.inl (.inr (.inr (.inr y')))))
    (hA : ∀ y, Law.Calls (wide (wireMark (among' c ∘ .inl) b)) (A y) k) : Law.Calls (among' c) (lowered L n B ()) k := by
  have e : among' c = Sum.elim (among' c ∘ .inl) fun _ => b := funext fun | .inl _ => rfl | .inr σ => named σ
  have g := hS _ _ _ _ J.wider (relabelled B) _ k (fun _ _ _ _ _ _ => rfl) fun y =>
    (h.all (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => order ..) y k).2 (hA y)
  rw [Program.wireMark_eq] at g
  rw [e]
  exact Program.calls_shared (fun x => Program.Passes.calls_parts L _ _ _ _ (g _)) ()
attribute [local irreducible] Law.Calls Links.lowered atRun in
theorem Lower.counted (hS : Cut.SameMoves) (hG : GuessCosts) {qH q₂ M m q₁} (b : Bounded A qH q₂ M m q₁) (g) :
    Counted (atRun g (Links.lowered L n B)) (qH + 8960 * M) (q₂ + 128 * M) M :=
  hG _ _ _ _ _ _ _ _ _ g _ _ _ (h.lowered L n hS (fun _ => rfl) (fun _ _ => rfl) b.oracles)
    (h.lowered L n hS (fun _ => rfl) (fun _ _ => rfl) b.vows) (h.lowered L n hS (fun _ => rfl) (fun _ _ => rfl) b.moves)
end Graupel.Keygen.Links.Join
