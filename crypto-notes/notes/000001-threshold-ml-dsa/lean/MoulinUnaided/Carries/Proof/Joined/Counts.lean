import MoulinUnaided.Carries.Proof.Joined.Drawn
import MoulinUnaided.Proof.Joined.Counts
/-! # The calls of the reduction -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open Moulin.Engine (Rules Crs Face Mid Top Mode World advance inTop family below trapdoor crs hybridC)
section
variable {Q Q' σ β γ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}
attribute [local irreducible] family Engine.elt below
variable {E : Engine.Setup} {F : Face E} {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false)
include hd
theorem cnt_modeC (hb : ∀ j v, Cnt e (inTop F (F.box none (.toss j v))) n) (ρ : Rules E) (s : Crs E) {μ : Mode F}
    (hg : ∀ w i a v, Cnt e (μ.pass w i a v) n) (x : Engine.Move F) (hx : ∀ y, x = .base y → (e (.base y)).toNat ≤ n) (w : World E) :
    Cnt e (Engine.answerC ρ s μ x w) n := by
  cases x <;> simp only [Engine.answerC, Engine.answer]
  · exact .ite (.map _ (.call (hx _ rfl))) trivial
  · refine .ite (Law.calls_mono ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) (Nat.zero_le _)) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  · trivial
  · exact .ite (.ite (.map _ (cnt_four hb _ _ _)) trivial) trivial
  · split
    exacts [.ite (.map _ (hg _ _ _ _)) trivial, trivial]
  · split
    · split
      · exact .ite (.ite ((cnt_four hb _ _ _).bind (m := 0) fun _ => cnt_settle hd _ _ _ _ _)
          (Law.calls_mono (cnt_settle hd _ _ _ _ _) (Nat.zero_le _))) trivial
      · trivial
    · trivial
  · trivial
omit hd in
theorem cnt_realC (he : ∀ v x, e (.enter v x) = false) (ρ : Rules E) (s : Crs E) (w i a v) : Cnt e ((Engine.realC ρ s : Mode F).pass w i a v) n := by
  simp only [Engine.realC]
  cases w.entry ρ s a
  exacts [trivial, .call (by rw [he]; exact Nat.zero_le _)]
theorem cnt_answerC (hb : ∀ v x, Cnt e (inTop F (F.box v x)) n) (he : ∀ v x, e (.enter v x) = false) (ρ : Rules E) (s : Crs E) (π j own back)
    (x : Engine.Move F) (hx : ∀ y, x = .base y → (e (.base y)).toNat ≤ n) (w : World E) :
    Cnt e (Engine.answerC ρ s (hybridC ρ s π j own back) x w) n := by
  refine cnt_modeC hd (fun _ _ => hb _ _) ρ s (fun w i a v => ?_) x hx w
  show Cnt e ((if _ then _ else _ : F.W → _) v) n
  split
  · unfold World.finalCall
    split
    · split
      exacts [hb _ _, trivial]
    · trivial
  · exact cnt_realC he ρ s w i a v
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] crs trapdoor Engine.answerC Engine.answer layout names
/-- One mark, read on the scheme's moves, on the calls of the ideal game and on the engine's moves. -/
theorem reduce_callsC {c : Move (scheme Q) → Bool} {d : (rest Q Z C R).Call → Bool} {o : Engine.Move (rest Q Z C R).face → Bool}
    (h1 : ∀ x, d (.inl x) = c x) (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat)
    (h3 : ∀ x, d (.inl x) = o (.base (.inl x))) (h4 : ∀ x y, (∀ z, x ≠ .base (.inl z)) → (d (.inr y)).toNat ≤ (o x).toNat)
    {A : Attacker Q Z C R} {k} (hA : ∀ i, Law.Calls o (A i) k) (n i) : Law.Calls c (reduceC Q n A i) k := by
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduceC translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · rw [h1]
      have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
      cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨h2 .., fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x t => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    by_cases hx : ∃ z, x = .base (.inl z)
    · obtain ⟨z, rfl⟩ := hx
      simp only [Engine.answerC, Engine.answer]
      exact .ite (.map _ (.call (h3 z ▸ le_rfl))) trivial
    · have := fun y => h4 x y fun z e => hx ⟨z, e⟩
      refine cnt_answerC (F := (rest Q Z C R).face) (e := e) (fun _ _ => rfl) (fun v y => ?_) (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _
      · exact ⟨this (v, y), fun _ => trivial⟩
      rcases y with z | y
      exacts [absurd ⟨z, e⟩ hx, this y]
attribute [local irreducible] reduceC Law.Calls
theorem countedC : CountedC := fun Q Z C R n A k M h1 h2 =>
  ⟨fun i => reduce_callsC (d := Sum.elim Move.isOracle fun _ => false) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) h1 n i,
    fun i => reduce_callsC (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun x _ h => by
        rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) h2 n i⟩
theorem secureC (hS : ToSchemeC) (hC : MoulinUnaided.Secure) : SecureC := fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 => by
  have c := countedC Q Z C R n A k M h3 h4
  have s := hC Q C (reduceC Q n A) α k M ⟨h1, h2, c.1, c.2, h5⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_monoC s.1), (hS Q Z C R n A ok).trans (total_monoC s.2)⟩
end MoulinUnaided.Joined
