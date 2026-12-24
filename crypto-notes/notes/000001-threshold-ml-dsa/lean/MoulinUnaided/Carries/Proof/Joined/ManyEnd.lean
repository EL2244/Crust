import MoulinUnaided.Carries.Proof.Joined.Counts
import MoulinUnaided.Carries.Statement.JoinedMany
import MoulinUnaided.Proof.Joined.ManyEnd
/-! # The claims on many keys -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Tossed distM)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout names handed redrawn Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}

theorem total_monoC {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : totalC G n A x ≤ totalC G n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toMany'C (hG : Gives) (hT : Translates) (ok : Z.Ok C) (A : Attacker Q Z C R) :
    forgeryC G n A ≤ totalC G n A (forgeryMany G Q C (reduceC G n A)) :=
  (Engine.realizesC _ _ _ (later G Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (ruled hG ok)).trans (total_monoC (hT G Q Z C R _))
theorem oneKeyC (hG : Gives) : OneKeyC := fun Q Z C R n A ok => by
  rw [forgeryC, later_one]; exact real_eqC (after Q Z C R) _ (drawn_same hG ok) ..
theorem reduce_callsC {c : Move (scheme Q) → Bool} {c' : Move (many G Q) → Bool} {d : (rest Q Z C R).Call → Bool}
    {o : Engine.Move (rest Q Z C R).face → Bool} (h0 : ∀ x, Law.Calls c' (toMany x) (c x).toNat) (h1 : ∀ x, d (.inl x) = c x)
    (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat)
    (h3 : ∀ x, d (.inl x) = o (.base (.inl x))) (h4 : ∀ x y, (∀ z, x ≠ .base (.inl z)) → (d (.inr y)).toNat ≤ (o x).toNat)
    {A : Attacker Q Z C R} {k} (hA : ∀ i, Law.Calls o (A i) k) (n i) : Law.Calls c' (reduceC G n A i) k := by
  let e : Engine.Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Engine.Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduceC translate Layer.run aside
  refine via_calls h0 (Law.calls_map.2 (serve_calls (c := d) (translator_calls h1 h2)
    (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _))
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
theorem reduce_sendsC {A : Attacker Q Z C R} {M} (h : Sends (isOracle Q) A M) : Sends Move.isOracle (reduceC G n A) M :=
  reduce_callsC (c := (!Move.isOracle ·)) (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun x => by cases x <;> rfl)
    (fun x _ h => by rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) h n
attribute [local irreducible] reduceC Law.Calls in
theorem secureC (hG : Gives) (hT : Translates) (hM : ManySecure) : SecureC := fun G Q Z C R n A α k M ok h1 h2 h3 h4 le => by
  have s := hM G Q C (reduceC G n A) α k M h1 h2 (reduce_callsC (c := Move.isOracle) (d := Sum.elim Move.isOracle fun _ => false)
    (fun x => by unfold Law.Calls; cases x <;> exact ⟨le_rfl, fun _ => by unfold Law.Calls; trivial⟩) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) h3 n) (reduce_sendsC h4) le
  exact ⟨(toMany'C hG hT ok A).trans (total_monoC s.1), (toMany'C hG hT ok A).trans (total_monoC s.2)⟩
end MoulinUnaided.Joined.Many
