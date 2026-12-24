import MoulinTables.Proof.Engine.Digest.Three.Plain
import MoulinTables.Proof.Engine.Layer.Three.Counts
import MoulinTables.Proof.Engine.Opened.StepCounts

/-! # Digests in three rounds: the calls of the translator and of the game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame
open Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via)
open Keyed (lift_spent covers_spent unread unread_le unread_update Plain port_spent turn_spent last_spent)
namespace Hashing
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {G : Digests L} {α : Type}

/-! ## The translator -/
theorem undigested_calls {o : Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x} → Bool} {P : G.Player α} {n r : ℕ} (t : ℕ) (h : (G.plain P).Calls o n)
    (hr : P.Calls (fun | .inr (.inr _) => true | _ => false) r) (hash : ∀ z, (o (.inr ⟨.hash z, trivial⟩)).toNat ≤ t)
    (plus : ∀ κ l i, (o (.inr ⟨.late (.plus κ l i), trivial⟩)).toNat ≤ t) (pad : ∀ z, (o (.inr ⟨.engine (.inr z), trivial⟩)).toNat ≤ t) :
    (G.undigested P).Calls o (n + t * r) := by
  refine Spend.calls (Spend.aside _ (Spend.map (Spend.serve ?_ (Spend.add (.of_calls (of_plain h)) (Spend.times t hr)) _)))
  have dite {β : Type} {c : Prop} {x : c → Prog _ _ β} {y : ¬ c → Prog _ _ β} {w m} (a : ∀ e, (x e).Spent w m) (b : ∀ e, (y e).Spent w m) :
      (dite c x y : Prog ((Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x}) ⊕ Digests.Ask L) (Two (Two (fun _ : Bytes => Out)
        fun x : {x : F.Turn C C' L.Post // L.Allows x} => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) G.Ans) β).Spent w m := by
    split
    exacts [a _, b _]
  have le {a : ℕ} (e : a ≤ t) : a ≤ false.toNat + t * true.toNat := by simpa using e
  rintro (z | ⟨x, hx⟩ | ⟨t' | (_ | _ | _ | ⟨k, _ | _, a⟩), ds⟩) s
  · exact Spend.map (Spend.call (Nat.le_add_right ..))
  · cases x <;> exact Spend.map (Spend.call (Nat.le_add_right ..))
  · exact Spend.map (Spend.call (Nat.zero_le _))
  · exact Spend.map (dite (fun _ => Spend.call (le (hash _))) fun _ => Spend.call (Nat.zero_le _))
  · exact Spend.map (dite (fun _ => Spend.call (le (hash _))) fun _ => Spend.call (Nat.zero_le _))
  · exact Spend.map (Spend.ite (dite (fun _ => Spend.map (Spend.call (le (plus ..)))) fun _ => Spend.call (Nat.zero_le _)) trivial)
  · exact Spend.map (dite (fun _ => Spend.map (Spend.call (le (pad _)))) fun _ => Spend.call (Nat.zero_le _))
  · exact Spend.map (dite (fun _ => Spend.map (Spend.call (le (pad _)))) fun _ => Spend.call (Nat.zero_le _))

/-! ## The game -/
/-- The weight of a call that `o` marks. -/
def marks (o : V.Call → Bool) : ((L.Call ⊕ Digests.Ask L) ⊕ Bytes) ⊕ Table F.R → ℕ | .inl (.inl (.inl (.inl c))) => (o c).toNat | _ => 0
/-- The same below the digests. -/
def marked (o : V.Call → Bool) : Low L → ℕ | .inl (.inl (.inl c)) => (o c).toNat | _ => 0
variable {o : V.Call → Bool}
theorem top_spent {c : Specified.Top V.S V.P} {m} (h : (o (.inl (.inr c))).toNat ≤ m) :
    (L.lift (V.top c)).Spent (fun q => marked (L := L) o (.inl (.inl q))) m := lift_spent (Spend.call h)
theorem sent_spent (m k j chals A y l) : (L.send m k j chals A y l).Spent (marked o) 0 := by
  refine Spend.zero (Spend.each (a := 0) fun i => ?_) fun _ => Spend.zero (covers_spent (fun _ => rfl) ..) fun _ => trivial
  cases k i
  exacts [trivial, Spend.map (port_spent (Spend.call le_rfl))]
theorem ask_marks (z) : (G.ask z).Spent (marks o) 0 := port_spent (Spend.call le_rfl)
theorem digests_marks (f : Forest F.Tag) : (f.digests fun t ds => G.ask (.inl t, ds)).Spent (marks o) 0 := by
  induction f with
  | nil => trivial
  | cons t b r ib ir => exact Spend.zero ib fun _ => Spend.zero (ask_marks _) fun _ => Spend.map ir
theorem upon_marks (u f) : (G.upon u f).Spent (marks o) 0 := Spend.zero (digests_marks f) fun _ => ask_marks _
theorem route_marks (c : Low L) : (G.route c).Spent (marks o) (marked o c) := by
  rcases c with ((z | (⟨k, _ | _ | _, a⟩ | _ | _)) | z) | ((_ | _) | _ | _ | _) <;>
    first | exact upon_marks .. | exact Spend.map (upon_marks ..) | exact port_spent (Spend.call le_rfl) | exact Spend.call le_rfl
theorem routed_marks {x : Frame.Code F L.Call L.Ans α} {m} (h : x.Spent (marked o) m) : (x.via G.route).Spent (marks o) m := Spend.via route_marks h
theorem stays {β γ : Type} {x : G.Code (β × F.Home × L.Rings)} {t c m : ℕ} {k : L.Rings} {f : β × F.Home × L.Rings → G.Code γ}
    (hf : ∀ r, (f r).Spent (marks o) (m + t * p.N * unread r.2.2)) (hx : x.Spent (marks o) c)
    (l : Leaves (fun r => t * p.N * unread r.2.2 ≤ t * p.N * unread k) x) : (x >>= f).Spent (marks o) (c + m + t * p.N * unread k) :=
  stock_stays (Φ := fun r => t * p.N * unread r.2.2) hx l hf
variable (N : ℕ)
theorem play_calls {c : Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x} → Bool} {n : ℕ} (t : ℕ) {P : KeyShown → G.Player (Bytes × Sig)}
    (h : ∀ w, (G.plain (P w)).Calls c n)
    (store : ∀ k l v y, o (.inl (.inr (.run (.store k l v y)))) = false) (result : ∀ j n, o (.inl (.inr (.run (.result j n)))) = false)
    (draw : ∀ j, o (.inl (.inr (.draw j (V.beside j)))) → c (.inr ⟨.draw j, trivial⟩))
    (start : ∀ j x, o (.inl (.inr (.run (.start j x ())))) → c (.inr ⟨.start j x, trivial⟩))
    (pass : ∀ (z : V.Post) e, o z.call → c (.inr ⟨.engine (.inl z), e⟩)) (reads : ∀ j a x, (o (.inl (.inr (.stream j a x)))).toNat ≤ t) :
    (G.play N P).Calls o (n + t * p.N ^ 2) := by
  refine Spend.calls (Spend.aside _ (Spend.aside _ (Spend.aside _ (Spend.aside _ (Spend.of_le (w := marks o)
    (by rintro ((((_ | _) | _) | _) | _) <;> exact le_rfl) ?_)))))
  refine Spend.zero (Spend.sample _ _) fun key => Spend.zero (Spend.sample _ _) fun w => Spend.last
    (Spend.mono (spent_stock (fun s : F.Home × L.Rings => t * p.N * unread s.2) ?_ (.of_calls (of_plain (h w))) _) ?_) fun r => last_spent key (fun _ => rfl) r.1 _
  rotate_left
  · rw [pow_two, ← mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (unread_le _)) _
  have plain (x : F.Turn C C' L.Post) (hx : Plain x) (e : L.Allows x) (s) : (Frame.turn N L.ports key 0 x s).Spent (marked o) (c (.inr ⟨x, e⟩)).toNat := by
    refine turn_spent _ _ _ (fun _ => rfl) x hx s (fun _ _ _ => top_spent (by rw [store]; rfl)) (fun _ _ => top_spent (by rw [result]; rfl)) ?_ ?_ ?_
    · rintro j rfl; exact top_spent (Bool.toNat_le_toNat (draw j))
    · rintro j y rfl; exact top_spent (Bool.toNat_le_toNat (start j y))
    · rintro (z | z) rfl
      exacts [lift_spent (Spend.call (Bool.toNat_le_toNat (pass z e))), Spend.call (Nat.zero_le _)]
  rintro (z | ⟨x, hx, hx'⟩ | ⟨t' | (_ | _ | _ | _), ds⟩) ⟨s, k⟩ m γ f hf
  · refine stays hf ?_ (leaves_map _ fun _ => le_rfl); exact Spend.map (Spend.call (Nat.zero_le _))
  rotate_left
  · refine stays hf ?_ (leaves_map _ fun _ => le_rfl); exact Spend.map (ask_marks _)
  · refine stays hf ?_ (leaves_map _ fun _ => le_rfl); exact Spend.map (ask_marks _)
  · refine stays hf ?_ (leaves_map _ fun _ => le_rfl); exact Spend.map (ask_marks _)
  · refine stays hf ?_ (leaves_map _ fun _ => le_rfl); exact Spend.map (Spend.ite trivial (ask_marks _))
  · refine stays hf ?_ (leaves_map _ fun _ => le_rfl); exact Spend.map (ask_marks _)
  cases x with
  | fix | read => exact hx.elim
  | draw j =>
    simp only [Digests.turn, Layers.turn, via_bind]
    rw [LawfulMonad.bind_assoc, add_assoc]
    refine Spend.bind (routed_marks (plain _ (by trivial) hx s)) (fun g => ?_) le_rfl
    split_ifs with d
    · rw [via_bind, LawfulMonad.bind_assoc]
      refine Spend.bind (a := p.N * t) (b := m + t * p.N * (unread k - 1)) (routed_marks (Spend.each fun _ => port_spent (top_spent (reads ..)))) (fun r => ?_) ?_
      · have := hf (g.1, g.2, update k j (some r))
        rwa [Nat.eq_sub_of_add_eq (unread_update d.2 _)] at this
      · obtain ⟨u, e⟩ : ∃ u, unread k = u + 1 := ⟨_, (unread_update d.2 fun _ => none).symm⟩
        rw [e, Nat.add_sub_cancel]; ring_nf; rfl
    · exact hf _
  | commit j a =>
    refine stays hf (routed_marks (Spend.mono (Spend.ite ?_ trivial) (Nat.zero_le _)))
      (leaves_via (leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => le_rfl) le_rfl) _)
    exact Spend.zero (Spend.sample _ _) fun _ => Spend.zero (port_spent (Spend.call le_rfl)) fun _ => Spend.zero (port_spent (Spend.call le_rfl)) fun _ =>
      Spend.zero (sent_spent ..) fun _ => trivial
  | late x =>
    refine stays hf (Spend.mono (Spend.ite (Spend.zero
      (Spend.via (w := fun _ => 0) ?_ (Spend.none _ (fun _ => rfl) 0)) fun r => ?_) trivial) (Nat.zero_le _)) (leaves_ite (leaves_seq _ fun r => ?_) le_rfl)
    · rintro (z | z)
      · exact Spend.call le_rfl
      · cases z <;> first | exact upon_marks .. | trivial
    all_goals dsimp only; split
    exacts [Spend.map (routed_marks (sent_spent ..)), trivial, leaves_map _ fun _ => le_rfl, le_rfl]
  | _ =>
    refine stays hf (routed_marks (Spend.map (plain _ (by trivial) hx s))) ?_
    simp only [Digests.turn, Layers.turn, via_map]
    exact leaves_map _ fun _ => le_rfl
end Hashing
open Hashing

/-- **The counts of the translator.** -/
theorem undigested : Undigested := fun p F C C' V L G _ P c q r h => by
  have z (n : ℕ) : n + 0 * r ≤ n := by simp
  have y (n : ℕ) : n + 1 * r ≤ n + r := by simp
  refine ⟨(undigested_calls 0 h.1.h h.2 ?_ ?_ ?_).mono (z _), (undigested_calls 1 h.1.h' h.2 ?_ ?_ ?_).mono (y _), (undigested_calls 0 h.1.raw h.2 ?_ ?_ ?_).mono (z _),
    (undigested_calls 0 h.1.fn h.2 ?_ ?_ ?_).mono (z _), (undigested_calls 0 h.1.steps h.2 ?_ ?_ ?_).mono (z _), (undigested_calls 1 h.1.moves h.2 ?_ ?_ ?_).mono (y _),
    (undigested_calls 0 h.1.items h.2 ?_ ?_ ?_).mono (z _), fun o => (undigested_calls 0 (h.1.setup o) h.2 ?_ ?_ ?_).mono (z _),
    (undigested_calls 1 h.1.own h.2 ?_ ?_ ?_).mono (y _)⟩
  all_goals first | exact fun _ => le_rfl | exact fun _ _ _ => le_rfl | exact fun _ => Bool.toNat_le _ | exact fun _ _ _ => Bool.toNat_le _
/-- **The counts of the game,** as the step to the late world asks them. -/
theorem digestTallies {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {G : Digests L} (N : ℕ)
    {P : KeyShown → G.Player (Bytes × Sig)} {c : Tally} {q r : ℕ} (h : ∀ w, G.Calls (P w) c q r) : let A := G.play N P; let m := c.steps + p.N ^ 2
    Tallied A ⟨0, m, m, m, m⟩ c.raw m ∧ A.Calls Sum.isRight c.fn ∧
      ∀ o, A.Calls (fun | .inl (.inl (.inl y)) => V.O.mark o y | _ => false) (if o then c.e else c.d) := by
  have z (n : ℕ) : n + 0 * p.N ^ 2 ≤ n := by simp
  have y : c.steps + 1 * p.N ^ 2 ≤ c.steps + p.N ^ 2 := by simp
  refine ⟨⟨⟨(play_calls N 0 (fun w => Calls.none _ 0) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _), (play_calls N 1 (fun w => (h w).1.steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y,
    (play_calls N 1 (fun w => (h w).1.steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y, (play_calls N 1 (fun w => (h w).1.steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y,
    Step.few_of_calls (o := fun | .inl (.inr (.run (.start ..))) => true | _ => false) ?_ ((play_calls N 1 (fun w => (h w).1.steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y)⟩,
    (play_calls N 0 (fun w => (h w).1.raw) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _), (play_calls N 1 (fun w => (h w).1.steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y⟩,
    (play_calls N 0 (fun w => (h w).1.fn) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _), fun o => (play_calls N 0 (fun w => (h w).1.setup o) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _)⟩
  all_goals first
    | exact fun _ _ _ _ => rfl | exact fun _ _ => rfl | exact fun _ _ _ => rfl | exact fun _ _ _ => le_rfl | exact fun _ _ _ => Bool.toNat_le _
    | (intro _ e; cases e; done) | (intro _ _ e; cases e; done)
    | (rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _) _ e <;> first | exact e | rfl)
    | (rintro ((_ | c | _ | _ | _ | _) | _) a e <;> first | rfl | (cases c <;> first | rfl | cases e))

end MoulinTables.Run
