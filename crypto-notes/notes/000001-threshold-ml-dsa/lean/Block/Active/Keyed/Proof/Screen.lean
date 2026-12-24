import Block.Active.Keyed.Proof.Game
import MoulinUnaided.Refused.Keyed.Proof.Top
/-! # Behind the screen no run is lost -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Keyed
open MoulinUnaided.Active.Keyed (Fine any map_congr)
open MoulinUnaided (Octets Bits)
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinBlock.EngineWire (Limits Read)
open MoulinBlock.EngineWire.Keyed (good Noted)
open MoulinUnaided.Crossed (Side)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  {party : Fin σ.U → Fin Z.n} {w : Known T σ} {g : Cfg Q T L n}

abbrev Table (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) := Side (plan T) → Option (MoulinUnaided.Crossed.Held κ σ)
def Agree (w : Known T σ) (t : Table T κ σ) : Prop := ∀ s, (t s).map (·.slot) = w.keyed s
abbrev Heard (Q : Caps) (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Reading (τ := τ) (Ora.Ans (Z.setup C R)) (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) T.suite
abbrev Read' (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) := Prog ((Oracle ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) ⊕ Bool × (plan T).H)
  (Two (Two Oracle.Answer (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) fun _ => Stream)
def sided (p : Heard Q T κ σ X β) : Read' T κ σ X β := p.via fun
  | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
  | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
  | .inl (.inl (.inr (.inl (.inr _)))) => pure False
  | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
  | .inl (.inr y) => .ask (.inl (.inr y)) .ret
  | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
def raised (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) :
    Prog (Move (Real (heard Q T L n) T.suite) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) (Two Move.Reply (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) β := p.via fun
  | .inl x => (up x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
/-- A program of the adversary on the game and the keys. -/
def played (party : Fin σ.U → Fin Z.n) (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (g : Cfg Q T L n) (t : Table T κ σ × Prop) :=
  (sided (Q := Q) ((raised p).serve (reading (board Q T L n)) g)).serve (MoulinUnaided.Crossed.gate (O := Oracle) (RO := Oracle.Answer) (K := Octets 32) party) t
theorem played_bind {γ : Type} (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (f : β → Prog (Moved Q T L n κ σ X) Moved.Ans γ) (t) :
    played party (p >>= f) g t = played party p g t >>= fun r => played party (f r.1.1) r.1.2 r.2 := by
  simp only [played, raised, sided, via_bind, serve_seq]

def readerOk (t : Table T κ σ) : (Oracle ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) ⊕ Bool × (plan T).H → Prop
  | .inr (b, x) => ∃ k ∈ (plan T).root x, (t (k.1, b)).isSome | .inl (.inr (.inr _)) => False | _ => True
theorem gate_fine {t : Table T κ σ} {p : Read' T κ σ X β} {P} (h : Fine (readerOk t) any P p) :
    Leaves (fun r => P r.1 ∧ r.2 = (t, False)) (p.serve (MoulinUnaided.Crossed.gate party) (t, False)) := by
  refine Fine.ends (ok := fun _ => True) (Fine.serve (I := (· = (t, False))) ?_ h rfl)
  rintro ((y | y | y) | ⟨b, x⟩) _ o rfl
  · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
  · exact o.elim
  · obtain ⟨k, e, o⟩ := o
    obtain ⟨p, o⟩ := Option.isSome_iff_exists.1 o
    replace e : (plan T).root x = some k := e
    rw [MoulinUnaided.Crossed.gate, e]
    simp only [o, Option.bind_some, Option.map_some]
    exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
theorem Agree.some {t : Table T κ σ} (a : Agree w t) {s} (h : (w.keyed s).isSome) : (t s).isSome := by rw [← a s] at h; simpa using h
def heardOk' (w : Known T σ) : (Ora (Z.setup C R) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) ⊕ Point (τ := τ) T.suite → Prop
  | .inl (.inl y) => oraOk w y | .inl (.inr (.inr _)) => False | .inl (.inr _) => True | .inr (c, y) => openOk w c (.inr y)
theorem sided_fine {t : Table T κ σ} (a : Agree w t) {p : Heard Q T κ σ X β} {P} (h : Fine (heardOk' w) any P p) : Fine (readerOk t) any P (sided p) := by
  refine Fine.via ?_ h
  rintro (((z | (_ | _) | ⟨i, x⟩) | _ | _) | ⟨i, k, x⟩) o
  · exact ⟨trivial, fun _ _ => trivial⟩
  · trivial
  · trivial
  · obtain ⟨j, rfl, s, o, k, e, rfl⟩ := o
    exact ⟨⟨k, e, by simpa only [Option.some.injEq] using a.some o⟩, fun _ _ => trivial⟩
  · exact ⟨trivial, fun _ _ => trivial⟩
  · exact o.elim
  · obtain ⟨j, rfl, rfl, s, o, k, e, rfl⟩ := o
    exact ⟨⟨k, e, a.some o⟩, fun _ _ => trivial⟩
/-- The state after a part of the play. -/
def Holds (w : β → Known T σ) (r : (β × Cfg Q T L n) × Table T κ σ × Prop) : Prop := Inv (w r.1.1) r.1.2 ∧ Agree (w r.1.1) r.2.1 ∧ r.2.2 = False
theorem move_fine {x : Move (Real (heard Q T L n) T.suite)} {P} (h : Fine (openOk w (mover x)) any P ((carry x).serve (wired (board Q T L n)).answer g)) :
    Fine (heardOk' (κ := κ) (X := X) w) any P (reading (RX := MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (board Q T L n) (.inl x) g) :=
  Fine.via (fun y o => by cases y <;> exact ⟨o, fun _ _ => trivial⟩) h
variable {t : Table T κ σ} (a : Agree w t)
include a
theorem step_leaves (i k x) {P} (h : Fine (openOk w (some i)) any P (answer (.step i k x) g)) :
    Leaves (fun r => P r.1 ∧ r.2 = (t, False)) (played (X := X) party (call (.inl (.step i k x))) g (t, False)) := by
  rw [played, raised, via_call]
  simp only [up, Prog.via, Prog.bind, Prog.serve]
  exact gate_fine (sided_fine a (Fine.bind (move_fine (P := P) (x := .step i k x) (Fine.bind h fun _ => id)) fun _ => id))
theorem ideal_leaves (c x) {P} (h : Fine (openOk w none) any P (answer (.ideal c x) g)) :
    Leaves (fun r => P r.1 ∧ r.2 = (t, False)) (played (X := X) party (call (.inl (.ideal c x))) g (t, False)) := by
  rw [played, raised, via_call]
  simp only [up, Prog.via, Prog.bind, Prog.serve]
  exact gate_fine (sided_fine a (Fine.bind (move_fine (P := P) (x := .ideal c x) (Fine.bind h fun _ => id)) fun _ => id))
omit a
theorem asked_leaves {y : Moved Q T L n κ σ X} {f : y.Ans → Known T σ} {P} {u} (h : Leaves P (played party (call y) g u))
    (hP : ∀ r, P r → Inv (f r.1.1) r.1.2 ∧ Agree (f r.1.1) r.2.1 ∧ r.2.2 = False) :
    Leaves (Holds (·.2)) (played party (.ask y fun r => .ret (r, f r)) g u) := by
  rw [Prog.ask_eq, played_bind]; exact EngineWire.Apart.leaves_bind h hP
set_option maxHeartbeats 1000000 in
theorem screen_leaves (I : Inv w g) (a : Agree w t) (y : Moved Q T L n κ σ X) : Leaves (Holds (·.2)) (played party (screen party y w) g (t, False)) := by
  have no {β : Type} (b : β) : Leaves (Holds (·.2)) (played (X := X) party (pure (b, w)) g (t, False)) := ⟨I, a, rfl⟩
  have keep {β : Type} (r : (β × Cfg Q T L n) × Table T κ σ × Prop) (h : Inv w r.1.2 ∧ r.2 = (t, False)) : Inv w r.1.2 ∧ Agree w r.2.1 ∧ r.2.2 = False :=
    ⟨h.1, h.2 ▸ a, by rw [h.2]⟩
  have st (i k x) (h) : Leaves (Holds (·.2)) (played (X := X) party (.ask (.inl (.step i k x)) fun r => .ret (r, w)) g (t, False)) :=
    asked_leaves (step_leaves a i k x (step_fine I i k x h)) keep
  have ot (c x) (h) : Leaves (Holds (·.2)) (played (X := X) party (.ask (.inl (.ideal c x)) fun r => .ret (r, w)) g (t, False)) :=
    asked_leaves (ideal_leaves a c x (other_fine I c x h)) keep
  rcases y with (z | ⟨i, k, x | ⟨x, _ | _ | _ | ⟨b, tags, past⟩⟩⟩ | _ | ⟨c, (_ | _ | _ | ((_ | ⟨j, u⟩ | ⟨k, ns⟩ | ⟨k, r, held, sum, tags⟩ | ⟨k, v, tags⟩ | _ | _) | _) | _) | _⟩) |
    y | ⟨s, b, u, c⟩
  · exact fun _ => ⟨I, a, rfl⟩
  · exact st _ _ _ nofun
  · exact st _ _ _ nofun
  · exact st _ _ _ nofun
  · exact st _ _ _ nofun
  · simp only [screen]; split_ifs with h
    exacts [st _ _ _ fun _ _ _ _ e => by cases e; exact h, no _]
  · exact ⟨I, a, rfl⟩
  iterate 4 exact ot _ _ trivial
  · refine asked_leaves (ideal_leaves a c _ (engine_fine c _ (EngineWire.Keyed.lines_start I.eng (rules_ok layouts_fit n) j u) rfl I.prep)) ?_
    rintro ⟨⟨m, g'⟩, _⟩ ⟨h | ⟨m, rfl, l, s, e, p⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only; rw [if_neg (by simp)]; exact ⟨I, a, rfl⟩
    · cases m <;> dsimp only <;> (first | rw [if_pos (by rfl)] | rw [if_neg nofun]) <;> exact ⟨I.next l s e p subset_rfl I.serves, a, rfl⟩
  · refine asked_leaves (ideal_leaves a c _ (engine_fine c _ (EngineWire.Keyed.lines_begin I.eng k ns) rfl I.prep)) ?_
    rintro ⟨⟨m, g'⟩, _⟩ ⟨h | ⟨m, rfl, l, s, e, p⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only; rw [if_neg (by simp)]; exact ⟨I, a, rfl⟩
    · cases m <;> dsimp only <;> (first | rw [if_pos (by rfl)] | rw [if_neg nofun]) <;> exact ⟨I.next l s e p subset_rfl I.serves, a, rfl⟩
  · simp only [screen]; split_ifs with h
    swap; · exact no _
    refine asked_leaves (ideal_leaves a c _ (engine_fine c _ (EngineWire.Keyed.lines_reply I.eng (fun y e ns e' j m o => h y e ns e' j m
      fun q => o (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)) r held sum tags) rfl I.prep)) ?_
    rintro ⟨⟨m, g'⟩, _⟩ ⟨h | ⟨m, rfl, l, s, e, p⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only; rw [if_neg (by simp)]; exact ⟨I, a, rfl⟩
    · cases m <;> dsimp only <;> (first | rw [if_pos (by rfl)] | rw [if_neg nofun]) <;> exact ⟨I.next l s e p subset_rfl I.serves, a, rfl⟩
  · simp only [screen]; split_ifs with h
    swap; · exact no _
    have sv : ∀ x ∈ w.named ∪ w.echoed k v, w.Serves x := by
      rintro x (m | m); exacts [I.serves x m, h.2.2 x m]
    refine asked_leaves (ideal_leaves a c _ (engine_fine c _ (N := w.named ∪ w.echoed k v)
      (EngineWire.Keyed.lines_pass I.eng (fun y e ns e' j m o => h.1 y e ns e' j m fun q => o (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)) v tags h.2.1
        fun y e _ k => .inr ⟨y, e, k, rfl⟩) rfl fun _ _ e => .inl (I.prep _ _ e))) ?_
    rintro ⟨⟨m, g'⟩, _⟩ ⟨h | ⟨m, rfl, l, s, e, p⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨I.next rfl rfl I.eng (fun _ _ e => .inl (I.prep _ _ e)) Set.subset_union_left sv, a, rfl⟩
    · exact ⟨I.next l s e p Set.subset_union_left sv, a, rfl⟩
  iterate 5 exact ot _ _ trivial
  · exact fun _ => ⟨I, a, rfl⟩
  · have free : w.Free party s b u ↔ MoulinUnaided.Crossed.Free party t s b u := by
      refine and_congr (by rw [← a s]; simp) (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun s' => ?_)
      rw [← a s']; cases t s' <;> simp
    show Leaves _ (Prog.bind (MoulinUnaided.Crossed.gate party (.inl (.inr (.inr (s, b, u, c)))) (t, False)) _)
    simp only [MoulinUnaided.Crossed.gate, ← free]
    split_ifs with h
    swap; · exact ⟨I, a, rfl⟩
    have more {s'} (o : (w.keyed s').isSome) : (update w.keyed s (some b) s').isSome := by
      by_cases e : s' = s
      · subst e; simp
      · rwa [update_of_ne e]
    refine fun sent => ⟨⟨I.bad, I.eng, I.prep, I.own, fun x m i hi j hj c₁ c₂ ne => (I.serves x m i hi j hj c₁ c₂ ne).imp fun _ q => ⟨more q.1, q.2⟩⟩, fun s' => ?_, rfl⟩
    by_cases e : s' = s
    · subst e; simp [MoulinUnaided.Crossed.held]
    · simpa only [ne_eq, e, not_false_eq_true, update_of_ne] using a s'
theorem serve_leaves (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (I : Inv w g) (a : Agree w t) :
    Leaves (Holds (·.2)) (played party (p.serve (screen party) w) g (t, False)) := by
  induction p generalizing w g t with
  | ret b => exact ⟨I, a, rfl⟩
  | draw d k ih => exact fun b => ih b I a
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, played_bind]
    refine EngineWire.Apart.leaves_bind (screen_leaves I a x) ?_
    rintro ⟨⟨⟨r, w'⟩, g'⟩, t', _⟩ ⟨I', a', rfl⟩
    exact ih r I' a'
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem never_lost (win : Goal (heard Q T L n).onBoard α) (hw : ∀ a l, (logged win a l).Calls Sum.isRight 0) (A : Player Q T L n κ σ X α) :
    Leaves (¬ ·.2.2) ((game win (screened party A)).serve (MoulinUnaided.Crossed.gate (K := Octets 32) party) (fun _ => none, False)) := by
  have left {γ : Type} {p : Prog (Ora (Z.setup C R)) (Ora.Ans _) γ} (h : p.Calls Sum.isRight 0) (t : Table T κ σ) : Leaves (fun r => True ∧ r.2 = (t, False))
      ((sided (Q := Q) (X := X) (p.via fun y => .ask (.inl (.inl y)) .ret)).serve (MoulinUnaided.Crossed.gate party) (t, False)) :=
    gate_fine (Fine.via (ok := fun | .inl (.inl (.inl _)) => True | _ => False) (may := any)
      (by rintro (((_ | _) | _) | _) o <;> first | exact o.elim | exact ⟨trivial, fun _ _ => trivial⟩)
      (Fine.via (ok := fun y => y.isRight = false) (may := any) (by rintro (_ | _) o; exacts [⟨trivial, fun _ _ => trivial⟩, nomatch o]) (Fine.calls h fun _ => id)))
  show Leaves _ ((sided (Q := Q) (readers win (screened party A))).serve _ _)
  have sq {γ δ : Type} (p : Heard Q T κ σ X γ) (f : γ → Heard Q T κ σ X δ) : sided (p >>= f) = sided p >>= fun a => sided (f a) := via_bind ..
  unfold readers readGame
  rw [sq, serve_seq]
  refine EngineWire.Apart.leaves_bind (P := fun r => (r.1.2.1 = fun _ => (.init, ∅)) ∧ r.1.2.2.1.2 = .init ∧ r.1.2.2.2.1.1 = .empty ∧ r.2 = (fun _ => none, False))
    ?_ ?_
  · refine gate_fine (P := fun r : Unit × (ℕ → (heard Q T L n).State) × (heard Q T L n).Shared =>
      (r.2.1 = fun _ => (.init, ∅)) ∧ r.2.2.1.2 = .init ∧ r.2.2.2.1.1 = .empty) ?_ |> (EngineWire.Apart.leaves_mono · fun r h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    refine sided_fine (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (fun _ => rfl) (Fine.via (ok := fun _ => False) (may := any) nofun ?_)
    show Fine _ _ _ (EngineWire.constants >>= _)
    exact Fine.bind (P := fun _ => True) (Fine.calls (EngineWire.Apart.constants_free fun _ => true) nofun) fun _ _ => ⟨rfl, rfl, rfl⟩
  rintro ⟨⟨pub, st, ⟨s, u⟩, ⟨b, lv⟩, ts⟩, _⟩ ⟨rfl, rfl, rfl, rfl⟩
  dsimp only
  rw [sq, serve_seq]
  have := serve_leaves (party := party) (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (t := fun _ => none)
    (g := ⟨⟨pub, C.toList.map .corrupt⟩, fun i => ((.init, ∅), .init _), ((s, .init), (.empty, lv), ts), .init _, ()⟩)
    (A (pub, fun i => if i ∈ C then some ((.init, ∅), .init _) else none))
    ⟨fun i => by simp [Log.Corrupt], ⟨rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩, nofun,
      fun _ => ⟨⟨fun _ => trivial, nofun⟩, fun _ h => absurd rfl h⟩, nofun⟩ fun _ => rfl
  refine EngineWire.Apart.leaves_bind (P := fun r => r.2.2 = False) ?_ ?_
  · have e {γ : Type} (p : Prog (Moved Q T L n κ σ X) Moved.Ans (α × γ)) (g t) : played party (Prod.fst <$> p) g t =
        (fun r => ((r.1.1.1, r.1.2), r.2)) <$> played party p g t := by simp only [played, raised, sided, via_map, Common.serve_map]
    show Leaves _ (played party (Prod.fst <$> _) _ _)
    rw [e]
    exact EngineWire.Apart.leaves_map (EngineWire.Apart.leaves_mono this fun _ h => h.2.2)
  rintro ⟨⟨a, g⟩, t, _⟩ rfl
  exact EngineWire.Apart.leaves_mono (left (hw a _) t) fun r h => by rw [h.2]; exact id
omit [Params] in
attribute [local irreducible] game MoulinUnaided.Crossed.unvoided MoulinUnaided.Crossed.real Env.Pr in
theorem kept : Kept := fun _ _ _ _ T _ _ _ _ _ _ _ _ party F₀ Ψ win A hw =>
  congrArg _ (MoulinUnaided.Active.Keyed.unvoided_eq party F₀ Ψ.prf (flat T) _ (never_lost win (fun a _ => hw a _) A))
theorem screen_calls (o : Moved Q T L n κ σ X → Bool) (y w) : (screen party y w).Calls o (1 * (o y).toNat) := by
  rcases y with (z | ⟨i, k, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | ((_ | _ | _ | _ | _ | _ | _) | _) | _) | _⟩) | y | y <;>
    first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | exact .ite ⟨(one_mul _).ge, fun _ => trivial⟩ trivial
theorem verify_calls (pub k m s) : ((heard Q T L n).onBoard.verify pub k m s).Calls Sum.isRight 0 :=
  inner_calls (c := fun _ => false) (fun _ => rfl) (.none ((protocol Q).verify pub k m s) 0)
theorem goal_calls (M : Model (heard Q T L n).onBoard) (a : Forgery τ) (g : Config (heard Q T L n).onBoard) : (M.unanswered 4 a g).Calls Sum.isRight 0 :=
  Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (verify_calls ..) fun _ => trivial) fun _ => trivial
theorem early_calls (a : Forgery τ) (g : Config (heard Q T L n).onBoard) : (Plain.early _ a g).Calls Sum.isRight 0 :=
  Prog.Calls.bind (b := 0) (verify_calls ..) fun _ => trivial
theorem ruling_idle (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) {D D' : Set ℕ} {u m : ℕ} (o : Orderly onWire p D) (e : D' ⊆ D)
    (h : p.Calls (fun y => (onWire y).isJoin) m) (le : u + m ≤ Q.blocks) : Prod.fst <$> p.serve ruling (D', u) = p := by
  induction p generalizing D D' u m with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (o b) e (h b) le)
  | ask y k ih =>
    have same (q : ruling y (D', u) = .ask y fun r => .ret (r, D', u)) : Prod.fst <$> (Prog.ask y k).serve ruling (D', u) = .ask y k := by
      show Prod.fst <$> (ruling y (D', u)).bind _ = _
      rw [q]
      exact congrArg (Prog.ask y) (funext fun r => ih r (o.2.2 r) (e.trans Set.subset_union_left) (h.2 r) (by omega))
    rcases y with (z | ⟨i, j, (_ | _ | _ | _ | (_ | _ | ⟨c, old⟩ | _ | _)) | _⟩ | _ |
      ⟨x, (_ | _ | _ | ((_ | _ | _ | ⟨c, r, held, sum, tags⟩ | ⟨c, v, tags⟩ | _ | _) | _) | _) | _⟩) | y <;> first | exact same rfl | skip
    · have one : 1 ≤ m := h.1
      show Prod.fst <$> (ruling _ (D', u)).bind _ = _
      rw [ruling, if_pos ⟨fun q => o.2.1 c (e q) rfl, by show u < _; omega⟩]
      exact congrArg (Prog.ask _) (funext fun r => ih r (o.2.2 r) (e.trans Set.subset_union_left) (h.2 r) (by show u + 1 + (m - 1) ≤ _; omega))
    · exact congrArg (Prog.ask _) (funext fun r => ih r (o.2.2 r) (Set.insert_subset (.inr rfl) (e.trans Set.subset_union_left)) (h.2 r) le)
    · obtain ⟨v₁, v₂⟩ := v
      obtain rfl : v₁ = c := by_contra fun q => o.1 (if_neg q)
      exact same rfl
omit [Params] in
theorem unchanged : Unchanged := fun _ _ _ _ _ _ _ _ _ _ _ _ A o h => funext fun x => ruling_idle (A x) (o x) subset_rfl (h x) (Nat.zero_add _).le
end MoulinBlock.Active.Keyed
