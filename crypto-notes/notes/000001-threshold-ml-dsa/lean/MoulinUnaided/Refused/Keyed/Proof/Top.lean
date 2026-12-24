import MoulinUnaided.Refused.Keyed.Proof.Game
import MoulinUnaided.Refused.Level.Proof
/-! # Behind the screen no run is lost -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Keyed
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools closed keyFor)
open EngineWire (Limits Read)
open EngineWire.Keyed (good Noted)
open Crossed (Side)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  {party : Fin σ.U → Fin Z.n} {w : Known T σ} {g : Cfg Q T L n}

abbrev Table (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) := Side (plan T) → Option (Crossed.Held κ σ)
def Agree (w : Known T σ) (t : Table T κ σ) : Prop := ∀ s, (t s).map (·.slot) = w.keyed s
abbrev Heard (Q : Caps) (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Reading (τ := τ) (Ora.Ans (Z.setup C R)) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) T.suite
abbrev Read' (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) := Prog ((Oracle ⊕ Crossed.Asks (plan T) κ σ X) ⊕ Bool × (plan T).H)
  (Two (Two Oracle.Answer (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) fun _ => OneKey.Stream)
def sided (p : Heard Q T κ σ X β) : Read' T κ σ X β := p.via fun
  | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
  | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
  | .inl (.inl (.inr (.inl (.inr _)))) => pure False
  | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
  | .inl (.inr y) => .ask (.inl (.inr y)) .ret
  | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
def raised (p : Prog (Asked Q T L n κ σ X) Asked.Ans β) :
    Prog (Move (Real (heard Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) β := p.via fun
  | .inl x => (up x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
/-- A program of the adversary on the game and the keys. -/
def played (party : Fin σ.U → Fin Z.n) (p : Prog (Asked Q T L n κ σ X) Asked.Ans β) (g : Cfg Q T L n) (t : Table T κ σ × Prop) :=
  (sided (Q := Q) ((raised p).serve (reading (board Q T L n)) g)).serve (Crossed.gate (O := Oracle) (RO := Oracle.Answer) (K := Octets 32) party) t
theorem played_bind {γ : Type} (p : Prog (Asked Q T L n κ σ X) Asked.Ans β) (f : β → Prog (Asked Q T L n κ σ X) Asked.Ans γ) (t) :
    played party (p >>= f) g t = played party p g t >>= fun r => played party (f r.1.1) r.1.2 r.2 := by
  simp only [played, raised, sided, via_bind, serve_seq]

def readerOk (t : Table T κ σ) : (Oracle ⊕ Crossed.Asks (plan T) κ σ X) ⊕ Bool × (plan T).H → Prop
  | .inr (b, x) => ∃ k ∈ (plan T).root x, (t (k.1, b)).isSome | .inl (.inr (.inr _)) => False | _ => True
theorem gate_fine {t : Table T κ σ} {p : Read' T κ σ X β} {P} (h : Fine (readerOk t) any P p) :
    Leaves (fun r => P r.1 ∧ r.2 = (t, False)) (p.serve (Crossed.gate party) (t, False)) := by
  refine Fine.ends (ok := fun _ => True) (Fine.serve (I := (· = (t, False))) ?_ h rfl)
  rintro ((y | y | y) | ⟨b, x⟩) _ o rfl
  · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
  · exact o.elim
  · obtain ⟨k, e, o⟩ := o
    obtain ⟨p, o⟩ := Option.isSome_iff_exists.1 o
    replace e : (plan T).root x = some k := e
    rw [Crossed.gate, e]
    simp only [o, Option.bind_some, Option.map_some]
    exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
theorem Agree.some {t : Table T κ σ} (a : Agree w t) {s} (h : (w.keyed s).isSome) : (t s).isSome := by rw [← a s] at h; simpa using h
def heardOk' (w : Known T σ) : (Ora (Z.setup C R) ⊕ Crossed.Asks (plan T) κ σ X) ⊕ Point (τ := τ) T.suite → Prop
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
    Fine (heardOk' (κ := κ) (X := X) w) any P (reading (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (board Q T L n) (.inl x) g) :=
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
theorem asked_leaves {y : Asked Q T L n κ σ X} {f : y.Ans → Known T σ} {P} {u} (h : Leaves P (played party (call y) g u))
    (hP : ∀ r, P r → Inv (f r.1.1) r.1.2 ∧ Agree (f r.1.1) r.2.1 ∧ r.2.2 = False) :
    Leaves (Holds (·.2)) (played party (.ask y fun r => .ret (r, f r)) g u) := by
  rw [Prog.ask_eq, played_bind]; exact EngineWire.Apart.leaves_bind h hP
theorem screen_leaves (I : Inv w g) (a : Agree w t) (y : Asked Q T L n κ σ X) : Leaves (Holds (·.2)) (played party (screen party y w) g (t, False)) := by
  have no {β : Type} (b : β) : Leaves (Holds (·.2)) (played (X := X) party (pure (b, w)) g (t, False)) := ⟨I, a, rfl⟩
  have keep {β : Type} (r : (β × Cfg Q T L n) × Table T κ σ × Prop) (h : Inv w r.1.2 ∧ r.2 = (t, False)) : Inv w r.1.2 ∧ Agree w r.2.1 ∧ r.2.2 = False :=
    ⟨h.1, h.2 ▸ a, by rw [h.2]⟩
  have st (i k x) (h) : Leaves (Holds (·.2)) (played (X := X) party (.ask (.inl (.step i k x)) fun r => .ret (r, w)) g (t, False)) :=
    asked_leaves (step_leaves a i k x (step_fine I i k x h)) keep
  have ot (c x) (h) : Leaves (Holds (·.2)) (played (X := X) party (.ask (.inl (.ideal c x)) fun r => .ret (r, w)) g (t, False)) :=
    asked_leaves (ideal_leaves a c x (other_fine I c x h)) keep
  rcases y with (z | ⟨i, k, x | ⟨x, _ | _ | _ | ⟨b, tags, past⟩⟩⟩ | _ | ⟨c, (_ | _ | _ | (_ | ⟨j, u⟩ | ⟨k, ns⟩ | ⟨k, r, held, sum, tags⟩ | ⟨k, v, tags⟩ | _ | _) | _) | _⟩) |
    y | ⟨s, b, u, c⟩
  · exact fun _ => ⟨I, a, rfl⟩
  · exact st _ _ _ nofun
  · exact st _ _ _ nofun
  · exact st _ _ _ nofun
  · exact st _ _ _ nofun
  · simp only [screen]; split_ifs with h
    exacts [st _ _ _ fun _ _ _ _ e => by cases e; exact h, no _]
  · exact ⟨I, a, rfl⟩
  any_goals exact ot _ _ trivial
  · refine asked_leaves (ideal_leaves a c _ (engine_fine c _ (EngineWire.Keyed.lines_start I.eng (rules_ok n) j u) rfl I.prep)) ?_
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
    have sv : ∀ x ∈ w.named ∪ {x | ∃ y ∈ w.runs[k]?, x = (v.sid, taskOf v.key y.2)}, w.Serves x := by
      rintro x (m | ⟨y, e, rfl⟩); exacts [I.serves x m, h.2.2 y e]
    refine asked_leaves (ideal_leaves a c _ (engine_fine c _ (N := w.named ∪ {x | ∃ y ∈ w.runs[k]?, x = (v.sid, taskOf v.key y.2)})
      (EngineWire.Keyed.lines_pass I.eng (fun y e ns e' j m o => h.1 y e ns e' j m fun q => o (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)) v tags h.2.1
        fun y e => .inr ⟨y, e, rfl⟩) rfl fun _ _ e => .inl (I.prep _ _ e))) ?_
    rintro ⟨⟨m, g'⟩, _⟩ ⟨h | ⟨m, rfl, l, s, e, p⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨I.next rfl rfl I.eng (fun _ _ e => .inl (I.prep _ _ e)) Set.subset_union_left sv, a, rfl⟩
    · exact ⟨I.next l s e p Set.subset_union_left sv, a, rfl⟩
  · exact fun _ => ⟨I, a, rfl⟩
  · have free : w.Free party s b u ↔ Crossed.Free party t s b u := by
      refine and_congr (by rw [← a s]; simp) (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun s' => ?_)
      rw [← a s']; cases t s' <;> simp
    show Leaves _ (Prog.bind (Crossed.gate party (.inl (.inr (.inr (s, b, u, c)))) (t, False)) _)
    simp only [Crossed.gate, ← free]
    split_ifs with h
    swap; · exact ⟨I, a, rfl⟩
    have more {s'} (o : (w.keyed s').isSome) : (update w.keyed s (some b) s').isSome := by
      by_cases e : s' = s
      · subst e; simp
      · rwa [update_of_ne e]
    refine fun sent => ⟨⟨I.bad, I.eng, I.prep, I.own, fun x m i hi j hj c₁ c₂ ne => (I.serves x m i hi j hj c₁ c₂ ne).imp fun _ q => ⟨more q.1, q.2⟩⟩, fun s' => ?_, rfl⟩
    by_cases e : s' = s
    · subst e; simp [Crossed.held]
    · simpa only [ne_eq, e, not_false_eq_true, update_of_ne] using a s'
theorem serve_leaves (p : Prog (Asked Q T L n κ σ X) Asked.Ans β) (I : Inv w g) (a : Agree w t) :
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
    Leaves (¬ ·.2.2) ((game win (screened party A)).serve (Crossed.gate (K := Octets 32) party) (fun _ => none, False)) := by
  have left {γ : Type} {p : Prog (Ora (Z.setup C R)) (Ora.Ans _) γ} (h : p.Calls Sum.isRight 0) (t : Table T κ σ) : Leaves (fun r => True ∧ r.2 = (t, False))
      ((sided (Q := Q) (X := X) (p.via fun y => .ask (.inl (.inl y)) .ret)).serve (Crossed.gate party) (t, False)) :=
    gate_fine (Fine.via (ok := fun | .inl (.inl (.inl _)) => True | _ => False) (may := any)
      (by rintro (((_ | _) | _) | _) o <;> first | exact o.elim | exact ⟨trivial, fun _ _ => trivial⟩)
      (Fine.via (ok := fun y => y.isRight = false) (may := any) (by rintro (_ | _) o; exacts [⟨trivial, fun _ _ => trivial⟩, nomatch o]) (Fine.calls h fun _ => id)))
  show Leaves _ ((sided (Q := Q) (named win (screened party A))).serve _ _)
  have sq {γ δ : Type} (p : Heard Q T κ σ X γ) (f : γ → Heard Q T κ σ X δ) : sided (p >>= f) = sided p >>= fun a => sided (f a) := via_bind ..
  unfold named readGame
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
  · have e {γ : Type} (p : Prog (Asked Q T L n κ σ X) Asked.Ans (α × γ)) (g t) : played party (Prod.fst <$> p) g t =
        (fun r => ((r.1.1.1, r.1.2), r.2)) <$> played party p g t := by simp only [played, raised, sided, via_map, Common.serve_map]
    show Leaves _ (played party (Prod.fst <$> _) _ _)
    rw [e]
    exact EngineWire.Apart.leaves_map (EngineWire.Apart.leaves_mono this fun _ h => h.2.2)
  rintro ⟨⟨a, g⟩, t, _⟩ rfl
  exact EngineWire.Apart.leaves_mono (left (hw a _) t) fun r h => by rw [h.2]; exact id
theorem unvoided_eq {O K Y Z X' : Type} {RO : O → Type} {π : KeyChain.Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y] [AddCommGroup K]
    (F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K) (F : K → X' ⊕ π.Lab → Y × K) (hashed : π.H → X') (D : Crossed.Reader π κ σ O RO Z K Y)
    (l : Leaves (¬ ·.2.2) (D.serve (Crossed.gate party) (fun _ => none, False))) :
    Crossed.unvoided party F₀ F hashed D = Crossed.real party F₀ F hashed D := by
  have e : Prod.fst <$> D.serve (Crossed.gate party) (fun _ => none, False) = Crossed.gated party D :=
    map_congr (EngineWire.Apart.leaves_mono l fun r h => propext ⟨fun x => ⟨x, h⟩, And.left⟩)
  unfold Crossed.unvoided Crossed.real
  rw [e]; rfl
attribute [local irreducible] game Crossed.unvoided Crossed.real Env.Pr in
theorem kept : Kept := fun _ _ _ _ T _ _ _ _ _ _ _ _ party F₀ Ψ win A hw =>
  congrArg _ (unvoided_eq party F₀ Ψ.prf (flat T) _ (never_lost win (fun a _ => hw a _) A))
theorem screen_calls (o : Asked Q T L n κ σ X → Bool) (y w) : (screen party y w).Calls o (1 * (o y).toNat) := by
  rcases y with (z | ⟨i, k, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | (_ | _ | _ | _ | _ | _ | _) | _) | _⟩) | y | y <;>
    first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | exact .ite ⟨(one_mul _).ge, fun _ => trivial⟩ trivial
theorem counts : Counts := fun Q Z C R T L n α K₀ X κ σ party A k s m w p => by
  have c {o m} (h : ∀ x, (A x).Calls o m) (x) : (screened party A x).Calls o m :=
    ((Prog.Calls.serve (k := 1) (screen_calls o) (h x) _).mono (one_mul m).le).map
  exact ⟨fun d b => ⟨c b.oracles, c b.steps, c b.hashes, c b.messages, c b.whole, c b.parts, fun j => c (b.opens j), b.caps⟩,
    fun b => ⟨c b.oracles, c b.steps, c b.hashes, c b.messages, c b.whole, c b.parts, b.caps⟩⟩
attribute [local irreducible] readGame in
theorem game_further (win : Goal (heard Q T L n).onBoard α) (B : Player Q T L n κ σ X α) {o : Crossed.Asks (plan T) κ σ X → Bool} {t}
    (h : ∀ x, (B x).Calls (Sum.elim (fun _ => false) o) t) : (game win B).Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) t := by
  unfold game
  refine (Prog.Calls.via (k := 1) (fun y => ?_) (read_further (τ := τ) (board Q T L n) C _ (upward B) (upward_calls (o := fun _ => false)
    (fun x => (Prog.Calls.none _ 0)) h))).mono (one_mul t).le
  rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
attribute [local irreducible] game in
theorem exchanges : Exchanges := fun Q Z C R T L n α K₀ X κ σ party win A t h h' => by
  have c {o} (h : ∀ x, (A x).Calls o t) (x) : (screened party A x).Calls o t := ((Prog.Calls.serve (k := 1) (screen_calls o) (h x) _).mono (one_mul t).le).map
  exact ⟨game_further win _ (c h), game_further win _ (c h')⟩
theorem goal_calls (M : Model (heard Q T L n).onBoard) (a : Forgery τ) (g : Config (heard Q T L n).onBoard) : (M.unanswered 4 a g).Calls Sum.isRight 0 := by
  have h (p : Prog Oracle Oracle.Answer Prop) : (inner (G := Z.setup C R) p).Calls Sum.isRight 0 := inner_calls (c := fun _ => false) (fun _ => rfl) (.none p 0)
  exact Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (h ((protocol Q).verify g.log.pub a.origin.key a.msg a.sig)) fun _ => trivial) fun _ => trivial
theorem forgery_eq [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ Ψ) (A : Player Q T L n κ σ X (Forgery τ)) :
    forgery party F₀ Ψ A = Refused.forgery party F₀ Ψ (screened party A) :=
  kept Q Z C R T L n _ K₀ X κ σ party F₀ Ψ ((board Q T L n).bearing.unanswered 4) A (goal_calls _)
theorem figure : Figure := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p ε ε' b => by
  rw [forgery_eq]
  exact Level.figure Q Z C R T L n K₀ X κ σ party F₀ Ψ _ k s m w p ε ε' ((counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 b)
end MoulinUnaided.Active.Keyed
