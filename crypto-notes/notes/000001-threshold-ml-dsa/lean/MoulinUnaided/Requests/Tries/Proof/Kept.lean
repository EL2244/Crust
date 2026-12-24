import MoulinUnaided.Requests.Tries.Proof.Later
import MoulinUnaided.Requests.Tries.Proof.Board
import MoulinUnaided.Refused.Keyed.Proof.Top
/-! # Behind the screen no run is lost -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
open EngineWire (Limits Read)
open EngineWire.Keyed (good Noted)
open Moulin.Engine (Top)
open Crossed (Side)
open Active.Keyed (Fine any members Listed map_congr)
attribute [local irreducible] layout handed taskOf
namespace Screen
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β : Type} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  (w : Known T σ)
def _root_.MoulinUnaided.Requests.Tries.Known.Early (i : Fin Z.n) (h : EngineWire.Handle (Z.setup C R)) : Prop := ∃ s, (w.keyed s).isSome ∧ early s i h
def _root_.MoulinUnaided.Requests.Tries.Known.Late (i : ℕ) (h : T.suite.Handle) : Prop := ∃ s, (w.keyed s).isSome ∧ later s i h
variable (G) in
abbrev Cfg (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) := Config (Unkeyed (heard G Q T L n) T.suite)
structure Inv (g : Cfg G Q T L n) : Prop where
  bad : ∀ i, g.log.Corrupt i ↔ i ∈ C
  eng : Noted w.runs w.nonces w.moved g.shared.1.1.2
  prep : Listed w.named g.shared.1.2.1.1
  own : ∀ i, Good' w.named (g.state i).1.1 ∧ Mine w.named i (g.state i).2
  serves : ∀ x ∈ w.named, w.Serves x
def oraOk : Ora (Z.setup C R) → Prop | .inr (.inr (i, x)) => ∃ j, i = some j ∧ w.Early j x.handle | _ => True
def openOk (c : Option ℕ) : Opened (τ := τ') (Ora (Z.setup C R)) T.suite → Prop
  | .inl y => oraOk w y | .inr (h, x) => ∃ i, c = some i ∧ h = T.suite.handle x.2.1 x.2.2.1 x ∧ w.Late i h
abbrev answer (x : Move (Unkeyed (heard G Q T L n) T.suite)) (g : Cfg G Q T L n) := (wired (board G Q T L n)).answer x g
variable {w} {g : Cfg G Q T L n}
theorem inner_fine {p : Prog Oracle Oracle.Answer β} {P} (h : Leaves P p) : Fine (oraOk w) any P (Active.inner (G := Z.setup C R) p) :=
  Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) (((Fine.all (fun _ => trivial) p).leaves h).mono fun _ => And.right)
theorem opened_fine {c} {p : Prog (Ora (Z.setup C R)) (Active.Ora.Ans _) β} {P} (h : Fine (oraOk w) any P p) : Fine (openOk w c) any P (p.via (oraL (τ := τ'))) :=
  Fine.via (fun _ o => by exact ⟨o, fun _ _ => trivial⟩) h
theorem fetch_fine {N} (bad c sid t new) (z : (heard G Q T L n).Shared) (h : Listed N z.2.1.1) : Fine (oraOk w) any
    (fun r => (r.1 ≠ none → (sid, t) ∈ N) ∧ r.2.1 = z.1 ∧ Listed N r.2.2.1.1) ((heard G Q T L n).ideal bad c (.fetch sid t new) z) := by
  refine Fine.map (inner_fine ?_)
  cases c with
  | none => exact ⟨fun x => absurd rfl x, rfl, h⟩
  | some i =>
    simp only [Prep.answer]
    rcases e : z.2.1.1.may bad i sid t new with _ | M
    · exact ⟨fun x => absurd rfl x, trivial, h⟩
    obtain ⟨x, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    have c : x.1 = t := by_contra fun c => by rw [if_neg fun q => c q.1] at e₂; cases e₂
    exact EngineWire.Apart.leaves_bind (EngineWire.Apart.leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ⟨fun _ => c ▸ h _ _ e₁, trivial, h⟩
def heardOk (N : Set (ℕ × Task)) : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F → Prop
  | .inl (.inl (.inr _)) | .inl (.inr (.engine _)) => False | .inr y => actOk' N (.inr y) | _ => True
def wanted (N : Set (ℕ × Task)) : (y : Want Q T.engine) → y.Ans → Prop | .fetch sid t _, r => r ≠ none → (sid, t) ∈ N | _, _ => True
def heardMay (N : Set (ℕ × Task)) : (y : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F) →
    Two (Two (Active.Ora.Ans _) (Want.Ans Q T.engine)) (Act.Ans rounds') y → Prop | .inl (.inr y), r => wanted N y r | _, _ => True
def closedOk (N : Set (ℕ × Task)) : (Oracle ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F → Prop
  | .inl (.inr (.engine _)) => False | .inr y => actOk' N (.inr y) | _ => True
def closedMay (N : Set (ℕ × Task)) : (y : (Oracle ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F) →
    Two (Two Oracle.Answer (Want.Ans Q T.engine)) (Act.Ans rounds') y → Prop | .inl (.inr y), r => wanted N y r | _, _ => True
theorem heard_fine {N} {m : State × Set ℕ} (h : Good' N m.1) (i k x c) :
    Fine (heardOk N) (heardMay N) (fun r => Good' N r.2.1) ((heard G Q T L n).step i k x c m) := by
  refine Fine.via (ok := closedOk N) (may := closedMay N) (fun y o => ?_) (.ite (fun _ => h) fun _ => ?_)
  · rcases y with (_ | _ | _ | _ | _) | _ <;> exact ⟨o, fun _ => id⟩
  have go : Fine (closedOk N) (closedMay N) (fun r => Good' N r.2) ((Lists.step i k m.1 x).via (pass Q T.engine)) :=
    Fine.via (fun y o => by rcases y with (_ | _ | _) | _ <;> first | exact ⟨o, fun _ => id⟩ | exact ⟨trivial, fun _ => id⟩ | trivial) (Tries.step_fine h x)
  refine Fine.bind (P := fun _ => True) ?_ fun _ _ => .ite (fun _ => Fine.map go) fun _ => h
  cases asked x
  exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
theorem step_fine (I : Inv w g) (i k x) (hx : ∀ y a t p, x = .inr (y, .passed a t p) → At' w.named a) :
    Fine (openOk w (some i)) any (fun r => Inv w r.2) (answer (.step i k x) g) := by
  refine .ite (fun c b => ?_) fun _ => I
  have hi : i ∉ C := fun q => c.1 ((I.bad i).2 q)
  let ok : Opened (τ := τ') (Ora (Z.setup C R)) T.suite ⊕ Want Q T.engine ⊕ T.suite.Prim → Prop
    | .inl (.inl (.inl _)) => True | .inl _ => False | .inr (.inl (.engine _)) => False | .inr (.inl _) => True | .inr (.inr y) => readOk (C := C) w.Late i y
  let may : (y : Opened (τ := τ') (Ora (Z.setup C R)) T.suite ⊕ Want Q T.engine ⊕ T.suite.Prim) →
      Two (OpenedAns (τ := τ') (Active.Ora.Ans _) T.suite) (Two (Want.Ans Q T.engine) (Suite.Prim.Ans _)) y → Prop | .inr (.inl y), r => wanted w.named y r | _, _ => True
  have code {β : Type} {P} {p : T.suite.Code β} (h : Fine (readOk (C := C) w.Late i) any P p) :
      Fine ok may P ((heard G Q T L n).code T.suite (RO' := OpenedAns (τ := τ') (Active.Ora.Ans _) T.suite) p) := Fine.via (fun _ o => by exact ⟨o, fun _ _ => trivial⟩) h
  show Fine _ _ _ (Prog.serve _ _ _ >>= _)
  refine Fine.bind (Fine.serve (ok := ok) (may := may) (P := fun r : _ × (Unkeyed (heard G Q T L n) T.suite).State => Good' w.named r.2.1.1 ∧ Mine w.named i r.2.2)
    (I := fun z : (Unkeyed (heard G Q T L n) T.suite).Shared => z.1.1 = g.shared.1.1 ∧ Listed w.named z.1.2.1.1) (fun y z o J => ?_) ?_ ⟨rfl, I.prep⟩) fun r h => ?_
  · rcases y with ((y | y) | y) | y | y
    · exact ⟨trivial, fun _ _ => ⟨trivial, J⟩⟩
    · exact o.elim
    · exact o.elim
    · rcases y with ⟨sid, t, new⟩ | _ | _ | _
      · exact Fine.map (opened_fine ((fetch_fine _ _ sid t new z.1 J.2).mono fun r h => ⟨h.1, h.2.1.trans J.1, h.2.2⟩))
      · exact ⟨trivial, J⟩
      · exact ⟨trivial, J⟩
      · exact o.elim
    · refine Fine.map ?_
      rcases y with ⟨j, y⟩ | _ | _ <;> simp only [Suite.serve]
      · split_ifs with _ b
        exacts [⟨trivial, J⟩, ⟨trivial, J⟩, ⟨⟨i, rfl, o.1, o.2 fun q => b ((I.bad j).2 q)⟩, fun _ _ => ⟨trivial, J⟩⟩]
      · refine Fine.map ?_
        unfold Suite.lookup; split; exacts [⟨trivial, J⟩, fun _ => ⟨trivial, J⟩]
      · exact ⟨trivial, J⟩
  · refine (code (hear_fine I.serves hi (I.own i).2 fun a t p e => ?_)).bind fun u hu =>
      (Fine.serve (I := fun t => ∀ y ∈ t, placed w.named y) (fun y t o J => ?_) (heard_fine (I.own i).1 i k _ _) (List.forall_mem_nil _)).bind fun v hv =>
        (code (emitAll_fine I.serves hi _ _ _ hv.2 fun a o => (I.own i).2 a (hu.1 ▸ o))).bind fun _ M => ⟨hv.1, M⟩
    · rcases x with _ | ⟨u, _⟩
      · cases e
      · exact hx u a t p (congrArg (fun e => Sum.inr (u, e)) e)
    · rcases y with ((y | y) | y) | y
      · exact ⟨trivial, fun _ _ => ⟨trivial, J⟩⟩
      · exact o.elim
      · exact ⟨by cases y <;> exact o, fun _ m => ⟨m, J⟩⟩
      · exact ⟨trivial, answer_placed hu.2 o J⟩
  · refine ⟨fun j => .trans (by simp [Log.Corrupt, Log.add]) (I.bad j), h.2.1 ▸ I.eng, h.2.2, fun j => ?_, I.serves⟩
    by_cases e : j = i
    · subst e; simpa only [update_self] using h.1
    · simpa only [ne_eq, e, not_false_eq_true, update_of_ne] using I.own j
theorem store_fine {N} (y) (z : Store Z C R) (o : good (F := (rest Q Z C R).face) w.Early (fun (v : Entry) t => (v.sid, taskOf v.key t) ∈ N) y) (h : Listed N z.1.1) :
    Fine (oraOk w) any (fun r => True ∧ Listed N r.2.1.1) (onStore G Q y z) := by
  rcases y with y | y
  swap; · exact ⟨o, fun _ _ => ⟨trivial, h⟩⟩
  refine inner_fine ?_
  rcases y with ((_ | _ | _ | _) | ⟨_ | _, _ | _⟩) | _ | ⟨v, e⟩
  any_goals first | exact ⟨trivial, h⟩ | exact fun _ => ⟨trivial, h⟩
  · show Leaves _ (ite _ _ _)
    split_ifs; exacts [fun _ => ⟨trivial, h⟩, ⟨trivial, h⟩]
  · show Leaves _ (ite _ _ _)
    split_ifs
    swap; · exact ⟨trivial, h⟩
    refine fun _ => ⟨trivial, fun sid x q => ?_⟩
    simp only [Joined.Many.name, Prep.nameUpTo] at q
    split_ifs at q
    swap; · exact h _ _ q
    by_cases c : sid = v.sid
    · subst c; cases (update_self ..).symm.trans q; exact o
    · exact h _ _ ((update_of_ne c ..).symm.trans q)
theorem engine_fine (c y) {N} {P : EngineWire.Asking _ T.engine y × EngineWire.Whole T.engine → Prop} (h : Fine (good (F := (rest Q Z C R).face) w.Early fun (v : Entry) t => (v.sid, taskOf v.key t) ∈ N) any P
    (EngineWire.Named.lines T.wider (rules n) L g.shared.1.1.1 y g.shared.1.1.2)) (hy : isBase Q T.engine y = false) (l : Listed N g.shared.1.2.1.1) :
    Fine (openOk w none) any (fun r => r = (none, g) ∨ ∃ a, r.1 = some (some a) ∧ r.2.log = g.log ∧ r.2.state = g.state ∧ P (a, r.2.shared.1.1.2) ∧
      Listed N r.2.shared.1.2.1.1) (answer (.ideal c (.inl (.engine y))) g) := by
  refine .ite (fun _ => Fine.map (Fine.map (opened_fine (.ite (fun b => ?_) fun _ => Fine.map ?_)))) fun _ => .inl rfl
  · rw [hy] at b; cases b
  · exact (Fine.serve (fun y z => store_fine y z) h l).mono fun r q => .inr ⟨_, rfl, rfl, rfl, q⟩
theorem At'.more {N N'} (h : N ⊆ N') {a} (q : At' N a) : At' N' a := ⟨h q.1, q.2⟩
theorem Inv.next (I : Inv w g) {w' : Known T σ} {g' : Cfg G Q T L n} (l : g'.log = g.log) (s : g'.state = g.state)
    (e : Noted w'.runs w'.nonces w'.moved g'.shared.1.1.2) (p : Listed w'.named g'.shared.1.2.1.1) (sub : w.named ⊆ w'.named)
    (sv : ∀ x ∈ w'.named, w'.Serves x) : Inv w' g' := by
  refine ⟨l ▸ I.bad, e, p, fun i => s ▸ ⟨⟨⟨fun k => ?_, fun _ _ q => sub ((I.own i).1.good.loaded _ _ q)⟩, (I.own i).1.orders⟩, fun a o => ((I.own i).2 a o).imp_left (At'.more sub)⟩, sv⟩
  have := (I.own i).1.good.runs k
  split at this <;> first | exact sub this | trivial
theorem other_fine (I : Inv w g) (c) (y : Want Q T.engine ⊕ T.suite.Prim)
    (hy : match y with | .inl (.engine (.inl (.start ..))) | .inl (.engine (.inl (.begin ..))) | .inl (.engine (.inl (.reply ..)))
                       | .inl (.engine (.inl (.pass ..))) => False | _ => True) :
    Fine (openOk w none) any (fun r => Inv w r.2) (answer (.ideal c y) g) := by
  have eng (y) (b) (h) : Fine (openOk w none) any (fun r => Inv w r.2) (answer (.ideal c (.inl (.engine y))) g) :=
    (engine_fine c y (EngineWire.Keyed.lines_other I.eng y h) b I.prep).mono fun r q =>
      q.elim (· ▸ I) fun ⟨_, _, l, s, e, p⟩ => I.next l s e p subset_rfl I.serves
  rcases y with (⟨sid, t, new⟩ | _ | _ | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨j, y⟩ | _ | _ <;> first | exact hy.elim | exact eng _ rfl trivial | skip
  all_goals refine .ite (fun b => Fine.map (Fine.map ?_)) fun _ => I
  · exact opened_fine ((fetch_fine _ _ sid t new _ I.prep).mono fun r h => I.next rfl rfl (h.2.1 ▸ I.eng) h.2.2 subset_rfl I.serves)
  · exact I
  · exact I
  · exact I
  · cases c <;> simp only [Suite.serve]
    · exact I
    · rw [if_pos (b _ rfl)]; exact I
  · refine Fine.map ?_
    unfold Suite.lookup; split; exacts [I.next rfl rfl I.eng I.prep subset_rfl I.serves, fun _ => I.next rfl rfl I.eng I.prep subset_rfl I.serves]
  · exact I.next rfl rfl I.eng I.prep subset_rfl I.serves
variable {party : Fin σ.U → Fin Z.n}
abbrev Table (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) := Side (plan T) → Option (Crossed.Held κ σ)
def Agree (w : Known T σ) (t : Table T κ σ) : Prop := ∀ s, (t s).map (·.slot) = w.keyed s
abbrev Heard (Q : Caps) (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Reading (τ := τ') (Active.Ora.Ans (Z.setup C R)) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) T.suite
abbrev Read' (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) := Prog ((Oracle ⊕ Crossed.Asks (plan T) κ σ X) ⊕ Bool × (plan T).H)
  (Two (Two Oracle.Answer (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) fun _ => Stream)
def sided (p : Heard Q T κ σ X β) : Read' T κ σ X β := p.via fun
  | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
  | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
  | .inl (.inl (.inr (.inl (.inr _)))) => pure False
  | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
  | .inl (.inr y) => .ask (.inl (.inr y)) .ret
  | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable (G) in
def raised (p : Prog (Asked Q T L n κ σ X) Asked.Ans β) :
    Prog (Move (Real (heard G Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) β := p.via fun
  | .inl x => (up G x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
/-- A program of the adversary on the game and the keys. -/
def played (party : Fin σ.U → Fin Z.n) (p : Prog (Asked Q T L n κ σ X) Asked.Ans β) (g : Cfg G Q T L n) (t : Table T κ σ × Prop) :=
  (sided (Q := Q) ((raised G p).serve (reading (board G Q T L n)) g)).serve (Crossed.gate (O := Oracle) (RO := Oracle.Answer) (K := Octets 32) party) t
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
def heardOk' (w : Known T σ) : (Ora (Z.setup C R) ⊕ Crossed.Asks (plan T) κ σ X) ⊕ Point (τ := τ') T.suite → Prop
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
def Holds (w : β → Known T σ) (r : (β × Cfg G Q T L n) × Table T κ σ × Prop) : Prop := Inv (w r.1.1) r.1.2 ∧ Agree (w r.1.1) r.2.1 ∧ r.2.2 = False
theorem move_fine {x : Move (Real (heard G Q T L n) T.suite)} {P} (h : Fine (openOk w (mover x)) any P ((carry x).serve (wired (board G Q T L n)).answer g)) :
    Fine (heardOk' (κ := κ) (X := X) w) any P (reading (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (board G Q T L n) (.inl x) g) :=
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
  have keep {β : Type} (r : (β × Cfg G Q T L n) × Table T κ σ × Prop) (h : Inv w r.1.2 ∧ r.2 = (t, False)) : Inv w r.1.2 ∧ Agree w r.2.1 ∧ r.2.2 = False :=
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
  · show Leaves _ (played party (ite _ _ _) _ _)
    split_ifs with h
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
  · show Leaves _ (played party (ite _ _ _) _ _)
    split_ifs with h
    swap; · exact no _
    refine asked_leaves (ideal_leaves a c _ (engine_fine c _ (EngineWire.Keyed.lines_reply I.eng (fun y e ns e' j m o => h y e ns e' j m
      fun q => o (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)) r held sum tags) rfl I.prep)) ?_
    rintro ⟨⟨m, g'⟩, _⟩ ⟨h | ⟨m, rfl, l, s, e, p⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only; rw [if_neg (by simp)]; exact ⟨I, a, rfl⟩
    · cases m <;> dsimp only <;> (first | rw [if_pos (by rfl)] | rw [if_neg nofun]) <;> exact ⟨I.next l s e p subset_rfl I.serves, a, rfl⟩
  · show Leaves _ (played party (ite _ _ _) _ _)
    split_ifs with h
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
theorem never_lost (win : Goal (heard G Q T L n).onBoard α) (hw : ∀ a l, (logged win a l).Calls Sum.isRight 0) (A : Player Q T L n κ σ X α) :
    Leaves (¬ ·.2.2) ((game win (screened party A)).serve (Crossed.gate (K := Octets 32) party) (fun _ => none, False)) := by
  have left {γ : Type} {p : Prog (Ora (Z.setup C R)) (Active.Ora.Ans _) γ} (h : p.Calls Sum.isRight 0) (t : Table T κ σ) : Leaves (fun r => True ∧ r.2 = (t, False))
      ((sided (Q := Q) (X := X) (p.via fun y => .ask (.inl (.inl y)) .ret)).serve (Crossed.gate party) (t, False)) :=
    gate_fine (Fine.via (ok := fun | .inl (.inl (.inl _)) => True | _ => False) (may := any)
      (by rintro (((_ | _) | _) | _) o <;> first | exact o.elim | exact ⟨trivial, fun _ _ => trivial⟩)
      (Fine.via (ok := fun y => y.isRight = false) (may := any) (by rintro (_ | _) o; exacts [⟨trivial, fun _ _ => trivial⟩, nomatch o]) (Fine.calls h fun _ => id)))
  show Leaves _ ((sided (Q := Q) (named win (screened party A))).serve _ _)
  have sq {γ δ : Type} (p : Heard Q T κ σ X γ) (f : γ → Heard Q T κ σ X δ) : sided (p >>= f) = sided p >>= fun a => sided (f a) := via_bind ..
  unfold named readGame
  rw [sq, serve_seq]
  refine EngineWire.Apart.leaves_bind (P := fun r => (r.1.2.1 = fun _ => ((.init, fun _ => none), ∅)) ∧ r.1.2.2.1.2 = .init ∧ r.1.2.2.2.1.1 = .empty ∧ r.2 = (fun _ => none, False))
    ?_ ?_
  · refine gate_fine (P := fun r : Unit × (ℕ → (heard G Q T L n).State) × (heard G Q T L n).Shared =>
      (r.2.1 = fun _ => ((.init, fun _ => none), ∅)) ∧ r.2.2.1.2 = .init ∧ r.2.2.2.1.1 = .empty) ?_ |> (EngineWire.Apart.leaves_mono · fun r h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    refine sided_fine (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (fun _ => rfl) (Fine.via (ok := fun _ => False) (may := any) nofun ?_)
    show Fine _ _ _ (EngineWire.constants >>= _)
    exact Fine.bind (P := fun _ => True) (Fine.calls (EngineWire.Apart.constants_free fun _ => true) nofun) fun _ _ => ⟨rfl, rfl, rfl⟩
  rintro ⟨⟨pub, st, ⟨s, u⟩, ⟨b, lv⟩, ts⟩, _⟩ ⟨rfl, rfl, rfl, rfl⟩
  dsimp only
  rw [sq, serve_seq]
  have := serve_leaves (G := G) (party := party) (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (t := fun _ => none)
    (g := ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (((.init, fun _ => none), ∅), .init _), ((s, .init), (.empty, lv), ts), .init _, ()⟩)
    (A (pub, fun i => if i ∈ C then some (((.init, fun _ => none), ∅), .init _) else none))
    ⟨fun i => by simp [Log.Corrupt], ⟨rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩, nofun,
      fun _ => ⟨⟨⟨fun _ => trivial, nofun⟩, nofun⟩, fun _ h => absurd rfl h⟩, nofun⟩ fun _ => rfl
  refine EngineWire.Apart.leaves_bind (P := fun r => r.2.2 = False) ?_ ?_
  · have e {γ : Type} (p : Prog (Asked Q T L n κ σ X) Asked.Ans (α × γ)) (g : Cfg G Q T L n) (t) : played party (Prod.fst <$> p) g t =
        (fun r => ((r.1.1.1, r.1.2), r.2)) <$> played party p g t := by simp only [played, raised, sided, via_map, Common.serve_map]
    rw [show ∀ x, upward G (screened party A) x = raised G (screened party A x) from fun _ => congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)]
    show Leaves _ (played (G := G) party (Prod.fst <$> _) _ _)
    rw [e]
    exact EngineWire.Apart.leaves_map (EngineWire.Apart.leaves_mono this fun _ h => h.2.2)
  rintro ⟨⟨a, g⟩, t, _⟩ rfl
  exact EngineWire.Apart.leaves_mono (left (hw a _) t) fun r h => by rw [h.2]; exact id
theorem screen_calls (o : Asked Q T L n κ σ X → Bool) (y w) : (screen party y w).Calls o (1 * (o y).toNat) := by
  rcases y with (z | ⟨i, k, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | (_ | _ | _ | _ | _ | _ | _) | _) | _⟩) | y | y <;>
    first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | exact .ite ⟨(one_mul _).ge, fun _ => trivial⟩ trivial
theorem goal_calls (M : Model (heard G Q T L n).onBoard) (a : Forgery τ') (g : Config (heard G Q T L n).onBoard) : (M.unanswered 4 a g).Calls Sum.isRight 0 := by
  have h (p : Prog Oracle Oracle.Answer Prop) : (Active.inner (G := Z.setup C R) p).Calls Sum.isRight 0 := inner_calls (c := fun _ => false) (fun _ => rfl) (.none p 0)
  exact Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (h ((protocol Q).verify g.log.pub a.origin.key a.msg a.sig)) fun _ => trivial) fun _ => trivial
end Screen
end MoulinUnaided.Requests.Tries
