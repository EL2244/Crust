import Block.Active.Keyed.Proof.Engine
import Block.Active.Keyed.Proof.Later
import Common.Channels.Proof.Open
import Block.Joined.Main
import Block.Active.Proof.Game.GameCalls
/-! # What the screen notes holds in the game, and each read has its key -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Keyed
open MoulinUnaided.Active.Keyed (Fine any map_congr)
open MoulinUnaided (Octets Bits)
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinBlock.EngineWire (Limits Read)
open MoulinBlock.EngineWire.Keyed (good Noted)
open MoulinBlock.Engine (Top)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  (w : Known T σ)

def Known.Early (i : Fin Z.n) (h : EngineWire.Handle (Z.setup C R)) : Prop := ∃ s, (w.keyed s).isSome ∧ early s i h
def Known.Late (i : ℕ) (h : T.suite.Handle) : Prop := ∃ s, (w.keyed s).isSome ∧ later s i h
def Listed (N : Set (ℕ × Task)) (b : Prep) : Prop := ∀ sid x, b.named sid = some x → (sid, x.1) ∈ N
abbrev Cfg (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) := Config (Unkeyed (heard Q T L n) T.suite)
structure Inv (g : Cfg Q T L n) : Prop where
  bad : ∀ i, g.log.Corrupt i ↔ i ∈ C
  eng : Noted w.runs w.nonces w.moved g.shared.1.1.2
  prep : Listed w.named g.shared.1.2.1.1
  own : ∀ i, Good w.named (g.state i).1.1 ∧ Mine w.named i (g.state i).2
  serves : ∀ x ∈ w.named, w.Serves x
def oraOk : Ora (Z.setup C R) → Prop | .inr (.inr (i, x)) => ∃ j, i = some j ∧ w.Early j x.handle | _ => True
def openOk (c : Option ℕ) : Opened (τ := τ) (Ora (Z.setup C R)) T.suite → Prop
  | .inl y => oraOk w y | .inr (h, x) => ∃ i, c = some i ∧ h = T.suite.handle x.2.1 x.2.2.1 x ∧ w.Late i h
abbrev answer (x : Move (Unkeyed (heard Q T L n) T.suite)) (g : Cfg Q T L n) := (wired (board Q T L n)).answer x g
variable {w} {g : Cfg Q T L n}

theorem listed_join {N} {b : Prep} (h : Listed N b) (c : Prop) [Decidable c] (sid) : Listed N (if c then b.join sid else b) := by
  split; exacts [h, h]
theorem inner_fine {p : Prog Oracle Oracle.Answer β} {P} (h : Leaves P p) : Fine (oraOk w) any P (inner (G := Z.setup C R) p) :=
  Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) (((Fine.all (fun _ => trivial) p).leaves h).mono fun _ => And.right)
theorem opened_fine {c} {p : Prog (Ora (Z.setup C R)) (Ora.Ans _) β} {P} (h : Fine (oraOk w) any P p) : Fine (openOk w c) any P (p.via (oraL (τ := τ))) :=
  Fine.via (fun _ o => by exact ⟨o, fun _ _ => trivial⟩) h
theorem fetch_fine {N} (bad c sid t new) (z : (heard Q T L n).Shared) (h : Listed N z.2.1.1) : Fine (oraOk w) any
    (fun r => (r.1 ≠ none → (sid, t) ∈ N) ∧ r.2.1 = z.1 ∧ Listed N r.2.2.1.1) ((heard Q T L n).ideal bad c (.fetch sid t new) z) := by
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

/-! ## A step of the later rounds -/
def heardOk (N : Set (ℕ × Task)) : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act Block.rounds Val F → Prop
  | .inl (.inl (.inr _)) | .inl (.inr (.engine _)) => False | .inr y => actOk N (.inr y) | _ => True
def wanted (N : Set (ℕ × Task)) : (y : Want Q T.engine) → y.Ans → Prop | .fetch sid t _, r => r ≠ none → (sid, t) ∈ N | _, _ => True
def heardMay (N : Set (ℕ × Task)) : (y : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act Block.rounds Val F) →
    Two (Two (Ora.Ans _) (Want.Ans Q T.engine)) (Act.Ans Block.rounds) y → Prop | .inl (.inr y), r => wanted N y r | _, _ => True
def closedOk (N : Set (ℕ × Task)) : (Oracle ⊕ Want Q T.engine) ⊕ Act Block.rounds Val F → Prop
  | .inl (.inr (.engine _)) => False | .inr y => actOk N (.inr y) | _ => True
def closedMay (N : Set (ℕ × Task)) : (y : (Oracle ⊕ Want Q T.engine) ⊕ Act Block.rounds Val F) →
    Two (Two Oracle.Answer (Want.Ans Q T.engine)) (Act.Ans Block.rounds) y → Prop | .inl (.inr y), r => wanted N y r | _, _ => True
theorem heard_fine {N} {m : Machine × Set ℕ} (h : Good N m.1) (i k x c) :
    Fine (heardOk N) (heardMay N) (fun r => Good N r.2.1) ((heard Q T L n).step i k x c m) := by
  refine Fine.via (ok := closedOk N) (may := closedMay N) (fun y o => ?_) (.ite (fun _ => h) fun _ => ?_)
  · rcases y with (_ | _ | _ | _ | _ | _) | _ <;> exact ⟨o, fun _ => id⟩
  have go : Fine (closedOk N) (closedMay N) (fun r => Good N r.2) ((m.1.step i k x).via (pass Q T.engine)) :=
    Fine.via (fun y o => by rcases y with (_ | _ | _ | _ | _) | _ <;> first | exact ⟨o, fun _ => id⟩ | exact ⟨trivial, fun _ => id⟩ | trivial) (h.step x)
  refine Fine.bind (P := fun _ => True) ?_ fun _ _ => .ite (fun _ => Fine.map go) fun _ => h
  cases asked x
  exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
theorem step_fine (I : Inv w g) (i k x) (hx : ∀ y a t p, x = .inr (y, .passed a t p) → At w.named a) :
    Fine (openOk w (some i)) any (fun r => Inv w r.2) (answer (.step i k x) g) := by
  refine .ite (fun c b => ?_) fun _ => I
  have hi : i ∉ C := fun q => c.1 ((I.bad i).2 q)
  let ok : Opened (τ := τ) (Ora (Z.setup C R)) T.suite ⊕ Want Q T.engine ⊕ T.suite.Prim → Prop
    | .inl (.inl (.inl _)) => True | .inl _ => False | .inr (.inl (.engine _)) => False | .inr (.inl _) => True | .inr (.inr y) => readOk (C := C) w.Late i y
  let may : (y : Opened (τ := τ) (Ora (Z.setup C R)) T.suite ⊕ Want Q T.engine ⊕ T.suite.Prim) →
      Two (OpenedAns (τ := τ) (Ora.Ans _) T.suite) (Two (Want.Ans Q T.engine) (Suite.Prim.Ans _)) y → Prop | .inr (.inl y), r => wanted w.named y r | _, _ => True
  have code {β : Type} {P} {p : T.suite.Code β} (h : Fine (readOk (C := C) w.Late i) any P p) :
      Fine ok may P ((heard Q T L n).code T.suite (RO' := OpenedAns (τ := τ) (Ora.Ans _) T.suite) p) := Fine.via (fun _ o => by exact ⟨o, fun _ _ => trivial⟩) h
  show Fine _ _ _ (Prog.serve _ _ _ >>= _)
  refine Fine.bind (Fine.serve (ok := ok) (may := may) (P := fun r : _ × (Unkeyed (heard Q T L n) T.suite).State => Good w.named r.2.1.1 ∧ Mine w.named i r.2.2)
    (I := fun z : (Unkeyed (heard Q T L n) T.suite).Shared => z.1.1 = g.shared.1.1 ∧ Listed w.named z.1.2.1.1) (fun y z o J => ?_) ?_ ⟨rfl, I.prep⟩) fun r h => ?_
  · rcases y with ((y | y) | y) | y | y
    · exact ⟨trivial, fun _ _ => ⟨trivial, J⟩⟩
    · exact o.elim
    · exact o.elim
    · rcases y with ⟨sid, t, new⟩ | _ | _ | _ | sid
      · exact Fine.map (opened_fine ((fetch_fine _ _ sid t new z.1 J.2).mono fun r h => ⟨h.1, h.2.1.trans J.1, h.2.2⟩))
      · exact ⟨trivial, J⟩
      · exact ⟨trivial, J⟩
      · exact o.elim
      · exact ⟨trivial, J.1, listed_join J.2 _ sid⟩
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

/-! ## A move in the engine -/
theorem key_named (v : ℕ × Entry) (t : Job Z C R) : v.2.key = (named v t).key := by unfold named; first | rfl | (split <;> rfl)
theorem listed_enrol {N} {b : Prep} {sid t} (h : Listed N b) (o : (sid, t) ∈ N) : Listed N (enrol Q false C b sid t) := fun s x q => by
  have nm {b : Prep} {bad M} (h : Listed N b) : Listed N (b.name Q bad sid t M) := fun s x q => by
    simp only [Prep.name] at q
    split_ifs at q
    swap; · exact h _ _ q
    by_cases c : s = sid
    · subst c; cases (update_self ..).symm.trans q; exact o
    · exact h _ _ ((update_of_ne c ..).symm.trans q)
  exact nm (by exact h) s x q
theorem lite {Q β : Type} {R : Q → Type} {P : β → Prop} {c : Prop} {i : Decidable c} {p q : Prog Q R β} (h : Leaves P p) (h' : Leaves P q) :
    Leaves P (@ite _ c i p q) := by split; exacts [h, h']
theorem store_fine {N} (y) (z : Store Z C R) (o : good (F := face Q Z C R) w.Early (fun (v : ℕ × Entry) t => ∀ k, ((named v t).sid, taskOf v.2.key k t) ∈ N) y) (h : Listed N z.1.1) :
    Fine (oraOk w) any (fun r => True ∧ Listed N r.2.1.1) (onStore Q y z) := by
  rcases y with y | y
  swap; · exact ⟨o, fun _ _ => ⟨trivial, h⟩⟩
  refine inner_fine ?_
  rcases y with y | _ | ⟨v, e⟩
  · rcases y with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩
    · exact fun _ => ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
    · exact lite (fun _ => ⟨trivial, h⟩) ⟨trivial, h⟩
    all_goals exact ⟨trivial, h⟩
  · exact fun _ => ⟨trivial, h⟩
  · have o' := key_named v e.t ▸ o (Layout.coinOf e.told)
    exact lite (lite (fun _ => ⟨trivial, listed_enrol h o'⟩) ⟨trivial, h⟩) ⟨trivial, h⟩
theorem engine_fine (c y) {N} {P : EngineWire.Asking _ T.engine y × EngineWire.Whole T.engine → Prop} (h : Fine (good (F := face Q Z C R) w.Early fun (v : ℕ × Entry) t => ∀ k, ((named v t).sid, taskOf v.2.key k t) ∈ N) any P
    (EngineWire.Named.lines T.wider (rules n) L g.shared.1.1.1 y g.shared.1.1.2)) (hy : isBase Q T.engine y = false) (l : Listed N g.shared.1.2.1.1) :
    Fine (openOk w none) any (fun r => r = (none, g) ∨ ∃ a, r.1 = some (some a) ∧ r.2.log = g.log ∧ r.2.state = g.state ∧ P (a, r.2.shared.1.1.2) ∧
      Listed N r.2.shared.1.2.1.1) (answer (.ideal c (.inl (.engine y))) g) := by
  refine .ite (fun _ => Fine.map (Fine.map (opened_fine (.ite (fun b => ?_) fun _ => Fine.map ?_)))) fun _ => .inl rfl
  · rw [hy] at b; cases b
  · exact (Fine.serve (fun y z => store_fine y z) h l).mono fun r q => .inr ⟨_, rfl, rfl, rfl, q⟩
theorem At.more {N N'} (h : N ⊆ N') {a} (q : At N a) : At N' a := ⟨h q.1, q.2⟩
theorem Inv.next (I : Inv w g) {w' : Known T σ} {g' : Cfg Q T L n} (l : g'.log = g.log) (s : g'.state = g.state)
    (e : Noted w'.runs w'.nonces w'.moved g'.shared.1.1.2) (p : Listed w'.named g'.shared.1.2.1.1) (sub : w.named ⊆ w'.named)
    (sv : ∀ x ∈ w'.named, w'.Serves x) : Inv w' g' := by
  refine ⟨l ▸ I.bad, e, p, fun i => s ▸ ⟨⟨fun k => ?_, fun _ _ q => sub ((I.own i).1.loaded _ _ q)⟩, fun a o => ((I.own i).2 a o).imp_left (At.more sub)⟩, sv⟩
  have := (I.own i).1.runs k
  split at this <;> first | exact sub this | trivial
theorem other_fine (I : Inv w g) (c) (y : Want Q T.engine ⊕ T.suite.Prim)
    (hy : match y with | .inl (.engine (.inl (.start ..))) | .inl (.engine (.inl (.begin ..))) | .inl (.engine (.inl (.reply ..)))
                       | .inl (.engine (.inl (.pass ..))) => False | _ => True) :
    Fine (openOk w none) any (fun r => Inv w r.2) (answer (.ideal c y) g) := by
  have eng (y) (b) (h) : Fine (openOk w none) any (fun r => Inv w r.2) (answer (.ideal c (.inl (.engine y))) g) :=
    (engine_fine c y (EngineWire.Keyed.lines_other I.eng y h) b I.prep).mono fun r q =>
      q.elim (· ▸ I) fun ⟨_, _, l, s, e, p⟩ => I.next l s e p subset_rfl I.serves
  rcases y with (⟨sid, t, new⟩ | _ | _ | ((_ | _ | _ | _ | _ | _ | _) | _) | sid) | ⟨j, y⟩ | _ | _ <;> first | exact hy.elim | exact eng _ rfl trivial | skip
  all_goals refine .ite (fun b => Fine.map (Fine.map ?_)) fun _ => I
  · exact opened_fine ((fetch_fine _ _ sid t new _ I.prep).mono fun r h => I.next rfl rfl (h.2.1 ▸ I.eng) h.2.2 subset_rfl I.serves)
  · exact I
  · exact I
  · exact I
  · exact I.next rfl rfl I.eng (listed_join I.prep _ sid) subset_rfl I.serves
  · cases c <;> simp only [Suite.serve]
    · exact I
    · rw [if_pos (b _ rfl)]; exact I
  · refine Fine.map ?_
    unfold Suite.lookup; split; exacts [I.next rfl rfl I.eng I.prep subset_rfl I.serves, fun _ => I.next rfl rfl I.eng I.prep subset_rfl I.serves]
  · exact I.next rfl rfl I.eng I.prep subset_rfl I.serves
end MoulinBlock.Active.Keyed
