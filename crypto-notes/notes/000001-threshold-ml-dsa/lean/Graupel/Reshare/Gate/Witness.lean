import Graupel.Reshare.Gate.Statement
import Graupel.Witness.Resharing.Early
import Graupel.Witness.Resharing.Forks
/-! # Graupel across resharing: a new party goes ahead where tags are public or not tested

Three messages lead an honest new party through round 4 while no old signer has taken a step. They do so with a constant
hash and PRF and a toy KEM, so the claim bounds an event that can occur. There the bound is at least 1, so this example
tests no bound. They do so for each hash, PRF and KEM once the test of the tags is cut, so the claim rests on this test.
No party is corrupt. Graupel.Reshare.Control.ends shows that honest runs pass the test. -/
noncomputable section
namespace Graupel.Reshare.Gate
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly
open Graupel.Reshare.Control
/-- With no corrupt party, some adversary that sends three messages reaches the event for sure. -/
def Reached : Prop := ∀ E : Evaluator, ∃ (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F),
  (∀ x, Law.Calls (!Move.isOracle ·) (A x) 3) ∧ ahead F ∅ A = 1
section
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)
/-- An event of the variant with no test, read as an event of the scheme. -/
def plain : Event (cutting F false) → Event (scheme F) | .step i r x o n => .step i r x o n | .corrupt i => .corrupt i
/-- A coordinator that talks to party 0 of the new committee alone, and sends no tag on a dealing. -/
def rushing (S : Finset Party) (r : L.Place) : Threshold.Adversary (cutting F false) Unit := fun y => do
  let q := request F y.1.1 S r; let me := newNo 0
  let a ← toFirst F false r (.inl (asking y.1.1.pk q))
  let _ ← toFirst F false r (.inr (.inr (.greetings (fun k => if k = me then nonceIn a else if q.Old k ∨ q.New k then some 0 else none)
    fun k => if q.Keyed me k then some (kem.encaps (y.1.2 (r, 0)) 0).1 else none)))
  let _ ← toFirst F false r (.inr (.inr (.points (fun j => if j ∈ S ∧ ¬ me.party ∈ low (L.t r) then some 0 else none) fun _ => none)))
end
/-- With the test of the tags cut, this coordinator reaches the event for sure. -/
def Needed : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (S : Finset Party) (r : L.Place),
  0 < r → 0 < L.n r → L.t 0 ≤ #S → S.Nonempty → (∀ j ∈ S, j.val < L.n 0) → (unlimited F false).adv (.random Oracles.dist) ∅
    (fun _ g => pure (Once (F := F) ⟨g.log.pub, g.log.events.map (plain F)⟩)) (rushing F S r) = 1

variable {E : Evaluator} {g : (z : Oracles) → z.Ans}
def send (x : Given' line toy) : Player (prims E) Unit := (fun _ => ()) <$> call (Move.step (S := scheme (prims E)) (1, 0) 0 x)
def rush (table : Table) : Player (prims E) (Forgery (types line toy.EK)) := do
  let q := request (prims E) table {0} 1
  send (.inl (order (prims E) table {0} 1))
  send (.inr (.inr (.greetings (marked (In q) fun _ => 0) (marked (q.Keyed (newNo 0)) fun _ => 0))))
  send (.inr (.inr (.points (marked (fun j => j ∈ q.signers ∧ ¬ (newNo 0).party ∈ low 1) fun _ => 0)
    (marked (fun k => q.Old k ∧ k ≠ newNo 0) fun _ => 0))))
  pure ⟨⟨table.pk, committee 0⟩, [], ⟨[], 0, fun _ => false⟩⟩
theorem plays_send {w : Conf (prims E)} {x Q} (good : ¬ w.log.Corrupt (1, 0)) (short : (taken w.log).length < 2 ^ 30)
    (no : ∀ r, x ≠ .inl (.sign r)) (fresh : x.isLeft → ∀ t, ¬ w.log.Started (1, 0) 0 t) (h : Does g (w.state (1, 0)) x Q) :
    Plays g (send x) w fun r => ∃ o n, Q (o, r.2.state (1, 0)) ∧ r.2.log = w.log.add (.step (1, 0) 0 x o n) :=
  Sure.bind (answer_step ⟨good, allows_short short _ _ _ no, fresh⟩ h) fun _ ⟨o, a, _, b, _⟩ => ⟨o, _, a, b⟩
attribute [local irreducible] rings each whenever shares
theorem reached : Reached := fun E => by
  refine ⟨line, toy, prims E, fun y => rush y.1.1, fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨(by decide : 1 ≤ 1), fun _ => trivial⟩⟩⟩,
    chance_one _ fun g => ?_⟩
  rw [game_eq]
  refine sure_skip fun k => sure_skip fun κ => sure_rest fun a _ => ?_
  let q := request (prims E) κ.table {0} 1
  let c := cores (prims E) k.1 κ.table (shares κ a) (1, 0)
  have new : q.New (newNo 0) := new_iff.2 Nat.one_pos
  refine Plays.bind (plays_send (Q := fun z => ∃ u ρ, z.2 = (c.put 0 (.greeted ⟨q, newNo 0, u⟩ 0 0), ρ, k.1)) (by simp [Log.Corrupt, start])
    (by simp [taken, start]) nofun (fun _ _ ⟨_, _, m⟩ => by simp [start] at m) ?_) ?_
  · have act : action (CT := Key) c (.inl (order (prims E) κ.table {0} 1)) = some (.start q) := if_pos ⟨rfl, rfl⟩
    show Acts (prims E) g k.1 0 (c.step 0 _) _ _
    simp only [Core.step, act]
    rw [if_pos ⟨fun j m => mem_singleton.1 m ▸ Nat.one_pos, le_rfl, Nat.one_pos⟩, show c.role q = some (newNo 0) from
      (if_neg fun u => Fin.zero_ne_one u.1.symm).trans (if_pos ⟨rfl, Nat.one_pos, rfl⟩)]
    exact Acts.next (acts_greet q _) fun y ⟨u, e, _⟩ => ⟨u, y.2, congrArg (·.2, y.2, k.1) e⟩
  rintro ⟨_, w₁⟩ ⟨o₁, n₁, ⟨u, ρ, e₁⟩, l₁⟩
  dsimp only at e₁ l₁
  let o : Role line := ⟨q, newNo 0, u⟩
  refine Plays.bind (plays_send (Q := fun z => (∃ t, z.1 = .inr (.tags t)) ∧ ∃ ρ, z.2 = (c.put 0 (.joined o 0), ρ, k.1))
    (by simp [l₁, Log.Corrupt, Log.add, start]) ((List.length_filter_le ..).trans_lt (by simp [l₁, Log.add, start])) nofun nofun ?_) ?_
  · rw [e₁]
    refine Acts.next (p := advance _ 0 _) (P := fun y => (∃ t, y.1.1 = .tags t) ∧ y.1.2 = c.put 0 (.joined o 0)) ?_
      fun y ⟨⟨t, a⟩, b⟩ => ⟨⟨t, congrArg Sum.inr a⟩, y.2, congrArg (·, y.2, k.1) b⟩
    simp only [advance, Scene.put_run]
    rw [if_pos ⟨on_marked, marked_pos (.inr new), on_marked⟩]
    exact (gets_hash _).next (Acts.next (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ =>
      gets_tags.last ⟨⟨_, rfl⟩, Scene.put_put ..⟩)
  rintro ⟨_, w₂⟩ ⟨_, n₂, ⟨⟨t, rfl⟩, ρ, e₂⟩, l₂⟩
  dsimp only at e₂ l₂
  refine Plays.bind (plays_send (Q := fun z => ∃ b, z.1 = .inr (.bytes b))
    (by simp [l₂, l₁, Log.Corrupt, Log.add, start]) ((List.length_filter_le ..).trans_lt (by simp [l₂, l₁, Log.add, start])) nofun nofun ?_) ?_
  · rw [e₂]
    exact Acts.next (p := advance _ 0 _) (acts_add (F := prims E) (g := g) (ek := k.1) (i := 0) (ρ := ρ)
      (Scene.put_run c (.joined o 0)) new.1 on_marked) (by rintro _ rfl; exact ⟨_, rfl⟩)
  rintro ⟨_, w₃⟩ ⟨_, n₃, ⟨b, rfl⟩, l₃⟩
  dsimp only at l₃
  refine ⟨w₃.log.events, List.suffix_refl _, ?_⟩
  show Ahead w₃.log
  rw [l₃, l₂, l₁]
  refine ⟨(1, 0), 0, q, _, .bytes b, ⟨⟨o₁, n₁, .tail _ (.tail _ (.head _))⟩, _, t, n₂, .tail _ (.head _)⟩, ⟨_, n₃, .head _⟩, trivial, 0,
    mem_singleton_self _, by simp [Log.Corrupt, Log.add, start], ?_⟩
  rintro ⟨_, _, _, -, _, _, m⟩
  have none : (start (prims E) ∅ k κ a).log.events = [] := by simp [start]
  iterate 3
    rcases List.mem_cons.1 m with e | m
    · exact absurd (congrArg Prod.fst (Event.step.inj e).1) Fin.zero_ne_one
  exact nomatch none ▸ m
theorem plays_one {L : Line} {kem : Kem} {F : Prims E L kem.CT} {r : L.Place} {w : Config (cutting F false)} {x : Given' L kem} {Q}
    (good : ¬ w.log.Corrupt (r, 0)) (fresh : x.isLeft → ∀ t, ¬ w.log.Started (r, 0) 0 t)
    (spec : DoesC (F := F) g false (w.state (r, 0)) x Q) : PlaysC g (toFirst F false r x) w fun y =>
      ∃ o n, y.1 = some o ∧ Q (o, y.2.state (r, 0)) ∧ y.2.log = w.log.add (.step (r, 0) 0 x o n) := by
  refine Sure.bind (P := fun y => ∃ o n, Q (o, y.2.state (r, 0)) ∧ y.1.map (·.1) = some o ∧
    y.2.log = w.log.add (.step (r, 0) 0 x o n)) ?_ fun _ ⟨o, n, a, b, c⟩ => ⟨o, n, b, a, c⟩
  show Sure g ((unlimited F false).answer (.step (r, 0) 0 (x : Command (types L kem.EK) ⊕ (cutting F false).In)) w) _
  rw [Model.answer.eq_def]
  dsimp only
  rw [if_pos ⟨good, trivial, fresh⟩]
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
    y = ((o, notes (Core.table (w.state (r, 0)).1).pk o), s)) (by rintro (_ | e); exacts [rfl, e.elim])
    (Sure.via (g := g) (fun _ => sure_call.2 rfl) (sure_map.2 (Sure.mono spec fun y u => ⟨_, _, u, rfl⟩)))) ?_
  rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
  exact ⟨o, _, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl⟩
theorem needed : Needed := fun E L kem F S r pos some many ⟨j, mem⟩ inside => chance_one _ fun g => by
  rw [game_eqC]
  refine sure_skip fun k => sure_skip fun κ a _ => (sure_bind (p := Prog.serve _ _ _)).2 ?_
  let q := request F κ.table S r
  let c := cores (E := E) F k.1 κ.table (shares κ a) (r, 0)
  have new : q.New (newNo 0) := new_iff.2 some
  have act : action (CT := kem.CT) c (.inl (asking (kem := kem) κ.table.pk q)) = .some (.start q) := by
    have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
    simp only [action, asking, z]
    exact if_pos ⟨rfl, trivial⟩
  have role : c.role q = .some (newNo 0) :=
    (if_neg fun u => pos.ne' u.1).trans (if_pos ⟨rfl, some, by simp only [c, cores, if_neg pos.ne']; rfl⟩)
  refine PlaysC.bind (plays_one (by simp [Log.Corrupt, startC]) (fun _ _ ⟨_, _, m⟩ => by simp [startC] at m)
    (Does.cut (Q := fun z => ∃ u tid n caps ρ, ∃ own : Number → kem.CT × Key, z.1 = .inr (.greeting n caps) ∧
      z.2 = (c.put 0 (.greeted ⟨q, newNo 0, u⟩ tid n), ρ, k.1) ∧ ∀ j, q.Keyed (newNo 0) j → ρ.sent 0 j = .some (own j)) ?_
      (.inr nofun))) ?_
  · show Acts F g k.1 0 (c.step 0 (.inl (asking (kem := kem) κ.table.pk q))) (k.2 (r, 0)) _
    simp only [Core.step, act]
    rw [if_pos ⟨inside, many, pos⟩, role]
    exact Acts.next (acts_greet q (newNo 0)) fun y ⟨u, e, l⟩ =>
      ⟨u, _, _, _, y.2, _, congrArg Sum.inr (congrArg Prod.fst e), congrArg (·, y.2, k.1) (congrArg Prod.snd e), l.2⟩
  rintro ⟨_, w₁⟩ ⟨_, n₁, rfl, ⟨u, tid, n, caps, ρ, own, rfl, e₁, sent⟩, l₁⟩
  dsimp only at e₁ l₁
  let o : Role L := ⟨q, newNo 0, u⟩
  have full : On (In q) fun b => if b = newNo 0 then .some n else if q.Old b ∨ q.New b then .some (0 : Digest) else none := fun b => by
    dsimp only
    split_ifs with u v
    · exact ⟨fun _ => .inr (u ▸ new), fun _ => rfl⟩
    · exact ⟨fun _ => v, fun _ => rfl⟩
    · exact ⟨nofun, fun z => (v z).elim⟩
  refine PlaysC.bind (plays_one (by simp [l₁, Log.Corrupt, Log.add, startC]) nofun (Does.cut (Q := fun z =>
    (∃ t, z.1 = .inr (.tags t)) ∧ ∃ d ρ, z.2 = (c.put 0 (.joined o d), ρ, k.1)) ?_ (.inr nofun))) ?_
  · rw [e₁]
    exact Acts.next (p := advance _ 0 _) (acts_join (o := o) (Scene.put_run c (.greeted o tid n)) full (if_pos rfl) sent) fun y ⟨e, _⟩ =>
      ⟨⟨_, congrArg Sum.inr (congrArg Prod.fst e)⟩, _, y.2, congrArg (·, y.2, k.1) ((congrArg Prod.snd e).trans (Scene.put_put ..))⟩
  rintro ⟨_, w₂⟩ ⟨_, n₂, rfl, ⟨⟨t, rfl⟩, d, ρ, e₂⟩, l₂⟩
  dsimp only at e₂ l₂
  refine PlaysC.bind (plays_one (Q := fun z => ∃ b, z.1 = .inr (.bytes b)) (by simp [l₂, l₁, Log.Corrupt, Log.add, startC]) nofun ?_) ?_
  · rw [e₂]
    unfold DoesC
    simp only [trusting, Bool.false_eq_true, if_false, Scene.put_run, untested]
    rw [if_pos ⟨new.1, fun i => by
      show _ ↔ i ∈ S ∧ ¬ (newNo 0).party ∈ low (L.t r)
      dsimp only
      split_ifs with z <;> simp [z]⟩]
    exact Acts.next (P := fun y => ∃ b, y.1.1 = .bytes b)
      (Gets.next (gets_whenever fun _ => gets_point _ _ _) ((gets_draw ..).next ⟨_, rfl⟩)) fun _ ⟨b, e⟩ => ⟨b, congrArg Sum.inr e⟩
  rintro ⟨_, w₃⟩ ⟨_, n₃, rfl, ⟨b, rfl⟩, l₃⟩
  dsimp only at l₃
  refine ⟨_, List.suffix_refl _, ?_⟩
  dsimp only
  rw [l₃, l₂, l₁]
  refine ⟨(r, 0), 0, q, _, .bytes b, ⟨⟨_, n₁, .tail _ (.tail _ (.head _))⟩, _, t, n₂, .tail _ (.head _)⟩, ⟨_, n₃, .head _⟩, trivial, j,
    mem, by simp [Log.Corrupt, Log.add, startC, plain], ?_⟩
  rintro ⟨_, _, _, -, _, _, m⟩
  iterate 3
    rcases List.mem_cons.1 m with e | m
    · exact absurd (congrArg Prod.fst (Event.step.inj e).1) pos.ne
  simp [startC] at m
end Graupel.Reshare.Gate
