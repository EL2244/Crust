import MoulinMajority.Adaptive.Proof.LightDefs
/-! # The light simulator: the steps after the commit point read no draws -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.LightSimulator (leaves_then leaves_any leaves_mono)
variable {G : Setup} {α β : Type}

/-- The program neither reads nor changes the draws, and keeps the numbers and parties of the records. -/
def Framed (p : Sims G α) : Prop := ∀ n : Notes G, (∀ C, p { n with coins := C } = (fun r => (r.1, { r.2 with coins := C })) <$> p n) ∧
  Leaves (fun r => r.2.coins = n.coins ∧ r.2.moved.map (fun y => (y.k, y.crew)) = n.moved.map fun y => (y.k, y.crew)) (p n)
theorem framed_pure (a : α) : Framed (pure a : Sims G α) := fun _ => ⟨fun _ => rfl, rfl, rfl⟩
theorem Framed.bind {p : Sims G α} {f : α → Sims G β} (h : Framed p) (h' : ∀ a, Framed (f a)) : Framed (p >>= f) := fun n => by
  refine ⟨fun C => ?_, leaves_then (fun r e => leaves_mono (fun y u => ⟨u.1.trans e.1, u.2.trans e.2⟩) (h' r.1 r.2).2) (h n).2⟩
  show p _ >>= (fun r => f r.1 r.2) = _ <$> (p n >>= fun r => f r.1 r.2)
  rw [(h n).1 C, bind_map_left, _root_.map_bind]
  exact bind_congr fun r => (h' r.1 r.2).1 C
theorem Framed.map {p : Sims G α} (f : α → β) (h : Framed p) : Framed (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => framed_pure _
theorem framed_lift (p : OverIdeal α) : Framed (fun n => (·, n) <$> p : Sims G α) := fun n =>
  ⟨fun C => by simp only [Functor.map_map], leaves_then (fun _ _ => by exact ⟨rfl, rfl⟩) (leaves_any p)⟩
theorem framed_ahead [Bad] (a : OnlineRun G) (x : Step) (s : State G) : Framed (Sim.ahead a x s) := fun n => by
  unfold Sim.ahead
  dsimp only
  split
  · next key _ _ =>
    cases e : n.moved[a.own.1]? with
    | none => exact ⟨fun _ => rfl, rfl, rfl⟩
    | some y =>
      have keep (v : OutputShares) : (n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v }).map (fun y => (y.k, y.crew)) =
          n.moved.map fun y => (y.k, y.crew) := by
        rw [List.map_set]
        refine List.ext_getElem? fun i => ?_
        rw [List.getElem?_set]
        split_ifs with p q
        · rw [← p, List.getElem?_map, e]; rfl
        · rw [← p]; exact (List.getElem?_eq_none (not_lt.1 q)).symm
        · rfl
      dsimp only
      refine ⟨fun C => ?_, ?_⟩
      · split_ifs <;> simp only [_root_.map_bind, map_pure]
      · split_ifs <;> exact leaves_then (fun _ _ => leaves_then (fun v _ => by exact ⟨rfl, keep v⟩) (leaves_any _)) (leaves_any _)
  · exact ⟨fun _ => rfl, rfl, rfl⟩
variable (D : Finset (Party G))
theorem framed_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, Framed (State.settle (Sim.hooksAt D) c p s) := by
  induction p with
  | done x => exact fun _ => framed_pure _
  | fail => exact fun _ => framed_pure _
  | send f k ih =>
    intro s
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact framed_pure _
    | some r => exact (@framed_ahead G (Bad.of D) r f.step s).bind fun _ => framed_pure _
  | ask x k ih =>
    intro s
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact framed_pure _
    | some r => exact (framed_lift _).bind fun y => ih y.1 y.2
variable [Bad]
theorem framed_enter (e : Entry G) (s : State G) : Framed (State.enter (Sim.hooksAt D) e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> simp only [State.enter]
  · exact ((framed_pure _).map _).bind fun _ => framed_settle D _ _ _
  · exact (framed_pure _).bind fun _ => framed_settle D _ _ _
  · exact (framed_pure _).bind fun _ => framed_settle D _ _ _
theorem framed_answer (x : OnlineMove G) (s : State G) : Framed (State.answer (Sim.hooksAt D) x s) := by
  cases x with
  | ora z => exact (framed_lift _).map _
  | look => exact framed_pure _
  | next i r p =>
    simp only [State.answer]
    split
    · split
      · next y _ => cases y; exacts [framed_pure _, framed_settle D _ _ _]
      · exact framed_pure _
    · exact framed_pure _
  | sign i ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs <;> first | exact framed_settle D _ _ _ | exact framed_pure _
      · exact framed_pure _
    · exact framed_pure _
omit [Bad] in
theorem framed_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : Framed (State.open (Sim.hooksAt D) c ts msg s) := by
  simp only [State.open]
  split
  · split
    · split_ifs
      exacts [(framed_settle D _ _ _).map _, framed_pure _]
    · exact framed_pure _
  · exact framed_pure _
end MoulinMajority.Adaptive.Light
