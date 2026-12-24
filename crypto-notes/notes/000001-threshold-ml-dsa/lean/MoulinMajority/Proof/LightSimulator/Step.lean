import MoulinMajority.Proof.LightSimulator.First
import MoulinMajority.Proof.TopCallsAnswer
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
open Quantum (Same)
variable {G : Setup} {α β : Type}

abbrev M (G : Setup) := StateT (State G) OverIdeal
def real (G : Setup) : Mode G (M G) := MoulinMajority.mode Sim.hooks Sim.firstCommit
def back (L : Tabs G) (r : (α × World G) × State G) : (α × World G) × State G := ((r.1.1, retab r.1.2 L), r.2)
def tail (μ : Mode G (M G)) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (w : World G) : M G (Response G × World G) :=
  let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  (·, w) <$> μ.enter ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party a.transcript.task.parties o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩
variable {μ : Mode G (M G)} {w : World G} {L : Tabs G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {s : Finset (Party G)}
theorem pass_some (e : a.transcript.sid = some I) : World.commit w μ a κ = if (w.committed.lookup I).isSome then tail μ a κ I w
    else μ.firstCommit w a κ >>= fun v => tail μ a κ I { w with committed := w.committed ++ [(I, v)] } := by
  unfold World.commit
  rw [e]
  dsimp only [Option.elim]
  split_ifs
  · rfl
  · exact bind_map_left ..
theorem tail_eq (m : a.party ∈ partiesOf a.transcript.task) (h : Fits w.tables L) (o : Outs a.transcript.task κ) (z) :
    (tail (real G) a κ I (retab w L)).run z = back L <$> (tail (mode s) a κ I w).run z := by
  have n := own_near h m
  unfold tail
  dsimp only
  rw [o _ _ _ n, pad_eq fun j hj => n.keys j (mem_union_left _ hj), StateT.run_map, StateT.run_map, Functor.map_map]
  rfl
variable (hG : G.Ok) (ht : a.transcript.task.Ok) (m : a.party ∈ partiesOf a.transcript.task) (h : Fits w.tables L) (sw : Seated w)
include hG ht m h sw
theorem pass_same (o : Outs a.transcript.task κ) (z) :
    Same ((World.commit (retab w L) (real G) a κ).run z) (back L <$> (World.commit w (mode s) a κ).run z) := by
  cases e : a.transcript.sid with
  | none => unfold World.commit; rw [e]; exact .refl _
  | some I =>
    rw [pass_some e, pass_some e, show (retab w L).committed = w.committed from rfl]
    split_ifs
    · exact .of_eq (tail_eq m h o z)
    · have u (μ : Mode G (M G)) (p : OverIdeal (Party G → OutputShares)) (f : (Party G → OutputShares) → M G (Response G × World G)) :
          (((fun s => (·, s) <$> p : M G _) >>= f : M G _).run z) = p >>= fun v => (f v).run z :=
        bind_map_left (fun x => (x, z)) p fun r => (f r.1).run r.2
      refine (Same.of_eq (u (real G) _ _)).trans (((first_same hG ht h sw o).bind fun v => .of_eq
        (tail_eq (s := s) (w := { w with committed := w.committed ++ [(I, v)] }) m h o z)).trans (.of_eq ?_))
      exact (_root_.map_bind ..).symm.trans (congrArg _ (u (real G) _ _).symm)
theorem settle_same (c : ℕ) {f : PreCommit G (PrepResult G)} (o : Local a.transcript.task f) (z) :
    Same ((World.settle (retab w L) (real G) c a f).run z) (back L <$> (World.settle w (mode s) c a f).run z) := by
  cases f with
  | send x k =>
    have := o.1 _ _ (own_near (w := { w with runs := w.runs.set c a }) h m)
    refine .of_eq ?_
    unfold World.settle
    dsimp only
    erw [this]
    rfl
  | done κ =>
    exact pass_same (a := { a with result := κ }) (w := { w with runs := w.runs.set c { a with result := κ } }) hG ht m h
      (fun b hb => (List.mem_or_eq_of_mem_set hb).elim (sw b) fun e => e ▸ m) o z
  | fail => exact .refl _
  | ask x k => exact x.elim
omit hG ht m h sw

def rest (μ : Mode G (M G)) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) (w : World G) :
    M G (Response G × World G) := do
  let n := a.transcript.past.length; let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩; let b : PrepRun G := { a with transcript := d, wait := none }
  let v ← if n = 1 ∧ a.party ∈ d.task.rounders ∧ d.task.attempts ≠ 0 then μ.dither w b else pure a.own.2
  let named (j : Party G) := if j ∈ G.corrupt ∨ d.task matches .keygen _ ∨ j ∈ d.task.receivers ∨ a.party ∈ d.task.receivers then p.named j else none
  w.settle μ c { b with own := (⟨if n = 0 then named else a.own.1.named, d.task.receives n a.own.1.received p.received, ∅⟩, v) } k
theorem reply_cases (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) :
    (∃ y l, (l = w.runs ∨ ∃ a, w.runs[c]? = some a ∧ l = w.runs.set c { a with wait := none }) ∧
      ∀ (μ : Mode G (M G)) L, answer Task.plan μ (.reply c r p) (retab w L) = pure (y, retab { w with runs := l } L)) ∨
    ∃ a k I, w.runs[c]? = some a ∧ (∃ k₀ ∈ a.wait, ∃ l, k = k₀ r l) ∧ (a.transcript.past.length = 0 → r.nonces a.party = .inl c) ∧
      Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I ∧
      ∀ (μ : Mode G (M G)) L, answer Task.plan μ (.reply c r p) (retab w L) = if (L.lookup I).isSome then rest μ c r p a k (retab w L)
        else μ.table (retab w L) >>= fun T => rest μ c r p a k (retab w ((I, T) :: L)) := by
  have e₁ (L) : (retab w L).runs = w.runs := rfl
  have e₂ (L) : (retab w L).tags = w.tags := rfl
  have e₃ (L) : (retab w L).KeysDiffer = w.KeysDiffer := rfl
  cases e : w.runs[c]? with
  | none => exact .inl ⟨.quiet, _, .inl rfl, fun μ L => by simp only [answer, e₁, e] <;> rfl⟩
  | some a =>
    cases e' : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with
    | none => exact .inl ⟨.quiet, _, .inl rfl, fun μ L => by simp only [answer, e₁, e₂, e₃, e, e'] <;> rfl⟩
    | some y =>
      by_cases q : a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
      · exact .inl ⟨.quiet, _, .inr ⟨a, rfl, rfl⟩, fun μ L => by simp only [answer, e₁, e₂, e₃, e, e', if_pos q]; rfl⟩
      cases y with
      | inl y => exact .inl ⟨y, _, .inr ⟨a, rfl, rfl⟩, fun μ L => by simp only [answer, e₁, e₂, e₃, e, e', if_neg q]; rfl⟩
      | inr k =>
        obtain ⟨I, u⟩ : ∃ I, Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I :=
          Option.isSome_iff_exists.1 (by simp [Transcript.sid])
        refine .inr ⟨a, k, I, rfl, take_gives_inr e', fun n => (not_not.1 fun x => q ⟨n, x⟩).1, u, fun μ L => ?_⟩
        simp only [answer, e₁, e₂, e₃, e, e', if_neg q, u]
        rw [show (retab w L).tables = L from rfl]
        split
        · rfl
        · exact bind_map_left ..
theorem rest_same (hG : G.Ok) (ht : a.transcript.task.Ok) (m : a.party ∈ partiesOf a.transcript.task) (h : Fits w.tables L) (sw : Seated w)
    (c r p) {k : PreCommit G (PrepResult G)} (o : Local a.transcript.task k) (z) :
    Same ((rest (real G) c r p a k (retab w L)).run z) (back L <$> (rest (mode s) c r p a k w).run z) := by
  unfold rest
  dsimp only
  split_ifs
  all_goals first
    | exact settle_same (by exact hG) (by exact ht) (by exact m) h sw c (by exact o) z
    | exact fun _ g t => congrArg (PMF.bind _) (funext fun v => settle_same (s := s) (by exact hG) (by exact ht) (by exact m) h sw c (by exact o) z _ g t)
end MoulinMajority.LightSimulator
