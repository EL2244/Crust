import ExactSeeds.SlotBatch.Witness.JoinMet
import ExactSeeds.SlotBatch.Proof.Joined.RunsCore
import ExactSeeds.SlotBatch.Proof.Joined.RunsCap
/-! # The coordinator sets the count of started names -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Common.Regularity Suite
open SlotRuns (Engine)
open Proof.Guess (leaves_map leaves_seq leaves_mono)
open Proof.Keys (Began)
open SeedEngine.Setting (Call Hash engine)

namespace Pads
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
variable (H : Bytes → Out) (C : Finset G.H) (f : (z : S.E.Hash) → Hash.Ans S.E z)
/-- The code of the real engine, on a fixed table `f` for its oracle. -/
def eng (c : S.E.Call) (s : S.E.Real) : Prog Empty (fun _ => Unit) (Call.Ans S.E c × S.E.Real) := (engine S.X c s).via fun z => pure (f z)
/-- The parties over it. -/
def both (x : S.Calls) (u : (S.Memory × S.Worlds) × S.E.Real) :
    Prog Empty (fun _ => Unit) (S.Answers x × (S.Memory × S.Worlds) × S.E.Real) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (host call C (apart H C) x u.1).serve (eng f) u.2
def salted (ν : S.E.H → S.E.Dg) (j : S.E.H) : S.Answer → S.E.H → S.E.Dg
  | .salt g => update ν j g
  | _ => ν
def draws : List G.H → S.Caller (S.E.H → S.E.Dg)
  | [] => pure (Classical.arbitrary _)
  | i :: l => call (R := S.Answers) (.inr (.draw i)) >>= fun a => (fun ν => salted ν (S.holder i) a) <$> draws l
def starts (x : S.E.Name) : List G.H → S.Caller Unit
  | [] => pure ()
  | i :: l => call (R := S.Answers) (.inr (.start i x)) >>= fun _ => starts x l
theorem drawStep (i : G.H) (m w) (s : S.E.Real) (hi : S.holder i ∉ S.E.corrupt) (k : s.known.isSome) :
    Leaves (fun r => ∃ g, r.1 = .salt g ∧ r.2.1.1.runs = m.runs ∧ r.2.1.1.keys = m.keys ∧ r.2.1.2 = w ∧
      r.2.2.salt = update s.salt (S.holder i) (some g) ∧ r.2.2.known = s.known) (both H C f (.inr (.draw i)) ((m, w), s)) := by
  have c : S.holder i ∉ S.E.corrupt ∧ s.known.isSome := ⟨hi, k⟩
  refine leaves_map ?_
  simp only [host, serve_map, serve_call]
  refine leaves_map ?_
  simp only [eng, engine, if_pos c]
  exact fun g => ⟨g, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem startStep (i : G.H) (x y) (hp : S.X.parse x = some y) (fits : ∀ j a t, y.Fits j (some (y.salt j)) () a t) (m w) (s : S.E.Real)
    (k : s.salt (S.holder i) = some (y.salt (S.holder i))) :
    Leaves (fun r => r.2.1.1.runs = update m.runs i (m.runs i ++ [(m.salts i, f (.name x), true)]) ∧ r.2.1.1.keys = m.keys ∧ r.2.1.2 = w ∧
      r.2.2.salt = update s.salt (S.holder i) none ∧ r.2.2.known = s.known) (both H C f (.inr (.start i x)) ((m, w), s)) := by
  refine leaves_map ?_
  simp only [host, serve_map, serve_call]
  refine leaves_map ?_
  simp only [eng, engine, hp, k, if_pos (fits _ _ _)]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem drawsAll (l : List G.H) (nd : l.Nodup) (hl : ∀ i ∈ l, S.holder i ∉ S.E.corrupt) (m w) (s : S.E.Real) (k : s.known.isSome) :
    Leaves (fun r => (∀ i ∈ l, r.2.2.salt (S.holder i) = some (r.1 (S.holder i))) ∧ (∀ i ∉ l, r.2.2.salt (S.holder i) = s.salt (S.holder i)) ∧
      r.2.1.1.runs = m.runs ∧ r.2.1.1.keys = m.keys ∧ r.2.1.2 = w ∧ r.2.2.known = s.known) ((draws l).serve (both H C f) ((m, w), s)) := by
  induction l generalizing m w s with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    simp only [draws, serve_seq, serve_call, serve_map]
    refine leaves_seq (leaves_mono (drawStep H C f i m w s (hl i (by simp)) k) ?_)
    rintro ⟨a, ⟨m', w'⟩, s'⟩ ⟨g, rfl, a₂, a₃, a₄, a₅, a₆⟩
    dsimp only at a₂ a₃ a₄ a₅ a₆
    refine leaves_map (leaves_mono (ih nd (fun j hj => hl j (by simp [hj])) m' w' s' (a₆ ▸ k)) ?_)
    rintro ⟨ν, ⟨m'', w''⟩, s''⟩ ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
    dsimp only at b₁ b₂ b₃ b₄ b₅ b₆
    refine ⟨fun j hj => ?_, fun j hj => ?_, b₃.trans a₂, b₄.trans a₃, b₅.trans a₄, b₆.trans a₆⟩
    · by_cases c : j = i
      · subst c; simp [salted, b₂ j ni, a₅]
      · have := b₁ j ((List.mem_cons.1 hj).resolve_left c)
        simp [salted, this, update_of_ne (S.holder.injective.ne c)]
    · have c : j ≠ i := fun c => hj (by simp [c])
      rw [b₂ j fun h => hj (by simp [h]), a₅, update_of_ne (S.holder.injective.ne c)]
theorem startsAll (x y) (hp : S.X.parse x = some y) (fits : ∀ j a t, y.Fits j (some (y.salt j)) () a t) (l : List G.H) (nd : l.Nodup)
    (m w) (s : S.E.Real) (k : ∀ i ∈ l, s.salt (S.holder i) = some (y.salt (S.holder i))) :
    Leaves (fun r => (∀ i ∈ l, Began r.2.1.1 i (f (.name x))) ∧ (∀ j g, Began m j g → Began r.2.1.1 j g) ∧
      r.2.1.1.keys = m.keys ∧ r.2.1.2 = w ∧ r.2.2.known = s.known) ((starts x l).serve (both H C f) ((m, w), s)) := by
  induction l generalizing m w s with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ _ => id, rfl, rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    simp only [starts, serve_seq, serve_call]
    refine leaves_seq (leaves_mono (startStep H C f i x y hp fits m w s (k i (by simp))) ?_)
    rintro ⟨a, ⟨m', w'⟩, s'⟩ ⟨a₂, a₃, a₄, a₅, a₆⟩
    dsimp only at a₂ a₃ a₄ a₅ a₆
    have keep (j g) (h : Began m j g) : Began m' j g := by
      obtain ⟨z, hz, e⟩ := h
      refine ⟨z, ?_, e⟩
      rw [a₂]
      by_cases c : j = i
      · subst c; simp [hz]
      · rwa [update_of_ne c]
    refine leaves_mono (ih nd m' w' s' fun j hj => ?_) ?_
    · rw [a₅, update_of_ne (S.holder.injective.ne fun c : j = i => ni (c ▸ hj))]; exact k j (by simp [hj])
    rintro ⟨u, ⟨m'', w''⟩, s''⟩ ⟨b₁, b₂, b₃, b₄, b₅⟩
    refine ⟨fun j hj => ?_, fun j g h => b₂ j g (keep j g h), b₃.trans a₃, b₄.trans a₄, b₅.trans a₆⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact b₂ _ _ ⟨(m.salts j, f (.name x), true), by rw [a₂]; simp, rfl⟩
    · exact b₁ j hj
/-- One draw and one start at each honest holder, and nothing else. -/
def pad (name : (S.E.H → S.E.Dg) → S.E.Name) (l : List G.H) : S.Caller S.E.Name :=
  draws l >>= fun ν => (fun _ => name ν) <$> starts (name ν) l
def pads (name : (S.E.H → S.E.Dg) → S.E.Name) (l : List G.H) : ℕ → S.Caller (List S.E.Name)
  | 0 => pure []
  | n + 1 => pad name l >>= fun x => (x :: ·) <$> pads name l n
theorem padOne {e k} (fit : S.Fits e C k) (name : (S.E.H → S.E.Dg) → S.E.Name)
    (hn : ∀ ν, ∃ y, S.X.parse (name ν) = some y ∧ y.salt = ν ∧ ∀ j a t, y.Fits j (some (y.salt j)) () a t)
    (m w) (s : S.E.Real) (kn : s.known.isSome) :
    Leaves (fun r => r.2.1.1.keys = m.keys ∧ r.2.1.2 = w ∧ r.2.2.known = s.known ∧ (∀ j g, Began m j g → Began r.2.1.1 j g) ∧
      ∀ i ∉ C, Began r.2.1.1 i (f (.name r.1))) ((pad name (Cᶜ).toList).serve (both H C f) ((m, w), s)) := by
  have hl : ∀ i ∈ (Cᶜ).toList, S.holder i ∉ S.E.corrupt := fun i hi => by
    rw [fit.sets.2.1]; simpa using hi
  simp only [pad, serve_seq, serve_map]
  refine leaves_seq (leaves_mono (drawsAll H C f _ (nodup_toList _) hl m w s kn) ?_)
  rintro ⟨ν, ⟨m', w'⟩, s'⟩ ⟨a₁, -, a₃, a₄, a₅, a₆⟩
  dsimp only at a₁ a₃ a₄ a₅ a₆
  obtain ⟨y, hp, rfl, fits⟩ := hn ν
  refine leaves_map (leaves_mono (startsAll H C f _ y hp fits _ (nodup_toList _) m' w' s' a₁) ?_)
  rintro ⟨u, ⟨m'', w''⟩, s''⟩ ⟨b₁, b₂, b₃, b₄, b₅⟩
  exact ⟨b₃.trans a₄, b₄.trans a₅, b₅.trans a₆, fun j g h => b₂ j g (by unfold Began at h ⊢; rwa [a₃]), fun j hj => b₁ j (by simpa using hj)⟩
/-- One such step makes two asks for each holder, and none is Join, a round, Verdict or a call under a key. -/
theorem pad_asks (name : (S.E.H → S.E.Dg) → S.E.Name) (l : List G.H) :
    (pad name l).Calls (fun | .inr (.draw _) | .inr (.start ..) => false | _ => true) 0 ∧ (pad name l).Calls (fun _ => true) (2 * l.length) := by
  have d0 : ∀ l, (draws (S := S) l).Calls (fun | .inr (.draw _) | .inr (.start ..) => false | _ => true) 0 := fun l => by
    induction l with
    | nil => trivial
    | cons i l ih => exact ⟨le_rfl, fun _ => ih.map⟩
  have s0 : ∀ x l, (starts (S := S) x l).Calls (fun | .inr (.draw _) | .inr (.start ..) => false | _ => true) 0 := fun x l => by
    induction l with
    | nil => trivial
    | cons i l ih => exact ⟨le_rfl, fun _ => ih⟩
  have d1 : ∀ l, (draws (S := S) l).Calls (fun _ => true) l.length := fun l => by
    induction l with
    | nil => trivial
    | cons i l ih => exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ => ih.map⟩
  have s1 : ∀ x l, (starts (S := S) x l).Calls (fun _ => true) l.length := fun x l => by
    induction l with
    | nil => trivial
    | cons i l ih => exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ => ih⟩
  exact ⟨(d0 l).bind (b := 0) fun _ => (s0 _ l).map, ((d1 l).bind fun _ => (s1 _ l).map).mono (by omega)⟩
/-- **Control: the cap bites, and the coordinator can go beyond it.** On the real code of parties and engine, after any state, `runs + 1` such
steps leave `Wins` as it was and lose the game with the cap, unless two of their names have one digest. -/
theorem pads_void {e k} (fit : S.Fits e C k) (name : (S.E.H → S.E.Dg) → S.E.Name)
    (hn : ∀ ν, ∃ y, S.X.parse (name ν) = some y ∧ y.salt = ν ∧ ∀ j a t, y.Fits j (some (y.salt j)) () a t)
    (runs : ℕ) (m w) (s : S.E.Real) (kn : s.known.isSome) :
    Leaves (fun r => r.2.1.2 = w ∧ (∀ cap strong kid st msg σ, Wins H C cap strong r.2.1.1 kid st msg σ ↔ Wins H C cap strong m kid st msg σ) ∧
      ((r.1.map fun x => f (.name x)).Nodup → ¬ r.2.1.1.joined C ≤ runs))
      ((pads name (Cᶜ).toList (runs + 1)).serve (both H C f) ((m, w), s)) := by
  have all (n) : ∀ (m w) (s : S.E.Real), s.known.isSome →
      Leaves (fun r => r.2.1.1.keys = m.keys ∧ r.2.1.2 = w ∧ (∀ j g, Began m j g → Began r.2.1.1 j g) ∧ r.1.length = n ∧
        ∀ x ∈ r.1, ∀ i ∉ C, Began r.2.1.1 i (f (.name x))) ((pads name (Cᶜ).toList n).serve (both H C f) ((m, w), s)) := by
    induction n with
    | zero => exact fun _ _ _ _ => ⟨rfl, rfl, fun _ _ => id, rfl, fun _ h => nomatch h⟩
    | succ n ih =>
      intro m w s kn
      simp only [pads, serve_seq, serve_map]
      refine leaves_seq (leaves_mono (padOne H C f fit name hn m w s kn) ?_)
      rintro ⟨x, ⟨m', w'⟩, s'⟩ ⟨a₁, a₂, a₃, a₄, a₅⟩
      dsimp only at a₁ a₂ a₃ a₄ a₅
      refine leaves_map (leaves_mono (ih m' w' s' (a₃ ▸ kn)) ?_)
      rintro ⟨l, ⟨m'', w''⟩, s''⟩ ⟨b₁, b₂, b₃, b₄, b₅⟩
      refine ⟨b₁.trans a₁, b₂.trans a₂, fun j g h => b₃ j g (a₄ j g h), congrArg (· + 1) b₄, fun y hy i hi => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [b₃ _ _ (a₅ i hi), b₅ y hy i hi]
  refine leaves_mono (all _ m w s kn) fun r ⟨a, b, _, c, d⟩ => ⟨b, fun _ _ _ _ _ _ => by unfold Wins; rw [a], fun nd le => ?_⟩
  have : (r.1.map fun x => (f (.name x) : S.E.Dg)).toFinset.card ≤ r.2.1.1.joined C :=
    card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, fun i hi => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg); exact d x hx i hi⟩
  rw [List.toFinset_card_of_nodup nd, List.length_map, c] at this
  omega
end Pads

/-- The suite among 25 holders meets the premise on names. -/
theorem names_fit (κ lever brief again e) : ∀ ν, ∃ y, (Witness.Join.suite κ lever brief again e).X.parse ν = some y ∧ y.salt = ν ∧
    ∀ j a t, y.Fits j (some (y.salt j)) () a t :=
  fun ν => ⟨_, rfl, rfl, fun j _ _ => ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, fun _ c => c.elim, fun _ c => c.elim⟩⟩
end ExactSeeds.SlotBatch.Joined.Witness
