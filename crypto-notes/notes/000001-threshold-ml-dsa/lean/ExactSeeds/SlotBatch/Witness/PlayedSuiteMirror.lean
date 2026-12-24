import ExactSeeds.SlotBatch.Statement.Keys
import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
import SeedEngine.Proof.Honest
/-! # An environment of the engine as a forger in the game with many keys

The forger keeps a copy of what the parties hold of their runs, and turns each call of the engine into an ask. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Keygen
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Run Live Sent put engine)
open SeedEngine.Proof.Honest (rh rh_eq orc)
open SeedEngine.Proof.Game (Tb)
open Proof.Guess (leaves_any leaves_pure leaves_map leaves_all leaves_seq leaves_mono)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H)
variable (S) in
/-- For each party the number of its salts and of its runs, and for each open run its place and whether it has passed Join. -/
structure Mirror where (salts runs : S.E.H → ℕ) (place : S.E.H → ℕ → Option (ℕ × Bool)) (name : S.E.H → ℕ → S.E.Dg)
/-- One ask. -/
abbrev say (y : S.Ask) : S.Caller y.Ans := call (R := S.Answers) (.inr y)
/-- The answer of a party that sends. -/
def Mirror.sent (μ : Mirror S) (j : S.E.H) (n b : ℕ) : S.Answer → S.E.Sent × Mirror S
  | .batch m => (m, { μ with place := put μ.place j n (some (b, true)) })
  | _ => (.stop, { μ with place := put μ.place j n none })
/-- Each call of the engine as an ask. -/
def mirror : (c : S.E.Call) → Mirror S → S.Caller (Call.Ans S.E c × Mirror S)
  | .hash z, μ => (·, μ) <$> call (R := S.Answers) (.inl z)
  | .fix t, μ => (fun _ => ((), μ)) <$> say (.fix t)
  | .draw j, μ => (fun
      | .salt g => (some g, { μ with salts := update μ.salts j (μ.salts j + 1) })
      | _ => (none, μ)) <$> say (.draw (S.holder.symm j))
  | .start j x _, μ => (fun
      | .named rid macs => (some (rid, macs), ⟨μ.salts, update μ.runs j (μ.runs j + 1), put μ.place j (μ.salts j) (some (μ.runs j, false)),
          put μ.name j (μ.salts j) rid⟩)
      | _ => (none, μ)) <$> say (.start (S.holder.symm j) x)
  | .join j n y _, μ => match μ.place j n with
    | some (b, false) => μ.sent j n b <$> say (.join (S.holder.symm j) b y)
    | _ => pure (.stop, μ)
  | .reply j n e _, μ => match μ.place j n with
    | some (b, true) => μ.sent j n b <$> say (.round (S.holder.symm j) b e)
    | _ => pure (.stop, μ)
  | .verdict j n y, μ => match μ.place j n with
    | some (b, true) => (fun _ => ((), { μ with place := put μ.place j n none })) <$> say (.verdict (S.holder.symm j) b y)
    | _ => pure ((), μ)
  | .store .., μ | .aside .., μ => pure ((), μ)
  | .result .., μ | .peek .., μ => pure (none, μ)
/-- The calls that have no ask. -/
def apartFrom : S.E.Call → Bool
  | .store .. | .aside .. | .result .. | .peek .. => true
  | _ => false
/-- The parties over the engine. -/
def parties : (c : S.Calls) → (S.Memory × S.Worlds) × S.E.Real × Tb S.E → PMF (S.Answers c × (S.Memory × S.Worlds) × S.E.Real × Tb S.E) :=
  under (rh S.X) (host call C (apart H C))

/-- What the copy and the memory hold of one run of the engine. -/
def Tracks (μ : Mirror S) (m : S.Memory) (j : S.E.H) (n : ℕ) : S.E.Run → Prop
  | .joining L => ∃ b, μ.place j n = some (b, false) ∧ (m.runs (S.holder.symm j))[b]? = some (n, μ.name j n, true)
  | .live L => ∃ b, μ.place j n = some (b, true) ∧ (m.runs (S.holder.symm j))[b]? = some (n, μ.name j n, true)
  | .passed _ o => μ.place j n = none ∧
      m.keys (S.holder.symm j) (μ.name j n, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0) ≠ none
  | _ => μ.place j n = none
structure Sync (μ : Mirror S) (m : S.Memory) (s : S.E.Real) : Prop where
  salts : ∀ j, μ.salts j = s.count j ∧ m.salts (S.holder.symm j) = s.count j
  runs : ∀ j, μ.runs j = (m.runs (S.holder.symm j)).length
  tracks : ∀ j n, Tracks μ m j n (s.runs j n)

variable {H C} {μ μ' : Mirror S} {m m' : S.Memory} {w : S.Worlds} {s : S.E.Real} {T : Tb S.E}
theorem put_same {β : Type} (f : S.E.H → ℕ → β) (j n b) : put f j n b j n = b := by simp [put]
theorem put_other {β : Type} (f : S.E.H → ℕ → β) {j n j' n'} (b) (h : ¬ (j' = j ∧ n' = n)) : put f j n b j' n' = f j' n' := by
  by_cases e : j' = j
  · subst e; simp only [put, update_self]; exact update_of_ne (fun c => h ⟨rfl, c⟩) ..
  · simp [put, update_of_ne e]
/-- A change at one run keeps the others, if their places in the memory stay. -/
theorem Sync.step (h : Sync μ m s) {s' : S.E.Real} {j n r} (count : s'.count = s.count) (runs : s'.runs = put s.runs j n r)
    (salts : μ'.salts = μ.salts ∧ m'.salts = m.salts) (len : ∀ j, μ'.runs j = (m'.runs (S.holder.symm j)).length)
    (here : Tracks μ' m' j n r) (place : ∀ j' n', ¬ (j' = j ∧ n' = n) → μ'.place j' n' = μ.place j' n' ∧ μ'.name j' n' = μ.name j' n')
    (kept : ∀ j' (b : ℕ) y, (m.runs (S.holder.symm j'))[b]? = some y → ¬ (j' = j ∧ y.1 = n) → (m'.runs (S.holder.symm j'))[b]? = some y)
    (keys : ∀ i kid, m.keys i kid ≠ none → m'.keys i kid ≠ none) : Sync μ' m' s' := by
  refine ⟨fun l => by rw [salts.1, salts.2, count]; exact h.salts l, len, fun j' n' => ?_⟩
  rw [runs]
  by_cases e : j' = j ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := e
    rwa [put_same]
  · have := h.tracks j' n'
    rw [put_other _ _ e]
    cases c : s.runs j' n' <;> simp only [c, Tracks, (place j' n' e).1, (place j' n' e).2] at this ⊢
    exacts [this, this.imp fun b k => ⟨k.1, kept _ _ _ k.2 e⟩, this.imp fun b k => ⟨k.1, kept _ _ _ k.2 e⟩, this,
      ⟨this.1, keys _ _ this.2⟩]
theorem sends_on (L : S.E.Live) (t j y) : Leaves (fun o => o.1 ≠ .stop) (L.send S.X t j y) := by
  unfold Live.send
  dsimp only
  split
  · split <;> exact leaves_any fun _ => leaves_pure nofun
  · exact leaves_pure nofun
/-- An ask that makes one call of the engine. -/
theorem mem_say {y : S.Ask} {c : S.E.Call} {f} (e : host call C (apart H C) (.inr y) (m, w) = f <$> call c) {r}
    (hr : r ∈ (rh S.X c (s, T)).support) : ((f r.1).1, (f r.1).2, r.2) ∈ (lawWith (parties H C) (say y) ((m, w), s, T)).support := by
  rw [lawWith_call, parties, under, e, PMF.mem_support_map_iff]
  exact ⟨(f r.1, r.2), mem_lawWith_map.2 ⟨r, by rwa [lawWith_call], rfl⟩, rfl⟩
theorem shut_kept {i : G.H} {b n : ℕ} {rid} (e : (m.runs i)[b]? = some (n, rid, true)) {i' : G.H} {b' : ℕ} {y}
    (h : (m.runs i')[b']? = some y) (ne : ¬ (i' = i ∧ y.1 = n)) :
    (update m.runs i ((m.runs i).modify b fun y => (y.1, y.2.1, false)) i')[b']? = some y := by
  by_cases c : i' = i
  · subst c
    rw [update_self, List.getElem?_modify_ne _ _ fun c => ne ⟨rfl, by rw [← c, e] at h; cases h; rfl⟩, h]
  · rwa [update_of_ne c]
theorem shut_length (h : Sync μ m s) (i : G.H) (b : ℕ) (j) :
    μ.runs j = (update m.runs i ((m.runs i).modify b fun y => (y.1, y.2.1, false)) (S.holder.symm j)).length := by
  rw [h.runs j]
  by_cases c : S.holder.symm j = i
  · rw [c, update_self, List.length_modify]
  · rw [update_of_ne c]
variable (m w) in
/-- The answer and the memory after a party has sent or stopped. -/
def after (i : G.H) (b : ℕ) : S.E.Sent → S.Answer × S.Memory × S.Worlds
  | .stop => (.stopped, { m with runs := update m.runs i ((m.runs i).modify b fun y => (y.1, y.2.1, false)) }, w)
  | y => (.batch y, m, w)
/-- A party that sends on an open run. -/
theorem Sync.sent (h : Sync μ m s) {j n b} (e : (m.runs (S.holder.symm j))[b]? = some (n, μ.name j n, true)) {a : S.E.Sent}
    {s' : S.E.Real} (count : s'.count = s.count)
    (runs : (a = .stop ∧ s'.runs = put s.runs j n .stopped) ∨ (a ≠ .stop ∧ ∃ L, s'.runs = put s.runs j n (.live L))) :
    let u := after m w (S.holder.symm j) b a
    (μ.sent j n b u.1).1 = a ∧ u.2.2 = w ∧ Sync (μ.sent j n b u.1).2 u.2.1 s' := by
  obtain ⟨rfl, runs⟩ | ⟨ne, L, runs⟩ := runs
  · exact ⟨rfl, rfl, h.step count runs ⟨rfl, rfl⟩ (shut_length h _ _) (put_same ..) (fun _ _ c => ⟨put_other _ _ c, rfl⟩)
      (fun _ _ _ k c => shut_kept e k fun d => c ⟨S.holder.symm.injective d.1, d.2⟩) fun _ _ => id⟩
  · cases a <;> first | exact absurd rfl ne | exact ⟨rfl, rfl, h.step count runs ⟨rfl, rfl⟩ h.runs ⟨b, put_same .., e⟩
      (fun _ _ c => ⟨put_other _ _ c, rfl⟩) (fun _ _ _ k _ => k) fun _ _ => id⟩
end ExactSeeds.SlotBatch.Joined.Witness.Keygen
