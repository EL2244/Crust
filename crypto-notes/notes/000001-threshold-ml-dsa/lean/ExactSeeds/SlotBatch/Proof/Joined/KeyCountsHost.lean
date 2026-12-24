import ExactSeeds.SlotBatch.Statement.KeyClaims
import ExactSeeds.SlotBatch.Proof.Joined.CountsPlay
/-! The calls that the honest parties of key generation make. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.KeyCounts
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet)
open SeedEngine.Setting (Call Few)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {C : Finset G.H} {Q τ : Type} {R : Q → Type}
  {engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)}
  {below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ)}

/-- The mark `w` on calls of the engine marks no call that stems from an ask or call without the mark `u`. -/
structure Marks (w : S.E.Call → Bool) (u : S.Calls → Bool) : Prop where
  hash : ∀ z, w (.hash z) → u (.inl z)
  fix : ∀ t, w (.fix t) = false
  draw : ∀ i j, w (.draw j) → u (.inr (.draw i))
  start : ∀ i j x y, w (.start j x y) → u (.inr (.start i x))
  join : ∀ i j b n y e, w (.join j n y e) → u (.inr (.join i b y))
  round : ∀ i j b n y e, w (.reply j n y e) → u (.inr (.round i b y))
  verdict : ∀ i j b n y, w (.verdict j n y) → u (.inr (.verdict i b y))
  result : ∀ j n, w (.result j n) = false
theorem Marks.none (u : S.Calls → Bool) : Marks (fun _ => false) u := by constructor <;> simp

theorem calls_host {o : Q → Bool} {w : S.E.Call → Bool} {u : S.Calls → Bool} (U : Marks w u)
    (he : ∀ c, (engine c).Calls o (w c).toNat)
    (hb : ∀ kid key x s, (below kid key x s).Calls o (u (.inr (.under kid x))).toNat) (x) (s) :
    (host engine C below x s).Calls o (1 * (u x).toNat) := by
  have zero {c : S.E.Call} {n} (h : w c = false) : (engine c).Calls o n := (he c).mono (by simp [h])
  obtain ⟨m, t⟩ := s
  rcases x with z | x
  · exact ((he _).mono (toNat_le (U.hash z))).map
  cases x <;> simp only [host]
  case fix => exact (zero (U.fix _)).map
  case draw i => exact ((he _).mono (toNat_le (U.draw i _))).map
  case start i x => exact ((he _).mono (toNat_le (U.start i _ _ _))).map
  case join i b y =>
    split
    exacts [((he _).mono (toNat_le (U.join i _ b _ _ _))).map, trivial]
  case round i b y =>
    split
    exacts [((he _).mono (toNat_le (U.round i _ b _ _ _))).map, trivial]
  case verdict i b y =>
    split
    · exact bind_quiet ((he _).mono (toNat_le (U.verdict i _ b _ _))) fun _ =>
        quiet_bind (zero (U.result _ _)) fun _ => by split <;> trivial
    · trivial
  case under kid x => exact .ite ((hb ..).mono (Nat.one_mul _).ge).map trivial

theorem quiet_apart {H : Bytes → Out} {o : Q → Bool} (kid : S.Kid) (key x w n) :
    (apart (Q := Q) (R := R) H C kid key x w).Calls o n := (Prog.Calls.sample _ _).map

/-- The start of a run of key generation. -/
def isStart : S.E.Call → Bool
  | .start .. => true
  | _ => false
theorem taken_start (c r) (h : (Call.taken (G := S.E) c r).isSome) : isStart c := by
  cases c <;> first | rfl | exact absurd h (by simp [Call.taken])

theorem few_host {α : Type} {m : ℕ} {below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ →
      Prog S.E.Call (Call.Ans S.E) (kid.J.Answers x × τ)} (hb : ∀ kid key x s, (below kid key x s).Calls isStart 0)
    (x) (s) (T) (k : S.Answers x × S.Memory × τ → Prog S.E.Call (Call.Ans S.E) α)
    (hk : ∀ r, Few Call.taken m (k r) (T ∪ (taken x r.1).toFinset)) : Few Call.taken m (host call C below x s >>= k) T := by
  have less (r) : Few Call.taken m (k r) T := (hk r).mono subset_union_left le_rfl
  by_cases e : ∃ i y, x = .inr (.start i y)
  · obtain ⟨i, y, rfl⟩ := e
    rintro (_ | ⟨rid, macs⟩)
    · exact (less _).mono (by simp [Call.taken]) le_rfl
    · exact hk _
  · refine Few.bind taken_start ((calls_host (w := isStart) (u := fun c => decide (∃ i y, c = .inr (.start i y))) ?_
      (fun c => Prog.Calls.call c) (fun kid key x s => (hb ..).mono (Nat.zero_le _)) x s).mono ?_) less
    · constructor <;> simp [isStart]
    · simp [e]

/-- The honest parties of key generation keep to the counts of the engine, over any worlds under keys that do not call it. -/
theorem serve_counts {α : Type} {below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ →
      Prog S.E.Call (Call.Ans S.E) (kid.J.Answers x × τ)} (hb : ∀ o kid key x s, (below kid key x s).Calls o 0)
    {B : S.Caller α} {m n} (K : Keeps B m n) (s) : m.Bound (B.serve (host call C below) s) := by
  have one {w : S.E.Call → Bool} {u : S.Calls → Bool} (U : Marks w u) {l} (h : B.Calls u l) :
      (B.serve (host call C below) s).Calls w l :=
    (h.serve (calls_host U (fun c => Prog.Calls.call c) fun kid key x s => (hb ..).mono (Nat.zero_le _)) s).mono (Nat.one_mul l).le
  refine ⟨one ?_ K.keyHashes, one ?_ K.keySteps, one ?_ K.keySalts, one ?_ K.keyTests, few_serve (few_host (hb _)) K.keyNames s⟩
  all_goals constructor <;> simp
theorem bound_map {E : SeedEngine.Setting} [E.Chosen] {α β : Type} {m : SeedEngine.Setting.Counts} {p : Prog E.Call (Call.Ans E) α}
    (g : α → β) (h : m.Bound p) : m.Bound (g <$> p) := ⟨h.1.map, h.2.1.map, h.2.2.1.map, h.2.2.2.1.map, few_map h.2.2.2.2⟩
/-- **The game keeps to the counts of the engine.** -/
theorem play_counts (H : Bytes → Out) (cap : ℕ) (strong : Bool) {B : S.Forger} {m n} (K : Keeps B m n) :
    m.Bound (play H C cap strong B) :=
  bound_map (fun r : (S.Kid × Bytes × Sig) × S.Memory × S.Worlds =>
    Wins H C cap strong r.2.1 r.1.1 ((r.2.2 r.1.1).elim (.start _) (·.1.1)) r.1.2.1 r.1.2.2)
    (serve_counts (fun _ kid key x s => quiet_apart kid key x s 0) K _)
end ExactSeeds.SlotBatch.Joined.Proof.KeyCounts
