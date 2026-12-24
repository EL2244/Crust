import ExactSeeds.SlotBatch.Statement.WholeClaims
import ExactSeeds.SlotBatch.Proof.Joined.KeyCountsGuess
/-! The calls that the honest parties make on set-up and engine. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.WholeCounts
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open SeedEngine.Setup.Setting (Serves Top Wire Look Joint)
open KeyCounts (Marks)

theorem quiet_serve {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o 0) (p : Prog Q R α) (s : σ) : (p.serve h s).Calls o 0 :=
  (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun x s => hh x s) (Prog.Calls.none p 0) s).mono le_rfl
theorem quiet_fetch {Q L : Type} {R : Q → Type} {Y : L → Type} {o : Q → Bool} (ν : (l : L) → PMF (Y l)) (l T n) :
    (SeedEngine.Keyed.fetch (Q := Q) (R := R) ν l T).Calls o n := by
  unfold SeedEngine.Keyed.fetch
  split
  exacts [trivial, (Prog.Calls.sample _ _).map]

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H}
  {P : SeedEngine.Setup.Setting} {W : P.Wiring} {Q τ : Type} {R : Q → Type}

theorem quiet_onStore {o : Q → Bool} {kid : S.Kid} {stream : S.E.H → (l : Label kid) → Prog Q R (Y.Raw kid l)}
    (hs : ∀ j l, (stream j l).Calls o 0) (key x w) : (onStore Y H C kid stream key x w).Calls o 0 := by
  refine .map (quiet_serve ?_ _ _)
  rintro ((c | z) | ⟨i, u⟩) ⟨s, T, T'⟩
  · refine .map (quiet_serve ?_ _ _)
    rintro (z | ⟨j, P, u⟩) T
    exacts [quiet_fetch .., (hs ..).map]
  · exact (quiet_fetch ..).map
  · exact (hs ..).map
theorem quiet_streamed {o : Above Y W → Bool} (ho : ∀ j a x, o (.inr (.stream j a x)) = false) (kid : S.Kid) (j l) :
    (streamed Y W kid j l).Calls o 0 := (Prog.Calls.call_zero (ho ..) _).map

variable {up : (c : Above Y W) → Prog Q R c.Ans}
  {below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ)}
theorem calls_parties {o : Q → Bool} {w : S.E.Call → Bool} {u : Acts S P W → Bool} (U : Marks w fun c => u (.inr c))
    (he : ∀ c, (up (.inr (.run c))).Calls o (w c).toNat) (hl : ∀ c, (up (.inl c)).Calls o (u (.inl (.inl c))).toNat)
    (ha : ∀ i m, (up (.inr (.admit i m))).Calls o 0)
    (hb : ∀ kid key x s, (below kid key x s).Calls o (u (.inr (.inr (.under kid x)))).toNat) (x) (s) :
    (parties Y W up C below x s).Calls o (1 * (u x).toNat) := by
  rcases x with (c | ⟨i, m⟩) | c
  · exact ((hl c).mono (Nat.one_mul _).ge).map
  · exact ((ha ..).mono (Nat.zero_le _)).map
  · exact KeyCounts.calls_host (u := fun c => u (.inr c)) U he hb c s

/-- The forger with the parties, before the game reads the result. -/
abbrev served (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) (B : S.Attacker W) :=
  B.serve (parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid)) (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
theorem whole_eq (cap strong) (B : S.Attacker W) : whole Y W H C cap strong B =
    (fun r => Wins H C cap strong r.2.1 r.1.1 (r.2.2 r.1.1).1 r.1.2.1 r.1.2.2) <$> served Y H C B := rfl

theorem calls_whole {o : Above Y W → Bool} {w : S.E.Call → Bool} {u : Acts S P W → Bool} (U : Marks w fun c => u (.inr c))
    (he : ∀ c, o (.inr (.run c)) = w c) (hl : ∀ c, o (.inl c) → u (.inl (.inl c))) (ha : ∀ i m, o (.inr (.admit i m)) = false)
    (hs : ∀ j a x, o (.inr (.stream j a x)) = false) {B : S.Attacker W} {n : ℕ} (h : B.Calls u n) (cap strong) :
    (whole Y W H C cap strong B).Calls o n :=
  .map ((h.serve (calls_parties U (fun c => he c ▸ Prog.Calls.call _)
    (fun c => (Prog.Calls.call _).mono ((toNat_le (hl c)).trans (Nat.one_mul _).le)) (fun _ _ => Prog.Calls.call_zero (ha ..) _)
    fun _ _ _ _ => (quiet_onStore (quiet_streamed hs _) ..).mono (Nat.zero_le _)) _).mono (Nat.one_mul n).le)
theorem calls_top {w : S.E.Call → Bool} {u : S.Calls → Bool} (U : Marks w u) {B : S.Attacker W} {n : ℕ}
    (h : B.Calls (Acts.mark u) n) (cap strong) : (whole Y W H C cap strong B).Calls (Top.mark w) n :=
  calls_whole (u := Acts.mark u) U (fun _ => rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ _ => rfl) h cap strong

theorem few_parties {α : Type} {m : ℕ} (x) (s) (T)
    (k : Acts.Ans W x × S.Memory × S.Stores → Joint Y.keying P (Wire W) Wire.Ans α)
    (hk : ∀ r, Few Top.taken m (k r) (T ∪ (Acts.taken taken x r.1).toFinset)) :
    Few Top.taken m (parties Y W call C (fun kid => onStore Y H C kid (streamed Y W kid)) x s >>= k) T := by
  have less (r) : Few Top.taken m (k r) T := (hk r).mono subset_union_left le_rfl
  by_cases e : ∃ i y, x = .inr (.inr (.start i y))
  · obtain ⟨i, y, rfl⟩ := e
    rintro (_ | ⟨rid, macs⟩)
    · exact (less _).mono (by simp [Top.taken, Call.taken]) le_rfl
    · exact hk _
  · refine Few.bind (o := Top.mark KeyCounts.isStart) (fun c r h => ?_) ((calls_parties (w := KeyCounts.isStart)
      (u := fun c => decide (∃ i y, c = .inr (.inr (.start i y)))) ?_ (fun c => Prog.Calls.call _)
      (fun c => Prog.Calls.call_zero rfl _) (fun _ _ => Prog.Calls.call_zero rfl _)
      (fun _ _ _ _ => (quiet_onStore (quiet_streamed (fun _ _ _ => rfl) _) ..).mono (Nat.zero_le _)) x s).mono ?_) less
    · rcases c with c | c
      · exact absurd h (by simp [Top.taken])
      · cases c <;> first | exact KeyCounts.taken_start _ _ h | exact absurd h (by simp [Top.taken])
    · constructor <;> simp [KeyCounts.isStart]
    · rw [decide_eq_false e]; rfl

/-- **The game keeps to the counts that the theorem on set-up and engine asks for.** -/
theorem whole_counted {B : S.Attacker W} {m n q} (K : B.Keeps m n q) (cap strong) :
    SeedEngine.Setup.Setting.Counted (whole Y W H C cap strong B) m (m.steps + m.tests) := by
  refine ⟨⟨calls_top ?_ K.keyHashes .., calls_top ?_ K.keySteps .., calls_top ?_ K.keySalts ..,
    calls_top ?_ K.keyTests .., few_map (few_serve few_parties K.keyNames _)⟩, ?_⟩
  iterate 4 constructor <;> simp
  refine calls_top (u := fun c => (match c with | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false) ||
    match c with | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) ?_ ((K.keySteps.or K.keyTests).of_le ?_) ..
  · constructor <;> simp [Call.reads]
  · rintro (c | c) h
    exacts [h, h]
theorem whole_pairs {B : S.Attacker W} {m n q} (K : B.Keeps m n q) (cap strong) :
    (whole Y W H C cap strong B).Calls (Sum.elim Wire.isHash fun _ => false) q :=
  calls_whole (.none _) (fun _ => rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ _ => rfl) K.pairs cap strong
end ExactSeeds.SlotBatch.Joined.Proof.WholeCounts
