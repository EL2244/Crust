import ExactSeeds.SlotSpecified.Proof.CountWholeStore
/-! # The forger with the parties keeps to the counts of set-up and engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet)
open SeedEngine.Setting (Call Has Few)
open SeedEngine.Specified (Top Joint)
open SeedEngine.Specified.Streaming (Act.mark Act.reads Act.hashes)
open SeedEngine.Keyed.Proof (calls_serve_inv calls_serve_zero)
open Joined.Proof (toNat_le few_map few_serve)
open Joined.Proof.WholeCounts (Brief isAct isStep)
open Joined.Proof.Label (leaves_map leaves_seq leaves_all leaves_mono)

namespace CountWhole
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {H : Bytes → Out} {C : Finset G.H} {Q τ : Type} {R : Q → Type}

/-- The call of set-up or engine that a call of the forger leads to, beside the read of a result. -/
inductive Leads : Act Z P B → Above Z P B → Prop
  | setup (c) : Leads (.setup c) (.inl c)
  | admit (i m j) : Leads (.admit i m) (.inr (.admit j m))
  | hash (z) : Leads (.hash z) (.inr (.hash z))
  | draw (i z j) : Leads (.draw i z) (.inr (.draw j z))
  | start (i x j) : Leads (.start i x) (.inr (.run (.start j x ())))
  | join (i n y j k e) : Leads (.join i n y) (.inr (.run (.join j k y e)))
  | round (i n y j k e) : Leads (.round i n y) (.inr (.run (.reply j k y e)))
  | verdict (i n y j k) : Leads (.verdict i n y) (.inr (.run (.verdict j k y)))
  | clock (i n u j k) : Leads (.clock i n u) (.inr (.clock j k u))

section Parties
variable {up : (c : Above Z P B) → Prog Q R (c.Ans RB)}
  {below : (kid : S.Kid) → (G.H → G.Wires) → (x : Under Z (mat kid)) → τ → Prog Q R (x.Ans × τ)}
theorem parties_calls {o : Q → Bool} {n : ℕ} (c : Act Z P B) (s : S.Memory × τ)
    (res : ∀ j k, (up (.inr (.run (.result j k)))).Calls o 0) (main : ∀ y, Leads c y → (up y).Calls o n)
    (hb : ∀ kid x key, c = .under kid x → (below kid key x s.2).Calls o n) : (parties up C below c s).Calls o n := by
  obtain ⟨m, t⟩ := s
  cases c <;> simp only [parties, host]
  case setup => exact (main _ (.setup _)).map
  case admit => exact (main _ (.admit ..)).map
  case hash => exact (main _ (.hash _)).map
  case draw => exact (main _ (.draw ..)).map
  case start => exact (main _ (.start ..)).map
  case join => split; exacts [(main _ (.join ..)).map, trivial]
  case round => split; exacts [(main _ (.round ..)).map, trivial]
  case verdict =>
    split
    exacts [bind_quiet (main _ (.verdict ..)) fun _ => quiet_bind (res ..) fun _ => by split <;> trivial, trivial]
  case clock i k u =>
    refine .map ?_
    cases (m.runs i)[k]?
    exacts [trivial, main _ (.clock ..)]
  case under kid x => exact .ite (hb _ _ _ rfl).map trivial
theorem parties_leaves {I : τ → Prop} (hb : ∀ kid key x t, I t → Leaves (fun r => I r.2) (below kid key x t)) (c : Act Z P B)
    {s : S.Memory × τ} (i : I s.2) : Leaves (fun r => I r.2.2) (parties up C below c s) := by
  obtain ⟨m, t⟩ := s
  cases c <;> simp only [parties, host]
  case under kid x =>
    split
    exacts [leaves_map.2 (hb _ _ _ _ i), i]
  case verdict =>
    split
    exacts [leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun o => by cases o <;> exact i) _)) _), i]
  case join => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> exact i) _), i]
  case round => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> exact i) _), i]
  case draw => exact leaves_map.2 (leaves_all (fun o => by cases o <;> exact i) _)
  case start => exact leaves_map.2 (leaves_all (fun o => by rcases o with _ | ⟨_, _⟩ <;> exact i) _)
  all_goals exact leaves_map.2 (leaves_all (fun _ => i) _)
end Parties

variable (Z P RB H C) in
/-- A call under a key, on the stores of all keys. -/
abbrev lodging (kid : S.Kid) (key : G.H → G.Wires) (x : Under Z (mat kid)) (w : (kid : S.Kid) → Store Z kid) :
    Joint Z.top P B RB (x.Ans × ((kid : S.Kid) → Store Z kid)) :=
  (fun y => (y.1, update w kid y.2)) <$> onStore Z H C kid (streamed kid) key x (w kid)
variable (H C) in
/-- The forger with the parties, before the game reads the result. -/
abbrev served (A : Attacker Z P RB) := A.serve (parties call C (lodging Z P RB H C)) (⟨0, fun _ => [], fun _ _ => none⟩, Store.start Z)
theorem whole_eq (cap strong) (A : Attacker Z P RB) : whole H C cap strong A =
    (fun r => Wins H C cap strong r.2.1 r.1.1 (r.2.2 r.1.1).1.1 r.1.2.1 r.1.2.2) <$> served H C A := rfl

theorem step_calls' {o : Above Z P B → Bool} {u : Act Z P B → Bool} (res : ∀ j k, o (.inr (.run (.result j k))) = false)
    (hs : ∀ j a x, o (.inr (.stream j a x)) = false) (main : ∀ c y, Leads c y → o y → u c) (c s) :
    (parties call C (lodging Z P RB H C) c s).Calls o (1 * (u c).toNat) :=
  parties_calls c s (fun _ _ => Prog.Calls.call_zero (res ..) _) (fun y l => (Prog.Calls.call _).mono (toNat_le (main c y l)))
    fun _ _ _ _ => ((onStore_quiet (fun _ _ => (Prog.Calls.call_zero (hs ..) _).map) ..).mono (Nat.zero_le _)).map
theorem whole_calls {o : Above Z P B → Bool} {u : Act Z P B → Bool} (res : ∀ j k, o (.inr (.run (.result j k))) = false)
    (hs : ∀ j a x, o (.inr (.stream j a x)) = false) (main : ∀ c y, Leads c y → o y → u c) {A : Attacker Z P RB} {n : ℕ}
    (h : A.Calls u n) (cap strong) : (whole H C cap strong A).Calls o n :=
  .map ((h.serve (step_calls' res hs main) _).mono (Nat.one_mul n).le)

theorem parties_few {α : Type} {m : ℕ} (c : Act Z P B) (s T)
    (k : c.Ans RB × S.Memory × ((kid : S.Kid) → Store Z kid) → Joint Z.top P B RB α)
    (hk : ∀ r, Few Top.taken m (k r) (T ∪ (Act.taken c r.1).toFinset)) :
    Few Top.taken m (parties call C (lodging Z P RB H C) c s >>= k) T := by
  have less (r) : Few Top.taken m (k r) T := (hk r).mono subset_union_left le_rfl
  by_cases e : ∃ i y, c = .start i y
  · obtain ⟨i, y, rfl⟩ := e
    rintro (_ | ⟨rid, macs⟩)
    · exact (less _).mono (by simp [Top.taken, Call.taken]) le_rfl
    · exact hk _
  · refine Few.bind (o := Top.mark (Act.mark Joined.Proof.KeyCounts.isStart)) (fun c r h => ?_)
      ((step_calls' (u := fun c => decide (∃ i y, c = .start i y)) (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ c s).mono ?_) less
    · rcases c with c | c
      · exact absurd h (by simp [Top.taken])
      · cases c <;> first | exact Joined.Proof.KeyCounts.taken_start _ _ h | exact absurd h (by simp [Top.taken])
    · intro c y l h
      cases l <;> first | exact decide_eq_true ⟨_, _, rfl⟩ | cases h
    · rw [decide_eq_false e]; rfl

theorem lodging_brief (kid key x) (w : (kid : S.Kid) → Store Z kid) (b : ∀ kid, Brief (w kid).1.1) :
    Leaves (fun r => ∀ kid, Brief (r.2 kid).1.1) (lodging Z P RB H C kid key x w) := by
  refine leaves_map.2 (leaves_mono (onStore_brief key x (b kid)) fun r h k => ?_)
  by_cases e : k = kid
  · subst e; simpa using h
  · simpa [update_of_ne e] using b k
/-- A class of calls under keys. -/
def atKeys (o : {A : Mat} → Under Z A → Bool) : Act Z P B → Bool
  | .under _ x => o x
  | _ => false
/-- The steps of key generation that read, and all calls for time. -/
def reads₀ : Act Z P B → Bool
  | .start .. | .join .. | .round .. | .verdict .. => true
  | _ => false
def clocks : Act Z P B → Bool
  | .clock .. | .under _ (.clock ..) => true
  | _ => false
theorem whole_reads {A : Attacker Z P RB} {m n t β} (K : Keeps A m n t) (hβ : ∀ M, (S.J M).stepReads ≤ β) (cap strong) :
    (whole H C cap strong A).Calls (Top.mark Act.reads) (allReads G m n t β) := by
  let γ := 2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family)
  have := calls_serve_inv (o' := Top.mark Act.reads) (univ : Finset (Fin 4))
    ![reads₀, clocks, atKeys (onAsk isStep), atKeys (onAsk isAct)] ![1, 1, β, γ]
    (I := fun s : S.Memory × ((kid : S.Kid) → Store Z kid) => ∀ kid, Brief (s.2 kid).1.1)
    (h := parties call C (lodging Z P RB H C)) ?_ (fun c s b => parties_leaves (lodging_brief (H := H) (C := C)) c b) (p := A)
    (m := ![m.steps + m.tests, t, n.batch.steps + n.batch.tests, n.steps + n.approvals]) ?_
    (s := (⟨0, fun _ => [], fun _ _ => none⟩, Store.start Z)) fun _ _ _ _ h => nomatch h
  · exact .map (this.mono (by simp [Fin.sum_univ_four, Counts.streams, allReads, γ, add_assoc]))
  · intro c s b
    refine parties_calls c s (fun _ _ => Prog.Calls.call_zero rfl _) (fun y l => (Prog.Calls.call _).mono ?_) ?_
    · cases l <;> simp [Fin.sum_univ_four, Top.mark, Act.reads, Call.reads, reads₀, clocks, atKeys]
    · rintro kid x key rfl
      refine ((onStore_reads (hβ _) (fun _ _ => (Prog.Calls.call_one _).map) key x (b kid)).mono ?_).map
      have e : clocks (P := P) (B := B) (.under kid x) = isClock x := by cases x <;> rfl
      simp only [Fin.sum_univ_four, Matrix.cons_val, e, atKeys, γ]
      omega
  · intro i _
    fin_cases i
    · refine (K.keySteps.or K.keyTests).of_le fun c h => ?_
      cases c <;> first | rfl | cases h
    · refine K.clocks.of_le fun c h => ?_
      cases c <;> try first | rfl | cases h
      rename_i x
      cases x <;> first | rfl | cases h
    · refine (K.batchSteps.or K.batchTests).of_le fun c h => ?_
      cases c <;> try cases h
      rename_i x
      cases x <;> try cases h
      rename_i x
      cases x <;> first | rfl | cases h
    · refine (K.steps.or K.approvals).of_le fun c h => ?_
      cases c <;> try cases h
      rename_i x
      cases x <;> try cases h
      rename_i x
      cases x <;> first | rfl | cases h

theorem has_lift {A : Mat} (covers : ∀ B, B ∈ (S.J A).E.family ↔ B.map ((S.J A).holder.symm.trans S.holder).toEmbedding ∈ S.E.family)
    {j : (S.J A).E.H} {a : (S.J A).E.KeyName} (h : Has j a) : Has (G := S.E) (S.holder ((S.J A).holder.symm j)) (Z.lift A a) := by
  rcases a with U | a | B
  · exact fun k => h ((mem_map' _).1 k)
  · exact ⟨Sym2.mem_map.2 ⟨j, h.1, rfl⟩, fun d => h.2 ((Sym2.isDiag_map (Embedding.injective _)).1 d)⟩
  · exact ⟨mem_map_of_mem _ h.1, (covers B).1 h.2⟩
/-- A read under a key that the reader lacks. -/
def strange : Above Z P B → Bool
  | .inr (.stream j a _) => ¬ Has j a
  | _ => false
end CountWhole
open CountWhole

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {H : Bytes → Out} {C : Finset G.H} {A : Attacker Z P RB}

/-- **The game keeps to the counts that the claims on set-up and engine ask for.** -/
theorem wholeCounted {m n t} (K : Keeps A m n t) (cap strong β) (hβ : ∀ M, (S.J M).stepReads ≤ β) :
    SeedEngine.Specified.Counted (whole H C cap strong A) (raw m) m.hashes (allReads G m n t β) := by
  refine ⟨⟨whole_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ (Prog.Calls.none A 0) ..,
    whole_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ K.keySteps .., whole_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ K.keySalts ..,
    whole_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ K.keyTests .., few_map (few_serve parties_few K.keyNames _)⟩,
    whole_calls (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ K.keyHashes .., whole_reads K hβ ..⟩
  all_goals
    intro c y l h
    cases l <;> first | rfl | cases h

/-- **Each read names a key that the reader has.** -/
theorem ownReads (cap strong) {expandA z} (f : Z.Fits expandA C z) :
    (whole H C cap strong A).Calls (fun | .inr (.stream j a _) => ¬ Has j a | _ => false) 0 := by
  suffices (whole H C cap strong A).Calls strange 0 from this.of_le fun c h => by
    rcases c with c | c
    · cases h
    · cases c <;> exact h
  refine .map (calls_serve_zero (I := fun s : S.Memory × ((kid : S.Kid) → Store Z kid) => ∀ kid, Brief (s.2 kid).1.1)
    (fun c s b => ?_) (fun c s b => parties_leaves (lodging_brief (H := H) (C := C)) c b) A fun _ _ _ _ h => nomatch h)
  refine parties_calls c s (fun _ _ => Prog.Calls.call_zero rfl _) (fun y l => Prog.Calls.call_zero (by cases l <;> rfl) _)
    fun kid x key _ => (onStore_own (has_keyAt fun B hB => (f.covers _ _).2 (by
      rw [map_map]
      exact (congrArg (B.map · ∈ S.E.family) (Embedding.ext fun _ => by simp)).mpr ((f.family B).1 hB))) (fun j l => ((Prog.Calls.call _).mono ((toNat_le fun h => ?_).trans
      (Nat.one_mul _).le)).map) key x (b kid)).map
  exact decide_eq_true fun k => absurd (has_lift (f.covers _) k) (of_decide_eq_true h)

/-- **Messages of the set-up come from the forger alone.** -/
theorem whole_setup (o : B → Bool) {q : ℕ} (h : A.Calls (fun | .setup (.inl c) => o c | _ => false) q) (cap strong) :
    (whole H C cap strong A).Calls (fun | .inl (.inl c) => o c | _ => false) q := by
  refine whole_calls (fun _ _ => rfl) (fun _ _ _ => rfl) (fun c y l k => ?_) h cap strong
  cases l
  case setup c => rcases c with c | c <;> exact k
  all_goals cases k
/-- The same for any class of calls of the set-up, looks among them. -/
theorem whole_looks (o : B ⊕ P.Look → Bool) {q : ℕ} (h : A.Calls (fun | .setup c => o c | _ => false) q) (cap strong) :
    (whole H C cap strong A).Calls (Sum.elim o fun _ => false) q := by
  refine whole_calls (fun _ _ => rfl) (fun _ _ _ => rfl) (fun c y l k => ?_) h cap strong
  cases l
  case setup c => exact k
  all_goals cases k
end ExactSeeds.SlotBatch.Joined.Specified.Proof
