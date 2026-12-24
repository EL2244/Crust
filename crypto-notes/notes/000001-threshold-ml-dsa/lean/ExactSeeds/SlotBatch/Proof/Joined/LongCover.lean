import ExactSeeds.SlotBatch.Proof.Joined.LongBatch
/-! # The reads under one key for covers -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Long
open Classical Finset Function Common Suite WholeCounts
open SlotRuns (Engine)
open SeedEngine.Setting (Call asks)
open SeedEngine.Setup.Setting
open SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Sets SeedEngine.Setup.Proof.Gated
open SeedEngine.Keyed.Proof (calls_serve_inv)
open Common.Prog (Calls)
open Label (leaves_map leaves_all)

section Solver
variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : SeedEngine.Setup.Setting} (T : Serves E K P) (X : E.Profile)
  (F : P.Dg → K.Fn) {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)
  (C : Finset E.Sets) {A : Joint K P B RB α}
/-- The run asks under a key for covers once for each step of the engine and each read of the environment under this key. -/
theorem revealed_cover (V : Finset E.H) {m q : ℕ} (hm : A.Calls (Top.mark SeedEngine.Setting.Call.reads) m)
    (hq : A.Calls (fun | .inr (.stream _ a _) => a = .inr (.inr V) | _ => false) q) :
    (revealed T X F opens S C A).Calls (Sum.elim (fun _ => false) fun z => K.keyOf z.2 = .inr (.inr V)) (m + q) := by
  refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
  have a₁ := Calls.serve (gate_mark (RB := RB) T _) hm ⟨none, fun _ => none, fun _ => False⟩
  have a₂ := Calls.serve (calls_gate (RB := RB) T (fun | .inr (.stream _ _ a _) => a = .inr (.inr V) | _ => false) _
    (fun _ => rfl) (fun _ => rfl) (fun c => by rcases c with c | _ | _ <;> exact id) (fun _ _ h => by cases h) fun _ _ _ _ => id) hq
    ⟨none, fun _ => none, fun _ => False⟩
  have e := Calls.serve (o' := Sum.elim (Sum.elim (fun _ => false) fun z => K.keyOf z.2 = .inr (.inr V)) fun _ => false)
    (h := onBoth T X F opens S C) (k := 1) (fun c s => ?_) (a₁.or a₂)
    ((s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), .first (Classical.arbitrary _))
  · simpa using e
  · rcases c with c | n | ⟨c, r⟩ | ⟨i, m, b, x⟩
    · exact (calls_draws _ _ _).map
    · trivial
    · refine (calls_run T X F opens S C (fun _ h => h) (fun _ _ _ _ h => h) c r s
        (SeedEngine.Keyed.Proof.stepReads E X c s.2 (.inr (.inr V)))).mono ?_
      simp only [mark, SeedEngine.Setting.perKey]
      cases c.reads <;> simp
    · exact ((calls_open T F C _ _ _ _ _ (b := decide (b = .inr (.inr V))) fun _ h => h).mono (by simp [mark])).map
end Solver

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid}
  {key : G.H → G.Wires} (V : Finset S.E.H)
/-- A read of a run under the key. -/
def runCover (Y : S.Keyring) (kid : S.Kid) : Needs kid → Bool
  | .inr (_, u) => Y.name kid (.inr u) = .inr (.inr V)
  | _ => false
theorem cover_asking (x : kid.J.Calls) {st : kid.J.State} (b : Brief st) :
    (asking H C kid key x st).Calls (runCover V Y kid) (2 * (isAct x).toNat) := by
  have other {x : kid.J.Calls} (h : isAct x = false) :
      (Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) x st).Calls (runCover V Y kid) 0 :=
    hostOn_other h st ▸ KeyCounts.quiet_via (fun c => Prog.Calls.call_zero rfl _) _
  obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) x st
  · exact other (x := .inr (.fix _ _ _)) rfl
  rw [e]
  cases h : isAct x
  · exact other h
  refine (calls_act (γ := 1) (read := gathers kid) (o := runCover V Y kid) (fun _ => Prog.Calls.call_zero rfl _)
    (fun st i u _ => (calls_gathers kid _ st i u).mono
    (card_le_one.2 fun l hl l' hl' => ?_)) h b).mono le_rfl
  obtain ⟨w, k⟩ := (mem_filter.1 hl).2
  obtain ⟨w', k'⟩ := (mem_filter.1 hl').2
  replace k := of_decide_eq_true k
  replace k' := of_decide_eq_true k'
  have form {l : Use G} (k : Y.name kid (.inr l) = .inr (.inr V)) : ∃ r g B, l = .cover r g B ∧ B.map S.holder.toEmbedding = V := by
    cases l
    case cover r g B => exact ⟨r, g, B, rfl, Sum.inr.inj (Sum.inr.inj k)⟩
    all_goals cases k
  obtain ⟨_, _, B, rfl, d⟩ := form k
  obtain ⟨_, _, B', rfl, d'⟩ := form k'
  obtain ⟨-, -, rfl, rfl⟩ := w
  obtain ⟨-, -, rfl, rfl⟩ := w'
  rw [map_injective _ (d.trans d'.symm)]
theorem cover_onStore {Q : Type} {R : Q → Type} {stream : S.E.H → (l : Label kid) → Prog Q R (Y.Raw kid l)} {o : Q → Bool}
    (hs : ∀ j l, (stream j l).Calls o (decide (Y.name kid l = .inr (.inr V))).toNat) (x) {w : S.Stores} (b : Brief (w kid).1) :
    (onStore Y H C kid stream key x w).Calls o (1 * (isStep x).toNat + 2 * (isAct x).toNat) := by
  have := Prog.Calls.serve_sum (o' := o) (univ : Finset Bool) (fun a => if a then readStep kid else runCover V Y kid)
    (fun _ => 1) (h := supplies Y kid stream) ?_ (p := asking H C kid key x (w kid).1)
    (m := fun a => if a then (isStep x).toNat else 2 * (isAct x).toNat) ?_ (w kid).2
  · exact .map (this.mono (by simp))
  · rintro ((c | z) | ⟨i, u⟩) ⟨s, T, T'⟩
    · let e := kid.J.holder.symm.trans S.holder
      refine .map ((Prog.Calls.serve (k := 1) ?_
        (SeedEngine.Keyed.Proof.stepReads kid.J.E kid.J.X c s (.inr (.inr (V.map e.symm.toEmbedding)))) T).mono ?_)
      · rintro (z | ⟨j, P, u⟩) T
        · exact quiet_fetch ..
        refine ((hs ..).mono (toNat_le fun h => ?_)).map
        replace h := of_decide_eq_true h
        cases u
        case seed | join | pad | verdict => cases h
        refine decide_eq_true (congrArg (fun B => Sum.inr (Sum.inr B)) ?_)
        rw [← Sum.inr.inj (Sum.inr.inj h), map_map]
        exact (Finset.ext fun _ => by simp [e]).symm
      · cases k : c.reads <;> simp [readStep, runCover, SeedEngine.Setting.perKey, k]
    · exact (quiet_fetch ..).map
    · exact ((hs ..).mono (by simp [readStep, runCover])).map
  · rintro (_ | _) -
    exacts [cover_asking V x b, steps_asking x b]

variable {P : SeedEngine.Setup.Setting} {W : P.Wiring}
theorem cover_whole {B : S.Attacker W} {m n q} (K : B.Keeps m n q) (cap strong) :
    (Suite.whole Y W H C cap strong B).Calls (fun | .inr (.stream _ a _) => a = .inr (.inr V) | _ => false)
      (n.batch.steps + n.batch.tests + 2 * (n.steps + n.approvals)) := by
  have := calls_serve_inv (o' := fun | .inr (.stream _ a _) => decide (a = .inr (.inr V)) | _ => false) (univ : Finset Bool)
    (fun a => if a then Acts.mark (Suite.onKeys isStep) else Acts.mark (Suite.onKeys isAct)) (fun a => if a then 1 else 2)
    (I := fun s : S.Memory × S.Stores => ∀ kid, Brief (s.2 kid).1)
    (h := Suite.parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid)) ?_ ?_ (p := B)
    (m := fun a => if a then n.batch.steps + n.batch.tests else n.steps + n.approvals) ?_
    (s := (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)) fun _ _ _ _ h => nomatch h
  · exact .map (this.mono (by simp))
  · rintro ((c | ⟨i, m⟩) | c) s b
    · exact (Prog.Calls.call_zero rfl _).map
    · exact (Prog.Calls.call_zero rfl _).map
    · simp only [Suite.parties]
      refine weigh_host (o := fun | .inr (.stream _ a _) => decide (a = .inr (.inr V)) | _ => false)
        (engine := fun c => call (R := Above.Ans Y W) (.inr (.run c))) (fun c => Prog.Calls.call_zero rfl _) c s ?_
      rintro kid y key rfl
      exact (cover_onStore V (fun _ _ => (Prog.Calls.call _).map) y (b kid)).mono (by simp [Acts.mark, Suite.onKeys])
  · rintro ((c | ⟨i, m⟩) | c) s b
    · exact leaves_map.2 (leaves_all (fun _ => b) _)
    · exact leaves_map.2 (leaves_all (fun _ => b) _)
    · simp only [Suite.parties]
      exact leaves_host (I := fun w : S.Stores => ∀ kid, Brief (w kid).1) (fun _ _ y _ i => brief_onStore y i) c b
  · rintro (_ | _) -
    · refine (K.steps.or K.approvals).of_le ?_
      rintro (c | z | c) h <;> try cases h
      cases c <;> try cases h
      rename_i kid y
      rcases y with (y | y) | y <;> try cases h
      cases y <;> first | rfl | cases h
    · refine (K.batchSteps.or K.batchTests).of_le ?_
      rintro (c | z | c) h <;> try cases h
      cases c <;> try cases h
      rename_i kid y
      rcases y with (y | y) | y <;> try cases h
      cases y <;> first | rfl | cases h
end ExactSeeds.SlotBatch.Joined.Proof.Long
