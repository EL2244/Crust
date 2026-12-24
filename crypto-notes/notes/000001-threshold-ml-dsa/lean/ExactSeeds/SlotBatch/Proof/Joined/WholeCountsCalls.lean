import ExactSeeds.SlotBatch.Statement.WholeCalls
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsReads
import ExactSeeds.SlotBatch.Proof.Joined.WholeCounts
import SeedEngine.Setup.Main
/-! Own keys, the calls of the solvers, and FIPS 204 as written. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SlotRuns.Proof.Hop (quiet_bind)
open SeedEngine.Setting (Call Has perKey asks)
open SeedEngine.Setup.Setting (Top Wire)
open SeedEngine.Keyed.Proof (asks_reads reading_zero calls_serve_inv calls_serve_zero)
open Label (leaves_map leaves_seq leaves_all leaves_mono leaves_serve_result)
open scoped BigOperators

namespace WholeCounts
theorem calls_exists {Q α ι : Type} {R : Q → Type} {p : Prog Q R α} {o : ι → Q → Bool} {n : ι → ℕ} (s : Finset ι)
    (h : ∀ a ∈ s, p.Calls (o a) (n a)) : p.Calls (fun x => decide (∃ a ∈ s, o a x)) (∑ a ∈ s, n a) := by
  induction s using Finset.induction_on with
  | empty => exact (Prog.Calls.none p _).of_le (by simp)
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact ((h a (mem_insert_self ..)).or (ih fun b hb => h b (mem_insert_of_mem hb))).of_le (by simp)

variable {Γ : Profile} {G : Engine Γ}
theorem asks_has (J : Setup Γ G) (c s) : (asks J.X c s).Calls (Sum.elim (fun _ => false) fun y => ¬ Has y.1 y.2.2.key) 0 :=
  asks_reads (fun _ => rfl) fun _ _ _ _ => reading_zero fun u hu _ => by simpa using hu
theorem asks_all (J : Setup Γ G) (c s) : (asks J.X c s).Calls Sum.isRight (J.stepReads * c.reads.toNat) := by
  have := (asks_has J c s).or (calls_exists (univ.filter fun a : J.E.KeyName => ∃ j, Has j a)
    fun a _ => SeedEngine.Keyed.stepReads J.E J.X c s a)
  refine (this.of_le ?_).mono ?_
  · rintro (z | ⟨j, P, u⟩) h
    · cases h
    · by_cases k : Has j u.key
      · simp only [Sum.elim_inr, Bool.or_eq_true, decide_eq_true_eq]
        exact .inr ⟨u.key, mem_filter.2 ⟨mem_univ _, j, k⟩, rfl⟩
      · simp [k]
  · cases c.reads <;> simp [Setup.stepReads]

variable {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H} {Q τ : Type} {R : Q → Type}
section Host
variable {engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)}
  {below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ)}
theorem weigh_host {o : Q → Bool} {n : ℕ} (he : ∀ c, (engine c).Calls o 0) (x) (s : S.Memory × τ)
    (hb : ∀ kid y key, x = .inr (.under kid y) → (below kid key y s.2).Calls o n) : (Suite.host engine C below x s).Calls o n := by
  have zero (c) : (engine c).Calls o n := (he c).mono (Nat.zero_le _)
  obtain ⟨m, t⟩ := s
  rcases x with z | x
  · exact (zero _).map
  cases x <;> simp only [Suite.host]
  case under kid y => exact .ite (hb _ _ _ rfl).map trivial
  case verdict =>
    split
    exacts [quiet_bind (he _) fun _ => quiet_bind (he _) fun _ => by split <;> trivial, trivial]
  case join => split; exacts [(zero _).map, trivial]
  case round => split; exacts [(zero _).map, trivial]
  all_goals exact (zero _).map
theorem leaves_host {I : τ → Prop} (hb : ∀ kid key y t, I t → Leaves (fun r => I r.2) (below kid key y t)) (x) {s : S.Memory × τ}
    (i : I s.2) : Leaves (fun r => I r.2.2) (Suite.host engine C below x s) := by
  obtain ⟨m, t⟩ := s
  rcases x with z | x
  · exact leaves_map.2 (leaves_all (fun _ => i) _)
  cases x <;> simp only [Suite.host]
  case under kid y =>
    split
    exacts [leaves_map.2 (hb _ _ _ _ i), i]
  case verdict =>
    split
    exacts [leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun o => by cases o <;> exact i) _)) _), i]
  case join => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> exact i) _), i]
  case round => split; exacts [leaves_map.2 (leaves_all (fun o => by cases o <;> exact i) _), i]
  case fix => exact leaves_map.2 (leaves_all (fun _ => i) _)
  case draw => exact leaves_map.2 (leaves_all (fun o => by cases o <;> exact i) _)
  case start => exact leaves_map.2 (leaves_all (fun o => by rcases o with _ | ⟨_, _⟩ <;> exact i) _)
end Host

/-- The asks on which a party takes a step of a batch. -/
def isStep {J : Setup Γ G} : J.Calls → Bool
  | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) | .inr (.verdict ..) => true
  | _ => false
variable {kid : S.Kid} {key : G.H → G.Wires}
/-- The calls of the engine in which a party reads. -/
def readStep (kid : S.Kid) : Needs kid → Bool
  | .inl (.inl c) => c.reads
  | _ => false
theorem steps_asking (x : kid.J.Calls) {st : kid.J.State} (b : Brief st) :
    (asking H C kid key x st).Calls (readStep kid) (isStep x).toNat := by
  have other {x : kid.J.Calls} (h : isAct x = false) : (Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key
      (gathers kid) x st).Calls (readStep kid) (isStep x).toNat := by
    rw [hostOn_other h st]
    refine (Prog.Calls.via (o := onEngine Call.reads) (k := 1) ?_ (calls_host (u := isStep) ?_ x st)).mono (by simp)
    · rintro (c | z) <;> exact (Prog.Calls.call _).mono (Nat.one_mul _).ge
    · constructor <;> simp [isStep, Call.reads]
  obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) x st
  · exact other (x := .inr (.fix _ _ _)) rfl
  rw [e]
  cases h : isAct x
  · exact other h
  · exact (calls_act (γ := 0) (read := gathers kid) (o := readStep kid) (fun _ => Prog.Calls.call_zero rfl _)
      (fun st i u _ => (calls_gathers kid _ st i u).mono
        (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ k => Bool.false_ne_true k.2)).le) h b).mono (Nat.zero_le _)
variable {stream : S.E.H → (l : Label kid) → Prog Q R (Y.Raw kid l)}
theorem reads_onStore {o : Q → Bool} {β : ℕ} (hβ : kid.J.stepReads ≤ β) (hs : ∀ j l, (stream j l).Calls o 1) (x) {w : S.Stores}
    (b : Brief (w kid).1) : (onStore Y H C kid stream key x w).Calls o (β * (isStep x).toNat +
      2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family) * (isAct x).toNat) := by
  have := Prog.Calls.serve_sum (o' := o) (univ : Finset Bool) (fun a => if a then readStep kid else Sum.isRight)
    (fun a => if a then β else 1) (h := supplies Y kid stream) ?_ (p := asking H C kid key x (w kid).1)
    (m := fun a => if a then (isStep x).toNat else
      2 * (G.most * #(univ : Finset (SeedEngine.Sets G.H Γ.f)) + 4 * Γ.N ^ 3 + #G.family) * (isAct x).toNat) ?_ (w kid).2
  · exact .map (this.mono (by simp))
  · rintro ((c | z) | ⟨i, u⟩) ⟨s, T, T'⟩
    · refine .map ((Prog.Calls.serve (o := Sum.isRight) (k := 1) ?_ (asks_all kid.J c s) T).mono ?_)
      · rintro (z | ⟨j, P, u⟩) T
        exacts [quiet_fetch .., (hs ..).map]
      · simpa [readStep] using Nat.mul_le_mul_right _ hβ
    · exact (quiet_fetch ..).map
    · exact ((hs ..).mono (by simp [readStep])).map
  · rintro (_ | _) -
    exacts [reads_asking (fun _ => rfl) univ (fun _ _ _ _ => mem_univ _) x b, steps_asking x b]
theorem brief_onStore (x) {w : S.Stores} (b : ∀ kid, Brief (w kid).1) :
    Leaves (fun r => ∀ kid, Brief (r.2 kid).1) (onStore Y H C kid stream key x w) := by
  refine leaves_map.2 (leaves_mono (leaves_serve_result (brief_asking x (b kid)) _ _) fun r h k => ?_)
  by_cases e : k = kid
  · subst e; simpa using h
  · simpa [update_of_ne e] using b k

variable {P : SeedEngine.Setup.Setting} {W : P.Wiring}
theorem streams_whole {o : Above Y W → Bool} (hr : ∀ c, o (.inr (.run c)) = false) (ha : ∀ i m, o (.inr (.admit i m)) = false)
    {u : Suite.Acts S P W → Bool} (hl : ∀ c, o (.inl c) → u (.inl (.inl c))) {B : S.Attacker W} {m n q l β} (K : B.Keeps m n q)
    (hβ : ∀ A, (S.J A).stepReads ≤ β) (hu : B.Calls u l) (cap strong) :
    (Suite.whole Y W H C cap strong B).Calls o (l + n.streams G β) := by
  let γ := 2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family)
  have := calls_serve_inv (o' := o) (univ : Finset (Fin 3)) ![u, Acts.mark (onKeys isStep), Acts.mark (onKeys isAct)] ![1, β, γ]
    (I := fun s : S.Memory × S.Stores => ∀ kid, Brief (s.2 kid).1)
    (h := parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid)) ?_ ?_ (p := B)
    (m := ![l, n.batch.steps + n.batch.tests, n.steps + n.approvals]) ?_
    (s := (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)) fun _ _ _ _ h => nomatch h
  · exact .map (this.mono (by simp [Fin.sum_univ_three, Counts.streams, γ, add_assoc]))
  · rintro ((c | ⟨i, m⟩) | c) s b
    · exact ((Prog.Calls.call _).mono ((toNat_le (hl c)).trans (by simp [Fin.sum_univ_three, add_assoc]))).map
    · exact (Prog.Calls.call_zero (ha ..) _).map
    · simp only [parties]
      refine weigh_host (fun c => Prog.Calls.call_zero (hr c) _) c s ?_
      rintro kid y key rfl
      refine (reads_onStore (hβ _) (fun _ _ => (Prog.Calls.call_one _).map) y (b kid)).mono ?_
      simp only [Fin.sum_univ_three]
      rw [add_assoc (_ * _) (_ * _) (_ * _)]
      exact Nat.le_add_left ..
  · rintro ((c | ⟨i, m⟩) | c) s b
    · exact leaves_map.2 (leaves_all (fun _ => b) _)
    · exact leaves_map.2 (leaves_all (fun _ => b) _)
    · simp only [parties]
      exact leaves_host (I := fun w : S.Stores => ∀ kid, Brief (w kid).1) (fun _ _ y _ i => brief_onStore y i) c b
  · intro i _
    fin_cases i
    · exact hu
    · refine (K.batchSteps.or K.batchTests).of_le ?_
      rintro (c | z | c) h <;> try cases h
      cases c <;> try cases h
      rename_i kid y
      rcases y with (y | y) | y <;> try cases h
      cases y <;> first | rfl | cases h
    · refine (K.steps.or K.approvals).of_le ?_
      rintro (c | z | c) h <;> try cases h
      cases c <;> try cases h
      rename_i kid y
      rcases y with (y | y) | y <;> try cases h
      cases y <;> first | rfl | cases h

theorem has_name {δ apart} (r : Y.Reads δ apart) {j : kid.J.E.H} {u : kid.J.E.Use} (h : Has j u.key) :
    Has (G := S.E) (S.holder (kid.J.holder.symm j)) (Y.name kid (.inl u)) := by
  simp only [Keyring.name]
  generalize u.key = a at h ⊢
  rcases a with U | a | B
  · exact fun k => h ((mem_map' _).1 k)
  · exact ⟨Sym2.mem_map.2 ⟨j, h.1, rfl⟩, fun d => h.2 ((Sym2.isDiag_map (Embedding.injective _)).1 d)⟩
  · exact ⟨mem_map_of_mem _ h.1, (r.covers _ B).1 h.2⟩
theorem has_wanted {δ apart} (r : Y.Reads δ apart) {books : List kid.J.Book} {i : G.H} {u : G.Sight} {l : Use G} (h : Use.Wanted books i u l) :
    Has (G := S.E) (S.holder i) (Y.name kid (.inr l)) := by
  cases l with
  | seed x U => exact fun k => h.1 ((mem_map' S.holder.toEmbedding).1 k)
  | pad _ g a => exact ⟨Sym2.mem_map.2 ⟨i, h.1, rfl⟩, fun d => h.2.1 ((Sym2.isDiag_map S.holder.injective).1 d)⟩
  | verdict g v a => exact ⟨Sym2.mem_map.2 ⟨i, h.1, rfl⟩, fun d => h.2.1 ((Sym2.isDiag_map S.holder.injective).1 d)⟩
  | mac g a b =>
    refine ⟨Sym2.mem_map.2 ⟨i, ?_, rfl⟩, fun d => h.2.1 ((Sym2.isDiag_map S.holder.injective).1 d)⟩
    obtain rfl | rfl := h.1 <;> simp
  | cover _ g B => exact ⟨mem_map_of_mem _ h.1, (r.family B).1 h.2.1⟩
/-- A read under a key that the reader lacks. -/
def strange (Y : S.Keyring) (W : P.Wiring) : Above Y W → Bool
  | .inr (.stream j a _) => ¬ Has j a
  | _ => false
theorem own_onStore {δ apart} (r : Y.Reads δ apart) (x) {w : S.Stores} (b : Brief (w kid).1) :
    (onStore Y H C kid (streamed Y W kid) key x w).Calls (strange Y W) 0 := by
  let bad : Needs kid → Bool := Sum.elim (fun _ => false) fun y => ¬ Has (G := S.E) (S.holder y.1) (Y.name kid (.inr y.2))
  have other {x : kid.J.Calls} (h : isAct x = false) : (Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key
      (gathers kid) x (w kid).1).Calls bad 0 :=
    hostOn_other h _ ▸ KeyCounts.quiet_via (fun c => Prog.Calls.call_zero rfl _) _
  have ask : (asking H C kid key x (w kid).1).Calls bad 0 := by
    obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) x (w kid).1
    · exact other (x := .inr (.fix _ _ _)) rfl
    rw [e]
    cases h : isAct x
    · exact other h
    · exact calls_act (γ := 0) (read := gathers kid) (o := bad) (fun _ => Prog.Calls.call_zero rfl _)
        (fun st i u _ => (calls_gathers kid bad st i u).mono
        (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ k => absurd (has_wanted r k.1) (of_decide_eq_true k.2))).le) h b
  refine .map ((Prog.Calls.serve (k := 1) ?_ ask _).mono le_rfl)
  rintro ((c | z) | ⟨i, u⟩) ⟨s, T, T'⟩
  · refine .map ((Prog.Calls.serve (k := 1) ?_ (asks_has kid.J c s) T).mono le_rfl)
    rintro (z | ⟨j, P, u⟩) T
    · exact quiet_fetch ..
    · refine ((Prog.Calls.call _).mono (toNat_le fun h => ?_)).map.map
      exact decide_eq_true fun k => absurd (has_name r k) (of_decide_eq_true h)
  · exact (quiet_fetch ..).map
  · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map.map
end WholeCounts
open WholeCounts

theorem ownReads : OwnReads := by
  intro H Γ G S Y P W C cap apart δ strong B r
  suffices (Suite.whole Y W H C cap strong B).Calls (strange Y W) 0 from this.of_le fun c h => by
    rcases c with c | c
    · cases h
    · cases c <;> exact h
  refine .map (calls_serve_zero (I := fun s : S.Memory × S.Stores => ∀ kid, Brief (s.2 kid).1) ?_ ?_ B fun _ _ _ _ h => nomatch h)
  · rintro ((c | ⟨i, m⟩) | c) s b
    · exact (Prog.Calls.call_zero rfl _).map
    · exact (Prog.Calls.call_zero rfl _).map
    · simp only [parties]
      exact weigh_host (o := strange Y W) (fun c => Prog.Calls.call_zero rfl _) c s fun kid y key _ => own_onStore r y (b kid)
  · rintro ((c | ⟨i, m⟩) | c) s b
    · exact leaves_map.2 (leaves_all (fun _ => b) _)
    · exact leaves_map.2 (leaves_all (fun _ => b) _)
    · simp only [parties]
      exact leaves_host (I := fun w : S.Stores => ∀ kid, Brief (w kid).1) (fun _ _ y _ i => brief_onStore y i) c b

theorem solverCalls : SolverCalls := by
  intro H Γ G S Y P T F W C cap q t l β strong B m n K shaped hβ ht hl A A'
  have counted := whole_counted (Y := Y) (H := H) (C := C) K cap strong
  have streams : A.Calls (fun | .inr (.stream ..) => true | _ => false) (n.streams G β) :=
    (streams_whole (u := fun _ => false) (fun _ => rfl) (fun _ _ => rfl) (fun _ h => h) K hβ (.none B 0) cap strong).mono (by simp)
  have up := SeedEngine.Setup.aboveCalls S.E Y.keying P T S.X F _ _ _ A
    (fun | .keys | .hash _ => false | _ => true) t (m.steps + m.tests) (l + n.streams G β)
    (calls_whole (.none _) (fun _ => rfl) (fun c h => by rcases c with c | c <;> cases c <;> exact h)
      (fun _ _ => rfl) (fun _ _ _ => rfl) ht cap strong) counted.2
    (streams_whole (fun _ => rfl) (fun _ _ => rfl) (fun c h => by rcases c with c | c <;> cases c <;> exact h)
      K hβ hl cap strong)
  have wired := SeedEngine.Setup.wiredCalls P W A' t _
    (up.1.of_le fun c h => by rcases c with c | c <;> cases c <;> exact h)
    (up.2.of_le fun c h => by rcases c with c | c <;> cases c <;> exact h)
  refine ⟨streams, wired.1, wired.2.1, wired.2.2, fun a ha => ?_⟩
  have set := SeedEngine.Setup.setCalls S.E S.X shaped Y.keying P T F _ _ Wire.opens (SeedEngine.Setup.Setting.wiredSimulator W) _ a ha A
  exact ⟨set.2.1 _ _ counted.2 (streams.of_le fun c h => by rcases c with (c | c) | c <;> cases c <;> exact h), set.2.2.1 m counted.1⟩

theorem wholeAsWritten_of (hr : WholeReduces) (hw : AsWritten) : WholeAsWritten := by
  intro X b Γ G S h Y P T F W C strong Q L M k r q apart δ η ε B m n pre solver ok fits batches runs reads keeps names price
    terms small tries ball V U D derived hidden
  have u := hw X b Γ G S.J h C strong Q L M k (toOne Y T F W X.out C r B) n ε pre solver
    ⟨batches, runs, wholeCounted _ Γ G S Y P T F W C r q B m n keeps, terms⟩ small tries ball
  refine ⟨(hr _ _ Γ G S Y P T F W C Q k r q apart δ η strong B m n ok fits batches runs reads keeps names price).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))), u.2⟩
  have := u.1
  simp only [D, derived, hidden, U, V]
  linarith
end ExactSeeds.SlotBatch.Joined.Proof
