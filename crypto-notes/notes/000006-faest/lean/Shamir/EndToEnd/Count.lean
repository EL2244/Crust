import Shamir.EndToEnd.Record
import Shamir.EndToEnd.HybridCount
import Potluck.Threshold.Count
/-! The calls of `forger`. -/
namespace Faest.Shamir.E2E.Count
open Rep3 (Output)
open Prog hiding pure bind
open Scenario Fixed
variable (D : Scenario) (M : Simulation D.G) {c : Static.Call D.G → Bool} {β : Type}

theorem bind0 {S α} {c : S.Q → Bool} {P : α → Prop} {p : Prog S α} {f : α → Prog S β} {n} (h : AtMost c p 0) (hP : All P p)
    (k : ∀ a, P a → AtMost c (f a) n) : AtMost c (p.bind f) n := Nat.zero_add n ▸ h.bind_on hP k

theorem record0 (m I) : AtMost (S := D.Ideal) c (D.record D.simulatorCoins m I) 0 := by
  obtain ⟨p, -, q, e⟩ := Hybrid.record_eq (S := D.Ideal) D m I
  rw [e]; split
  · exact (q c).bind (m := 0) fun _ => fun _ => trivial
  · exact q c

theorem generated0 (pk sh n) : AtMost (S := D.Ideal) c (D.generated pk sh n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro t; dsimp only; split
    · exact ih.map _
    · trivial

theorem runBatch_count {x y : Bool} (hx : ∀ a b, c (.check a b) = x) (hy : ∀ a b d, c (.presign a b d) = y) (pk n b nonce v) :
    AtMost (S := D.Ideal) c (D.runBatch pk n b nonce v) ((if x then 1 else 0) + (List.range b.size).length * if y then 1 else 0) := by
  refine AtMost.bind ?_ fun _ => AtMost.map (atMost_mapList fun _ _ => ?_) _
  · exact hx _ _ ▸ atMost_ask (S := D.Ideal) (p := c) (.check _ _)
  · exact hy _ _ _ ▸ atMost_ask (S := D.Ideal) (p := c) (.presign _ _ _)

/-- The calls that are passed on one for one. -/
theorem passed (hx : ∀ a b, c (.check a b) = false) (hy : ∀ a b d, c (.presign a b d) = false) {p : Call D.G → Bool}
    (h1 : ∀ s i Q m k k', c (.round1 s.sid i Q m k') = true → p (.round1 s i Q m k) = true)
    (h2 : ∀ s i m a t, c (.round2 s.sid i m a t) = true → p (.round2 s i m a t) = true)
    (h3 : ∀ m r, D.dealt = true → c (.sign m r) = true → p (.sign m r) = true) (pk leak q s) :
    AtMost (S := D.Ideal) c (D.simulatedParties M pk leak q s) (if p q then 1 else 0) := by
  have mv (m s n) : AtMost (S := D.Ideal) c (D.simulatedMove M pk leak m s) n := by
    rw [simulatedMove_eq]
    refine ((record0 D _ _).bind (m := 0) fun I => AtMost.map ?_ _).mono (Nat.zero_le _)
    unfold maybeRun; split
    · trivial
    · exact (runBatch_count D hx hy ..).map _
    · trivial
  unfold simulatedParties
  split
  · split
    · trivial
    · exact (mv ..).map _
  · split
    · exact (mv ..).map _
    · trivial
  · exact mv ..
  · exact mv ..
  · split
    · trivial
    · exact atMost_query.2 ⟨fun e => by simp [h1 _ _ _ _ _ _ e], fun _ => trivial⟩
  · split
    · trivial
    · exact atMost_query.2 ⟨fun e => by simp [h2 _ _ _ _ _ e], fun _ => trivial⟩
  · split
    next d => exact atMost_query.2 ⟨fun e => by simp [h3 _ _ d e], fun _ => trivial⟩
    · trivial

def pending {G : Group} (leak : Job G → Option Output) (l : List (Batch G × Bits)) : Nat :=
  (l.map fun e => if (leak (.presign e.1 e.2)).isSome then 0 else e.1.size).sum

theorem pending_le {G : Group} {leak leak' : Job G → Option Output} (h : ∀ j, (leak j).isSome = true → (leak' j).isSome = true) (l) :
    pending leak' l ≤ pending leak l ∧ ∀ e ∈ l, leak (.presign e.1 e.2) = none → (leak' (.presign e.1 e.2)).isSome = true →
      pending leak' l + e.1.size ≤ pending leak l := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, nofun⟩
  | cons a l ih =>
    have := h (.presign a.1 a.2)
    simp only [pending, List.map_cons, List.sum_cons, List.forall_mem_cons] at ih ⊢
    refine ⟨by have := ih.1; grind, by have := ih.1; grind, fun e he x y => ?_⟩
    have := ih.2 e he x y
    grind

def Starts (l : List (Batch D.G × Bits)) (job : Job D.G) (i : D.G.Party) (_ : Input) (_ : PK D.C.P) : Prop :=
  ∀ b nonce, job = .presign b nonce → b.proper = true ∧ (i ∈ b.signers → (b, nonce) ∈ l)

/-- `n` calls are left. -/
structure Inv (s : Simulated D.G) (n : Nat) : Prop where
  total : (s.memory.started.map (·.1.size)).sum ≤ D.qp
  left : pending s.leak s.memory.started + D.qp ≤ n + (s.memory.started.map (·.1.size)).sum
  good : ∀ job, Good D (Starts D s.memory.started job) (s.instances job)

theorem inv_start : Inv D {} D.qp := ⟨Nat.zero_le _, Nat.le_of_eq (Nat.zero_add _), fun _ => good_empty _ _⟩

/-- A batch makes at most one call for each of its sessions, and nothing else makes any. -/
structure PerSession (c : Static.Call D.G → Bool) : Prop where
  batch : ∀ pk n b nonce v, 1 ≤ b.size → AtMost (S := D.Ideal) c (D.runBatch pk n b nonce v) b.size
  round1 : ∀ a b d e f, c (.round1 a b d e f) = false
  round2 : ∀ a b d e f, c (.round2 a b d e f) = false
  sign : ∀ a b, c (.sign a b) = false

theorem perSession_check : PerSession D Static.Call.isCheck :=
  ⟨fun _ _ _ _ _ h => (runBatch_count D (x := true) (y := false) (fun _ _ => rfl) (fun _ _ _ => rfl) ..).mono h,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem perSession_presign : PerSession D Static.Call.isPresign :=
  ⟨fun _ _ _ _ _ _ => (runBatch_count D (x := false) (y := true) (fun _ _ => rfl) (fun _ _ _ => rfl) ..).mono (by simp),
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

variable {D}

theorem move_count (hD : D.Standard) (hc : PerSession D c) {s n} (h : Inv D s n) (pk leak) (m : Move D.G)
    (hm : ∀ i d x, m.action = .join i d x → Starts D s.memory.started m.job i x m.pk) {f : _ → Prog D.Ideal β}
    (hf : ∀ r n, Inv D r.2 n → AtMost (S := D.Ideal) c (f r) n) : AtMost (S := D.Ideal) c ((D.simulatedMove M pk leak m s).bind f) n := by
  simp only [simulatedMove_eq, bind_assoc', pure_bind']
  refine bind0 (record0 D _ _) (record_good D _ (h.good m.job) m hm) fun I hI => ?_
  have good (j) : Good D (Starts D s.memory.started j) (update s.instances m.job I j) := by
    unfold update; split
    next e => exact e ▸ hI
    next => exact h.good j
  have le (l : Option Output) (hl : (s.leak m.job).isSome = true → l.isSome = true) :=
    pending_le (leak := s.leak) (leak' := update s.leak m.job l) (fun j => by unfold update; grind) s.memory.started
  have keep (l hl) := Nat.le_trans (Nat.add_le_add_right (le l hl).1 _) h.left
  unfold maybeRun; split
  · exact hf _ _ ⟨h.total, keep _ fun _ => rfl, good⟩
  next x b nonce e1 e2 e3 =>
    have pr := (hI.of_stream (stream_of_supply D M e2) (lead_honest D hD) b nonce e3).1
    have pos := Hybrid.proper_pos pr
    obtain ⟨i, hi, hs⟩ := Hybrid.honest_in_signers hD pr
    obtain ⟨-, mem⟩ := hI.of_stream (stream_of_supply D M e2) hi b nonce e3
    have less (l) : pending (update s.leak m.job (some l)) s.memory.started + b.size ≤ _ :=
      (le (some l) fun _ => rfl).2 _ (mem hs) (e3 ▸ e1) (by rw [e3, update_same]; rfl)
    have := h.left; have := h.total; have := less ⟨[], fun _ => []⟩
    rw [bind_assoc']
    refine ((hc.batch _ _ _ _ _ pos).bind (m := n - b.size) fun v => hf _ _ ⟨h.total, ?_, good⟩).mono (by omega)
    have := less ⟨v, fun _ => []⟩; dsimp only; omega
  · exact hf _ _ ⟨h.total, keep _ id, good⟩

theorem call_count (hD : D.Standard) (hc : PerSession D c) {s n} (h : Inv D s n) (pk leak) (q : Call D.G) {f : (Api D.G).R q × _ → Prog D.Ideal β}
    (hf : ∀ r n, Inv D r.2 n → AtMost (S := D.Ideal) c (f r) n) : AtMost (S := D.Ideal) c ((D.simulatedParties M pk leak q s).bind f) n := by
  have one {q} (e : c q = false) {k : _ → Prog D.Ideal β} (h : ∀ r, AtMost (S := D.Ideal) c (k r) n) :
      AtMost (S := D.Ideal) c (.query q k) n := by simpa [AtMost, e] using h
  cases q with
  | send | deliver => exact move_count M hD hc h _ _ _ (by nofun) hf
  | join job i d =>
    cases job <;> simp only [simulatedParties] <;> split <;> (try exact hf _ _ h) <;> simp only [bind_eq, bind_assoc']
    · exact move_count M hD hc h _ _ _ (fun _ _ _ _ _ _ => by nofun) fun _ _ => hf (_, _) _
    next b nonce _ _ _ started _ e =>
      obtain ⟨⟨pos, tot⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      refine move_count M hD hc ⟨by exact tot, ?_, fun j => ⟨by exact (h.good j).1, fun i e a b x y z => ?_⟩⟩ _ _ _ ?_ fun _ _ => hf (_, _) _
      · have := h.left
        dsimp only; split
        · simp only [pending, List.map_cons, List.sum_cons] at this ⊢; split <;> omega
        · exact this
      · refine ((h.good j).2 i e a b x y z).imp id fun k m => ?_
        dsimp only; split
        · exact .tail _ (k m)
        · exact k m
      · rintro _ _ _ ⟨⟩ _ _ ⟨⟩
        refine ⟨pos, fun m => ?_⟩
        dsimp only; split
        · exact .head _
        next k => exact Classical.not_not.1 fun x => k ⟨m, x⟩
  | round1 => simp only [simulatedParties]; split
              · exact hf _ _ h
              · exact one (hc.round1 ..) fun _ => hf _ _ h
  | round2 => simp only [simulatedParties]; split
              · exact hf _ _ h
              · exact one (hc.round2 ..) fun _ => hf _ _ h
  | sign => simp only [simulatedParties]; split
            · exact one (hc.sign ..) fun _ => hf _ _ h
            · exact hf _ _ h

theorem run_count (hD : D.Standard) (hc : PerSession D c) (pk leak) (X : Prog (Api D.G) β) {s n} (h : Inv D s n) :
    AtMost (S := D.Ideal) c (X.simulate (D.simulatedParties M pk leak) s) n := by
  induction X generalizing s n with
  | pure => trivial
  | unif _ _ ih => exact fun i => ih i h
  | query q k ih => exact call_count M hD hc h _ _ q fun _ _ => ih _

end Count
open Count Prog

theorem forger_bounded (D : Scenario) (M) (hD : D.Standard) {A : Adversary D.G} {qr qs} (h : A.Bounded qr qs) :
    Static.Bounded (D.forger M A) (D.budget qr qs) := fun pk sh => by
  have wrap {c n} (k : ∀ start leak, AtMost (S := D.Ideal) c ((A start).simulate (D.simulatedParties M pk leak) {}) n) :
      AtMost c (D.forger M A pk sh) n :=
    bind0 (generated0 D ..) (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => (k _ _).map _
  have go {c p n} (a : ∀ start, AtMost (S := Api D.G) p (A start) n) (hx hy h1 h2 h3) : AtMost c (D.forger M A pk sh) n :=
    wrap fun _ _ => Thr.Count.sim1 (S := Api D.G) (passed D M (c := c) (p := p) hx hy h1 h2 h3 _ _) (a _) _
  refine ⟨fun t => ?_, ?_, wrap fun _ _ => Count.run_count M hD (perSession_check D) _ _ _ (inv_start D),
    wrap fun _ _ => Count.run_count M hD (perSession_presign D) _ _ _ (inv_start D), ?_, ?_⟩
  · apply go (fun _ => atMost_false _ _) <;> simp [Static.Call.isRO]
  · cases d : D.dealt <;> simp only [Scenario.budget, d, ite_true]
    · apply go (fun _ => atMost_false _ _) <;> simp [Static.Call.isSign, d]
    · apply go (fun s => (h s).2) <;> simp [Static.Call.isSign, Call.isSign]
  · apply go (fun s => (h s).1) <;> simp [Static.Call.isRound1, Call.isRequest]
  · apply go (fun s => (h s).1) <;> simp [Static.Call.isRound2, Call.isRequest]

theorem countStep (D : Scenario) (M) : D.CountStep M := fun hD A _ _ h => ⟨forger_bounded D M hD h, fun strong => distinguisher_atMost D hD strong A⟩

end Faest.Shamir.E2E
