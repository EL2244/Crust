import GyreHelped.Engine.Statement.Lazy
import GyreHelped.Engine.Witness.RunSenders
import GyreHelped.Engine.Proof.Circuit.Places
import GyreHelped.Engine.Proof.Lazy.Tools
/-! # The reads of cells are attained and needed

One move can read two cells (`reads_two`), and a move at a name that no process has joined reads none (`idle_reads_none`). A simulator that reads no cell and answers on
the zero table is told from the written one by an adversary with two moves (`blind_differs`), and a dealing in a signing batch
sends other values on another cell of the batch (`batch_needed`). -/
noncomputable section
namespace GyreHelped.Engine.Witness.Lazy
open Classical Finset Function Common GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

/-- **Two reads for one move.** At a state with a joined batch and a process of key generation in its run, a hand-off reads two cells. -/
theorem reads_two (g n : ℕ) (pk) (x : Proc p p.κ) (y : Proc p 1) {ns} (hn : x.nonces = some ns) (hr : y.run = x.run) (rq nm) :
    ¬ (Lazy.answer H expandA sl g n pk (.handoff 0 rq nm)
      ⟨{ State.empty with batches := [x], keys := [y] }, false, 0, fun _ => none⟩).Calls Sum.isRight 1 := by
  have ej : joined ({ State.empty with batches := [x], keys := [y] } : State p L) 0 = some ⟨x.run, x.task, ns⟩ := by
    simp [joined, hn]
  have eb : batchOf ({ State.empty with batches := [x], keys := [y] } : State p L) (.handoff 0 rq nm) = some ⟨x.run, x.task, ns⟩ := by
    simp only [batchOf, batchNamed, ej, Option.filter_some]
    exact if_pos (decide_eq_true ⟨0, ej⟩)
  have er : runOf ({ State.empty with batches := [x], keys := [y] } : State p L) (.handoff 0 rq nm) = some x.run := by
    simp [runOf, runNamed, hr]
  unfold Lazy.answer
  simp only [eb, er]
  exact fun h => absurd (show 1 ≤ 1 - 1 from (h.2 0).1) (by decide)
/-- **No read without a start.** A round 1 at a name that no process has joined reads no cell. -/
theorem idle_reads_none (g n : ℕ) (pk) (a : Name p) (j : Fin p.N) (out : Run p × Bytes × Sig) :
    (code H expandA sl g n ((fun _ => out) <$> call (R := Move.Reply) (.round1 a j [])) pk).Calls Sum.isRight 0 := by
  have eb : batchOf (State.empty : State p L) (.round1 a j []) = none := by simp [batchOf, batchNamed, joined, State.empty]
  have er : runOf (State.empty : State p L) (.round1 a j []) = none := by simp [runOf, runNamed, State.empty]
  refine Prog.Calls.map ?_
  rw [serve_map, serve_call]
  refine Prog.Calls.map ?_
  unfold Lazy.answer
  simp only [eb, er]
  exact via_reads _

/-- The simulator with no read: it answers each move on the table of two zero cells. -/
def blind (g n : ℕ) (𝒜 : Adversary p L) : Bare.Forger H expandA (Name p) L p.N := fun pk =>
  (·.1.2) <$> aside Oracle.law (𝒜.serve (simAnswer H expandA sl g n pk (Lazy.tableOf 0 0)) ⟨State.empty, false, 0, fun _ => none⟩)
/-- Holder `i` starts its key generation and deals. The adversary outputs `m₀` if the first value for helper `b` is zero, and else `m₁`. -/
def probe (i : Fin p.N) (r : Run p) (b : Fin p.M) (m₀ m₁ : Bytes) (σ : Sig) : Adversary p L := do
  let _ ← call (R := Move.Reply) (.keygen (.inr i) r)
  let v : List (List Fq) ← call (R := Move.Reply) (.deal (.inr 0) 0)
  pure (r, if (v.getD b []).headD 0 = 0 then m₀ else m₁, σ)

/-- The first value that the holder sends helper `b`, on the table `ω`. -/
def first (ω : Table p L) (i : Fin p.N) (r : Run p) (b : Fin p.M) : Fq :=
  (formsSent sl ω { (Proc.start (.inr i) r 0 (fun _ => 0, 0) : Proc p 1) with dealNamed := [0] } b).headD 0
theorem probe_run (hA : p.settingA = false) (hn : 0 < p.procs) {i : Fin p.N} (hi : i ∉ p.Cs) (r b m₀ m₁ σ g n pk) (ω : Table p L) :
    (·.1.2) <$> aside Oracle.law ((probe i r b m₀ m₁ σ).serve (simAnswer H expandA sl g n pk ω) ⟨State.empty, false, 0, fun _ => none⟩) =
      pure (if first sl ω i r b = 0 then m₀ else m₁, σ) := by
  have hc : ¬ Role.Bad (.inr i : Role p) ∧ (p.settingA = true → (Sum.inr i : Role p).isLeft = true) ∧
      ((State.empty : State p L).keyProc (.inr i) r).isNone = true ∧ (State.empty : State p L).keys.length < p.procs :=
    ⟨hi, by simp [hA], rfl, hn⟩
  have hg : ((List.finRange p.M).map (formsSent sl ω
      { (Proc.start (.inr i) r 0 (fun _ => 0, 0) : Proc p 1) with dealNamed := [0] })).getD b [] = formsSent sl ω
        { (Proc.start (.inr i) r 0 (fun _ => 0, 0) : Proc p 1) with dealNamed := [0] } b := by
    simp [List.getD_eq_getElem?_getD]
  simp only [probe, serve_seq, serve_call, simAnswer, simHost, answerWith, if_pos hc, serve_pure, map_pure, pure_bind]
  simp only [procStep, State.empty, List.nil_append, List.getElem?_cons_zero, Proc.start, and_self, if_true, serve_pure, map_pure,
    pure_bind, aside]
  simp only [Proc.start] at hg
  simp only [hg, first, Proc.start]
  rfl
theorem first_eq (ω : Table p L) {i : Fin p.N} (r : Run p) {b : Fin p.M} (hb : b ∉ formSeedsOf (.inr i : Role p)) (hb' : b ∉ p.Ch)
    (hd : 0 < L.ℓ * sl.d) (hz : ω.key r i = 0) (hs : ∀ c, ω.streams r (.inr ()) 0 (.inr i) (.inl c) 12 = 0) :
    first sl ω i r b = ω.streams r (.inr ()) 0 (.inr i) (.inl b) 20 := by
  obtain ⟨m, hm⟩ : ∃ m, L.ℓ * sl.d = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
  have hv : dealtValues sl ω r (.inr i) 0 = 0 := by
    simp only [dealtValues, keyValues, hz, Key.flat]
    split
    · simp [Key.Slots.coords]
    · rfl
  have hst (c : Fin p.M) : Proc.stream ω { (Proc.start (.inr i) r 0 (fun _ => 0, 0) : Proc p 1) with dealNamed := [0] } (.inr ()) 0
      (.inr i) (.inl c) (Deal.place .share 0) = 0 := by
    unfold Proc.stream
    split_ifs
    · rfl
    · rfl
    · exact hs c
  have hp : Deal.sharePoly (formSeedsOf (.inr i : Role p)) (dealtValues sl ω r (.inr i)) (fun c => Proc.stream ω
      { (Proc.start (.inr i) r 0 (fun _ => 0, 0) : Proc p 1) with dealNamed := [0] } (.inr ()) 0 (.inr i) (.inl c)) 0 = 0 := by
    unfold Deal.sharePoly
    refine (congrArg _ (funext fun o => ?_)).trans (LinearMap.map_zero _)
    cases o
    exacts [hv, hst _]
  simp only [first, formsSent, Deal.formSent, Proc.start, Role.helper, hb, reduceCtorEq, or_self, if_false, dealtCount, hm,
    List.range_succ_eq_map, List.flatMap_cons, Deal.forms, List.map_cons, List.cons_append, List.mapIdx_cons, List.headD_cons,
    Deal.formPoly] at hp ⊢
  rw [hp, Polynomial.eval_zero, zero_add]
  unfold Proc.stream
  rw [if_neg (by simp), if_neg (by simp [Role.Bad, hb'])]
  rfl

/-- **The reads are needed.** In setting B, with an honest holder and an honest helper that takes its points under pads, the
simulator with no read does not have the distribution of the written one. -/
theorem blind_differs (hp : p.Ok) (hA : p.settingA = false) (hn : 0 < p.procs) {i : Fin p.N} (hi : i ∉ p.Cs) (r : Run p)
    {b : Fin p.M} (hb : b ∉ formSeedsOf (.inr i : Role p)) (hb' : b ∉ p.Ch) (hd : 0 < L.ℓ * sl.d) {m₀ m₁ : Bytes} (hm : m₀ ≠ m₁)
    (σ : Sig) (g n : ℕ) (pk) : ¬ (blind H expandA sl g n (probe i r b m₀ m₁ σ) pk).Same
      (Engine.toBare H expandA sl g n (probe i r b m₀ m₁ σ) pk) := by
  intro e
  have hl : 2 ^ 60 ≤ p.len := hp.2.2.2.2.2.2.2.2.2
  let ω₁ : Table p L := (fun s => if s.2.2.2.2.2.val = 20 then 1 else 0, 0, 0)
  have h1 : first sl ω₁ i r b = 1 := by
    rw [first_eq sl ω₁ r hb hb' hd rfl fun c => by simp [Table.streams, ω₁]]
    simp only [Table.streams, ω₁]
    rw [dif_pos ⟨by norm_num, by omega⟩]
    rfl
  have h0 : first sl (Lazy.tableOf 0 0) i r b = 0 := by
    have z (a c x) : (Lazy.tableOf (0 : Seat p → Fq) (0 : Keys p L)).streams r (.inr ()) 0 a c x = 0 := by
      unfold Table.streams
      split
      · rcases a with a | a <;> rcases c with c | c <;> simp [Lazy.tableOf]
      · rfl
    rw [first_eq sl _ r hb hb' hd rfl fun c => z _ _ _, z]
  have eb : blind H expandA sl g n (probe i r b m₀ m₁ σ) pk = pure (m₀, σ) := by
    rw [blind, probe_run H expandA sl hA hn hi, if_pos h0]
  have et : Engine.toBare H expandA sl g n (probe i r b m₀ m₁ σ) pk =
      sample (unif (Table p L)) >>= fun ω => pure (if first sl ω i r b = 0 then m₀ else m₁, σ) := by
    refine congrArg (Prog.draw _) (funext fun ω => ?_)
    exact (bind_pure_comp _ _).trans (probe_run H expandA sl hA hn hi r b m₀ m₁ σ g n pk ω)
  rw [eb, et] at e
  have hR : ∀ x, Nonempty (BareR H expandA p L x) := by
    rintro (x | x)
    · exact Empty.elim x
    · cases x <;> infer_instance
  have law := e Unit (fun x _ => PMF.pure ((hR x).some, ())) ()
  have mem : ((m₁, σ), ()) ∈ (lawWith (fun x (_ : Unit) => PMF.pure ((hR x).some, ()))
      (sample (unif (Table p L)) >>= fun ω => pure (if first sl ω i r b = 0 then m₀ else m₁, σ) :
        Prog (BareQ H expandA p L) (BareR H expandA p L) _) ()).support := by
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨ω₁, PMF.mem_support_uniformOfFintype _, ?_⟩
    show _ ∈ (PMF.pure ((if first sl ω₁ i r b = 0 then m₀ else m₁, σ), ())).support
    rw [h1, if_neg one_ne_zero]
    simp
  rw [← law] at mem
  have : ((m₁, σ), ()) = ((m₀, σ), ()) := by simpa [lawWith] using mem
  exact hm (congrArg (·.1.1) this).symm
/-- The premises can be met: six helpers and one holder in setting B, with any lock field. -/
theorem blind_six {L : Layer.LockField} (sl : Key.Slots L) (hd : 0 < L.ℓ * sl.d) (σ : Sig) (g n : ℕ) (pk) :
    ¬ (blind H expandA sl g n (probe (p := six) 0 0 1 [] [0] σ) pk).Same
      (Engine.toBare H expandA sl g n (probe (p := six) 0 0 1 [] [0] σ) pk) :=
  blind_differs H expandA sl six_ok rfl (by decide) (by decide) 0 (by decide) (by decide) hd (by decide) σ g n pk
/-- Helper 0 of six, in a batch of one group that it has joined. -/
def joinedOne (pk : Rho × Vec 6 Fq) : Proc six six.κ := { (Proc.start (.inl 0) 0 1 pk : Proc six six.κ) with nonces := some 0 }
/-- The first value that it deals to helper 3, on the table `ω`. -/
def firstDealt {L : Layer.LockField} (ω : Table six L) (pk : Rho × Vec 6 Fq) (cnt : Deal.Count) : Fq :=
  (Deal.sent six.toGeometry cnt (Proc.streams ω { joinedOne pk with dealNamed := [0] } (.inl (1, 0)) 0) 0 3).headD 0
theorem firstDealt_eq {L : Layer.LockField} (b : Seat six → Fq) (k : Keys six L) (pk) (c : Fq) {cnt : Deal.Count} (hc : 0 < cnt.random)
    (hb : ∀ x, b x = if x.2.2.2.1.val = 6 then c else 0) : firstDealt (Lazy.tableOf b k) pk cnt = c := by
  obtain ⟨m, hm⟩ : ∃ m, Deal.dealings six.toGeometry cnt.random = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (show 0 < (cnt.random + 5 - 1) / 5 by omega)).symm⟩
  have hs (i j : Fin 6) (x : ℕ) (hx : x < 2 ^ 60) (hn : Lazy.Low x) :
      Proc.streams (Lazy.tableOf b k) { joinedOne pk with dealNamed := [0] } (.inl (1, 0)) 0 i j x = if x = 6 then c else 0 := by
    unfold Proc.streams Proc.stream
    rw [if_neg (by simp [Role.Bad]), if_neg (by simp [Role.Bad])]
    unfold Table.streams
    rw [dif_pos ⟨by norm_num, hx⟩]
    exact (dif_pos hn).trans (hb _)
  have h0 : Deal.randomPoly six.toGeometry (Proc.streams (Lazy.tableOf b k) { joinedOne pk with dealNamed := [0] } (.inl (1, 0)) 0)
      (0 : Fin 6) 0 = 0 := by
    unfold Deal.randomPoly
    refine (congrArg _ (funext fun j => ?_)).trans (LinearMap.map_zero _)
    exact (hs 0 j 0 (by norm_num) ⟨by decide, by decide⟩).trans (if_neg (by norm_num))
  unfold firstDealt Deal.sent
  rw [if_neg (by decide), if_neg (by decide), hm, List.range_succ_eq_map]
  simp only [List.map_cons, List.cons_append, List.mapIdx_cons, List.headD_cons, h0, Polynomial.eval_zero, zero_add]
  exact (hs 0 3 6 (by norm_num) (by rw [show 6 = Nat.pair 2 0 from rfl, Lazy.Low, Nat.unpair_pair]; decide)).trans (if_pos rfl)
theorem batch_deal {g : Geometry} {α : Type} (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) {n m : ℕ} (τ τ' : ℕ → Fq) (c : Circ g.κ Fq α)
    (h : ¬ 2 ^ 24 < n + m) : ∃ k, (batch g pub n m τ τ' c).run [] = .deal n m k := ⟨_, if_neg h⟩
theorem signAt_nil (ω : Table p L) (x : Proc p p.κ) {j ns} (hj : x.party = .inl j) (hn : x.nonces = some ns)
    (h : ¬ 2 ^ 24 < x.task.val * Circuit.size p.κ + x.task.val * Circuit.shows p.κ) :
    ∃ c, x.signAt expandA ω [] = .deal (x.task.val * Circuit.size p.κ) (x.task.val * Circuit.shows p.κ) c := by
  unfold Proc.signAt Proc.signPlan
  rw [hj, hn]
  exact batch_deal _ _ _ _ h
/-- **A batch's cell is needed.** The helper's dealing sends other values on two cells of its batch. -/
theorem batch_needed {L : Layer.LockField} (sl : Key.Slots L) (g n : ℕ) (pk pk') (k : Keys six L) :
    let z : SimState six L := ⟨{ State.empty with batches := [joinedOne pk'] }, false, 0, fun _ => none⟩
    ∃ b b', simAnswer H expandA sl g n pk (Lazy.tableOf b k) (.deal (.inl 0) 0) z ≠
      simAnswer H expandA sl g n pk (Lazy.tableOf b' k) (.deal (.inl 0) 0) z := by
  intro z
  obtain ⟨r, m, hr, node⟩ : ∃ r m, 0 < r ∧ ∀ ω : Table six L, ∃ c, (joinedOne pk').signAt expandA ω [] = .deal r m c := by
    refine ⟨_, _, ?_, fun ω => signAt_nil expandA ω (joinedOne pk') rfl rfl ?_⟩ <;>
      simp only [Circuit.size_eq, Circuit.shows_eq, show (joinedOne pk').task.val = 1 from rfl] <;> decide
  have run (ω : Table six L) : (fun y => (y.1.getD 3 []).headD 0) <$> simAnswer H expandA sl g n pk ω (.deal (.inl 0) 0) z =
      pure (firstDealt ω pk' ⟨r, m⟩) := by
    obtain ⟨c, hc⟩ := node ω
    simp only [simAnswer, simHost, answerWith, procStep, z, List.getElem?_cons_zero]
    show _ <$> _ <$> Prog.serve _ (_ <$> stepPlan _ _ _ _ ((joinedOne pk').signAt expandA ω []) _ _ _) _ = _
    rw [hc]
    simp only [stepPlan, joinedOne, Proc.start, Bool.false_eq_true, if_false, map_pure, serve_pure, firstDealt, List.nil_append,
      List.length_nil]
    simp [List.getD_eq_getElem?_getD]
  refine ⟨fun x => if x.2.2.2.1.val = 6 then 0 else 0, fun x => if x.2.2.2.1.val = 6 then 1 else 0, fun e => ?_⟩
  have := (run _).symm.trans ((congrArg _ e).trans (run _))
  rw [firstDealt_eq _ k pk' 0 hr fun _ => rfl, firstDealt_eq _ k pk' 1 hr fun _ => rfl] at this
  exact zero_ne_one (Prog.ret.inj this)
end GyreHelped.Engine.Witness.Lazy
