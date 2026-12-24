import Refine.Graupel.Witness.Controls
import Refine.Graupel.Proof.Game
import Refine.Graupel.Proof.Respond
/-! # A machine of the game runs through a batch and two requests -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Finset Function
open Deployment (vector after)
namespace Machine

theorem after_of {D : Deployment} {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome}
    {y : α} (h : call = .ok (.Ok y)) : after call f e = f y := by
  have hx : ∃ y, call = .ok (.Ok y) := ⟨y, h⟩
  rw [after, dif_pos hx]
  exact congrArg f (core.result.Result.Ok.inj (GraupelFhe.ok_inj hx.choose_spec h))
theorem vector_of {y : Bytes} (h : y.length ≤ 2 ^ 31) : ∃ v, vector y = some v ∧ bytes v.val = y :=
  ⟨_, dif_pos (by have := usize_big; omega), by simp⟩
theorem vector_slice (x : Slice U8) (h : x.length ≤ 2 ^ 31) : ∃ v, vector (bytes x.val) = some v ∧ v.deref = x :=
  let ⟨v, hv, e⟩ := vector_of (y := bytes x.val) (by rwa [bytes_length])
  ⟨v, hv, Slice.ext _ _ ((deref_val v).trans (bytes_inj.1 e))⟩

variable {D : Deployment} {X : Ext} {seed : Seed} {m : D.Machine} {r : ℕ} {l : List (ℕ × (Command types ⊕ Option Bytes))}
  {x : Slice U8}
theorem start {t k st y} (hr : m.run r = .idle) (hk : m.share = some k) (hx : bytes x.val = taskBytes m.handle t)
    (hl : x.length ≤ 2 ^ 31) (e : @party.start X _ k (D.load m.table) x (arr 48#usize seed) = .ok (.Ok (st, y)))
    (h : D.Answers X seed l { m with run := update m.run r (.committed st) }) :
    D.Answers X seed ((r, .inl (.other (.inl t))) :: l) m := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  simp only [Deployment.Answers, Deployment.step, hr, hk, ← hx, hv, after_of e]
  exact ⟨rfl, by simpa only [hk] using h⟩
theorem open_coin {st st' y} (hr : m.run r = .committed st) (hl : x.length ≤ 2 ^ 31)
    (e : party.CoinCommitted.open_coin st x = .ok (.Ok (st', y)))
    (h : D.Answers X seed l { m with run := update m.run r (.opened st') }) :
    D.Answers X seed ((r, .inr (some (bytes x.val))) :: l) m := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  simp only [Deployment.Answers, Deployment.step, hr, hv, after_of e]
  exact ⟨rfl, h⟩
theorem commit_nonces {st st' y} (hr : m.run r = .opened st) (hl : x.length ≤ 2 ^ 31) (fresh : ∀ rid, m.batch rid = none)
    (e : @party.CoinOpened.commit_nonces X _ _ _ D.I st (D.load m.table) x = .ok (.Ok (st', y)))
    (h : D.Answers X seed l { m with run := update m.run r (.bound st'), batch := update m.batch (dig st'.batch) (some none) }) :
    D.Answers X seed ((r, .inr (some (bytes x.val))) :: l) m := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  simp only [Deployment.Answers, Deployment.step, hr, hv, after_of e, fresh, if_true]
  exact ⟨rfl, h⟩
theorem finish {st b} (hr : m.run r = .bound st) (hl : x.length ≤ 2 ^ 31)
    (e : @party.NoncesCommitted.finish X _ _ _ D.I st x = .ok (.Ok b))
    (h : D.Answers X seed l { m with run := update m.run r .idle, batch := update m.batch (dig b.id) (some (some b)) }) :
    D.Answers X seed ((r, .inr (some (bytes x.val))) :: l) m := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  simp only [Deployment.Answers, Deployment.step, hr, hv, after_of e]
  exact ⟨rfl, h⟩
theorem open_w {b st y rid S I msg v s f} (hr : m.run r = .idle) (hb : m.batch rid = some (some b))
    (hv : vector (requestBytes rid I) = some v) (hs : vector (numbers S) = some s) (hf : vector msg = some f)
    (e : @party.Batch.open_w X _ _ _ D.I b v.deref ⟨arr 64#usize m.handle, s, f⟩ = .ok (.Ok (st, y)))
    (h : D.Answers X seed l { m with run := update m.run r (.requested st), batch := update m.batch rid (some none) }) :
    D.Answers X seed ((r, .inl (.sign ⟨⟨m.table.pk, committee D.T D.N⟩, S, msg, .inr (rid, I)⟩)) :: l) m := by
  simp only [Deployment.Answers, Deployment.step, hr, hb, hv, hs, hf, after_of e, if_true]
  exact ⟨rfl, h⟩
theorem share {st st' y} (hr : m.run r = .requested st) (hl : x.length ≤ 2 ^ 31)
    (e : @party.WOpened.share_statistic X _ _ _ D.I st (D.load m.table) x = .ok (.Ok (st', y)))
    (h : D.Answers X seed l { m with run := update m.run r (.told st') }) :
    D.Answers X seed ((r, .inr (some (bytes x.val))) :: l) m := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  simp only [Deployment.Answers, Deployment.step, hr, hv, after_of e]
  exact ⟨rfl, h⟩
theorem respond {st b y} (hr : m.run r = .told st) (hl : x.length ≤ 2 ^ 31)
    (e : @party.StatisticShared.respond X _ _ _ D.I st (D.load m.table) x = .ok (.Ok (b, y)))
    (h : D.Answers X seed l { m with run := update m.run r .idle, batch := update m.batch (dig b.id) (some (some b)) }) :
    D.Answers X seed ((r, .inr (some (bytes x.val))) :: l) m := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  simp only [Deployment.Answers, Deployment.step, hr, hv, after_of e]
  exact ⟨rfl, h⟩

/-- W1 on one attempt, with the values that the machine forms. -/
theorem opens (hP : Parties) (C : Setting) (s : State C.E) (r : ℕ) (hs : s.secrets = C.p)
    (b : party.Batch C.Eng C.Blk C.Att) {t view bodies kept} (hr : s.run r = .idle)
    (hb : s.batch (dig b.id) = some (.ready t view bodies kept)) (hready : C.Ready b (s.batch (dig b.id)))
    (a : Attempt) (ha : (kept a).isSome) (msg : Bytes) (hm : msg.length ≤ 2 ^ 31)
    (hk : msg.head? = some 255 → msg = C.file) :
    let y := C.step s r (.sign t.signers (dig b.id) {a} msg)
    ∃ v u f st m, vector (requestBytes (dig b.id) {a}) = some v ∧ vector (numbers t.signers) = some u ∧ vector msg = some f ∧
      @party.Batch.open_w C.X _ _ _ C.I b v.deref ⟨arr 64#usize C.p.handle, u, f⟩ = .ok (.Ok (st, m)) ∧
      C.Requested st (y.2.run r) (y.2.batch (dig b.id)) := by
  intro y
  have hy := step_sign C s r hs hr hb t.signers {a} msg
  rw [if_pos ⟨rfl, by simp, by simpa using ha⟩] at hy
  obtain ⟨v, hv, ev⟩ := vector_of (y := requestBytes (dig b.id) {a}) (by simp [requestBytes, attemptBytes_length])
  obtain ⟨u, hu, eu⟩ := vector_of (y := numbers t.signers) (by rw [numbers_length]; have := card_le t.signers; omega)
  obtain ⟨f, hf, ef⟩ := vector_of hm
  have big := usize_big
  obtain ⟨out, e, ho⟩ := ok_of ((hP C s r hs).2.2.2.2.1 b v.deref ⟨arr 64#usize C.p.handle, u, f⟩ t view bodies kept hr hb hready
    (by show f.val.length + 64 ≤ _; rw [← bytes_length, ef]; omega) |>.1 t.signers {a}
    ⟨by rw [deref_val, ev], fixed_arr 64#usize C.p.handle, eu, by rw [ef]; exact hk⟩)
  simp only [ef] at ho
  rcases out with ⟨st, m⟩ | e'
  · exact ⟨v, u, f, st, m, hv, hu, hf, e, ho.2.2⟩
  · exfalso; have := ho.1; rw [hy] at this; simp at this
end Machine
open Machine

theorem serves (hP : Parties) : Serves := by
  refine ⟨fun D O p t seed ⟨hT, hN, hA, hh, h1, h2, h3, pass⟩ => ?_, deployment, lucky, secrets lucky, task, rfl, rfl, rfl, rfl,
    (by decide : 0 ∈ task.signers), (by decide : 2 ≤ #task.signers), (by decide : ∀ j ∈ task.signers, j.val < 3), passes _⟩
  have hi := h3 _ h1
  let C := D.setting O p ⟨hT, hN, hA⟩ hi
  obtain ⟨hk, ht⟩ : C.HoldsShare (D.store p) ∧ (D.store p).group.table = C.table.hash := D.stored O p hT hN hi hA hh
  have h1 : C.p.id ∈ t.signers := h1
  have hS := card_le t.signers
  have hx := t.extra.2
  have hH : t.Has 0 := by show 0 < 7 * (t.extra.val + 1); omega
  have hH1 : t.Has 1 := by show 1 < 7 * (t.extra.val + 1); omega
  let s₀ := first C
  obtain ⟨st₁, m₁, e₁, -, c₁⟩ := start_ok C s₀ 0 hP _ t (arr 48#usize seed) rfl rfl hk ht h1 (hT ▸ h2) (hN ▸ h3)
  rw [step_start C s₀ 0 rfl rfl, if_pos ⟨h1, hT ▸ h2, hN ▸ h3⟩] at c₁
  generalize fixed 48 (arr 48#usize seed).val = string at c₁
  set tid := C.F.hash (.task C.p.handle t)
  set o := C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .coinOpener ⟨tid, 0, 0⟩)
  set s₁ := s₀.put 0 (.coinCommitted t string tid o (C.O (.coinCommit tid C.p.id o)).1)
  obtain ⟨x₂, st₂, m₂, e₂, b₂, -, c₂⟩ := open_coin_ok C s₁ 0 hP rfl (t := t) (string := string) (tid := tid) (o := o)
    (by simp [s₁]) h1 st₁ (by simpa [s₁] using c₁)
  have l₂ : x₂.length ≤ 2 ^ 31 := by
    rw [Slice.length, ← bytes_length, b₂, row_length, entries_length (on_commitments C t tid o)]; omega
  rw [step_coinCommitments C s₁ 0 rfl (t := t) (string := string) (tid := tid) (o := o)
    (c := (C.O (.coinCommit tid C.p.id o)).1) (by simp [s₁]) (commitments C t tid o),
    if_pos ⟨on_commitments C t tid o, by simp [commitments, openers, h1]⟩] at c₂
  set s₂ := s₁.put 0 (.coinOpened t string tid o (commitments C t tid o))
  have r₂ : s₂.run 0 = .coinOpened t string tid o (commitments C t tid o) := by simp [s₂]
  have c₂ : C.Opened st₂ (s₂.run 0) := by simpa [s₂] using c₂
  obtain ⟨x₃, st₃, m₃, kept, e₃, -, hk₃, hc₃, c₃⟩ := commit_nonces_ok C s₂ 0 hP rfl h1 r₂ pass (fun _ => rfl) st₂ c₂
  have l₃ : x₃.length ≤ 2 ^ 31 := by
    by_contra h
    simpa [e₃] using ((hP C s₂ 0 rfl).2.2.1 st₂ x₃ _ _ _ _ _ r₂ c₂).2 (by omega)
  set rid := dig st₃.batch
  set s₃ := (s₂.put 0 (.bound rid)).store rid (.committed t kept)
  obtain ⟨x₄, b₄, e₄, hid, -, c₄⟩ := finish_ok C s₃ 0 hP rfl h1 st₃ (by simp [s₃, rid]) (by simp [s₃, rid]) hk₃ c₃
  have l₄ : x₄.length ≤ 2 ^ 31 := by
    by_contra h
    have : 7 * (t.extra.val + 1) * (64 * #t.signers + 2688) ≤ 56 * (64 * 128 + 2688) := Nat.mul_le_mul (by omega) (by omega)
    simpa [e₄] using ((hP C s₃ 0 rfl).2.2.2.1 st₃ x₄ t kept (by simp [s₃, rid]) (by simp [s₃, rid])
      (by simpa [s₃, rid] using c₃)).2 (by omega)
  have hrid : dig b₄.id = rid := by rw [hid]
  set B := bodies C t rid kept
  set keptR : ByAttempt (Kept C.E) := fun a => (kept a).map (·.1)
  set s₄ := (s₃.put 0 .idle).store rid (.ready t (C.F.hash (.bodies rid B)) B keptR)
  have hb₄ : s₄.batch (dig b₄.id) = some (.ready t (C.F.hash (.bodies rid B)) B keptR) := by simp [s₄, hrid]
  have r₄ : s₄.run 1 = .idle := by simp [s₄, s₃, s₂, s₁, s₀, first, State.put, State.store]
  have h0 : (kept 0).isSome := (hk₃ 0).2 hH
  obtain ⟨v₅, u₅, f₅, st₅, m₅, hv₅, hu₅, hf₅, e₅, c₅⟩ := opens hP C s₄ 1 rfl b₄ r₄ hb₄ (by rw [hb₄]; exact c₄) 0
    (by simpa [keptR] using h0) (formatted [] []) (by simp [formatted]) (fun e => by simp [formatted] at e)
  have y₅ := step_sign C s₄ 1 rfl r₄ hb₄ t.signers {0} (formatted [] [])
  rw [if_pos ⟨rfl, by simp, by simpa [keptR] using h0⟩] at y₅
  rw [hrid] at hv₅ c₅ y₅
  set s₅ := (C.step s₄ 1 (.sign t.signers rid {0} (formatted [] []))).2
  set μ := take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ formatted [] [])))
  set view₅ := C.F.hash (.request (C.F.hash (.bodies rid B)) {0} μ)
  set taken : ByAttempt (Kept C.E) := fun a => if a ∈ ({0} : Finset Attempt) then keptR a else none
  set left : ByAttempt (Kept C.E) := fun a => if a ∈ ({0} : Finset Attempt) then none else keptR a
  have hr₅ : s₅.run 1 = .opened t rid view₅ μ B taken := by rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [view₅]
  have hb₅ : s₅.batch rid = some (.ready t (C.F.hash (.bodies rid B)) B left) := by
    rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [left]
  have hs₅ : s₅.secrets = C.p := by rw [show s₅ = _ from congrArg Prod.snd y₅]; rfl
  have r₅ : s₅.run 2 = .idle := by
    rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [s₄, s₃, s₂, s₁, s₀, first, State.put, State.store]
  have hopen : ∀ a ∈ support taken, Share.Opens C rid B (wOpeners C t taken) a := by
    intro a ha j v hv
    have ha0 : a = 0 := by by_contra h; simp [support, taken, h] at ha
    subst ha0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h0
    by_cases hj : j = C.p.id
    · subst hj
      simp [wOpeners, taken, keptR, hw, h1] at hv
      subst hv
      simp [B, bodies, h1, hw, hH, hc₃ 0 w (by simp [hw])]
    · by_cases hjS : j ∈ t.signers
      · simp [wOpeners, taken, keptR, hw, hjS, hj] at hv
        subst hv
        simp [B, bodies, hjS, hj, hH]
      · simp [wOpeners, hjS] at hv
  obtain ⟨x₆, st₆, m₆, e₆, c₆, y₆⟩ := share_ok C s₅ 1 hP hs₅ st₅ hr₅ hb₅ c₅ (shaped_bodies C t _ kept) (fun a v hv => by
    by_cases ha : a = 0
    · subst ha; exact hH
    · simp [taken, ha] at hv) h1 hopen
  have l₆ : x₆.length ≤ 2 ^ 31 := by
    by_contra h
    have : #(support taken) ≤ 56 := by simpa using (support taken).card_le_univ
    have : 48 * #(support taken) * #t.signers ≤ 48 * 56 * 128 := Nat.mul_le_mul (by omega) hS
    simpa [e₆] using ((hP C s₅ 1 hs₅).2.2.2.2.2.1 st₅ x₆ _ _ _ _ _ _ hr₅ c₅).2 (by omega)
  generalize (C.step s₅ 1 (.openers (wOpeners C t taken))).2 = s₆ at c₆ y₆
  generalize Share.live C t rid μ B taken (wOpeners C t taken) = live at y₆
  generalize C.F.hash (.openers view₅ (wOpeners C t taken)) = view₆ at y₆
  have hs₆ : s₆.secrets = C.p := by rw [y₆]; exact hs₅
  have hr₆ : s₆.run 1 = .told t rid view₆ live := by rw [y₆]; exact put_run ..
  have hb₆ : s₆.batch rid = some (.ready t (C.F.hash (.bodies rid B)) B left) := by rw [y₆]; exact hb₅
  let v : ByAttempt (Fin P4) := fun a => (live a).map fun _ => 0
  have hv : On (fun a => (live a).isSome) v := fun a => by simp [v]
  let x₇ := slice (valuesBytes v) (fits (values_length_le v))
  obtain ⟨out, e₇, b₇, m₇, rfl, -, id₇, c₇⟩ :=
    ok_of ((hP C s₆ 1 hs₆).2.2.2.2.2.2.1 st₆ x₇ t rid _ live hr₆ c₆ |>.1 v hv (bytes_slice _ _))
  have l₇ : x₇.length ≤ 2 ^ 31 := by
    rw [Slice.length, ← bytes_length, bytes_slice, valuesBytes, Prepared.flat_length _ _ 5 fun a _ => Prepared.pack_v _]
    have : (entries v).length ≤ 56 := (List.length_filterMap_le _ _).trans (by simp)
    omega
  rw [Respond.step_values C s₆ 1 hs₆ v hr₆ hb₆ hv] at c₇
  obtain ⟨v₈, u₈, f₈, st₈, m₈, hv₈, hu₈, hf₈, e₈, -⟩ := opens hP C (s₆.put 1 .idle) 2 hs₆ b₇
    (by rw [y₆]; simpa [State.put] using r₅) (id₇ ▸ hb₆) (id₇ ▸ c₇) 1
    (by simpa [left, keptR] using (hk₃ 1).2 hH1) (formatted [] [0]) (by simp [formatted]) (fun e => by simp [formatted] at e)
  rw [id₇] at hv₈
  have l₁ : (slice (taskBytes C.p.handle t) (fits (taskBytes_length _ _))).length ≤ 2 ^ 31 := by
    rw [Slice.length, ← bytes_length, bytes_slice]
    simp only [taskBytes, List.length_append, List.length_ofFn, List.length_singleton, numbers_length]; omega
  exact ⟨rid, _, _, _, _, _, start rfl (if_pos hi) (bytes_slice _ _) l₁ e₁ <| open_coin (by simp) l₂ e₂ <|
    commit_nonces (by simp) l₃ (fun _ => rfl) e₃ <| finish (by simp) l₄ e₄ <|
    open_w (m := { D.machine p with run := _, batch := _ }) (by simp [Deployment.machine]) (by simp [hrid]) hv₅ hu₅ hf₅ e₅ <|
    share (by simp) l₆ e₆ <| respond (by simp) l₇ e₇ <|
    open_w (m := { D.machine p with run := _, batch := _ }) (by simp [Deployment.machine]) (by simp [id₇]) hv₈ hu₈ hf₈ e₈ trivial⟩
end Refine.Graupel.Witness
