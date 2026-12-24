import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyLog
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits Result typed auditStep wordsOf)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {X : Tables} {k : Kit G} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G}
  {p : PreCommit G (PrepResult G)} {log : List Point} {key : KeyInfo} {nu dr task : Bytes} {D : RunState G} {s : Session G} {F : Round G} {n fuel : ℕ}
  {c : Party G → ℕ} {e : Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G}

def zsOf (κ : PrepResult G) (D : RunState G) : RunState G :=
  let zs (τ : ℕ) : Vec 5 Fq := (κ.revealed τ).elim 0 fun x k => D.dy (2816 * candidateOf D.l.task D.drawn τ + k) + (rounded D.l.task (if D.l.task.slots = 0 then x else D.nx τ) 0).1 k
  { D with zs := zs }
def loadOf (κ : PrepResult G) (D : RunState G) : PostCommit G ReadyBatch := openMaskedKey D.l.task D.l.party D.key
  (MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD 3 {}).common.drop (Form.size [(false, 3136 * D.l.task.attempts)]))) κ.revealed
def tailB : Last (PrepResult G) → AtRunState G (Last ReadyBatch)
  | .done κ => do
    modify (zsOf κ)
    let D ← get
    let (n, sums) := if D.l.task.slots = 0 then (3, 3136) else (6, 256)
    let word := MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD n {}).common.drop (Form.size [(false, sums * D.l.task.attempts)]))
    modify fun D => if D.l.task.slots = 0 then D else { D with l := { D.l with task := D.l.task.afterCommit, n := 17 }, kept := true }
    lateP role 0 serve (openMaskedKey D.l.task.afterCommit D.l.party D.key word κ.revealed)
  | _ => up (halt .fail)
def stepsFrom (p : PreCommit G (PrepResult G)) (D : RunState G) : Prg (Ended G) := (earlyP role p >>= tailB).run D >>= readied
theorem job_batch (D : RunState G) : (Job.batch D).run = stepsFrom (D.l.task.plan.party D.l.task D.l.party) D := by
  simp only [Job.run, stepsFrom, batchRun, StateT.run_bind, StateT.run_get, pure_bind]
  congr 2
def goOn (x : Outgoing G (PartyState G)) (f : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) :
    Last (Broadcast G × (Party G → Vals)) → AtRunState G (Last ReadyBatch)
  | .last m => tailB (.last m)
  | .done (r, l) => RunState.after x.lists x.spread >>= fun _ => earlyP role (f r l) >>= tailB
theorem steps_send (x f) (D : RunState G) : stepsFrom (.send x f) D = (RunState.oneRound x.spread x.step >>= goOn x f).run D >>= readied := by
  simp only [stepsFrom, earlyP, LawfulMonad.bind_assoc, StateT.run_bind, StateT.run_get, pure_bind, runState_send, runState_after]
  congr 1; funext y; rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> simp [goOn]
theorem steps_done (κ) (D : RunState G) (hb : Plain D.l.task) : stepsFrom (.done κ) D = (lateP role 0 serve (loadOf κ (zsOf κ D))).run (zsOf κ D) >>= readied := by
  have e : (zsOf κ D).l.task = D.l.task := rfl
  simp [stepsFrom, earlyP, tailB, loadOf, e, hb.k, hb.after]

def wordingOn (key : KeyInfo) (nu dr : Bytes) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) : ByteBlame.Coordinator G Bytes :=
  if l.n = 1 then pure nu else if l.n = 2 then pure dr else if l.n = 3 then
  (fun A => MoulinMajority.pack [(true, 1536 * l.task.attempts)] (ofQ fun k => nth (imageOf A (after (2816 * candidateOf l.task r (k / 1536)) ((typed l.task h).roundingSum l.task))) (k % 1536))) <$>
    ByteBlame.oracles (call (Box.Ora.a key.rho)) else pure []
theorem evals_wording (r) : Evals X (wordingOn key nu dr l h r) (wordAt X key nu dr l h r) := by
  unfold wordingOn wordAt
  split_ifs
  · exact evals_pure _
  · exact evals_pure _
  · generalize RoundLog.roundingSum l.task (typed l.task h) = y
    exact Evals.map (fun A : Mat => MoulinMajority.pack [(true, 1536 * l.task.attempts)] (ofQ fun k =>
      nth (imageOf A (after (2816 * candidateOf l.task r (k / 1536)) y)) (k % 1536))) (evals_ora (.a key.rho))
  · exact evals_pure _
theorem earlyOn_send (hb : Plain l.task) (x f v r) : coordBeforeCommitOn key task nu dr (.send x f) l h v r c =
    ByteBlame.gather l v (l.n = 0) (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) >>= fun y =>
      let z := ByteBlame.sortMessages l y.1 (Road.Fits l); let c := if l.n = 0 then y.2 else c; let M := wordsOf l y.1
      if z.Nonempty then pure (.inl z) else wordingOn key nu dr l h r >>= fun word => taking l (ByteBlame.formReply l M word) >>= fun u =>
        let h' : ByteBlame.RoundLog G := h ++ [(l, M, ByteBlame.formReply l M word, u.2.1)]
        let p := coordBeforeCommitOn key task nu dr (f u.2.1 u.2.1.list) u.1 h' (ByteBlame.formReply l M word) u.2.1 c
        if l.n = 3 then auditStep l h h' M r c p else p := by
  rw [coordBeforeCommitOn]
  congr 1
  funext ⟨w, at'⟩
  refine if_congr Iff.rfl rfl ?_
  simp only [hb.formed, hb.k, hb.squared, not_true, and_false, if_false, if_true, ne_eq, zero_mul]
  rw [wordingOn, apply_ite (fun p : ByteBlame.Coordinator G Bytes => p >>= _), apply_ite (fun p : ByteBlame.Coordinator G Bytes => p >>= _),
    apply_ite (fun p : ByteBlame.Coordinator G Bytes => p >>= _)]
  rfl
def gameEnd (t : MoulinMajority.Task G) (i : Party G) (key : KeyInfo) (n : ℕ) (e : Result G) : ByteBlame.Coordinator G (Option (Finding G) × Bool × List Bytes) := do
  let .inr (κ, l, h, c) := e | pure (e.getLeft?, false, [])
  let v := h.getLast?.elim {} (·.2.2.1)
  (fun y => (y.1, y.2, [l.sid])) <$> do
    match ← ByteBlame.coordAfterCommit t.partyList (openMaskedKey t i key (h[3]?.elim 0 (·.2.2.2.word)) κ.revealed) l v (fun j => .reply (c j) v.common (v.own j)) false false c none with
    | .inr (some p, l, c) => ByteBlame.signingSessions l t.partyList c n p false
    | y => pure (y.getLeft?, false)
def hostEnd (k : Kit G) (t : MoulinMajority.Task G) (i : Party G) (key : KeyInfo) (n : ℕ) (y : RoundsEnd G (Session G)) : Host G ((Option Told × Bool) × List Bytes) :=
  (·, y.2.2) <$> beyond ofModel t i (model k.K key) y.1 y.2.1 n
def Agree (X : Tables) (t : MoulinMajority.Task G) (parts : List Bytes) (_ : List Point) (y : (Option Told × Bool) × List Bytes)
    (z : Option (Finding G) × Bool × List Bytes) : Prop := Alike t y.1.1 z.1 ∧ y.1.2 = z.2.1 ∧
  z.2.2 = if y.2.length < 17 then [] else [X.hashed "rid" (parts ++ sixties (y.2.headD []))]
theorem agree_found (hb : Plain t) {y z past} (is : Told.As y t.f t.partyList z) (short : past.length < 17) :
    Trk X log (hostEnd k t i key n (.inl y, c, past)) (gameEnd t i key n (.inl z)) (Agree X t parts) :=
  trk_pure ⟨.some (by rwa [partiesFor, hb.after, ite_self]), rfl, (if_pos short).symm⟩

structure Lands (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (parts : List Bytes) (h : ByteBlame.RoundLog G)
    (e : Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G) (s : Session G) (F : Round G) : Prop where
  (task : s.t = t) (live : s.live = true) (round : s.round = none) (done : s.done = none) (ready : s.ready = none) (last : s.last = false)
  (opened : s.opened = h.length + 1) (inquiry : s.inquiry = none) (found : s.found = {}) (noted : s.noted = []) (failed : s.failed = false)
  (whole : s.whole = s.t) (cargo : F.b.cargo t F.m = cargoAt t e) (own : ∀ j, F.b.own t F.m j = e.2.2.1.own j) (off : ∀ j ∉ t.parties, e.2.2.1.own j = [])
  (said : e.2.2.1.said = fun _ => none)
  (log : (h.length < 16 → ∃ L, (landing s F).log = some L ∧ Keeps X log t parts (h ++ [e]) L) ∧ (16 ≤ h.length → s.log = none))
abbrev hostLand (k : Kit G) (t : MoulinMajority.Task G) (i : Party G) (key : KeyInfo) (n fuel : ℕ) (s : Session G) (F : Round G) (c : Party G → ℕ)
    (past : List Bytes) : Host G ((Option Told × Bool) × List Bytes) :=
  ofModel (s.land F) >>= fun y => onward ofModel t i (model k.K key).run (fun s v => rounds ofModel t i (model k.K key).run fuel s v
    (fun j => .reply (c j) v.common (v.own j)) false c) [y.1] y.2 c past >>= hostEnd k t i key n
abbrev Goes (X : Tables) (t : MoulinMajority.Task G) (e : Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G) (s : Session G)
    (ρ : Prg (Ended G)) : Prop := Rest X s.job.run ((s.tape ++ [cargoAt t e]).map Cargo.got) ρ
abbrev Checked (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G)
    (e : Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G) (s : Session G) : Prop :=
  ∀ l', asked X s.job.run.run (taped ((s.tape ++ [cargoAt t e]).map Cargo.got)) ⊆ l' → log ⊆ l' → Audited X l' t (h ++ [e])
theorem keeps_whole (hb : Plain t) (S : Stood X t i parts h l p) (two : 2 ≤ h.length) {L} (K : Keeps X log t parts h L) : L.Whole t := by
  have len := K.sent.length_eq
  obtain ⟨e, he⟩ : ∃ e, h[0]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨by omega, .inl (by rw [K.commons, List.length_map, len]), by rw [K.commons, K.privates, List.length_map, List.length_map], ?_, by
    rw [K.told, List.take_of_length_le (by simpa using two)]; simp [Task.partyList], K.deal two⟩
  obtain ⟨rfl, n, tr, fit', word, -, ev, -⟩ := S.each _ _ he
  obtain ⟨a, b⟩ := nonces_eq (word := word) hb tr fit' n
  rw [K.commons, List.headD_eq_head?_getD, List.head?_map, List.head?_eq_getElem?, he, Option.map_some, Option.getD_some, ev, a,
    List.length_flatten, List.map_congr_left b]
  simp [Task.partyList, mul_comm, Function.comp_def]
theorem ending_at (E : Ending) (ok : Indexed k t i) (C : Chron X (first t i parts) h l p) (a : 3 ≤ h.length) (b : h.length ≤ 16) {L}
    (K : Keeps X log t parts h L) (au : Audited X log t h) {l' : Link G} (e1 : l'.task = t) (e2 : l'.sid = l.sid) (e3 : l'.ditherSalt = l.ditherSalt)
    (st : s.t = t) (inq : s.inquiry = some { log := L }) {past} (short : past.length < 17) :
    Trk X log (ended ofModel t i (Session.calls k.K fun _ h => some h) s c >>= fun y => hostEnd k t i key n (.inl y, c, past))
      (ByteBlame.RoundLog.discloseAndReplay l' h c >>= fun y => gameEnd t i key n (.inl y)) (Agree X t parts) :=
  Trk.bind (E G k X (Session G) (fun _ h => some h) t i parts h l p l' L s c log ok C a b (K.records (by omega)) au e1 e2 e3 st inq)
    fun _ _ _ _ is => agree_found ok.kind2 is short
variable (ok : Indexed k t i) (A : Lands X log t parts h e s F)
include ok A
theorem lands_fail (E : Ending) (C : Chron X (first t i parts) (h ++ [e]) l p) (a : 2 ≤ h.length) (b : h.length < 16)
    (R : Goes X t e s (halt .fail)) (au : Checked X log t h e s) {l' : Link G} (e1 : l'.task = t) (e2 : l'.sid = l.sid) (e3 : l'.ditherSalt = l.ditherSalt) :
    Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common)))
      (ByteBlame.RoundLog.discloseAndReplay l' (h ++ [e]) c >>= fun y => gameEnd t i key n (.inl y)) (Agree X t parts) := by
  obtain ⟨L, hL, K⟩ := A.log.1 b
  obtain rfl := A.task
  have R' := R; rw [Goes, ← A.cargo] at R'
  have run := runOn_halt (s := landing s F) (c := some _) A.live (by simp [A.found]) R'
  refine Trk.call (land_fail ok.kind2 A.live run fun L' m _ => ?_) (onward_error ok.kind2 ?_)
  · cases hL.symm.trans m
    exact keeps_whole ok.kind2 (stood ok.kind2 C) (by simp; omega) K
  · refine ending_at E ok C (by simp; omega) (by simp; omega) (K.mono (List.subset_append_right _ _))
      (au _ (by rw [← A.cargo]; exact List.subset_append_left _ _) (List.subset_append_right _ _)) e1 e2 e3 (by rfl) ?_
      (show (h.map (·.2.2.1.common)).length < 17 by simp; omega)
    show Option.map _ (Option.filter _ (landing s F).log) = _
    rw [hL, Option.filter_some, if_pos (by simp [A.opened, A.found]; omega)]; rfl
theorem lands_names (b : h.length < 16) {names : List (Party G)} (sub : names.Sublist t.partyList) (ne : names ≠ [])
    (R : Goes X t e s (found { blamed := names.map G.point })) :
    Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common))) (gameEnd t i key n (.inl { blamed := names })) (Agree X t parts) := by
  obtain rfl := A.task
  have R' := R; rw [Goes, ← A.cargo] at R'
  have few : names.length ≤ 128 := sub.length_le.trans (by
    have := Linking.Keep.card_on ok.ok.1 s.t.committee; have := card_le_card ok.batch.1.1; simp [Task.partyList]; omega)
  have run := runOn_found (s := landing s F) (c := some _) A.live (by simpa [A.found, Told.join] using few) R'
  have no : ¬ ((landing s F).found.join { blamed := names.map G.point }).blamed = [] := by simpa [A.found, Told.join] using ne
  refine Trk.call (land_fail ok.kind2 A.live run fun _ _ u => (no u).elim) (onward_error ok.kind2 (ended_found ?_ A.round (by simp [A.found, Told.join]) ?_))
  · show Option.map _ (Option.filter _ _) = none
    rw [Option.map_eq_none_iff, Option.filter_eq_none_iff]
    exact fun _ _ u => no (of_decide_eq_true u).2
  · show Trk X _ (hostEnd k s.t i key n (.inl (s.found.join _), c, _)) _ _
    rw [A.found]
    exact agree_found ok.kind2 (is_names sub.subset few) (by simp; omega)
theorem lands_on {b κ q} (kp : b.kept = false) (sound : b.Sound t) (bn : b.n = h.length + 1) (R : Goes X t e s (query (.trade (some (stow (some b)))) >>= κ))
    (u : ∀ s' l', log <:+ l' → asked X s.job.run.run (taped ((s.tape ++ [cargoAt t e]).map Cargo.got)) ⊆ l' → s'.t = t → s'.whole = t → Waits X s' b κ →
      s'.job = s.job → s'.tape = s.tape ++ [cargoAt t e] → s'.log = (if b.logged then (landing s F).log.map (·.open b.fields) else none) →
      Trk X l' (rounds ofModel t i (model k.K key).run fuel s' e.2.2.1 (fun j => .reply (c j) e.2.2.1.common (e.2.2.1.own j)) false c
        ((h ++ [e]).map (·.2.2.1.common)) >>= hostEnd k t i key n) q (Agree X t parts)) :
    Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common))) q (Agree X t parts) := by
  obtain rfl := A.task
  have R' := R; rw [Goes, ← A.cargo] at R'
  have run := runOn_trade (s := landing s F) (c := some _) A.live (by rw [kp]; exact sound) (A.opened.trans bn.symm) R'
  refine Trk.call (land_ok ok.kind2 A.live run) ?_
  have er : (s.t.partyList.map fun j => (G.point j, (F.b.cargo s.t F.m).common, F.b.own s.t F.m j, s.opened)) =
      s.t.partyList.map fun j => (G.point j, e.2.2.1.common, e.2.2.1.own j, (h.map (·.2.2.1.common)).length + 1) := by
    simp only [A.cargo, A.own, A.opened, List.length_map]; rfl
  dsimp only
  rw [if_neg (by simp [A.last]), er]
  refine onward_replies (v := e.2.2.1) ok A.said A.off (by simp [Session.board]) rfl A.live ?_
  rw [show h.map (·.2.2.1.common) ++ [e.2.2.1.common] = (h ++ [e]).map (·.2.2.1.common) by simp]
  refine u _ _ (List.suffix_append _ _) (by rw [← A.cargo]; exact List.subset_append_left _ _) (if_neg (by simp [kp])) A.whole
    ⟨A.live, rfl, A.done, A.ready, rfl, by simp [Session.board, A.opened, bn], A.inquiry, A.found, A.noted, A.failed, R'⟩ rfl ?_ rfl
  rw [← A.cargo]; rfl
end Refine.MoulinMajorityFull.Coordinator.Early
