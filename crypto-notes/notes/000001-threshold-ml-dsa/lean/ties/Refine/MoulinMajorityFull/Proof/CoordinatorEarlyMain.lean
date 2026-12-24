import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyAudit
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyEnds
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyShape
import MoulinMajority.Proof.Packed.CallFlow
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

def Landed (X : Tables) (k : Kit G) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (key : KeyInfo) (nu dr task : Bytes) (n m : ℕ)
    (p : PreCommit G (PrepResult G)) : Prop := ∀ h e l D s F c log fuel, m = h.length + 1 → Chron X (first t i parts) (h ++ [e]) l p →
  Desks t key nu dr (h ++ [e]) l D → Lands X log t parts h e s F → Goes X t e s (stepsFrom p D) → Checked X log t h e s →
  fuel + h.length + 1 = 20 → Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common)))
    (coordBeforeCommitOn key task nu dr p l (h ++ [e]) e.2.2.1 e.2.2.2 c >>= gameEnd t i key n) (Agree X t parts)
theorem bind_right {α β δ : Type} {p : Host G α} {q : ByteBlame.Coordinator G β} {g : β → ByteBlame.Coordinator G δ} {Q Q'} (h : Trk X log p q Q)
    (u : ∀ l a b, log <:+ l → Q l a b → Trk X l (pure a) (g b) Q') : Trk X log p (q >>= g) Q' := by
  have := h.bind (f := pure) u
  rwa [bind_pure] at this
theorem lively_eq {x : MoulinMajority.Step} (u : ∀ y, x ≠ .testValue y) (D : RunState G) : D.lively x = D := by
  cases x <;> first | rfl | exact (u _ rfl).elim
theorem awaits_first (ok : Indexed k t i) (S : Stood X t i parts h l p) (lt : h.length < 18) (word) : ∃ j ∈ l.task.parties, (boardAt l word).Awaits l.task j := by
  have hi := indexed_old ok
  have hd : i ∈ t.dealers := by
    obtain ⟨S', key, K, rfl⟩ := ok.kind2.form
    have := ok.least
    simp only [Task.partyList] at this
    simp only [Task.dealers]
    cases e : (Task.batch S' key K).parties.sort (· ≤ ·) with
    | nil => rw [e] at this; cases this
    | cons a L => rw [e] at this; cases this; simp
  refine ⟨i, S.task ▸ hi, ?_⟩
  have ho := mem_olds.2 hi
  simp only [Board.Awaits, boardAt, Link.fields, S.attempts, if_true, S.task, S.n]
  obtain ⟨S', key, K, rfl⟩ := ok.kind2.form
  generalize h.length = m at lt
  interval_cases m <;> simp [Task.rounds, checkRounds, Field.senders, hd, ho]
theorem sound_at (ok : Indexed k t i) (S : Stood X t i parts h l p) (lt : h.length < 18) {word} (w : WordFits l word) : (boardAt l word).Sound t :=
  ⟨S.n.trans_lt (by omega), S.task ▸ awaits_first ok S lt word, l, S.task, boardAt_on l word, w, by rw [S.attempts]; omega, by rw [S.live]; omega,
    by rw [S.taken]; omega, fun m _ u => (((S.task ▸ ok.kind2 : Plain l.task).fields _ u).1 m rfl).elim⟩
variable (ok : Indexed k t i) (hnu : nu.length = 64) (hdr : dr.length = 64)
include ok hnu hdr
theorem sends (St : Step) (Fo : Forms) (E : Ending) {x f v r} (C : Chron X (first t i parts) h l (.send x f)) (lt : h.length < 17)
    (sp : x.spread = false) (d : Desks t key nu dr h l D) (hr : h.length = 3 → r = D.drawn)
    (W : Waits X s (boardAt l (wordAt X key nu dr l h r)) fun got =>
      (RunState.landing (boardAt l (wordAt X key nu dr l h r)) false got >>= goOn x f).run D >>= readied)
    (st : s.t = t) (wh : s.whole = t) (lg : (h.length < 16 → ∃ L, s.log = some (L.open l.fields) ∧ Keeps X log t parts h L) ∧ (16 ≤ h.length → s.log = none))
    (au : Audited X log t h) (ih : ∀ r l, Landed X k t i parts key nu dr task n (h.length + 1) (f r l)) (hf : fuel + h.length + 1 = 20) :
    Trk X log (rounds ofModel t i (model k.K key).run (fuel + 1) s v
        (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) (l.n = 0) c (h.map (·.2.2.1.common)) >>= hostEnd k t i key n)
      (coordBeforeCommitOn key task nu dr (.send x f) l h v r c >>= gameEnd t i key n) (Agree X t parts) := by
  have S := stood ok.kind2 C
  obtain rfl := S.task
  generalize hw : wordAt X key nu dr l h r = word at W
  have wf : WordFits l word := hw ▸ word_fits ok.kind2 S.attempts hnu hdr r
  rw [earlyOn_send ok.kind2, LawfulMonad.bind_assoc]
  refine St G k X _ _ _ (fun _ h => some h) s _ _ l l.task l.task i fuel v _ _ c _ log _ _ _ ok.sited ok.sited Subset.rfl st wh (ok.kind2.stage _) W (boardAt_on l word) (awaits_first ok S (by omega) word)
    (fun w at' log' y _ some' is => ?_) fun w at' log' F lg' sub no hb hm rel => ?_
  · simp only [if_pos some', pure_bind]
    exact agree_found ok.kind2 is (by simpa using lt)
  simp only [if_neg no, LawfulMonad.bind_assoc, decide_eq_true_eq]
  generalize (if l.n = 0 then at' else c) = c
  have fit' : Fitted l (wordsOf l w) := Road.fitted_words no
  generalize wordsOf l w = m at hm rel fit' ⊢
  refine Trk.skip (evals_wording r) (hw ▸ Trk.skip (evals_taking l _) ?_)
  obtain ⟨a1, a2, a3, -, -, a6⟩ := Fo G k X (boardAt l word) l i m word ok.sited (boardAt_on l word) fit' wf
    fun f u => by have := (ok.kind2.fields f u).2; cases f <;> first | trivial | rfl | exact (this _ rfl).elim
  rw [ok.kind2.formed] at a1 a2 a3 a6
  rw [ok.kind2.readers] at a3
  replace a3 := fun j u => a3 j (mt mem_olds.1 u)
  obtain ⟨l', r', x', ev, land⟩ := a6 D false d.l (S.party ▸ indexed_old ok) rfl
  obtain ⟨rfl, rfl⟩ := took_two ev
  have C' := Chron.step C fit' wf ev
  have S' := stood ok.kind2 C'
  generalize hv : ByteBlame.formReply l m word = v' at *
  have hc : (boardAt l word).cargo l.task m = cargoAt l.task (l, m, v', (took X l v').2.1) := congrArg (Cargo.mk · _) a1
  rw [hc] at land
  simp only [Bool.false_eq_true, if_false] at land
  generalize hD : ({ D with
    l := (took X l v').1, past := D.past ++ [cargoAt l.task (l, m, v', (took X l v').2.1)]
    drawn := if (took X l v').1.n = 3 then (took X l v').2.1 else D.drawn, form := firstForm l.fields
    shares := (took X l v').2.1.list } : RunState G) = D' at land
  have d' : Desks l.task key nu dr (h ++ [(l, m, v', (took X l v').2.1)]) (took X l v').1 D' := by
    subst hD
    refine ⟨rfl, d.key, d.nu, d.dr, by simp [d.past], d.due, fun e he => ?_, d.kept⟩
    have := S'.n
    rw [List.length_append, List.length_singleton] at this
    dsimp only
    split_ifs with u
    · rw [show 2 = h.length by omega, List.getElem?_concat_length] at he; cases he; rfl
    · have lt := (List.getElem?_eq_some_iff.1 he).1
      rw [List.getElem?_append_left (by simp at lt; omega)] at he
      exact d.drawn e he
  have A : Lands X log' l.task parts h (l, m, v', (took X l v').2.1) { s with log := lg', round := none } F := by
    refine ⟨st, W.live, rfl, W.done, W.ready, W.last, W.opened.trans (congrArg (· + 1) S.n), W.inquiry, W.found, W.noted, W.failed, wh.trans st.symm,
      by rw [hb, hm, hc], fun j => by rw [hb, hm, a2], a3, hv ▸ rfl, fun u => ?_, fun u => ?_⟩
    · obtain ⟨L, hL, K⟩ := lg.1 u
      rw [hL] at rel
      cases rel with | some N => ?_
      refine ⟨_, rfl, ?_⟩
      simp only [st, hb, hm, hc]
      exact (K.mono sub.subset).step ok.kind2 S S' N
    · rw [lg.2 u] at rel; cases rel; rfl
  have R : Goes X l.task (l, m, v', (took X l v').2.1) { s with log := lg', round := none }
      ((RunState.after x.lists false >>= fun _ => earlyP role (f (took X l v').2.1 (took X l v').2.1.list) >>= tailB).run D' >>= readied) := by
    have := (W.rest.trade (cargoAt l.task (l, m, v', (took X l v').2.1)).got).step land
    rw [goOn, sp] at this
    simpa only [Goes, List.map_append, List.map_cons, List.map_nil] using this
  have n' := S'.n
  rw [List.length_append, List.length_singleton] at n'
  rw [run_bind] at R
  have on (R : Goes X l.task (l, m, v', (took X l v').2.1) { s with log := lg', round := none } (stepsFrom (f (took X l v').2.1 (took X l v').2.1.list) D'))
      (au) := ih _ _ h _ _ D' _ F c log' fuel rfl C' d' A R au hf
  by_cases three : l.n = 3
  · have h3 : h.length = 3 := S.n ▸ three
    have e : (RunState.after x.lists false).run D' = D'.audit >>= fun _ => pure ((), D') := by
      simp only [RunState.after, StateT.run_bind, StateT.run_get, pure_bind, d'.l, S'.attempts, S'.task, ok.plain, if_true, n', h3]
      simp [up]
    rw [e, LawfulMonad.bind_assoc] at R
    have hr' : r = D'.drawn := by rw [← hD, hr h3]; exact (if_neg (by rw [n']; omega)).symm
    obtain ⟨b1, b2⟩ := audit_rest ok.kind2 S h3 S' rfl d' hr' R
    rw [if_pos three, auditStep, LawfulMonad.bind_assoc]
    refine Trk.skip evals_names ?_
    by_cases nm : namesAt X l h m ≠ []
    · rw [if_pos nm, pure_bind]
      refine lands_names ok A (by omega) ((List.filter_sublist).trans ?_) nm (b1 nm)
      exact (List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) (List.subperm_of_subset (sort_nodup _ _) Road.rounders_olds)
        (pairwise_sort _ _) (pairwise_sort _ _))
    · obtain ⟨b2, b3, b4⟩ := b2 (not_not.1 nm)
      rw [if_neg nm, LawfulMonad.bind_assoc]
      refine Trk.skip (evals_diths (S.nu (by omega))) ?_
      by_cases bd : Bounded X l h m r
      · erw [if_neg (not_not.2 bd)]
        exact on (by simpa only [pure_bind, Goes, stepsFrom] using b2 bd) fun l' u _ => b4 l' u
      · erw [if_pos bd]
        rw [LawfulMonad.bind_assoc]
        simp only [pure_bind]
        exact lands_fail ok A E C' (by omega) (by omega) (b3 bd) (fun l' u _ => b4 l' u) rfl
          (if_neg (show l.n ≠ 0 by omega)).symm (if_neg (show l.n + 1 ≠ 2 by omega)).symm
  · have h3 : h.length ≠ 3 := S.n ▸ three
    have e : (RunState.after x.lists false).run D' = pure ((), D') := by
      simp only [RunState.after, StateT.run_bind, StateT.run_get, pure_bind, d'.l, S'.attempts, S'.task, ok.plain, if_true, n']
      rw [if_pos ⟨trivial, by omega⟩, if_neg (by omega)]; rfl
    rw [e, pure_bind] at R
    rw [if_neg three]
    refine on R fun l' _ u e he => ?_
    have lt := (List.getElem?_eq_some_iff.1 he).1
    rw [List.length_append, List.length_singleton] at lt
    rw [List.getElem?_append_left (by omega)] at he
    have e0 : (h ++ [(l, m, v', (took X l v').2.1)])[0]? = h[0]? := List.getElem?_append_left (by omega)
    simp only [RoundLog.octets, e0]
    exact audited_mono au (List.Subset.trans sub.subset u) e he
theorem landed_done (Lo : Loaded) {κ} : Landed X k t i parts key nu dr task n 17 (.done κ) := by
  intro h e l D s F c log fuel len C d A R _ hf
  have S := stood ok.kind2 C
  have n17 : l.n = 17 := by rw [S.n, List.length_append, List.length_singleton, len]
  obtain rfl : fuel = 3 := by omega
  rw [steps_done _ _ (by rw [d.l, S.task]; exact ok.kind2)] at R
  have dl : (zsOf κ D).l = l := d.l
  have wf : WordFits l [] := by
    have fs := Road.batch_fields (S.task ▸ ok.batch) S.attempts
    exact ⟨fun n e => by have := (fs _ e).2; omega, fun n e => by have := (fs _ e).2; split_ifs at this <;> omega,
      fun n e => by have := (fs _ e).2; omega⟩
  have bo : Computes X (zsOf κ D).boarding (boardAt l []) := by
    have := computes_boarding (r := (zsOf κ D).drawn) ok.kind2 S (D := zsOf κ D) ⟨d.l, d.key, d.nu, d.dr, d.past, d.due, d.drawn, d.kept⟩ fun _ => rfl
    rwa [wordAt, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
  obtain ⟨e₃, he⟩ : ∃ e₃, (h ++ [e])[3]? = some e₃ := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  have load : loadOf κ (zsOf κ D) = openMaskedKey t i key ((h ++ [e])[3]?.elim 0 (·.2.2.2.word)) κ.revealed := by
    obtain ⟨e1, n3, tr, fit', word, wf, ev, er⟩ := S.each _ _ he
    have := word_fourth (e1 ▸ ok.kind2) tr fit' n3 wf X
    rw [loadOf, dl, S.task, S.party, he, Option.elim_some, er, ev, this, ← ev, e1]
    show openMaskedKey t i D.key (MoulinMajority.unpack _ (((D.past.getD 3 {}).common).drop _)) _ = _
    rw [d.key, d.at he]; rfl
  rw [load] at R
  obtain ⟨x, f, fl, st⟩ : ∃ x f, openMaskedKey t i key ((h ++ [e])[3]?.elim 0 (·.2.2.2.word)) κ.revealed = .send x f ∧ ∀ y, x.step ≠ .testValue y :=
    ⟨_, _, rfl, by intro _ e; cases e⟩
  obtain ⟨κ', R'⟩ : ∃ κ', Goes X t e s (query (.trade (some (stow (some (boardAt l []))))) >>= κ') := by
    rw [fl, lateP, runState_send] at R
    exact ⟨_, Rest.send R (by rw [lively_eq st]; exact bo)⟩
  refine lands_on ok A rfl (sound_at ok S (by simp; omega) wf) (n17.trans len) R' fun s' l' _ _ st' wh W job tape lg => ?_
  have few (τ) (u : κ.revealed τ ≠ none) : τ < 32 := by
    obtain ⟨S', key', K, rfl⟩ := ok.kind2.form
    exact (Road.told_lt ((member_done rfl).1 S.flow.symm) u).trans_le ok.batch.1.2.2.2.2.1
  have := Lo G k X key t (zsOf κ D) i ((h ++ [e])[3]?.elim 0 (·.2.2.2.word)) κ.revealed s' (boardAt l []) κ' e.2.2.1 c ((h ++ [e]).map (·.2.2.1.common)) 3 n l'
  simp only [dl, S.task] at this
  replace := this ok.sited ok.kind2.after.symm S.party n17 S.start S.attempts d.due (d.kept.trans (by simp [ok.plain])) few st' wh
    (by rw [lg, if_neg (by simp [boardAt, n17])]) (by simp [Road.lockAt, ok.plain]; omega) (by omega) W bo
    (by rw [job, tape]; exact R)
  rw [coordBeforeCommitOn, pure_bind, gameEnd]
  simp only [List.getLast?_concat, Option.elim_some, map_eq_pure_bind]
  refine bind_right this fun _ y z _ ⟨a, b, u⟩ => trk_pure ⟨a, b, ?_⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀, (h ++ [e]).head? = some e₀ := by cases h <;> exact ⟨_, rfl⟩
  have long := u.length_le
  rw [if_neg (by simp at long; omega), S.sid _ he₀]
  obtain ⟨more, u⟩ := u
  rw [← u, List.headD_eq_head?_getD, List.head?_append, List.head?_map, he₀]; rfl
theorem landed (St : Step) (Fo : Forms) (Lo : Loaded) (E : Ending) {m} (sh : Shape 17 p m) : Landed X k t i parts key nu dr task n m p := by
  induction sh with
  | done e => exact e ▸ landed_done ok hnu hdr Lo
  | fail a b =>
    intro h e l D s F c log fuel len C d A R au hf
    rw [coordBeforeCommitOn, map_eq_pure_bind, LawfulMonad.bind_assoc]
    · simp only [pure_bind]
      exact lands_fail ok A E C (by omega) (by omega) R au (stood ok.kind2 C).task rfl rfl
    all_goals nofun
  | @send x f m lt sp st _ ih =>
    intro h e l D s F c log fuel len C d A R au hf
    have S := stood ok.kind2 C
    have ln : (h ++ [e]).length = m := by simp [len]
    have hr : (h ++ [e]).length = 3 → e.2.2.2 = D.drawn := fun u =>
      (d.drawn e (by rw [show 2 = h.length by omega]; exact List.getElem?_concat_length)).symm
    have bo := computes_boarding ok.kind2 S d hr
    rw [steps_send] at R
    have R' := Rest.send R (by rw [lively_eq st]; exact bo)
    rw [lively_eq st, sp] at R'
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    refine lands_on ok A rfl (sound_at ok S (by omega) (word_fits (S.task ▸ ok.kind2) S.attempts hnu hdr _)) (S.n.trans (by simp)) R'
      fun s' l' sub a st' wh W _ _ lg => ?_
    have := sends (task := task) (n := n) (c := c) (v := e.2.2.1) ok hnu hdr St Fo E C (by omega) sp d hr W st' wh ⟨fun u => ?_, fun u => ?_⟩
      (au l' a sub.subset) (ln ▸ ih) (fuel := fuel) (by omega)
    · simpa only [show l.n ≠ 0 by rw [S.n]; simp, if_false, decide_false] using this
    · obtain ⟨L, hL, K⟩ := A.log.1 (by omega)
      exact ⟨L, by rw [lg, if_pos (by simpa [boardAt, S.n] using u), hL]; rfl, K.mono sub.subset⟩
    · rw [lg, if_neg (by simpa [boardAt, S.n] using u)]
end Refine.MoulinMajorityFull.Coordinator.Early
