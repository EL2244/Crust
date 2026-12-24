import Refine.MoulinMajorityFull.Proof.CoordinatorBothLog
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyEnds
import Refine.MoulinMajorityFull.Proof.CoordinatorPlain
import Refine.MoulinMajorityFull.Proof.CoordinatorRoundStep
open MoulinMajority MoulinMajority.ByteBlame
open Refine.MoulinMajorityFull.Coordinator.Early
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
open MoulinMajority.ByteBlame.Road (Result auditStep wordsOf imaged cleared)
open Refine.MoulinMajorityFull.Coordinator.Early (first call_pure ended_found is_names hostEnd hostLand zsOf tailB stepsFrom evals_ora)
variable {G : Setup} {X : Tables} {k : Kit G} {t T : MoulinMajority.Task G} {i : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G}
  {p : PreCommit G (PrepResult G)} {log : List Point} {key : KeyInfo} {nu dr task : Bytes} {s : Session G} {F : Round G} {n fuel : ℕ}
  {c : Party G → ℕ} {e : Staged' G}

def keptOwn (s : Session G) (F : Round G) (L : Log G) (j : Party G) : Option Bytes :=
  if s.t.slots ≠ 0 ∧ 2 ≤ L.commons.length ∧ j ∈ s.t.parties then some (F.b.own s.t F.m j fun f => !(f matches .echo ..)) else none
abbrev landing (s : Session G) (F : Round G) : Session G :=
  { s with log := s.log.map fun L => L.landed (F.b.cargo s.t F.m) F.b.told (keptOwn s F L) }
theorem land_ok (live : s.live = true) (sq : F.b.Squared s.t F.m) {l h'} (u : Runs X ((landing s F).runOn (some (F.b.cargo s.t F.m))).run l (some (true, h'))) :
    Runs X (s.land F).run l (some (.replies (if s.last then [] else
      (F.b.readers s.t).map fun j => (G.point j, (F.b.cargo s.t F.m).common, F.b.own s.t F.m j, s.opened)), h')) := by
  rw [Session.land, if_neg (by simp [live]), ← List.nil_append l]
  simp only [sq, if_true]
  exact runs_bind u (runs_pure _)
theorem land_ends (live : s.live = true) {l h'} (u : Runs X (if F.b.Squared s.t F.m then (landing s F).runOn (some (F.b.cargo s.t F.m))
      else pure (false, { s with live := false })).run l (some (false, h'))) (w : ∀ L ∈ h'.log, h'.found.blamed = [] → L.Whole s.t) :
    Runs X (s.land F).run l (some (.error, { h' with
      failed := true, log := none, inquiry := (h'.log.filter fun _ => 1 < h'.opened ∧ h'.found.blamed = []).map ({ log := · }) })) := by
  rw [Session.land, if_neg (by simp [live]), ← List.nil_append l]
  have last : Runs X (if ∃ L ∈ h'.log.filter fun _ => 1 < h'.opened ∧ h'.found.blamed = [], ¬ L.Whole s.t then failure else
      (pure (.error, { h' with failed := true, log := none, inquiry := (h'.log.filter fun _ => 1 < h'.opened ∧ h'.found.blamed = []).map ({ log := · }) }) :
        Mo (Took × Session G))).run [] (some (.error, { h' with
      failed := true, log := none, inquiry := (h'.log.filter fun _ => 1 < h'.opened ∧ h'.found.blamed = []).map ({ log := · }) })) := by
    rw [if_neg]
    · exact runs_pure _
    · rintro ⟨L, m, n⟩
      obtain ⟨a, b⟩ := Option.mem_filter_iff.1 m
      exact n (w L a (of_decide_eq_true b).2)
  dsimp only
  split_ifs at u ⊢ <;> exact runs_bind u last
theorem land_fail (live : s.live = true) (sq : F.b.Squared s.t F.m) {l h'}
    (u : Runs X ((landing s F).runOn (some (F.b.cargo s.t F.m))).run l (some (false, h'))) (w : ∀ L ∈ h'.log, h'.found.blamed = [] → L.Whole s.t) :
    Runs X (s.land F).run l (some (.error, { h' with
      failed := true, log := none, inquiry := (h'.log.filter fun _ => 1 < h'.opened ∧ h'.found.blamed = []).map ({ log := · }) })) :=
  land_ends live (by rw [if_pos sq]; exact u) w
section
variable {α β O : Type} {q : ByteBlame.Coordinator G β} {Q : List Point → α → β → Prop} {K : Kem} {out : Turn → Session G → Option O}
  {next : Session G → ByteBlame.View G → List Bytes → Host G (RoundsEnd G O)} {past : List Bytes} {f : RoundsEnd G O → Host G α}
theorem onward_error (early : past.length ≤ lockAt t) (u : Trk X log (ended ofModel t i (Session.calls K out) s c >>= fun y => f (.inl y, c, past)) q Q) :
    Trk X log (onward ofModel t i (Session.calls K out) next [.error] s c past >>= f) q Q := by
  rw [onward]
  simpa [stage_early early] using u
theorem onward_replies (h : Sited k t i) (st : stage T (past.length + 1) = t) {v : ByteBlame.View G} (said : v.said = fun _ => none) (off : ∀ j ∉ t.parties, v.own j = [])
    (opened : s.opened ≠ 0) (fl : s.round.isSome) (live : s.live = true) (u : Trk X log (next s v (past ++ [v.common]) >>= f) q Q) :
    Trk X log (onward ofModel T i (Session.calls K out) next
      [.replies (t.partyList.map fun j => (G.point j, v.common, v.own j, past.length + 1))] s c past >>= f) q Q := by
  have adv : Runs X ((Session.calls K out).advance s).run [] (some (some none, s)) := by
    have : Runs X s.turn.run [] (some (some none, s)) := by
      rw [Session.turn, if_neg (by simp [opened])]
      simp only [pure_bind, fl, live, not_true_eq_false, if_false, and_self, if_true]
      exact runs_pure _
    exact runs_map this
  generalize er : (t.partyList.map fun j => (G.point j, v.common, v.own j, past.length + 1)) = r
  have ev : ({ common := (r.headD default).2.1, own := fun j => if j ∈ t.parties then ((r.lookup (G.point j)).getD default).2.1 else [] } :
      ByteBlame.View G) = v := by
    obtain ⟨common, own, said'⟩ := v
    dsimp only at said off er
    subst said
    congr
    · have := h.least
      rw [← er]; cases e : t.partyList with
      | nil => rw [e] at this; cases this
      | cons a L => rfl
    · funext j
      split_ifs with o
      · have look : ∀ L : List (Party G), (∀ a ∈ L, a ∈ t.parties) → j ∈ L →
            (L.map fun j => (G.point j, common, own j, past.length + 1)).lookup (G.point j) = some (common, own j, past.length + 1) := by
          intro L
          induction L with
          | nil => nofun
          | cons a L ih =>
            intro hl m
            by_cases e : a = j
            · subst e; simp
            · have : G.point j ≠ G.point a := fun e' => e (Lifted.apart h (hl a (by simp)) o e'.symm)
              rw [List.map_cons, List.lookup_cons, beq_false_of_ne this]
              exact ih (fun a m => hl a (by simp [m])) ((List.mem_cons.1 m).resolve_left (Ne.symm e))
        rw [← er, look _ (fun a => mem_olds.1) (mem_olds.2 o)]; rfl
      · exact (off j o).symm
  rw [onward]
  simp only [List.findSome?_cons, LawfulMonad.bind_assoc]
  refine Trk.call adv ?_
  have e1 : (r.headD default).2.1 = v.common := congrArg (·.common) ev
  have e2 (j) : (if j ∈ t.parties then ((r.lookup (G.point j)).getD default).2.1 else []) = v.own j := congrArg (·.own j) ev
  simp only [st, e1, e2, er, if_true, List.nil_append]
  rw [show ({ common := v.common, own := fun j => v.own j } : ByteBlame.View G) = v by cases v; cases said; rfl]
  exact u
end

def wordingOn (key : KeyInfo) (nu dr : Bytes) (l : Link G) (h : ByteBlame.RoundLog G) (M : Party G → ByteBlame.Parts G) : ByteBlame.Coordinator G Bytes :=
  if l.n = 1 then pure nu else if l.n = 2 then pure dr else if l.n = 6 then imaged l h {} <$> ByteBlame.oracles (call (Box.Ora.a key.rho))
  else pure (cleared l h M)
theorem evals_wording (M) : Evals X (wordingOn key nu dr l h M) (gameWord X key nu dr l h M) := by
  unfold wordingOn gameWord
  split_ifs
  exacts [evals_pure _, evals_pure _, (evals_ora _).map _, evals_pure _]
theorem earlyOn_send (hb : Packed l.task) (x f v r) : coordBeforeCommitOn key task nu dr (.send x f) l h v r c =
    ByteBlame.gather l v (l.n = 0) (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) >>= fun y =>
      let z := ByteBlame.sortMessages l y.1 (Road.Fits l); let c := if l.n = 0 then y.2 else c; let M := wordsOf l y.1
      if z.Nonempty then pure (.inl z) else wordingOn key nu dr l h M >>= fun word => taking l (viewOf l h M word) >>= fun u =>
        let h' : ByteBlame.RoundLog G := h ++ [(l, M, viewOf l h M word, u.2.1)]
        let p := coordBeforeCommitOn key task nu dr (f u.2.1 u.2.1.list) u.1 h' (viewOf l h M word) u.2.1 c
        if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (bodies l.task M) then h'.discloseAndReplay l c >>= fun y => pure (.inl y) else
        if l.n = 3 then auditStep l h h' M r c p else p := by
  rw [coordBeforeCommitOn]
  congr 1
  funext ⟨w, at'⟩
  refine if_congr Iff.rfl rfl ?_
  have e : imaged l h {} = fun A => MoulinMajority.pack [(true, 1536 * l.task.attempts)] ((typed l.task h).word l.task A) := funext fun A => by rw [imaged, if_pos hb.ok.packed]
  simp only [hb.ok.packed, if_false, ne_eq, not_false_eq_true, if_true]
  rw [wordingOn, e, apply_ite (fun p : ByteBlame.Coordinator G Bytes => p >>= _), apply_ite (fun p : ByteBlame.Coordinator G Bytes => p >>= _),
    apply_ite (fun p : ByteBlame.Coordinator G Bytes => p >>= _)]
  rfl
def gameEnd (t : MoulinMajority.Task G) (i : Party G) (key : KeyInfo) (n : ℕ) (e : Result G) : ByteBlame.Coordinator G (Option (Finding G) × Bool × List Bytes) := do
  let .inr (κ, l, h, c) := e | pure (e.getLeft?, false, [])
  let v := h.getLast?.elim {} (·.2.2.1); let l : Link G := { l with task := t.afterCommit, n := 17 }
  (fun y => (y.1, y.2, [l.sid])) <$> do
    match ← ByteBlame.coordAfterCommit t.partyList (openMaskedKey t.afterCommit i key (h[6]?.elim 0 (·.2.2.2.word)) κ.revealed) l v (fun j => .reply (c j) v.common (v.own j)) false false c none with
    | .inr (some p, l, c) => ByteBlame.signingSessions l t.partyList c n p false
    | y => pure (y.getLeft?, false)
def Agree (X : Tables) (t : MoulinMajority.Task G) (parts : List Bytes) (_ : List Point) (y : (Option Told × Bool) × List Bytes)
    (z : Option (Finding G) × Bool × List Bytes) : Prop := Alike t y.1.1 z.1 ∧ y.1.2 = z.2.1 ∧
  z.2.2 = if y.2.length < 18 then [] else [X.hashed "rid" (parts ++ sixties (y.2.headD []))]
theorem agree_found {y z past} (is : Told.As y t.f (partiesFor t z) z) (short : past.length < 18) :
    Trk X log (hostEnd k t i key n (.inl y, c, past)) (gameEnd t i key n (.inl z)) (Agree X t parts) :=
  trk_pure ⟨.some is, rfl, (if_pos short).symm⟩

structure Lands (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (e : Staged' G) (s : Session G) (F : Round G) : Prop where
  (task : s.t = t) (live : s.live = true) (round : s.round = none) (done : s.done = none) (ready : s.ready = none) (last : s.last = false)
  (opened : s.opened = h.length + 1) (inquiry : s.inquiry = none) (found : s.found = {}) (noted : s.noted = []) (failed : s.failed = false)
  (whole : s.whole = t) (cargo : F.b.cargo t F.m = cargoAt t h e) (own : ∀ j, F.b.own t F.m j = e.2.2.1.own j)
  (readers : F.b.readers t = (stage t (h.length + 1)).partyList) (off : ∀ j ∉ F.b.readers t, e.2.2.1.own j = []) (said : e.2.2.1.said = fun _ => none)
  (squared : F.b.Squared t F.m)
  (log : (h.length < 17 → ∃ L, (landing s F).log = some L ∧ Keeps X log t parts (h ++ [e]) (h ++ [e]).length L) ∧ (17 ≤ h.length → s.log = none))
abbrev Goes (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (e : Staged' G) (s : Session G) (ρ : Prg (Ended G)) : Prop :=
  Rest X s.job.run ((s.tape ++ [cargoAt t h e]).map Cargo.got) ρ
abbrev Checked (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (e : Staged' G) (s : Session G) : Prop :=
  ∀ l', asked X s.job.run.run (taped ((s.tape ++ [cargoAt t h e]).map Cargo.got)) ⊆ l' → log ⊆ l' → Audited X l' t (h ++ [e])
theorem ending_at (E : EndingPacked) (ok : Sited k t i) (hb : Packed t) (C : Chronicle X (Early.first t i parts) h l p) (a : 3 ≤ h.length) (b : h.length ≤ 17) {L}
    (K : Logged X log (Early.first t i parts) h L) (au : Audited X log t h) {l' : Link G} (e1 : l'.task = t) (e2 : l'.sid = l.sid) (e3 : l'.ditherSalt = l.ditherSalt)
    (st : s.t = t) (inq : s.inquiry = some { log := L }) {past} (short : past.length < 18) :
    Trk X log (ended ofModel t i (Session.calls k.K fun _ h => some h) s c >>= fun y => hostEnd k t i key n (.inl y, c, past))
      (ByteBlame.RoundLog.discloseAndReplay l' h c >>= fun y => gameEnd t i key n (.inl y)) (Agree X t parts) :=
  Trk.bind (E G k X (Session G) (fun _ h => some h) t i parts h l p l' L s c log ok hb.ok.packed C a (hb.commit ▸ b) K au e1 e2 e3 st inq)
    fun _ _ _ _ is => agree_found is short
variable (ok : Sited k t i) (hb : Packed t) (A : Lands X log t parts h e s F)
include ok hb A
theorem lands_fail (E : EndingPacked) (C : Chronicle X (Early.first t i parts) (h ++ [e]) l p) (a : 2 ≤ h.length) (b : h.length < 17)
    (R : Goes X t h e s (halt .fail)) (au : Checked X log t h e s) {l' : Link G} (e1 : l'.task = t) (e2 : l'.sid = l.sid) (e3 : l'.ditherSalt = l.ditherSalt) :
    Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common)))
      (ByteBlame.RoundLog.discloseAndReplay l' (h ++ [e]) c >>= fun y => gameEnd t i key n (.inl y)) (Agree X t parts) := by
  obtain ⟨L, hL, K⟩ := A.log.1 b
  obtain rfl := A.task
  have R' := R; rw [Goes, ← A.cargo] at R'
  have run := runOn_halt (s := landing s F) (c := some _) A.live (by simp [A.found]) R'
  refine Trk.call (land_fail A.live A.squared run fun L' m _ => ?_) (onward_error (by simp [hb.commit]; omega) ?_)
  · cases hL.symm.trans m
    exact K.whole hb (stood hb C) (by simp; omega) (.inl rfl)
  · refine ending_at E ok hb C (by simp; omega) (by simp; omega) ((K.mono (List.subset_append_right _ _)).logged hb (by simp; omega) (.inl rfl))
      (au _ (by rw [← A.cargo]; exact List.subset_append_left _ _) (List.subset_append_right _ _)) e1 e2 e3 (by rfl) ?_
      (show (h.map (·.2.2.1.common)).length < 18 by simp; omega)
    show Option.map _ (Option.filter _ (landing s F).log) = _
    rw [hL, Option.filter_some, if_pos (by simp [A.opened, A.found]; omega)]; rfl
theorem lands_names (b : h.length < 17) {names : List (Party G)} (sub : names.Sublist t.partyList) (ne : names ≠ [])
    (R : Goes X t h e s (found { blamed := names.map G.point })) :
    Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common))) (gameEnd t i key n (.inl { blamed := names })) (Agree X t parts) := by
  obtain rfl := A.task
  have R' := R; rw [Goes, ← A.cargo] at R'
  have few : names.length ≤ 128 := sub.length_le.trans ok.few
  have run := runOn_found (s := landing s F) (c := some _) A.live (by simpa [A.found, Told.join] using few) R'
  have no : ¬ ((landing s F).found.join { blamed := names.map G.point }).blamed = [] := by simpa [A.found, Told.join] using ne
  refine Trk.call (land_fail A.live A.squared run fun _ _ u => (no u).elim)
    (onward_error (by simp [hb.commit]; omega) (ended_found ?_ A.round (by simp [A.found, Told.join]) ?_))
  · show Option.map _ (Option.filter _ _) = none
    rw [Option.map_eq_none_iff, Option.filter_eq_none_iff]
    exact fun _ _ u => no (of_decide_eq_true u).2
  · show Trk X _ (hostEnd k s.t i key n (.inl (s.found.join _), c, _)) _ _
    rw [A.found]
    exact agree_found (is_names sub.subset few) (by simp; omega)
theorem lands_on {b κ q} {t' : MoulinMajority.Task G} (st : stage t (h.length + 1) = t') (ok' : Sited k t' i) (kp : (if b.kept then t.afterCommit else t) = t') (sound : b.Sound t')
    (bn : b.n = h.length + 1) (R : Goes X t h e s (query (.trade (some (stow (some b)))) >>= κ))
    (u : ∀ s' l', log <:+ l' → asked X s.job.run.run (taped ((s.tape ++ [cargoAt t h e]).map Cargo.got)) ⊆ l' → s'.t = t' → s'.whole = t → Waits X s' b κ →
      s'.job = s.job → s'.tape = s.tape ++ [cargoAt t h e] → s'.log = (if b.logged then (landing s F).log.map (·.open b.fields) else none) →
      Trk X l' (rounds ofModel t i (model k.K key).run fuel s' e.2.2.1 (fun j => .reply (c j) e.2.2.1.common (e.2.2.1.own j)) false c
        ((h ++ [e]).map (·.2.2.1.common)) >>= hostEnd k t i key n) q (Agree X t parts)) :
    Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common))) q (Agree X t parts) := by
  obtain rfl := A.task
  have R' := R; rw [Goes, ← A.cargo] at R'
  have run := runOn_trade (s := landing s F) (c := some _) A.live (kp ▸ sound) (A.opened.trans bn.symm) R'
  refine Trk.call (land_ok A.live A.squared run) ?_
  have rd := A.readers; have off := A.off
  rw [st] at rd; rw [rd] at off
  have er : ((F.b.readers s.t).map fun j => (G.point j, (F.b.cargo s.t F.m).common, F.b.own s.t F.m j, s.opened)) =
      t'.partyList.map fun j => (G.point j, e.2.2.1.common, e.2.2.1.own j, (h.map (·.2.2.1.common)).length + 1) := by
    simp only [rd, A.cargo, A.own, A.opened, List.length_map]; rfl
  dsimp only
  rw [if_neg (by simp [A.last]), er]
  refine onward_replies (v := e.2.2.1) ok' (by simpa using st) A.said (fun j u => off j (mt mem_olds.1 u)) (by simp [Session.board]) rfl A.live ?_
  rw [show h.map (·.2.2.1.common) ++ [e.2.2.1.common] = (h ++ [e]).map (·.2.2.1.common) by simp]
  refine u _ _ (List.suffix_append _ _) (by rw [← A.cargo]; exact List.subset_append_left _ _) kp A.whole
    ⟨A.live, rfl, A.done, A.ready, rfl, by simp [Session.board, A.opened, bn], A.inquiry, A.found, A.noted, A.failed, R'⟩ rfl ?_ rfl
  rw [← A.cargo]; rfl
end Refine.MoulinMajorityFull.Coordinator.Both
