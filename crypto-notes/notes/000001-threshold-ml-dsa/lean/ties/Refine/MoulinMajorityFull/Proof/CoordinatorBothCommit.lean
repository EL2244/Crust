import Refine.MoulinMajorityFull.Proof.CoordinatorBothMain
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyMain
import Refine.MoulinMajorityFull.Proof.CoordinatorLateMain
open Refine.MoulinMajorityFull.Coordinator.Committed MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
open MoulinMajority.ByteBlame.Road (Result auditStep wordsOf)
open Refine.MoulinMajorityFull.Coordinator.Early (first hostEnd hostLand zsOf tailB stepsFrom goOn bind_right lively_eq)
variable {G : Setup} {X : Tables} {k : Kit G} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G}
  {p : PreCommit G (PrepResult G)} {log : List Point} {key : KeyInfo} {nu dr task : Bytes} {D : RunState G} {s : Session G} {F : Round G} {n fuel : ℕ}

def committedOf (κ : PrepResult G) (D : RunState G) : RunState G := { zsOf κ D with l := { D.l with task := D.l.task.afterCommit, n := 17 }, kept := true }
theorem steps_done (κ) (D : RunState G) (k0 : D.l.task.slots ≠ 0) : stepsFrom (.done κ) D = (lateP role 0 serve (openMaskedKey D.l.task.afterCommit D.l.party D.key
    (MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD 6 {}).common.drop (Form.size [(false, 256 * D.l.task.attempts)]))) κ.revealed)).run (committedOf κ D) >>= readied := by
  have e : (zsOf κ D).l = D.l := rfl
  simp [stepsFrom, earlyP, tailB, committedOf, e, k0]; rfl
theorem gots_heard (h : ByteBlame.RoundLog G) : gots h = heardOf (h.map (·.2.2.2)) := by simp [gots, heardOf]
variable (ok : Sited k t i) (hb : Packed t) (hnu : nu.length = 64) (hdr : dr.length = 64)
include ok hb hnu hdr
theorem landed_done (Lo : Loaded) : Landed X k t i parts key nu dr task n 18 := by
  intro h e l p D s F c log fuel len ⟨x, f, fly⟩ C d A R _ hf
  have S := stood hb C
  have h17 : h.length = 17 := by omega
  obtain ⟨κ, all⟩ := (Road.flows_packed hb.ok).lock (h.map (·.2.2.2)) (by rw [List.length_map, hb.commit, h17])
  obtain ⟨-, few, pass⟩ := all i x f (gots_heard h ▸ fly)
  obtain rfl : p = .done κ := by
    rw [S.flow, Road.gots_append, PartySteps.after_append, fly, PartySteps.after_fly_cons, PartySteps.after_nil, pass (signer ok)]
  have dt : D.l.task = t := d.l ▸ S.task
  rw [steps_done _ _ (dt ▸ hb.ok.packed), dt] at R
  have ok' := ok.after
  set D' := committedOf κ D with hD
  have eT : D'.l.task = t.afterCommit := congrArg Task.afterCommit dt
  have dl : D'.l = { l with task := t.afterCommit, n := 17 } := by rw [hD, committedOf, dt, d.l]
  have tr : D'.l.attempts = 0 := dl ▸ S.attempts
  have s0 : D'.l.start = 0 := dl ▸ S.start
  have At : Committed.At t.afterCommit i 17 D' := ⟨eT, dl ▸ S.party, ⟨_, .inl ⟨tr, rfl, le_rfl, rfl⟩⟩, le_rfl, fun z => (z d.due).elim, fun _ => s0,
    eT ▸ t.after_k, tr.le.trans (by omega), by omega, by omega⟩
  have bo := At.boarding (X := X)
  obtain ⟨e₆, he⟩ : ∃ e₆, (h ++ [e])[6]? = some e₆ := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  have word : MoulinMajority.unpack [(true, 1536 * t.attempts)] ((D.past.getD 6 {}).common.drop (Form.size [(false, 256 * t.attempts)])) =
      (h ++ [e])[6]?.elim 0 (·.2.2.2.word) := by
    obtain ⟨e1, n6, tr, fit', word, wf, ev, er⟩ := S.at he
    have := word_seventh (given := (typed e₆.1.task ((h ++ [e]).take 6)).gives e₆.1.task (e₆.1.n + 1) (bodies e₆.1.task e₆.2.1)) (e1 ▸ hb) tr fit' n6 wf X
    rw [he, Option.elim_some, er, ev, viewOf, this, d.at he, cargoAt, ev, e1]; rfl
  rw [word, d.key, show D.l.party = i from d.l ▸ S.party] at R
  obtain ⟨y, g, fl, st⟩ : ∃ y g, openMaskedKey t.afterCommit i key ((h ++ [e])[6]?.elim 0 (·.2.2.2.word)) κ.revealed = .send y g ∧ ∀ z, y.step ≠ .testValue z :=
    ⟨_, _, rfl, by intro _ e; cases e⟩
  obtain ⟨κ', R'⟩ : ∃ κ', Goes X t h e s (query (.trade (some (stow (some (boardOf D'.l D'.kept))))) >>= κ') := by
    rw [fl, lateP, runState_send] at R
    exact ⟨_, Rest.send R (by rw [lively_eq st]; exact bo)⟩
  refine lands_on ok hb A (stage_late (by rw [hb.commit]; omega)) ok'.sited rfl (At.sound ok'.batch ok'.plain (by omega) (by omega))
    (by show stagedBy _ _ = _; rw [stagedBy, s0, if_pos ⟨rfl, tr⟩, h17]; rfl) R' fun s' l' _ _ st' wh W job tape lg => ?_
  have := Lo G k X key t D' i ((h ++ [e])[6]?.elim 0 (·.2.2.2.word)) κ.revealed s' (boardOf D'.l D'.kept) κ' e.2.2.1 c ((h ++ [e]).map (·.2.2.1.common)) fuel n l'
  simp only [eT] at this
  replace := this ok trivial At.party rfl s0 tr d.due (by simp [hD, committedOf, hb.ok.packed]) (fun τ u => (few τ u).trans_le (by
      obtain ⟨S', key, K, k, w, rfl⟩ := hb.form; exact hb.batch.1.2.2.2.2.1)) st' wh lg (by simp [hb.commit, h17]) (by omega) W bo
    (by rw [job, tape]; exact R)
  rw [coordBeforeCommitOn, pure_bind, gameEnd]
  simp only [List.getLast?_concat, Option.elim_some, map_eq_pure_bind]
  rw [dl] at this
  refine bind_right this fun _ y z _ ⟨a, b, u⟩ => trk_pure ⟨a, b, ?_⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀, (h ++ [e]).head? = some e₀ := by cases h <;> exact ⟨_, rfl⟩
  have long := u.length_le
  rw [if_neg (by simp at long; omega), S.sid _ he₀]
  obtain ⟨more, u⟩ := u
  rw [← u, List.headD_eq_head?_getD, List.head?_append, List.head?_map, he₀]; rfl
omit ok hnu hdr in
theorem send_plain (S : Stood X t i parts h l p) {x f} (e : p = .send x f) : h.length < 18 ∧ x.spread = false ∧ ∀ y, x.step ≠ .testValue y := by
  obtain ⟨a, -, rfl⟩ := Call.stage_fly stages hb.ok (gots_heard h ▸ S.flow.symm.trans e)
  rw [List.length_map] at a
  exact ⟨a, Call.sentAt_spread (by simp; omega), fun y => by rw [sentAt_step]; split_ifs <;> nofun⟩
theorem landed (St : Step) (Fo : Forms) (Lo : Loaded) (E : EndingPacked) : ∀ z m, m + z = 18 → Landed X k t i parts key nu dr task n m
  | 0, m, u => (show m = 18 from u) ▸ landed_done ok hb hnu hdr Lo
  | z + 1, m, u => by
    intro h e l p D s F c log fuel len _ C d A R au hf
    have S := stood hb C
    have ln : (h ++ [e]).length = m := by simp [len]
    have fw := Road.flows_packed hb.ok
    have fl := gots_heard _ ▸ S.flow.symm
    cases p with
    | ask x => exact x.elim
    | done κ => have := fw.done _ _ _ fl; rw [List.length_map, hb.commit] at this; omega
    | fail =>
      have := fw.fail _ _ fl
      rw [List.length_map] at this
      rw [coordBeforeCommitOn, map_eq_pure_bind, LawfulMonad.bind_assoc]
      · simp only [pure_bind]
        exact lands_fail ok hb A E C (by omega) (by omega) R au S.task rfl rfl
      all_goals nofun
    | send x f =>
      obtain ⟨-, sp, st⟩ := send_plain hb S rfl
      have hr : (h ++ [e]).length = 3 → e.2.2.2 = D.drawn := fun u => by
        rw [d.drawn, drawnAt, show 2 = h.length by omega, List.getElem?_concat_length]; rfl
      have bo := computes_boarding hb S d
      rw [Early.steps_send] at R
      have R' := Rest.send R (by rw [lively_eq st]; exact bo)
      rw [lively_eq st, sp] at R'
      obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
      refine lands_on ok hb A (stage_early (by rw [hb.commit]; omega)) ok rfl
        (sound_at ok hb S (by omega) (words_fit (m := fun _ => []) (S.task ▸ hb) S.attempts hnu hdr).1) (S.n.trans (by simp)) R'
        fun s' l' sub a st' wh W _ _ lg => ?_
      have := sends (task := task) (n := n) (c := c) (v := e.2.2.1) ok hb hnu hdr St Fo E C (by omega) sp d hr W st' wh ⟨fun u => ?_, fun u => ?_⟩
        (au l' a sub.subset) (landed St Fo Lo E z _ (by omega)) (fuel := fuel) (by omega)
      · simpa only [show l.n ≠ 0 by rw [S.n]; simp, if_false, decide_false] using this
      · obtain ⟨L, hL, K⟩ := A.log.1 (by omega)
        exact ⟨L, by rw [lg, if_pos (by simpa [boardAt, S.n] using u), hL]; rfl, K.mono sub.subset⟩
      · rw [lg, if_neg (by simpa [boardAt, S.n] using u)]
end Refine.MoulinMajorityFull.Coordinator.Both
