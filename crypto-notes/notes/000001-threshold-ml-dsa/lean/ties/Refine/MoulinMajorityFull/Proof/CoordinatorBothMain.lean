import Refine.MoulinMajorityFull.Proof.CoordinatorBothAudit
import Refine.MoulinMajorityFull.Proof.CoordinatorBothEnds
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open Refine.MoulinMajorityFull.Coordinator.Early
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
open MoulinMajority.ByteBlame.Road (Result auditStep wordsOf)
open Refine.MoulinMajorityFull.Coordinator.Early (first hostEnd hostLand zsOf tailB stepsFrom goOn took_two evals_taking evals_names evals_diths namesAt audited_mono)
variable {G : Setup} {X : Tables} {k : Kit G} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G}
  {p : PreCommit G (PrepResult G)} {log : List Point} {key : KeyInfo} {nu dr task : Bytes} {D : RunState G} {s : Session G} {F : Round G} {n fuel : ℕ}
  {c : Party G → ℕ} {e : Staged' G}

def Landed (X : Tables) (k : Kit G) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (key : KeyInfo) (nu dr task : Bytes) (n m : ℕ) : Prop :=
  ∀ h e l p D s F c log fuel, m = h.length + 1 → (∃ x f, (t.plan.party t i).after (gots h) = .send x f) → Chronicle X (Early.first t i parts) (h ++ [e]) l p →
  Desks t key nu dr (h ++ [e]) l D → Lands X log t parts h e s F → Goes X t h e s (stepsFrom p D) → Checked X log t h e s →
  fuel + h.length + 1 = 20 → Trk X log (hostLand k t i key n fuel s F c (h.map (·.2.2.1.common)))
    (coordBeforeCommitOn key task nu dr p l (h ++ [e]) e.2.2.1 e.2.2.2 c >>= gameEnd t i key n) (Agree X t parts)
theorem signer (ok : Sited k t i) : i ∈ t.signers := t.after_old ▸ indexed_old ok.after
theorem awaits_first (ok : Sited k t i) (hb : Packed t) (S : Stood X t i parts h l p) (lt : h.length < 18) (word) :
    ∃ j ∈ l.task.parties, (boardAt t h l word).Awaits l.task j := by
  have hi := t.keepers_subset (signer ok)
  have hd : i ∈ t.dealers := by
    have := ok.least
    obtain ⟨S', key, K, k, w, rfl⟩ := hb.form
    simp only [Task.partyList] at this
    simp only [Task.dealers]
    cases e : (Task.batch S' key ⟨K, k + 1, w⟩).parties.sort (· ≤ ·) with
    | nil => rw [e] at this; cases this
    | cons a L => rw [e] at this; cases this; simp
  refine ⟨i, S.task ▸ hi, ?_⟩
  have ho := mem_olds.2 hi
  simp only [Board.Awaits, boardAt, Link.fields, S.attempts, if_true, S.task, S.n]
  obtain ⟨S', key, K, k, w, rfl⟩ := hb.form
  generalize h.length = m at lt
  interval_cases m <;> simp [Task.rounds, Field.senders, hd, ho]
theorem sums_form (hb : Packed l.task) (tr : l.attempts = 0) (len : l.n = h.length) {word m} (two : m ≠ 2) (u : Field.packed m ∈ l.fields) :
    ∃ v, (boardAt t h l word).sums = MoulinMajority.pack [(false, t.slots * coverCount t)] v := by
  obtain ⟨rfl, a, b⟩ := packed_at hb tr u
  obtain ⟨e, he⟩ : ∃ e, h[1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have : (boardAt t h l word).sums = coverSums t e.2.1 := by
    rw [boardAt]; dsimp only
    rw [if_neg (by omega), he, Option.elim_some]
  rw [this, coverSums]; exact ⟨_, rfl⟩
theorem sound_at (ok : Sited k t i) (hb : Packed t) (S : Stood X t i parts h l p) (lt : h.length < 18) {word} (w : WordFits l word) :
    (boardAt t h l word).Sound t := by
  have a := awaits_first ok hb S lt word
  rw [S.task] at a
  have b := @sums_form G t h l (S.task ▸ hb) S.attempts S.n word
  have n : (boardAt t h l word).n < 32 := S.n.trans_lt (by omega)
  have on := boardAt_on (t := t) (h := h) (l := l) word
  have w' : WordFits l (boardAt t h l word).word := w
  have F : (boardAt t h l word).fields = l.fields := rfl
  generalize boardAt t h l word = B at *
  exact ⟨n, a, l, S.task, on, w', by rw [S.attempts]; omega, by rw [S.live]; omega, by rw [S.taken]; omega, fun _ two u => b two (F ▸ u)⟩
theorem squared_iff (hb : Packed l.task) (tr : l.attempts = 0) (len : l.n = h.length) (word m) :
    (boardAt l.task h l word).Squared l.task m ↔ ¬ (l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (bodies l.task m)) := by
  by_cases two : l.n = 2
  · have rd {g s} (a : g < roots l.task) (b : s < l.task.slots) : (boardAt l.task h l word).read l.task m g s = (typed l.task h).read l.task 3 (bodies l.task m) g s := by
      rw [read_eq hb (by omega) (by omega) (by omega) (by rw [two]; exact a.trans_le (by simp [openedIn, Packed.ahead, zeroed, roots])) b, two]
    have : Field.packed 3 ∈ (boardAt l.task h l word).fields := by show _ ∈ l.fields; rw [(fields_at hb tr).2.2.1 two]; simp
    simp only [Board.Squared, RoundLog.SquaresOk, this, two, true_and, not_not, true_imp_iff]
    exact forall₂_congr fun g a => forall₂_congr fun s b => by rw [rd a b]
  · exact ⟨fun _ u => two u.1, fun _ u => absurd (packed_at hb tr u).1 (by omega)⟩
theorem readers_at (hb : Packed l.task) (tr : l.attempts = 0) (le : l.n ≤ 17) (word) : (boardAt l.task h l word).readers l.task = (stage l.task (l.n + 1)).partyList := by
  rw [readers_eq]
  show (if l.fields.any isCommit then _ else _) = _
  obtain ⟨S, key, K, k, w, ht⟩ := hb.form
  rw [Link.fields, if_pos tr, ht]
  generalize l.n = n at le
  interval_cases n <;> rfl
variable (ok : Sited k t i) (hb : Packed t) (hnu : nu.length = 64) (hdr : dr.length = 64)
include ok hb hnu hdr
theorem sends (St : Step) (Fo : Forms) (E : EndingPacked) {x f v r} (C : Chronicle X (Early.first t i parts) h l (.send x f)) (lt : h.length < 18)
    (sp : x.spread = false) (d : Desks t key nu dr h l D) (hr : h.length = 3 → r = D.drawn)
    (W : Waits X s (boardAt t h l (boardWord X key nu dr l h)) fun got =>
      (RunState.landing (boardAt t h l (boardWord X key nu dr l h)) false got >>= goOn x f).run D >>= readied)
    (st : s.t = t) (wh : s.whole = t) (lg : (h.length < 17 → ∃ L, s.log = some (L.open l.fields) ∧ Keeps X log t parts h h.length L) ∧ (17 ≤ h.length → s.log = none))
    (au : Audited X log t h) (ih : Landed X k t i parts key nu dr task n (h.length + 1)) (hf : fuel + h.length + 1 = 20) :
    Trk X log (rounds ofModel t i (model k.K key).run (fuel + 1) s v
        (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) (l.n = 0) c (h.map (·.2.2.1.common)) >>= hostEnd k t i key n)
      (coordBeforeCommitOn key task nu dr (.send x f) l h v r c >>= gameEnd t i key n) (Agree X t parts) := by
  have S := stood hb C
  obtain rfl := S.task
  generalize hw : boardWord X key nu dr l h = bw at W
  rw [earlyOn_send hb, LawfulMonad.bind_assoc]
  refine St G k X _ _ _ (fun _ h => some h) s _ _ l l.task l.task i fuel v _ _ c _ log _ _ _ ok ok Subset.rfl st wh
    (stage_early (by rw [List.length_map, hb.commit]; omega)) W (boardAt_on bw) (awaits_first ok hb S lt bw)
    (fun w at' log' y _ some' is => ?_) fun w at' log' F lg' sub no hF hm rel => ?_
  · simp only [if_pos some', pure_bind]
    exact agree_found is (by simpa using lt)
  simp only [if_neg no, LawfulMonad.bind_assoc, decide_eq_true_eq]
  generalize (if l.n = 0 then at' else c) = c
  have fit' : Fitted l (wordsOf l w) := Road.fitted_words no
  generalize wordsOf l w = m at hm rel fit' ⊢
  refine Trk.skip (evals_wording m) (Trk.skip (evals_taking l _) ?_)
  have wf := (words_fit (X := X) (key := key) (h := h) (m := m) hb S.attempts hnu hdr).2
  obtain ⟨a1, a2, a3, -, -, a6⟩ := Fo G k X (boardAt l.task h l bw) l i m _ ok (boardAt_on bw) fit' wf (hw ▸ speaks hb S.attempts S.n)
  rw [view_eq hb S.attempts S.n] at a1 a2 a3 a6
  generalize gameWord X key nu dr l h m = word at *
  obtain ⟨l', r', x', ev, land⟩ := a6 D false d.l (S.party ▸ l.task.keepers_subset (signer ok)) rfl
  obtain ⟨rfl, rfl⟩ := took_two ev
  have C' := Chronicle.step C fit' wf ev
  have S' := stood hb C'
  have said : (viewOf l h m word).said = fun _ => none := rfl
  generalize viewOf l h m word = v' at *
  generalize hr' : (Early.took X l v').2.1 = r' at *
  have n' := S'.n
  rw [List.length_append, List.length_singleton] at n'
  have noted (u : h.length < 17) : ∃ L, lg' = some L ∧ Keeps X log' l.task parts (h ++ [(l, m, v', r')]) h.length L := by
    obtain ⟨L, hL, K⟩ := lg.1 u
    rw [hL] at rel
    cases rel with | some N => exact ⟨_, rfl, (K.mono sub.subset).noted S rfl N⟩
  by_cases sq : l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (bodies l.task m)
  · have two : h.length = 2 := S.n ▸ sq.1
    obtain ⟨L, rfl, K⟩ := noted (by omega)
    have ns : ¬ F.b.Squared s.t F.m := by rw [hF, hm, st, squared_iff hb S.attempts S.n]; exact not_not.2 sq
    rw [if_pos sq, LawfulMonad.bind_assoc]
    simp only [pure_bind]
    refine Trk.call (land_ends (l := []) (h' := { s with log := some L, round := none, live := false }) (s := { s with log := some L, round := none }) W.live (by rw [if_neg ns]; exact runs_pure _) fun L' u _ => ?_)
      (onward_error (by simp [hb.commit]; omega) ?_)
    · cases u; exact st ▸ K.whole hb S' (by omega) (.inr (by rw [List.length_append]; rfl))
    · refine ending_at (l' := l) E ok hb C' (by simp; omega) (by simp; omega) (K.logged hb (by simp; omega) (.inr ⟨two, by simp; omega⟩))
        (fun e he => by rw [List.getElem?_eq_none (by simp; omega)] at he; cases he) rfl (if_neg (show l.n ≠ 0 by omega)).symm
        (if_neg (show l.n + 1 ≠ 2 by omega)).symm (by exact st) ?_ (show (h.map (·.2.2.1.common)).length < 18 by simp; omega)
      show Option.map _ (Option.filter _ (some L)) = _
      rw [Option.filter_some, if_pos (by simp [W.opened, W.found, boardAt, sq.1])]; rfl
  rw [if_neg sq]
  have hc : (boardAt l.task h l bw).cargo l.task m = cargoAt l.task h (l, m, v', r') := congrArg (Cargo.mk · _) a1
  rw [hc] at land
  simp only [Bool.false_eq_true, if_false] at land
  generalize hD : ({ D with
    l := (Early.took X l v').1, past := D.past ++ [cargoAt l.task h (l, m, v', r')]
    drawn := if (Early.took X l v').1.n = 3 then r' else D.drawn, form := firstForm l.fields, shares := r'.list } : RunState G) = D' at land
  have d' : Desks l.task key nu dr (h ++ [(l, m, v', r')]) (Early.took X l v').1 D' := by
    subst hD
    refine ⟨rfl, d.key, d.nu, d.dr, by rw [pastOf, map_prefix fun h e _ => cargoAt l.task h e]; exact congrArg (· ++ _) d.past, d.due, ?_, d.kept⟩
    dsimp only
    unfold drawnAt
    split_ifs with u
    · rw [show 2 = h.length by omega, List.getElem?_concat_length]; rfl
    · rw [d.drawn, drawnAt]
      rcases lt_or_ge 2 h.length with a | a
      · rw [List.getElem?_append_left a]
      · rw [List.getElem?_eq_none a, List.getElem?_eq_none (by simp; omega)]
  have A : Lands X log' l.task parts h (l, m, v', r') { s with log := lg', round := none } F := by
    refine ⟨st, W.live, rfl, W.done, W.ready, W.last, W.opened.trans (congrArg (· + 1) S.n), W.inquiry, W.found, W.noted, W.failed, wh,
      by rw [hF, hm, hc], fun j => by rw [hF, hm, a2], by rw [hF, readers_at hb S.attempts (by rw [S.n]; omega), S.n], hF ▸ a3, said,
      by rw [hF, hm, squared_iff hb S.attempts S.n]; exact sq, fun u => ?_, fun u => ?_⟩
    · obtain ⟨L, rfl, K⟩ := noted u
      refine ⟨_, rfl, ?_⟩
      unfold keptOwn
      simp only [st, hF, hm, hc]
      exact K.landed hb S'
    · rw [lg.2 u] at rel; cases rel; rfl
  have R : Goes X l.task h (l, m, v', r') { s with log := lg', round := none }
      ((RunState.after x.lists false >>= fun _ => earlyP role (f r' r'.list) >>= tailB).run D' >>= readied) := by
    have := (W.rest.trade (cargoAt l.task h (l, m, v', r')).got).step land
    rw [goOn, sp] at this
    simpa only [Goes, List.map_append, List.map_cons, List.map_nil] using this
  rw [run_bind] at R
  have on (R : Goes X l.task h (l, m, v', r') { s with log := lg', round := none } (stepsFrom (f r' r'.list) D'))
      (au) := ih h _ _ _ D' _ F c log' fuel rfl ⟨_, _, S.flow.symm⟩ C' d' A R au hf
  have k0 := hb.ok.packed
  by_cases three : l.n = 3
  · have h3 : h.length = 3 := S.n ▸ three
    have e : (RunState.after x.lists false).run D' = D'.audit >>= fun _ => pure ((), D') := by
      simp only [RunState.after, StateT.run_bind, StateT.run_get, pure_bind, d'.l, S'.attempts, S'.task, k0, if_false, n', h3]
      simp [up]
    rw [e, LawfulMonad.bind_assoc] at R
    have hr' : r = D'.drawn := by rw [← hD, hr h3]; exact (if_neg (by rw [n']; omega)).symm
    obtain ⟨b1, b2⟩ := audit_rest hb S h3 S' rfl d' hr' R
    rw [if_pos three, auditStep, LawfulMonad.bind_assoc]
    refine Trk.skip evals_names ?_
    by_cases nm : namesAt X l h m ≠ []
    · rw [if_pos nm, pure_bind]
      refine lands_names ok hb A (by omega) ((List.filter_sublist).trans ?_) nm (b1 nm)
      exact (List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) (List.subperm_of_subset (sort_nodup _ _) Road.rounders_olds)
        (pairwise_sort _ _) (pairwise_sort _ _))
    · obtain ⟨b2, b3, b4⟩ := b2 (not_not.1 nm)
      rw [if_neg nm, LawfulMonad.bind_assoc]
      refine Trk.skip (evals_diths (S.nu (by omega))) ?_
      by_cases bd : Early.Bounded X l h m r
      · erw [if_neg (not_not.2 bd)]
        exact on (by simpa only [pure_bind, Goes, stepsFrom] using b2 bd) fun l' u _ => b4 l' u
      · erw [if_pos bd]
        rw [LawfulMonad.bind_assoc]
        simp only [pure_bind]
        exact lands_fail ok hb A E C' (by omega) (by omega) (b3 bd) (fun l' u _ => b4 l' u) rfl
          (if_neg (show l.n ≠ 0 by omega)).symm (if_neg (show l.n + 1 ≠ 2 by omega)).symm
  · have h3 : h.length ≠ 3 := S.n ▸ three
    have e : (RunState.after x.lists false).run D' = pure ((), D') := by
      simp only [RunState.after, StateT.run_bind, StateT.run_get, pure_bind, d'.l, S'.attempts, S'.task, k0, if_false, n']
      rw [if_pos ⟨trivial, by omega⟩, if_neg (by omega)]; rfl
    rw [e, pure_bind] at R
    rw [if_neg three]
    refine on R fun l' _ u e he => ?_
    have lt := (List.getElem?_eq_some_iff.1 he).1
    rw [List.length_append, List.length_singleton] at lt
    rw [List.getElem?_append_left (by omega)] at he
    have e0 : (h ++ [(l, m, v', r')])[0]? = h[0]? := List.getElem?_append_left (by omega)
    simp only [RoundLog.octets, e0]
    exact audited_mono au (List.Subset.trans sub.subset u) e he
end Refine.MoulinMajorityFull.Coordinator.Both
