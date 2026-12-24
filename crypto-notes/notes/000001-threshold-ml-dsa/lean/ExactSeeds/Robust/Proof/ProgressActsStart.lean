import ExactSeeds.Robust.Proof.ProgressActsOnward
import ExactSeeds.Robust.Proof.StepReplyFold
/-! Progress: all honest members close, start a run, or open an audit. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u v : Y.G.Sight} {o o' : Y.G.H → Y.G.Answer Y.ρ} {h : Pledge Y}
  {j : Y.G.H}
theorem list_fails' (A : J.At m u o h w) (r : u.Reveals Y.X.t) {E} (op : Opens u o h E) (z : ¬ Zero u h E)
    (run : Runs (toAll Y.H Y.E u.O fun j => .reply j u.au (((m.note u o).tasks u.au j).length - 1) 0 none (some E)) w o' w') :
    J.Paused (m.note u o) u w' ∧ Apart univ w w' := by
  have P := A.paused
  have go : u.Goes Y.X.t := by
    obtain ⟨k, a, g, q⟩ := r
    simp [Sight.Goes, q]
  obtain ⟨base, ap, K, -⟩ := toAll_last (Base (m.note u o)) (fun _ => True) (fun j _ p' => Still (w.own j) p')
    (fun j hj w₁ y w₂ b _ eq ask => by
      have S := A.spoken j (A.online ▸ hj)
      obtain ⟨z', s, ρ, ez, hs, fp, rings, es, rt, nl, ng, -⟩ := S.reveal r
      obtain rfl : z' = E j := Answer.revealed.inj (ez.symm.trans (op j (mem_sdiff.1 hj).1).1)
      exact ⟨reply_base b ask, reply_apart ask, eq ▸ reply_fails (n := newest m u.au j) (s := s) (by rw [eq, S.task, if_pos go]) r
        (eq ▸ ⟨hs, by rw [rt]; nofun, nl, ng, es⟩) (fun k => z fun c hc => fp ▸ k c ((rings c).2 hc)) ask, trivial⟩) P.base run A.member
  refine ⟨{ P with base := base, planned := P.planned.apart ap, noted := P.noted.apart ap, mirror := fun j hc => ?_ }, ap.mono (subset_univ _)⟩
  by_cases hj : j ∈ u.O
  · exact (P.mirror j hc).still (K j (mem_sdiff.2 ⟨hj, hc⟩))
  · rw [ap.others j fun k => hj (mem_sdiff.1 k).1]
    exact P.mirror j hc
theorem close_all' {O : Finset Y.G.H} {n : Y.G.H → ℕ} (run : Runs (toAll Y.H Y.E O fun j => .plain (.closeRun j (n j))) w o w') (R : Rest m w) :
    Rest m w' ∧ Apart univ w w' ∧ ∀ J : Turn Y, J.Shut m v w → J.Shut m v w' := by
  obtain ⟨base, ap, K, -⟩ := toAll_own (Base m) (fun j _ p' => Still (w.own j) p' ∧ p'.ended = (w.own j).ended ∧
      p'.party.refused = (w.own j).party.refused)
    (fun j _ w₁ y w₂ b _ eq ask => ⟨act_base (j := j) (x := .plain (.closeRun j (n j))) rfl b (fun _ _ k => nomatch k) ask,
      act_apart (j := j) (x := .plain (.closeRun j (n j))) rfl ask, eq ▸ close_act ask⟩) R.base run
  have K' (j) : Still (w.own j) (w'.own j) ∧ (w'.own j).ended = (w.own j).ended ∧ (w'.own j).party.refused = (w.own j).party.refused := by
    by_cases hj : j ∈ O \ Y.X.C
    · exact K j hj
    · rw [ap.others j hj]
      exact ⟨⟨fun _ => rfl, rfl, rfl, fun _ => Iff.rfl, rfl, rfl⟩, rfl, rfl⟩
  refine ⟨⟨base, fun j hc => (R.mirror j hc).still (K' j).1, fun j z hz => ?_⟩, ap.mono (subset_univ _), fun J S => { S with
    base := base, planned := S.planned.apart ap, pinned := pinned_level ap.level S.pinned, noted := S.noted.apart ap
    mirror := fun j hc => (S.mirror j hc).still (K' j).1, ended := fun j hj => by rw [(K' j).2.1, (K' j).2.2]; exact S.ended j hj }⟩
  obtain ⟨a, b, c⟩ := R.views j z hz
  exact ⟨a, pinned_level ap.level b, c⟩

theorem first_congr (e : m'.reqs = m.reqs) (e' : m'.digest = m.digest) (r l) : m'.naming r l = m.naming r l ∧ m'.first r l = m.first r l := by
  have tag : m'.tag = m.tag := by funext x; rw [Mem.tag, Mem.tag, e']
  exact ⟨by rw [Mem.naming, Mem.naming, tag], by funext g; rw [Mem.first, Mem.first, tag, e]⟩
theorem Keeps.facts (k : Keeps m m') : (Y.X.Named m J.r → Y.X.Named m' J.r) ∧ (J.Made m → J.Made m') ∧ (J.Planned m w → J.Planned m' w) := by
  unfold Setup.Named Turn.Made Turn.Planned
  rw [k.1, k.2.1]
  exact ⟨id, id, id⟩
theorem Mirror.open_out {b p au O} (k : Mirror m b j p) (hj : j ∉ O) : Mirror (openAll au O m) b j p := by
  obtain ⟨-, tr, len⟩ := keeps_open (m := m) au O
  have len' (a) : ((openAll au O m).tasks a j).length = (m.tasks a j).length := by rw [len]; simp [hj]
  exact ⟨⟨fun a => (k.counted.tasks a).trans (len' a).symm, k.counted.runs.trans (len' _).symm, k.counted.opened.trans (len' _).symm⟩,
    tr ▸ k.trail, k.seats, k.audits⟩
theorem start_at' (R : J.Ready m w) {g} (run : Runs (toAll Y.H Y.E J.r.O (.start · J.r [J.lay])) w o w')
    (e : Y.T (.name (m.naming J.r [J.lay])) = some g) :
    J.At (openAll false J.r.O m) (m.first J.r [J.lay] g) o (none, fun _ => none) w' ∧ Apart univ w w' ∧ J.r ∈ w'.L.started := by
  obtain ⟨k, tr, len⟩ := keeps_open (m := m) false J.r.O
  have ran : J.Ran m (m.first J.r [J.lay] g) := ⟨g, e, .refl⟩
  have au : (m.first J.r [J.lay] g).au = false := Taking.au_false (r := J.r) rfl
  have top : (m.first J.r [J.lay] g).step Y.X.t = .top := rfl
  obtain ⟨⟨base, -⟩, ap, K, M⟩ := toAll_last (fun w₁ => Base m w₁ ∧ ∀ r' ∈ w₁.L.started, r' = J.r ∨ r' ∈ w.L.started)
    (fun w₂ => J.r ∈ w₂.L.started) (fun j z p' => Speaks ((w.own j).tasks false).length (m.first J.r [J.lay] g) g z j { w.own j with
      tasks := update (w.own j).tasks false ((w.own j).tasks false ++ [none]), party := startAt (w.own j).party J.r } p')
    (fun j hj w₁ z w₂ ⟨b, st⟩ a eq ask => by
      obtain ⟨e₁, e₂⟩ := first_congr b.reqs b.digest J.r [J.lay]
      have may : MayStart w₁.st j J.r := by
        have := R.may j hj
        unfold MayStart State.preparers at this ⊢
        rwa [a.batches, show w₁.st.party j = w.st.party j from congrArg Own.party eq]
      have sp := start_act (mem_sdiff.1 hj).2 may ⟨R.named.1, R.named.2.1, fun y hy => (R.named.2.2.2.1 y hy).1⟩ (e₁ ▸ e) ask
      rw [e₂, eq] at sp
      have st' : w₂.L.started = J.r :: w₁.L.started := by rw [ask.2.1]; rfl
      refine ⟨⟨act_base (j := j) (x := .start j J.r [J.lay]) rfl b (fun r l q c hc => ?_) ask, fun r' h' => ?_⟩,
        act_apart (j := j) (x := .start j J.r [J.lay]) rfl ask, sp, st' ▸ List.mem_cons_self⟩
      · cases q
        obtain rfl : c = (J.b, 0) := by simpa [J.attempts] using hc
        exact ⟨by rw [R.len]; dsimp only; omega, fun r' h' q => (st r' h').resolve_right fun o => lt_irrefl _ (R.started r' o _ q)⟩
      · exact (List.mem_cons.1 (st' ▸ h')).elim .inl (st r')) ⟨R.base, fun _ => .inr⟩ run (Setup.honest (u := m.first J.r [J.lay] g) J.large)
  have hn (j) (hj : j ∈ J.r.O \ Y.X.C) : ((w.own j).tasks false).length = newest (openAll false J.r.O m) false j := by
    rw [newest, len, (R.mirror j (mem_sdiff.1 hj).2).counted.tasks]
    simp [(mem_sdiff.1 hj).1]
  refine ⟨⟨base.mono k, k.facts (w := w).1 R.named, k.facts (w := w).2.1 R.made, k.1 ▸ R.len, k.facts.2.2 (R.planned.apart ap),
    .inl (ran.mono k), pinned_level ap.level (R.pinned g), top ▸ nofun, ⟨fun j z hz => ?_, fun j => ?_, fun j z hz q => ?_, fun j => ?_⟩,
    fun j hc => ?_, fun j hj => ?_, fun ⟨_, _, _, q⟩ => (nomatch top.symm.trans q), fun q => nomatch top.symm.trans q⟩,
    ap.mono (subset_univ _), M⟩
  · obtain ⟨a, b, c, d⟩ := R.views j z (tr ▸ hz)
    exact ⟨leads_mono a k, pinned_level ap.level b, c, .inl d⟩
  · refine (List.countP_eq_zero.2 fun z hz => ?_).le.trans (Nat.zero_le _)
    simpa using (R.views j z (tr ▸ hz)).2.2.2
  · have := (R.views j z (tr ▸ hz)).2.2.2
    rw [q] at this
    exact (lt_irrefl _ this).elim
  · refine List.pairwise_of_forall_mem_list fun z hz _ _ q => ?_
    have := (R.views j z (tr ▸ hz)).2.2.2
    rw [q] at this
    exact (lt_irrefl _ this).elim
  · rw [au]
    have M := R.mirror j hc
    by_cases hj : j ∈ J.r.O
    · refine (K j (mem_sdiff.2 ⟨hj, hc⟩)).mirror ⟨⟨fun a => ?_, ?_, ?_⟩, tr ▸ M.trail, M.seats, M.audits⟩
        (au ▸ hn j (mem_sdiff.2 ⟨hj, hc⟩)) hj
      · rw [len, ← M.counted.tasks]
        cases a <;> simp [hj]
      · rw [len, ← M.counted.runs]
        simp [hj, startAt]
      · rw [len, ← M.counted.opened]
        simp
    · rw [ap.others j fun k => hj (mem_sdiff.1 k).1]
      exact (M.open_out hj).note_out hj
  · rw [au, ← hn j hj]
    have M := R.mirror j (mem_sdiff.1 hj).2
    refine (K j hj).spoken (by simp [au]) (fun r q => ?_) nofun fun ⟨_, _, _, q⟩ => by cases top.symm.trans q
    cases q
    refine ⟨true, ?_, by simp [Sight.Goes, top]⟩
    rw [M.counted.tasks, ← M.counted.runs]
    simp [startAt, Mem.first]
theorem audit_at' (S : J.Shut m v w) {g} (run : Runs (toAll Y.H Y.E J.r.O (.audit · [(J.b, 0)])) w o w')
    (e : Y.T (.audit [((v.seen 0).tag, v.g)]) = some g) :
    J.At (openAll true J.r.O m) (auditing Y.X.t (J.shut v) [] g) o (none, fun _ => none) w' ∧ Apart univ w w' := by
  obtain ⟨k, tr, len⟩ := keeps_open (m := m) true J.r.O
  obtain ⟨u, e', y, ran, gv, ev, sh⟩ := S.last
  have cu : J.Course m (auditing Y.X.t (J.shut v) [] g) := .inr ⟨u, e', y, _, g, ran, gv, sh, e, .refl⟩
  have key : (auditing Y.X.t (J.shut v) [] g).key = .inr [(J.shut v).1] := rfl
  have au : (auditing Y.X.t (J.shut v) [] g).au = true := au_iff.2 ⟨_, key⟩
  have vau : v.au = false := Taking.au_false (r := J.r) (ev ▸ (after_key (.single gv.follows)).1.trans ran.key)
  have lu := cu.leads S.named
  obtain ⟨eO, fit, -, nm, -⟩ := cu.facts S.named
  have nr := ((Leads.grown lu).first rfl).not_reveals
  have name : (J.shut v).1.name = (J.b, 0) := J.name_zero
  have step : ∃ s, (auditing Y.X.t (J.shut v) [] g).step Y.X.t = s ∧ s ≠ .stop ∧ s ≠ .release 0 := by
    have : (auditing Y.X.t (J.shut v) [] g).view = [] ∨ (auditing Y.X.t (J.shut v) [] g).view = [.tick] := by
      change Sight.skips _ _ = [] ∨ Sight.skips _ _ = _
      unfold Sight.skips
      split_ifs
      exacts [.inr rfl, .inl rfl]
    have tk : (auditing Y.X.t (J.shut v) [] g).task = .audit [(J.shut v).1] := rfl
    rcases this with q | q <;> simp [Sight.step, q, tk]
  obtain ⟨s, hs, s₁, s₂⟩ := step
  have old {j z} (hz : z ∈ m.trail j) (q : ¬ (z.u.seen 0).name.1 < J.b) : z.u.au = false ∧ z.n = newest m false j := by
    obtain ⟨-, a, -, b⟩ := (S.noted.views j z hz).2.2.2.resolve_left q
    have : z.u.au = false := by
      by_contra c
      simp [vau] at b
      exact c b
    exact ⟨this, this ▸ a⟩
  obtain ⟨base, ap, K, -⟩ := toAll_own (Base m) (fun j z p' => Speaks ((w.own j).tasks true).length (auditing Y.X.t (J.shut v) [] g) g.1 z j
      { w.own j with
        tasks := update (w.own j).tasks true ((w.own j).tasks true ++ [none]), party := auditAt (w.own j).party [(J.shut v).1]
        opened := (w.own j).opened ++ [[(J.b, 0)]] } p')
    (fun j hj w₁ z w₂ b a eq ask => by
      have M := S.mirror j (mem_sdiff.1 hj).2
      refine ⟨act_base (j := j) (x := .audit j _) rfl b (fun _ _ k => nomatch k) ask, act_apart (j := j) (x := .audit j _) rfl ask,
        eq ▸ audit_act (mem_sdiff.1 hj).2 (eq ▸ (S.ended j hj).1) (eq ▸ ?_) e (eq ▸ ⟨fun q => (nr q).elim, fun x c => ⟨?_, eO ▸ hj,
          ((Leads.grown lu).check c).1⟩⟩) ask⟩
      · refine ⟨nofun, by simp, by simp, fun y hy => ?_⟩
        obtain rfl := List.mem_singleton.1 hy
        refine ⟨(S.ended j hj).2, by simp, fun l hl q => ?_⟩
        obtain ⟨y, hy, q⟩ := List.mem_map.1 q
        have := M.audits l hl y hy
        rw [q, name] at this
        exact lt_irrefl _ this
      · by_contra q
        obtain ⟨z, hz, ez⟩ := M.seats _ q
        have same := Leads.unique S.base.tidy (S.noted.views j z (M.trail ▸ hz)).1 lu ez
        have := (old (M.trail ▸ hz) (by rw [same, nm]; exact lt_irrefl _)).1
        rw [same, au] at this
        cases this) S.base run
  have hn (j) (hj : j ∈ J.r.O \ Y.X.C) : ((w.own j).tasks true).length = newest (openAll true J.r.O m) true j := by
    rw [newest, len, (S.mirror j (mem_sdiff.1 hj).2).counted.tasks]
    simp [(mem_sdiff.1 hj).1]
  refine ⟨⟨base.mono k, k.facts (w := w).1 S.named, k.facts (w := w).2.1 S.made, k.1 ▸ S.len, k.facts.2.2 (S.planned.apart ap),
    cu.mono k, pinned_level ap.level ?_, hs ▸ s₁, ⟨fun j z hz => ?_, fun j => ?_, fun j z hz => S.noted.keyed j z (tr ▸ hz),
      fun j => tr ▸ S.noted.ordered j⟩,
    fun j hc => ?_, fun j hj => ?_, fun q => (nr q).elim, fun q => (s₂ (hs.symm.trans q)).elim⟩, ap.mono (subset_univ _)⟩
  · subst ev
    exact pinned_audit ran S.named S.pinned
  · obtain ⟨a, b, c, d⟩ := S.noted.views j z (tr ▸ hz)
    refine ⟨leads_mono a k, pinned_level ap.level b, c, (Classical.em _).imp_right fun q => ?_⟩
    obtain ⟨o₁, o₂⟩ := old (tr ▸ hz) q
    refine ⟨(d.resolve_left q).1, ?_, fun q => ?_, fun _ => au⟩
    · rw [o₂, o₁, newest, newest, len]
      simp
    · rw [o₁, au] at q
      cases q
  · rw [tr, spent, au, eO]
    exact S.noted.count j
  · rw [au]
    have M := S.mirror j hc
    by_cases hj : j ∈ J.r.O
    · refine (K j (mem_sdiff.2 ⟨hj, hc⟩)).mirror ⟨⟨fun a => ?_, ?_, ?_⟩, tr ▸ M.trail, M.seats, fun l hl y hy => ?_⟩
        (au ▸ hn j (mem_sdiff.2 ⟨hj, hc⟩)) (eO ▸ hj)
      · rw [len, ← M.counted.tasks]
        cases a <;> simp [hj]
      · rw [len, ← M.counted.runs]
        simp [auditAt]
      · rw [len, ← M.counted.opened]
        simp [hj]
      · rcases List.mem_cons.1 hl with rfl | hl
        · rw [List.mem_singleton.1 hy, name]
          exact Nat.lt_succ_self _
        · exact (M.audits l hl y hy).trans (Nat.lt_succ_self _)
    · rw [ap.others j fun k => hj (mem_sdiff.1 k).1]
      exact ((M.mono (Nat.le_succ _)).open_out hj).note_out (eO ▸ hj)
  · rw [au, ← hn j hj]
    have M := S.mirror j (mem_sdiff.1 hj).2
    refine (K j hj).spoken (by simp [au]) nofun (fun l q => ?_) fun q => (nr q).elim
    cases key.symm.trans q
    rw [M.counted.tasks, ← M.counted.opened]
    simp [name]
end ExactSeeds.Robust.Proof.Progress
