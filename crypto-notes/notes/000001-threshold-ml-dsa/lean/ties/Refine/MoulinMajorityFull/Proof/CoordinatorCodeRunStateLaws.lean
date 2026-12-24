import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateDeal
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateWord
import Refine.MoulinMajorityFull.Proof.CoordinatorFirstKeep
import Refine.MoulinMajorityFull.Proof.CoordinatorNoPoints
open _root_.Rust MoulinMajority
open moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts moulin_majority_full.link.received moulin_majority_full.prep
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {c : quorum.Quorum} {i j : Party G}
variable {d : Relay} {D : RunState G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.Batch

structure EarlyAt (D₀ : RunState G) (first : Received) (n : ℕ) (d : Relay) (D : RunState G) : Prop where
  (runState : RunStateAt D₀.l.task D₀.l.task d D) (before : Before D) (next : D.l.n + 1 = n) (past : D.past.length = D.l.n)
  (one : FirstIs D₀.l.task first (D.past.getD 0 {})) (audited : 3 ≤ D.l.n → D.l.audited = D.drawn.audited)
  (same : D.key = D₀.key ∧ D.nu = D₀.nu ∧ D.dr = D₀.dr ∧ D.l.party = D₀.l.party ∧ D.zs = D₀.zs ∧ D.due = D₀.due)
def EarlyMid (D₀ : RunState G) (first ld : Received) (d : Relay) (D : RunState G) : Prop :=
  EarlyAt D₀ first 5 d D ∧ FourthIs D₀.l.task ld (D.past.getD 3 {})
namespace AtRunState'
theorem before_landed (X : Tables) (h : Before D) (c) : Before (landed X D false c).2 := ⟨h.attempts, h.start, h.small, h.nu, h.dr⟩
theorem past_landed (X : Tables) (c) {n} (h : n < D.past.length) : (landed X D false c).2.past.getD n {} = D.past.getD n {} :=
  List.getD_append _ _ _ _ h
theorem past_new (X : Tables) (c) : (landed X D false c).2.past.getD D.past.length {} = c := by
  show (D.past ++ [c]).getD _ {} = c; simp
theorem _root_.Refine.MoulinMajorityFull.Coordinator.EarlyAt.step {X : Tables} {D₀ first n d' c} (h : EarlyAt D₀ first n d D) (a : RunStateAt D₀.l.task D₀.l.task d' (landed X D false c).2) :
    EarlyAt D₀ first (n + 1) d' (landed X D false c).2 := by
  have n0 := h.runState.2.2.1; have p := h.past
  refine ⟨a, before_landed X h.before c, congrArg (· + 1) h.next, by show (D.past ++ [c]).length = D.l.n + 1; simp [p],
    by rw [past_landed X c (by omega)]; exact h.one, fun u => ?_, h.same⟩
  show (if D.l.n + 1 = 3 then _ else D.l.audited) = (if D.l.n + 1 = 3 then _ else D.drawn).audited
  split_ifs with e
  exacts [rfl, h.audited (by have : 3 ≤ D.l.n + 1 := u; omega)]
theorem dy_landed (X : Tables) (c) (h : 2 < D.past.length) : (landed X D false c).2.dy = D.dy := funext fun n => by
  rw [RunState.dy, RunState.dy, past_landed X c h]; rfl
theorem images_landed (X : Tables) (c) (h : 3 < D.past.length) : (landed X D false c).2.images = D.images := by
  rw [RunState.images, RunState.images, past_landed X c h]; rfl
theorem sendAfter_run (b e li sp st) : (sendAfter role b e li sp st).run D = (((role (G := G)).head b e li sp st).run D >>= fun z => match z.1 with
    | .last m => pure (.last m, z.2)
    | .done y => (RunState.after li sp).run z.2 >>= fun u => pure (.done (y.r, y.lst), u.2)) := by
  simp only [sendAfter, Role.oneRound, StateT.run_bind, LawfulMonad.bind_assoc]
  refine bind_congr fun ⟨z, E⟩ => ?_
  cases z <;> simp [role]
theorem after_quiet {E : RunState G} (z : E.l.attempts = 0) (n : E.l.n ≤ if E.l.task.slots = 0 then 17 else 18) (n4 : E.l.n ≠ 4) (li sp) : (RunState.after li sp).run E = pure ((), E) := by
  simp only [RunState.after, StateT.run_bind, StateT.run_get, pure_bind]
  rw [if_pos ⟨z, n⟩, if_neg n4]; rfl
theorem meets_quiet {X : Tables} {T L} {line : L → Line} {c : Result (core.result.Result T End × L)} {b e li l R R'} (h : Before D) (n : D.l.n < 17)
    (n4 : D.l.n ≠ 3) (m : Meets X line endKind c (((role (G := G)).head b e li false .other).run D) l R)
    (u : ∀ r z v, R r z v → ∃ y k, v = (.done y, (landed X D false k).2) ∧ R' r z (.done (y.r, y.lst), v.2)) :
    Meets X line endKind c ((sendAfter role b e li false .other).run D) l R' := by
  rw [sendAfter_run, show c = c >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
  refine meets_bind (k := fun r z => ok (r, z)) m ?_ fun r z _ q => ⟨r, rfl, q⟩
  intro r z v a
  obtain ⟨y, k, rfl, a⟩ := u r z v a
  dsimp only
  rw [after_quiet (E := (landed X D false k).2) h.attempts (show D.l.n + 1 ≤ _ by split_ifs <;> omega) (show D.l.n + 1 ≠ 4 by omega), pure_bind]
  exact meets_pure rfl rfl a
end AtRunState'
variable [X : MoulinMajority.Rust.Ext]
theorem runState_show_law (D₀ : RunState G) (k0 : D₀.l.task.slots = 0) (first i) :
    ShowLaw Moulin_majority_fullPrepRunning (runStateLine D₀.l.task) role (EarlyAt D₀ first) D₀.l.task i false RunState.images (·.dy = ·) (·.drawn) := by
  intro n d D c m A n5 n10 hc _ _ F bd _
  obtain ⟨⟨e0, et, e1⟩, h, rfl, pl, -⟩ := id A
  rw [← et] at F e0 k0 ⊢
  have hw : Computes X.toTables D.word [] := by
    unfold RunState.word; dsimp only
    rw [if_neg (by simp [h.attempts]), if_neg (by omega), if_neg (by omega), if_neg (not_not.2 k0), if_neg (by omega)]; exact computes_pure _
  refine meets_quiet h (by omega) (by omega) (show_meets (runState_running_from D.l.task D) ⟨e0, rfl, e1⟩ hc ⟨_, rfl⟩ (fun x fs' dt' _ ⟨n, en, f, ef, e⟩ ed => ⟨?_, rfl, rfl, rfl⟩)
    fun _ _ _ _ _ bs _ o => runState_sums e0.group.batch bs o.out) ?_
  · obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
    obtain rfl : f' = f := by simpa [e'] using ef
    rw [Nat.add_sub_cancel] at F
    refine (runState_round e0 h (by rw [if_pos k0]; omega) (.inl k0) (by rw [F, e, ← en]; exact .cons (shown_fieldIs sp _ _) .nil) (fun x u => ?_) hw
      (fun k g a u => ?_) (absurd k0)).2 _ _ _ _
    · obtain rfl : x = f' := by simpa [e] using u
      rw [sp.2.2.2.2.1, show x.entry.val.length = 1 from sp.2.2.2.1.length_eq]; omega
    · rw [F] at a; cases List.mem_singleton.1 (List.mem_of_getElem? a); exact u.elim
  · rintro r z ⟨v, E⟩ ⟨a, fs', ld, y, -, rfl, rfl, ⟨b, k, -, -, -, -, -, e⟩, p⟩
    obtain rfl : E = (landed X.toTables D false k).2 := congrArg (·.2) e
    exact ⟨y, k, rfl, A.step (et ▸ a), rfl, _, rfl, p.1, p.2, rfl, images_landed _ _ (by omega), fun _ u => (dy_landed _ _ (by omega)).trans u, if_neg (by show ¬ D.l.n + 1 = 3; omega)⟩
variable {D₀ : RunState G} {hb : batch.CoordinatorPart}
omit X in
theorem AtRunState'.fresh_eq (k : Usize) (hk : k.val < 2) {v} (e : batch.fresh_of (some hb) k = ok v) : bytes v.val = bytes (hb.fresh.val[k.val]!).val := by
  rw [of_spec e (fresh_of_spec _ k hk)]
theorem runState_deal_law (k0 : D₀.l.task.slots = 0) (nu : bytes (hb.fresh.val[0]!).val = D₀.nu) (i o2) :
    DealLaw Moulin_majority_fullPrepRunning (runStateLine D₀.l.task) role (EarlyAt D₀ hb.first) D₀.l.task i o2 (some hb) false (·.l.ditherSalt) := by
  intro d D more data sz _ v3 v4 A hs made fi ot ed _ _ e4
  have n : D.l.n = 1 := by have := A.next; omega
  have et := A.runState.2.1
  refine meets_quiet A.before (by omega) (by omega) (runState_deal A.runState k0 A.before n hs made more data fi ot (by simp [ed])
    (by rw [ed, A.same.2.1, ← nu]; exact fresh_eq 0#usize (by simp) e4) _ _ _) ?_
  rintro r d' ⟨v, E⟩ ⟨a, fs', pts, c, ld, y, rfl, rfl, ⟨b, k, cb, sd, la, -, -, e⟩, df, sm, -⟩
  obtain rfl : E = (landed X.toTables D false k).2 := congrArg (·.2) e
  have hbt := A.runState.1.group.batch
  obtain ⟨w0, w1, w2⟩ := word_last hbt A.before (.inl n) cb sd la.brings
  rw [if_neg (by rw [et, k0]; simp)] at w0 w1
  rw [if_pos n] at w1 w2
  obtain ⟨s, es, hs⟩ := spec_imp_exists (landed_common_spec la.is la.fits 3#usize (by rw [w0]; simp))
  replace hs : bytes s.val = D.nu := hs.trans w1
  have sl : s.val.length = (64#usize).val := by show _ = 64; rw [← A.before.nu, ← hs]; simp [bytes]
  have none' : (pts.plain : alloc.vec.Vec field.Fp).val = [] ∧ (pts.kept : alloc.vec.Vec field.Fp).val = [] ∧ (pts.kept_q : alloc.vec.Vec field.Fq).val = [] := by
    simp only [dealt.Points.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, Result.ok.injEq] at df
    rw [← df]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨y, k, rfl, A.step a, pts, c, ld, _, pts, rfl, rfl, sm, nofun, fun _ => none', Array.make 64#usize s.val sl, ?_, ?_⟩
  · rw [es]; exact congrArg ok ((Slice.eq_iff _ _).2 (by simp [Array.to_slice, Array.make]))
  · rw [show (Array.make 64#usize s.val sl).val = s.val by simp [Array.make], hs, ← w2]; exact (if_pos (show D.l.n + 1 = 2 by omega)).symm
theorem runState_beside3 (k0 : D₀.l.task.slots = 0) (dr : bytes (hb.fresh.val[1]!).val = D₀.dr) (i cls) : Beside3Law Moulin_majority_fullPrepRunning (runStateLine D₀.l.task) role
    (EarlyAt D₀ hb.first) D₀.l.task i false cls (some hb) (·.l.sid) (·.l.ditherSalt) (·.dy = ·) (5632 * D₀.l.task.attempts) (·.drawn) := by
  intro d D c m more data _ _ _ _ _ v6 v7 _ _ _ A _ _ _ hc _ _ wt fi ot ed _ _ _ _ _ e7
  have n : D.l.n = 2 := by have := A.next; omega
  have et := A.runState.2.1
  have hC := A.runState.1.group
  have z := A.before.attempts
  have e0 := A.runState.1
  rw [← et] at wt fi k0 e0 ⊢
  have pl : Plain D.l.task := ⟨hC.batch, k0⟩
  obtain ⟨S, key, K, q⟩ := pl.form
  have K32 := attempts_le hC.batch
  have F := (Early.fields_first pl z).2.2.1 n
  have F' : D.l.task.rounds.getD D.l.n [] = .sum D.l.task.dealers [(false, m.waiting)] :: _ :=
    ((if_pos z).symm.trans F).trans (by rw [wt, show D.l.task.plan.signs = 62716 * D.l.task.attempts by rw [q]; rfl])
  have hw := (word_early (X := X.toTables) A.before).2 n
  have wd : ∀ k f, [Field.echo "dealt" D.l.task.partyList D.l.task.partyList, .toCoordinator (D.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * D.l.task.attempts)], .word 64][k]? = some f →
      Added f → (owned data.val).getD k [] = D.dr := by
    rintro (_ | _ | _ | k) f u a <;> simp at u <;> subst u <;> first | exact a.elim | skip
    rw [ed, A.same.2.2.1, ← dr]; exact fresh_eq 1#usize (by simp) e7
  have m0 := runState_show_beside ⟨e0, rfl, A.runState.2.2⟩ k0 A.before (by omega) hc F' more data (by simpa [n] using fi) ot ⟨by simp [fi.length_eq], by simp [ed]⟩ hw wd
    { sum := (showBody D.l.task i (role.own D) 3 m).sum, toCoordinator := D.l.task.plan.roundingMessage D.l.task i (role.own D) } D.l.task.parties false
  have kp := (e0.fresh (by omega)).1
  obtain ⟨b₀, cb₀, bf, bn, bl, bw⟩ : ∃ b₀, Computes X.toTables D.boarding b₀ ∧ b₀.fields = D.l.fields ∧ b₀.n = D.l.n ∧ b₀.logged = true ∧ b₀.word = D.dr :=
    ⟨_, hw.map _, rfl, by simp [A.before.start, kp], by simp [z, n, k0], rfl⟩
  have sd₀ : b₀.Sound D.l.task := ⟨by omega, by
    have := awaited hC.ok hC.batch (show D.l.n < 17 by omega); rwa [← show D.l.fields = _ from if_pos z, ← bf] at this, D.l, rfl,
    on_early bf bn, bw ▸ word_fits hC.batch A.before (by omega) hw, by omega, A.before.small.1, A.before.small.2,
    fun m _ u => Bool.noConfusion (unpacked (l := D.l) k0 _ (bf ▸ u))⟩
  have m1 := meets_good m0 (z := .inr (.g (label "audit") (encode [D.l.sid, D.dr]))) (by show label "audit" ∉ _; decide) fun v l' ex => by
    show _ ∈ pointsAsked _ ((RunState.head false .other).run D).run _
    replace ex : exec _ ((RunState.head false .other).run D).run _ = _ := ex
    rw [RunState.head, StateT.run_bind] at ex ⊢
    rw [exec_prg_bind] at ex
    rcases u : exec X.toTables ((RunState.oneRound false .other).run D).run (runStateLine D.l.task d) with ⟨(_ | _) | _ | _, _⟩ <;> rw [u] at ex <;> try cases ex
    exact asked_left _ (audit_asked e0 A.before n cb₀ sd₀ u)
  refine meets_quiet A.before (by omega) (by omega) m1 ?_
  rintro r x ⟨v, E⟩ ⟨⟨a, fs', ld, y, -, rfl, rfl, ⟨b, k, cb, sd, la, -, -, e⟩, p1, p2⟩, good⟩
  obtain rfl : E = (landed X.toTables D false k).2 := congrArg (·.2) e
  obtain rfl := computes_eq cb₀ cb
  obtain ⟨-, w1, w2⟩ := word_last hC.batch A.before (.inr n) cb sd la.brings
  rw [if_neg (by omega)] at w1
  rw [if_neg (by omega)] at w1 w2
  have rd : (landed X.toTables D false k).2.l.sid = D.l.sid := if_neg (by omega)
  have er : y.r = (landed X.toTables D false k).2.drawn := by
    rw [show y.r = _ from congrArg (fun z => match z.1 with | .done z => z.1 | _ => {}) e]; exact (if_pos (show D.l.n + 1 = 3 by omega)).symm
  have ea : y.r.audited = (audited (X.gOf "audit" [D.l.sid, D.dr]) D.l.task.audits (List.range D.l.task.candidates) 0).1 ∧
      y.r.rows = Batch.rowsOf (X.gOf "audit" [D.l.sid, D.dr]) D.l.task := by
    rw [show y.r = _ from congrArg (fun z => match z.1 with | .done z => z.1 | _ => {}) e]
    simp only [landed, Link.common, n, w2, OfNat.ofNat_ne_zero, if_false, if_true]
    exact ⟨trivial, rfl⟩
  have cutoff (j) (u : D.l.task.plan.signs ≤ j) : (y.r.sum j).1 = 0 := by
    obtain ⟨l', mm, -, ef, -, -, cut⟩ := cut_cargo hC.batch sd bf la.brings
    have : y.r.sum = MoulinMajority.unpack [(false, 62716 * D.l.task.attempts)] (MoulinMajority.pack [(false, 62716 * D.l.task.attempts)]
        (D.l.task.dealers.map fun j => MoulinMajority.unpack [(false, 62716 * D.l.task.attempts)] ((pieceAt mm j 0).headD [])).sum) := by
      rw [show y.r = _ from congrArg (fun z => match z.1 with | .done z => z.1 | _ => {}) e]
      simp only [landed, Link.common, cut, Cut.find, ByteBlame.Road.csOf', ef, F, List.zipIdx_cons, List.flatMap_cons, ByteBlame.Road.csAt]
      rfl
    rw [this, unpack_zero _ _ (by rwa [show D.l.task.plan.signs = 62716 * D.l.task.attempts by rw [q]; rfl] at u)]; rfl
  obtain ⟨s, es, hs⟩ := spec_imp_exists (landed_common_spec la.is la.fits 3#usize (by rw [bf, F]; simp))
  obtain ⟨hd, eh, hh⟩ := spec_imp_exists (held_at la 2#usize (by rw [bf, F]; simp))
  obtain ⟨x2, h2, v2, l2⟩ := third_held hC.batch n z bf bn bl la.brings
  have cd : 2816 * D.l.task.candidates = 5632 * D.l.task.attempts := by rw [pl.cands]; omega
  replace l2 : x2.length = Form.size [(true, 5632 * D.l.task.attempts)] := by rw [l2, cd, Byte.pack_length]
  have pn : (landed X.toTables D false k).2.past.getD 2 {} = k := by rw [← n, ← A.past]; exact past_new _ _
  refine ⟨y, k, rfl, A.step (et ▸ a), ld, _, rfl, rfl, p1, p2, rfl, if_neg (by show ¬ D.l.n + 1 = 2; omega), rd, er, cutoff, ⟨s, es, ?_⟩,
    hd, _, eh, rfl, spec_mono (dy_spec hC.wide hd (hh.trans h2) l2 (by omega)) fun _ u => u.congr fun j _ => ((dy_eq (pn ▸ h2) j).trans (by erw [cd])).symm⟩
  dsimp only; rw [rd, show bytes s.val = D.dr from hs.trans w1]
  refine ⟨?_, ea⟩
  by_contra u
  exact good ⟨by decide, .inr (.inr (.inr ⟨rfl, D.l.task.attempts, D.l.task.audits, by have := pl.attempts.1; omega, K32, pl.audits ▸ K32, u⟩))⟩
theorem runState_beside4 (k0 : D₀.l.task.slots = 0) {pk : fips.PublicKey} {T} (hk : PublicKeyIs pk D₀.key.rho (X.ora (.a D₀.key.rho)) T) (i cls) :
    Beside4Law Moulin_majority_fullPrepRunning (runStateLine D₀.l.task) role (EarlyAt D₀ hb.first) (EarlyMid D₀ hb.first) D₀.l.task i false cls (some pk)
      (·.l.sid) (·.l.ditherSalt) (·.dy = ·) (5632 * D₀.l.task.attempts) (·.drawn) RunState.images := by
  rintro d D _ c m more data drawn dy _ _ _ d7 images v9 _ _ _ bd A _ _ _ _ rfl hd rfl hy hc _ _ wt fi ot _ _ l7 ei e9 ed
  have n : D.l.n = 3 := by have := A.next; omega
  have et := A.runState.2.1
  have hC := A.runState.1.group
  have z := A.before.attempts
  have e0 := A.runState.1
  rw [← et] at hd hy wt fi k0 e0 ⊢
  have pl : Plain D.l.task := ⟨hC.batch, k0⟩
  have kp := (e0.fresh (by omega)).1
  have F := (Early.fields_first pl z).2.2.2 n
  have hw := images_word hC.wide k0 A.before n (A.same.1 ▸ hk) hd hy ei e9
  have m0 := runState_show_beside ⟨e0, rfl, A.runState.2.2⟩ k0 A.before (by omega) hc (((if_pos z).symm.trans F).trans (by rw [wt])) more data (by simpa [n] using fi) ot
    ⟨by simp [fi.length_eq], by simp [ed, l7]⟩ hw (by
      rintro (_ | _ | _ | k) f u a <;> simp at u <;> subst u <;> first | exact a.elim | skip
      rw [ed, owned, List.map_append, List.getD_append_right _ _ _ _ (by simp [l7])]; simp [l7])
    (body4 D.l.task i (role.own D) D.drawn m) ∅ false
  rw [Role.oneRound, StateT.run_bind, show reveal_beside _ d c more data = reveal_beside _ d c more data >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
  refine meets_bind (k := fun r z => ok (r, z)) m0 ?_ fun r z _ q => ⟨r, rfl, q⟩
  rintro r x ⟨v, E⟩ ⟨a, fs', ld, y, -, rfl, rfl, ⟨b, k, cb, sd, la, -, -, e⟩, p1, p2⟩
  obtain rfl : E = (landed X.toTables D false k).2 := congrArg (·.2) e
  obtain ⟨w, -, eb⟩ := boarding_eq cb
  have bf : b.fields = D.l.fields := by rw [eb]
  have pn : (landed X.toTables D false k).2.past.getD 3 {} = k := by rw [← n, ← A.past]; exact past_new _ _
  have wd := fourth_word pl n z A.before.start kp (A.past.trans n) cb sd la.brings (congrArg (·.1) e).symm
  refine meets_pure rfl rfl ⟨ld, _, rfl, rfl, ⟨A.step (et ▸ a), by rw [pn, ← et]; exact fourth_is hC.batch n z bf (by rw [eb, A.before.start, kp]; rfl) la⟩, p1, p2,
    rfl, wd.symm, if_neg (by omega), if_neg (by show ¬ D.l.n + 1 = 2; omega), dy_landed _ _ (by have := A.past; omega),
    if_neg (by show ¬ D.l.n + 1 = 3; omega), ?_⟩
  refine spec_mono (landed_values_q_spec la.is la.fits 3#usize (by simp [bf, F]) (m := 1536 * D.l.task.attempts) (by simp [fieldForms, bf, F, Field.common])) fun r u => ?_
  rw [show (3#usize).val = 3 from rfl, bf, fourth_bytes pl n z (bf ▸ la.fits)] at u
  obtain ⟨a1, a2⟩ := Bits.holdsQ_iff.1 u
  refine Audit.tab_of_map (L := fqLaws) a1 (a2.trans ?_)
  show _ = (List.range _).map fun j => (y.r.word j).2
  rw [wd, RunState.images, pn]; simp [Bits.wordsOf, Function.comp_def]; exact fun _ _ => rfl
theorem runState_audit4 (k0 : D₀.l.task.slots = 0) (cls) : Audit4Law Moulin_majority_fullBatchPreparing (runStateLine D₀.l.task) role (EarlyAt D₀ hb.first) (EarlyMid D₀ hb.first) D₀.l.task cls
    (some hb) (·.l.ditherSalt) (·.dy = ·) (5632 * D₀.l.task.attempts) (·.drawn) RunState.images := by
  rintro d D a2 a3 drawn dy _ ld ⟨A, f4⟩ e2 e3 hd rfl hy hc
  have n : D.l.n = 4 := by have := A.next; omega
  have one := A.one
  have et := A.runState.2.1
  have hC := A.runState.1.group
  rw [← et] at one f4 hd hy hc k0
  have K : D.l.task.attempts ≠ 0 := by have := (Plain.attempts ⟨hC.batch, k0⟩).1; omega
  obtain rfl : d.rid = a2 := by simpa [Moulin_majority_fullPrepRunning.rid] using e2
  refine meets_weaken (runState_audit A.runState.1 A.before.attempts n K (A.audited (by omega)) hd ⟨cls, fOf D₀.l.task, d.rid, a3⟩ hb.first ld (audits_of hC.is one f4 rfl rfl)
    ⟨Audit.ClassReads.is hc, et ▸ fOf_val hC.is, A.runState.1.sid (by omega), e3⟩ dy (by rw [cands_plain k0, ← mul_assoc]; exact hy) false false) (fun _ _ a => a) ?_
  rintro r d' ⟨_, _⟩ ⟨rfl, rfl, e⟩
  exact ⟨⟨⟨e, et, A.runState.2.2⟩, A.before, A.next, A.past, A.one, A.audited, A.same⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem runState_early_laws (k0 : D₀.l.task.slots = 0) (nu : bytes (hb.fresh.val[0]!).val = D₀.nu) (dr : bytes (hb.fresh.val[1]!).val = D₀.dr) {pk : fips.PublicKey} {T}
    (hk : PublicKeyIs pk D₀.key.rho (X.ora (.a D₀.key.rho)) T) (i cls) :
    EarlyLaws Moulin_majority_fullBatchPreparing (runStateLine D₀.l.task) role (RunStateAt D₀.l.task D₀.l.task) (EarlyAt D₀ hb.first) (EarlyMid D₀ hb.first) D₀.l.task i
      ⟨0, 0, 0⟩ cls (some hb) (some pk) false (·.l.sid) (·.l.ditherSalt) (·.dy = ·) (·.drawn) RunState.images :=
  ⟨fun _ _ _ h => h.runState, fun _ _ _ h => h.1.runState, fun _ _ _ => rfl, fun _ _ D _ _ => by rw [points_runState]; rfl, fun _ _ _ => ⟨none, _, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨none, _, rfl, rfl⟩, fun _ _ drawn _ _ _ pts _ _ _ _ _ => by
      have : batch.entries_of none drawn cls pts ⦃ r => r.val.length = 2 ⦄ := by
        unfold batch.entries_of; dsimp only
        step as ⟨a, ea⟩
        · simp [alloc.vec.Vec.with_capacity]; scalar_tac
        step as ⟨b, eb⟩
        · simp [ea, alloc.vec.Vec.with_capacity]; scalar_tac
        simp [eb, ea, alloc.vec.Vec.with_capacity]
      obtain ⟨r, e, l⟩ := spec_imp_exists this
      exact ⟨none, r, rfl, e, l⟩,
    runState_deal_law k0 nu _ _, runState_beside3 k0 dr _ _,
    runState_beside4 k0 hk _ _, runState_audit4 k0 _, fun d _ h => ⟨d.quorum, rfl, h.runState.2.1 ▸ h.runState.1.group.is⟩, runState_show_law _ k0 _ _⟩
theorem EarlyAt.onRunState {first} (h : EarlyAt D₀ first 11 d D) (hi : D₀.l.party ∈ D₀.l.task.parties) : Check.OnRunState D₀.l.task (Keeps D) 0 d D :=
  have := h.next; have := h.past
  ⟨h.runState.1, h.runState.2.1, by omega, h.before.attempts, h.before.start, h.same.2.2.2.1 ▸ hi, h.before.small, Keeps.refl (by omega)⟩
end Refine.MoulinMajorityFull.Coordinator
