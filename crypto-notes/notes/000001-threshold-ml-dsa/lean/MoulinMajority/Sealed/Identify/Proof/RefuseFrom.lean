import MoulinMajority.Sealed.Identify.Proof.RefuseWeights
import MoulinMajority.Sealed.Identify.Proof.MissVis
/-! # Refusals are visible in the record, and in the middle game they are failures of the entries -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Refuse
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof MoulinMajority.Correct
open MoulinMajority.Live (Pins IsBatch Values pins_of digitsOf)
open MoulinMajority.Sealed.Identify.Miss hiding Vis count_le toVis fromVis allFail
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {L : Rec G} {tag : Dig → Dig → Prop}

/-- AllRefuse, read from the record and the state after the commit point. -/
def Vis (g : Oracles) (L : Rec G) (s : State G) (tag : Dig → Dig → Prop) (m : Bytes) (k : ℕ) : Prop :=
  k ≤ #((s.runs.filter (TagS tag ·)).map (·.transcript.sid)).toFinset ∧ ∀ b ∈ s.runs, TagS tag b → ∃ (d : Transcript G) (told : ℕ → Option (ℕ → Fp))
    (o : Party G → OutputShares) (S key K τ : _), d.afterCommit.sid = b.transcript.sid ∧ 4 ≤ d.past.length ∧ d.task = .batch S key K ∧
    (∃ j, (j, key) ∈ s.reports) ∧ (List.range 32).find? (told · ≠ none) = some τ ∧
    (∀ j ∈ d.task.signers \ G.corrupt, (∃ c, (d.reply 1).nonces j = .inl c ∧ L.tasks[c]? = some d.task ∧ d.past.reverse <+: (L.got c).map (·.1)) ∧
      (∃ u k, ∃ κ : PrepResult G, (d.task.plan.party d.task j).after d.gots = .send u k ∧ (∀ r l, k r l = .done κ) ∧ κ.revealed = told) ∧
      ∃ b' ∈ s.runs, b'.party = j ∧ b'.own.2 = o j ∧ b'.transcript.sid = b.transcript.sid) ∧
    fixed g (refuseCode d.task key (secretOf d.task.signers d.task.f o) (imageBy d.task (wordOf d) told τ) τ m) = .pure True
def Bad (A : Mat) (_ : Pair) : Prop := ¬ Chain.Good .c32 A
theorem toVis (hG : G.Ok) {z : St (later G g)} {tag m k} (hz : MoulinMajority.Reached g z) (kept : z.2.2 = false) (T : Tracks L z.1)
    (all : AllRefuse g (z.1, z.2.1) tag m k) : Vis g L z.2.1 tag m k := by
  obtain ⟨w, s, l⟩ := z
  obtain ⟨count, each⟩ := all
  obtain ⟨ds, W, -⟩ := Correct.inv hG Correct.logged_carried hz kept
  dsimp only at W T count each ⊢
  have due {I} (tI : Tagged tag w I) : ∃ (no : ℕ) (D : Due G), ds[no]? = some D ∧ D.base.sid = some I ∧ tag (D.base.reply 1).sid (D.base.reply 2).sid ∧ 4 ≤ D.base.past.length := by
    obtain ⟨a, ma, sa, res, ⟨S, key, K, ht⟩, tg⟩ := tI
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
    obtain ⟨no, D, hD, sid, -, up⟩ := due_of hG W ma hκ sa
    have four := (Up.owes_get W.owes hD).long.2 (by rw [← up, Transcript.upto_t, ht]; rfl)
    exact ⟨no, D, hD, sid, by rwa [← up, Transcript.reply_upto _ (by omega), Transcript.reply_upto _ (by omega)], four⟩
  have later {d h o I} (sits : SitsAt (w, s) d h o) (dI : d.sid = some I) {j} (hj : j ∈ d.task.signers \ G.corrupt) : ∃ b ∈ s.runs, b.party = j ∧ b.own.2 = o j ∧
      b.transcript.sid = some I.after ∧ b.transcript.task = d.afterCommit.task ∧ d.afterCommit.past <:+ b.transcript.past := by
    obtain ⟨-, b, mb, pb, ob, tb, sf⟩ := sits.2.2 j hj
    have e := Transcript.after_rid dI
    exact ⟨b, mb, pb, ob, (rid_of_suffix tb sf (Transcript.rid_isSome.1 (by rw [e]; rfl))).trans e, tb, sf⟩
  refine ⟨count.trans (card_le_card_of_injOn (fun I => some I.after) (fun I hI => ?_) fun I hI I' hI' e => ?_), fun b hb tg => ?_⟩
  · have tI : Tagged tag w I := (mem_filter.1 (mem_coe.1 hI)).2
    obtain ⟨d, h, o, S, key, K, τ, dI, sits, ht, -⟩ := each I tI
    obtain ⟨_, D, hD, sid, tg, four⟩ := due tI
    obtain ⟨_, D', hD', sid', -, up, long, ⟨j, hj⟩, -⟩ := sits_due hG W sits dI
    cases due_one W hD hD' sid sid' rfl
    obtain ⟨b, mb, -, -, sb, tb, sf⟩ := later sits dI hj
    obtain ⟨K', aft, -⟩ := Task.after_batch ht
    have three := after_long long
    refine mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨b, List.mem_filter.2 ⟨mb, decide_eq_true ⟨⟨_, key, K', tb.trans ((Transcript.after_t _).trans aft)⟩, ?_⟩⟩, sb⟩))
    rwa [reply_suffix sf (by omega), reply_suffix sf (by omega), reply_past long (by omega), reply_past long (by omega),
      ← Transcript.reply_upto d (n := D.base.past.length) (by omega), ← Transcript.reply_upto d (k := 2) (n := D.base.past.length) (by omega), up]
  · obtain ⟨_, D, hD, sid, -⟩ := due (mem_filter.1 (mem_coe.1 hI)).2
    obtain ⟨_, D', hD', sid', -⟩ := due (mem_filter.1 (mem_coe.1 hI')).2
    cases due_one W hD hD' sid sid' (Option.some.inj e)
    exact Option.some.inj (sid.symm.trans sid')
  · obtain ⟨D, hD, F⟩ := run_due W hb
    obtain ⟨bt, tg⟩ := (tags_iff hG W hD F).1 tg
    obtain ⟨y, -, sy, P⟩ := W.owes.get hD
    have four := P.long.2 bt.new
    have bs : b.transcript.sid = D.base.afterCommit.sid := F.under.1.rid (Up.pays_after hG P).2.1
    obtain ⟨a, ha, res⟩ := W.entered b hb D hD
    obtain ⟨m₁, -, m₃, m₄⟩ := mate_spec ha
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
    obtain ⟨_, D', hD', sid', -, up'⟩ := due_of hG W m₁ hκ (m₄.trans sy)
    cases due_one W hD hD' sy sid' rfl
    obtain ⟨d, h, o, S, key, K, τ, dI, sits, ht, rep, first, miss⟩ := each y.1 ⟨a, m₁, m₄.trans sy, res, Transcript.t_of_rid m₃ m₄ ▸ bt,
      by rwa [← Transcript.reply_upto _ (n := D.base.past.length) (by omega), ← Transcript.reply_upto _ (k := 2) (n := D.base.past.length) (by omega), up']⟩
    obtain ⟨_, D', hD', sid', told, up, -⟩ := sits_due hG W sits dI
    cases due_one W hD hD' sy sid' rfl
    have td : D.base.task = d.task := by rw [← up]; rfl
    have word : wordOf D.base = wordOf d := by rw [← up]; exact word_upto four fun z => by have := P.packed (td ▸ z); omega
    refine ⟨D.base, D.told, o, S, key, K, τ, bs.symm, four, td.trans ht, rep, told ▸ first, fun j hj => ?_,
      by rw [word, ← told, td]; exact miss⟩
    obtain ⟨c, b₀, n₀, hc, mate, len, up₀, κ', tl, u, k, sent, ends⟩ := seat W P (d := D.base.afterCommit) rfl (List.length_pos_iff.1 (Up.pays_after hG P).2.1) (j := j)
      (by rwa [Transcript.after_t, Task.after_old])
    rw [reply_past (by omega) (by omega)] at n₀
    obtain ⟨b', mb, pb, ob, sb, -⟩ := later sits dI (td ▸ hj)
    exact ⟨⟨c, n₀, by rw [T.1, List.getElem?_map, hc, ← mate_task mate]; rfl, got_base T hc len up₀⟩, ⟨u, k, κ', sent, ends, tl⟩, b', mb, pb, ob,
      sb.trans (bs.trans (Transcript.after_rid sy)).symm⟩
theorem mem_items {z : World G × State G × Bool} {e : Item G} : e ∈ items tag z ↔ ∃ no < z.1.committed.length, TagAt tag z no ∧ itemAt z no = some e := by
  simp only [items, itemIf, List.mem_filterMap, List.mem_reverse, List.mem_range]
  refine exists_congr fun no => and_congr_right fun _ => ?_
  split_ifs with c <;> simp [c]
theorem count_le (hG : G.Ok) (W : Well w g s ds) : #((s.runs.filter (TagS tag ·)).map (·.transcript.sid)).toFinset ≤ (items tag (w, s, false)).length := by
  refine (card_le_card (t := ((items tag (w, s, false)).map fun e => ds[e.1.no]?.bind (·.base.afterCommit.sid)).toFinset) fun y hy => ?_).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map _))
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
  obtain ⟨hb, tg⟩ := List.mem_filter.1 hb
  obtain ⟨D, hD, f⟩ := run_due W hb
  obtain ⟨bt, tg⟩ := (tags_iff hG W hD f).1 (of_decide_eq_true tg)
  have P := pins_of W hD
  refine List.mem_toFinset.2 (List.mem_map.2 ⟨_, mem_items.2 ⟨b.own.1, W.owes.length ▸ (List.getElem?_eq_some_iff.1 hD).1, ⟨D, P, tg⟩, itemAt_eq hG W.sane P bt⟩, ?_⟩)
  show ds[b.own.1]?.bind _ = _
  rw [hD]
  exact (f.under.1.rid (Up.pays_after hG P.pays).2.1).symm
/-- An attempt that the test accepts is not refused. -/
theorem not_refused {t : Task G} {key : KeyInfo} {x : OutputShares} {W : Mat → Vec 6 Fq} {τ m k p} (F : Live.Formed t.row x τ) (rng : InRange k) (hk : x .key = keyAndGram t.row k)
    (hp : Up.Table.pick g t.row (g (.a key.rho)) (Up.Table.mu g (key.pk (g (.a key.rho))) m) (digitsOf (g (.a key.rho)) ((Values.of x 0 τ).y + (0, W (g (.a key.rho))))) = some p)
    (good : Admitted t.row ((Values.of x 0 τ).gv t.row p.c) (Values.of x 0 τ).cell) : fixed g (refuseCode t key x W τ m) ≠ .pure True := by
  set A := g (.a key.rho) with hA
  obtain ⟨-, gr, hot⟩ := id F
  have gv := Live.of_gv (t := t) F rng (fun i _ => by rw [hk]) 0 p.c
  have cell : (Values.of x 0 τ).cell = gr.val / 2 ^ 37 := (congrArg Live.cellOf (funext hot)).trans (Live.cellOf_hot gr)
  have ad : Admitted t.row (testShare t (masked x) p.c τ x) (gr.val / 2 ^ 37) := by
    rw [cell, ← gv] at good
    exact good
  have lt : gr.val / 2 ^ 37 < 120 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le (ZMod.val_lt gr) (by norm_num [Moulin.P]))
  have one : (∑ j ∈ range 120 with Admitted t.row (testShare t (masked x) p.c τ x) j, (x (.noise τ) (1 + j)).1) = 1 := by
    simp only [hot]
    rw [Finset.sum_filter, Finset.sum_eq_single (gr.val / 2 ^ 37)]
    · simp only [hotOf]
      rw [if_pos ad, if_pos ⟨lt, trivial⟩]
    · intro j _ hj
      simp only [hotOf]
      split_ifs with h1 h2 <;> first | rfl | exact absurd h2.2.symm hj
    · intro hn; exact absurd (Finset.mem_range.2 lt) hn
  rw [show (Values.of x 0 τ).y = both fun k => (x (.nonce τ) k).2 from add_zero _] at hp
  rw [refuseCode, fixed_bind, show fixed g (call (Ora.a key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, fixed_bind,
    show fixed g (digest hash (key.pk A) m) = PMF.pure (Up.Table.mu g (key.pk A) m) from rfl, PMF.pure_bind]
  dsimp only
  rw [fixed_bind, show fixed g (pickOffset t.row hash A _ _) = _ from Up.fixed_steer g .., PMF.pure_bind]
  erw [hp]
  dsimp only
  rw [fixed_pure]
  intro h
  have := (PMF.mem_support_pure_iff ..).1 ((congrArg PMF.support h).symm.subset ((PMF.mem_support_pure_iff ..).2 rfl))
  exact (this ▸ trivial : ¬ _) one
theorem fromVis (hG : G.Ok) {tag m k} (h : Live.Reached (g := g) (w, s, false)) (present : Present (w, s, false)) (tr : Tracks L w) (whole : ¬ s.BrokenAt g)
    (fit : ¬ ∃ x ∈ s.reports, (G.members x.2.committee).Nonempty ∧ ∃ k, s.Consistent (g (.a x.2.rho)) x.2 k ∧ Bad (g (.a x.2.rho)) k) (vis : Vis g L s tag m k) :
    k ≤ (items tag (w, s, false)).length ∧ ∀ b ∈ items tag (w, s, false), fixed g (b.fails m) = .pure true := by
  obtain ⟨count, all⟩ := vis
  obtain ⟨ds, W, -⟩ := Live.invM hG Live.logged_carriedM h rfl
  refine ⟨count.trans (count_le hG W), fun e he => ?_⟩
  obtain ⟨no, lt, ⟨D₀, P₀, tg⟩, at'⟩ := mem_items.1 he
  obtain ⟨b, hb, rfl⟩ := present no lt
  obtain ⟨D, hD, f⟩ := run_due W hb
  have P := pins_of W hD
  rw [(P₀.unique hG W.sane P).1] at tg
  have bt : IsBatch D.base.task := by
    by_contra n
    obtain ⟨y', hy', r⟩ := P.rid
    rw [itemAt_none (z := (w, s, false)) fun y hy => by cases hy'.symm.trans hy; rwa [rid_task r]] at at'
    cases at'
  obtain rfl := Option.some.inj ((itemAt_eq hG W.sane P bt).symm.trans at')
  obtain ⟨d, told, o, S, key, K, τ, same, long, ht, ⟨r, hr⟩, least, each, miss⟩ := all b hb ((tags_iff hG W hD f).2 ⟨bt, tg⟩)
  have after := Up.pays_after hG P.pays
  have bs : b.transcript.sid = D.base.afterCommit.sid := f.under.1.rid after.2.1
  replace same := same.trans bs
  have ne : d.afterCommit.past ≠ [] := Transcript.rid_isSome.1 (same ▸ Transcript.rid_isSome.2 (List.length_pos_iff.1 after.2.1))
  have et' : d.afterCommit.task = D.base.afterCommit.task := Transcript.t_of_rid (Transcript.rid_isSome.2 ne) same
  obtain ⟨rfl, rfl⟩ : D.base = d ∧ D.told = told := by
    obtain ⟨j, hj⟩ := honest_nonempty hG (et' ▸ after.1)
    obtain ⟨c, b₀, n₀, hc, mate, len, up, κ', tl', u', k', sent', ends'⟩ := seat W P.pays same ne hj
    obtain ⟨⟨c', n₁, ts, pre⟩, ⟨u, k, κ, sent, ends, tl⟩, -⟩ := each j (by rwa [Transcript.after_t, Task.after_old] at hj)
    rw [reply_past (by omega) (by omega)] at n₀
    cases n₀.symm.trans n₁
    rw [tr.1, List.getElem?_map, hc] at ts
    obtain ⟨e₁, e₂⟩ := base_eq ((mate_task mate).symm.trans (Option.some.inj ts)) pre (got_base tr hc len up) sent ends sent' ends'
    exact ⟨e₁, by rw [← tl', ← tl, e₂]⟩
  set d := D.base with hd
  have ok : d.task.Ok := P.pays.ok
  have ok' : d.task.afterCommit.Ok := ok.after hG
  obtain ⟨K', aft, -⟩ := Task.after_batch ht
  set C := Up.crowdOf w b.own.1 D with hC
  have ct : C.t = d.task.afterCommit := Transcript.after_t _
  have held (j) (hj : j ∈ d.task.signers \ G.corrupt) : ∃ u, o j = C.E j + Pi.single .wideMask u := by
    obtain ⟨-, -, b', hb', rfl, own, sid⟩ := each j hj
    obtain ⟨D', hD', f'⟩ := run_due W hb'
    have n := due_same W hD' hD ((f'.under.1.rid (Up.pays_after hG (pins_of W hD').pays).2.1).symm.trans (sid.trans bs))
    rw [n] at hD' f'
    cases hD.symm.trans hD'
    exact own ▸ f'.own
  have live : D.told τ ≠ none := by simpa using List.find?_some least
  set x := secretOf d.task.signers d.task.f o with hx
  have tot (y : Output) (hy : y ≠ .wideMask) : x y = C.tot y := by
    rw [hx, Crowd.tot, ct, Task.after_old, Task.after_f]
    exact total_congr fun j hj => by obtain ⟨u, e⟩ := held j hj; rw [e, Pi.add_apply, Pi.single_eq_of_ne hy, add_zero]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 live
  have home : d.task.committee = key.committee := by rw [ht]; rfl
  obtain ⟨k, wk, hk⟩ : ∃ k, s.Consistent (g (.a key.rho)) key k ∧ x .key = keyAndGram d.task.row k := by
    obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ s.reports, x.2.keyNo = key.keyNo → s.Consistent (g (.a x.2.rho)) x.2 k := by_contra fun e => whole ⟨_, e⟩
    obtain ⟨rng, pass, im, c, c0, hc⟩ : s.Consistent (g (.a key.rho)) key k := hk _ hr rfl
    refine ⟨k, ⟨rng, pass, im, c, c0, hc⟩, ?_⟩
    have own (j) (hj : j ∈ d.task.afterCommit.parties \ G.corrupt) : C.E j .key = curve d.task.afterCommit.f c (G.point j) := by
      have bt' : D.base.afterCommit.task = .batch d.task.signers key K' := (Transcript.after_t _).trans aft
      have m := Up.share_mem (.inl ⟨K', bt'⟩) (by rw [Transcript.after_t]; exact (mem_sdiff.1 hj).1) ((W.keys _ D hD).1 j (by rw [Transcript.after_t]; exact hj))
      rw [Task.after_f, Task.f, home, ← Live.mid_single hG h _ _ _ _ m (hc j (mem_sdiff.2 ⟨home ▸ ok.1 (Task.keepers_subset _ (Task.after_old _ ▸ (mem_sdiff.1 hj).1)), (mem_sdiff.1 hj).2⟩))]
      show fill D.base.afterCommit.task j _ _ .key = _
      rw [bt']; simp only [fill, Function.update_self]
    rw [tot .key nofun, Crowd.tot, ct, ← curve_total hG ok' (.name .key) own, c0, Task.row, home]
  have row : d.task.row = Class.c32.row := (Live.task_facts hG ok).1
  have F : Live.Formed d.task.row x τ := by
    have := Live.formed (τ := τ) hG h rfl P bt (by rw [hy]; rfl)
    simpa only [Live.Formed, tot (.cross τ) nofun, tot (.nonce τ) nofun, tot .keyMask nofun, tot (.noise τ) nofun] using this
  have vx : Values.of C.tot 0 τ = Values.of x 0 τ := by simp only [Values.of, tot (.nonce τ) nofun, tot .key nofun, tot (.noise τ) nofun]
  have xk : (Values.of x 0 τ).k = k := Live.of_key wk.1 (fun i _ => by rw [hk]) ..
  set e := Item.of b.own.1 d D.told C.tot with he'
  have bk : e.1.key = key := by simp only [he', Live.Entry.key, Item.of, ht]
  have bx : e.1.vals τ = some (Values.of x 0 τ) := by simp only [he', Item.of, hy, Option.map_some, vx]
  have first : e.1.first = some τ := by
    have same' : (fun τ' => (e.1.vals τ').isSome) = fun τ' => decide (D.told τ' ≠ none) := funext fun τ' => by
      show ((D.told τ').map _).isSome = _
      cases D.told τ' <;> simp
    rw [Live.Entry.first, same', least]
  have pass : Moulin.Proof.Passes Class.c32.row k := by have := wk.2.1; rwa [← home, ← Task.row, row] at this
  have proper : Sound (g (.a key.rho)) (Values.of x 0 τ).k := xk ▸ ⟨wk.1, pass, by_contra fun n => fit ⟨_, hr, home ▸ ok.2.1.mono ok.1, k, wk, n⟩⟩
  rw [Item.fails, bk, fixed_bind, show fixed g (call (Ora.a key.rho) : X _) = PMF.pure (g (.a key.rho)) from rfl, PMF.pure_bind,
    failsAt_some first bx, if_pos proper, check, fixed_bind, bk,
    show fixed g (digest hash _ m) = PMF.pure (Up.Table.mu g (key.pk (g (.a key.rho))) m) from rfl, PMF.pure_bind,
    fixed_bind, show fixed g (pickOffset Class.c32.row hash _ _ _) = _ from Up.fixed_steer g .., PMF.pure_bind, fixed_pure]
  refine congrArg PMF.pure ((Bool.not_eq_true' _).mpr (decide_eq_false fun ⟨p, hp, good⟩ => ?_))
  rw [← row] at hp good
  exact not_refused F wk.1 hk hp good miss
end MoulinMajority.Sealed.Identify.Refuse
