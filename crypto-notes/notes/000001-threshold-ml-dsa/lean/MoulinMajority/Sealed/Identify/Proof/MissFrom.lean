import MoulinMajority.Sealed.Identify.Proof.MissPlan
/-! # In the middle game, a miss that shows in the record is a failure of the entry -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Miss
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof MoulinMajority.Correct
open MoulinMajority.Live (Pins batchAt IsBatch Unfit Atypical Typical Values pubOf pins_of batchAt_eq)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {D : Due G} {d : Transcript G} {L : Rec G} {no : ℕ} {tag : Dig → Dig → Prop}

theorem reply_past {k : ℕ} (long : 3 ≤ d.past.length) (hk : k ≤ 3) : d.afterCommit.reply k = d.reply k := by
  unfold Transcript.afterCommit
  split_ifs
  · rfl
  · simp only [Transcript.reply, List.reverse_reverse, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [List.length_take, List.length_reverse]; omega), List.getElem?_take, if_pos (by omega)]
theorem reply_first {r} (h : d.past.getLast? = some r) : d.reply 1 = r := by
  rw [Transcript.reply, List.getD_eq_getElem?_getD, Nat.sub_self, ← List.head?_eq_getElem?, List.head?_reverse, h]; rfl
theorem pre_of_suffix {d' : Transcript G} (ht : d'.task = d.task) (h : d.past <:+ d'.past) : d.Pre d' :=
  ⟨h.length_le, ((upto_of_suffix ht h le_rfl).trans (Transcript.upto_self le_rfl)).symm⟩
theorem run_due (W : Well w g s ds) {b : OnlineRun G} (hb : b ∈ s.runs) : ∃ D, ds[b.own.1]? = some D ∧ s.Fine g (Up.crowdOf w b.own.1 D) b := by
  obtain ⟨C, hC, f⟩ := W.tidy.runs b hb
  rw [Option.mem_def, Up.crowds_get, Option.map_eq_some_iff] at hC
  obtain ⟨D, hD, rfl⟩ := hC
  exact ⟨D, hD, f⟩
theorem due_same (W : Well w g s ds) {n n' : ℕ} {D'} (h : ds[n]? = some D) (h' : ds[n']? = some D') (e : D.base.afterCommit.sid = D'.base.afterCommit.sid) : n = n' := by
  have a : ((w.crowds ds).map (·.base.sid))[n]? = some D.base.afterCommit.sid := by rw [List.getElem?_map, Up.crowds_get, h]; rfl
  have b : ((w.crowds ds).map (·.base.sid))[n']? = some D'.base.afterCommit.sid := by rw [List.getElem?_map, Up.crowds_get, h']; rfl
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 W.tidy.crowds.1).1 (a.trans (e ▸ b.symm))
theorem tags_iff (hG : G.Ok) (W : Well w g s ds) {b : OnlineRun G} (hD : ds[b.own.1]? = some D) (f : s.Fine g (Up.crowdOf w b.own.1 D) b) :
    TagS tag b ↔ IsBatch D.base.task ∧ tag (D.base.reply 1).sid (D.base.reply 2).sid := by
  have P := (pins_of W hD).pays
  have bt : b.transcript.task = D.base.task.afterCommit := f.under.1.t.trans (Transcript.after_t _)
  have ib : IsBatch b.transcript.task ↔ IsBatch D.base.task := by
    rw [bt]
    exact ⟨fun ⟨_, _, _, e⟩ => let ⟨_, _, e', _⟩ := Task.batch_of_after e; ⟨_, _, _, e'⟩, fun ⟨_, _, _, e⟩ => let ⟨_, e', _⟩ := Task.after_batch e; ⟨_, _, _, e'⟩⟩
  refine (and_congr_left' ib).trans (and_congr_right fun hb => ?_)
  have four := P.long.2 hb.new
  have four' := (Up.pays_after hG P).2.2.1 (by rw [Transcript.after_t, Task.after_new]; exact hb.new)
  have e (k) (hk : k ≤ 3) : b.transcript.reply k = D.base.reply k :=
    (f.under.1.pre.reply (k := k) (by show _ < D.base.afterCommit.past.length; omega)).symm.trans (reply_past (by omega) hk)
  rw [e 1 (by omega), e 2 (by omega)]
theorem mem_tagged {z : World G × State G × Bool} {e : Live.Entry G} : e ∈ tagged tag z ↔ ∃ no < z.1.committed.length, TagAt tag z no ∧ batchAt z no = some e := by
  simp only [tagged, List.mem_filterMap, List.mem_reverse, List.mem_range]
  refine exists_congr fun no => and_congr_right fun _ => ?_
  split_ifs with c <;> simp [c]
theorem count_le (hG : G.Ok) (W : Well w g s ds) : #((s.runs.filter (TagS tag ·)).map (·.transcript.sid)).toFinset ≤ (tagged tag (w, s, false)).length := by
  refine (card_le_card (t := ((tagged tag (w, s, false)).map fun e => ds[e.no]?.bind (·.base.afterCommit.sid)).toFinset) fun y hy => ?_).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map _))
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
  obtain ⟨hb, tg⟩ := List.mem_filter.1 hb
  obtain ⟨D, hD, f⟩ := run_due W hb
  obtain ⟨bt, tg⟩ := (tags_iff hG W hD f).1 (of_decide_eq_true tg)
  have P := pins_of W hD
  refine List.mem_toFinset.2 (List.mem_map.2 ⟨_, mem_tagged.2 ⟨b.own.1, W.owes.length ▸ (List.getElem?_eq_some_iff.1 hD).1, ⟨D, P, tg⟩, batchAt_eq hG W.sane P bt⟩, ?_⟩)
  show ds[b.own.1]?.bind _ = _
  rw [hD]
  exact (f.under.1.rid (Up.pays_after hG P.pays).2.1).symm
/-- The run of an honest signer has the number that the first reply names. -/
theorem seat (W : Well w g s ds) (P : w.Pays D) (same : d.sid = D.base.afterCommit.sid) (ne : d.past ≠ []) {j} (hj : j ∈ d.task.parties \ G.corrupt) :
    ∃ c b, (d.reply 1).nonces j = .inl c ∧ w.runs[c]? = some b ∧ w.peerRun D.base j = some b ∧ b.log.length = D.base.past.length + 1 ∧
      b.transcript.upto D.base.past.length = D.base ∧ ∃ κ : PrepResult G, κ.revealed = D.told ∧ ∃ u k, (D.base.task.plan.party D.base.task j).after D.base.gots = .send u k ∧
        ∀ r l, k r l = .done κ := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 ne)
  have et : d.task = D.base.task.afterCommit := (Transcript.t_of_rid (by simp [Transcript.sid, hr]) same).trans (Transcript.after_t _)
  have sg : j ∈ D.base.task.signers := by rw [← Task.after_old, ← et]; exact (mem_sdiff.1 hj).1
  obtain ⟨b, hb, -, len, up, κ, told, -, f⟩ := P.seats j (mem_sdiff.2 ⟨mem_union_left _ (Task.keepers_subset _ sg), (mem_sdiff.1 hj).2⟩)
  obtain ⟨m1, m2, m3, m4⟩ := mate_spec hb
  obtain ⟨c, hc⟩ := List.getElem?_of_mem m1
  obtain ⟨r₀, h₀⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using m3 : b.transcript.past.getLast?.isSome)
  obtain ⟨r₁, h₁⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using (m4 ▸ m3 : D.base.sid.isSome) : D.base.past.getLast?.isSome)
  have n₀ := (W.sane.toTidy.named c b hc)
  have e₀ := Transcript.nonce_of_rid h₀ h₁ m4 n₀.1
  have e₁ := Transcript.nonce_of_rid hr ((Transcript.after_last fun _ => P.long.1).trans h₁) same (mem_union_left _ (mem_sdiff.1 hj).1)
  obtain ⟨-, k, fl⟩ := log_flight W.sane.toTidy hc (n := D.base.past.length) (List.getElem?_eq_getElem (by simp; omega))
  rw [up] at fl
  refine ⟨c, b, by rw [reply_first hr, e₁, ← m2, ← e₀]; exact n₀.2 _ h₀, hc, hb, len, up, κ, told, _, k, Eq.trans ?_ fl, fun r l => (f r l k _ fl).trans (if_pos (mem_union_left _ sg))⟩
  rw [steps, mate_task hb, m2]
/-- Two transcripts that begin one list of replies, and after which the next reply ends the steps, are equal. -/
theorem base_eq {d' : Transcript G} {l : List (Broadcast G)} {j u k u' k'} {κ κ' : PrepResult G} (et : d'.task = d.task) (h : d.past.reverse <+: l) (h' : d'.past.reverse <+: l)
    (sent : (d.task.plan.party d.task j).after d.gots = .send u k) (ends : ∀ r l, k r l = .done κ)
    (sent' : (d'.task.plan.party d'.task j).after d'.gots = .send u' k') (ends' : ∀ r l, k' r l = .done κ') : d' = d ∧ κ' = κ := by
  have one {d d' : Transcript G} {u k u' k'} {κ : PrepResult G} (p : d.past.reverse <+: d'.past.reverse) {P : PreCommit G (PrepResult G)} (sent : P.after d.gots = .send u k)
      (ends : ∀ r l, k r l = .done κ) (sent' : P.after d'.gots = .send u' k') : d'.past = d.past := by
    obtain ⟨_ | ⟨x, l⟩, e⟩ := p
    · exact List.reverse_injective (by rw [← e, List.append_nil])
    · rw [Transcript.gots, ← e, List.map_append, List.map_cons, PartySteps.after_append_st, ← Transcript.gots, sent, PartySteps.after_fly_cons, ends,
        PartySteps.after_done] at sent'
      cases sent'
  rw [et] at sent'
  have e : d' = d := by
    have : d'.past = d.past := (List.prefix_or_prefix_of_prefix h h').elim (fun p => one p sent ends sent') fun p => (one p sent' ends' sent).symm
    cases d; cases d'; cases et; cases this; rfl
  subst e
  cases sent.symm.trans sent'
  exact ⟨rfl, PartySteps.done.inj ((ends' {} 0).symm.trans (ends {} 0))⟩
theorem got_base (tr : Tracks L w) {c b} (hc : w.runs[c]? = some b) (len : b.log.length = d.past.length + 1) (up : b.transcript.upto d.past.length = d) :
    d.past.reverse <+: (L.got c).map (·.1) := by
  have := (tr.2.2 c b hc).2.2.2.1
  rw [len, Nat.add_sub_cancel, ← Transcript.reverse_upto, up] at this
  exact this ▸ List.take_prefix ..
theorem third (tr : Tracks L w) {c b} (hc : w.runs[c]? = some b) (long : 3 ≤ b.log.length) (n : ℕ) :
    (((L.sent c).getD 1 {}).toCoordinator n).2 = b.log.reverse[2]?.elim 0 fun y => (y.2.toCoordinator n).2 := by
  obtain ⟨l, e⟩ := (tr.2.2 c b hc).1
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[2]? = some y := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  rw [hy, ← e, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_tail, hy]; rfl
theorem rounded_congr {t : Task G} {x y : ℕ → Fp} (h : ∀ k < 2816, x k = y k) (e) : rounded t x e = rounded t y e := by
  rw [rounded, rounded, show both x = both y from Prod.ext (funext fun k => h k (by have := k.2; omega)) (funext fun k => h _ (by have := k.2; omega))]
theorem shown_congr (hG : G.Ok) {t : Task G} (ok : t.Ok) {told x y τ} (lt : τ < t.attempts) (h : t.slots ≠ 0 → ∀ j ∈ t.signers \ G.corrupt, ∀ n, Packed.place t true 6 ≤ n →
    n < Packed.place t true 7 → x j n = y j n) : ∀ k < 2816, shownBy t told x τ k = shownBy t told y τ k := fun k hk => by
  unfold shownBy
  dsimp only
  split_ifs with z
  · rfl
  have up := (nx_given (Packed.sizes G _ ⟨hG, ok, z⟩) {} lt hk).2.2
  rw [show Packed.place t true 11 = Packed.place t true 7 by simp [Packed.place, Packed.gives, sum_range_succ]] at up
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply]
  exact congrArg Prod.fst (sum_congr rfl fun j hj => by rw [h z j (leastOf_subset _ _ hj) _ (Nat.le_add_right ..) up])
theorem pub_shown (w : World G) (d : Transcript G) (told τ) : pubOf w d told τ = let r := rounded d.task (shownBy d.task told (fun j => (w.holds d j).received true j) τ) 0
    both (roundedSum w d τ) + (modq r.1, modq r.2) := by
  have : (fun j => (w.peerRun d j).elim 0 (·.own.1.received true j)) = fun j => (w.holds d j).received true j := funext fun j => by
    unfold World.holds; cases w.peerRun d j <;> rfl
  simp only [pubOf, handed, Task.after_old, ← this]
  rfl
/-- The public part from the record is that of the session. -/
theorem part_pub (hG : G.Ok) (W : Well w g s ds) (tr : Tracks L w) (P : w.Pays D) (bt : IsBatch D.base.task) (R : Rounds D.base.task) {τ} (live : (D.told τ).isSome) :
    partIn L D.base D.told τ = pubOf w D.base D.told τ := by
  have four := P.long.2 bt.new
  have ne : D.base.afterCommit.past ≠ [] := List.length_pos_iff.1 (Up.pays_after hG P).2.1
  have st {j} (hj : j ∈ D.base.task.signers \ G.corrupt) := seat W P (d := D.base.afterCommit) rfl ne (j := j) (by rwa [Transcript.after_t, Task.after_old])
  simp only [reply_past (d := D.base) (k := 1) (by omega) (by omega)] at st
  have sum : (fun k => ∑ i ∈ D.base.task.rounders, ((D.base.reply 1).nonces i).elim
      (fun c => (((L.sent c).getD 1 {}).toCoordinator (2816 * roundingPair D.base τ + k)).2) 0) = roundedSum w D.base τ := funext fun k => by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨c, b₀, n₀, hc, mate, len, -⟩ := st (mem_sdiff.2 ⟨Find.rounders_keepers hG P.ok bt.new hi, disjoint_left.1 R hi⟩)
    rw [n₀, mate]
    exact third tr hc (by omega) _
  rw [pub_shown, partIn, sum, rounded_congr (shown_congr hG P.ok (P.told τ live) (y := fun j => (w.holds D.base j).received true j) fun z j hj n lo hi => ?_)]
  obtain ⟨c, b₀, n₀, hc, mate, len, -⟩ := st hj
  have := P.packed z
  have e := (tr.2.2 c b₀ hc).2.2.2.2.2
  rw [mate_task mate] at e
  simp only [handIn, n₀, Sum.elim_inl, World.holds, mate, Option.elim]
  exact (e z (by omega) j n lo hi).symm
/-- A good attempt is no miss. -/
theorem not_missed {t : Task G} {key : KeyInfo} {x : OutputShares} {part τ m k p} (F : Live.Formed t.row x τ) (rng : InRange k) (im : Common.image (g (.a key.rho)) k = key.t)
    (hk : x .key = keyAndGram t.row k) (hp : Up.Table.pick g t.row (g (.a key.rho)) (Up.Table.mu g (key.pk (g (.a key.rho))) m) ((Values.of x part τ).wt (g (.a key.rho))) = some p)
    (good : (Values.of x part τ).Good t.row (g (.a key.rho)) key p) : fixed g (missCode t key x part τ m) ≠ .pure True := by
  set A := g (.a key.rho) with hA
  have xk : (Values.of x part τ).k = k := Live.of_key rng (fun i _ => by rw [hk]) ..
  have pk : key.pk A = ⟨key.rho, A, high (Common.image A k)⟩ := by rw [im]; rfl
  have e : (fun i : Fin (5 * 256) => (x .key i).2) = modq k.1 := funext fun i => by
    have := i.2
    simp [hk, keyAndGram, cut, flat, nth, modq, show i.val < 1280 by omega, show i.val < 2816 by omega]
  have acc : Accepted g (key.pk A) m (assemble (key.pk A) ((Values.of x part τ).wt A) p ((Values.of x part τ).y.1 + offset p.k + scale p.c (modq k.1))) := by
    have sh := good.2
    rw [Values.sig, xk] at sh
    rw [pk] at sh hp ⊢
    exact Correct.honest g t.row key.rho A k m (Values.of x part τ).y p (picked_iff.2 hp) sh
  obtain ⟨-, gr, hot⟩ := id F
  have gv := Live.of_gv (t := t) F rng (fun i _ => by rw [hk]) part p.c
  have cell : (Values.of x part τ).cell = gr.val / 2 ^ 37 := (congrArg Live.cellOf (funext hot)).trans (Live.cellOf_hot gr)
  have ad : Admitted t.row (testShare t (masked x) p.c τ x) (gr.val / 2 ^ 37) := by
    have := good.1
    rw [cell, ← gv] at this
    exact this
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
  rw [missCode, fixed_bind, show fixed g (call (Ora.a key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, fixed_bind,
    show fixed g (digest hash (key.pk A) m) = PMF.pure (Up.Table.mu g (key.pk A) m) from rfl, PMF.pure_bind]
  dsimp only
  rw [fixed_bind, show fixed g (pickOffset t.row hash A _ _) = _ from Up.fixed_steer g .., PMF.pure_bind]
  erw [hp]
  dsimp only
  rw [fixed_bind, e]
  erw [acc]
  rw [PMF.pure_bind, fixed_pure]
  intro h
  have := (PMF.mem_support_pure_iff ..).1 ((congrArg PMF.support h).symm.subset ((PMF.mem_support_pure_iff ..).2 rfl))
  exact (this ▸ trivial : ¬ _) ⟨one, trivial⟩
theorem fromVis : FromVis := by
  intro G g w s L tag m k δ hG h present tr whole typ fit ⟨count, all⟩
  obtain ⟨ds, W, -⟩ := Live.invM hG Live.logged_carriedM h rfl
  refine ⟨count.trans (count_le hG W), fun e he => ?_⟩
  obtain ⟨no, lt, ⟨D₀, P₀, tg⟩, at'⟩ := mem_tagged.1 he
  obtain ⟨b, hb, rfl⟩ := present no lt
  obtain ⟨D, hD, f⟩ := run_due W hb
  have P := pins_of W hD
  rw [(P₀.unique hG W.sane P).1] at tg
  have bt : IsBatch D.base.task := by
    obtain ⟨-, isb, y, hy, ey⟩ := Live.batchAt_spec at'
    obtain ⟨y', hy', r⟩ := P.rid
    cases hy.symm.trans hy'
    rwa [ey, rid_task r] at isb
  obtain rfl := Option.some.inj ((batchAt_eq hG W.sane P bt).symm.trans at')
  obtain ⟨d, told, o, S, key, K, τ, same, long, ht, honest, ⟨r, hr⟩, least, each, miss⟩ := all b hb ((tags_iff hG W hD f).2 ⟨bt, tg⟩)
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
  have part : partIn L d D.told τ = pubOf w d D.told τ := part_pub hG W tr P.pays bt honest (Option.isSome_iff_ne_none.2 live)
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
  have vx : Values.of C.tot (pubOf w d D.told τ) τ = Values.of x (partIn L d D.told τ) τ := by
    simp only [Values.of, part, tot (.nonce τ) nofun, tot .key nofun, tot (.noise τ) nofun]
  have xk : (Values.of x (partIn L d D.told τ) τ).k = k := Live.of_key wk.1 (fun i _ => by rw [hk]) ..
  set e := Live.Entry.of w b.own.1 d D.told C.tot with he'
  have bk : e.key = key := by simp only [he', Live.Entry.key, Live.Entry.of, ht]
  have bx : e.vals τ = some (Values.of x (partIn L d D.told τ) τ) := by simp only [he', Live.Entry.of, hy, Option.map_some, vx]
  have first : e.first = some τ := by
    have same' : (fun τ' => (e.vals τ').isSome) = fun τ' => decide (D.told τ' ≠ none) := funext fun τ' => by
      show ((D.told τ').map _).isSome = _
      cases D.told τ' <;> simp
    rw [Live.Entry.first, same', least]
  have pass : Moulin.Proof.Passes Class.c32.row k := by have := wk.2.1; rwa [← home, ← Task.row, row] at this
  have proper : e.Proper δ (g (.a key.rho)) τ (Values.of x (partIn L d D.told τ) τ).k := by
    rw [xk]
    refine ⟨honest, by_contra fun n => ?_, wk.1, pass, by rw [bk]; exact wk.2.2.1, by_contra fun n => fit ⟨_, hr, home ▸ ok.2.1.mono ok.1, k, wk, pass, n⟩⟩
    obtain ⟨a, ha, done⟩ := W.entered b hb D hD
    have hj : b.party ∈ d.afterCommit.task.parties \ G.corrupt := by
      have := f.under.2.1
      rwa [ct, Task.after_new, show d.task.receivers = ∅ by rw [ht]; rfl, union_empty, ← Transcript.after_t] at this
    obtain ⟨-, a', -, -, mate, -, up, -⟩ := seat W P.pays same ne hj
    cases (Option.mem_def.1 ha).symm.trans mate
    have ta : a.transcript.task = d.task := mate_task mate
    refine typ ⟨a, (mate_spec mate).1, done, by rw [ta, ht], ta ▸ honest, roundingPair a.transcript τ, ?_, ?_⟩
    · have t32 : a.transcript.task.attempts ≤ 32 := by rw [ta, ht]; exact (batch_tries ok ht).1
      have pos : 0 < a.transcript.task.candidates := by
        have : 4 ≤ a.transcript.task.attempts := by have := ok.2.2.2; rw [ta]; rw [ht] at this ⊢; obtain ⟨K, k, u⟩ := K; exact this.1
        rw [Task.candidates]; omega
      refine (Packed.live_lt (a.transcript.reply 3) τ pos).trans_le ?_
      rw [Task.candidates, Task.audits]; split_ifs <;> omega
    · have : e.rest = Live.restOf w a.transcript := by rw [he', Live.Entry.of, hd, ← up, (Live.pubOf_upto (hd ▸ by omega)).2]
      rwa [this] at n
  rw [Live.Entry.fails, bk, fixed_bind, show fixed g (call (Ora.a key.rho) : X _) = PMF.pure (g (.a key.rho)) from rfl, PMF.pure_bind,
    Live.failsAt_some first bx, if_pos proper, fixed_bind, bk,
    show fixed g (digest hash _ m) = PMF.pure (Up.Table.mu g (key.pk (g (.a key.rho))) m) from rfl, PMF.pure_bind,
    fixed_bind, show fixed g (pickOffset Class.c32.row hash _ _ _) = _ from Up.fixed_steer g .., PMF.pure_bind, fixed_pure]
  refine congrArg PMF.pure ((Bool.not_eq_true' _).mpr (decide_eq_false fun ⟨p, hp, good⟩ => ?_))
  rw [← row] at hp good
  exact not_missed F wk.1 wk.2.2.1 hk hp good miss
end MoulinMajority.Sealed.Identify.Miss
