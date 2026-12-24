import MoulinHelped.Live.Proof.ShortPhase
/-! # The entry of a batch at a completed session -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.FirstBatch MoulinHelped.Correct
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {no : ℕ} {D : Due G} {ds : List (Due G)}

theorem Formed.congr {r : Row} {tot tot' : OutputShares} {τ : ℕ} (F : Formed r tot τ) (h : ∀ x, x ≠ .key → x ≠ .pad → tot' x = tot x) :
    Formed r tot' τ := by
  simpa only [Formed, h (.cross τ) nofun nofun, h (.nonce τ) nofun nofun, h .keyMask nofun nofun, h (.noise τ) nofun nofun] using F
def AllFormed (w : World G) (ds : List (Due G)) : Prop := ∀ no D, ds[no]? = some D → IsBatch D.base.task → ∀ τ, (D.told τ).isSome →
  Formed D.base.task.row (Up.crowdOf w no D).tot τ
theorem formed_steady (hG : G.Ok) : Steady (midMode (G := G) g) fun z => z.2.2 = false → ∃ ds, Well z.1 g z.2.1 ds ∧ AllFormed z.1 ds := by
  rintro x ⟨w, s, l⟩ h r hr ur
  obtain rfl : l = false := by
    cases l
    · rfl
    · exact absurd (mid_lost_stays x (w, s, true) rfl r hr) (by simp [ur])
  obtain ⟨ds, W, F⟩ := h rfl
  rcases step_dues hG W hr ur with ⟨e, W'⟩ | ⟨w', a, κ, I, aim, ha, π, u, pw, -, e, W'⟩
  · exact ⟨ds, W', fun no D hD hb τ ho => by rw [tot_congr (w := w) (by rw [e])]; exact F no D hD hb τ ho⟩
  · refine ⟨_, W', fun no D hD hb τ ho => ?_⟩
    have len : ds.length = w'.committed.length := pw ▸ W.owes.length
    rcases Nat.lt_or_ge no ds.length with lt | ge
    · rw [List.getElem?_append_left lt] at hD
      rw [tot_congr (w := w) (by rw [e, World.with, List.getElem?_append_left (len ▸ lt), pw])]
      exact F no D hD hb τ ho
    · have ok := (Up.owes_get W'.owes hD).ok
      rw [List.getElem?_append_right ge, List.getElem?_singleton] at hD
      split_ifs at hD with z
      cases hD
      obtain rfl : no = w'.committed.length := by omega
      obtain ⟨S, key, K, ht⟩ := id hb
      obtain ⟨h, hh⟩ := Finset.min_of_nonempty (honest_holder hG ok)
      obtain ⟨m, z, δ, y, rfl⟩ := ideal_support ht hh ha
      rw [e]
      exact (formed_aimL ho y).congr fun x h1 h2 => (tot_new hG hb ok x h2).trans (update_of_ne h1 ..)
theorem formed (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (un : z.2.2 = false) (P : Pins z.1 z.2.1 no D) (hb : IsBatch D.base.task)
    {τ : ℕ} (ho : (D.told τ).isSome) : Formed D.base.task.row (Up.crowdOf z.1 no D).tot τ := by
  obtain ⟨ds, W, F⟩ := (formed_steady hG).free h (fun _ => ⟨[], (kept_holds G g hG).1, nofun⟩) un
  obtain ⟨y, hy, -⟩ := P.rid
  obtain ⟨D', hD⟩ : ∃ D', ds[no]? = some D' := ⟨_, List.getElem?_eq_getElem (W.owes.length ▸ (List.getElem?_eq_some_iff.1 hy).1)⟩
  obtain ⟨h1, h2, h3⟩ := P.unique hG W.sane (pins_of W hD)
  rw [h3, h1]
  exact F no D' hD (h1 ▸ hb) τ (h2 ▸ ho)

variable {v : Phase G} {a : PrepRun G} {E : Party G → OutputShares}
/-- The attempt has a pick, is taken, and its signature is accepted. -/
def Wins (g : Oracles) (v : Phase G) : Prop := let A := g (.a v.key.rho); ∃ p wt, picksAt g v v.τ = some p ∧ v.digits A v.τ = some wt ∧
  v.τ ∈ v.taken (picksAt g v) ∧ Accepted g (v.key.pk A) v.msg (assemble (v.key.pk A) wt p (v.z (picksAt g v) p))
theorem held_values (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (kept : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g)
    (H₀ : RanOut v (z.1, z.2.1) (g (.a v.key.rho)) (picksAt g v) a E) (mem : v.τ ∈ v.attempts) (pub : v.pub = pubOf z.1 a.transcript v.told v.τ) :
    let A := g (.a v.key.rho)
    ∃ b x, batchAt z v.no = some b ∧ b.no = v.no ∧ b.t = a.transcript.task ∧ b.key = v.key ∧ (∀ τ, (b.vals τ).isSome = (v.told τ).isSome) ∧
      b.vals v.τ = some x ∧ v.y E = x.y ∧ v.digits A v.τ = some (x.wt A) ∧ z.2.1.Consistent A v.key x.k ∧ b.keyTot = keyAndGram b.t.row x.k ∧
      ∀ p, Up.Table.pick g b.t.row A (Up.Table.mu g (v.key.pk A) v.msg) (x.wt A) = some p → x.Good b.t.row A v.key p → Wins g v := by
  intro A
  obtain ⟨w, s, l⟩ := z
  obtain ⟨ds, W, D, T, pk, dig, fin⟩ := ended_facts hG h kept whole H₀
  have H := H₀.ready
  obtain ⟨D', κ, hD', -, -, -, len, up⟩ := held_due hG W H
  obtain rfl : D = D' := Option.some.inj (T.due.symm.trans hD')
  obtain ⟨aft, S, K, ht⟩ := H.task
  obtain ⟨S', K', ta, -⟩ := Task.batch_of_after (aft.symm.trans ht)
  have P := pins_of W T.due
  have bt : D.base.task = a.transcript.task := by rw [← up]; rfl
  have hb : IsBatch D.base.task := ⟨_, _, _, bt.trans ta⟩
  have four := P.pays.long.2 hb.new
  have row : v.d.task.row = a.transcript.task.row := by rw [aft, Task.after_row]
  have single := mid_single hG h
  obtain ⟨k, c, wk, c0, hc⟩ := T.key hG W H single whole
  have hC : (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) := by rw [Up.crowds_get, T.due]; rfl
  have F := fun ho => formed (τ := v.τ) hG h kept P hb ho
  have tot := fun x h1 h2 => T.tot (x := x) h1 h2
  have ts : v.attempts = (Up.crowdOf w v.no D).ts v.d := ts_eq T.under T.three
  have tries := T.tries
  have ct : (Up.crowdOf w v.no D).t = v.d.task := T.task
  have ok' : v.d.task.Ok := ct ▸ W.tidy.ok hC
  have ho : (D.told v.τ).isSome := Option.isSome_iff_ne_none.2 ((tries ⟨by rw [ct, ht], T.three.ge⟩).2.2 _ (ts ▸ mem))
  have lt : v.τ < 32 := (P.pays.told _ ho).trans_le (by rw [bt, ta]; exact (Fast.First.batch_tries (bt ▸ P.pays.ok) ta).1)
  have at' := batchAt_eq (l := l) hG W.sane P hb
  generalize Up.crowdOf w v.no D = C at F tot ts ct pk fin at'
  have key : C.tot .key = keyAndGram a.transcript.task.row k := by
    rw [← tot .key nofun nofun, ← curve_total hG ok' (by rw [ht]; rfl) (.name .key) hc, c0, ← row, ht]; rfl
  have e : pubOf w D.base D.told v.τ = v.pub := by rw [pub, ← up, (pubOf_upto (by omega)).1, T.told]
  have xk : (Values.of C.tot v.pub v.τ).k = k := of_key wk.1 (fun i _ => by rw [key]) ..
  have xy : v.y E = (Values.of C.tot v.pub v.τ).y := by simp only [Phase.y, Values.of, tot (.nonce v.τ) nofun nofun]
  have hw : v.digits A v.τ = some ((Values.of C.tot v.pub v.τ).wt A) := by rw [dig mem, xy]; rfl
  refine ⟨_, Values.of C.tot v.pub v.τ, at', rfl, bt, by simp only [Entry.key, Entry.of, bt, ta], fun τ => by simp [Entry.of, T.told],
    ?_, xy, hw, xk.symm ▸ wk, by rw [xk]; exact key.trans (by rw [← bt]; rfl), fun p hp good => ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ho
    simp only [Entry.of, hy, Option.map_some, e]
  have hp' : picksAt g v v.τ = some p := by
    simp only [picksAt, Ask.ans, if_pos lt]
    rw [hw, row, ← bt]; exact hp
  obtain ⟨-, gr, hot⟩ := F ho
  have hc' : C.c g v.d v.key v.τ = some p.c := by rw [Crowd.c, ← pk, hp']; rfl
  have acc : v.τ ∈ C.taken g v.d v.key := by
    refine taken_of_accepts (gr := gr) (List.mem_filter.2 ⟨ts ▸ mem, by simp [hc']⟩) hot ?_
    have gv := of_gv (t := C.t) (by rw [ct, row, ← bt]; exact F ho) wk.1 (fun i _ => by rw [key, ct, row]) v.pub p.c
    have cell : (Values.of C.tot v.pub v.τ).cell = gr.val / 2 ^ 37 := (congrArg cellOf (funext hot)).trans (cellOf_hot gr)
    rw [hc', Option.getD_some]
    refine Eq.mpr (congrArg (Accepts C.t.row · gr) gv) ?_
    rw [Accepts, ← cell, ct, row, ← bt]
    exact good.1
  have hne : (G.members v.key.committee).Nonempty := by have := ok'.2.1.mono ok'.1; rwa [ht] at this
  obtain ⟨taken, signs⟩ := fin acc
  obtain ⟨k', wk', hz, ok⟩ := signs p _ _ hp' hw id
  obtain rfl := whole_key_unique hG single hne wk wk'
  refine ⟨p, _, hp', hw, taken, ok ?_⟩
  have sh := good.2
  rw [Values.sig, xk, ← xy] at sh
  rw [show v.z (picksAt g v) p = _ from hz]
  exact sh
theorem valid_of_values (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (kept : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g)
    (H₀ : RanOut v (z.1, z.2.1) (g (.a v.key.rho)) (picksAt g v) a E) (mem : v.τ ∈ v.attempts) (pub : v.pub = pubOf z.1 a.transcript v.told v.τ) {x p}
    (hx : valuesOf v.no v.τ z = some x) (hp : Up.Table.pick g a.transcript.task.row (g (.a v.key.rho))
      (Up.Table.mu g (v.key.pk (g (.a v.key.rho))) v.msg) (x.wt (g (.a v.key.rho))) = some p)
    (good : x.Good a.transcript.task.row (g (.a v.key.rho)) v.key p) : Wins g v := by
  obtain ⟨b, x', hb, -, bt, -, -, hx', -, -, -, -, H⟩ := held_values hG h kept whole H₀ mem pub
  obtain rfl : x' = x := Option.some.inj (hx'.symm.trans ((congrArg (·.bind (·.vals v.τ)) hb).symm.trans hx))
  exact H p (bt ▸ hp) (bt ▸ good)

theorem mem_triesOf {z : World G × State G × Bool} {b : Entry G} : b ∈ entries z ↔ ∃ no, batchAt z no = some b := by
  simp only [entries, List.mem_filterMap, List.mem_reverse, List.mem_range]
  refine ⟨fun ⟨no, _, h⟩ => ⟨no, h⟩, fun ⟨no, h⟩ => ⟨no, by_contra fun n => ?_, h⟩⟩
  rw [batchAt_none fun y hy => absurd (List.getElem?_eq_some_iff.1 hy).1 n] at h
  cases h
theorem batchAt_some (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (un : z.2.2 = false) {y} (hy : z.1.committed[no]? = some y)
    (hb : IsBatch y.1.1) : ∃ b, batchAt z no = some b ∧ b.no = no ∧ b.t = y.1.1 := by
  obtain ⟨w, s, l⟩ := z
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h un
  obtain ⟨D, hD⟩ : ∃ D, ds[no]? = some D := ⟨_, List.getElem?_eq_getElem (W.owes.length ▸ (List.getElem?_eq_some_iff.1 hy).1)⟩
  have P := pins_of W hD
  obtain ⟨y', hy', r⟩ := P.rid
  cases hy.symm.trans hy'
  exact ⟨_, batchAt_eq hG W.sane P (rid_task r ▸ hb), rfl, (rid_task r).symm⟩
theorem batchAt_spec {z : World G × State G × Bool} {b : Entry G} (h : batchAt z no = some b) :
    b.no = no ∧ IsBatch b.t ∧ ∃ y, z.1.committed[no]? = some y ∧ b.t = y.1.1 := by
  unfold batchAt at h
  split_ifs at h with c
  cases h
  obtain ⟨y, hy, r⟩ := c.choose_spec.1.rid
  exact ⟨rfl, c.choose_spec.2, y, hy, (rid_task r).symm⟩
theorem length_triesOf (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (un : z.2.2 = false) :
    (entries z).length = z.1.committed.countP fun y => IsBatch y.1.1 := by
  have e (n) (hn : n ≤ z.1.committed.length) : ((List.range n).reverse.filterMap (batchAt z)).length =
      (z.1.committed.take n).countP fun y => IsBatch y.1.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hy := List.getElem?_eq_getElem (show n < z.1.committed.length from hn)
      rw [List.range_succ, List.reverse_append, List.filterMap_append, List.length_append, ih (by omega), List.take_add_one, hy,
        List.countP_append, add_comm]
      congr 1
      by_cases hb : IsBatch z.1.committed[n].1.1
      · obtain ⟨b, e, -⟩ := batchAt_some hG h un hy hb
        simp [e, hb]
      · simp [batchAt_none (z := z) fun y h => by cases hy.symm.trans h; exact hb, hb]
  exact (e _ le_rfl).trans (by rw [List.take_length])
end MoulinHelped.Live
