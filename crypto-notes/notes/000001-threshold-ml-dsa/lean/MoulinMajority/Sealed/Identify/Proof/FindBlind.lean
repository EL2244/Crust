import MoulinMajority.Sealed.Identify.Proof.FindPlan
import MoulinMajority.Sealed.Identify.Proof.FindBlindRare
import MoulinMajority.Proof.EndAll
import MoulinMajority.Proof.Invariants.All
/-! # An adversary names a doomed session with small chance -/
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.Sealed.Blind
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Find MoulinMajority.Sealed.Identify
open scoped ENNReal
variable {G : Setup} {g : Oracles} {I : SessionId G}

abbrev Named (G : Setup) := SessionId G × (Party G → Bool → Party G → Vals)
/-- All honest runs of I wait for the reply to round 2, and the totals with the private parts x are bad. -/
def Waits (bad : Dealt → Prop) (I : SessionId G) (x : Party G → Bool → Party G → Vals) (w : World G) : Prop := ∃ a : Party G → PrepRun G,
  (∀ j ∈ I.1.parties \ G.corrupt, a j ∈ w.runs ∧ (a j).party = j ∧ (a j).transcript.sid = some I ∧ (a j).transcript.past.length = 1 ∧ (a j).wait.isSome) ∧
  bad (totalsOf I.1 fun j => { w.own (a j) with received := x j })
/-- Some run of I has stopped or has gone on. -/
def Dead (I : SessionId G) (w : World G) : Prop :=
  ∃ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a ∧ a.transcript.sid = some I ∧ (a.wait = none ∨ 2 ≤ a.transcript.past.length)
def won (I : SessionId G) (bad : Dealt → Prop) (y : Named G) (z : St (later G g)) : ℝ≥0∞ := if y.1 = I ∧ Waits bad I y.2 z.1 then 1 else 0
def named (I : SessionId G) (y : Named G) (_ : St (later G g)) : ℝ≥0∞ := if y.1 = I then 1 else 0
abbrev worthOf (g : Oracles) (fin : Named G → St (later G g) → ℝ≥0∞) := Hop.val (step Task.plan (realMode G g)) fin

theorem sid_task {d : Transcript G} (h : d.sid = some I) : I.1 = d.task := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl
theorem sid_ne {d : Transcript G} (h : d.sid = some I) : d.past ≠ [] := fun e => by simp [Transcript.sid, e] at h
theorem sid_cons {d : Transcript G} (r : Broadcast G) (h : d.past ≠ []) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = d.sid := by
  obtain ⟨t, _ | ⟨a, l⟩⟩ := d
  · exact absurd rfl h
  · simp only [Transcript.sid, List.getLast?_cons_cons]
theorem sid_suffix {d d' : Transcript G} (e : d'.task = d.task) (h : d.past <:+ d'.past) (n : d.past ≠ []) : d'.sid = d.sid := by
  obtain ⟨l, hl⟩ := h
  simp only [Transcript.sid, e, ← hl, List.getLast?_append_of_ne_nil _ n]
theorem worth_mono {f f' : Named G → St (later G g) → ℝ≥0∞} (h : ∀ y z, f y z ≤ f' y z) (P z) : worthOf g f P z ≤ worthOf g f' P z := by
  unfold worthOf Hop.val; exact Tool.Hyb.avg_mono _ fun r => h r.1 r.2
theorem worth_const (c : ℝ≥0∞) (P z) : worthOf g (fun (_ : Named G) _ => c) P z = c := by
  unfold worthOf Hop.val; exact Tool.Hyb.avg_const _ _
theorem one_run {w : World G} (hw : w.Sane Task.plan) {c c' : ℕ} {a a' : PrepRun G} (ha : w.runs[c]? = some a) (ha' : w.runs[c']? = some a')
    (h : a.transcript.sid = some I) (h' : a'.transcript.sid = some I) (e : a'.party = a.party) : a' = a := by
  have u := rid_nonce_own hw ha (sid_ne h) h
  have u' := rid_nonce_own hw ha' (sid_ne h') h'
  rw [e, u] at u'
  cases u'
  exact Option.some.inj (ha'.symm.trans ha)
theorem seat {w : World G} (hw : w.Sane Task.plan) (hB : I.1.Batch) {c : ℕ} {a : PrepRun G} (ha : w.runs[c]? = some a) (h : I.1 = a.transcript.task) :
    a.party ∈ I.1.parties \ G.corrupt := by
  have hf := (hw.runs c a ha).task.2
  obtain ⟨-, S, key, K, hBt⟩ := hB
  have hn : a.transcript.task.receivers = ∅ := by rw [← h, hBt]; rfl
  rw [h]; simpa [hn] using hf
theorem dead_not {w : World G} (hw : w.Sane Task.plan) (hB : I.1.Batch) (hd : Dead I w) {bad x} : ¬ Waits bad I x w := by
  rintro ⟨a, ha, -⟩
  obtain ⟨c, b, hb, hs, e⟩ := hd
  obtain ⟨m, p, s, l, u⟩ := ha b.party (seat hw hB hb (sid_task hs))
  obtain ⟨c', hc'⟩ := List.getElem?_of_mem m
  rw [one_run hw hb hc' hs s p] at l u
  rcases e with e | e
  · simp [e] at u
  · omega
variable (hG : G.Ok)
include hG
theorem sane_step {x : Move G} {z : St (later G g)} (hz : z.1.Sane Task.plan) {r} (hr : r ∈ (step Task.plan (realMode G g) x z).support) :
    r.2.1.Sane Task.plan ∧ Moves Task.plan z.1 x (r.1, r.2.1) :=
  have hK := keeps G Task.plan hG (planned G hG)
  ⟨hK.2.1 x z.1 (r.1, r.2.1) hz (hK.2.2 _ _ x z r hr), hK.2.2 _ _ x z r hr⟩
theorem dead_stays {w : World G} (hw : w.Sane Task.plan) {x : Move G} {y} (hm : Moves Task.plan w x y) (hd : Dead I w) : Dead I y.2 := by
  obtain ⟨c, a, ha, hs, e⟩ := hd
  obtain ⟨b, hb, -, b2, b3, -, -, -, -, b4⟩ := (grows_move hG (planned G hG) hw hm).runs c a ha
  refine ⟨c, b, hb, (sid_suffix b2 b3 (sid_ne hs)).trans hs, e.elim (fun e => .inl (by rw [b4 e, e])) fun e => .inr (e.trans b3.length_le)⟩
theorem dead_zero (hB : I.1.Batch) (bad) (P : Prog (Move G) Move.Reply (Named G)) : ∀ z : St (later G g), z.1.Sane Task.plan → Dead I z.1 →
    worthOf g (won I bad) P z = 0 := by
  induction P with
  | ret a => intro z hz hd; rw [worthOf, Tool.Hyb.val_ret, won, if_neg fun h => dead_not hz hB hd h.2]
  | draw p k ih =>
    intro z hz hd; rw [worthOf, Tool.Hyb.val_draw]
    exact le_antisymm ((avg_mono_supp p fun b _ => (ih b z hz hd).le).trans (Tool.Hyb.avg_const _ _).le) zero_le
  | ask x k ih =>
    intro z hz hd; rw [worthOf, Tool.Hyb.val_ask]
    exact le_antisymm ((avg_mono_supp _ fun r hr => (ih r.1 r.2 (sane_step hG hz hr).1
      (dead_stays hG hz (sane_step hG hz hr).2 hd)).le).trans (Tool.Hyb.avg_const _ _).le) zero_le
omit hG in
theorem dead_after {w : World G} (hw : w.Sane Task.plan) (hl : (w.tables.lookup I).isSome) {x : Move G} (hx : ¬ SafeMove I w x) {y}
    (hm : Moves Task.plan w x y) : Dead I y.2 := by
  cases x with
  | start j t => exact absurd trivial hx
  | look => exact absurd trivial hx
  | online x => exact absurd trivial hx
  | abort c =>
    simp only [SafeMove, not_forall, not_not] at hx
    obtain ⟨a, ha, hs⟩ := hx
    have ha : w.runs[c]? = some a := ha
    obtain ⟨μ, rfl⟩ := hm
    rw [answer_stop, ha]
    exact ⟨c, { a with wait := none }, by show (w.runs.set c _)[c]? = _; simp [(List.getElem?_eq_some_iff.1 ha).1], hs, .inl rfl⟩
  | reply c r p =>
    simp only [SafeMove, not_forall] at hx
    obtain ⟨a, ha, hs, hn⟩ := hx
    have ha : w.runs[c]? = some a := ha
    have ne : a.transcript.past ≠ [] := fun e => hn ⟨e, hl⟩
    have hs' : a.transcript.sid = some I := (sid_cons r ne).symm.trans hs
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨μ, rfl⟩ := hm
    rcases hh : w.hears c r p with _ | (u | f)
    · rw [answer_reply_none Task.plan μ w hh]
      refine ⟨c, a, ha, hs', .inl ?_⟩
      by_contra hw'
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hw'
      have len := (hw.runs c a ha).length
      rcases e : a.log with _ | ⟨⟨s, b⟩, l⟩
      · rw [e] at len; exact ne (List.length_eq_zero_iff.1 (Nat.le_zero.1 len))
      · simp [World.hears, ha, Run.take, hk, e] at hh
    · rw [answer_reply_word Task.plan μ w ha hh]
      exact ⟨c, { a with wait := none }, by show (w.runs.set c _)[c]? = _; simp [lt], hs', .inl rfl⟩
    · rw [answer_reply Task.plan μ w ha hh]
      change Dead I (replyRest μ c a r p f (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩)).2
      obtain ⟨-, d2⟩ := drawn_id μ w ⟨a.transcript.task, r :: a.transcript.past⟩
      set v := if Draws a then μ.dither (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2
      obtain ⟨b', -, h2, -, h4, -⟩ := settle_own μ (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) c (heard a r p v) f
      have hrest : (replyRest μ c a r p f (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩)).2.runs = w.runs.set c b' := by
        rw [← d2]; exact h4
      refine ⟨c, b', by rw [hrest]; simp [lt], by rw [h2]; exact hs, .inr ?_⟩
      rw [h2]
      show 2 ≤ (r :: a.transcript.past).length
      have := List.length_pos_iff.2 ne
      simp only [List.length_cons]; omega

variable (hB : I.1.Batch) {F : Type} [Fintype F] [Nonempty F] (D : F → Table G) (hD : ∀ x, Find.Blind I.1 (D x)) (bad : Dealt → Prop) (R : ℕ)
  (hR : ∀ C : SessionView G, C.Keyed I.1.parties I.1.parties → ∀ T, #(univ.filter fun x : F => bad (totalsOf I.1 (C.holds (T + D x)))) ≤ R)
omit hG [Nonempty F] in
include hB hR in
theorem end_count {w : World G} (hw : w.Sane Task.plan) (hl : (w.tables.lookup I).isSome) (x : Party G → Bool → Party G → Vals) :
    #(univ.filter fun u : F => Waits bad I x (w.bump I (D u))) ≤ R := by
  by_cases e : ∃ u, Waits bad I x (w.bump I (D u))
  swap
  · rw [Finset.filter_eq_empty_iff.2 fun u _ h => e ⟨u, h⟩]; exact Nat.zero_le _
  obtain ⟨u₀, a, ha, -⟩ := e
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hl
  have hn : I.1.receivers = ∅ := by obtain ⟨-, S, key, K, e⟩ := hB; rw [e]; rfl
  let C : SessionView G := ⟨I.1, Task.plan I.1, fun j => ({ (a j).own.1 with received := x j }, (a j).own.2)⟩
  have key (j) (hj : j ∈ I.1.parties \ G.corrupt) (i) (hi : i ∈ I.1.parties \ G.corrupt) (ne : i ≠ j) : (a j).own.1.named i = none := by
    obtain ⟨m, -, s, -⟩ := ha j hj
    obtain ⟨c, hc⟩ := List.getElem?_of_mem (show a j ∈ w.runs from m)
    exact key_of_sane hw hB (c := fun _ => c) j hj _ hc (sid_task s).symm i hi ne
  refine le_trans (card_imp _ _ fun u ⟨a', ha', hb⟩ => ?_) (hR C (fun i hi j hj ne => ⟨key i hi j hj ne.symm, key j hj i hi ne⟩) T)
  have hl' : (w.bump I (D u)).tables.lookup I = some (T + D u) := lookup_bump _ I _ T hT
  refine (totalsOf_congr hn fun j hj => ?_) ▸ hb
  obtain ⟨m, p, s, -⟩ := ha j hj
  obtain ⟨m', p', s', -⟩ := ha' j hj
  obtain ⟨c, hc⟩ := List.getElem?_of_mem (show a j ∈ w.runs from m)
  obtain ⟨c', hc'⟩ := List.getElem?_of_mem (show a' j ∈ w.runs from m')
  rw [one_run hw hc hc' s s' (p'.trans p.symm)]
  simp only [World.own, s, Option.bind_some, hl', Option.getD_some, SessionView.holds, C, p]
include hB hD hR
theorem after_draw (P : Prog (Move G) Move.Reply (Named G)) : ∀ z : St (later G g), z.1.Sane Task.plan → (z.1.tables.lookup I).isSome →
    (∀ u, (z.1.bump I (D u)).Sane Task.plan) → ∑ u, worthOf g (won I bad) P (z.1.bump I (D u), z.2) ≤
      (R : ℝ≥0∞) / Fintype.card F * ∑ u, worthOf g (named I) P (z.1.bump I (D u), z.2) := by
  have hF : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have mul {β : Type} (p : PMF β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) : avg p (fun b => c * f b) = c * avg p f := by
    unfold avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun b => by ring
  induction P with
  | ret y =>
    intro z hz hl _
    simp only [worthOf, Tool.Hyb.val_ret, won, named]
    by_cases e : y.1 = I
    · simp only [e, true_and, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [ENNReal.div_mul_cancel hF (ENNReal.natCast_ne_top _), Finset.sum_boole]
      exact_mod_cast end_count hB D bad R hR hz hl y.2
    · simp [e]
  | draw p k ih =>
    intro z hz hl hs
    simp only [worthOf, Tool.Hyb.val_draw]
    rw [← avg_finset_sum, ← avg_finset_sum, ← mul]
    exact avg_mono_supp p fun b _ => ih b z hz hl hs
  | ask x k ih =>
    intro z hz hl hs
    simp only [worthOf, Tool.Hyb.val_ask]
    by_cases safe : SafeMove I z.1 x
    · simp only [fun u => moveBump_batch G g I z.1 z.2 x hB (hD u) hz hl safe, Tool.Hyb.avg_map]
      rw [← avg_finset_sum, ← avg_finset_sum, ← mul]
      refine avg_mono_supp _ fun r hr => ih r.1 r.2 (sane_step hG hz hr).1 ?_ fun u => ?_
      · obtain ⟨m, hm⟩ := (grows_move hG (planned G hG) hz (sane_step hG hz hr).2).tables
        rw [show r.2.1.tables = _ from hm.symm]
        exact Stop.lookup_isSome_append hl
      · refine (sane_step hG (x := x) (z := (z.1.bump I (D u), z.2)) (r := (r.1, r.2.1.bump I (D u), r.2.2)) (hs u) ?_).1
        rw [moveBump_batch G g I z.1 z.2 x hB (hD u) hz hl safe, PMF.mem_support_map_iff]
        exact ⟨r, hr, rfl⟩
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun u _ => le_antisymm ((avg_mono_supp _ fun r hr => le_of_eq ?_).trans
        (Tool.Hyb.avg_const _ _).le) zero_le)) zero_le
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hl
      have hl' : ((z.1.bump I (D u)).tables.lookup I).isSome := by rw [show (z.1.bump I (D u)).tables.lookup I = some (T + D u) from lookup_bump _ I _ T hT]; rfl
      have st := sane_step hG (z := (z.1.bump I (D u), z.2)) (hs u) hr
      refine dead_zero hG hB bad _ _ st.1 (dead_after (hs u) hl' (fun h => safe ?_) st.2)
      cases x with
      | reply c r p => exact fun a ha e => ⟨(h a ha e).1, hl⟩
      | abort c => exact h
      | _ => trivial
theorem before_draw (P : Prog (Move G) Move.Reply (Named G)) : ∀ z : St (later G g), z.1.Sane Task.plan → z.1.tables.lookup I = none →
    worthOf g (won I bad) P z ≤ (R : ℝ≥0∞) / Fintype.card F * worthOf g (named I) P z := by
  have mul {β : Type} (p : PMF β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) : avg p (fun b => c * f b) = c * avg p f := by
    unfold avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun b => by ring
  induction P with
  | ret y =>
    intro z hz hl
    rw [worthOf, Tool.Hyb.val_ret, won, if_neg]
    · exact zero_le
    rintro ⟨-, a, ha, -⟩
    obtain ⟨j, hj⟩ := honest_nonempty hG hB.1
    obtain ⟨m, -, s, -⟩ := ha j hj
    obtain ⟨c, hc⟩ := List.getElem?_of_mem m
    simpa [hl] using table_of_rid hz hc s
  | draw p k ih =>
    intro z hz hl
    simp only [worthOf, Tool.Hyb.val_draw]
    rw [← mul]
    exact avg_mono_supp p fun b _ => ih b z hz hl
  | ask x k ih =>
    intro z hz hl
    by_cases stay : ∀ r ∈ (step Task.plan (realMode G g) x z).support, r.2.1.tables.lookup I = none
    · simp only [worthOf, Tool.Hyb.val_ask]
      rw [← mul]
      exact avg_mono_supp _ fun r hr => ih r.1 r.2 (sane_step hG hz hr).1 (stay r hr)
    simp only [not_forall] at stay
    obtain ⟨y, hy, ne⟩ := stay
    rcases Stop.moves_tables (sane_step hG hz hy).2 with h | ⟨c, r, p, a, kk, I', T', rfl, hc, hh, hrid, -, htab⟩
    · exact absurd (by rw [show y.2.1.tables = _ from h]; exact hl) ne
    obtain rfl : I' = I := by
      by_contra e
      refine ne ?_
      rw [show y.2.1.tables = _ from htab]
      simp only [List.lookup, beq_false_of_ne fun u : I = I' => e u.symm]
      exact hl
    have h0 : a.transcript.past = [] := by
      by_contra e
      simpa [hl] using table_of_rid hz hc ((sid_cons r e).symm.trans hrid)
    obtain ⟨K, rfl⟩ := first_reply hz hc h0 hh
    have hI : I'.1 = a.transcript.task := sid_task (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hrid
    have hC := seat hz hB hc hI
    have hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none := by
      obtain ⟨-, S, key, K0, hBt⟩ := hB
      have hn : a.transcript.task.receivers = ∅ := by rw [← hI, hBt]; rfl
      intro j hj _
      have hjC : j ∉ G.corrupt := (Finset.mem_sdiff.1 hj).2
      have hmk : ¬ (a.transcript.task matches .keygen _) := by rw [← hI, hBt]; simp
      simp [heard, h0, hjC, hn]
      exact fun h => absurd h hmk
    have hlaw := law_draw_real (g := g) hc h0 hh hrid hl
    have sane (T) : (afterDraw z.1 c a r p I' K T).Sane Task.plan := (sane_step hG (x := .reply c r p) (r := (saidDraw z.1 a r p I' T, afterDraw z.1 c a r p I' K T, z.2)) hz (by
      rw [hlaw, PMF.mem_support_map_iff]; exact ⟨T, by simp [unif], rfl⟩)).1
    have sh (T u) := shift_draw (c := c) (K := K) (hI ▸ hC) hrid hl hkey (hI ▸ hD u) T
    simp only [worthOf, Tool.Hyb.val_ask, hlaw, Tool.Hyb.avg_map]
    rw [avg_unif_shifts _ D, avg_unif_shifts (fun T => Hop.val _ (named I') _ _) D, ← mul]
    refine Tool.Hyb.avg_mono _ fun T => ?_
    simp only [(sh T _).1, (sh T _).2]
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (after_draw hG hB D hD bad R hR _ (afterDraw z.1 c a r p I' K T, z.2) (sane T)
      (by simp [afterDraw, World.flown]) fun u => (sh T u).1 ▸ sane _) _
omit hB hD hR

theorem one_session (hB : I.1.Batch) (few : Few I.1) (P : Prog (Move G) Move.Reply (Named G)) : let z : St (later G g) := (.empty, GameState.init.2, false)
    worthOf g (won I (BadOf I.1)) P z ≤ .ofReal sourceChance * worthOf g (named I) P z := by
  intro z
  set m := worthOf g (named I) P z with hm
  have sane : z.1.Sane Task.plan := (keeps G Task.plan hG (planned G hG)).1
  have top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((worth_mono (f' := fun _ _ => 1) (fun y z => by
    unfold named; split_ifs <;> simp) P z).trans (worth_const 1 P z).le)
  by_cases zero : m = 0
  · refine le_trans (le_trans (worth_mono (f' := named I) (fun y z => ?_) P z) zero.le) zero_le
    unfold won named
    by_cases e : y.1 = I
    · rw [if_pos e]; split_ifs <;> simp
    · simp [e]
  refine (ENNReal.div_le_iff zero top).1 (rare (ν := fun bad => worthOf g (won I bad) P z / m) hG hB few ⟨fun s bad part h => ?_, fun F _ _ D bad R hD hR => ?_⟩)
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    unfold worthOf Hop.val
    rw [← avg_finset_sum]
    refine Tool.Hyb.avg_mono _ fun r => ?_
    unfold won
    split_ifs with h1
    · obtain ⟨e, a, ha, hb⟩ := h1
      obtain ⟨n, hn, h0⟩ := h _ hb
      refine le_trans ?_ (Finset.single_le_sum (f := fun n => if r.1.1 = I ∧ Waits (part n) I r.1.2 r.2.1 then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hn)
      exact (if_pos ⟨e, a, ha, h0⟩).ge
    · exact zero_le
  · exact (ENNReal.div_le_iff zero top).2 (before_draw hG hB D hD bad R hR P z sane rfl)

theorem all_sessions (P : Prog (Move G) Move.Reply (Named G)) :
    worthOf g (fun y z => if Doomed y.1 y.2 z.1 then 1 else 0) P (.empty, GameState.init.2, false) ≤ .ofReal sourceChance := by
  have swap (f : SessionId G → Named G → St (later G g) → ℝ≥0∞) (z) : worthOf g (fun y z => ∑' I, f I y z) P z = ∑' I, worthOf g (f I) P z := by
    unfold worthOf Hop.val avg
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun r => ENNReal.tsum_mul_left.symm
  let f (I : SessionId G) (y : Named G) (z : St (later G g)) : ℝ≥0∞ := if I.1.Batch ∧ Few I.1 then won I (BadOf I.1) y z else 0
  calc _ ≤ worthOf g (fun y z => ∑' I, f I y z) P _ := worth_mono (fun y z => ?_) P _
    _ ≤ ∑' I, .ofReal sourceChance * worthOf g (named I) P (.empty, GameState.init.2, false) := (swap f _).trans_le (ENNReal.tsum_le_tsum fun I => ?_)
    _ ≤ .ofReal sourceChance := ?_
  · split_ifs with h
    · refine le_trans ?_ (ENNReal.le_tsum y.1)
      simp only [f, won]
      rw [if_pos ⟨h.1, h.2.1⟩, if_pos ⟨trivial, h.2.2⟩]
    · exact zero_le
  · by_cases h : I.1.Batch ∧ Few I.1
    · simp only [f, if_pos h]; exact one_session hG h.1 h.2 P
    · simp only [f, if_neg h]; exact (worth_const 0 P _).le.trans zero_le
  · rw [ENNReal.tsum_mul_left, ← swap]
    refine (mul_le_mul_right ((worth_mono (f' := fun _ _ => 1) (fun y z => le_of_eq ?_) P _).trans (worth_const 1 P _).le) _).trans_eq (mul_one _)
    simp only [named]
    rw [tsum_eq_single y.1 fun I e => if_neg e.symm, if_pos rfl]

omit hG in
theorem blinds : Blinds := fun G A hG => by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have pos : 0 ≤ sourceChance := by unfold sourceChance; positivity
  rw [wideGame, chance_on, ← ENNReal.toReal_ofReal pos]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((lazy_le Box.Ora.law _ (pure false) (pure false) 0 (.ofReal sourceChance) fun g => ?_).trans (le_of_eq ?_))
  · rw [zero_mul, zero_add]
    refine le_trans ?_ le_add_self
    refine le_trans (le_of_eq ?_) (all_sessions (g := g) hG (A ()))
    rw [show ∀ (H : (x : Move G) → GameState G → Box.X (x.Reply × GameState G)) (L : Named G → GameState G → Box.X Bool),
      play (pure ((), (GameState.init : GameState G))) H L A = (A ()).serve H GameState.init >>= fun r => L r.1 r.2 from fun _ _ => rfl]
    refine (fixed_run g _ (fun (y : Named G) (z : GameState G) => pure (decide (Doomed y.1 y.2 z.1))) (A ()) GameState.init).trans ?_
    refine (val_embed _ _ _ _ (fun z => (z.1, z.2, false)) (fun x z => ?_) (fun a z => ?_) (A ()) GameState.init).symm
    · simp only [step, Sessions.core, host, fixed_map, StateT.run]
      rw [(fixHom_carries g).answer Task.plan x z.1]
      simp only [fixHom, PMF.map_comp]
      rfl
    · refine Eq.trans ?_ (PMF.pure_apply (decide (Doomed a.1 a.2 z.1)) true).symm
      by_cases h : Doomed a.1 a.2 z.1 <;> simp [h]
  · rw [show lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun]
    simp
end MoulinMajority.Sealed.Blind
