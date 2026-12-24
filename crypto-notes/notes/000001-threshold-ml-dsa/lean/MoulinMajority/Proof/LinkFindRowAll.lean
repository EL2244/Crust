import MoulinMajority.Proof.ByteAudit
import MoulinMajority.Proof.LinkFindPlan
import MoulinMajority.Proof.LinkFindRowFrame
import MoulinMajority.Proof.LinkStepTake
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Row
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Place MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Finding MoulinMajority.ByteBlame.Road
open Moulin.Engine (nth)
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {N : ℕ} {z z' : GameState G} {θ : Finding.Bound G} {E : Party G → ℕ} {nu dr : Bytes}

theorem avg_add' {α : Type} (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem past_congr (b : Batch θ.t) {d d' : Party G → ℕ → Pair} (h : ∀ i ∈ θ.t.rounders \ G.corrupt, ∀ c < θ.t.candidates, d i c = d' i c) :
    θ.Past g nu dr d ↔ θ.Past g nu dr d' := by
  have K : 0 < θ.t.attempts := by obtain ⟨S, key, K, e⟩ := b.form; have := b.1; rw [e] at this ⊢; exact lt_of_lt_of_le (by norm_num) this.2.2.2.1
  have lt (n : ℕ) : ((θ.rows g dr).audited.sort (· ≤ ·)).getD n 0 < θ.t.candidates := by
    rw [List.getD_eq_getElem?_getD]
    rcases e : ((θ.rows g dr).audited.sort (· ≤ ·))[n]? with _ | c
    · exact K.trans_le (Nat.le_add_right ..)
    · exact mem_range.1 ((Byte.audit_count' _ (Nat.le_add_left ..) _).1 ((mem_sort _).1 (List.mem_of_getElem? e)))
  refine exists_congr fun n => and_congr_right fun _ => not_congr (iff_of_eq (congrArg _ ?_))
  refine sum_congr rfl fun m _ => sum_congr rfl fun i hi => ?_
  by_cases c : i ∈ G.corrupt
  · simp only [if_pos c]
  · simp only [if_neg c, h i (mem_sdiff.2 ⟨hi, c⟩) _ (lt _)]
def mix (z : GameState G) (E : Party G → ℕ) (D : Party G → Fin 64 → Pair) (i : Party G) : ℕ → Pair :=
  (z.1.runs[E i]?).elim (nth (D i)) fun a => if 2 ≤ a.transcript.past.length then a.own.2 else nth (D i)
abbrev honest (θ : Finding.Bound G) : PMF (Party G → Fin 64 → Pair) := each G.n fun _ => each 64 fun _ => Finding.dithLaw θ.t.roundingRow
def chance (g : Fixed) (θ : Finding.Bound G) (nu : Bytes) (d : (Party G → Fin 64 → Pair) → Party G → ℕ → Pair) : ℝ≥0∞ :=
  avg (honest θ) fun D => avg (unif Dig) fun dr => flag (θ.Past g nu (List.ofFn dr) (d D))
theorem chance_congr (b : Batch θ.t) {d d'} (h : ∀ D, ∀ i ∈ θ.t.rounders \ G.corrupt, ∀ c < θ.t.candidates, d D i c = d' D i c) :
    chance g θ nu d = chance g θ nu d' := by
  unfold chance; exact congrArg (avg _) (funext fun D => congrArg (avg _) (funext fun _ => congrArg flag (propext (past_congr b (h D)))))
def pend (g : Fixed) (z : GameState G) (ω : Ledger G) : ℝ≥0∞ := ω.due.elim 0 fun y => chance g y.1 y.2.1 (mix z y.2.2)
def Due (z : GameState G) (θ : Finding.Bound G) (E : Party G → ℕ) : Prop := Batch θ.t ∧ ∀ i ∈ θ.t.rounders \ G.corrupt,
  ∃ a ∈ z.1.runs[E i]?, a.party = i ∧ a.transcript.task = θ.t ∧ 1 ≤ a.transcript.past.length
def Listed (z : GameState G) (F : Finding.Firsts G) : Prop := ∀ y ∈ F, y.2.1.1 = y.2.2.task ∧ ∃ a ∈ z.1.runs[y.1]?, a.party = y.2.2.party ∧ a.transcript.task = y.2.2.task
def Fine (τ : Place.Half G × Ledger G) : Prop := Listed τ.1.1.1 τ.1.2.firsts ∧ ∀ y ∈ τ.2.due, Due τ.1.1.1 y.1 y.2.2
def Seats (z z' : GameState G) : Prop := ∀ (e : ℕ) a, z.1.runs[e]? = some a →
  ∃ a', z'.1.runs[e]? = some a' ∧ a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧ a.transcript.past.length ≤ a'.transcript.past.length
theorem But.seats (h : But none z z') : Seats z z' := fun e a m => by
  obtain ⟨a', e1, e2, e3, -⟩ := h e a nofun m; exact ⟨a', e1, e2, by rw [e3], by rw [e3]⟩
theorem Took.seats {e r d w} (h : Took e r d w z z') : Seats z z' := fun e' a m => by
  by_cases c : e' = e
  · subst c; obtain ⟨a', e1, e2, e3, -, e4 | e4⟩ := h.2 a m
    exacts [⟨a', e1, e2, e3, by simp [e4.1]⟩, ⟨a', e1, e2, e3, by rw [e4.1]⟩]
  · obtain ⟨a', e1, e2, e3, -⟩ := h.1 e' a (by simpa using c) m; exact ⟨a', e1, e2, by rw [e3], by rw [e3]⟩
theorem Listed.keep {F} (h : Listed z F) (s : Seats z z') : Listed z' F := fun y m => by
  obtain ⟨u, a, ma, e1, e2⟩ := h y m; obtain ⟨a', m', f1, f2, -⟩ := s _ a ma; exact ⟨u, a', m', f1.trans e1, f2.trans e2⟩
theorem Due.keep (h : Due z θ E) (s : Seats z z') : Due z' θ E := ⟨h.1, fun i m => by
  obtain ⟨a, ma, e1, e2, e3⟩ := h.2 i m; obtain ⟨a', m', f1, f2, f3⟩ := s _ a ma; exact ⟨a', m', f1.trans e1, f2.trans e2, e3.trans f3⟩⟩
theorem mix_but {c D i} (h : But c z z') (d : Due z θ E) (m : i ∈ θ.t.rounders \ G.corrupt) (n : some (E i) ≠ c) : mix z' E D i = mix z E D i := by
  obtain ⟨a, ma, -⟩ := d.2 i m; obtain ⟨a', m', -, e1, e2⟩ := h _ a n ma
  simp only [mix, m', show z.1.runs[E i]? = some a from ma, Option.elim, e1, e2]
theorem pend_but {ω : Ledger G} (h : But none z z') (d : ∀ y ∈ ω.due, Due z y.1 y.2.2) : pend g z' ω = pend g z ω := by
  unfold pend; rcases e : ω.due with _ | y
  · simp only [Option.elim]
  simp only [Option.elim]
  exact chance_congr (d y e).1 fun D i m c _ => by rw [mix_but h (d y e) m nofun]
theorem pend_step {ω : Ledger G} {l : Link G} {r p e a} (d : ∀ y ∈ ω.due, Due z y.1 y.2.2) (ha : z.1.runs[e]? = some a)
    (seat : a.party = l.party) (tt : a.transcript.task = l.task) (len : l.n = a.transcript.past.length + 1) (hear : l.n ≤ 2 → ∃ y, a.heard r p = some (.inr y))
    (seeds : l.n = 2 → l.seeds.length = if a.party ∈ l.task.rounders then l.task.candidates else 0) : ∃ Ψ : List Pair → ℝ≥0∞,
    (∀ v z', Took e r (List.getD v · 0) (∃ y, a.heard r p = some (.inr y)) z z' → pend g z' ω ≤ Ψ v) ∧
    avg (fixed g (if l.n = 2 then l.seeds.mapM fun _ => sample (Place.dithLaw l) else pure [] : Mc _)) Ψ ≤ pend g z ω := by
  unfold pend; rcases hd : ω.due with _ | ⟨θ, nu, E⟩
  · exact ⟨fun _ => 0, fun _ _ _ => le_rfl, (Key.avg_const ..).le⟩
  have D : Due z θ E := d _ hd; simp only [Option.elim]
  by_cases u : ∃ i ∈ θ.t.rounders \ G.corrupt, E i = e ∧ a.transcript.past.length = 1
  swap
  · refine ⟨fun _ => chance g θ nu (mix z E), fun v z' h => (chance_congr D.1 fun D' i m c _ => ?_).le, (Key.avg_const ..).le⟩
    by_cases q : E i = e
    · obtain ⟨b, mb, -, -, n1⟩ := D.2 i m; rw [q] at mb; cases ha.symm.trans mb
      have n2 : 2 ≤ a.transcript.past.length := by have : a.transcript.past.length ≠ 1 := fun w => u ⟨i, m, q, w⟩; omega
      obtain ⟨a', e1, -, -, -, e4 | e4⟩ := h.2 a ha
      · simp only [mix, q, e1, ha, Option.elim, e4.1, e4.2, if_neg (show a.transcript.past.length ≠ 1 by omega), List.length_cons, if_pos n2,
          if_pos (n2.trans (Nat.le_succ _))]
      · simp only [mix, q, e1, ha, Option.elim, e4.1, e4.2]
    · rw [mix_but h.1 D m (by simpa using q)]
  obtain ⟨i, m, rfl, n1⟩ := u
  obtain ⟨b, mb, si, ti, -⟩ := D.2 i m; cases ha.symm.trans mb
  have lt : l.task = θ.t := tt.symm.trans ti
  have n2 : l.n = 2 := by omega
  have sl : l.seeds.length = θ.t.candidates := by rw [seeds n2, si, lt, if_pos (mem_sdiff.1 m).1]
  have K : θ.t.attempts ≤ 32 := by obtain ⟨S, key, K, e⟩ := D.1.form; have := D.1.1; rw [e] at this ⊢; exact this.2.2.2.2.1
  have K' : θ.t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split_ifs <;> omega
  refine ⟨fun v => chance g θ nu fun D' => update (mix z E D') i (v.getD · 0), fun v z' h => (chance_congr D.1 fun D' j mj c _ => ?_).le, ?_⟩
  · by_cases q : j = i
    · subst q
      obtain ⟨a', e1, -, -, e4, -⟩ := h.2 a ha; obtain ⟨e5, e6⟩ := e4 (hear n2.le)
      simp [mix, e1, e5, e6, n1]
    · rw [update_of_ne q, mix_but h.1 D mj fun w => ?_]
      obtain ⟨b, mb, sj, -⟩ := D.2 j mj; rw [Option.some.inj w] at mb; cases ha.symm.trans mb; exact q (sj.symm.trans si)
  rw [if_pos n2]
  refine (Step.avg_mapM g (Place.dithLaw l) l.seeds 64 (by omega) _ (fun v => chance g θ nu fun D' => update (mix z E D') i (nth v))
    fun v w hv => (chance_congr D.1 fun D' j _ c hc => ?_).le).trans (le_of_eq ?_)
  · by_cases q : j = i
    · subst q; simp only [update_self]; exact hv c (sl ▸ hc)
    · simp only [update_of_ne q]
  · unfold chance
    refine Eq.symm ((mean_each_update (fun _ => each 64 fun _ => Finding.dithLaw θ.t.roundingRow) i _).trans ?_)
    rw [show Place.dithLaw l = Finding.dithLaw θ.t.roundingRow by rw [← lt]; rfl]
    refine congrArg (avg _) (funext fun v => congrArg (avg _) (funext fun D' => congrArg (avg _) (funext fun dr => congrArg (fun d => flag (θ.Past g nu _ d)) ?_)))
    funext j
    by_cases q : j = i
    · subst q; simp [mix, ha, n1]
    · simp only [mix, update_of_ne q]
theorem host_le (x : Vault G) (τ : Place.Half G × Ledger G) (h : Fine τ) (F : x.Reply × Place.Half G → ℝ≥0∞) (c : ℝ≥0∞)
    (h0 : ∀ y σ', σ'.2.misstep → F (y, σ') = 0) (hF : ∀ y σ', Fine (σ', τ.2) → F (y, σ') ≤ c + pend g σ'.1.1 τ.2) :
    avg (fixed g (hostH k x τ.1)) F ≤ c + pend g τ.1.1.1 τ.2 := by
  obtain ⟨⟨⟨z, s, T⟩, μ⟩, ω⟩ := τ
  rw [hostH, fixed_map, Key.avg_map]
  show rr k g x (x.answer true) (z, s, T) _ ≤ _
  by_cases st : μ.Steps z x
  swap; · exact ((avg_mono _ fun r => (h0 _ _ (by simp [Watch.note, st])).le).trans_eq (Key.avg_const ..)).trans zero_le
  by_cases u : ∃ l r p e, x = .step l r p ∧ l.runBelow = .inl e
  · obtain ⟨l, r, p, e, rfl, he⟩ := u
    simp only [Watch.Steps, he, Sum.elim_inl] at st
    obtain ⟨a, ha, -, seat, tt, -, len, hear, -, -, seeds, -⟩ := st
    obtain ⟨Ψ, p1, p2⟩ := pend_step (g := g) h.2 ha seat tt len hear seeds
    refine (rr_step he ha s T _ (fun v => c + Ψ v) fun v y z' s' T' t => (hF y ((z', s', T'), μ.note z s (.step l r p) y) ⟨?_, fun y m => (h.2 y m).keep t.seats⟩).trans
      (add_le_add le_rfl (p1 v z' t))).trans (by rw [avg_add', Key.avg_const]; exact add_le_add le_rfl p2)
    intro y' m
    simp only [Watch.note, he, Sum.elim_inl] at m
    split_ifs at m
    · rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨a', m', f1, f2, -⟩ := t.seats _ a ha; exact ⟨rfl, a', m', f1.trans seat, f2.trans tt⟩
      · exact h.1.keep t.seats y' m
    all_goals exact h.1.keep t.seats y' m
  · refine ends_quiet (fun l r p e w he => u ⟨l, r, p, e, w, he⟩) s T _ _ fun y z' s' T' t => (hF y ((z', s', T'), μ.note z s x y) ⟨?_, fun y m => (h.2 y m).keep t.seats⟩).trans_eq
      (congrArg (c + ·) (pend_but t h.2))
    have : (μ.note z s x y).firsts = μ.firsts := by
      cases x with
      | step l r p =>
        rcases he : l.runBelow with e | e
        exacts [(u ⟨l, r, p, e, rfl, he⟩).elim, by simp [Watch.note, he]]
      | sec w _ => cases w <;> rfl
      | _ => rfl
    rw [this]; exact h.1.keep t.seats
theorem dead {α : Type} (p : Marked G α) : ∀ τ : Place.Half G × Ledger G, τ.1.2.misstep →
    Hop.val (onHalf k g N) (fun _ τ => flag (τ.2.row ∧ ¬ τ.1.2.misstep)) p τ = 0 := by
  induction p with
  | ret a => exact fun τ b => (val_ret ..).trans (if_neg fun u => u.2 b)
  | draw q f ih => exact fun τ b => by rw [val_draw, funext fun c => ih c τ b]; exact Key.avg_const ..
  | ask x f ih =>
    intro τ b; rw [val_ask]
    refine le_antisymm ((avg_le_avg fun r m => (ih r.1 r.2 ?_).le).trans (Key.avg_const ..).le) zero_le
    rcases x with x | x
    · simp only [onHalf, kept, hostH, fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := m; simp [Watch.note, b]
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact b
theorem low_pick (n0 : 0 < N) (q : Dig ⊕ ℕ → Prop) : Finding.Low N (pick fun e => Finding.Low N e ∧ q e) := by
  unfold pick; split_ifs with h
  exacts [h.choose_spec.1, fun c e => by cases e; exact n0]
def noted (g : Fixed) (N : ℕ) (τ : Place.Half G × Ledger G) (x : Mark G) (y : x.Reply) : Ledger G :=
  τ.2.note g N τ.1.1.1 τ.1.2.firsts (seen g τ.1.1.2.1) (τ.1.1.2.1.disclosed.map (·.1)) x y
theorem nu_step (n0 : 0 < N) {τ : Place.Half G × Ledger G} (h : Fine τ) (l hh) : (∀ y, Fine (τ.1, noted g N τ (.nu l hh) y)) ∧
    avg (unif Dig) (fun v => pend g τ.1.1.1 (noted g N τ (.nu l hh) (List.ofFn v))) ≤ worst G g N := by
  let t : Task G := ((τ.2.cur.bind (τ.1.2.firsts.lookup ·)).map (·.1)).elim (.keygen 0) (·.1)
  by_cases ok : ∃ e ∈ τ.2.cur, ∃ J ∈ (τ.2.cur.bind (τ.1.2.firsts.lookup ·)).map (·.1), Poised τ.1.1.1 τ.1.2.firsts e t J ∧ l.sid.length = 64
  swap
  · have e (y) : (noted g N τ (.nu l hh) y).due = none := if_neg ok
    refine ⟨fun y => ⟨h.1, fun _ m => by rw [e] at m; cases m⟩, ?_⟩
    simp only [pend, e, Option.elim, Key.avg_const]; exact zero_le
  obtain ⟨e, he, J, hJ, ⟨b, j1, -, j3, j4⟩, -⟩ := id ok
  have run (i) (m : i ∈ t.rounders \ G.corrupt) :
      ∃ a ∈ τ.1.1.1.1.runs[runOf' τ.1.2.firsts J i]?, a.party = i ∧ a.transcript.task = t ∧ a.transcript.past.length = 1 := by
    obtain ⟨y, my, y1, y2⟩ := j4 i (mem_sdiff.2 ⟨(mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 (mem_sdiff.1 m).1)), (mem_sdiff.1 m).2⟩)
    rcases f : τ.1.2.firsts.find? (fun y => y.2.1 = J ∧ y.2.2.party = i) with _ | y'
    · exact absurd (by simp [y1, y2]) (List.find?_eq_none.1 f y my)
    have m' := List.mem_of_find?_eq_some f; have q := List.find?_some f; simp only [decide_eq_true_eq] at q
    obtain ⟨u, a, ma, e1, e2⟩ := h.1 y' m'; obtain ⟨-, a', ma', -, e3⟩ := j3 y' m' q.1
    cases ma.symm.trans ma'
    rw [runOf', f]
    exact ⟨a, ma, e1.trans q.2, e2.trans (u.symm.trans (q.1 ▸ j1)), e3⟩
  obtain ⟨θ, t1, fit, e⟩ : ∃ θ : Finding.Bound G, θ.t = t ∧ θ.Fit N ∧
      ∀ y, (noted g N τ (.nu l hh) y).due = some (θ, y, runOf' τ.1.2.firsts J) := by
    refine ⟨_, ?_, ?_, fun y => (if_pos ok).trans (congrArg some (Prod.ext rfl (Prod.ext rfl ?_)))⟩
    exacts [rfl, ⟨b, fun _ _ => low_pick n0 _⟩, funext fun j => congrArg (Option.elim · 0 (runOf' τ.1.2.firsts · j)) hJ]
  refine ⟨fun y => ⟨h.1, fun w m => ?_⟩, ?_⟩
  · rw [e] at m; cases m
    exact ⟨fit.1, fun i m => (run i (t1 ▸ m)).imp fun _ u => ⟨u.1, u.2.1, u.2.2.1.trans t1.symm, u.2.2.2.ge⟩⟩
  simp only [pend, e, Option.elim]
  have c (v : Dig) : chance g θ (List.ofFn v) (mix τ.1.1.1 (runOf' τ.1.2.firsts J)) = chance g θ (List.ofFn v) fun D i => nth (D i) :=
    chance_congr fit.1 fun D i m c _ => by
      obtain ⟨a, ma, -, -, e1⟩ := run i (t1 ▸ m)
      simp only [mix, show _ = some a from ma, Option.elim, e1]; rfl
  simp only [c]
  exact le_iSup₂_of_le θ fit le_rfl
theorem dr_step {τ : Place.Half G × Ledger G} (h : Fine τ) :
    avg (unif Dig) (fun v => flag (noted g N τ .dr (List.ofFn v)).row) ≤ flag τ.2.row + pend g τ.1.1.1 τ.2 := by
  have one (y : Bytes) : flag (noted g N τ .dr y).row ≤ flag τ.2.row + τ.2.due.elim 0 fun w =>
      avg (honest w.1) fun D => flag (w.1.Past g w.2.1 y (mix τ.1.1.1 w.2.2 D)) := by
    by_cases u : τ.2.row = true
    · exact le_add_right (by simp [flag, noted, Ledger.note, u])
    by_cases w : (noted g N τ .dr y).row = true
    swap; · rw [flag, if_neg w]; exact zero_le
    rw [flag, if_pos w]
    simp only [noted, Ledger.note, u, Bool.false_or, decide_eq_true_eq] at w
    obtain ⟨w, hy, w1, w2⟩ := w
    rw [show τ.2.due = some w from hy]
    refine le_add_left ((Key.avg_const (honest w.1) 1).ge.trans (avg_mono _ fun D => (if_pos ?_).ge))
    refine (past_congr (h.2 w hy).1 fun i m c _ => ?_).1 w2
    obtain ⟨a, ma, e1⟩ := w1 i m
    simp only [mix, show _ = some a from ma, Option.elim, if_pos e1]
  refine (avg_mono (unif Dig) fun v => one (List.ofFn v)).trans (le_of_eq ?_)
  rw [avg_add', Key.avg_const]; congr 1
  unfold pend; rcases τ.2.due with _ | y
  · simp only [Option.elim, Key.avg_const]
  · simp only [Option.elim]; exact avg_comm ..
theorem bound {α : Type} (n0 : 0 < N) (p : Marked G α) : ∀ n (τ : Place.Half G × Ledger G), Law.Calls isNu p n → Fine τ →
    Hop.val (onHalf k g N) (fun _ τ => flag (τ.2.row ∧ ¬ τ.1.2.misstep)) p τ ≤ flag τ.2.row + n * worst G g N + pend g τ.1.1.1 τ.2 := by
  induction p with
  | ret a =>
    intro n τ _ _; rw [val_ret]
    refine le_add_right (le_add_right ?_); unfold flag; split_ifs with u v
    exacts [le_rfl, (v u.1).elim, zero_le, le_rfl]
  | draw q f ih => intro n τ c h; rw [val_draw]; exact (avg_le_avg fun b m => ih b n τ (c b m) h).trans_eq (Key.avg_const ..)
  | ask x f ih =>
    intro n τ c h; rw [val_ask]
    rcases x with x | _ | ⟨l, hh⟩ | _
    · simp only [onHalf, kept, Key.avg_map]
      exact host_le x τ h _ _ (fun y σ' b => dead _ _ b) fun y σ' s => ih y n (σ', τ.2) (c.2 y) s
    · simp only [onHalf, kept, Mark.law, Key.avg_map, avg_pure]
      refine (ih () n (τ.1, noted g N τ .begin ()) (c.2 ()) ⟨h.1, fun _ m => by cases m⟩).trans (add_le_add le_rfl ?_)
      simp only [pend, noted, Ledger.note, Option.elim]; exact zero_le
    · simp only [onHalf, kept, Mark.law, Key.avg_map]
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := c.1; omega⟩
      obtain ⟨s1, s2⟩ := nu_step (g := g) n0 h l hh
      have (y : Bytes) := ih y n (τ.1, noted g N τ (.nu l hh) y) (c.2 y) (s1 y)
      refine (avg_mono (unif Dig) fun v => this (List.ofFn v)).trans ?_
      rw [avg_add', show (fun v : Dig => flag ((noted g N τ (.nu l hh) (List.ofFn v)).row = true) + n * worst G g N) =
        fun _ => flag τ.2.row + n * worst G g N from rfl, Key.avg_const, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact le_add_right (add_le_add le_rfl s2)
    · simp only [onHalf, kept, Mark.law, Key.avg_map]
      have (y : Bytes) := ih y n (τ.1, noted g N τ .dr y) (c.2 y) ⟨h.1, fun _ m => by cases m⟩
      refine (avg_mono (unif Dig) fun v => this (List.ofFn v)).trans ?_
      rw [show (fun v : Dig => flag ((noted g N τ .dr (List.ofFn v)).row = true) + n * worst G g N + pend g τ.1.1.1 (noted g N τ .dr (List.ofFn v))) =
        fun v => flag ((noted g N τ .dr (List.ofFn v)).row = true) + n * worst G g N from funext fun _ => add_zero _, avg_add', Key.avg_const,
        add_right_comm]
      exact add_le_add (dr_step h) le_rfl
end MoulinMajority.Linking.Row
namespace MoulinMajority.ByteBlame.Finding
open Common MoulinMajority.Linking
theorem rows_rare : Rows := fun G k _ g N α B n n0 c => (Key.avg_mono _ fun x =>
  (Row.bound n0 _ n _ (c _) ⟨fun _ m => (by cases m), fun _ m => by cases m⟩).trans_eq (by simp [flag, Row.pend])).trans_eq (Key.avg_const ..)
end MoulinMajority.ByteBlame.Finding
