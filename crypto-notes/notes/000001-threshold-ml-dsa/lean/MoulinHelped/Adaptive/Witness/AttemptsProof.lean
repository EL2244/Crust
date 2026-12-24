import MoulinHelped.Adaptive.Witness.Attempts
import MoulinHelped.Adaptive.Witness.Carry
import MoulinHelped.Adaptive.Witness.RoundStart
import MoulinHelped.Adaptive.Witness.RoundWalk
import MoulinHelped.Witness.Fast.Ver
/-! # A path past the cap on attempts -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X Finds)
open MoulinHelped.Correct (Tables)
namespace Attempts
variable {G : Setup} {g : Tables}
theorem key_verdict {z : Stand G} {no i key v s} (hy : z.s.stored[no]? = some (i, key, v)) (hi : i ∉ z.fallen)
    (hs : Finds (g (Ora.a key.rho)) key.t s) (onMu : Bool) : fixed g (stock true onMu (.key no s) z) = .pure (decide z.Capped) := by
  have e : z.Counts (.key no s) ↔ z.Capped := ⟨fun c => c.1, fun c => ⟨c, fun y u => Option.some.inj (hy.symm.trans u) ▸ hi⟩⟩
  by_cases c : z.Capped
  · simp only [stock, Stand.wins, if_pos (e.2 c), adversaryWins, hy, Option.elim_some, Up.fixed_map, Up.fixed_call, PMF.pure_map, Win.Stock,
      decide_eq_true hs, decide_true, Bool.and_self, decide_eq_true c]
  · simp only [stock, Stand.wins, if_neg (mt e.1 c), Up.fixed_map, Up.fixed_pure, PMF.pure_map, Bool.false_and, decide_eq_false c]
/-- Either opening passes at a ready batch, and it changes neither the falls, the runs before the commit point nor the stored shares. -/
theorem opens {z : Stand G} {c ts msg} {a : OnlineRun G} {p} (h₁ : z.s.runs[c]? = some a) (h₂ : a.result = some (some p))
    (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none) (four : Bool) (h₃ : four → a.party ∈ a.transcript.task.signers) :
    ∃ s l, Path g z [opening four c ts msg] { z with s := s, opened := z.opened ++ [(a.party, a.transcript.task, ts.length)], links := l } ∧
      s.stored = z.s.stored ∧ s.runs.length = z.s.runs.length + 1 ∧
      s.runs[c]? = some { a with result := some (some { p with image := fun τ => if τ ∈ ts then none else p.image τ }) } := by
  let _ := Bad.of z.fallen
  have lt := (List.getElem?_eq_some_iff.1 h₁).1
  let runs (b : Bool) : State G := { z.s with
    runs := z.s.runs.set c { a with result := some (some { p with image := fun τ => if τ ∈ ts then none else p.image τ }) } ++
      [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := b } :: a.transcript.past⟩, a.own, [], none, none⟩] }
  have at' (b) : (runs b).runs[z.s.runs.length]? =
      some ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := b } :: a.transcript.past⟩, a.own, [], none, none⟩ := by simp [runs]
  have old (b) (x) : ((runs b).runs.set z.s.runs.length x)[c]? =
      some { a with result := some (some { p with image := fun τ => if τ ∈ ts then none else p.image τ }) } := by
    rw [List.getElem?_set_ne lt.ne', List.getElem?_append_left (by simpa using lt), List.getElem?_set_self lt]
  cases four
  · obtain ⟨f, k, e⟩ : ∃ f, ∃ k : Bytes → _, ((fun _ => none) <$> signing a.transcript.task a.party p ts msg : PostCommit G (Option ReadyBatch)) =
      .ask (.spend p.key p.A msg) fun mu => .send f (k mu) := ⟨_, _, rfl⟩
    have m : ∃ r s, fixed g (State.settle realHooks z.s.runs.length (.ask (.spend p.key p.A msg) fun mu => .send f (k mu)) (runs false)) = .pure (r, s) ∧
        s.stored = z.s.stored ∧ s.runs.length = z.s.runs.length + 1 ∧
        s.runs[c]? = some { a with result := some (some { p with image := fun τ => if τ ∈ ts then none else p.image τ }) } := by
      rw [State.settle, at', Option.elim_some]
      simp only [realHooks, id]
      rw [Up.fixed_bind, serve_spend, PMF.pure_bind]
      simp only [State.settle, at', Option.elim_some, pure_bind]
      exact ⟨_, _, Up.fixed_pure .., rfl, by simp [runs], old false _⟩
    obtain ⟨r, s, m, u⟩ := m
    refine ⟨s, z.links, (?_ : Path g z [.move (.online (.sign c ts msg))] _), u⟩
    refine .cons _ _ r _ _ _ ?_ (.nil _)
    simp only [Stand.answer, Stand.move, State.open, h₁, h₂]
    rw [if_pos ok, e, Functor.map_map, Up.fixed_map, show fixed g (State.settle _ _ _ _) = _ from m, PMF.pure_map]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  · let d : Transcript G := ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩
    have m := send_mem (g := g) (s := { runs true with sessions := (p.key.keyNo, d, msg, muAt g p msg) :: z.s.sessions }) (at' true)
      (sentW p.A ts (p.on ts)) (fun r _ => shortGv a.transcript.task a.party p ts (muAt g p msg) r.sum) 0 (l := z.links)
      (π := (z.links.lookup d).getD 0) (by show z.links.lookup d = none ∨ z.links.lookup d = _; cases z.links.lookup d <;> simp) trivial rfl
    have q := settle_ask (g := g) (at' true) 0 z.links (k := fun mu => .send (sentW p.A ts (p.on ts))
      fun r _ => shortGv a.transcript.task a.party p ts mu r.sum) (serve_spend (runs true) _ p msg)
    rw [← short_eq] at q
    exact ⟨_, _, path_open h₁ h₂ ⟨ok.1, ok.2.1, ok.2.2, h₃ rfl⟩ ((congrArg PMF.support q).ge m), rfl, by simp [spoke, runs], old true _⟩
abbrev tight : Setup := ⟨3, 64, 64, 64, 64, 1, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem tight_members : tight.members 0 = univ := by decide
theorem tight_ok : (tight.static ∅).Ok := by
  refine ⟨fun j => ⟨Nat.succ_pos _, by have : j.val < 3 := j.2; show j.val + 1 ≤ 128; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, by simp, ?_⟩⟩
  by_cases h : ρ = 0
  · subst h; exact .inr ⟨by decide, by decide, rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
theorem tight_alone (S key ρ) : ¬ (Task.reshare S key ρ : Task tight).Ok := fun h => by
  obtain ⟨i, hi⟩ := h.2.1
  obtain ⟨j, hj⟩ := h.2.2.2.2.2
  exact h.2.2.2.1 ((mem_filter.1 hj).2.symm.trans (mem_filter.1 (h.1 hi)).2)
theorem capped_iff {z : Stand tight} (h : z.w.runs.length ≤ 64) (D) : CappedAt z D ↔ @counted tight (Bad.of D) z.opened ≤ 1 :=
  ⟨fun c => c.2, fun c => ⟨fun t => (List.countP_le_length.trans h).trans (by cases t <;> exact le_rfl), c⟩⟩
open MoulinHelped.Witness MoulinHelped.Witness.More in
attribute [local irreducible] MoulinHelped.batchProgram Block.nonce in
/-- Under these signs the first two attempts of a batch are live. -/
theorem told_two {r : Row} {y : Vals} {live : ℕ → ℕ} {v : MoulinHelped.Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = zeroSign n) {out : MoulinHelped.Outputs MoulinHelped.Affine}
    (h : ∀ last, (MoulinHelped.batchProgram r (MoulinHelped.cell true) (MoulinHelped.signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    ∀ τ ∈ [0, 1], (out.revealed τ).isSome := by
  obtain ⟨ys, P, hP, hl'⟩ := h _ (MoulinHelped.Prog.semBatch_of MoulinHelped.Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, MoulinHelped.progSignAt y v n = if zeroBit n then 1 else -1 := fun n hn => progSign_zero (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, -⟩ := hl' fun n hn => by rw [hE n hn]; split <;> simp
  have hg : MoulinHelped.gateVal 4 (MoulinHelped.progSignAt y v) 2 = 0 := by
    unfold MoulinHelped.gateVal MoulinHelped.numAt MoulinHelped.bitAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [isOne_zero hE (by omega), zeroBit, if_neg (by omega)]
    simp [coinBit, show ¬ (61952 * 4 + 764 + (676 + l) - 247808 < 552) by omega]
  have good : MoulinHelped.goodOf ys 2 = 1 := by rw [(hcond.1 hP).2 2 (by norm_num), hg, if_pos (by norm_num)]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨(zero_out hl hy h).1, (htold 1).2 ⟨by norm_num, by simp [MoulinHelped.selOf, good]⟩⟩
open MoulinHelped.Fast.Witness MoulinHelped.Witness MoulinHelped.Witness.More in
attribute [local irreducible] MoulinHelped.batchProgram in
theorem ready : ∃ (xs : _) (w : MoulinHelped.World (tight.static ∅)) (s : MoulinHelped.State (tight.static ∅)) (key : MoulinHelped.KeyInfo) (p : MoulinHelped.ReadyBatch) (v : Vals),
    PathN Chain.table Play.init xs (w, (s, false)) ∧ w.runs.length ≤ 64 ∧ key.t = 0 ∧ (∀ τ ∈ [0, 1], p.image τ ≠ none) ∧ ((2 : Party tight), key, v) ∈ s.stored ∧
      ∀ j : Party tight, ∃ (c : ℕ) (a : MoulinHelped.OnlineRun (tight.static ∅)), s.runs[c]? = some a ∧ a.party = j ∧
        a.transcript.task = .batch univ key ⟨4, 0, 0, {2, 3}⟩ ∧ a.result = some (some p) := by
  have hG := tight_ok
  have all : (tight.static ∅).members 0 = univ := tight_members
  have hon_all {t : MoulinHelped.Task (tight.static ∅)} (h : t.parties = (tight.static ∅).members 0) (j) : j ∈ hon t := mem_sdiff.2 ⟨by rw [h, all]; exact mem_univ _, notMem_empty _⟩
  have hmk : (MoulinHelped.Task.keygen 0 : MoulinHelped.Task (tight.static ∅)).Ok := ⟨subset_rfl, ⟨0, by decide⟩, show 3 ≤ #((tight.static ∅).members 0) by decide, trivial⟩
  have hc3 : #(hon (MoulinHelped.Task.keygen 0 : MoulinHelped.Task (tight.static ∅))) ≤ 3 := (card_le_univ _).trans (Fintype.card_fin 3).le
  obtain ⟨δ₀, hδ₀⟩ := exists_dith
  obtain ⟨T₀, hT₀⟩ := More.key_table hG (MoulinHelped.Task.keygen 0) hmk rfl δ₀
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (MoulinHelped.Task.keygen 0) rfl hmk ⟨0, hon_all rfl _⟩ (hc3.trans (by decide)) (by decide) hδ₀ hT₀
  obtain ⟨hst, ⟨u, hu⟩, hpass, -, hhome⟩ := start_of_keyed _ Chain.table 0 _ T₀ δ₀ n key w s xs ⟨4, 0, 0, {2, 3}⟩ hG rfl (by decide)
    ((Nat.mul_le_mul_left 2 hc3).trans (by decide)) hp hk
  let t : MoulinHelped.Task (tight.static ∅) := .batch ((tight.static ∅).members 0) key ⟨4, 0, 0, {2, 3}⟩
  have ht : t.Ok := ⟨by show _ ⊆ (tight.static ∅).members key.committee; rw [hhome]; exact subset_rfl, ⟨0, by show _ ∈ (tight.static ∅).members 0; decide⟩,
    ⟨by rw [hhome]; decide, by rw [hhome]; rfl, by decide⟩, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  have hδ : ∀ row : Row, (fun _ => 0 : Row → ℕ → Pair) row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, MoulinHelped.Witness.nth_zero'⟩
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, -, hT, hT0⟩ := exists_plainC MoulinHelped.shifts hG t ht rfl (MoulinHelped.planned _ hG _ ht rfl) (fun _ => 0) fun n => if n < t.plan.signs then zeroSign n else 0
  have htot : ∀ n < t.plan.signs, MoulinHelped.Find.totals t (own' t T fun _ => 0) false n = zeroSign n := fun n hn => by rw [hT0 n (by omega), if_pos hn]
  have hb : ¬ MoulinHelped.Find.Bad t (MoulinHelped.Find.totals t (own' t T fun _ => 0)) :=
    not_bad_of _ ht _ (fun n hn => by rw [htot n hn]; exact zeroSign_ne n) fun c hc => by rw [hT0 _ (by omega), if_neg (by omega)]
  obtain ⟨N, κ, hN, -, hcalm, hd, -⟩ := batch_earlyC hG t ht (by show 0 < 4; omega) rfl T (fun _ => 0) _ hT (batchRepliesC_audit t w.runs.length rfl) hb rfl
  obtain ⟨w', s', Dr, no, o, c, p, ⟨ys, hpN⟩, hDt, -, -, -, -, ⟨-, -, -, pim⟩, hall⟩ := ready_placed Chain.table (t := t) rfl ⟨0, hon_all rfl _⟩ hG ht rfl hst
    (by rw [hhome]; exact hu) hpass hδ hT hN rfl hcalm hd
  obtain ⟨r₂, out, -, hκ, hsq, -, -, hsem⟩ := pass_sem MoulinHelped.planned hG ht rfl (agree_ownOf t T (dithOf _ fun _ => 0))
    (replies_true t _ _ (N := N) fun _ => batchRepliesC_audit _ _ rfl) (hd 0 (mem_sdiff.1 (hon_all rfl _)).1)
  have told := told_two (r := t.row) (fun i => MoulinHelped.live_lt t r₂ (by show 0 < 4; omega) i rfl) (fun n hn => ⟨(hsq n hn).1, htot n hn⟩) hsem
  have hPall := PathN.append _ hp hpN.1
  obtain ⟨v, hv⟩ := hst.stored 2 (hon_all rfl _)
  choose _ _ _ i a h₁ h₂ h₃ _ h₄ using fun j => hall j (hon_all rfl _)
  refine ⟨_, w', s', key, p, v, hPall, (More.sane_reached hG ⟨_, hPall.1⟩).count.1, hk.zero, fun τ m e => ?_, recs_path' hpN.1.1 _ hv,
    fun j => ⟨i j, a j, h₁ j, h₂ j, by rw [h₃, hDt]; exact congrArg (MoulinHelped.Task.batch · key _) all, h₄ j⟩⟩
  have := told τ m
  simp only [pim, hκ, MoulinHelped.Plan.ended, Option.map_eq_none_iff] at e
  rw [e] at this; cases this
end Attempts
open Attempts in
theorem attempts_at_the_end : AttemptsAtTheEnd := by
  obtain ⟨xs, w, s, key, p, v, hp, few, zero, fresh, kept, each⟩ := ready
  obtain ⟨ys, z, -, p₀, f₀, st, -, -, -, o₀⟩ := path_of_still tight_alone (calm_start []) rfl (g := Chain.table) (fun x m c ts msg v e => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> cases e
    exact (hp.2 _ m' _ _ _).2 _ rfl) (still_of_path (G := tight) (C := ∅) hp.1)
  replace o₀ : z.opened = [] := o₀ fun x m c ts msg e => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> cases e
    exact (hp.2 _ m' _ _ _).1 rfl
  replace f₀ : z.falls = [] := f₀
  have e₀ : z.fallen = ∅ := by rw [Stand.fallen, f₀]; rfl
  have len : z.w.runs.length ≤ 64 := by rw [show z.w = w.up from congrArg (·.1) st, up_prepRuns, List.length_map]; exact few
  let t : Task tight := .batch univ key.up ⟨4, 0, 0, {2, 3}⟩
  have run (j : Party tight) : ∃ (c : ℕ) (a : OnlineRun tight), z.s.runs[c]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.result = some (some p.up) := by
    obtain ⟨c, a, h₁, h₂, h₃, h₄⟩ := each j
    exact ⟨c, upOnline a, by rw [show z.s.runs = s.up.runs from congrArg (·.2.runs) st, up_runs, List.getElem?_map, h₁]; rfl, h₂, congrArg MoulinHelped.Task.up h₃,
      by simp only [upOnline, MoulinHelped.Run.up, h₄]; rfl⟩
  obtain ⟨c, a, r₁, r₂, r₃, r₄⟩ := run 1
  obtain ⟨c', a', r₁', r₂', r₃', r₄'⟩ := run 2
  obtain ⟨c'', a'', r₁'', r₂'', r₃'', r₄''⟩ := run 0
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (show ((2 : Party tight), key.up, v) ∈ z.s.stored from
    (show z.s.stored = s.up.stored from congrArg (·.2.stored) st) ▸ List.mem_map.2 ⟨_, kept, rfl⟩)
  have finds : Finds (Chain.table (Ora.a key.up.rho)) key.up.t 0 := ⟨⟨Finset.sup_le fun _ _ => by simp, Finset.sup_le fun _ _ => by simp⟩, by
    rw [show key.up.t = 0 from zero]
    funext k
    simp [Common.image, modq, Mat.app, ringMul]⟩
  have gives (y : Stand tight) (b : Bool) (hw : y.w.runs.length = z.w.runs.length) (hs : y.s.stored = z.s.stored) (hf : 2 ∉ y.fallen)
      (hb : (∀ D ⊆ y.fallen, @counted tight (Bad.of D) y.opened ≤ 1) ↔ b) (onMu) : fixed Chain.table (stock true onMu (.key no 0) y) = .pure b := by
    rw [key_verdict (hs ▸ hno) hf finds]
    exact congrArg PMF.pure (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ((capped_iff_at.trans (by simp only [capped_iff (z := y) (hw ▸ len)])).trans hb)))
  have sg : t.signers = {1, 2} := by simp only [t, Task.signers]; decide
  have lead (F : Finset (Party tight)) (j : Party tight) : @Task.IsSpender (Bad.of F) tight t j ↔ ({1, 2} \ F).min = some j := by
    simp only [Task.IsSpender, corrupt_at, sg]
  have y₀ (j) : @Task.IsSpender (Bad.of (G := tight) ∅) tight t j ↔ j = 1 := (lead _ _).trans ⟨fun e => (Option.some.inj e).symm, by rintro rfl; rfl⟩
  have y₁ (j) : @Task.IsSpender (Bad.of (G := tight) {1}) tight t j ↔ j = 2 := (lead _ _).trans ⟨fun e => (Option.some.inj e).symm, by rintro rfl; rfl⟩
  have sub (P : Finset (Party tight) → Prop) : ((∀ D ⊆ ∅, P D) ↔ P ∅) ∧ ((∀ D ⊆ insert 1 ∅, P D) ↔ P ∅ ∧ P {1}) := by simp [subset_singleton_iff]
  have may {y : Stand tight} (h : y.falls = []) : Path Chain.table y [.fall 1] (y.without 1) := by
    have e : y.fallen = ∅ := by rw [Stand.fallen, h]; rfl
    exact Path.fall ⟨by simp [e], fun ρ => (card_le_card inter_subset_right).trans (by rw [e]; simp)⟩
  have sign {x : OnlineRun tight} (h : x.transcript.task = t) {j} (e : x.party = j) (u : j = 1 ∨ j = 2 := by decide) {p : Prop} (_ : p) :
      x.party ∈ x.transcript.task.signers := by rw [h, sg, e]; simpa using u
  have both : [0, 1] ≠ [] ∧ [0, 1].Pairwise (· < ·) ∧ ∀ τ ∈ [0, 1], p.up.image τ ≠ none := ⟨nofun, by simp, fresh⟩
  have fal (s' op l) : Stand.fallen { z with s := s', opened := op, links := l } = ∅ := e₀
  refine ⟨tight, Chain.table, _, z, t, 1, 2, 0, c, c', c'', 0, 1, no, [], 0, (tie_ok (G := tight) (C := ∅)).2 tight_ok, p₀, f₀, o₀, by rw [sg]; rfl, by rw [sg]; rfl,
    by rw [sg]; exact mem_sdiff.2 ⟨mem_univ _, by decide⟩, rfl, ⟨a, r₁, r₂, r₃⟩, ⟨a', r₁', r₂', r₃'⟩, ⟨a'', r₁'', r₂'', r₃''⟩, ⟨_, hno, show (2 : Party tight) ≠ 1 by decide⟩,
    gives z true rfl rfl (by simp [e₀]) (by simp [counted, o₀]), fun y hy => ?_, ?_, fun four => ⟨fun four' => ?_, ?_, ?_⟩⟩
  · obtain _ | ⟨_, _, r, y, _, _, m, _ | _⟩ := hy
    replace m : (r, y) ∈ (fixed Chain.table (z.answer (.move (.online (.fastSign c'' [0] [] 0))))).support := m
    simp only [Stand.answer, Stand.move, State.openFour, r₁'', r₄''] at m
    rw [if_neg fun u => absurd (show (0 : Party tight) ∈ ({1, 2} : Finset _) by rw [← sg, ← r₂'', ← r₃'']; exact u.2.2.2) (by decide)] at m
    have := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 m)).2
    rw [this, List.append_nil]
  · obtain ⟨s₁, k₁, q₁, e₁, -⟩ := opens (g := Chain.table) (msg := []) r₁'' r₄'' both false nofun
    simp only [o₀, r₂'', r₃'', List.nil_append] at q₁
    refine ⟨_, q₁, rfl, gives _ true rfl e₁ (by simp [fal]) ?_, gives _ true (List.length_map _) e₁ (by simp [fal]) ?_⟩
    · rw [fal, (sub _).1]; simp [counted, y₀]
    · rw [without_fallen, fal, without_opened, (sub _).2]; simp [counted, y₀, y₁]
  · obtain ⟨s₁, k₁, q₁, e₁, n₁, u₁⟩ := opens (g := Chain.table) (ts := [0]) (msg := []) r₁ r₄ ⟨nofun, by simp, by simpa using both.2.2 0 (by simp)⟩ four (sign r₃ r₂)
    obtain ⟨s₂, k₂, q₂, e₂, n₂, -⟩ := opens (g := Chain.table) (z := { z with s := s₁, opened := z.opened ++ [(a.party, a.transcript.task, [0].length)], links := k₁ })
      (ts := [1]) (msg := []) u₁ rfl ⟨nofun, by simp, by simpa using both.2.2 1 (by simp)⟩ four' (sign r₃ r₂)
    simp only [o₀, r₂, r₃, List.nil_append, List.length_singleton, List.cons_append] at q₁ q₂
    refine ⟨_, _, q₁, q₂, rfl, rfl, n₂.trans (congrArg (· + 1) n₁), may f₀, gives _ true rfl e₁ (by simp [fal]) ?_, gives _ false rfl (e₂.trans e₁) (by simp [fal]) ?_,
      gives _ true rfl (e₂.trans e₁) (by simp [fal]) (by simp [counted]), gives _ false (List.length_map _) (e₂.trans e₁) (by simp [fal]) ?_,
      (capped_iff ((List.length_map _).trans_le len) _).2 (by rw [without_opened]; simp [counted, y₁])⟩
    · rw [fal, (sub _).1]; simp [counted, y₀]
    · rw [fal, (sub _).1]; simp [counted, y₀]
    · rw [without_fallen, fal, without_opened, (sub _).2]; simp [counted, y₀]
  · obtain ⟨s₁, k₁, q₁, e₁, -⟩ := opens (g := Chain.table) (msg := []) r₁ r₄ both four (sign r₃ r₂)
    simp only [o₀, r₂, r₃, List.nil_append] at q₁
    exact ⟨_, q₁, rfl, gives _ false rfl e₁ (by simp [fal]) (by rw [fal, (sub _).1]; simp [counted, y₀])⟩
  · obtain ⟨s₁, k₁, q₁, e₁, -⟩ := opens (g := Chain.table) (msg := []) r₁' r₄' both four (sign r₃' r₂')
    simp only [o₀, r₂', r₃', List.nil_append] at q₁
    refine ⟨_, q₁, rfl, may f₀, gives _ true rfl e₁ (by simp [fal]) ?_, gives _ false (List.length_map _) e₁ (by simp [fal]) ?_⟩
    · rw [fal, (sub _).1]; simp [counted, y₀]
    · rw [without_fallen, fal, without_opened, (sub _).2]; simp [counted, y₁]
end MoulinHelped.Adaptive.Witness
