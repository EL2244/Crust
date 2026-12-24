import Nunatak.Engine.Proof.Delivers.Take
/-! # The relays

The two runs of a batch before each relay, one relay as a step between them, and the relays up to the first delivery. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

namespace Ex
variable (e : Ex F M)
/-- The run of signer `j` with its exchange, its mark of delivery and its digests. -/
def run (j : Signer) (st : RunState F M) (done : Bool) (g : Option (Fin 6 → B64)) : Run F M :=
  ⟨e.rq.plan.roles (roleOf j), j, e.rq.plan, ![e.rq.n₁, e.rq.n₂] j, some (![e.rq.n₂, e.rq.n₁] j), some e.sd, e.g j, st, done, g⟩
theorem run_request (j : Signer) (st : RunState F M) (done : Bool) (g : Option (Fin 6 → B64)) :
    (e.run j st done g).request = some e.rq := by
  rcases signer_cases j with rfl | rfl <;> rfl
/-- The exchange of signer `j` before relay `k`. -/
def stAt (k : ℕ) (j : Signer) : RunState F M :=
  if j = who k then e.at' j (e.tr o (k + 1)).2 (e.tr o (k + 1)).1 else e.at' j (e.tr o k).2 (e.tr o k).1
/-- The runs before relay `k`. -/
def runs (g : Option (Fin 6 → B64)) (k : ℕ) (j : Signer) : Run F M :=
  e.run j (e.stAt o k j) (decide (j = 0 ∧ k = e.T + 11)) g
/-- Relay `k` is taken. -/
def Taken (k : ℕ) : Prop :=
  Takes o (e.I (who (k + 1))) (e.P (who (k + 1))) (e.at' (who (k + 1)) (e.tr o k).2 (e.tr o k).1) (e.body o k)
/-- The result of relay `k` at its receiver. -/
def result (k : ℕ) := ev o ((e.I (who (k + 1))).take (e.P (who (k + 1))) (e.at' (who (k + 1)) (e.tr o k).2 (e.tr o k).1) (e.body o k))

theorem T_cases : e.T = 31 ∨ e.T = 15 := by
  rw [T, total_cases]; split
  exacts [.inl rfl, .inr rfl]
theorem who_ten : who (e.T + 10) = 1 := by rcases e.T_cases with h | h <;> rw [h, who_eq] <;> rfl
theorem who_eleven : who (e.T + 11) = 0 := by rcases e.T_cases with h | h <;> rw [h, who_eq] <;> rfl
theorem who_twelve : who (e.T + 12) = 1 := by rcases e.T_cases with h | h <;> rw [h, who_eq] <;> rfl
theorem stAt_receiver (k : ℕ) : e.stAt o k (who (k + 1)) = e.at' (who (k + 1)) (e.tr o k).2 (e.tr o k).1 :=
  if_neg (other_ne _)
theorem stAt_sender (k : ℕ) : e.stAt o k (who k) = e.at' (who k) (e.tr o (k + 1)).2 (e.tr o (k + 1)).1 := if_pos rfl
theorem stAt_part (k : ℕ) (j : Signer) : (e.stAt o k j).part = some (e.P j) := by unfold stAt; split <;> rfl
theorem fins_nil {bs : List (Body F)} : bs.filterMap (·.fin) = [] ↔ (cnt bs).f = 0 := List.length_eq_zero_iff.symm
theorem fin_snd {k : ℕ} (hk : k ≤ e.T + 11) : (e.tr o k).2.filterMap (·.fin) = [] ↔ k ≤ e.T + 10 := by
  rw [fins_nil, cnt_tr₂]; exact (e.turn_at hk).2.2.2.2.2.1
theorem fin_last : (e.tr o (e.T + 12)).2.filterMap (·.fin) ≠ [] := by
  rw [Ne, fins_nil, cnt_tr₂, turn]
  have := (e.turn_at (k := e.T + 11) le_rfl).2.2.2.2.2.2.1.2 (by omega)
  simp [Cnt.next, this]
theorem body_ne {k : ℕ} (hk : k ≤ e.T + 11) : e.body o k ≠ ⟨none, [], none, none, none⟩ := by
  intro h
  have := next_ne_empty o (e.I (who k)) (e.P (who k)) (e.at' (who k) (e.tr o k).1 (e.tr o k).2) (by
    have := (e.turn_at hk).1
    rw [← e.cnt_tr₁ o, ← e.cnt_tr₂ o] at this
    exact this)
  rw [← body, h] at this
  simp at this
variable {e o}
theorem result_refused {k : ℕ} (h : ¬ e.Taken o k) :
    e.result o k = (none, ⟨some (e.P (who (k + 1))), (e.tr o k).2, (e.tr o k).1, true⟩) := ev_take_refused o _ _ _ h
theorem result_answer {k : ℕ} (hk : k ≤ e.T + 10) (h : e.Taken o k) : e.result o k =
    (some (some (e.body o (k + 1)), decide (e.stAt o (k + 1) (who (k + 1))).delivered), e.stAt o (k + 1) (who (k + 1))) := by
  rw [stAt_sender]
  exact ev_take_answer o _ _ _ h ((e.fin_snd o (by omega)).2 hk) (e.body_ne o (k := k + 1) (by omega))
theorem result_last (h : e.Taken o (e.T + 11)) : e.result o (e.T + 11) =
    (some (none, decide (e.at' 1 (e.tr o (e.T + 12)).1 (e.tr o (e.T + 12)).2).delivered),
      e.at' 1 (e.tr o (e.T + 12)).1 (e.tr o (e.T + 12)).2) := by
  refine (ev_take_last o _ _ _ h fun e0 => absurd ((e.fin_snd o le_rfl).1 e0) (by omega)).trans ?_
  rw [show who (e.T + 11 + 1) = 1 from e.who_twelve]
  rfl
theorem not_delivered {k : ℕ} (hk : k < e.T + 10) : ¬ (e.stAt o (k + 1) (who (k + 1))).delivered := by
  rw [stAt_sender]
  exact fun h => h.2 ((e.fin_snd o (k := k + 1) (by omega)).2 hk)
theorem delivered_one : (e.stAt o (e.T + 11) 0).delivered := by
  rw [← e.who_eleven, stAt_sender]
  exact ⟨e.fin_last o, fun e0 => absurd ((e.fin_snd o le_rfl).1 e0) (by omega)⟩
theorem delivered_two : (e.at' 1 (e.tr o (e.T + 12)).1 (e.tr o (e.T + 12)).2).delivered :=
  ⟨fun e0 => absurd ((e.fin_snd o le_rfl).1 e0) (by omega), e.fin_last o⟩
theorem stAt_failed (k : ℕ) (j : Signer) : (e.stAt o k j).failed = false := by unfold stAt; split <;> rfl
theorem runs_step (g : Option (Fin 6 → B64)) {k : ℕ} (hk : k ≤ e.T + 10) (h : e.Taken o k) :
    update (e.runs o g k) (who (k + 1)) (Ctx.ran (e.runs o g k (who (k + 1))) (e.result o k)) = e.runs o g (k + 1) := by
  funext j
  by_cases hj : j = who (k + 1)
  · subst hj
    rw [update_self, result_answer hk h]
    refine congrArg (fun b => e.run _ _ b g) (decide_eq_decide.2 ?_)
    simp only [stAt_failed, Bool.false_eq_true, not_false_eq_true, and_true]
    rcases hk.lt_or_eq with hk | rfl
    · exact iff_of_false (not_delivered hk) (by omega)
    · rw [show who (e.T + 10 + 1) = 0 from e.who_eleven]
      exact iff_of_true delivered_one ⟨rfl, rfl⟩
  · rw [update_of_ne hj]
    have hj' : j = who k := by
      rw [who] at hj
      revert hj; generalize who k = i; revert i j; decide
    unfold runs
    rw [show e.stAt o (k + 1) j = e.stAt o k j by rw [stAt, if_neg hj, stAt, if_pos hj']]
    refine congrArg (fun b => e.run _ _ b g) (decide_eq_decide.2 (iff_of_false (by omega) ?_))
    rintro ⟨h0, h1⟩
    rw [h1, e.who_eleven] at hj
    exact hj h0
end Ex

/-- The exchange is that of the engine's runs: its matrix and seeds are the engine's, both signers are honest, and no earlier
run holds its name. -/
structure Fit (G : Ctx F M) (e : Ex F M) (pre : List (Run F M)) : Prop where
  A : e.A = G.a.2
  seed : e.seed = G.seeds e.rq e.sd
  honest : ∀ j, ¬ G.c.At e.rq.plan.roles (roleOf j)
  fresh : ∀ r ∈ pre, r.sid ≠ some e.sd

namespace Ctx
variable [EarlyRule] {G : Ctx F M} (W : World) {e : Ex F M} {pre : List (Run F M)}
omit [EarlyRule] in
theorem inputs_eq (h : Fit G e pre) (j : Signer) (st : RunState F M) (done : Bool) (g : Option (Fin 6 → B64)) :
    Run.inputs F M G.a.2 (e.run j st done g) e.rq e.sd (G.seeds e.rq e.sd) = e.I j := by
  rw [← h.A, ← h.seed]; rfl
omit [EarlyRule] in
theorem find_other (h : Fit G e pre) {R : Signer → Run F M} (hme : ∀ j, (R j).me = j) (hsd : ∀ j, (R j).sid = some e.sd)
    (j : Signer) : ((pair pre R).find? fun r' => r'.me = 1 - (R j).me ∧ r'.sid = some e.sd) = some (R (1 - j)) := by
  refine pair_find _ _ (fun r hr => ?_) ?_ ?_
  · simp [h.fresh r hr]
  · simp [hme, hsd]
  · simp only [hme, other_other, decide_eq_true_eq, not_and]
    exact fun e0 => absurd e0.symm (other_ne j)
omit [EarlyRule] in
theorem trueCoin (h : Fit G e pre) (g : Option (Fin 6 → B64)) (k : ℕ) :
    G.TrueCoin (e.runs o g k (who (k + 1))) e.rq e.sd (e.body o k) := by
  intro x hx
  rw [Option.mem_def, Ex.body, next_coin] at hx
  split at hx
  swap
  · exact absurd hx (by simp)
  obtain rfl := Option.some.inj hx
  rw [← h.seed]
  show _ = shown ((e.seed (pieceOf (1 - (1 - who k))) e.sd).coins (1 - who k)) (five (Inputs.coinsIn (e.stAt o k (who (k + 1)))).length)
  rw [other_other, Ex.stAt_receiver]
  rfl
/-- The answer and the states after relay `k`. -/
def afterRelay (G : Ctx F M) (e : Ex F M) (pre : List (Run F M)) (g : Option (Fin 6 → B64)) (k : ℕ) (z : RState F M)
    (st : Protocol.State M) : Option Bool × RState F M × Protocol.State M :=
  G.afterTake z (pre.length + (who (k + 1)).val) (e.runs o g k (who (k + 1))) e.rq e.sd (e.P (who (k + 1))) (e.body o k)
    (e.result o k) st
theorem on_relay (h : Fit G e pre) {g : Option (Fin 6 → B64)} {k : ℕ} {z : RState F M}
    (hz : z.runs = pair pre (e.runs o g k)) (st : Protocol.State M) :
    On o (fun x => (x.1.map (·.2), x.2) = afterRelay o G e pre g k z st)
      (G.eng W (.inr (.relay (pre.length + (who (k + 1)).val))) (z, st)) := by
  have hf := find_other h (R := e.runs o g k) (fun _ => rfl) (fun _ => rfl) (who (k + 1))
  rw [← hz] at hf
  rw [G.eng_relay W st (r := e.runs o g k (who (k + 1))) (hz ▸ pair_get pre _ _) (e.run_request _ _ _ _) rfl (h.honest _) hf]
  have hb : (e.runs o g k (1 - who (k + 1))).st.mine[(e.runs o g k (who (k + 1))).st.theirs.length]? = some (e.body o k) := by
    rw [show 1 - who (k + 1) = who k from other_other _]
    show (e.stAt o k (who k)).mine[(e.stAt o k (who (k + 1))).theirs.length]? = _
    rw [Ex.stAt_receiver, Ex.stAt_sender]
    simp [Ex.at', Ex.tr_succ]
  rw [hb]
  refine on_ite o (fun _ => ?_) fun e0 => absurd rfl e0
  have := G.on_takeBody W o (z := z) (i := pre.length + (who (k + 1)).val) (r := e.runs o g k (who (k + 1))) (e.body o k) st
    (e.run_request _ _ _ _) rfl (e.stAt_part o k _) (Ex.stAt_failed k _) (decide_eq_false (by
      rintro ⟨h0, h1⟩
      rw [h1, show who (e.T + 11 + 1) = 1 from e.who_twelve] at h0
      exact one_ne_zero h0))
  unfold Ex.runs at this
  rw [inputs_eq h] at this
  unfold afterRelay Ex.result Ex.runs
  rw [← Ex.stAt_receiver]
  exact this

theorem on_relays_succ {Φ : Bool × RState F M × Protocol.State M → Prop} {n i j : ℕ} {other : Bool}
    {u : RState F M × Protocol.State M} {Q : Option Bool × RState F M × Protocol.State M → Prop}
    (h : On o (fun x => Q (x.1.map (·.2), x.2)) (G.eng W (.inr (.relay i)) u))
    (h0 : ∀ u', Q (none, u') → Φ (false, u'))
    (h1 : ∀ (done : Bool) u', Q (some done, u') →
      if done ∧ other then Φ (true, u') else On o Φ ((relays (W := W) n j i done).serve (G.eng W) u')) :
    On o Φ ((relays (W := W) (n + 1) i j other).serve (G.eng W) u) := by
  rw [relays, serve_seq, Net.ask, serve_call]
  refine on_seq o h fun x hx => ?_
  obtain ⟨_ | ⟨out, done⟩, u'⟩ := x
  · exact h0 u' hx
  · have := h1 done u' hx
    dsimp only
    split
    · next hc => rw [if_pos hc] at this; exact this
    · next hc => rw [if_neg hc] at this; exact this

variable {o}
theorem after_refused {g : Option (Fin 6 → B64)} {k : ℕ} {z : RState F M} (st : Protocol.State M) (hn : ¬ e.Taken o k) :
    (afterRelay o G e pre g k z st).1 = none ∧ (afterRelay o G e pre g k z st).2.1.settled = z.settled ∧
      (afterRelay o G e pre g k z st).2.2 = st := by
  have hk := (G.marked_keeps z (pre.length + (who (k + 1)).val) (e.runs o g k (who (k + 1))) e.rq e.sd (e.P (who (k + 1)))
    (e.body o k) (e.result o k)).settled
  unfold afterRelay afterTake
  rw [Ex.result_refused hn] at hk ⊢
  refine ⟨rfl, ?_, rfl⟩
  dsimp only
  split <;> exact hk
theorem after_pass (h : Fit G e pre) {g : Option (Fin 6 → B64)} {k : ℕ} (hk : k < e.T + 10) {z : RState F M}
    (hz : z.runs = pair pre (e.runs o g k)) (st : Protocol.State M) (ht : e.Taken o k) :
    ∃ z', afterRelay o G e pre g k z st = (some false, z', st) ∧ z'.runs = pair pre (e.runs o g (k + 1)) ∧ Keeps z z' ∧
      Quiet z z' := by
  have hd : ¬ (e.result o k).2.delivered := by rw [Ex.result_answer hk.le ht]; exact Ex.not_delivered hk
  refine ⟨G.marked z (pre.length + (who (k + 1)).val) (e.runs o g k (who (k + 1))) e.rq e.sd (e.P (who (k + 1))) (e.body o k)
    (e.result o k), ?_, ?_, G.marked_keeps .., G.marked_quiet _ _ _ _ _ _ _ _ (trueCoin o h g k) (fun x => hd x.1) fun x => hd x.1⟩
  · rw [afterRelay, G.after_go _ _ _ _ _ _ _ _ _ (congrArg Prod.fst (Ex.result_answer hk.le ht)) hd,
      decide_eq_false (Ex.not_delivered hk)]
  · rw [marked_runs, hz, pair_set, Ex.runs_step g hk.le ht]
theorem after_pair {g : Option (Fin 6 → B64)} {k : ℕ} {z : RState F M} (hz : z.runs = pair pre (e.runs o g k))
    (st : Protocol.State M) : (afterRelay o G e pre g k z st).2.1.runs =
      pair pre (update (e.runs o g k) (who (k + 1)) (ran (e.runs o g k (who (k + 1))) (e.result o k))) := by
  rw [afterRelay, after_runs, hz, pair_set]

/-- The relays up to relay `T + 10`: each is refused, which ends them, or taken. -/
theorem on_loop (h : Fit G e pre) {g : Option (Fin 6 → B64)} {st : Protocol.State M}
    {Φ : Bool × RState F M × Protocol.State M → Prop} (m : ℕ) : ∀ (k n : ℕ) (z : RState F M), k + m = e.T + 10 →
    z.runs = pair pre (e.runs o g k) →
    (∀ k' < e.T + 10, ¬ e.Taken o k' → ∀ z' : RState F M, z'.runs = pair pre (update (e.runs o g k') (who (k' + 1))
      (ran (e.runs o g k' (who (k' + 1))) (e.result o k'))) → z'.settled = z.settled → Φ (false, z', st)) →
    (∀ z' : RState F M, z'.runs = pair pre (e.runs o g (e.T + 10)) → Keeps z z' → Quiet z z' →
      On o Φ ((relays (W := W) n (pre.length + (who (e.T + 10 + 1)).val) (pre.length + (who (e.T + 10)).val) false).serve
        (G.eng W) (z', st))) →
    On o Φ ((relays (W := W) (n + m) (pre.length + (who (k + 1)).val) (pre.length + (who k).val) false).serve (G.eng W)
      (z, st)) := by
  induction m with
  | zero =>
    intro k n z hk hz _ go
    obtain rfl : k = e.T + 10 := hk
    exact go z hz (Keeps.refl z) (Quiet.refl z)
  | succ m ih =>
    intro k n z hk hz fail go
    refine on_relays_succ o W (Q := (· = afterRelay o G e pre g k z st)) (on_relay o W h hz st) (fun u' hu => ?_)
      fun done u' hu => ?_
    · by_cases ht : e.Taken o k
      · obtain ⟨z', e1, -⟩ := after_pass h (by omega) hz st ht
        exact absurd (congrArg Prod.fst (hu.trans e1)) (by simp)
      · obtain ⟨-, e2, e3⟩ := after_refused (G := G) (pre := pre) (g := g) (z := z) st ht
        have e4 := after_pair (G := G) hz st
        rw [← hu] at e2 e3 e4
        obtain ⟨z', st'⟩ := u'
        obtain rfl : st' = st := e3
        exact fail k (by omega) ht z' e4 e2
    · by_cases ht : e.Taken o k
      · obtain ⟨z', e1, e2, e3, e4⟩ := after_pass h (by omega) hz st ht
        obtain ⟨e5, rfl⟩ := Prod.mk.inj (hu.trans e1)
        obtain rfl := Option.some.inj e5
        rw [if_neg (by simp)]
        have := ih (k + 1) n z' (by omega) e2 (fun k' hk' ht' z'' e6 e7 => fail k' hk' ht' z'' e6 (e7.trans e3.settled))
          fun z'' e6 e7 e8 => go z'' e6 (e3.trans e7) (e4.trans e8)
        rwa [show who (k + 1 + 1) = who k from other_other _] at this
      · exact absurd (congrArg Prod.fst hu) (by rw [(after_refused st ht).1]; simp)
end Ctx
end Nunatak.Engine.Delivery
