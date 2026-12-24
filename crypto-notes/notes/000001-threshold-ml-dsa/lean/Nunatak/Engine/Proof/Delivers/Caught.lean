import Nunatak.Engine.Proof.Delivers.Honest
import Nunatak.Engine.Proof.Adder.Relations
/-! # A false dealt bit fails a run or leaves a slip

Whatever parts the signers hold, the relays follow the schedule until a body is refused. A false dealt bit makes a relation
of the dealer's proof false, so the first delivery notes the slip. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

theorem shape_ok (s : Side) : s.shape.Ok := by cases s <;> exact ⟨.inr rfl, by decide, by decide⟩
/-- If the dealer's relations hold on the halves `h`, these are the honest halves at the dealt slots of the plan's items. -/
theorem dealt_of_holds (K : Known) (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) (h₀ h : (side : Side) → Halves side)
    (hh : Facts.HoldsOn (batchTables rq fun side k c => Adder.dealerRel₁ side.shape (Facts.localWith A rq sd sA sB h₀ 0 side k c))
      (batchTables rq fun side k c => Adder.dealerRel₂ side.shape (Facts.localWith A rq sd sA sB h 1 side k c)))
    (s : Side) (k : Fin cap) (hk : k.val < rq.plan.items s) (c : Fin s.coords) (l : Nunatak.Adder.Slot s.n)
    (hl : Nunatak.Adder.Dealt s.shape l) : h s k c l = dealtHalves A rq sd sA sB s k c l := by
  have := (K.lanes.2.1 rq _ _ _ (K.sizes.1 (Facts.localWith A rq sd sA sB h₀ 0) 0 0 0 0).1
    (K.sizes.1 (Facts.localWith A rq sd sA sB h 1) 0 0 0 0).2.1).1 hh s k hk c
  exact (Adder.dealerFixed s.shape _ _ _ _ _ (shape_ok s) this l hl).trans
    (congrFun (dealtHalves_item A rq sd sA sB s k c hk) l).symm

namespace Ctx
variable {G : Ctx F M} {e : Ex F M} {pre : List (Run F M)}
/-- A relation of the dealer's proof is false on the signers' tables. -/
def Wrong (e : Ex F M) : Prop := FalseRel ((e.I 0).dealerTables (e.P 0) blank) ((e.I 1).dealerTables (e.P 1) blank)
theorem wrong_of_falseBit (K : Known) (fit : Fit G e pre) (h : FalseBit G.a.2 G.Fpr G.key e.rq e.sd (e.P 1)) : Wrong e := by
  obtain ⟨s, k, c, l, hk, hl, ne⟩ := h
  rw [Wrong, K.lanes.2.2.1]
  intro hh
  unfold Inputs.dealerTables at hh
  rw [K.sameTables.1 F M (e.I 0) _ _ (e.seed 0) (e.seed 1) rfl, K.sameTables.1 F M (e.I 1) _ _ (e.seed 0) (e.seed 1) rfl] at hh
  simp only [show (e.I 0).me = 0 from rfl, show (e.I 1).me = 1 from rfl, if_true, one_ne_zero, if_false] at hh
  have := dealt_of_holds K e.A e.rq e.sd (e.seed 0) (e.seed 1) _ _ hh s k hk c l hl
  rw [fit.A, fit.seed, dealt_seeds] at this
  exact ne this

/-- How the relays end, whatever parts the signers hold: two runs with these parts and digests, and under a corrupt dealer
with a false relation either a failed run with no new batch in signing, or a new slip. -/
def Ends (G : Ctx F M) (e : Ex F M) (pre : List (Run F M)) (g : Option (Fin 6 → B64)) (z : RState F M) (st : Protocol.State M)
    (u : RState F M × Protocol.State M) : Prop :=
  ∃ R : Signer → Run F M, u.1.runs = pair pre R ∧ (∀ j, (R j).st.part = some (e.P j) ∧ (R j).gs = g) ∧
    (G.c.At e.rq.plan.roles 0 → Wrong e → ((R 0).st.failed = true ∨ (R 1).st.failed = true) ∧ u.1.settled = z.settled ∧ u.2 = st ∨
      z.slips.count .dealerRel < u.1.slips.count .dealerRel)
theorem update_keeps {g : Option (Fin 6 → B64)} {k : ℕ} (h : (e.result o k).2.part = some (e.P (who (k + 1)))) (j : Signer) :
    (update (e.runs o g k) (who (k + 1)) (ran (e.runs o g k (who (k + 1))) (e.result o k)) j).st.part = some (e.P j) ∧
      (update (e.runs o g k) (who (k + 1)) (ran (e.runs o g k (who (k + 1))) (e.result o k)) j).gs = g := by
  by_cases hj : j = who (k + 1)
  · subst hj; rw [update_self]; exact ⟨h, rfl⟩
  · rw [update_of_ne hj]; exact ⟨e.stAt_part o k j, rfl⟩
theorem ends_refused {g : Option (Fin 6 → B64)} {k : ℕ} (ht : ¬ e.Taken o k) {z z' : RState F M} {st : Protocol.State M}
    (h1 : z'.runs = pair pre (update (e.runs o g k) (who (k + 1)) (ran (e.runs o g k (who (k + 1))) (e.result o k))))
    (h2 : z'.settled = z.settled) : Ends G e pre g z st (z', st) := by
  refine ⟨_, h1, update_keeps o (by rw [Ex.result_refused ht]), fun _ _ => .inl ⟨?_, h2, rfl⟩⟩
  have : (update (e.runs o g k) (who (k + 1)) (ran (e.runs o g k (who (k + 1))) (e.result o k)) (who (k + 1))).st.failed =
      true := by rw [update_self, Ex.result_refused ht]; rfl
  generalize update (e.runs o g k) (who (k + 1)) (ran (e.runs o g k (who (k + 1))) (e.result o k)) = R at this ⊢
  rcases signer_cases (who (k + 1)) with h | h <;> rw [h] at this
  exacts [.inl this, .inr this]

variable [EarlyRule] (W : World)
theorem after_fst (z : RState F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F)
    (res : Option (Option (Body F) × Bool) × RunState F M) (st : Protocol.State M) :
    (G.afterTake z i r rq sd P b res st).1 = res.1.map (·.2) := by
  unfold afterTake
  split
  · next h => rw [h]; rfl
  · next h =>
    rw [h]
    split
    · split <;> rfl
    · rfl
theorem on_relays_any (K : Known) (fit : Fit G e pre) {g : Option (Fin 6 → B64)} {z : RState F M}
    (hz : z.runs = pair pre (e.runs o g 0)) (st : Protocol.State M) :
    On o (fun x => Ends G e pre g z st x.2)
      ((relays (W := W) 43 (pre.length + 1) pre.length false).serve (G.eng W) (z, st)) := by
  obtain ⟨n, hn⟩ : ∃ n, 43 = n + 2 + (e.T + 10) := by
    rcases e.T_cases with h | h <;> rw [h]
    exacts [⟨0, rfl⟩, ⟨16, rfl⟩]
  rw [hn]
  refine on_loop W fit _ 0 (n + 2) z (zero_add _) hz (fun k _ ht z' h1 h2 => ends_refused o ht h1 h2) fun z₁ h1 h2 q₁ => ?_
  have w11 : who (e.T + 10 + 1) = 0 := e.who_eleven
  have w12 : who (e.T + 11 + 1) = 1 := e.who_twelve
  by_cases t10 : e.Taken o (e.T + 10)
  swap
  · obtain ⟨a1, a2, a3⟩ := after_refused (G := G) (pre := pre) (g := g) (z := z₁) st t10
    refine on_relays_succ o W (Q := (· = _)) (on_relay o W fit h1 st) (fun u' hu => ?_)
      fun done u' hu => absurd ((congrArg Prod.fst hu).trans a1) (by simp)
    have a4 := after_pair (G := G) h1 st
    rw [← hu] at a2 a3 a4
    obtain ⟨z', st'⟩ := u'
    obtain rfl : st' = st := a3
    exact ends_refused o t10 a4 (a2.trans h2.settled)
  have r10 := Ex.result_answer le_rfl t10
  rw [w11] at r10
  have d0 : (e.stAt o (e.T + 10 + 1) 0).delivered := Ex.delivered_one
  have b1 : (afterRelay o G e pre g (e.T + 10) z₁ st).1 = some true := by
    rw [afterRelay, after_fst, r10, decide_eq_true d0]; rfl
  have b2 : (afterRelay o G e pre g (e.T + 10) z₁ st).2.1.runs = pair pre (e.runs o g (e.T + 11)) := by
    rw [after_pair h1, Ex.runs_step g le_rfl t10]
  have b3 (hc : G.c.At e.rq.plan.roles 0) (hw : Wrong e) :
      z.slips.count .dealerRel < (afterRelay o G e pre g (e.T + 10) z₁ st).2.1.slips.count .dealerRel := by
    rw [afterRelay, after_slips, w11, ← q₁.slips]
    exact G.marked_dealer _ _ _ _ _ _ _ _ ⟨by rw [congrArg Prod.snd r10]; dsimp only; exact d0,
      (falseDealer_iff K fit (z := G.kn e.rq e.sd z₁) h1 (e.stAt_part o (e.T + 10)) 0 (e.result o (e.T + 10)).2 _).2 ⟨hc, hw⟩⟩
  refine on_relays_succ o W (Q := (· = _)) (on_relay o W fit h1 st)
    (fun u' hu => absurd ((congrArg Prod.fst hu).trans b1) (by simp)) fun done u' hu => ?_
  rw [← hu] at b1 b2 b3
  obtain rfl := Option.some.inj b1
  obtain ⟨z₂, st₂⟩ := u'
  rw [if_neg (by simp), e.who_ten, ← w12]
  have last : Ends G e pre g z st (afterRelay o G e pre g (e.T + 11) z₂ st₂).2 := by
    refine ⟨_, after_pair b2 st₂, update_keeps o ?_, fun hc hw => ?_⟩
    · by_cases t11 : e.Taken o (e.T + 11)
      · rw [Ex.result_last t11, w12]; rfl
      · rw [Ex.result_refused t11]
    · refine .inr ((b3 hc hw).trans_le ?_)
      rw [afterRelay, after_slips]
      exact (G.marked_grows z₂ _ _ _ _ _ _ _).sublist.count_le _
  refine on_relays_succ o W (Q := (· = _)) (on_relay o W fit b2 st₂) (fun u' hu => by rw [← hu] at last; exact last)
    fun done u' hu => ?_
  have c1 : done = true := by
    have := congrArg Prod.fst hu
    rw [afterRelay, after_fst] at this
    by_cases t11 : e.Taken o (e.T + 11)
    · rw [Ex.result_last t11, decide_eq_true Ex.delivered_two] at this
      exact Option.some.inj this
    · rw [Ex.result_refused t11] at this
      exact absurd this (by simp)
  rw [if_pos ⟨c1, rfl⟩]
  rw [← hu] at last
  exact last

/-- The first relay fails when a run refused its part or the digests differ. -/
theorem on_relays_apart (fit : Fit G e pre) {R : Signer → Run F M} {s : Signer → RunState F M}
    {g : Signer → Option (Fin 6 → B64)} (hR : R = fun j => e.run j (s j) false (g j)) {z : RState F M}
    (hz : z.runs = pair pre R) (st : Protocol.State M) (h0 : (s 1).theirs = [])
    (h : (s 0).mine = [] ∧ (s 0).failed = true ∨ (s 0).mine ≠ [] ∧ g 0 ≠ g 1) :
    On o (fun x => ∃ r₀ r₁ : Run F M, x.2.1.runs = pre ++ [r₀, r₁] ∧ (r₀.st.failed = true ∨ r₁.st.failed = true) ∧
        x.2.1.settled = z.settled ∧ x.2.2 = st)
      ((relays (W := W) 43 (pre.length + 1) pre.length false).serve (G.eng W) (z, st)) := by
  subst hR
  have hf := find_other fit (R := fun j => e.run j (s j) false (g j)) (fun _ => rfl) (fun _ => rfl) 1
  rw [← hz, sub_self] at hf
  refine on_relays_succ o W (Q := fun x => x.1 = none ∧ ∃ r₀ r₁ : Run F M, x.2.1.runs = pre ++ [r₀, r₁] ∧
    (r₀.st.failed = true ∨ r₁.st.failed = true) ∧ x.2.1.settled = z.settled ∧ x.2.2 = st) ?_ (fun u' hu => hu.2)
    fun done u' hu => absurd hu.1 (by simp)
  rw [G.eng_relay W st (r := e.run 1 (s 1) false (g 1)) (hz ▸ pair_get pre _ 1) (e.run_request _ _ _ _) rfl (fit.honest _) hf]
  rw [show (e.run 1 (s 1) false (g 1)).st.theirs = [] from h0, show (e.run 0 (s 0) false (g 0)).st.mine = (s 0).mine from rfl]
  rcases h with h | h
  · rw [h.1]
    exact ⟨rfl, _, _, hz, .inl h.2, rfl, rfl⟩
  · obtain ⟨b, l, e0⟩ := List.exists_cons_of_ne_nil h.1
    rw [e0]
    refine on_ite o (fun e1 => absurd e1 h.2) fun _ => ⟨rfl, e.run 0 (s 0) false (g 0), refused (e.run 1 (s 1) false (g 1)), ?_,
      .inr rfl, ?_, rfl⟩
    · have := pair_set pre (fun j => e.run j (s j) false (g j)) 1 (refused (e.run 1 (s 1) false (g 1)))
      rw [← hz] at this
      show (z.failRun _ _).runs = _
      unfold RState.failRun
      split <;> exact this
    · show (z.failRun _ _).settled = _
      unfold RState.failRun
      split <;> rfl

theorem on_caught (K : Known) {plan : Plan} (hh : ∀ j, ¬ G.c.At plan.roles (roleOf j)) (hc : G.c.At plan.roles 0)
    (D : Request → Sid → Ask F M (Message F M)) {z : RState F M} (st : Protocol.State M) (t1 : z.takes (plan.roles 1) plan)
    (t2 : z.takes (plan.roles 2) plan) :
    On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ ((∀ r' ∈ z.runs, r'.sid ≠ some sd) →
        ∃ r₀ r₁ : Run F M, r.2.1.runs = z.runs ++ [r₀, r₁] ∧ ∀ P ∈ r₁.st.part, FalseBit G.a.2 G.Fpr G.key rq sd P →
          (r₀.st.failed = true ∨ r₁.st.failed = true) ∧ r.2.1.settled = z.settled ∧ r.2.2 = st ∨
          z.slips.count .dealerRel < r.2.1.slips.count .dealerRel))
      ((schedule (W := W) (ownDealer D) plan z.runs.length).serve (G.eng W) (z, st)) := by
  refine G.on_head W o _ st (hh 0) (hh 1) t1 t2 ?_
  rintro rq sd rfl -
  unfold afterName ownDealer
  rw [serve_seq, serve_map, on_bind, on_map]
  refine on_mono o (on_and o (on_hash_any o W _ _ st) (on_hash_grows o W _ _ st)) ?_
  rintro ⟨m, z', st'⟩ ⟨⟨h1, h2, h3⟩, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1
  by_cases hu : ∀ r' ∈ z.runs, r'.sid ≠ some sd
  swap
  · exact on_mono o (on_afterDeal_some o W _ _ _ _ _) fun r ⟨ok, h⟩ => ⟨rq, sd, ok, h, rfl, fun h' => absurd h' hu⟩
  let e : Ex F M := ⟨G.a.2, rq, sd, G.seeds rq sd, keptOf z rq.plan, ![G.plainOne rq sd m.1.1, G.plainTwo rq sd m.2.1]⟩
  have fit : Fit G e z.runs := ⟨rfl, rfl, hh, hu⟩
  have k := (G.zHead_keeps z rq sd sd sd).trans h3
  refine on_parts W o fit rfl rfl (h2.trans (G.zHead_runs z e rfl)) st' fun z₁ k₁ _ _ h5 _ r => ?_
  have hs : z₁.settled = z.settled := (k.trans k₁).settled
  have apart {s : Signer → RunState F M} {g : Signer → Option (Fin 6 → B64)}
      (hR : parted o e ![G.GoodOne o e.rq e.sd m, G.GoodTwo o e.rq e.sd m] = fun j => e.run j (s j) false (g j))
      (h0 : (s 1).theirs = []) (h : (s 0).mine = [] ∧ (s 0).failed = true ∨ (s 0).mine ≠ [] ∧ g 0 ≠ g 1) :=
    on_mono o (on_relays_apart o W fit hR r st' h0 h) (P' := fun x => ∃ rq' sd' ok, some (e.rq, e.sd, x.1) = some (rq', sd', ok) ∧
      rq'.plan = rq.plan ∧ ((∀ r' ∈ z.runs, r'.sid ≠ some sd') →
        ∃ r₀ r₁ : Run F M, x.2.1.runs = z.runs ++ [r₀, r₁] ∧ ∀ P ∈ r₁.st.part, FalseBit G.a.2 G.Fpr G.key rq' sd' P →
          (r₀.st.failed = true ∨ r₁.st.failed = true) ∧ x.2.1.settled = z.settled ∧ x.2.2 = st' ∨
          z.slips.count .dealerRel < x.2.1.slips.count .dealerRel))
      fun x ⟨r₀, r₁, a1, a2, a3, a4⟩ => ⟨rq, sd, x.1, rfl, rfl, fun _ => ⟨r₀, r₁, a1, fun _ _ _ =>
        .inl ⟨a2, a3.trans hs, a4⟩⟩⟩
  have m0 : (e.stAt o 0 0).mine ≠ [] := by
    rw [show e.stAt o 0 0 = _ from e.stAt_sender o 0]
    simp [Ex.at', Ex.tr_succ]
  have m1 : (e.stAt o 0 1).theirs = [] := by
    rw [show e.stAt o 0 1 = _ from e.stAt_receiver o 0, tr_zero]; rfl
  by_cases g0 : G.GoodOne o e.rq e.sd m <;> by_cases g1 : G.GoodTwo o e.rq e.sd m
  · have hR : parted o e ![G.GoodOne o e.rq e.sd m, G.GoodTwo o e.rq e.sd m] =
        fun j => e.run j (e.stAt o 0 j) false (some (ev o ((e.I j).digests (e.P j)))) := by
      funext j
      rcases signer_cases j with rfl | rfl
      exacts [if_pos g0, if_pos g1]
    by_cases hg : ev o ((e.I 0).digests (e.P 0)) = ev o ((e.I 1).digests (e.P 1))
    · have hR' : parted o e ![G.GoodOne o e.rq e.sd m, G.GoodTwo o e.rq e.sd m] =
          e.runs o (some (ev o ((e.I 0).digests (e.P 0)))) 0 := by
        rw [hR]
        funext j
        rw [Ex.runs, decide_eq_false (show ¬ (j = 0 ∧ 0 = e.T + 11) by omega)]
        rcases signer_cases j with rfl | rfl
        · rfl
        · rw [hg]
      refine on_mono o (on_relays_any o W K fit (r.trans (congrArg _ hR')) st') ?_
      rintro x ⟨R, a1, a2, a3⟩
      refine ⟨rq, sd, x.1, rfl, rfl, fun _ => ⟨R 0, R 1, a1, fun P hP hf => ?_⟩⟩
      obtain rfl : P = e.P 1 := (Option.some.inj ((a2 1).1.symm.trans hP)).symm
      rw [← hs]
      exact (a3 hc (wrong_of_falseBit K fit hf)).imp_right fun h => lt_of_le_of_lt
        ((((G.zHead_grows z rq sd sd sd).trans h4).trans h5).sublist.count_le _) h
    · exact apart hR m1 (.inr ⟨m0, fun e0 => hg (Option.some.inj e0)⟩)
  · refine apart (s := ![e.stAt o 0 0, ⟨none, [], [], true⟩]) (g := ![some (ev o ((e.I 0).digests (e.P 0))), none]) ?_ rfl
      (.inr ⟨m0, Option.some_ne_none _⟩)
    funext j
    rcases signer_cases j with rfl | rfl
    exacts [if_pos g0, if_neg g1]
  · refine apart (s := ![⟨none, [], [], true⟩, e.stAt o 0 1]) (g := ![none, some (ev o ((e.I 1).digests (e.P 1)))]) ?_ m1
      (.inl ⟨rfl, rfl⟩)
    funext j
    rcases signer_cases j with rfl | rfl
    exacts [if_neg g0, if_pos g1]
  · refine apart (s := fun _ => ⟨none, [], [], true⟩) (g := fun _ => none) ?_ rfl (.inl ⟨rfl, rfl⟩)
    funext j
    rcases signer_cases j with rfl | rfl
    exacts [if_neg g0, if_neg g1]

omit [EarlyRule] in
theorem falseBit_deal {δ : (side : Side) → Halves side} {rq : Request} (hδ : OnPlan rq.plan δ) (h0 : δ ≠ 0) (sd : Sid)
    (g : Signer → ℕ → Vec 5 (ZMod 8)) : FalseBit G.a.2 G.Fpr G.key rq sd ((G.exOf o δ rq sd g).P 1) := by
  obtain ⟨s, k, c, l, ne⟩ : ∃ s k c l, δ s k c l ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (funext fun s => funext fun k => funext fun c => funext fun l => h s k c l)
  refine ⟨s, k, c, l, (hδ s k c l ne).1, (hδ s k c l ne).2, ?_⟩
  rw [show Inputs.dealtIn ((G.exOf o δ rq sd g).P 1) = (G.deal δ rq sd).h from Deal.dealtIn_two o (d := G.deal δ rq sd) hδ,
    ← dealt_seeds]
  exact fun e => ne (add_eq_left.1 e)
theorem on_taken (K : Known) {plan : Plan} (hh : ∀ j, ¬ G.c.At plan.roles (roleOf j)) {δ : (side : Side) → Halves side}
    (hδ : OnPlan plan δ) (h0 : δ ≠ 0) {z : RState F M} (st : Protocol.State M) (t1 : z.takes (plan.roles 1) plan)
    (t2 : z.takes (plan.roles 2) plan) :
    On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ ((∀ r' ∈ z.runs, r'.sid ≠ some sd) →
        ∃ r₀ r₁ : Run F M, r.2.1.runs = z.runs ++ [r₀, r₁] ∧ r₀.st.part.isSome ∧ r₀.gs.isSome ∧ r₀.gs = r₁.gs ∧
          ∃ P ∈ r₁.st.part, FalseBit G.a.2 G.Fpr G.key rq sd P))
      ((schedule (W := W) (ownDealer (dealerAdding δ G.a.2 G.piece G.Fpr G.key)) plan z.runs.length).serve (G.eng W) (z, st)) := by
  refine G.on_head W o _ st (hh 0) (hh 1) t1 t2 ?_
  rintro rq sd rfl -
  unfold afterName ownDealer
  rw [serve_seq, serve_map, adding_eq, on_bind, on_map]
  refine on_mono o (on_and o (on_hash_any o W _ _ st) (on_hash_plain o W (plain_prog _) _ st)) ?_
  rintro ⟨m, z', st'⟩ ⟨⟨h1, h2, h3⟩, h4, -⟩
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1
  rw [h4, Deal.ev_prog]
  by_cases hu : ∀ r' ∈ z.runs, r'.sid ≠ some sd
  swap
  · exact on_mono o (on_afterDeal_some o W _ _ _ _ _) fun r ⟨ok, h⟩ => ⟨rq, sd, ok, h, fun h' => absurd h' hu⟩
  have fit : Fit G (G.exOf o δ rq sd (keptOf z rq.plan)) z.runs := ⟨rfl, exOf_seed .., hh, hu⟩
  refine on_parts W o fit (msg_one o K δ rq sd _) (msg_two o K δ rq sd _)
    (h2.trans (G.zHead_runs z (G.exOf o δ rq sd (keptOf z rq.plan)) rfl)) st' fun z₁ _ _ _ _ _ r => ?_
  refine on_mono o (on_relays_any o W K fit (r.trans (congrArg (pair z.runs) (parted_deal o K hδ sd _))) st') ?_
  rintro x ⟨R, a1, a2, -⟩
  exact ⟨rq, sd, x.1, rfl, fun _ => ⟨R 0, R 1, a1, by rw [(a2 0).1]; rfl, by rw [(a2 0).2]; rfl, (a2 0).2.trans (a2 1).2.symm,
    _, (a2 1).1, falseBit_deal o hδ h0 sd _⟩⟩
end Ctx

theorem falseBitFailsOrSlips (K : Known) : FalseBitFailsOrSlips := by
  intro _ W F M Fpr key a s piece plan D z st t1 t2
  exact leaves_aside _ fun o => Ctx.on_caught (G := ⟨⟨plan.roles 0, true⟩, a, s, piece, Fpr, key⟩) o W K (dealer_alone _)
    (dealer_at _) D st t1 t2
theorem falseBitTaken (K : Known) : FalseBitTaken := by
  intro _ W F M Fpr key a s piece plan δ z st t1 t2 hδ h0
  exact leaves_aside _ fun o => Ctx.on_taken (G := ⟨⟨plan.roles 0, true⟩, a, s, piece, Fpr, key⟩) o W K (dealer_alone _)
    hδ h0 st t1 t2
end Nunatak.Engine.Delivery
