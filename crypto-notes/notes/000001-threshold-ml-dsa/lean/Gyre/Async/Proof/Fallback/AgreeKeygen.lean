import Gyre.Async.Proof.Signing.AgreeKeptKeygen
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
open Gyre.Async.Basic Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {x x' : Proc P A} {r : Res P A} {σ : State P A}

structure Alike (x x' : Proc P A) : Prop where
  held : x'.heldDec = x.heldDec
  opened : x'.openedAt = x.openedAt
  started : x'.startedOn = x.startedOn
theorem heldDeals_head {s : Sid P A} {k ds} (h : Ctx.heldDeals .none x s (k + 1) = some ds) :
    ∃ D r, Ctx.gateDeal .none x s 1 = some D ∧ ds = D :: r := by
  simp only [Ctx.heldDeals, List.range'_succ, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨D, hD, r, -, rfl⟩ := h
  exact ⟨D, r, hD, rfl⟩
theorem dealsFor_head {s : Sid P A} {run ds} (h : c.dealsFor .none x s run = some ds) :
    ∃ D r, Ctx.gateDeal .none x s 1 = some D ∧ ds = D :: r := by
  simp only [Ctx.dealsFor, flag_off, Bool.false_eq_true, if_false] at h
  split_ifs at h
  · exact heldDeals_head h
  · obtain ⟨d2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h
    · cases h; exact heldDeals_head h2
    · exact heldDeals_head h

structure Rows₂ (c : Ctx K A P) (σ : State P A) : Prop where
  good : c.Good
  reach : c.From .none σ
  decoded : c.DecodedTrue .none σ
  used : c.UsedPrescribed .none σ
theorem Rows₂.one (R : Rows₂ c σ) : σ.OneDecision := c.always_oneDecisionF R.good σ R.reach
theorem Rows₂.began (R : Rows₂ c σ) (hx : x ∈ σ.procs) {z} (hz : z ∈ x.mem) : Began x.mem z :=
  (List.mem_iff_getElem?.1 hx).elim fun a ha => Both.began c σ R.reach a x ha z hz
theorem Rows₂.presc (R : Rows₂ c σ) {s st pub} (h : σ.Had (.used s st 1 pub)) : c.Prescribed .none σ s st pub := by
  exact (R.used _ _ _ _ h).elim (·.2) fun k => absurd k.1 (by decide)
theorem Rows₂.started (R : Rows₂ c σ) (hx : x ∈ σ.procs) {s st xs} (h : .opened s st xs ∈ x.mem)
    (hst : st.attemptNo ≠ none := by nofun) : ∃ pub, .used s st 1 pub ∈ x.mem := by
  obtain ⟨run, pub, k⟩ := R.began hx h
  rcases R.used _ _ _ _ ⟨x, hx, k⟩ with ⟨rfl, -⟩ | ⟨-, p⟩
  · exact ⟨pub, k⟩
  · have hm := p.1.2
    cases st <;> first | exact absurd rfl hst | cases hm
theorem Rows₂.value (R : Rows₂ c σ) {s st pub u xs} (hp : c.Prescribed .none σ s st pub) (hn : u.needs ≠ some .fix)
    (hu : u ∈ pub.vals.map (·.1)) (h : σ.Had (.opened s u xs)) : valsAt pub.vals u = xs := by
  obtain ⟨pub', p, e⟩ := R.decoded.1 s u xs h
  exact true_eq R.good R.one hp p (hp.2.2.2.1 _ (valsAt_mem hu)) (e ▸ trueOpen_of_presc p) fun k => absurd k hn

theorem Rows₂.six (R : Rows₂ c σ) (hx : x ∈ σ.procs) {s r pub} (h : .used s (.lam r) 1 pub ∈ x.mem) :
    ∃ pub', .used s (.w r) 1 pub' ∈ x.mem := by
  have p := R.presc ⟨x, hx, h⟩
  obtain ⟨hk, hlt⟩ := attempt_kind (r := r) rfl p.2.2.2.2.1
  rw [shapeOn_eq (presc_ne p)] at hlt
  have hw : Step.w r ∈ pub.vals.map (·.1) := (presc_needs p).1 ▸ reads_needs (R.good.psi_reads s _ r hk hlt).2.2
  exact R.started hx ((R.began hx h).2 _ (valsAt_mem hw))

theorem Rows₂.served (R : Rows₂ c σ) (hx : x ∈ σ.procs) {s r pub j mm} (hw : .used s (.w r) 1 pub ∈ x.mem)
    (hL : r ∈ c.liveAttempts s (c.shape .none s 1 pub.deal) (Ctx.valuation (x.openedAt s)))
    (hj : c.serves .none s (c.shape .none s 1 pub.deal) (Ctx.gateMsg .none x s)
      (c.liveAttempts s (c.shape .none s 1 pub.deal) (Ctx.valuation (x.openedAt s))) (Ctx.valuation (x.openedAt s))
      (c.attemptSetOf (c.liveAttempts s (c.shape .none s 1 pub.deal) (Ctx.valuation (x.openedAt s))) r) = some j)
    (hm : Ctx.gateMsg .none x s j = some mm) : pub.msg = some mm := by
  have q := R.presc ⟨x, hx, hw⟩
  have agree : ∀ i m m', Ctx.gateMsg .none x s i = some m → msgAt pub.msgs i = some m' → m = m' := fun i m m' h h' => by
    unfold msgAt at h'
    split_ifs at h' with h0
    have := R.one _ _ ⟨x, hx, Opening.gateMsg_held h⟩ (msgs_held q.2.1 h') (by simp [Entry.dec]; omega)
    exact (Entry.msg.inj this).2.2
  have e : j = pub.msgs.length := by
    refine servedBy_agree agree (fun u _ hu => ?_) ((servedBy_attempt (st := .w r) rfl).2 ⟨by simp [Ctx.runsAttempt, hL], hj⟩)
      (presc_needs q).2
    have hk : u ∈ pub.vals.map (·.1) := (presc_needs q).1 ▸ hu
    obtain ⟨xs, ho⟩ := openedAt_of_mem ((R.began hx hw).2 _ (valsAt_mem hk))
    rw [R.value q (by rcases needs_needs R.good hu with e | e <;> rw [e] <;> simp [Step.needs]) hk ⟨x, hx, openedAt_mem ho⟩]
    simp [Ctx.valuation, ho]
  have hpos := Opening.serves_pos hj
  have hlt : j - 1 < pub.msgs.length := by omega
  have hg : msgAt pub.msgs j = some pub.msgs[j - 1] := by simp [msgAt, show j ≠ 0 by omega, hlt]
  rw [agree _ _ _ hm hg, Pub.msg, List.getLast?_eq_getElem?, ← e, List.getElem?_eq_getElem hlt]

end Gyre.Async.Both
