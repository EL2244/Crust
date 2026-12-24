import Gyre.Async.Proof.Signing.AgreeDealCore
import Gyre.Async.Proof.Signing.From
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
theorem got_first (c : Ctx K A P) : ∀ σ, c.From .none σ → ∀ x ∈ σ.procs, ∀ s i H key item,
    .got s i (.deal H key item) ∈ x.mem → .first s i H ∈ x.mem := by
  refine Basic.reach_inductF c .none (fun _ hs x hx => by simp [hs.1] at hx) ?_
  intro σ σ' act _ hs h x' hx' s i H key item hg
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  have take {x : Proc P A} {au q m} (hg : .got s i (.deal H key item) ∈ c.take .none au x q m) :
      .first s i H ∈ c.take .none au x q m ∨ .first s i H ∈ x.mem := by
    obtain ⟨fr, rfl, rfl, rfl, e, -⟩ := Basic.take_got hg
    simp only [Ctx.take, Ctx.takeFrame, e, Pay.dealerHd] at hg ⊢
    split_ifs at hg ⊢ with h1 h2 h3 h4
    · simp
    · exact .inr (Dealing.firstHd_mem h4).1
    all_goals simp at hg
  rcases Basic.mem_origin h ha hg with ⟨x, hx, hg⟩ | ⟨x, fs, hx, hA, hg⟩
  · obtain ⟨x1, hx1, hl⟩ := Basic.step_later h hx
    rw [ha] at hx1
    cases hx1
    exact hl.mem _ (hs x (List.mem_of_getElem? hx) _ _ _ _ _ hg)
  · have hx0 := (Basic.running_some.1 hx).1
    have fin (k : .first s i H ∈ fs ∨ .first s i H ∈ x.mem) (e : σ' = σ.add a x { facts := fs }) : .first s i H ∈ x'.mem := by
      subst e
      rw [Basic.add_self _ hx] at ha
      cases ha
      exact List.mem_append.2 k
    cases act with
    | loc a0 b =>
      obtain ⟨_, r, hr, rfl⟩ := hA
      have hk := Basic.act_kinds hr _ hg
      rcases b with a | a | a | a | _ | _ | _ | _ <;> (try cases a) <;>
        simp [Basic.factKind, Basic.payKind, Basic.actKinds, Basic.dealKinds, Basic.calcKinds, Basic.outKinds] at hk
    | arrive a0 idx =>
      obtain ⟨rfl, m, hm, hmx, rfl⟩ := hA
      simp only [Ctx.step, hx, hm, hmx, Option.bind_some, if_true, Option.some.injEq] at h
      exact fin (take hg) h.symm
    | inject a0 q m =>
      obtain ⟨rfl, hq, rfl⟩ := hA
      simp only [Ctx.step, hx, hq, Option.bind_some, if_true, Option.some.injEq] at h
      exact fin (take hg) h.symm
    | approve a0 t =>
      obtain ⟨_, _, rfl⟩ := hA
      simp at hg
    | start => exact hA.elim
    | stop => exact hA.elim
    | read => exact hA.elim

open Gyre.Async.Whole Gyre.Async.Luck.Deal in
theorem coord_masked {N : ℕ} (c : Ctx K A P) (π : Fin N → A →ₐ[K] A) (B : BoxP A P) {s i prev Ns roots} {x y : Val → A}
    (hB : s.proves prev = true → 2 * B.dealRounds s prev + 4 ≤ c.nmask s prev) (hxy : ∀ v ∈ c.layout s prev, x v = y v) :
    dealMasked B (coordClaims c π) s i prev Ns roots x = dealMasked B (coordClaims c π) s i prev Ns roots y := by
  by_cases hpr : s.proves prev = true
  swap
  · simp only [dealMasked, if_neg hpr]
  have hB := hB hpr
  have hmk : ∀ n < 2 * B.dealRounds s prev + 4, x (.mask n) = y (.mask n) := fun n hn =>
    hxy _ (mask_mem_layout c (by omega))
  have ht : ∀ t, evL x (tripleAt (coordClaims c π s i prev) t).1 = evL y (tripleAt (coordClaims c π s i prev) t).1 ∧
      evL x (tripleAt (coordClaims c π s i prev) t).2.1 = evL y (tripleAt (coordClaims c π s i prev) t).2.1 := by
    intro t
    rw [tripleAt, List.getD_eq_getElem?_getD]
    cases hp : (coordClaims c π s i prev)[t]? with
    | none => simp [evL_zero]
    | some q =>
      have : linL x q.1 = linL y q.1 ∧ linL x q.2.1 = linL y q.2.1 := by
        rcases of_coordClaims (List.mem_of_getElem? hp) with h | ⟨u, p', h, rfl⟩
        · exact ⟨(claims_dealt c hxy q h).1, (claims_dealt c hxy q h).2.1⟩
        · obtain ⟨e1, e2, -⟩ := claims_dealt c hxy p' h
          simp only [onCoord, linL_coordF, e1, e2, and_self]
      exact ⟨congrArg (· + q.1.2) this.1, congrArg (· + q.2.1.2) this.2⟩
  have key : ∀ {m : ℕ} (rnd : List A → A) (tm : (Fin m → A) → ℕ → A) (n : ℕ), n ≤ 2 * B.dealRounds s prev + 4 →
      Chain.hMasked rnd tm (fun k => x (.mask k)) n = Chain.hMasked rnd tm (fun k => y (.mask k)) n := by
    intro m rnd tm n hn
    induction n with
    | zero => rfl
    | succ n ih => rw [Chain.hMasked, Chain.hMasked, ih (by omega), hmk n (by omega)]
  simp only [dealMasked, if_pos hpr, chainMasked, map_smul, (ht _).1, (ht _).2]
  rw [hmk _ (by omega), hmk (2 * B.dealRounds s prev + 3) (by omega), key _ _ _ (by omega)]

namespace Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Setup L} {c d : Ctx Fq (V L) ℕ}
structure Near (c d : Ctx Fq (V L) ℕ) : Prop where
  (I : d.I = c.I) (cor : d.cor = c.cor) (colW : d.colW = c.colW) (coefW : d.coefW = c.coefW) (nmask : d.nmask = c.nmask)
  (rows : d.circ.rows = c.circ.rows) (masked : d.masked = c.masked) (forms : d.forms = c.forms)
theorem Near.excused (h : Near c d) : (p.excused d).pass = (p.excused (onS c d.strm)).pass ∧
    (p.excused d).ptFrom = (p.excused (onS c d.strm)).ptFrom ∧ (p.excused d).mkHeader = (p.excused (onS c d.strm)).mkHeader ∧
    (p.excused d).mkItem = (p.excused (onS c d.strm)).mkItem ∧ (p.excused d).dealPt = (p.excused (onS c d.strm)).dealPt ∧
    atZero (p.excused d) = atZero (p.excused (onS c d.strm)) ∧ (p.excused d).agree = (p.excused (onS c d.strm)).agree := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases d with | mk I cor line dealTag nmask pad strm colW coefW b1 b2 masked forms digestW chkMasked chkForms weight mulMasked mulForms circ =>
  cases circ
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {S : Streams L} {s : Sid ℕ (V L)} {i : ℕ}
theorem corrupt_same (hi : ¬ c.honest s i) (hS : ∀ b l key u, S s b i l key u = c.strm s b i l key u) :
    (p.excused (onS c S)).ptFrom s i = c.ptFrom s i ∧ (p.excused (onS c S)).pass s i = c.pass s i ∧
      atZero (p.excused (onS c S)) s i = c.truePt s 0 i ∧ (p.excused (onS c S)).agree s i = c.agree s i := by
  have hh : ¬ (onS c S).honest s i = true := hi
  have h1 : (p.excused (onS c S)).ptFrom s i = c.ptFrom s i := by
    funext H l key item v
    simp only [Ctx.ptFrom, Ctx.stream, Setup.excused, hh, false_and, if_false, hS, Bool.false_eq_true]
    rfl
  have h3 : (p.excused (onS c S)).agree s i = c.agree s i := by
    funext H l k
    simp only [Ctx.agree, Ctx.stream, Setup.excused, hh, false_and, if_false, hS, Bool.false_eq_true]
    rfl
  have h2 : (p.excused (onS c S)).pass s i = c.pass s i := by
    funext H l key item
    have e : (p.excused (onS c S)).forms s i = c.forms s i := by
      funext prev N ro ms e
      simp only [Setup.excused, hh, and_false, if_false, Bool.false_eq_true]
    unfold Ctx.pass Ctx.totalOk
    rw [h1, h3, e]
    rfl
  refine ⟨h1, h2, ?_, h3⟩
  funext H v
  have hh' : ¬ (p.excused (onS c S)).honest s i = true := hi
  rw [atZero, if_neg hh']
  simp only [Ctx.truePt, Ctx.passers, Ctx.rebuilds, Ctx.boundPt, h1, h2]
  rfl
end Base
end Gyre.Async
