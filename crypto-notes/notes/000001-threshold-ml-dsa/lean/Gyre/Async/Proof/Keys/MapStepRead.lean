import Gyre.Async.Proof.Keys.CircMap
import Gyre.Async.Proof.Keys.GoodFits
import Gyre.Async.Proof.Keys.MapSpec
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I}
variable {s : Sd L} {η : Shape} {vals : List (Step × List (V L))} {k : ℕ} {x y : Wire → V L}

theorem OnAttempts.first (h : OnAttempts E s η x y) : OnAttempts E s η (onFirst x) (onFirst y) := ⟨fun u hu => h.1 u hu, h.2⟩
theorem OnAttempts.places (h : OnAttempts E s η x y) {v : Plan.Use1} (ho : v.Own)
    (hl : E.p.counts.Live1 s (E.p.counts.tau s η) η.proved v) :
    ∀ q ∈ E.p.counts.places1 s η v, x (Plan.wireAt q) = y (Plan.wireAt q) := fun q hq => by
  obtain ⟨u, hu, rfl⟩ := Plan.mem_inTurn.1 hq
  refine h.1 u (hu.2.trans_le ?_)
  cases v with
  | attemptNo r =>
    simp only [Plan.Sizes.start1, Plan.Sizes.count1, Plan.Sizes.own, hl.1, if_true]
    exact (Nat.succ_mul ..).symm.trans_le (Nat.mul_le_mul_right _ hl.2)
  | head => simp only [Plan.Sizes.start1, Plan.Sizes.count1, Plan.Sizes.own, if_neg hl]; omega
  | bits => simp only [Plan.Sizes.start1, Plan.Sizes.count1, Plan.Sizes.own, if_neg hl, le_refl]
  | _ => cases ho
theorem OnAttempts.attempt (h : OnAttempts E s η x y) {r : ℕ} (hr : r < E.p.sizes.tau s η) :
    ∀ q ∈ E.p.sizes.places1 s η (.attemptNo r), x (Plan.wireAt q) = y (Plan.wireAt q) := fun q hq => by
  obtain ⟨u, hu, rfl⟩ := Plan.mem_inTurn.1 hq
  have h2 : u < r * 137077 + 137077 := hu.2
  have h3 : E.p.counts.own s (E.p.counts.tau s η) = E.p.sizes.tau s η * 137077 := by
    rw [Plan.Sizes.own, if_pos (Sg.sign_of_lt hr), tau_eq]; rfl
  exact h.1 u (by rw [h3]; nlinarith)
theorem prods_reads (h : OnAttempts E s η x y) {z} (hz : z ∈ (E.c ω).circ.prods s η vals k) :
    z.1.lin x = z.1.lin y ∧ z.2.1.lin x = z.2.1.lin y ∧ z.2.2.lin x = z.2.2.lin y := by
  have e : (E.c ω).circ.prods s η vals k = (E.p.whole E.u ω.H).prods s η vals k := rfl
  rw [e, prods_eq] at hz
  split_ifs at hz with hk
  · have hz : z ∈ (E.p.circ ω.H (E.p.keyAt E.u s)).prods s η vals k := hz
    obtain ⟨op, hop, n, a, b, l, i, rfl, rfl⟩ := Sg.prods_lift hz
    obtain ⟨r, hr, hm⟩ := Sg.mem_step hop
    simp only [mapOp, Op.multiply.injEq, heq_eq_eq, true_and] at hm
    exact ⟨Sg.reads_of_mask (congrFun hm.1 i) x y h.2 (h.attempt hr), Sg.reads_of_mask (congrFun hm.2.1 i) x y h.2 (h.attempt hr),
      Sg.reads_of_mask (congrFun hm.2.2 i) x y h.2 (h.attempt hr)⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨v, ho, hl, h1, h2, h3⟩ := products_reads E.p hk hw
    exact ⟨h1 x y h.2 (h.places ho hl), h2 x y h.2 (h.places ho hl), h3 x y h.2 (h.places ho hl)⟩
theorem preVals_reads (h : OnAttempts E s η x y) : (E.c ω).preVals s η vals k x = (E.c ω).preVals s η vals k y := by
  unfold Ctx.preVals
  split_ifs
  · refine List.map_congr_left fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := prods_reads h.first hz
    simp only [Form.ev, h1, h2, h3]
  · refine List.map_congr_left fun φ hφ => ?_
    have hφ : φ ∈ E.p.shows (E.p.step ω.H (E.p.keyAt E.u s) s η vals k) := hφ
    obtain ⟨op, hop, hr⟩ := Sg.shows_reads (s := s) (η := η) hφ
    obtain ⟨r, hr', hm⟩ := Sg.mem_step hop
    rw [Form.ev, Form.ev, hr r hm _ _ h.first.2 (h.first.attempt hr')]
theorem circuit_prods (p : Game.Setup L) (u : Public) (H H' : Bytes → Common.Out) :
    (p.circuit u H).prods s η vals k = (p.circuit u H').prods s η vals k := by
  show (p.whole u H).prods s η vals k = (p.whole u H').prods s η vals k
  rw [prods_eq, prods_eq]
  split_ifs
  exacts [Sg.prods_hash p H H' _, rfl]
theorem triple_lin (h : OnAttempts E s η x y) (t : ℕ) : let z := tripleAt (listOf (E.c ω) s η vals (.pre k)) t
    linL x z.1 = linL y z.1 ∧ linL x z.2.1 = linL y z.2.1 ∧ linL x z.2.2 = linL y z.2.2 := by
  intro z
  have hz : z = (0, 0, 0) ∨ z ∈ listOf (E.c ω) s η vals (.pre k) := by
    simp only [z, tripleAt, List.getD_eq_getElem?_getD]
    rcases h : (listOf (E.c ω) s η vals (.pre k))[t]? with _ | z
    · exact .inl rfl
    · exact .inr (List.mem_of_getElem? h)
  rcases hz with e | hz
  · rw [e]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 hz
    rw [← e]
    exact prods_reads h.first hw
theorem triple_reads (h : OnAttempts E s η x y) (t : ℕ) : let z := tripleAt (listOf (E.c ω) s η vals (.pre k)) t
    evL x z.1 = evL y z.1 ∧ evL x z.2.1 = evL y z.2.1 :=
  ⟨congrArg (· + _) (triple_lin (ω := ω) h t).1, congrArg (· + _) (triple_lin (ω := ω) h t).2.1⟩

end Gyre.Async.Coupling
