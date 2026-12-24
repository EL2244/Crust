import Glaze.Game.Proof.RimeKeys.SingleLayers
import Glaze.Game.Statement.RimeKeysClaims
import Glaze.Game.Proof.Generated.PickTop
import Common.Tools.Renyi
/-! # One shifted key at `T = N`: the mean over the open pieces, and the end at lattice problems -/
noncomputable section
namespace Glaze.Game.RimeKeys.One
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image
open scoped ENNReal
open Generated hiding lattices Ready
open Generated.On Generated.Join.On Generated.Ending
variable {Γ : Setting} {n : Numbers} {U : PieceSet Γ.ρ} {j : Party Γ.ρ}

/-- A concave bound holds at the mean. -/
theorem jensen {O : Type} (μ : PMF O) {F X : O → ℝ≥0∞} (one : ∀ o, X o ≤ 1) (fin : ∀ o, F o ≠ ⊤) {a b c e θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h0 : 0 < θ) (h1 : θ ≤ 1) (h : ∀ o ∈ μ.support, (F o).toReal ≤ a + b * (c * ((X o).toReal + e)) ^ θ) :
    (mean μ F).toReal ≤ a + b * (c * ((mean μ X).toReal + e)) ^ θ := by
  have lift {x : ℝ≥0∞} (hx : x ≤ 1) : ENNReal.ofReal (a + b * (c * (x.toReal + e)) ^ θ) =
      .ofReal a + .ofReal b * (.ofReal c * (x + .ofReal e)) ^ θ := by
    rw [ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul hb, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) h0.le, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_add ENNReal.toReal_nonneg he, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [lift (mean_le_one _ one)]
  refine (mean_mono _ fun o ho => ((ENNReal.le_ofReal_iff_toReal_le (fin o) (by positivity)).2 (h o ho)).trans_eq (lift (one o))).trans ?_
  simp only [add_comm (ENNReal.ofReal a)]
  rw [mean_add_const, mean_mul]
  gcongr
  refine (mean_rpow_le _ _ h0 h1).trans_eq ?_
  rw [mean_mul, mean_add_const]

/-! ## The deal at `T = N` -/
variable (sq : Γ.ρ.T = Γ.ρ.N) (hj : j ∉ U.1)
include sq hj
theorem compl_eq : U.1ᶜ = {j} := by
  have pos : 0 < Γ.ρ.N := j.pos
  have c : #U.1ᶜ = 1 := by rw [card_compl, U.2, Fintype.card_fin]; omega
  obtain ⟨a, e⟩ := card_eq_one.1 c
  have := mem_compl.2 hj
  rw [e, mem_singleton] at this
  rw [e, this]
theorem eq_of_not_mem {V : PieceSet Γ.ρ} (h : j ∉ V.1) : V = U :=
  Subtype.ext (compl_injective ((compl_eq sq h).trans (compl_eq sq hj).symm))
theorem piece_at (o : Pieces Γ.ρ) (s : Pair) : (Pieces.deal (update o j (some s))).piece U = s := by
  simp [Pieces.deal, dealOf, compl_eq sq hj]
theorem seen_eq {o : Pieces Γ.ρ} (ho : o j = some 0) (s : Pair) : let d := Pieces.deal (update o j (some s))
    (⟨update d.piece U 0, d.estimate⟩ : Deal Γ.ρ) = o.deal := by
  refine congrArg (Deal.mk · 0) (funext fun V => ?_)
  by_cases e : V = U
  · subst e; simp [compl_eq sq hj, ho]
  · rw [update_of_ne e]
    refine sum_congr rfl fun i hi => ?_
    exact congrArg (Option.getD · 0) (update_of_ne (fun c : i = j => e (eq_of_not_mem sq hj (c ▸ mem_compl.1 hi))) ..)
theorem clear_of (cut : ∀ S i e, Γ.Δ.cut S i e = 0) {test : Pair → Prop} (d : Deal Γ.ρ) (h : test (d.piece U)) (i) (hi : i ∉ U.1) : Clear Γ.Δ test d i := by
  intro S card _ _
  obtain rfl : i = j := mem_singleton.1 (compl_eq sq hj ▸ mem_compl.2 hi)
  obtain rfl : S = univ := eq_univ_of_card _ (by rw [card, sq, Fintype.card_fin])
  have D : Γ.ρ.D = 1 := by simp [Row.D, Row.m, sq]
  have e : Γ.Δ.rest d univ i = d.piece U := by
    rw [Dealer.rest, cut, sub_zero, Deal.share, sum_eq_single U (fun V hV ne => absurd (eq_of_not_mem sq hj (mem_filter.1 hV).2) ne) (by simp [hj])]
    simp [Deal.heldBy, hj, D, ← compl_eq_univ_sdiff, compl_eq sq hj]
  rwa [e]

/-- The deals with the open pieces `o`. -/
def around (j : Party Γ.ρ) (o : Pieces Γ.ρ) : PMF (Deal Γ.ρ) := (gauss₂ 7.2 1.475).map fun s => Pieces.deal (update o j (some s))
theorem seen_around {o : Pieces Γ.ρ} (ho : o j = some 0) :
    seenOn (around j o) U = (gauss₂ 7.2 1.475).map fun s => (o.deal, s + o.deal.secret) := by
  simp only [seenOn, keyedOn, around, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun s => Prod.ext (seen_eq sq hj ho s) ?_)
  show Deal.secret _ = _
  rw [Deal.secret_split _ U, seen_eq sq hj ho s, piece_at sq hj]
theorem single_eq (test C Qr δ A) : single test C j n Qr δ A = (mean (δ.map (update · j (some 0))) fun o => (world₃ Γ).env.law
    (lateOn (around j o) (model₃ Γ n.Qa n.Qs Qr) C begun₃ ((model₃ Γ n.Qa n.Qs Qr).unapproved 0) (fun d => test (d.piece U)) (A o)) True).toReal := by
  refine congrArg ENNReal.toReal ?_
  simp only [lateOn, Pick.law_draw, making, drawing, around, mean_bind', mean_pure', mean_map]
  rw [mean_comm δ]
  refine (mean_comm ..).trans (mean_congr _ fun a _ => (mean_comm ..).trans (mean_congr _ fun o _ => mean_congr _ fun s _ => mean_congr _ fun K _ => ?_))
  simp only [shown, Made.drawn, update_idem, update_self, Option.map_some, piece_at sq hj]
  refine congrArg (fun f => Env.law _ (_ >>= f) True) (funext fun ⟨f, g⟩ => ?_)
  cases g
  · exact congrArg Prog.ret (propext ⟨And.left, False.elim⟩)
  · rfl

/-! ## The end -/
theorem ends (δ : PMF (Pieces Γ.ρ)) {B : Pieces Γ.ρ → Forger Γ} {Z N}
    (same : ∀ o, ∃ A', ∀ d a key, (B o d a key).Same (forgerLate (Γ.test U Z) shift N A' d a key)) :
    (mean (δ.map (update · j (some 0))) fun o => .ofReal (keyOnlyLate (seenOn (around j o) U) (B o))).toReal ≤ lattices j δ B := by
  set known : PMF (Pieces Γ.ρ) := δ.map (update · j (some 0)) with hk
  let go (o : Pieces Γ.ρ) (a : Rho × Mat) (t : Common.Vec 6 Fq) : P Prop := B o o.deal a (fun w => t + image a.2 (o.deal.secret - w)) >>= judge
  have real : (mean known fun o => .ofReal (keyOnlyLate (seenOn (around j o) U) (B o))).toReal = World.rom.env.Pr (do
      let a ← World.rom.matrix; let s ← sample (gauss₂ 7.2 1.475); let o ← sample known; go o a (image a.2 s)) := by
    have e : World.rom.env.Pr (do let a ← World.rom.matrix; let s ← sample (gauss₂ 7.2 1.475); let o ← sample known; go o a (image a.2 s)) =
        World.rom.env.Pr (do let o ← sample known; let a ← World.rom.matrix; let s ← sample (gauss₂ 7.2 1.475); go o a (image a.2 s)) :=
      Prog.Same.pr ((Prog.Same.right _ fun a => Prog.Same.sample_swap _ _ _).trans (Prog.Same.sample_swap _ _ _)) _
    rw [e]
    refine congrArg ENNReal.toReal (Eq.trans (mean_congr _ fun o ho => ?_) (Pick.law_draw ..).symm)
    obtain ⟨o', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rw [seen_around sq hj (update_self ..), keyOnlyLate, ← World.rom_pr]
    refine (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).trans <| congrArg (fun p : PMF Prop => p True) (Prog.Same.env_law (.right _ fun a => (Prog.Same.sample_map _ _ _).trans (.of_eq ?_)) _)
    simp only [add_sub_assoc, image_add]; rfl
  have ideal : World.rom.env.Pr (do let a ← World.rom.matrix; let t ← sample (Common.unif _); let o ← sample known; go o a t) ≤
      World.rom.stmsis65 (solving known fun o k => (·.2) <$> B o o.deal k.1 fun _ => k.2) := by
    have h := (Proof.ends _ fun o k => (·.2) <$> B o (Pieces.deal o) k.1 fun _ => k.2).1 (known.map (·, 0))
    rw [show (known.map fun o => (o, (0 : Pair))).map (·.1) = known from (PMF.map_comp ..).trans (PMF.map_id _), decides] at h
    have cut {x y z : ℝ} (h : x ≤ x - y + z) : y ≤ z := by linarith
    refine le_trans ?_ (cut h)
    refine (World.rom_pr _).trans_le <| pr_below (.right _ fun a => .trans (.of_same (Prog.Same.sample_swap _ _ _)) (.trans (.right _ fun o => ?_)
      (.of_same (Prog.Same.sample_map _ _ _).symm)))
    obtain ⟨A', e⟩ := same o
    exact uniform_below (T := Γ.test U Z) e o.deal a _
  rw [real, lattices, World.mlwe, lwe]
  exact le_add_of_sub_left_le (le_of_eq_of_le (sub_sub_cancel ..) ideal)
omit sq hj

theorem small_nonneg (n : Numbers) (m : ℕ) (es : 0 ≤ Numbers.es) (tl : 0 ≤ n.tail) (fl : 0 ≤ n.fail) (lg : 0 ≤ n.long) : 0 ≤ n.small m := by
  have : 0 ≤ freshTerm (n.figures m) n.counts n.calls n.moves := by
    unfold freshTerm
    generalize n.calls = a, n.moves = b, n.counts = c
    exact div_nonneg (mul_nonneg (by positivity) es) (pow_nonneg zero_le_two _)
  unfold Numbers.small
  generalize freshTerm _ _ _ _ = y at this ⊢
  generalize n.calls = a
  positivity
theorem _root_.Glaze.Game.RimeKeys.singleHolds : Single := by
  intro Γ test C j n Qr U δ A rd sub hj cnt
  obtain ⟨row, sq, cut⟩ := rd.row
  obtain ⟨⟨z, t, f, l, α⟩, qa, qs, l₁, l₂, q, r⟩ := rd.caps.1
  have fit : Fitting Γ n.extracted.realized := ⟨row, by rw [z, t, f, l]; exact Qty.figured _ rd.rotation _ row, rd.covers,
    by rw [α]; norm_num, by rw [α]; norm_num, lt_of_lt_of_le (by norm_num) l₁⟩
  have lay (o) := layers (around j o) (ok := fun d => test (d.piece U)) Qr j fit rd.rotation
    ⟨fun S i e u => by rw [cut, cut], rd.check⟩ rd.caps.2.2 (clear_of sq hj cut) sub (cnt o)
  refine ⟨?_, fun o d a key => let ⟨_, h⟩ := (lay o).2; (h d a key).2⟩
  have up := ends sq hj δ (B := fun o => solver' C n Qr U j (A o)) fun o => let ⟨A', h⟩ := (lay o).2; ⟨A', fun d a key => (h d a key).1⟩
  set x := (mean (δ.map (update · j (some 0))) fun o => ENNReal.ofReal (keyOnlyLate (seenOn (around j o) U) (solver' C n Qr U j (A o)))).toReal
  have mid : single test C j n Qr δ A ≤ proofLoss n Γ.ρ.N + poolLoss n.extracted Qr Γ.ρ.N + n.extracted.realized.bound Γ.ρ.m x := by
    have es : 0 ≤ Numbers.es := zero_le_one.trans Prem.one_le_es
    obtain ⟨Z, tl, fl, lg⟩ := fit.chances.ranges
    have sp := fit.covers.1
    have R : 0 ≤ n.extracted.realized.R := zero_le_one.trans r
    have loop : 0 ≤ loopFactor (n.extracted.realized.figures Γ.ρ.m) n.extracted.realized.L :=
      div_nonneg (pow_nonneg es _) (sub_nonneg.2 (exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n.extracted.realized.L; linarith)))
    have small := small_nonneg n.extracted.realized Γ.ρ.m es tl fl lg
    have p₁ : 0 ≤ proofLoss n Γ.ρ.N := by unfold proofLoss argumentLoss; generalize argumentCalls _ _ _ = k; positivity
    have p₂ : 0 ≤ poolLoss n.extracted Qr Γ.ρ.N := by generalize n.extracted = k; unfold poolLoss; generalize prime = P; positivity
    rw [single_eq sq hj, Numbers.bound, ← add_assoc, add_assoc x]
    refine jensen _ (fun o => ENNReal.ofReal_le_one.2 ?_) (fun o => PMF.apply_ne_top _ _) (by positivity)
      (mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans Z) (pow_nonneg es _)) _) (exp_pos _).le) (mul_nonneg (pow_nonneg loop _) R)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) sp) (div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)))
      (by rw [α]; norm_num) (by rw [α]; norm_num) fun o _ => ?_
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one ..)
    · rw [ENNReal.toReal_ofReal (by exact ENNReal.toReal_nonneg), ← add_assoc (keyOnlyLate _ _), add_assoc (_ + _) (Numbers.small ..)]
      exact (lay o).1
  have m : Γ.ρ.m ≤ 7 := (by decide : ∀ ρ ∈ rows, ρ.m ≤ 7) _ row
  have read := Qty.reading n.extracted.realized Γ.ρ.m x rd.caps.1 m ENNReal.toReal_nonneg rd.covers.1
  rw [show n.extracted.realized.Qa = n.Qa from rfl, show n.extracted.realized.spill = n.spill from rfl] at read
  have R0 : (0 : ℝ) ≤ 2 ^ (0.47 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans r)
  have mx := mul_le_mul_of_nonneg_left (max_le_max_left (2⁻¹ ^ 192 : ℝ) (add_le_add_left (add_le_add_left up (n.Qa * n.spill))
    ((n.extracted.realized.calls + 2 ^ 102) ^ 2 / 2 ^ 513))) R0
  have sp : (Join.unlisted Γ).Specified n := ⟨row, rd.rotation, ⟨fun _ _ _ _ l => l.elim, by
    rw [rd.caps.2.2, mul_one, show {d | (Join.unlisted Γ).Δ.pass d} = Set.univ from rfl, PMF.toOuterMeasure_apply]; simp⟩, rd.covers, rd.caps.1⟩
  refine le_trans ?_ (in_print sp rd.caps.2.1 Qr _)
  exact mid.trans ((add_le_add_right (read.trans (add_le_add_right mx _)) _).trans_eq (by simp only [Join.unlisted]; ring))

end Glaze.Game.RimeKeys.One
