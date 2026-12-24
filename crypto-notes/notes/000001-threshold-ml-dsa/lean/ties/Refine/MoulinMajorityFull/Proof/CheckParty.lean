import Refine.MoulinMajorityFull.Proof.CheckFlow
import Refine.MoulinMajorityFull.Proof.CheckSteps
open _root_.Rust Moulin MoulinMajority moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Classical
open Common (Bytes)
open MoulinMajority.Byte
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} (P : Plan) (t : MoulinMajority.Task G) (i : Party G) (seen : List OpenedRelation) (o : PartyState G)

structure Fits : Prop where
  (sized : Sized P) (two : 2 * P.k1 - 2 ≤ 6400) (four : 2 * P.k2 ≤ 6400)
  (count : (P.count t false).1 = P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2)
def Left (x : dealt.Points) : Prop :=
  Tab IsP x.kept.val (P.kept + 8) (fun k => (P.points t i o true k).1) ∧
  Tab IsQ x.kept_q.val (P.keptModQ + 16) (fun k => (P.points t i o true k).2) ∧
  if i ∈ t.dealers then Tab IsP x.plain.val (32 + 16 * P.k1 + 16 * P.k2) (own P t i o) ∧
    Tab IsQ x.plain_q.val 16 fun k => (P.points t i o false k).2 else x.plain.val = []
def Weighs (prog : program.Program) : Prop := i ∈ t.dealers →
  program.Program.plain prog ⦃ s => Tab IsP s.val (P.signs + P.masks) fun k => (P.points t i o false k).1 ⦄ ∧
  ∀ r ρ, Is4 r ρ → ∃ ys, (∀ n, (combined (P.eval t i o) ρ seen).y n = algebraMap Moulin.Fp E4 (ys n)) ∧
    ∀ len : Usize, len.val = P.k1 * P.k2 → program.Program.weigh prog r len ⦃ w =>
      Tab Is4 w.1.val (P.k1 * P.k2) (combined (P.eval t i o) ρ seen).x ∧ Tab IsP w.2.1.val (P.k1 * P.k2) ys ∧
        Tab Is4 w.2.2.val 1 fun _ => (combined (P.eval t i o) ρ seen).z ⦄
def Pads (link1 : link.Link) (n : ℕ) : Prop := i ∈ t.dealers → ∀ w count y, count ≤ 51200 → Tab IsP w.val count y →
  engine.padded link1 w ⦃ d => bytes d.val = MoulinMajority.pack [(false, count)] (o.padded t i n count y) ⦄
def Dealers (d : alloc.vec.Vec U8) (f : Form) (v : Vals) : Prop := bytes d.val = if i ∈ t.dealers then MoulinMajority.pack f v else []
variable (r₀ : E4 × MoulinMajority.Kq)
def keptOf : Bytes := MoulinMajority.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true))
def plainOf : Bytes := MoulinMajority.pack [(false, 8)] (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))
def After (T : Plan → check.Check → (ℕ → Moulin.Fp) → Pairs → Bytes → Bytes → Prop) (c : check.Check) (cl : Pairs) : Prop :=
  if i ∈ t.dealers then T P c (own P t i o) cl (keptOf P t i o r₀) (plainOf P t i o r₀)
  else c.points.plain.val = [] ∧ bytes c.kept_fits.val = keptOf P t i o r₀
variable {P t i seen o r₀} {c : check.Check} (hP : Fits P t)

omit X in
theorem new_spec (p : Usize) (x : dealt.Points) : check.Check.new p x ⦃ c => c.products = p ∧ c.points = x ∧ c.x.val = [] ∧
    c.y.val = [] ∧ c.folded_x.val = [] ∧ c.folded_y.val = [] ∧ c.z.val = [] ∧ c.kept_fits.val = [] ∧ c.plain_fit.val = [] ⦄ := by
  unfold check.Check.new; step*
omit X in
theorem listed_first (h : Left P t i o c.points) : check.Check.listed c 0#usize ⦃ d => Dealers t i d [(false, 8), (true, 16)]
    (narrow (quadAt (own P t i o) 0, (wide (P.points t i o false)).2)) ⦄ := by
  have h := h.2.2
  unfold Dealers
  split_ifs at h ⊢
  · refine spec_mono (listed_coin c h.1 (by omega) 0#usize (by decide) fun _ => ⟨h.2, le_rfl⟩) fun r e => ?_
    rw [e, show (0#usize).val = 0 from rfl, if_pos rfl, wide]
  · exact spec_mono (listed_other c h _) fun r e => by rw [e]; rfl
omit X in
theorem listed_later {T} (hT : ∀ {c ch cl a b}, T P c ch cl a b → Deals P c ch) {cl : Pairs} (h : After P t i o r₀ T c cl) (k : Usize)
    (h0 : k.val ≠ 0) (h3 : k.val < 3) :
    check.Check.listed c k ⦃ d => Dealers t i d [(false, 8)] (narrow (quadAt (own P t i o) (8 * k.val), 0)) ⦄ := by
  unfold After at h; unfold Dealers
  split_ifs at h ⊢
  · refine spec_mono (listed_coin c (hT h).2 (by omega) k h3 (m := 0) (g := 0) fun e => absurd e h0) fun r e => ?_
    rw [e, if_neg h0]; exact pack_congr _ _ _ (fun _ _ => rfl) fun i hi => absurd hi (Nat.not_lt_zero i)
  · exact spec_mono (listed_other c h.1 _) fun r e => by rw [e]; rfl
include hP
theorem first_party (laws : ring.HeldLaws X) {link1 : link.Link} {prog : program.Program} {n : ℕ} (hp : c.products.val = P.products)
    (h : Left P t i o c.points) (hw : Weighs P t i seen o prog) (pad : Pads t i o link1 n) {r : Kp} {rq : field.Kq}
    (hr : Is4 r r₀.1) (hq : Is8 rq r₀.2) : check.Check.first c link1 (r, rq) prog ⦃ w =>
      Dealers t i w.1 [(false, 16 * P.k1 - 16)] (o.padded t i n (16 * P.k1 - 16) (flatten (P.second.masked (claim1 P t i seen r₀ o)
        fun m => quadAt (own P t i o) (24 + 8 * m)))) ∧ After P t i o r₀ First w.2 (claim1 P t i seen r₀ o) ⦄ := by
  obtain ⟨h1, h2, h⟩ := h
  unfold Dealers After
  split_ifs at h ⊢ with hd
  · obtain ⟨hpl, hw⟩ := hw hd
    obtain ⟨ys, hy, hw⟩ := hw r _ hr
    have := hP.two
    have e : (P.count t false).1 - 8 = P.signs + P.masks + (24 + 16 * P.k1 + 16 * P.k2) := by rw [hP.count]; omega
    rw [plainOf, e]
    exact first_spec laws hP.sized link1 prog hr hq ⟨h1, h2⟩ ⟨hp, h.1⟩ (fun _ => rfl) hpl hw (fun n _ => hy n)
      fun w hw => pad hd w _ _ (by omega) hw
  · exact spec_mono (first_other link1 prog hr hq ⟨h1, h2⟩ h) fun w e => ⟨by rw [e.1]; rfl, e.2⟩
theorem second_party {link1 : link.Link} {n : ℕ} (h : After P t i o r₀ First c (claim1 P t i seen r₀ o)) (pad : Pads t i o link1 n)
    {sums : Slice field.Fp} {rc : Broadcast G} (hs : Tab IsP sums.val (16 * P.k1 - 16) fun k => (rc.sum k).1) {r : Kp} {r₁ : E4}
    (hr : Is4 r r₁) : check.Check.second c link1 sums r ⦃ w =>
      Dealers t i w.1 [(false, 16 * P.k2)] (o.padded t i n (16 * P.k2) (flatten (P.fourth.masked (claim3 P t i seen r₀ (sumsOf rc) r₁ o)
        fun m => quadAt (own P t i o) (16 * P.k1 + 24 + 8 * m)))) ∧
      After P t i o r₀ Second w.2 (claim3 P t i seen r₀ (sumsOf rc) r₁ o) ⦄ := by
  unfold Dealers; unfold After at h ⊢
  split_ifs at h ⊢ with hd
  · have := hP.four
    exact second_spec hP.sized link1 h hs (fun m hm => by rw [nth, dif_pos (hm.trans_le hP.two)]; rfl) hr rfl
      fun w hw => pad hd w _ _ (by omega) hw
  · exact spec_mono (second_other link1 sums r h.1) fun w e => ⟨by rw [e.1]; rfl, e.2 ▸ h⟩
omit X in
theorem last_party {τ₂ : Sums} {r₁ : E4} (h : After P t i o r₀ Second c (claim3 P t i seen r₀ τ₂ r₁ o)) {sums : Slice field.Fp}
    {rc : Broadcast G} (hs : Tab IsP sums.val (16 * P.k2) fun k => (rc.sum k).1) {r : Kp} {r₂ : E4} (hr : Is4 r r₂) :
    check.Check.last c sums r ⦃ d => bytes d.val = MoulinMajority.pack ([(false, 8), (true, 16)] ++ if i ∈ t.dealers then [(false, 24), (false, 8)] else [])
      (gateOf P t i seen r₀ τ₂ r₁ (sumsOf rc) r₂ o) ⦄ := by
  unfold After at h
  split_ifs at h ⊢ with hd
  · refine spec_mono (last_spec hP.sized h (pack_length _ _) (pack_length _ _) hs (τ := sumsOf rc)
      (fun m hm => by rw [nth, dif_pos (hm.trans_le hP.four)]; rfl) hr rfl) fun d e => ?_
    rw [e, keptOf, plainOf]; exact (gate_dealer P i seen r₀ τ₂ r₁ (sumsOf rc) r₂ o hd).symm
  · exact spec_mono (last_other sums r h.1) fun d e => by rw [e, h.2]; exact (gate_other P i seen r₀ τ₂ r₁ (sumsOf rc) r₂ o).symm
end Refine.MoulinMajorityFull.Check
