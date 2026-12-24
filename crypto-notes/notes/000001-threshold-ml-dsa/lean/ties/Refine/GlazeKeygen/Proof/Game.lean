import Refine.GlazeKeygen.Proof.Early
import Refine.GlazeKeygen.Proof.Points
import Refine.GlazeDealer.Proof.Game.Pieces
import Common.Tools.GaussMass
/-! # Shares, rests and the deal beside the game -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Finset
open Common (Pair)
open Refine.Glaze (IsListed Derives realScale pairs)
open Refine.Glaze.Play (Same checkRow)
open _root_.Glaze.Game (Row rows Party PieceSet Deal)
namespace Gm
variable {ρ : Row} {c : Class}

def pairHom : V →+ Pair := ⟨⟨pairOf, rfl⟩, fun _ _ => rfl⟩
theorem pair_sum {ι : Type} (s : Finset ι) (f : ι → V) : pairOf (∑ i ∈ s, f i) = ∑ i ∈ s, pairOf (f i) := map_sum pairHom f s
theorem mem_numbered {S : Finset (Party ρ)} {i : Party ρ} : i.val ∈ numbered S ↔ i ∈ S := mem_map' _
theorem card_numbered (S : Finset (Party ρ)) : #(numbered S) = #S := card_map _
theorem numbered_sub (S : Finset (Party ρ)) : numbered S ⊆ range ρ.N := fun x hx => by
  obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact mem_range.2 y.2
theorem numbered_inter (S U : Finset (Party ρ)) : numbered (S ∩ U) = numbered S ∩ numbered U := map_inter ..
theorem numbered_onto {H : Finset ℕ} (h : H ⊆ range ρ.N) : ∃ S : Finset (Party ρ), numbered S = H :=
  ⟨univ.filter (·.val ∈ H), by
    ext x
    simp only [numbered, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨_, a, b⟩ => b ▸ a, fun a => ⟨⟨x, mem_range.1 (h a)⟩, a, rfl⟩⟩⟩
theorem sum_sets {M : Type} [AddCommMonoid M] (p : Finset ℕ → Prop) [DecidablePred p] (F : Finset ℕ → M) :
    ∑ G : Finset (Party ρ) with p (numbered G), F (numbered G) = ∑ G ∈ powerset (range ρ.N) with p G, F G := by
  refine sum_bij (fun G _ => numbered G) (fun G h => mem_filter.2 ⟨mem_powerset.2 (numbered_sub G), (mem_filter.1 h).2⟩)
    (fun _ _ _ _ e => map_injective _ e) (fun H h => ?_) fun _ _ => rfl
  obtain ⟨S, rfl⟩ := numbered_onto (mem_powerset.1 (mem_filter.1 h).1)
  exact ⟨S, mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩, rfl⟩
theorem sum_pieces {M : Type} [AddCommMonoid M] (hN : ρ.N = c.N) (hT : ρ.T = c.T) (h1 : 1 ≤ c.T) (h2 : c.T ≤ c.N) (p : Finset ℕ → Prop) [DecidablePred p]
    (F : Finset ℕ → M) : ∑ U : PieceSet ρ with p (numbered U.1ᶜ), F (numbered U.1ᶜ) = ∑ H ∈ c.holders with p H, F H := by
  have card (U : Finset (Party ρ)) : #(numbered Uᶜ) = ρ.N - #U := by rw [card_numbered, card_compl, Fintype.card_fin]
  refine sum_bij (fun U _ => numbered U.1ᶜ) (fun U h => mem_filter.2 ⟨mem_powersetCard.2 ⟨hN ▸ numbered_sub _, ?_⟩, (mem_filter.1 h).2⟩)
    (fun _ _ _ _ e => Subtype.ext (compl_injective (map_injective _ e))) (fun H h => ?_) fun _ _ => rfl
  · rw [card, U.2, Class.m]; omega
  · obtain ⟨a, b⟩ := mem_powersetCard.1 (mem_filter.1 h).1
    obtain ⟨S, rfl⟩ := numbered_onto (hN ▸ a)
    have : #Sᶜ = ρ.T - 1 := by rw [card_compl, Fintype.card_fin, ← card_numbered, b, Class.m]; omega
    exact ⟨⟨Sᶜ, this⟩, mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 h).2⟩, by simp⟩

theorem polys_pair (x : V) : Glaze.Play.polys (pairOf x) = polysOf 11 x := by
  have : pairOf x = Glaze.Play.pairOf (polysOf 11 x) := by
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> have := e.2 <;>
      simp only [pairOf, Glaze.Play.pairOf, polysOf] <;>
      rw [list_at _ _ (by simp; omega), vec_at _ _ (Nat.mod_lt _ (by decide))] <;>
      simp only [List.getElem_map, List.getElem_range, Vector.getElem_ofFn] <;> congr 1 <;> omega
  rw [this, Glaze.Dealer.polys_pairOf (by simp [polysOf])]
/-- A rest that the check of a numbered row passes, passes the check of the game. -/
theorem passes (hρ : ρ ∈ rows) {r d} (hr : IsListed r) (D : Derives r d) (S : Same ρ r d) (x : Pair) {κ g}
    (ok : Glaze.Listed.check (Glaze.Listed.rowOf d) (Glaze.Play.polys x) ρ.D = .ok (κ, g)) (pos : 0 < ρ.D) : ρ.Passes x fun t => κ[t.val]! := by
  have eκ : κ = .ofFn (Glaze.Game.selfAdjoint fun t => κ[t.val]!) := by
    have := ok
    unfold Glaze.Listed.check at this
    dsimp only at this
    split_ifs at this
    rw [← (Prod.mk.inj (Except.ok.inj this)).1]
    exact Glaze.Dealer.adjoint_half _
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := S
  have fm : d.format = .MlDsa65 := D.format.1.trans s1
  have cell : d.cell.val = 8184 := by rw [D.format.2.2, s2]; rfl
  have v := D.variances
  have w := D.wide
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, s3, if_true, s4, s5, s6, cell] at v w
  have er : Glaze.KeyCheck.rowOf d = checkRow ρ d.half_b2.val := by
    simp only [Glaze.KeyCheck.rowOf, checkRow, fm, v, s8]; rfl
  have es : realScale d = ρ.scale := by rw [realScale, Row.scale, s7]; push_cast; ring
  have el : Glaze.Listed.rowOf d = ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ := by
    simp only [Glaze.Listed.rowOf, er, fm, w]; rfl
  obtain ⟨rin, n1, n2, -⟩ := Glaze.Listed.atRows r d (.inr hr) D
  obtain ⟨k1, -, -, pass⟩ := Glaze.Listed.passes _ _ _ _ g (realScale d) rin (by rw [el]; simp [Glaze.Play.polys, checkRow]) (by exact_mod_cast pos) ok n1 n2
  refine ⟨Glaze.Play.short_of (eκ ▸ k1), ?_⟩
  rw [← Glaze.Play.same_model ρ hρ d.half_b2.val _ x (Glaze.Dealer.flat_polys x) _ _ rfl, ← eκ, ← es]
  revert pass; generalize Glaze.Listed.rowOf d = z at el; subst el
  intro ⟨p1, p2, p3, p4, p5⟩
  have em : Glaze.Listed.model ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ (Glaze.Play.polys x) ρ.D κ (realScale d) =
      Glaze.KeyCheck.model (checkRow ρ d.half_b2.val) (Glaze.Play.polys x) ρ.D κ (realScale d)
        (max (1200 ^ 2 / (((checkRow ρ d.half_b2.val).v₂.1 : ℝ) / (checkRow ρ d.half_b2.val).v₂.2))
          (32 * 1183 ^ 2 / (((checkRow ρ d.half_b2.val).v₁.1 : ℝ) / (checkRow ρ d.half_b2.val).v₁.2))) := by
    refine Glaze.Play.checked_ext (A := Glaze.Listed.model ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ _ _ _ _)
      rfl rfl (funext fun j => ?_) rfl ?_ rfl
    · simp only [Glaze.Listed.model, Glaze.KeyCheck.model, ite_self]
    · simp only [Glaze.Listed.model, Glaze.KeyCheck.model]; rw [max_comm]; norm_num
  rw [em] at p1 p2 p3 p4 p5
  have e : (((checkRow ρ d.half_b2.val).tau : ℤ) : ℝ) = 49 ∧ (((checkRow ρ d.half_b2.val).spread : ℤ) : ℝ) / 100 = 44.76 := by norm_num [checkRow]
  rw [e.1, e.2] at p4 p5
  exact ⟨p1, p2, p3, p4, p5.trans (sub_le_sub_left (by norm_num) _)⟩

theorem mem_each {β : Type} : ∀ (n : ℕ) (f : Fin n → PMF β) (v : Fin n → β), (∀ i, v i ∈ (f i).support) → v ∈ (Common.each n f).support
  | 0, _, _, _ => (PMF.mem_support_pure_iff ..).2 (funext fun i => i.elim0)
  | n + 1, f, v, h => (PMF.mem_support_bind_iff ..).2 ⟨v 0, h 0, (PMF.mem_support_bind_iff ..).2
      ⟨fun i => v i.succ, mem_each n _ _ fun i => h i.succ, (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail v).symm⟩⟩
theorem mem_indep {ι β : Type} [Fintype ι] (p : ι → PMF β) (x : ι → β) (h : ∀ i, x i ∈ (p i).support) : x ∈ (Common.indep p).support :=
  (PMF.mem_support_map_iff ..).2 ⟨x ∘ (Fintype.equivFin ι).symm, mem_each _ _ _ fun _ => h _, by ext i; simp⟩
theorem mem_wide {a : ℝ} (h : 0 < a) (x : Pair) : x ∈ (Glaze.Game.wide a).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨x.1, mem_each _ _ _ fun _ => Common.Gauss.mem_support_gauss (by positivity) _ _, (PMF.mem_support_bind_iff ..).2
    ⟨x.2, mem_each _ _ _ fun _ => Common.Gauss.mem_support_gauss (by positivity) _ _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem row_numbers : ∀ ρ ∈ rows, ρ.T < ρ.N → (alphas (ρ.T, ρ.N)).map (fun a : ℕ => (a : ℚ) / 1000) = ρ.groups ++ [ρ.α] ∧
    ρ.α₀ = (if 13 ≤ ρ.T then some 100 else none) ∧ ρ.groups.length = ρ.N - ρ.T ∧ 0 < ρ.α ∧ ∀ a ∈ ρ.groups, 0 < a := by
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, alphas]
  norm_num

section
variable (hN : ρ.N = c.N) (hT : ρ.T = c.T) (h1 : 1 ≤ c.T) (h2 : c.T ≤ c.N) {k : Held} (hk : k.c = c) (u : V)
include hN hT h1 h2 hk
theorem share_is (i : Party ρ) (hi : k.i = i) (S) : (dealOf ρ k u).share S i = pairOf (k.share (numbered S)) := by
  have D : ρ.D = c.D := by simp only [Row.D, Class.D, Row.m, Class.m, hN, hT]
  rw [Held.share, hk, hi, pair_sum, ← sum_pieces hN hT h1 h2, Deal.share]
  refine sum_congr (filter_congr fun U _ => by rw [mem_numbered, mem_compl]) fun U _ => ?_
  rw [← numbered_inter, card_numbered, inter_comm, ← sdiff_eq_inter_compl, D]; rfl
theorem rest_is (d) (i : Party ρ) (hi : k.i = i) (S) : (rules ρ c d).rest (dealOf ρ k u) S i = pairOf (k.rest (numbered S)) := by
  have a : ((dealOf ρ k u).heldBy i).share S i = pairOf (k.share (numbered S)) := by
    rw [← share_is hN hT h1 h2 hk u i hi]
    exact sum_congr rfl fun U hU => by simp only [Deal.heldBy, if_neg (mem_filter.1 hU).2]
  have b : ∑ G with i ∈ G ∧ #G < c.m, c.beta #S #G (#(G ∩ S) - 1) • ((dealOf ρ k u).heldBy i).estimate G = pairOf (k.acc (numbered S)) := by
    rw [Held.acc, Held.groups, filter_filter, hk, hi, pair_sum, ← hN, ← sum_sets]
    refine sum_congr (filter_congr fun G _ => by rw [mem_numbered, card_numbered]; exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩) fun G hG => ?_
    obtain ⟨⟨g1, -⟩, g2⟩ := (mem_filter.1 hG).2
    rw [mem_numbered] at g1
    rw [card_numbered] at g2
    simp only [Deal.heldBy, dealOf, g1, true_or, if_true, if_neg (ne_empty_of_mem g1), hk, g2, ← numbered_inter, card_numbered]
    rfl
  simp only [Glaze.Game.Dealer.rest, rules, a, b]
  subst hk
  rfl
theorem drawn (hρ : ρ ∈ rows) (lt : c.T < c.N) (hu : ¬ c.Recentred → u = 0) : dealOf ρ k u ∈ (Glaze.Game.deal ρ).support := by
  obtain ⟨-, e0, len, p1, p2⟩ := row_numbers ρ hρ (by omega)
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, mem_indep _ _ fun _ => mem_wide (by exact_mod_cast p1) _, (PMF.mem_support_bind_iff ..).2
    ⟨_, mem_indep _ _ fun G => ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  cases n : ρ.noise G with
  | none =>
    refine (PMF.mem_support_pure_iff ..).2 ?_
    unfold Row.noise at n
    show pairOf (if G = ∅ then u else if #G < k.c.m then k.estimate (numbered G) else 0) = 0
    split_ifs at n ⊢ with a b
    · rw [hu fun r => by rw [e0, if_pos (hT ▸ r)] at n; cases n]; rfl
    · rw [List.getElem?_eq_none_iff, len] at n
      have := card_pos.2 (nonempty_iff_ne_empty.2 a)
      rw [hk, Class.m] at b; omega
    · rfl
  | some a =>
    have pos : 0 < a := by
      unfold Row.noise at n
      split_ifs at n
      · rw [e0] at n; split_ifs at n; cases n; norm_num
      · exact p2 a (List.mem_of_getElem? n)
    exact (PMF.mem_support_map_iff ..).2 ⟨_ - _, mem_wide (by exact_mod_cast pos) _, add_sub_cancel _ _⟩
end
end Gm
open Gm

theorem inGame : InGame := by
  intro rs sets c hc r hr ρ hρ same hN hT
  have F := facts hc
  obtain ⟨t5, lt, n25, -, d1, -, -⟩ := F.sizes
  obtain ⟨l, ed, ef, -⟩ := F.rows r hr
  obtain ⟨d, e', D, -⟩ := spec_imp_exists (Glaze.Wide.rowsHold.1 r.1 l)
  obtain rfl : d = r.2 := by simpa using e'.symm.trans ed
  have eD : ρ.D = c.D := by simp only [Row.D, Class.D, Row.m, Class.m, hN, hT]
  have f65 : c.first.format = .MlDsa65 := ef ▸ same.1
  have p11 : c.polys = 11 := by simp only [Class.polys, Class.par, f65]; rfl
  obtain ⟨n1, n2, -⟩ := row_numbers ρ hρ (by omega)
  refine ⟨?_, by rw [← hN, ← hT, n1], by rw [n2, hT]; exact if_congr Iff.rfl rfl rfl, fun x pass S hS hl i hi => ?_,
    fun k u i S hk ei _ => ⟨share_is hN hT (by omega) lt.le hk u i ei S, rest_is hN hT (by omega) lt.le hk u _ i ei S⟩, fun C h hC hd e sent => ?_⟩
  · have all : ∀ κ ∈ kinds, κ.l = 5 → κ.w = [7200, 1475] := by decide
    obtain ⟨r₀, m₀, e₀⟩ := first_mem hc
    have := all _ (kind_mem (F.rows r₀ m₀).1 (by rw [e₀]; exact lt)) (by rw [kindOf, e₀, f65]; rfl)
    rwa [kindOf, e₀] at this
  · have ok := pass S hS hl i hi
    change (Glaze.Listed.check _ (Glaze.Play.polys ((rules ρ c r.2).rest x S i)) _).isOk at ok
    generalize (rules ρ c r.2).rest x S i = y at ok ⊢
    cases e : Glaze.Listed.check (Glaze.Listed.rowOf r.2) (Glaze.Play.polys y) ρ.D with
    | error _ => rw [e] at ok; cases ok
    | ok z =>
      have : (rules ρ c r.2).shape y = fun t => z.1[t.val]! := by simp only [rules, e]
      show ρ.Passes y ((rules ρ c r.2).shape y)
      rw [this]; exact passes hρ l D same y e (eD ▸ d1)
  · subst e
    have A := after hC hd 2 (by norm_num) fun m hm => sent m (by omega)
    have w0 : (h.world 0).c = h.s.c := (A.fixed 0 (by omega)).2.1
    refine ⟨drawn (k := h.world 0) hN hT (by omega) lt.le w0 h.centre hρ lt fun n => if_neg n, fun S hS hl i hi => ?_, ?_⟩
    · have hi' : i.val < h.s.c.N := hN ▸ i.2
      obtain ⟨-, ec, ei, -⟩ := A.fixed i hi'
      obtain ⟨s1, s2⟩ := A.seeds (by norm_num) i hi'
      obtain ⟨-, t1, ck, -⟩ := A.tossed le_rfl i hi'
      have s0 := (A.seeds (by norm_num) 0 (by omega)).1
      have t0 := (A.tossed le_rfl 0 (by omega)).2.1
      have cg := Held.congr (k := (h.run 2 i).k) (k' := h.world i) (ec ▸ n25) ⟨w0.trans ec.symm, s0.trans s1.symm, by
        show (h.run 2 0).k.salt = _; rw [t0, t1, s0, s1], ei.symm⟩ fun H hH => (s2 H hH).1.symm
      have := ck.2 (numbered S) (ec ▸ hl) (by rw [ei]; exact mem_numbered.2 hi) r (ec ▸ hr) (by rw [card_numbered, hS]; exact same.2.2.2.1)
      change (Glaze.Listed.check _ (Glaze.Play.polys ((rules ρ h.s.c r.2).rest (dealOf ρ (h.world i) h.centre) S i)) _).isOk
      rw [rest_is hN hT (by omega) lt.le (k := h.world i) w0 _ _ i rfl, polys_pair, (cg.2.2.2.2.2.1 _).2, eD]
      rwa [ec, p11] at this
    · have := sum_pieces hN hT (by omega) lt.le (fun _ => True) (h.world 0).value
      simp only [filter_true] at this
      rw [Deal.secret, show pairOf (h.key - h.centre) = pairOf h.key - pairOf h.centre from map_sub pairHom .., Honest.key, ← this, pair_sum]
      simp [dealOf]

end Refine.GlazeKeygen
