import Refine.MoulinUnaided.Proof.Program.Follow
import Refine.MoulinUnaided.Proof.Program.Placement
/-! # The layout's answers, the start of a program, and what is kept in the statement's terms -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.Moulin.Engine (Form Var)

variable {k : Kind} {h : Holder} {L : layout.Layout} {p p' : program.Program} {c d : ℕ} {V : View}
theorem place_div (x : Fin 192 × Moulin.Engine.Cell) : place k (.inr x) / 16384 = k.cts + x.1.val := by
  have := x.2.2; simp only [place]; omega
theorem mem_shownOf {x} : place k (.inr x) ∈ shownOf k ↔ x ∈ shownSlots k := by
  refine ⟨fun h => ?_, fun h => List.mem_map_of_mem h⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 h
  have a := y.2.2; have b := x.2.2
  simp only [place] at e
  rwa [show x = y from Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))]
theorem filter_ranges (l : List (core.ops.range.Range Usize)) (j : ℕ)
    (hl : ∀ r ∈ l, r.start.val < r.end.val ∧ r.start.val / 16384 = (r.end.val - 1) / 16384) :
    ((l.filter fun r => r.start.val / 16384 = j).flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)) =
      (l.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)).filter fun a => a / 16384 = j := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨h1, h2⟩ := hl r (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.filter_append, ← ih fun r hr => hl r (List.mem_cons_of_mem _ hr), List.filter_cons]
    split_ifs with e
    · rw [List.flatMap_cons, (List.filter_eq_self (l := List.range' _ _)).2 fun a ha => by
        have := List.mem_range'_1.1 ha; simp only [decide_eq_true_eq] at e ⊢; omega]
    · rw [(List.filter_eq_nil_iff (l := List.range' _ _)).2 fun a ha => by
        have := List.mem_range'_1.1 ha; simp only [decide_eq_true_eq] at e ⊢; omega, List.nil_append]

theorem unlisted_listed {ι : Type} [Fintype ι] (f : ι → Fp) : unlisted (listed f) = f := by
  funext i
  rw [unlisted, listed, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp
theorem map_listed {ι α β : Type} [Fintype ι] (f : ι → α) (g : α → β) : (listed f).map g = listed (g ∘ f) := by
  rw [listed, List.map_ofFn]; rfl
attribute [local irreducible] listed unlisted
theorem told_outs : told (V.outs (placing V.k)) = V.sh := unlisted_listed V.sh
theorem kept_outs (hk : V.k.Valid) (x) : MoulinUnaided.kept h (V.outs (placing V.k)) x = ev V.k (V.held x) (baseOf V.k h) := by
  rw [← share_form hk, MoulinUnaided.kept, View.outs, map_listed, unlisted_listed]
  rfl
theorem rows_ext {n w : ℕ} {A B : RowsOf n w} (a : ∀ r, A.key r = B.key r) (b : ∀ r i, A.mask r i = B.mask r i)
    (c : ∀ r i, A.tie r i = B.tie r i) (d : ∀ r i, A.mac r i = B.mac r i) : A = B := by
  cases A; cases B
  congr 1
  exacts [funext a, funext₂ b, funext₂ c, funext₂ d]
theorem rows_eq (hk : V.k.Valid) {n w : ℕ} {ρ : Fin n → RowId} (hw : ∀ r, w = (ρ r).size) {ρ' : ℕ → RowId} (vals)
    (e : ∀ r : Fin n, ρ' r = ρ r) (ne : ∀ r, ρ r ≠ .tag) :
    rowsAt V ⟨vals, baseOf V.k h⟩ n w ρ' = rowsOf h (V.outs (placing V.k)) w ρ hw := by
  have ix (r) (i : Fin w) : Fin.ofNat (ρ r).size i = i.cast (hw r) := Fin.ext (Nat.mod_eq_of_lt (hw r ▸ i.2))
  refine rows_ext (fun r => ?_) (fun r i => ?_) (fun r i => ?_) fun r i => ?_ <;>
    simp only [rowsAt, rowsOf, kept_outs hk, told_outs, View.held, if_neg (ne r), maskAt, ← ix]
  iterate 3 rw [e r]
  exact congrArg (fun y : RowId => coords.symm fun l => ev V.k (V.rowProd y l (.ofNat _ i)) (baseOf V.k h)) (e r)
theorem stores_as {n w : ℕ} {ρ : Fin n → RowId} {hw : ∀ r, w = (ρ r).size} {ρ' : ℕ → RowId} {vals x least}
    (a : Stores x least (rowsAt V ⟨vals, baseOf V.k h⟩ n w ρ')) (hk : V.k.Valid) (e : ∀ r : Fin n, ρ' r = ρ r)
    (ne : ∀ r, ρ r ≠ .tag) : Stores x least (rowsOf h (V.outs (placing V.k)) w ρ hw) := rows_eq hk hw vals e ne ▸ a
theorem Fps.below {l n} {x : ℕ → Fp} {y : Fin n → Fp} (a : Fps l n x) (e : ∀ i : Fin n, x i = y i) : Below P l y :=
  Upto.below ⟨a.1, fun i hi => (a.2 i hi).congr (e ⟨i, hi⟩)⟩
theorem ofNat_val {n : ℕ} [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.2)
theorem loaded_as (hk : V.k.Valid) (hm : V.k ≠ .keygen) {vals y} (a : LoadedAt V ⟨vals, baseOf V.k h⟩ h.least y) :
    LoadedAs h (V.outs (placing V.k)) y := by
  refine ⟨rows_eq (ρ := .key) (ρ' := fun r => .key (.ofNat _ r)) hk (fun _ => rfl) vals (fun r => by rw [ofNat_val]) (fun _ => nofun) ▸ a.1, a.2.below fun i => ?_⟩
  rw [ofNat_val, View.base]
  rcases spotAt i with b | l | b <;> simp only [kept_outs hk, View.held, reduceCtorEq, if_false] <;>
    revert hm <;> cases V.k <;> simp only [ne_eq, not_true, false_imp_iff] <;> exact fun _ => rfl

theorem Later.run {R R' : Run} (e : R'.vals = R.vals) (l : Later R p p') : Later R' p p' := by
  have (q : program.Program) : Prog.den R' q = Prog.den R q := by
    obtain ⟨v, σ⟩ := R; obtain ⟨v', σ'⟩ := R'; cases e; rfl
  exact { l with den := fun w hw => by rw [this, this, l.den w hw] }
theorem Later.fresh {R R' : Run} (a : p.nodes.val = []) (b : p'.nodes.val = []) (l : Later R p p') : Later R' p p' :=
  { l with den := fun w _ => by rw [Prog.den, Prog.den, a, b]; rfl }
theorem Fresh.vals {v v' σ} (f : Fresh ⟨v, σ⟩ p) : Fresh ⟨v', σ⟩ p := by
  have e : p.values.val.length = 0 := by rw [f.good.returned.2, f.opening]; simp
  have d (v) : den ⟨v, σ⟩ p = cell := by rw [den, f.nodes]; rfl
  refine { f with good := { f.good with values := fun i hi => by omega, shares := ?_ } }
  have := f.good.shares
  unfold Shares at this ⊢
  rwa [d] at this ⊢
/-- The program has begun on the shares σ, which lack those of the products. -/
structure Began (k : Kind) (h : Holder) (L : layout.Layout) (σ : ℕ → Fp) (c : ℕ) (p : program.Program) : Prop where
  layout : p.layout = L
  holds : p.holds_shares = match h with | .party .. => true | .coordinator => false
  same : ∀ w, w < 16384 * k.cts ∨ w = oneOf k → baseOf k h w = σ w
  fresh : Fresh ⟨0, σ⟩ p
  size : size p ≤ c
theorem LayoutIs.one {cts pairs shown} (a : LayoutIs p.layout cts pairs shown) : oneAt p = 16384 * (cts + pairs.length) := by
  rw [oneAt, a.cts_eq, ← a.pairs_eq, List.length_map]

variable [Ext]
theorem answers (a : LayoutIs L k.cts k.pairs (shownOf k)) (b : LaidOut k L) : Answers k L := by
  have len : L.pairs.val.length = k.pairs.length := by rw [← a.pairs_eq, List.length_map]
  have c := a.cts_eq
  refine ⟨b, ⟨(spec_ok _).2 c, (spec_ok _).2 (by simpa using len)⟩, c ▸ fresh_spec (c ▸ a.small.1),
    c ▸ len ▸ products_spec ⟨c ▸ a.small.1, len ▸ a.small.2⟩, fun j hj => ?_,
    spec_mono (shown_count_spec a) fun n e => by rw [e, shownOf, List.length_map], fun j hj => ?_, fun w x hx e => ?_,
    fun i n hn => ⟨held_spec a hn, held_count_spec a hn⟩⟩
  · unfold layout.Layout.pair
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_mono (alloc.vec.Vec.index_usize_spec L.pairs j (by simpa [len] using hj)) fun y e => ?_
    rw [← a.pairs_eq, List.getElem?_map, List.getElem?_eq_getElem (len ▸ hj), e]
    simp
  · refine spec_mono (opened_in_spec a hj) fun r e => ?_
    rw [e]
    refine ⟨fun x hx => (a.nonempty x (List.mem_of_mem_filter hx)).1.le, ?_⟩
    rw [filter_ranges _ _ fun r hr => ⟨(a.nonempty r hr).1, (a.nonempty r hr).2.1⟩, a.ranges, shownOf, List.filter_map]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    simp only [Function.comp, place_div, Nat.add_left_cancel_iff]
  · refine spec_mono (shown_spec a ⟨by rw [e, place]; omega, e ▸ place_lt hx⟩) fun b hb => by rw [hb, e, mem_shownOf]
theorem may_deal {deal Q} {P : program.Program → Prop} (hp : P p)
    (hd : deal p ⦃ y => Dealt k h y.1.val ∧ y.2.layout = p.layout ∧ P y.2 ⦄) (hQ : ∀ q, P q → Q q) : MayDeal k h deal p Q :=
  ⟨hQ p hp, spec_mono hd fun y ⟨a, b, c⟩ => ⟨a, b, hQ _ c⟩⟩
theorem Began.listed {σ} (a : Began k h L σ c p) (l : Listed ⟨0, σ⟩ p p' d) : Began k h L σ (c + d) p' :=
  ⟨l.quiet.layout.trans a.layout, l.quiet.holds.trans a.holds, a.same, a.fresh.step l.quiet l.nodes l.opening,
    l.quiet.size.trans (Nat.add_le_add_right a.size _)⟩
theorem begin_spec (hk : k.Valid) (a : LayoutIs L k.cts k.pairs (shownOf k)) (ha : L.attempts.val ≤ 32) {fresh}
    (s : Starts k h fresh) : begin h L fresh ⦃ p => ∃ σ, Began k h L σ (2 ^ 23) p ⦄ := by
  have len : L.pairs.val.length = k.pairs.length := by rw [← a.pairs_eq, List.length_map]
  have small : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728 := ⟨a.cts_eq ▸ a.small.1, len ▸ a.small.2⟩
  have sz {p : program.Program} (e : p.layout = L) : oneAt p = oneOf k ∧ oneAt p + 1 ≤ 2 ^ 23 := by
    have := (e ▸ a).one; have := cts_le hk; have := pairs_le hk; unfold oneOf; omega
  rcases h with ⟨σ, least⟩ | _
  · have f := Spans.fps hk s (by unfold oneOf; omega)
    rw [Nat.sub_zero, ← a.cts_eq] at f
    refine spec_mono (new_spec small (by omega) 0 f least) fun p ⟨f, l, o, z⟩ => ⟨_, l, o, fun w hw => ?_, f, z ▸ (sz l).2⟩
    rw [a.cts_eq, (sz l).1, baseOf]
    rcases hw with hw | rfl
    · rw [if_pos hw, if_pos (by unfold oneOf; omega), Nat.zero_add]
    · rw [if_neg (lt_irrefl _), if_neg (by unfold oneOf; omega), if_pos rfl]
  · exact spec_mono (public_spec small 0) fun p ⟨f, l, o, z⟩ => ⟨_, l, o, fun _ _ => rfl, f, z ▸ (sz l).2⟩
theorem dealt_spec (hk : V.k.Valid) {σ} (a : Began V.k h L σ c p) (hL : LayoutIs L V.k.cts V.k.pairs (shownOf V.k))
    (hc : c ≤ 2 ^ 24) {u v} (hu : Names V p u 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i))))
    (hv : Names V p v 6 fun l => V.k.base (.inr (.ofNat _ l))) :
    sharesOf p u v ⦃ y => Dealt V.k h y.1.val ∧ Began V.k h L σ (c + 5902) y.2 ∧ Later ⟨0, σ⟩ p y.2 ⦄ := by
  have g := a.fresh.good
  have sz := a.size
  have lu : (wiresOf p u).length = 5895 := by simp [wiresOf, hu.wires.len]
  have lv : (wiresOf p v).length = 6 := by simp [wiresOf, hv.wires.len]
  unfold sharesOf
  refine spec_bind (concat_listed g (parts := (Array.make 2#usize [u, v]).to_slice) (n := 5901)
    (by simp [hu.wires.valid, hv.wires.valid]) (by simp [lu, lv]) (by unfold Room; omega)) fun ⟨ws, q⟩ ⟨l, w⟩ => ?_
  have b := a.listed l
  let x (i : ℕ) : Name := if i < 5895 then V.k.base (.inl (spotAt (.ofNat _ i))) else V.k.base (.inr (.ofNat _ (i - 5895)))
  have use (i) (hi : i < 5901) : (x i).Uses V.k := by
    unfold x; split_ifs with h
    exacts [hu.uses i h, hv.uses _ (by omega)]
  have lt (i) (hi : i < 5901) : V.k.address (x i) < 16384 * V.k.cts := by have := MoulinUnaided.Proof.Placing.address_lt hk (use i hi); omega
  have w' : At q ws 5901 fun i => V.k.address (x i) := w.congr fun i hi => by
    rw [show (Array.make 2#usize [u, v]).to_slice.val.flatMap (wiresOf p) = wiresOf p u ++ wiresOf p v by simp]
    unfold x
    split_ifs with h
    · rw [getElem!_pos _ _ (by simp [lu, lv]; omega), List.getElem_append_left (by omega), ← hu.wires.wire i h]
      simp [wiresOf]
    · rw [getElem!_pos _ _ (by simp [lu, lv]; omega), List.getElem_append_right (by omega), ← hv.wires.wire _ (by omega)]
      simp [wiresOf, hu.wires.len]
  obtain ⟨has, rdy⟩ := w'.base b.fresh.good.toFormed fun i hi => by
    have := (b.layout ▸ hL).one; have := lt i hi; omega
  refine spec_bind (shares_of_spec b.fresh.good has rdy) fun y hy => (spec_ok _).2 ⟨hy.below fun i => ?_, b, l.quiet.toLater⟩
  have e : V.k.base ((finSumFinEquiv.symm i).map spotAt id) = x i := by
    unfold x
    refine Fin.addCases (m := 5895) (n := 6) (fun j => ?_) (fun j => ?_) i
    · rw [finSumFinEquiv_symm_apply_castAdd]; simp [ofNat_val]
    · rw [finSumFinEquiv_symm_apply_natAdd]; simp [ofNat_val]
  rw [e, share_eq h (supp_one (place_spot hk (use i i.2)).2), evF_one, (place_spot hk (use i i.2)).1]
  exact (a.same _ (.inl (lt i i.2))).symm
end Refine.MoulinUnaided.Prog
