import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.CheckParty
open MoulinMajority
open moulin_majority_full.link
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Classical
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {S : Type} (P : Plan) (t : MoulinMajority.Task G) (i : Party G) (seen : List OpenedRelation) (n : ℕ) (o : PartyState G)
  (p : Role G S) (line : link.Link → Line)

structure Sends (At : ℕ → link.Link → S → Prop) : Prop where
  pads : ∀ c L σ, At c L σ → Pads t i o L (n + c)
  first : ∀ L σ x data d, At 0 L σ → data.val = [d] → Dealers t i d [(false, 8), (true, 16)] (x o) → cut (8, 16) (x o) = x o →
    check.coins true ⦃ fs =>
    Lands p line X.toTables (Link.exchange L fs data) (lists i t.dealers.toFinset ∅ x) σ (line L)
      fun d L' _ l σ' => At 1 L' σ' ∧ Listed1 t d l ⦄
  coin : ∀ c L σ x data d, c = 2 ∨ c = 4 → At c L σ → data.val = [d] → Dealers t i d [(false, 8)] (x o) →
    cut (8, 0) (x o) = x o → check.coins false ⦃ fs =>
    Lands p line X.toTables (Link.exchange L fs data) (lists i t.dealers.toFinset ∅ x) σ (line L)
      fun d L' _ l σ' => At (c + 1) L' σ' ∧ Listed t d l ⦄
  sum : ∀ c m (k : Usize) L σ x data d, c = 1 ∧ m = 16 * P.k1 - 16 ∨ c = 3 ∧ m = 16 * P.k2 → 8 * k.val = m → At c L σ → data.val = [d] →
    Dealers t i d [(false, m)] (o.padded t i (n + c) m (flatten (x o))) → check.summed k ⦃ fs =>
      Lands p line X.toTables (Link.exchange L fs data) (shows t i (n + c) m x) σ (line L)
        fun d L' r _ σ' => At (c + 1) L' σ' ∧ Summed d m r ⦄
  gate : ∀ L σ x data d, At 5 L σ → data.val = [d] →
    Rust.bytes d.val = MoulinMajority.pack ([(false, 8), (true, 16)] ++ if i ∈ t.dealers then [(false, 24), (false, 8)] else []) (x o) →
    cut (if i ∈ t.dealers then (40, 16) else (8, 16)) (x o) = x o → check.gate ⦃ fs =>
      Lands p line X.toTables (Link.exchange L fs data) (lists i t.parties t.parties x) σ (line L) fun d L' _ l σ' => At 6 L' σ' ∧ Gated t d l ⦄
variable {P t i seen n o p line}
omit X in
theorem one_spec (d : alloc.vec.Vec U8) : Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [d] : Array (alloc.vec.Vec U8) 1#usize)) ⦃ y =>
    (alloc.slice.Slice.into_vec y).val = [d] ⦄ := by simp [Aeneas.Std.lift]; rfl

theorem run_meets (laws : ring.HeldLaws X) (hP : Fits P t) (hD : Apart t.dealers t.f)
    {At : ℕ → link.Link → S → Prop} (F : Sends P t i n o p line At) {L : link.Link} {σ : S} (h0 : At 0 L σ)
    {prog : program.Program} (hc : program.Program.closed prog ⦃ r => r.val = P.products ⦄) (hw : Weighs P t i seen o prog)
    {x : dealt.Points} (hx : Left P t i o x) :
    Meets X.toTables line endKind (check.run L prog x) ((earlyP p (P.check t i seen n)).run σ) (line L)
      fun r L' v => r = .Ok () ∧ v.1 = .done () ∧ At 6 L' v.2 := by
  have hb := hP.sized.bounds
  rw [check_eq]; unfold check.run c1
  refine meets_step hc fun pr hpr => meets_step (sums_spec pr hpr hP.sized) ?_
  rintro counts ⟨k1, k2, ec, e1, e2⟩
  have at0 : counts.index_usize 0#usize ⦃ j => j = k1 ⦄ := by clear * - ec; step as ⟨j, hj⟩; simpa [ec] using hj
  have at1 : counts.index_usize 1#usize ⦃ j => j = k2 ⦄ := by clear * - ec; step as ⟨j, hj⟩; simpa [ec] using hj
  refine meets_step (new_spec pr x) fun c ⟨cp, cx, _⟩ => ?_
  subst cp cx
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (listed_first hx)
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (one_spec d)
  refine meets_step (F.first L σ (fun o => narrow (quadAt (own P t i o) 0, (wide (P.points t i o false)).2)) _ d h0 hy hd
    (cut_narrow _)) fun fs hfs => ?_
  simp only [ed, ey, bind_tc_ok]
  refine meets_round hfs (fun d L σ' l σ ⟨h1, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (first_coins_spec hD hl.1 hl.2.1 hl.2.2) fun r hr => ?_
  cases e₀ : coinOf t l with
  | none => rw [e₀] at hr; simpa [show r = _ from hr] using meets_fail (by simp) L σ
  | some r₀ =>
  rw [e₀] at hr
  obtain ⟨a, b, rfl, ha, hb'⟩ := hr
  simp only [branch_ok, bind_tc_ok, Option.elim, c2]
  refine meets_step (first_party hP laws hpr hx hw (F.pads 1 L σ h1) ha hb') fun ⟨d, c⟩ ⟨hd, hc⟩ => ?_
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (one_spec d)
  simp only [uncurry_apply_pair]
  refine meets_step (Q := (· = k1)) at0 ?_
  rintro _ rfl
  refine meets_step (F.sum 1 _ _ L σ (fun o => P.second.masked (claim1 P t i seen r₀ o) fun m => quadAt (own P t i o) (24 + 8 * m)) _ d
    (.inl ⟨rfl, rfl⟩) (by omega) h1 hy hd) fun fs hfs => ?_
  simp only [ey, bind_tc_ok]
  refine meets_round hfs (fun d₂ L r₂ _ σ ⟨h2, hs₂⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok, c3]
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (listed_later (T := First) (fun h => h.1) hc 1#usize (by decide) (by decide))
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (one_spec d)
  refine meets_step (F.coin 2 L σ (fun o => narrow (quadAt (own P t i o) 8, 0)) _ d (.inl rfl) h2 hy hd (cut_narrow_zero _)) fun fs hfs => ?_
  simp only [ed, ey, bind_tc_ok]
  refine meets_round hfs (fun d L _ l σ ⟨h3, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (coin_spec hD hl.1 hl.2) fun r hr => ?_
  cases e₁ : coinOf t l with
  | none => rw [e₁] at hr; simpa [show r = _ from hr] using meets_fail (by simp) L σ
  | some r₁ =>
  rw [e₁] at hr
  obtain ⟨a, rfl, ha⟩ := hr
  simp only [branch_ok, bind_tc_ok, Option.elim, c4]
  refine meets_step hs₂ fun v hv => ?_
  refine meets_step (second_party hP hc (F.pads 3 L σ h3) hv.deref ha) fun ⟨d, c⟩ ⟨hd, hc⟩ => ?_
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (one_spec d)
  simp only [uncurry_apply_pair]
  refine meets_step (Q := (· = k2)) at1 ?_
  rintro _ rfl
  refine meets_step (F.sum 3 _ _ L σ (fun o => P.fourth.masked (claim3 P t i seen r₀ (sumsOf r₂) r₁.1 o)
    fun m => quadAt (own P t i o) (16 * P.k1 + 24 + 8 * m)) _ d (.inr ⟨rfl, rfl⟩) (by omega) h3 hy hd) fun fs hfs => ?_
  simp only [ey, bind_tc_ok]
  refine meets_round hfs (fun d₄ L r₄ _ σ ⟨h4, hs₄⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok, c5]
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (listed_later (T := Second) (fun h => h.1) hc 2#usize (by decide) (by decide))
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (one_spec d)
  refine meets_step (F.coin 4 L σ (fun o => narrow (quadAt (own P t i o) 16, 0)) _ d (.inr rfl) h4 hy hd (cut_narrow_zero _)) fun fs hfs => ?_
  simp only [ed, ey, bind_tc_ok]
  refine meets_round hfs (fun d L _ l σ ⟨h5, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (last_coin_spec hP.sized _ hpr hD hl.1 hl.2) fun r hr => ?_
  cases e₂ : coinOf t l with
  | none => rw [e₂] at hr; simpa [show r = _ from hr] using meets_fail (by simp) L σ
  | some r₂' =>
  rw [e₂] at hr
  simp only [Option.elim] at hr ⊢
  split_ifs at hr ⊢
  swap
  · simpa [hr] using meets_fail (by simp) L σ
  obtain ⟨a, rfl, ha⟩ := hr
  simp only [branch_ok, bind_tc_ok, c6]
  refine meets_step hs₄ fun v hv => meets_step (last_party hP hc hv.deref ha) fun d hd => ?_
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (one_spec d)
  refine meets_step (F.gate L σ (gateOf P t i seen r₀ (sumsOf r₂) r₁.1 (sumsOf r₄) r₂'.1) _ d h5 hy hd
    (cut_gate ..)) fun fs hfs => ?_
  simp only [ey, bind_tc_ok]
  refine meets_round hfs (fun d L _ l σ ⟨h6, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (test_spec hD hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2) fun r hr => ?_
  by_cases hp : Passes t l
  · rw [if_pos hp, show r = _ from hr, if_pos hp]; exact meets_done ⟨rfl, rfl, h6⟩
  · rw [if_neg hp, show r = _ from hr, if_neg hp]; exact meets_fail (by split_ifs <;> simp) L σ
end Refine.MoulinMajorityFull.Check
