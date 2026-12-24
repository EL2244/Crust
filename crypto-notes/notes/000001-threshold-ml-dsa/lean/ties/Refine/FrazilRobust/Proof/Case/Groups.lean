import Refine.FrazilRobust.Proof.Case.Terms
/-! # The sums of the rows of a dispute, group by group -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.story (Story Bunch)
open frazil_robust.case (Parts)
variable {n h : ℕ} {g : Group} {x : Parts} {S : Summed} {aes : Cipher} {k : Keys}

theorem across_sum {R : Type} [CommRing R] (y : Tale) (w : List R) {a c : ℕ} (h1 : c ≤ (rising y.signers).length) (h2 : a + c ≤ w.length) (f : ℕ → R) :
    y.across ((w.drop a).take c) f = ∑ u ∈ range c, w.getD (a + u) 0 * f (rising y.signers)[u]! := by
  induction c with
  | zero => simp [Tale.across, dot]
  | succ c ih =>
    rw [sum_range_succ, ← ih (by omega) (by omega), Tale.across, dot_take _ _ c (by simp; omega) (by simp; omega), Tale.across]
    simp [show a + c < w.length by omega, show c < (rising y.signers).length by omega]
theorem ask_at {α R : Type} [Zero R] {l more : List R} {a e c : ℕ} {F : ℕ → List α} {φ : α → R} (h : l.drop a = ((List.range c).flatMap F).map φ ++ more)
    (hF : ∀ u, (F u).length = e) {u i : ℕ} (hu : u < c) (hi : i < e) : l.getD (a + e * u + i) 0 = ((F u).map φ).getD i 0 := by
  have cut := flatMap_cut F (l := List.range c) (fun u _ => hF u) (i := u) (by simpa using hu)
  have le : e * u + e ≤ ((List.range c).flatMap F).length := by
    rw [length_flatMap_eq _ _ e fun u _ => hF u, List.length_range, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu
  rw [List.getElem_range] at cut
  rw [List.getD_eq_getElem?_getD, add_assoc, ← List.getElem?_drop, h, List.getElem?_append_left (by simp only [List.length_map]; omega), ← cut]
  simp [hi]
/-- The slot of a group, and its right factors. -/
def slotAt' (y : Tale) (b : Sheaf) : ℕ := if b.kind = 3 then y.slot b.position else 0
def rightsOf (y : Tale) (κ bits : List K) (b : Sheaf) : List K := if b.kind = 1 then κ else if b.kind = 3 then [bits[b.position]!] else []
theorem factors_of (W : Words64) {s : Story} (R : Read g (tale s) h) (b : Bunch) (F : Fine (tale s) h (sheaf b)) (hx : Kept n x S) (lp : S.prods.length < 2 ^ 40)
    (ks bits : Slice seed_engine.k.K) (h2 : 2 ≤ ks.val.length) (hb : bits.val.length = h) : Parts.factors x s b ks bits ⦃ slot r => slot.val = slotAt' (tale s) (sheaf b) ∧
      Kept n r { S with prods := S.prods ++ (rightsOf (tale s) ((elsK ks.val).take 2) (elsK bits.val) (sheaf b)).map fun v => (slot.val, 0, v) } ⦄ := by
  have := huge W
  have := R.released
  have := R.counts.2.2.2.1
  have ls : (tale s).seats.length = s.positions.val.length := by simp [tale_eq]
  have l1 := congrArg List.length hx.left
  have l2 := congrArg List.length hx.right
  have l3 := congrArg List.length hx.slots
  simp only [elsK, List.length_map, nats_length] at l1 l2 l3
  simp only [Parts.factors, slotAt', rightsOf, sheaf, story.KEYS, story.BODY, UScalar.eq_equiv, UScalar.ofNatCore_val_eq, lift, bind_tc_ok]
  by_cases c1 : b.kind.val = 1 <;> by_cases c3 : b.kind.val = 3 <;> simp only [c1, c3, if_true, if_false, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one] <;> try omega
  · refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun u hu => spec_bind (upto_spec ks _ h2) fun t ht =>
      spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp [ht]; omega)) fun v hv => spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun w hw => ?_
    obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show (ks.val.take 2).length = 2 by simp; omega)
    rw [elsK, ← List.map_take, e]
    exact (spec_ok _).2 ⟨rfl, by simp [hw, ← hx.slots, nats], by simp [hu, ← hx.left, elsK, SeedEngine.Proof.elK_zero], by simp [hv, ht, e, ← hx.right, elsK],
      hx.linear, hx.blinds, hx.gaps, hx.rest, hx.w, hx.pt⟩
  · have p : b.position.val < h := by have := F.2; simp only [sheaf] at this; omega
    obtain ⟨src, e1, e2, e3, -, e4, -⟩ := R.kit (show b.position.val < _ by omega)
    rw [e4]
    simp only [seat_at s (show b.position.val < _ by omega), seatOf, pairIn] at e1 e3 ⊢
    obtain ⟨k1, k2, ek⟩ : ∃ u v, (s.positions.val[b.position.val]'(by omega)).kit = (u, v) := ⟨_, _, rfl⟩
    obtain ⟨lt, es⟩ := List.getElem?_eq_some_iff.1 (show s.sources.val[k1.val]? = some src by rwa [ek] at e1)
    simp only [vix, vat s.positions b.position (by omega), bind_tc_ok, ek, uncurry_apply_pair, vat s.sources _ lt, es, sat bits b.position (by omega)]
    refine spec_bind (slot_spec' _ _ (source_sizes R.firm e2).1) fun t ht => ?_
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    exact ⟨ht, by simp [hw, ← hx.slots, nats], by simp [hu, ← hx.left, elsK, SeedEngine.Proof.elK_zero], by simp [hv, ← hx.right, elsK, hb, p],
      hx.linear, hx.blinds, hx.gaps, hx.rest, hx.w, hx.pt⟩
  · exact (spec_ok _).2 ⟨rfl, by simpa using hx⟩
/-- The sums after one more group with its weights. -/
def Summed.after (aes : Cipher) (k : Keys) (y : Tale) (bits : List K) (v : ℕ → Fp) (S : Summed) (b : Sheaf × Both) : Summed :=
  ⟨S.prods ++ y.products aes k bits b, fun L => S.lin L + (y.linear aes k b).2 * L (y.linear aes k b).1, S.gaps ++ y.gaps aes k v b, S.rest + y.rest aes k v b,
    if OverP b.1.kind then (S.w.1, S.w.2 + b.1.count) else (S.w.1 + b.1.count, S.w.2),
    (S.pt.1 + ((List.range b.1.count).flatMap (asksK y b.1)).length, S.pt.2 + ((List.range b.1.count).flatMap (asksP y b.1)).length)⟩
theorem add_of (W : Words64) {s : Story} (R : Read g (tale s) h) (hn : n = g.profile.slots.val) (b : Bunch) (F : Fine (tale s) h (sheaf b)) (hx : Kept n x S)
    (lp : S.prods.length < 2 ^ 40) (lg : S.gaps.length < 2 ^ 40) (ws : story.Open) {w} (hw : IsBoth ws w) (ks bits : Slice seed_engine.k.K) (ps : Slice seed_engine.large.Six)
    (numbers : Slice U64) {v} (hκ : (elsK ks.val).take 2 = [(tale s).kappa aes k 0, (tale s).kappa aes k 1]) (hb : bits.val.length = h) (rp : RedSix ps.val)
    (lps : ps.val.length < 2 ^ 40) (hv : ∀ i < (tale s).seats.length, i < numbers.val.length ∧ IsP numbers.val[i]! (v i))
    (room : if OverP b.kind.val then S.w.2 + b.count.val ≤ w.p.length else S.w.1 + b.count.val ≤ w.k.length) {m1 m2}
    (e1 : (elsK ks.val).drop S.pt.1 = ((List.range b.count.val).flatMap (asksK (tale s) (sheaf b))).map (wishK aes k s.sources.val) ++ m1) (l1 : S.pt.1 ≤ ks.val.length)
    (e2 : (elsSix ps.val).drop S.pt.2 = ((List.range b.count.val).flatMap (asksP (tale s) (sheaf b))).map (wishSix aes k s.sources.val) ++ m2) (l2 : S.pt.2 ≤ ps.val.length) :
    Parts.add x (s, b) ws (ks, bits) (ps, numbers) ⦃ r => Kept n r (S.after aes k (tale s) (elsK bits.val) v
      (sheaf b, if OverP b.kind.val then ⟨[], (w.p.drop S.w.2).take b.count.val⟩ else ⟨(w.k.drop S.w.1).take b.count.val, []⟩)) ⦄ := by
  have := huge W
  have z := R.released
  have := R.counts.2.2.2.1
  have t := R.firm.numbers
  have lw := IsBoth.lengths hw
  have ll : x.left.val.length = S.prods.length := by simpa [elsK] using congrArg List.length hx.left
  have lb : x.blinds.val.length = S.gaps.length := by simpa [elsSix] using congrArg List.length hx.blinds.1
  simp only [Parts.add]
  refine spec_bind (factors_of W R b F hx lp ks bits (by have := congrArg List.length hκ; simp [elsK] at this; omega) hb) fun ⟨slot, x1⟩ ⟨hs, h1⟩ => ?_
  rw [hκ] at h1
  generalize hr : rightsOf (tale s) _ (elsK bits.val) (sheaf b) = rights at h1
  have l3 : x1.left.val.length = S.prods.length + rights.length := by simpa [elsK] using congrArg List.length h1.left
  have r2 : rights.length ≤ 2 := by rw [← hr, rightsOf]; split_ifs <;> simp
  simp only [uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨each, he⟩
  have he : each.val = rights.length + 1 := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at he hi; omega
  obtain ⟨F1, F⟩ := F
  simp only [sheaf] at F F1
  refine spec_bind (guards_spec W h1 b numbers v lg fun c => ⟨by omega, fun i hi => hv i (by omega)⟩) fun x2 h2 => ?_
  have len1 := congrArg List.length e1
  have len2 := congrArg List.length e2
  simp only [elsK, elsSix, List.length_drop, List.length_map, List.length_append] at len1 len2
  by_cases c : OverP b.kind.val
  · have nil : rights = [] := by rw [← hr, rightsOf, if_neg (by rcases c with c | c <;> simp [sheaf, c]), if_neg (by rcases c with c | c <;> simp [sheaf, c])]
    have ak (u) : asksK (tale s) (sheaf b) u = [] := by rcases c with c | c <;> simp [asksK, sheaf, c]
    simp only [c, if_true, nil, List.map_nil, List.append_nil] at room h2 ⊢
    rcases c with c | c
    · have F : b.position.val < b.end.val ∧ b.end.val ≤ (tale s).released := by omega
      have ap (u) : (asksP (tale s) (sheaf b) u).length = b.end.val - b.position.val + 1 := by simp [asksP, sheaf, c]
      rw [length_flatMap_eq _ _ _ fun u _ => ap u, List.length_range] at len2
      refine spec_mono (add_loop_spec (n := n) b ws _ _ _ _ _ _ _ (fun u => { S with
        gaps := S.gaps ++ (List.range (b.end.val - b.position.val)).map fun c => (∑ a ∈ range u, w.p.getD (S.w.2 + a) 0 *
          (elsSix ps.val).getD (S.pt.2 + (b.end.val - b.position.val + 1) * a + (c + 1)) 0, inSix (v (b.position.val + c)))
        rest := S.rest + ∑ a ∈ range u, w.p.getD (S.w.2 + a) 0 * (elsSix ps.val).getD (S.pt.2 + (b.end.val - b.position.val + 1) * a + 0) 0
        w := (S.w.1, S.w.2 + u), pt := (S.pt.1, S.pt.2 + (b.end.val - b.position.val + 1) * u) })
        (by simpa [Tale.guarded, sheaf, c, List.range'_eq_map_range, Function.comp_def] using h2) fun u hu y hy => ?_) fun r hr => ?_
      · have up := Nat.mul_le_mul_left (b.end.val - b.position.val + 1) (Nat.succ_le_of_lt hu)
        rw [if_pos (.inl c)]
        refine spec_mono (next_p_spec W b hy rfl x.blinds.len (by simpa using lb) ws.p.deref ps numbers (by simpa using hw.2) rp (show S.w.2 + u < _ by rw [deref_val, lw.2]; omega) ⟨c, F.1, by omega⟩ lps
          (by rw [Nat.mul_succ] at up; dsimp only; omega)) fun r hr => ?_
        simpa only [deref_val, IsBoth.p hw, sum_range_succ, add_assoc, Nat.mul_succ] using hr
      · convert hr using 1
        simp only [Summed.after, Tale.products, Tale.linear, Tale.gaps, Tale.rest, Tale.guarded, sheaf, c, OverP, true_or, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff, if_false, List.append_nil, zero_mul, add_zero, across_sum _ _ F1 room, List.range'_eq_map_range, List.map_map, Function.comp_def]
        congr 1
        · refine congrArg _ (List.map_congr_left fun e m => congrArg (·, _) (sum_congr rfl fun u m' => ?_))
          rw [ask_at e2 ap (mem_range.1 m') (by have := List.mem_range.1 m; omega)]
          simp [asksP, sheaf, c, List.mem_range.1 m, Tale.keeperBlind, tale_eq]
        · refine congrArg _ (sum_congr rfl fun u m' => ?_)
          rw [← add_zero (S.pt.2 + _), ask_at e2 ap (mem_range.1 m') (by omega)]
          simp [asksP, sheaf, c, Tale.keeperKey, tale_eq]
        · have := length_flatMap_eq (List.range b.count.val) _ _ fun u _ => ap u
          simp only [sheaf, c, List.length_range] at this ak
          simp [this, ak]
    · have F : b.position.val < (tale s).seats.length ∧ b.count.val = 1 := by omega
      refine spec_mono (add_loop_spec (n := n) b ws _ _ _ _ _ _ _ (fun u => { S with
        rest := S.rest + ∑ a ∈ range u, w.p.getD (S.w.2 + a) 0 * inSix (v b.position.val), w := (S.w.1, S.w.2 + u) })
        (by simpa [Tale.guarded, sheaf, c] using h2) fun u hu y hy => ?_) fun r hr => ?_
      · rw [if_pos (.inr c)]
        refine spec_mono (next_mask_spec hy b c _ ws.p.deref ps numbers (by simpa using hw.2) (by simp; omega) (hv _ F.1)) fun r hr => ?_
        simpa only [deref_val, IsBoth.p hw, sum_range_succ, add_assoc] using hr
      · convert hr using 1
        simp [Summed.after, Tale.products, Tale.linear, Tale.gaps, Tale.rest, Tale.guarded, sheaf, c, OverP, F.2, asksK, asksP]
  · have ap (u) : asksP (tale s) (sheaf b) u = [] := by simp [asksP, sheaf, show ¬ b.kind.val = 2 from fun e => c (.inl e)]
    have F : b.kind.val = 0 ∧ b.count.val = 2 ∨ b.kind.val = 1 ∨ b.kind.val = 3 ∧ b.position.val < h := by unfold OverP at c; omega
    have ak (u) : (asksK (tale s) (sheaf b) u).length = rights.length + 1 := by rw [← hr]; rcases F with ⟨e, -⟩ | e | ⟨e, -⟩ <;> simp [asksK, rightsOf, sheaf, e]
    have sl : slot.val < n := by
      rw [hs, slotAt', hn]
      split
      · obtain ⟨_, -, -, -, -, -, q⟩ := R.kit (i := (sheaf b).position) (by simp only [sheaf] at *; omega); exact q
      · omega
    rw [length_flatMap_eq _ _ _ fun u _ => ak u, List.length_range] at len1
    simp only [c, if_false] at room ⊢
    refine spec_mono (add_loop_spec (n := n) b ws _ _ _ _ _ _ _ (fun u => { S with
      prods := S.prods ++ (List.range rights.length).map fun c => (slot.val, ∑ a ∈ range u, w.k.getD (S.w.1 + a) 0 *
        (elsK ks.val).getD (S.pt.1 + (rights.length + 1) * a + (c + 1)) 0, rights[c]!)
      lin := fun L => S.lin L + (∑ a ∈ range u, w.k.getD (S.w.1 + a) 0 * (elsK ks.val).getD (S.pt.1 + (rights.length + 1) * a + 0) 0) * L slot.val
      w := (S.w.1 + u, S.w.2), pt := (S.pt.1 + (rights.length + 1) * u, S.pt.2) }) ?_ fun u hu y hy => ?_) fun r hr' => ?_
    · convert h2 using 2
      · exact congrArg _ (List.ext_getElem (by simp) fun i a _ => by simp at a; simp [a])
      · simp
      · simp [Tale.guarded, sheaf, show ¬ b.kind.val = 2 from fun e => c (.inl e)]
      all_goals rfl
    · have up := Nat.mul_le_mul_left (rights.length + 1) (Nat.succ_le_of_lt hu)
      rw [if_neg c]
      refine spec_mono (next_k_spec slot x.left.len each hy rfl sl (by simpa using ll) he ws.k.deref ks (by simp; omega) (by rw [Nat.mul_succ] at up; dsimp only; omega))
        fun r hr => ?_
      simpa only [deref_val, IsBoth.k hw, sum_range_succ, add_assoc, Nat.mul_succ, add_mul (R := K)] using hr
    · convert hr' using 1
      have val (u) (m : u ∈ range b.count.val) (i) (hi : i < rights.length + 1) := ask_at e1 ak (mem_range.1 m) hi
      have la := length_flatMap_eq (List.range b.count.val) _ _ fun u _ => ak u
      rw [Summed.after, if_neg (show ¬ OverP (sheaf b).kind from c), show (sheaf b).count = b.count.val from rfl, la, List.length_range, List.flatMap_congr fun u _ => ap u,
        sum_congr rfl fun u m => by rw [val u m 0 (by omega)], List.map_congr_left fun e m => by
          rw [sum_congr rfl fun u m' => by rw [val u m' (e + 1) (by have := List.mem_range.1 m; omega)]], hs, ← hr]
      rcases F with ⟨e, e'⟩ | e | ⟨e, -⟩ <;> simp only [Tale.products, Tale.linear, Tale.gaps, Tale.rest, Tale.guarded, sheaf, e, rightsOf, slotAt', asksK, if_true, if_false,
        OfNat.zero_ne_ofNat, zero_ne_one, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, across_sum _ _ F1 room]
      · have : S.w.1 + 1 < w.k.length := by omega
        simp [e', sum_range_succ, dot, Tale.kappa, Tale.ofCoin, tale_eq, List.take_add_one, this, this.le.trans_lt' (Nat.lt_succ_self _)]
      · simp [List.range_succ, Tale.ofCoin, tale_eq]
      · simp [Tale.seed, tale_eq]

end Refine.FrazilRobust.Proof.Parts
