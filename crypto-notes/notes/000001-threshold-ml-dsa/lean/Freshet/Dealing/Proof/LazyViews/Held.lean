import Freshet.Dealing.Proof.LazyViews.Rel
import Freshet.Dealing.Statement.Joined
import Freshet.Dealing.Proof.Agree
import Freshet.Dealing.Proof.DealLaw
import Freshet.Dealing.Proof.Tests
import Freshet.Proof.Decode
/-! # Held deals and plans, targets, and the numbering of keys and views

Facts on one state of the lazy game: the held deal and plan are those that some honest party holds, and they stay; the
base and the honest parties that echoed are large enough; targets are the first honest places; and the numbers of keys
and views in the views game. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {s s' : State G} {L : LState G} {κ κ' : Fin G.U} {l : Party G} {d : Deal G}
  {π : Plan G}

/-! ## Held deals and plans -/
theorem heldDeal_iff (hG : G.Valid) : heldDeal s κ = some d ↔ ∃ l, l ∉ G.C ∧ s.HoldsDeal κ l d := by
  unfold heldDeal
  split_ifs with h
  · obtain ⟨l', -, h'⟩ := Classical.choose_spec h
    exact ⟨fun e => (Option.some.inj e) ▸ Classical.choose_spec h,
      fun ⟨l, _, hl⟩ => congrArg some ((agree G hG s κ l' l).1 _ _ h' hl)⟩
  · exact ⟨fun e => by simp at e, fun ⟨l, h1, h2⟩ => absurd ⟨d, l, h1, h2⟩ h⟩
theorem heldPlan_iff (hG : G.Valid) : heldPlan s κ = some π ↔ ∃ l, l ∉ G.C ∧ s.HoldsPlan κ l π := by
  unfold heldPlan
  split_ifs with h
  · obtain ⟨l', -, h'⟩ := Classical.choose_spec h
    exact ⟨fun e => (Option.some.inj e) ▸ Classical.choose_spec h,
      fun ⟨l, _, hl⟩ => congrArg some ((agree G hG s κ l' l).2 _ _ h' hl)⟩
  · exact ⟨fun e => by simp at e, fun ⟨l, h1, h2⟩ => absurd ⟨π, l, h1, h2⟩ h⟩
theorem Quorum.mono {p p' : Party G → Prop} (h : Quorum p) (hp : ∀ j, p j → p' j) : Quorum p' := by
  unfold Quorum at h ⊢
  refine h.trans (Nat.add_le_add_right (card_le_card fun j hj => ?_) _)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hp j hj.2⟩
theorem holdsDeal_mono (h : ∀ l d, (s.proc κ l).deal = some d → (s'.proc κ l).deal = some d) (hd : s.HoldsDeal κ l d) :
    s'.HoldsDeal κ l d := ⟨h _ _ hd.1, Quorum.mono hd.2 fun j => h j d⟩
theorem holdsPlan_mono (h : ∀ l π, (s.proc κ l).plan = some π → (s'.proc κ l).plan = some π)
    (hp : s.HoldsPlan κ l π) : s'.HoldsPlan κ l π := ⟨h _ _ hp.1, Quorum.mono hp.2 fun j => h j π⟩
theorem heldDeal_mono (hG : G.Valid) (h : ∀ l d, (s.proc κ l).deal = some d → (s'.proc κ l).deal = some d)
    (hd : heldDeal s κ = some d) : heldDeal s' κ = some d := by
  obtain ⟨l, h1, h2⟩ := (heldDeal_iff hG).1 hd
  exact (heldDeal_iff hG).2 ⟨l, h1, holdsDeal_mono h h2⟩
theorem heldPlan_mono (hG : G.Valid) (h : ∀ l π, (s.proc κ l).plan = some π → (s'.proc κ l).plan = some π)
    (hp : heldPlan s κ = some π) : heldPlan s' κ = some π := by
  obtain ⟨l, h1, h2⟩ := (heldPlan_iff hG).1 hp
  exact (heldPlan_iff hG).2 ⟨l, h1, holdsPlan_mono h h2⟩
theorem holdsDeal_congr (h : ∀ l, (s.proc κ l).deal = (s'.proc κ l).deal) : s.HoldsDeal κ l d ↔ s'.HoldsDeal κ l d :=
  ⟨holdsDeal_mono fun l _ e => h l ▸ e, holdsDeal_mono fun l _ e => (h l).symm ▸ e⟩
theorem holdsPlan_congr (h : ∀ l, (s.proc κ l).plan = (s'.proc κ l).plan) : s.HoldsPlan κ l π ↔ s'.HoldsPlan κ l π :=
  ⟨holdsPlan_mono fun l _ e => h l ▸ e, holdsPlan_mono fun l _ e => (h l).symm ▸ e⟩
theorem heldDeal_congr (h : ∀ l, (s.proc κ l).deal = (s'.proc κ l).deal) : heldDeal s κ = heldDeal s' κ := by
  have e : s.HoldsDeal κ = s'.HoldsDeal κ := funext fun l => funext fun d => propext (holdsDeal_congr h)
  unfold heldDeal; rw [e]
theorem heldPlan_congr (h : ∀ l, (s.proc κ l).plan = (s'.proc κ l).plan) : heldPlan s κ = heldPlan s' κ := by
  have e : s.HoldsPlan κ = s'.HoldsPlan κ := funext fun l => funext fun d => propext (holdsPlan_congr h)
  unfold heldPlan; rw [e]
theorem echoers_congr (h : ∀ l, (s.proc κ l).deal = (s'.proc κ l).deal) : s.echoers κ d = s'.echoers κ d := by
  unfold State.echoers; simp only [h]
theorem Same.holdsDeal (h : Same s s') : s.HoldsDeal κ l d ↔ s'.HoldsDeal κ l d := holdsDeal_congr fun l => (h.proc κ l).deal
theorem Same.holdsPlan (h : Same s s') : s.HoldsPlan κ l π ↔ s'.HoldsPlan κ l π := holdsPlan_congr fun l => (h.proc κ l).plan
theorem Same.heldDeal (h : Same s s') (κ : Fin G.U) : heldDeal s κ = heldDeal s' κ := heldDeal_congr fun l => (h.proc κ l).deal
theorem Same.heldPlan (h : Same s s') (κ : Fin G.U) : heldPlan s κ = heldPlan s' κ := heldPlan_congr fun l => (h.proc κ l).plan
theorem Same.echoers (h : Same s s') (κ : Fin G.U) (d : Deal G) : s.echoers κ d = s'.echoers κ d :=
  echoers_congr fun l => (h.proc κ l).deal
theorem mem_echoers {j : Party G} : j ∈ s.echoers κ d ↔ j ∉ G.C ∧ (s.proc κ j).deal = some d := by
  simp [State.echoers]
theorem Target.mono (hG : G.Valid) (h : ∀ l π, (s.proc κ l).plan = some π → (s'.proc κ l).plan = some π)
    {e : Party G × Lot G} (ht : Target s κ e) : Target s' κ e := by
  obtain ⟨π, w, i0, h1, h2⟩ := ht
  exact ⟨π, w, i0, heldPlan_mono hG h h1, h2⟩

/-! ## Sizes -/
theorem base_sub (d : Deal G) : d.base ⊆ d.counted := filter_subset _ _
/-- The members of a set with fewer than `n` smaller members are `n` in number, if the set has `n`. -/
theorem card_filter_rank {N : ℕ} (S : Finset (Fin N)) {n : ℕ} (hn : n ≤ #S) :
    #(S.filter fun i => #(S.filter (· < i)) < n) = n := by
  let r : Fin N → ℕ := fun i => #(S.filter (· < i))
  have lt : ∀ i ∈ S, ∀ j ∈ S, i < j → r i < r j := fun i hi j _ hij => by
    refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hij⟩
    · have : i ∈ S.filter (· < i) := h (mem_filter.2 ⟨hi, hij⟩)
      simp at this
  have inj : Set.InjOn r S := fun i hi j hj e => by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (lt i hi j hj h).ne
    · exact h
    · exact absurd e.symm (lt j hj i hi h).ne
  have img : S.image r = range #S := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_range, card_image_of_injOn inj])
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    refine mem_range.2 (card_lt_card ⟨filter_subset _ _, fun h => ?_⟩)
    have : i ∈ S.filter (· < i) := h hi
    simp at this
  have h1 : (S.filter fun i => r i < n).image r = range n := by
    ext x
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h
    · intro hx
      have : x ∈ S.image r := img ▸ mem_range.2 (hx.trans_le hn)
      obtain ⟨i, hi, rfl⟩ := mem_image.1 this
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
  rw [← card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset (fun i => r i < n) S))), h1, card_range]
theorem base_card (hd : d.Ok) : #d.base = G.N - G.f := by
  have := card_filter_rank d.counted hd.1
  unfold Deal.base
  convert this
theorem sizes (hG : G.Valid) (hd : d.Ok) : Locks.Sizes G.x G.f G.C d.base :=
  ⟨x_inj hG, x_ne_zero hG, by have := hG.three; simp only [Fintype.card_fin]; omega, hG.card_le,
    by rw [Fintype.card_fin]; exact base_card hd⟩
theorem echoers_card (hG : G.Valid) (h : s.HoldsDeal κ l d) : G.f + 1 ≤ #(s.echoers κ d) := by
  have h1 : G.N - G.f ≤ #(s.echoers κ d) + #G.C := by
    have := h.2
    unfold Quorum at this
    unfold State.echoers
    convert this
  have := hG.three; have := hG.card_le; omega
theorem lots_pos (hG : G.Valid) (d : Deal G) : 0 < G.Λ := (d.kept ⟨0, hG.1⟩ 0).pos
theorem views_pos (hG : G.Valid) : 0 < G.V := Nat.mul_pos hG.2.2.2.1 hG.2.2.2.2.2.2.2.1

/-! ## What the invariant gives -/
theorem Inv.deal_ok (hG : G.Valid) (I : Inv κ L) (h : heldDeal L.s κ = some d) : d.Ok := by
  obtain ⟨l, -, hl⟩ := (heldDeal_iff hG).1 h
  exact (I.dealOk l d hl.1).1
theorem Inv.plan_facts (hG : G.Valid) (I : Inv κ L) (h : heldPlan L.s κ = some π) :
    π.Ok ∧ π.deal.Ok ∧ heldDeal L.s κ = some π.deal := by
  obtain ⟨l, hC, hl⟩ := (heldPlan_iff hG).1 h
  obtain ⟨h1, h2⟩ := I.planOk l π hl.1
  exact ⟨h2, (I.dealOk l _ h1.1).1, (heldDeal_iff hG).2 ⟨l, hC, h1⟩⟩
theorem Inv.counted_sent (hG : G.Valid) (I : Inv κ L) (h : heldDeal L.s κ = some d) {i : Party G} (hi : i ∈ d.counted)
    (hC : i ∉ G.C) : ∃ snt, L.sent κ i = some snt ∧ snt.cm = d.cm i := by
  obtain ⟨l, -, hl⟩ := (heldDeal_iff hG).1 h
  obtain ⟨t, h1, h2⟩ := (I.dealOk l d hl.1).2 i hi
  obtain ⟨snt, h3, h4⟩ := I.gotH l i t hC h1
  exact ⟨snt, h3, h4.symm.trans h2⟩
theorem Inv.counted_got (hG : G.Valid) (I : Inv κ L) (h : heldDeal L.s κ = some d) {i : Party G} (hi : i ∈ d.counted) :
    ∃ l, l ∉ G.C ∧ ∃ t, (L.s.proc κ l).got i = some t ∧ t.2.1 = d.cm i := by
  obtain ⟨l, hC, hl⟩ := (heldDeal_iff hG).1 h
  exact ⟨l, hC, (I.dealOk l d hl.1).2 i hi⟩

/-! ## Targets -/
theorem firstHonest_honest {w : Fin G.K ⊕ Fin G.V} {i : Fin G.D} (h : firstHonest π w = some i) :
    (π.place w i).1 ∉ G.C := by
  unfold firstHonest at h
  dsimp only at h
  split_ifs at h with hS
  have := min'_mem _ hS
  rw [Option.some.inj h] at this
  exact (mem_filter.1 this).2
theorem firstHonest_exists (hG : G.Valid) (h1 : π.Ok) (h2 : π.deal.Ok) {w : Fin G.K ⊕ Fin G.V} (hw : π.Uses w) :
    ∃ i0, firstHonest π w = some i0 := by
  obtain ⟨i, hi⟩ := (layout G hG π h1 h2 w hw).1
  unfold firstHonest
  dsimp only
  rw [dif_pos ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩]
  exact ⟨_, rfl⟩
theorem target_iff (hG : G.Valid) (I : Inv κ L) (h : heldPlan L.s κ = some π) {w : Fin G.K ⊕ Fin G.V} (hw : π.Uses w)
    (i : Fin G.D) : Target L.s κ (π.place w i) ↔ firstHonest π w = some i := by
  refine ⟨fun ⟨π', w', i0, h1, h2, h3, h4⟩ => ?_, fun e => ⟨π, w, i, h, hw, e, rfl⟩⟩
  obtain rfl : π' = π := Option.some.inj (h1.symm.trans h)
  obtain ⟨p1, p2, -⟩ := I.plan_facts hG h
  obtain ⟨rfl, rfl⟩ := ((layout G hG π' p1 p2 w hw).2 i).2.2.2 w' i0 h2 h4.symm
  exact h3
theorem not_target_spare (hG : G.Valid) (I : Inv κ L) (h : heldDeal L.s κ = some d) {i : Party G} {b : Lot G}
    (hs : d.Spare i b) : ¬ Target L.s κ (i, b) := by
  rintro ⟨π, w, i0, h1, h2, -, h4⟩
  obtain ⟨p1, p2, p3⟩ := I.plan_facts hG h1
  obtain rfl : d = π.deal := Option.some.inj (h.symm.trans p3)
  have := ((layout G hG π p1 p2 w h2).2 i0).2.1
  rw [h4] at this
  exact this hs

/-! ## Numbers of keys and views -/
theorem mul_add_inj {x x' n b b' : ℕ} (hb : b < n) (hb' : b' < n) (h : x * n + b = x' * n + b') : x = x' ∧ b = b' := by
  have h1 : (x * n + b) / n = x := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
  have h2 : (x' * n + b') / n = x' := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb', add_zero]
  have e : x = x' := by rw [← h1, ← h2, h]
  subst e
  exact ⟨rfl, by omega⟩
theorem key_index_inj {k k' : Fin G.K} (h : G.offset κ + k = G.offset κ + k') : k = k' := Fin.ext (Nat.add_left_cancel h)
theorem key_index_lt (κ : Fin G.U) (k : Fin G.K) : G.offset κ + k < G.views.U :=
  show κ.val * G.K + k.val < G.U * G.K by have := κ.isLt; have := k.isLt; nlinarith
theorem index_inj {v v' : Fin G.V} (h : G.index κ v = G.index κ v') : v = v' := Fin.ext (Nat.add_left_cancel h)
theorem slots_pos (v : Fin G.V) : 0 < G.L := Nat.pos_of_mul_pos_left (a := G.K) v.pos
theorem index_div (κ : Fin G.U) (v : Fin G.V) : G.index κ v / G.views.L = G.offset κ + keyOf v := by
  show (G.offset κ * G.L + v.val) / G.L = G.offset κ + v.val / G.L
  rw [mul_comm _ G.L, Nat.mul_add_div (slots_pos v)]
theorem index_mod (κ : Fin G.U) (v : Fin G.V) : G.index κ v % G.L = v.val % G.L := by
  show (G.offset κ * G.L + v.val) % G.L = v.val % G.L
  rw [mul_comm _ G.L, Nat.mul_add_mod]
theorem keyOf_slotView (k : Fin G.K) (n : Fin G.L) : keyOf (slotView k n) = k := by
  apply Fin.ext
  show (k.val * G.L + n.val) / G.L = k.val
  rw [mul_comm, Nat.mul_add_div n.pos, Nat.div_eq_of_lt n.isLt, add_zero]
theorem slotView_mod (k : Fin G.K) (n : Fin G.L) : (slotView k n).val % G.L = n := by
  show (k.val * G.L + n.val) % G.L = n.val
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt n.isLt]
theorem slotView_inj {k k' : Fin G.K} {n n' : Fin G.L} (h : slotView k n = slotView k' n') : k = k' ∧ n = n' :=
  let e := mul_add_inj n.isLt n'.isLt (congrArg Fin.val h)
  ⟨Fin.ext e.1, Fin.ext e.2⟩
theorem exists_slotView (v : Fin G.V) : ∃ n, v = slotView (keyOf v) n :=
  ⟨⟨v.val % G.L, Nat.mod_lt _ (slots_pos v)⟩, Fin.ext (Nat.div_add_mod' v.val G.L).symm⟩
/-- A view of the chain in the range of key `k` of session `κ` is a view of that session. -/
theorem exists_global {k : Fin G.K} {w : ℕ} (hG : G.Valid) (h : w / G.L = G.first κ + k) :
    ∃ v, w = G.global κ v ∧ keyOf v = k := by
  have hL : 0 < G.L := hG.2.2.2.2.2.2.2.1
  refine ⟨slotView k ⟨w % G.L, Nat.mod_lt _ hL⟩, ?_, keyOf_slotView _ _⟩
  show w = G.first κ * G.L + (k.val * G.L + w % G.L)
  conv_lhs => rw [← Nat.div_add_mod' w G.L, h]
  ring
/-- A block of view `v` of session `κ`, under the session's name, has that view's number and the block as its body. -/
theorem place_named {v : Fin G.V} {M : Bytes} (h : G.view M = G.global κ v) :
    G.views.view (Names.named κ M) = G.index κ v ∧ G.views.body (Names.named κ M) = M := Names.place_named h
theorem named1_inj : Injective (named1 κ) := fun _ _ h =>
  Prod.ext (Names.named_inj (congrArg Prod.fst h)).2 (congrArg (·.2) h)
/-- The entries of a session's table lie in that session. -/
theorem within_ents (κ : Fin G.U) (ent : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (k : Fin G.K) :
    G.Within (G.offset κ + k) (G.ents κ ent) := by
  have own : ∀ j : ℕ, j < G.K → (G.offset κ + j) / G.K = κ.val := fun j hj => by
    show (κ.val * G.K + j) / G.K = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ k.pos, Nat.div_eq_of_lt hj, Nat.zero_add]
  intro j n e
  obtain ⟨h1, h2⟩ : G.offset κ ≤ j ∧ (j - G.offset κ) * G.L + n.val < G.V := by
    by_contra c; exact e (dif_neg c)
  have h3 : j - G.offset κ < G.K := lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right ..) h2) (Nat.zero_le G.L)
  rw [own k k.isLt, ← own _ h3, Nat.add_sub_cancel' h1]
/-- The entries of key `k` of session `κ`, as the views game takes them. -/
theorem ents_key (κ : Fin G.U) (ent : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (k : Fin G.K) (n : Fin G.L) :
    G.ents κ ent (G.offset κ + k) n =
      (ent (slotView k n)).map fun e => (⟨e.1.val % G.L, Nat.mod_lt _ n.pos⟩, e.2) := by
  have e2 : G.offset κ + k.val - G.offset κ = k.val := Nat.add_sub_cancel_left ..
  have h : G.offset κ ≤ G.offset κ + k.val ∧ (G.offset κ + k.val - G.offset κ) * G.L + n.val < G.V :=
    ⟨Nat.le_add_right .., by rw [e2]; exact (slotView k n).isLt⟩
  unfold Setting.ents
  rw [dif_pos h]
  congr 2
  exact Fin.ext (by show _ = k.val * G.L + n.val; simp only [e2])
theorem entAt_ents (κ : Fin G.U) (ent : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (v : Fin G.V) (hL : 0 < G.L) :
    Views.entAt (St := G.views) (G.ents κ ent (G.offset κ + keyOf v)) (G.index κ v) =
      (ent v).map fun e => (⟨e.1.val % G.L, Nat.mod_lt _ hL⟩, e.2) := by
  have h : G.index κ v % G.views.L < G.views.L := Nat.mod_lt _ hL
  unfold Views.entAt
  refine (dif_pos h).trans ((ents_key κ ent (keyOf v) ⟨G.index κ v % G.L, h⟩).trans ?_)
  congr 2
  refine Fin.ext ?_
  show v.val / G.L * G.L + G.index κ v % G.L = v.val
  rw [index_mod, Nat.div_add_mod']
theorem rising_ents {ent : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))} (h : π.Entries ent) (κ : Fin G.U) (k : Fin G.K) :
    Views.Rising (St := G.views) (G.ents κ ent (G.offset κ + k)) := by
  intro n n' hn x y hx hy
  replace hx := (ents_key κ ent k n).symm.trans hx
  replace hy := (ents_key κ ent k n').symm.trans hy
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 hy
  have hv : slotView k n < slotView k n' := by
    show k.val * G.L + n.val < k.val * G.L + n'.val
    exact Nat.add_lt_add_left hn _
  have lt : e.1.val < e'.1.val := h.2 _ _ e.1 e'.1 e.2 e'.2 hv he he'
  have d1 : e.1.val / G.L = k.val := (h.1 _ e.1 e.2 he).2.trans (congrArg Fin.val (keyOf_slotView k n))
  have d2 : e'.1.val / G.L = k.val := (h.1 _ e'.1 e'.2 he').2.trans (congrArg Fin.val (keyOf_slotView k n'))
  have m1 := Nat.div_add_mod' e.1.val G.L
  have m2 := Nat.div_add_mod' e'.1.val G.L
  rw [d1] at m1; rw [d2] at m2
  show e.1.val % G.L < e'.1.val % G.L
  omega
theorem finRange_views : List.finRange G.V = (List.finRange G.K).flatMap fun k => (List.finRange G.L).map (slotView k) := by
  rw [← List.ofFn_id, List.ofFn_mul, List.flatMap_def, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [List.ofFn_eq_map]
  rfl

/-! ## Other sessions -/
theorem key_index_ne {τ : Fin G.U} (h : τ ≠ κ) {k k' : Fin G.K} : G.offset τ + k ≠ G.offset κ + k' :=
  fun e => h (Fin.ext (mul_add_inj k.isLt k'.isLt e).1)
theorem index_ne {τ : Fin G.U} (h : τ ≠ κ) {v v' : Fin G.V} : G.index τ v ≠ G.index κ v' := fun e =>
  key_index_ne h ((index_div τ v).symm.trans ((congrArg (· / G.views.L) e).trans (index_div κ v')))
theorem Own.away {τ : Fin G.U} {σ σ' : Joint G} (k : Own τ σ) (w : Away τ σ σ') : Own τ σ' := by
  have pL := w.procL
  have hd : heldDeal σ'.L.s τ = heldDeal σ.L.s τ := heldDeal_congr fun l => by rw [pL]
  have hp : heldPlan σ'.L.s τ = heldPlan σ.L.s τ := heldPlan_congr fun l => by rw [pL]
  have hD : σ'.L.s.HoldsDeal τ = σ.L.s.HoldsDeal τ := funext fun _ => funext fun _ => propext (holdsDeal_congr fun l => by rw [pL])
  have hP : σ'.L.s.HoldsPlan τ = σ.L.s.HoldsPlan τ := funext fun _ => funext fun _ => propext (holdsPlan_congr fun l => by rw [pL])
  have hm : marksOf τ σ'.R = marksOf τ σ.R := by simp only [marksOf, w.keyed, w.tabled, w.dealtV]
  refine ⟨?_, ?_, fun j e => ?_, fun j e => ?_, fun j e => ?_, fun j e => ?_, fun j e n => ?_,
    fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := k.inv
    rw [← w.sent, ← w.dealt] at i1; rw [← w.sent, ← pL] at i2; rw [← pL] at i3 i6; rw [← hD, ← pL] at i4; rw [← hP, ← pL] at i5
    exact ⟨i1, i2, i3, i4, i5, i6⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := k.votes
    rw [← pL] at i1 i2 i3 i4 i5
    exact ⟨fun l v hl => (w.v1 l v).trans (i1 l v hl), fun l v hl => (w.v3 l v).trans (i2 l v hl),
      fun l j hl => (w.tabs l j).trans (i3 l j hl), fun l j t hl e => w.keys j ▸ i4 l j t hl e, fun l hl e => w.tabled ▸ i5 l hl e⟩
  · obtain ⟨π, i0, y, key, h1, h2, h3, h4, h5, h6, h7, h8, pads, ht, hq⟩ := k.kd j (hm ▸ e)
    refine ⟨π, i0, y, key, hp.trans h1, h2, w.lotsL ▸ h3, (w.keys j).trans h4, h5, h6, w.coinsK ▸ h7,
      fun i hi => w.lotsL ▸ h8 i hi, pads, ht, fun i => ?_⟩
    rcases hq i with ⟨op, e1⟩ | e1 | ⟨hc, hn⟩
    · exact .inl ⟨op, (w.own _ _).trans e1⟩
    · exact .inr (.inl (w.late e1))
    · exact .inr (.inr ⟨hc, fun op pad' e1 => hn op pad' ((w.own _ _).symm.trans e1)⟩)
  · have := k.kf j (hm ▸ e)
    unfold KeyFree at this ⊢
    rw [hd, w.lotsL, w.keys]; exact this
  · have := k.nd j (hm ▸ e)
    unfold NonceOK at this ⊢
    rw [hp, w.lotsL, w.nonces, w.coinsN]; exact this
  · have := k.pd j (hm ▸ e)
    unfold PlacesOK Drawn at this ⊢
    rw [hp, w.lotsL]; exact this
  · rw [w.nonces]; exact k.tf j (hm ▸ e) n
  · have := k.lf (hm ▸ e)
    unfold KeptFree at this ⊢
    rw [hd, w.lotsL]; exact this
  · obtain ⟨d, φ, ρ, w1, w2, w3, w4, w5, w6⟩ := k.sd (hm ▸ e)
    have he : σ'.L.s.echoers τ d = σ.L.s.echoers τ d := echoers_congr fun l => by rw [pL]
    rw [← hd] at w1; rw [← w.rowsL, ← w.rowsR] at w3; rw [← he, ← pL] at w4; rw [← pL, ← w.procR] at w5 w6
    exact ⟨d, φ, ρ, w1, fun v => w.locks v ▸ w2 v, w3, w4, w5, w6⟩
  · obtain ⟨w1, w2, w3, w4⟩ := k.sf (hm ▸ e)
    rw [← w.rowsL] at w2; rw [← pL] at w3 w4
    exact ⟨fun v => (w.locks v).trans (w1 v), w2, w3, w4⟩
  · exact ⟨fun e => w.keyed ▸ k.flags.keyed (w.tabled ▸ e), fun v v' e => w.dealtV ▸ k.flags.dealt v v' (w.dealtV ▸ e)⟩
theorem Rel.own {σ : Joint G} (h : Rel κ σ) : Own κ σ :=
  ⟨h.link.inv, h.link.votes, h.link.kd, h.link.kf, h.link.nd, h.link.pd, h.link.tf, h.link.lf, h.link.sd, h.link.sf, h.flags⟩
/-- The relation holds for each session at once. -/
theorem Rel.centre {σ : Joint G} (h : Rel κ σ) (τ : Fin G.U) : Rel τ σ := by
  by_cases e : τ = κ
  · exact e ▸ h
  have o := h.link.others τ e
  have d := h.link.draws
  exact ⟨⟨h.link.tabs, h.link.fresh, ⟨d.sent, d.seeds, d.masters, d.lotOp, d.lotEq, d.rows, d.pre⟩, h.link.same,
    fun τ' _ => if c : τ' = κ then c ▸ h.own else h.link.others τ' c, o.inv, o.votes, o.kd, o.kf, o.nd, o.pd, o.tf, o.lf,
    o.sd, o.sf⟩, o.flags⟩
end Freshet.Dealing.LazyViews
