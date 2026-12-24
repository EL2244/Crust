import Refine.MoulinMajorityFull.Proof.WireFieldTakers
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Loops
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {cr : quorum.Quorum} {t : MoulinMajority.Task G}

def entriesFrom (t : MoulinMajority.Task G) (c : wire.Field) (p e : ℕ) : List wire.Vector :=
  ((List.range' p (e - p)).map (entryAt t c)).flatten
theorem entriesFrom_step (c : wire.Field) {p e : ℕ} (h : p < e) :
    entriesFrom t c p e = entryAt t c p ++ entriesFrom t c (p + 1) e := by
  unfold entriesFrom
  rw [show e - p = (e - (p + 1)) + 1 by omega, List.range'_succ]
  simp
theorem entriesFrom_end (c : wire.Field) {p e : ℕ} (h : e ≤ p) : entriesFrom t c p e = [] := by
  simp [entriesFrom, show e - p = 0 by omega]
theorem entryAt_le (c : wire.Field) (p : ℕ) : (entryAt t c p).length ≤ c.entry.val.length + c.other_entry.val.length := by
  unfold entryAt; split <;> omega

theorem common_loop0_spec (hc : QuorumIs cr t) (hs : Small t) (i : U32) (n : wire.Name) (i1 : U8)
    (v v1 : alloc.vec.Vec wire.Vector) (s s1 : Side) (pk : alloc.sync.Arc packed.routes.Packing)
    (nm : alloc.vec.Vec U8) (e : Usize) (form : alloc.vec.Vec wire.Vector) (p : Usize)
    (hp : p.val ≤ e.val) (room : form.val.length + (e.val - p.val) * (v.val.length + v1.val.length) ≤ Usize.max) :
    wire.Field.common_in_loop0 i n i1 v v1 s s1 pk nm cr e form p ⦃ r => r.val = form.val ++
      entriesFrom t ⟨i, n, i1, v, v1, s, s1, pk, nm⟩ p.val e.val ⦄ := by
  set c : wire.Field := ⟨i, n, i1, v, v1, s, s1, pk, nm⟩
  unfold wire.Field.common_in_loop0
  refine loop.spec_decr_nat (fun x => e.val - x.2.val) (fun x => p.val ≤ x.2.val ∧ x.2.val ≤ e.val ∧
    x.1.val ++ entriesFrom t c x.2.val e.val = form.val ++ entriesFrom t c p.val e.val ∧
    x.1.val.length + (e.val - x.2.val) * (v.val.length + v1.val.length) ≤ Usize.max) _ _ _ ?_ ⟨le_rfl, hp, rfl, room⟩
  rintro ⟨f, k⟩ ⟨a1, a2, a3, a4⟩
  unfold wire.Field.common_in_loop0.body
  dsimp only at *
  split
  · rename_i hk
    have hk' : k.val < e.val := hk
    have le := entryAt_le (t := t) c k.val
    have st := entriesFrom_step (t := t) c hk'
    refine spec_bind (entry_of_spec' hc hs c k) fun x hx => ?_
    have hm : (e.val - k.val) * (v.val.length + v1.val.length) = (e.val - (k.val + 1)) * (v.val.length + v1.val.length) + (v.val.length + v1.val.length) := by
      rw [show e.val - k.val = (e.val - (k.val + 1)) + 1 by omega, Nat.succ_mul]
    have ev : c.entry.val.length + c.other_entry.val.length = v.val.length + v1.val.length := rfl
    have hx1 : v.val.length + v1.val.length ≤ (e.val - k.val) * (v.val.length + v1.val.length) :=
      Nat.le_mul_of_pos_left _ (by omega)
    refine spec_bind (vec_extend_spec f x (by rw [hx]; omega)) fun f' hf' => ?_
    step*
  · rename_i hk
    have hk' : ¬ k.val < e.val := hk
    simp only [spec_ok]
    rw [← a3, entriesFrom_end c (by omega), List.append_nil]

theorem common_loop1_spec (hc : QuorumIs cr t) (hs : Small t) (i : U32) (n : wire.Name) (i1 : U8)
    (v v1 : alloc.vec.Vec wire.Vector) (s s1 : Side) (pk : alloc.sync.Arc packed.routes.Packing)
    (nm : alloc.vec.Vec U8) (e : Usize) (form : alloc.vec.Vec wire.Vector) (p : Usize)
    (hp : p.val ≤ e.val) (room : form.val.length + (e.val - p.val) * (v.val.length + v1.val.length) ≤ Usize.max) :
    wire.Field.common_in_loop1 i n i1 v v1 s s1 pk nm cr e form p ⦃ r => r.val = form.val ++
      entriesFrom t ⟨i, n, i1, v, v1, s, s1, pk, nm⟩ p.val e.val ⦄ := by
  have := common_loop0_spec hc hs i n i1 v v1 s s1 pk nm e form p hp room
  unfold wire.Field.common_in_loop0 wire.Field.common_in_loop0.body at this
  unfold wire.Field.common_in_loop1 wire.Field.common_in_loop1.body
  exact this

theorem forall₂_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} : ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g →
    List.Forall₂ (fun a b => a ∈ l₁ ∧ f a = g b) l₁ l₂
  | [], [], _ => .nil
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons ⟨List.mem_cons_self .., h.1⟩ ((forall₂_of_map_eq h.2).imp fun _ _ x => ⟨List.mem_cons_of_mem _ x.1, x.2⟩)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem entries_forms (c : wire.Field) (s : Side) (g : Party G → Form × ℕ)
    (h : ∀ p, inSide t s p → (hp : p < (allParties t).length) → PieceIs (entryAt t c p) (g (allParties t)[p])) :
    FormsAre (entriesFrom t c (placesOf t s).1 (placesOf t s).2) ((sideParties t s).map g) := by
  refine ⟨_, rfl, ?_⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine (forall₂_of_map_eq (sideParties_map t s)).imp fun p y ⟨hm, e⟩ => ?_
  obtain ⟨hp, rfl⟩ : ∃ hp : p < (allParties t).length, (allParties t)[p] = y := by
    rw [List.getElem?_eq_some_iff] at e; exact e
  rw [List.mem_range'_1] at hm
  exact h p ⟨hm.1, by omega⟩ hp

theorem listed_from {c : wire.Field} (hb : (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max)
    (s : Side) : (alloc.vec.Vec.new wire.Vector).val.length +
      ((placesOf t s).2 - (placesOf t s).1) * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max := by
  have h1 := placesOf_le_length t s
  have h2 : (alloc.vec.Vec.new wire.Vector).val.length = 0 := rfl
  rw [h2, Nat.zero_add]
  exact le_trans (Nat.mul_le_mul_right _ (by omega : (placesOf t s).2 - (placesOf t s).1 ≤ (allParties t).length)) hb

theorem common_in_plain (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field}
    {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f) (np : ∀ m, f ≠ .packed m)
    (hb : (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max) :
    c.common_in cr ⦃ r => FormsAre r.val (f.common t) ⦄ := by
  unfold wire.Field.common_in
  refine spec_bind (route_is c) fun r hr => ?_
  subst hr
  obtain ⟨hsend, -, hk⟩ := hf
  cases f
  case packed => exact absurd rfl (np _)
  case clear => exact hk.elim
  case nonces =>
    obtain ⟨k0, ⟨v, hv, ho⟩, heq⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat]
    refine spec_bind (quorum_places_spec hc hs _) fun rg ⟨h1, h2⟩ => ?_
    refine spec_mono (common_loop0_spec hc hs _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h1, h2]; exact placesOf_le _ _)
      (by rw [h1, h2]; exact listed_from hb _)) fun r e => ?_
    rw [e, h1, h2]
    simp only [alloc.vec.Vec.new]
    have := entries_forms (t := t) c c.from (fun _ => ([], 64)) fun p _ _ => by
      have : entryAt t c p = [v] := by unfold entryAt; split <;> simp [heq, hv]
      rw [this]; exact ⟨[], [v], rfl, .nil, .inr ⟨v, rfl, ho⟩⟩
    simpa [Field.common, hsend, Field.senders] using this
  case list x =>
    obtain ⟨k0, hx, heq⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat]
    refine spec_bind (quorum_places_spec hc hs _) fun rg ⟨h1, h2⟩ => ?_
    refine spec_mono (common_loop0_spec hc hs _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h1, h2]; exact placesOf_le _ _)
      (by rw [h1, h2]; exact listed_from hb _)) fun r e => ?_
    rw [e, h1, h2]
    simp only [alloc.vec.Vec.new]
    have := entries_forms (t := t) c c.from (fun j => ((Field.list x : MoulinMajority.Field G).entry t j, 0)) fun p _ _ => by
      have : entryAt t c p = c.entry.val := by unfold entryAt; split <;> simp [heq]
      rw [this]; exact ⟨c.entry.val, [], by simp, hx, .inl ⟨rfl, rfl⟩⟩
    rw [hsend] at this
    simpa [Field.common] using this
  case echo w by' to' x more =>
    obtain ⟨k0, -, hx, ho, -⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat]
    refine spec_bind (quorum_places_spec hc hs _) fun rg ⟨h1, h2⟩ => ?_
    refine spec_mono (common_loop1_spec hc hs _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h1, h2]; exact placesOf_le _ _)
      (by rw [h1, h2]; exact listed_from hb _)) fun r e => ?_
    rw [e, h1, h2]
    simp only [alloc.vec.Vec.new]
    have := entries_forms (t := t) c c.from (fun j => ((Field.echo w by' to' x more : MoulinMajority.Field G).entry t j, 0)) fun p _ hp => by
      have d := addsEnd_echo ok k0 hp
      unfold entryAt
      by_cases hd : p < addsEnd t c
      · rw [if_pos hd]
        exact ⟨c.entry.val, [], by simp, by simpa [Field.entry, d.1 hd, VecsAre] using hx, .inl ⟨rfl, rfl⟩⟩
      · rw [if_neg hd]
        exact ⟨c.other_entry.val, [], by simp, by simpa [Field.entry, mt d.2 hd, VecsAre] using ho, .inl ⟨rfl, rfl⟩⟩
    rw [hsend] at this
    simpa [Field.common] using this
  case sum by' x =>
    obtain ⟨k0, hx, -⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat, vector_clone', spec_ok]
    exact ⟨[c.entry.val], by simp, .cons ⟨c.entry.val, [], by simp, hx, .inl ⟨rfl, rfl⟩⟩ .nil⟩
  case word k =>
    obtain ⟨k0, ⟨v, hv, ho⟩, -⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat, vector_clone', spec_ok, Field.common]
    exact ⟨[c.entry.val], by simp, .cons ⟨[], [v], by simp [hv], .nil, .inr ⟨v, rfl, ho⟩⟩ .nil⟩
  case image k =>
    obtain ⟨k0, hx, -⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat, vector_clone', spec_ok, Field.common]
    exact ⟨[c.entry.val], by simp, .cons ⟨c.entry.val, [], by simp, hx, .inl ⟨rfl, rfl⟩⟩ .nil⟩
  case ciphertexts =>
    obtain ⟨k0, -⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat, spec_ok, Field.common]
    exact ⟨[], rfl, .nil⟩
  case deal =>
    obtain ⟨k0, -⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat, spec_ok, Field.common]
    exact ⟨[], rfl, .nil⟩
  case toCoordinator =>
    obtain ⟨k0, -⟩ := hk
    cases kept <;> simp only [Bool.false_eq_true, if_false, if_true] at k0 <;> rw [routeOf_kind k0 (by norm_num)] <;>
      simp only [routeOfNat, spec_ok, Field.common] <;> exact ⟨[], rfl, .nil⟩
  case octets =>
    obtain ⟨k0, -⟩ := hk
    rw [routeOf_kind k0 (by norm_num)]
    simp only [routeOfNat, spec_ok, Field.common]
    exact ⟨[], rfl, .nil⟩
  case batched =>
    obtain ⟨k0, -⟩ := hk
    rw [routeOf_eight (by omega)]
    simp only [spec_ok, Field.common]
    exact ⟨[], rfl, .nil⟩
theorem common_in_spec' (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field}
    {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f)
    (hb : (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max) :
    c.common_in cr ⦃ r => Shaped r.val (commonAt t f) ∧
      r.val.length ≤ piecesCount (commonAt t f) + if isPacked f then 1 else 0 ⦄ := by
  by_cases np : ∀ m, f ≠ .packed m
  · rw [commonAt_eq (np _)]
    exact spec_mono (common_in_plain hc hs ok hf np hb) fun r h => ⟨h.shaped, (FormsAre.length_le h).trans (Nat.le_add_right _ _)⟩
  push Not at np
  obtain ⟨m, rfl⟩ := np
  obtain ⟨-, -, k0, -, -, ⟨-, -, cm⟩, -⟩ := hf
  unfold wire.Field.common_in
  refine spec_bind (route_is c) fun r hr => ?_
  subst hr
  by_cases two : m = 2
  · rw [if_pos two] at k0
    rw [routeOf_nine k0, commonAt_eq (by simp [two])]
    exact (spec_ok _).2 ⟨formed_nil.1, Nat.zero_le _⟩
  rw [if_neg two] at k0 cm
  rw [routeOf_ten k0]
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, vector_clone', spec_ok, if_true]
  obtain ⟨v, u, hv, hu, e⟩ := List.forall₂_cons_right_iff.1 cm
  obtain rfl := List.forall₂_nil_right_iff.1 hu
  refine ⟨?_, by rw [e]; simp [isPacked]⟩
  by_cases el : m = 11
  · rw [if_pos el] at cm
    rw [commonAt, if_pos (by rw [el])]
    exact FormsAre.shaped ⟨[c.packing.val.common.val], by simp, .cons ⟨c.packing.val.common.val, [], by simp, cm, .inl ⟨rfl, rfl⟩⟩ .nil⟩
  · rw [if_neg el] at hv
    rw [commonAt_eq (by simp [el]), e]
    exact shaped_empty hv
end Refine.MoulinMajorityFull.Loops
