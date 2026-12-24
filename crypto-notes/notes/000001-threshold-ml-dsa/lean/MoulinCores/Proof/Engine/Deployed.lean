import MoulinCores.Statement.Engine.Deployed
import MoulinCores.Proof.Engine.Wired.Places
import SeedEngine.Proof.PlainSeparates
import SeedEngine.Proof.Moduli

/-! # A deployment in bounds gives rules in bounds for each pair of sets -/
noncomputable section
namespace MoulinCores.Run
namespace Deploy
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Plan}

@[simp] theorem of_at (l : F.Row) : Row.of (l.at C C') = l := by cases l <;> rfl
@[simp] theorem at_of (l : (F.setting C C').Line) : (Row.of l).at C C' = l := by cases l <;> rfl
theorem leaf_injective : Injective (Leaf.at (F := F) C C') := by
  rintro (_ | _ | _) (_ | _ | _) h <;> cases h <;> rfl
theorem leaf_surjective : Surjective (Leaf.at (F := F) C C') := by
  rintro (⟨c, i⟩ | ⟨⟨_, t⟩, i⟩ | ⟨⟨_, t⟩, i⟩)
  exacts [⟨.num c i, rfl⟩, ⟨.nu t i, rfl⟩, ⟨.quot t i, rfl⟩]
theorem uses_iff (j) (l : F.Leaf) : (o.program' (L.at C C')).Uses j (l.at C C') ↔ o.Owns j l := by
  cases l with
  | num c i => exact ⟨fun h => (mem_filter.1 h.1).2, fun h => ⟨mem_filter.2 ⟨mem_univ _, h⟩, (by decide : ∀ i, gammaWeight i ≠ 0) i⟩⟩
  | _ => exact Iff.rfl

theorem role_products {x S φ} (h : (o.program' (L.at C C')).role x = .kept S φ ∨ ∃ how, (o.program' (L.at C C')).role x = .opened S φ how) :
    S = L.panel x ∧ o.products x = some φ.prods.length := by
  change o.role _ x = _ ∨ ∃ how, o.role _ x = _ at h
  cases x <;> simp only [Order.role] at h <;> split_ifs at h with hx <;> rcases h with h | ⟨_, h⟩ <;> cases h <;>
    exact ⟨rfl, (if_pos hx).trans (by simp [quad, squared, Order.coverForm, Order.differenceForm])⟩
theorem checked_iff (x) : (o.program' (L.at C C')).Checked x ↔ (o.products x).isSome := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨S, φ, h⟩ | ⟨how, S, φ, h⟩
    · rw [(role_products (.inl h)).2]; rfl
    · rw [(role_products (.inr ⟨_, h⟩)).2]; rfl
  · cases x <;> simp only [Order.products] at h <;> first
      | exact absurd h Bool.false_ne_true
      | (split_ifs at h with hx
         · first | exact .inl ⟨_, _, if_pos hx⟩ | exact .inr ⟨_, _, _, if_pos hx⟩
         · exact absurd h Bool.false_ne_true)
theorem into_iff (s : Sort') (c : Ring) :
    ((o.program' (L.at C C')).into s c).isSome ↔ s.ring = some c ∧ (c ≠ .two → (L.at C C').Has c) := by
  rcases s with _ | _ | _ | n | _ | _ | _ | _ <;> rcases c with _ | _ | _ | _ <;> simp [Order.program', Sort'.ring]
/-- The plan names the further ring of the program, if it names rings. -/
def Needs (L : F.Plan) (o : F.Order) : Prop :=
  ∀ R, L.rings = some R → (o.program = .nonces → .more false ∈ R) ∧ (o.program = .kits → .more true ∈ R)
theorem needs (ok : L.Ok o) : Needs L o := fun R h => ⟨(ok.rings R h).2.2.1, (ok.rings R h).2.2.2.1⟩
theorem has_of (ok : Needs L o) {x c} (hx : (o.products x).isSome) (hc : x.sort.ring = some c) (n : c ≠ .two) : (L.at C C').Has c := fun R h => by
  cases x <;> cases hc <;> first
    | exact (n rfl).elim
    | (simp only [Order.products] at hx
       split_ifs at hx with z
       · first | exact (ok R h).1 z.1 | exact (ok R h).2 z.1
       · cases hx)
theorem some_iff {q : Prop} {d : Decidable q} {n : ℕ} : (@ite _ q d (some n) none).isSome ↔ q := by split_ifs with h <;> simp [h]
theorem lies_iff (ok : Needs L o) (c : Ring) (l) : (o.program' (L.at C C')).Lies c l ↔ (o.row L c (.of l)).isSome := by
  cases l with
  | place x =>
    change _ ∧ _ ↔ Option.isSome (ite _ _ _)
    rw [checked_iff, into_iff]
    split_ifs with h
    · exact ⟨(·.1), fun z => ⟨z, h, has_of ok z h⟩⟩
    · simp [h]
  | claim n =>
    change Option.isSome (ite _ _ _) ∧ _ ↔ Option.isSome (ite _ _ _)
    rw [into_iff]
    by_cases h : o.New n.1.1 (F.home n.1.2.1) <;> by_cases h' : c = .two <;> simp [h, h', Sort'.ring, eq_comm]
  | _ => exact some_iff.symm
theorem row_length (ok : Needs L o) (c : Ring) (u W v l) : ((o.program' (L.at C C')).row c u W v l).prods.length = (o.row L c (.of l)).getD 0 := by
  by_cases h : (o.program' (L.at C C')).Lies c l
  swap
  · rw [row_of_not_lies h, Option.not_isSome_iff_eq_none.1 fun z => h ((lies_iff ok c l).2 z)]; rfl
  cases l with
  | place x =>
    have r : o.row L c (.place x) = o.products x := if_pos ((into_iff _ _).1 h.2).1
    simp only [Program.row, Row.of, r]
    split
    · rename_i e _; rw [(role_products (.inl e)).2]; simp [Program.formRow]
    · rename_i e _; rw [(role_products (.inr ⟨_, e⟩)).2]; simp [Program.formRow]
    · rename_i a b
      obtain ⟨ι, e⟩ := Option.isSome_iff_exists.1 h.2
      rcases h.1 with ⟨S, φ, z⟩ | ⟨how, S, φ, z⟩
      exacts [(a _ _ _ z e).elim, (b _ _ _ _ z e).elim]
  | claim n =>
    have hx : o.New n.1.1 (F.home n.1.2.1) := by_contra fun z => by
      have := h.1; change Option.isSome (ite _ _ _) at this; rw [if_neg z] at this; cases this
    have hc : c = .two := (Option.some.inj ((into_iff .bit c).1 h.2).1).symm
    have r : o.row L c (.claim n) = some (F.core.upper n.2).prods.length := if_pos ⟨hc, hx⟩
    simp only [Program.row, Row.of, r]
    split
    · rename_i e _
      cases (if_pos hx).symm.trans e
      simp [Program.formRow, quad]
    · rename_i a
      obtain ⟨ι, e⟩ := Option.isSome_iff_exists.1 h.2
      exact (a _ _ _ (if_pos hx) e).elim
  | coin b => obtain ⟨rfl, h'⟩ := h; exact (congrArg (Option.getD · 0) (show o.row L .two (.coin b) = some 0 from if_pos ⟨rfl, h'⟩)).symm
  | leaves j => obtain ⟨rfl, h'⟩ := h; exact (congrArg (Option.getD · 0) (show o.row L .two (.leaves j) = some 0 from if_pos ⟨rfl, h'⟩)).symm
  | layer j i =>
    obtain ⟨rfl, h'⟩ := h
    refine Eq.trans ?_ (congrArg (Option.getD · 0) (show o.row L .two (.layer j i) = some 1 from if_pos ⟨rfl, h'⟩)).symm
    exact congrArg (fun r : (F.setting C C').Row F.K.Λ => r.prods.length) (if_pos ⟨h'.1, (ends_iff ..).2 h'.2⟩)
theorem role_slot {x S φ} (h : (o.program' (L.at C C')).role x = .kept S φ ∨ ∃ how, (o.program' (L.at C C')).role x = .opened S φ how) :
    ∀ t ∈ φ.prods, t.1.slot = o.slot x := by
  change o.role _ x = _ ∨ ∃ how, o.role _ x = _ at h
  have q {Pub V : Type} (s) (φ : Quad Pub V) (π w) : ∀ t ∈ (quad (G := F.setting C C') s φ π w).prods, t.1.slot = s := fun t ht => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht; rfl
  have c (a c) : ∀ t ∈ (Order.coverForm (C := C) (C' := C') a c).prods, t.1.slot = F.nonceSlot a := fun t ht => by
    simp only [Order.coverForm, List.mem_map] at ht
    obtain ⟨i, -, e⟩ := ht
    exact e ▸ (show (Order.nonceWire (C := C) (C' := C') a i _).slot = _ from rfl)
  have r {k} (ϱ : (F.setting C C').Wire k) : ∀ t ∈ (squared ϱ).prods, t.1.slot = ϱ.slot := fun t ht => by rw [List.mem_singleton.1 ht]
  cases x <;> simp only [Order.role] at h <;> split_ifs at h with hx <;> rcases h with h | ⟨_, h⟩ <;> cases h
  exacts [q _ _ _ _, q _ _ _ _, q _ _ _ _, r _, r _, q _ _ _ _, c _ _, q _ _ _ _, r _, nofun, q _ _ _ _]
theorem row_slot (c : Ring) (u W v l) : ∀ t ∈ ((o.program' (L.at C C')).row c u W v l).prods, t.1 = o.rowSlot (.of l) := by
  cases l with
  | place x =>
    simp only [Program.row]
    split
    · rename_i e _; exact fun t ht => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; exact role_slot (.inl e) y hy
    · rename_i e _; exact fun t ht => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; exact role_slot (.inr ⟨_, e⟩) y hy
    · exact nofun
  | claim n =>
    simp only [Program.row]
    split
    · rename_i e _
      change ite _ _ _ = _ at e
      split_ifs at e
      cases e
      exact fun t ht => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; rfl
    · exact nofun
  | coin b => cases c <;> exact nofun
  | leaves j => cases c <;> exact nofun
  | layer j i =>
    rcases c with _ | _ | _
    · simp only [Program.row, Program.linkRow]
      split_ifs
      exacts [fun t ht => by obtain rfl := List.mem_singleton.1 ht; rfl, nofun]
    all_goals exact nofun
theorem entries_length (ok : Needs L o) (c : Ring) (u W v s) : ((o.program' (L.at C C')).entries c u W v s).length =
    (L.rows.map fun l => if o.rowSlot l = s then (o.row L c l).getD 0 else 0).sum := by
  rw [Program.entries, List.length_flatMap]
  change (List.map _ (L.rows.map (Row.at C C'))).sum = _
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  have sl := row_slot (o := o) (L := L) c u W v (l.at C C')
  rw [of_at] at sl
  rw [comp_apply, List.length_map]
  split_ifs with h
  · rw [List.filter_eq_self.2 fun t ht => by simpa using (sl t ht).trans h, row_length ok, of_at]
  · rw [List.filter_eq_nil_iff.2 fun t ht => by simpa using fun e => h ((sl t ht).symm.trans e)]; rfl
theorem round_checked {x} (h : (o.program' (L.at C C')).Checked x) : (o.program' (L.at C C')).round x = o.round x := by
  rcases h with ⟨S, φ, h⟩ | ⟨_, S, φ, h⟩ <;> simp only [Order.program'] at h ⊢ <;> rw [h]
theorem inside (c : Ring) (A) (s : Sort') : (o.program' (L.at C C')).Inside c A s := by
  intro ι e
  rcases s with _ | _ | _ | n | n | _ | _ | _ <;> rcases c with _ | _ | _ | _ <;>
    first | cases e | (change ite _ _ _ = _ at e; split_ifs at e; cases e)
  · refine ⟨one_mem _, ?_⟩
    rintro _ ⟨b, rfl⟩
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl
    exacts [by rw [map_zero, map_zero]; exact zero_mem _, by rw [map_one, map_one]; exact one_mem _]
  all_goals
    refine ⟨pow_mem (ofNat_mem A 2) _, ?_⟩
    rintro _ ⟨b, rfl⟩
    rw [← ZMod.natCast_zmod_val b, map_natCast, map_natCast]
    exact natCast_mem A _
theorem separates (ok : L.Ok o) : (o.program' (L.at C C')).Separates := basesSeparate _ _ fun c a => by
  have key : ∀ (A : Subring (F.check c).Λ) (A' : Subring ((F.setting C C').ring c).Λ), (A = ⊤ → A' = ⊤) →
      (∀ l, (o.row L c l).isSome → L.pair l = a → l.Whole → A = ⊤) →
      ∀ l, (o.program' (L.at C C')).Lies c l → (o.program' (L.at C C')).pair l = a → (o.program' (L.at C C')).Within c A' l := fun A A' t w l h e => by
    cases l with
    | place x => exact inside _ _ _
    | claim n => exact inside _ _ _
    | _ => exact t (w _ ((lies_iff (needs ok) c _).1 h) e trivial)
  obtain ⟨A, w, free⟩ := ok.groups c a
  let g : {l // (o.program' (L.at C C')).Lies c l ∧ (o.program' (L.at C C')).pair l = a} → {l // (o.row L c l).isSome ∧ L.pair l = a} :=
    fun l => ⟨.of l.1, (lies_iff (needs ok) c _).1 l.2.1, l.2.2⟩
  have inj : Injective g := fun l l' e => Subtype.ext (by rw [← at_of l.1, ← at_of l'.1]; exact congrArg (fun x => Row.at C C' x.1) e)
  rcases c with _ | _ | _ <;> exact ⟨A, key A A id w, free.comp g inj⟩

theorem fair_conj {α β τ : Type} {_ : Fintype α} {_ : Nonempty α} {_ : Fintype β} {_ : Nonempty β} {_ : Fintype (α × τ)} {_ : Nonempty (α × τ)}
    {_ : Fintype (β × τ)} {_ : Nonempty (β × τ)} (e : α ≃ β) {g : α × τ → α} (h : (unif (α × τ)).map g = unif α) :
    (unif (β × τ)).map (fun a => e (g (e.symm a.1, a.2))) = unif β := by
  change (unif (β × τ)).map (e ∘ g ∘ (e.symm.prodCongr (.refl τ))) = _
  rw [← PMF.map_comp, ← PMF.map_comp, unif_map_equiv, h, unif_map_equiv]
theorem fair (ok : L.Ok o) : (o.program' (L.at C C')).Fair :=
  ⟨fun r => fair_conj (Coins.at C C') (ok.fair.1 r), fun b => fair_conj (.refl _) (ok.fair.2 b)⟩
theorem tests (ok : L.Ok o) {R} (h : L.rings = some R) (c : Ring) (t : (o.program' (L.at C C')).Tests c) : c ∈ R := by
  obtain ⟨two, odd, -, -, folds⟩ := ok.rings R h
  rcases t with ⟨s, t⟩ | t | ⟨l, rfl | ⟨_, rfl, -⟩⟩
  · by_cases z : c = .two
    exacts [z ▸ two, ((into_iff s c).1 t).2 z R h]
  exacts [folds c t, two, odd l]
theorem spare_iff {L : F.Layout C C'} : (o.program' L).Spare ↔ o.Spare := Iff.rfl
theorem rules_ok {D : F.Deployment} (ok : ∀ o : F.Order, o.size ≤ F.most → (D.plan o).Ok o) : (D.rules C C').Ok := fun o ho => by
  have ok := ok o ho
  refine ⟨fun x S φ h => ?_, ok.wide, ok.narrow, fun j hj => ⟨(ok.trees j hj).1, fun x l h => ?_, fun l h => ?_⟩, ⟨?_, fun l => ?_⟩,
    fun c => ⟨(ok.blocks.1 c).1, (ok.blocks.1 c).2, fun h => ?_⟩, fun c u W v s => ?_, separates ok, fun x b h => ?_,
    fun R h => ⟨tests ok h, needs ok R h⟩, fair ok⟩
  · rcases or_assoc.2 h with h | ⟨v, h⟩
    · obtain ⟨rfl, e⟩ := role_products (L := D.plan o) h
      obtain ⟨a, b, c⟩ := ok.panels x _ e
      exact ⟨a, b, fun z => c fun n => z (List.eq_nil_of_length_eq_zero n)⟩
    · obtain ⟨u, c⟩ := Wired.loose_iff.1 ⟨_, _, _, h⟩
      have k {S} (y : S ⊆ F.preparers o.crew ∧ 2 * p.f + 1 ≤ #S) : (o.program' ((D.plan o).at C C')).Panel S φ :=
        ⟨y.1, le_trans (show p.f + 1 ≤ 2 * p.f + 1 by omega) y.2, fun _ => y.2⟩
      cases x <;> try cases c
      · cases (Wired.role_tagLow u).symm.trans h; exact k (ok.tags _ _ u _ (.inl rfl))
      · cases (Wired.role_tagTop u).symm.trans h; exact k (ok.tags _ _ u _ (.inr rfl))
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (uses_iff j l).2 ((ok.trees j hj).2.1 x l e)
  · obtain ⟨l, rfl⟩ := leaf_surjective l
    obtain ⟨x, hx, one⟩ := (ok.trees j hj).2.2 l ((uses_iff j l).1 h)
    refine ⟨x, ⟨hx.1, congrArg (Option.map _) hx.2⟩, fun y hy => one y ⟨hy.1, ?_⟩⟩
    obtain ⟨l', e, z⟩ := Option.map_eq_some_iff.1 hy.2
    exact leaf_injective z ▸ e
  · exact ok.rows.1.map (LeftInverse.injective of_at)
  · exact at_of l ▸ List.mem_map_of_mem (ok.rows.2 _)
  · rcases c with _ | _ | _ | _
    exacts [by simp [Rules.profile], (h ok.blocks.2).elim, by simp [Rules.profile], by simp [Rules.profile]]
  · have := ok.folds c s
    simp only [← entries_length (C := C) (C' := C') (needs ok) c u W v s, List.length_eq_zero_iff] at this
    convert this using 1 <;> exact Iff.rfl
  · have r {y} (hy : (D.plan o).bundle y = some b) := round_checked (C := C) (C' := C') (L := D.plan o) ((checked_iff y).2 (ok.bundles y b hy).2.1)
    refine ⟨(ok.bundles x b h).1, (checked_iff x).2 (ok.bundles x b h).2.1, le_antisymm (le_sup (f := Program.round _) (mem_filter.2 ⟨mem_univ x, h⟩))
      (Finset.sup_le fun y hy => (((r (mem_filter.1 hy).2).trans ((ok.bundles x b h).2.2 y (mem_filter.1 hy).2)).trans (r h).symm).le)⟩

theorem widen_spec (hp : p.f ≤ p.N) (h : #C ≤ p.f) : C ⊆ widen p C ∧ #(widen p C) = p.f := by
  refine ⟨subset_union_left, ?_⟩
  have nd : ((Cᶜ.sort (· ≤ ·)).take (p.f - #C)).Nodup := (sort_nodup _ _).sublist (List.take_sublist _ _)
  rw [widen, card_union_of_disjoint, List.toFinset_card_of_nodup nd, List.length_take, length_sort, card_compl, Fintype.card_fin]
  · omega
  · exact disjoint_left.2 fun j hj z => mem_compl.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 z))) hj
theorem bound_eq (X : F.Rules C C') (k h m b : ℕ) :
    bound X.profile { hashes := h, steps := m, salts := m, tests := m, names := b } k 1 = F.error k h m b := by
  have a : X.profile.perCall = 14 * (1 / residues F.K.Λ + 1 / residues F.short.check.Λ + 1 / residues F.long.check.Λ : ℝ) := by
    change 14 * ∑ c ∈ ({.two, .more false, .more true} : Finset (F.setting C C').Rg), _ = _
    rw [sum_insert (by simp), sum_pair (by simp), add_assoc]; rfl
  have l : (F.setting C C').perLink = 1 / Common.q ^ F.sums + (Common.q + 1) * 2 ^ 43 / F.star := by
    simp [perLink]; norm_num
  have w : 1 + X.profile.width = p.N + F.most * p.slots + 3 := by change 1 + (p.N + F.most * p.slots + 2) = _; omega
  simp only [bound, error, Counts.all, Counts.calls, a, l, w, Fintype.card_fin, Nat.cast_one, one_mul]
end Deploy
open Deploy Finset SeedEngine

theorem deploys : Deploys := fun p F D k ok => by
  obtain ⟨a, b, c, e⟩ := ok.link
  refine ⟨fun C C' h => ⟨ok.profile, ok.frame, ⟨ok.sizes.1, h, a, b, c, F.pointsE.1, F.pointsE.2,
    fun _ => ok.frame.points.1, fun _ => ok.frame.slots.1, fun _ => e, fun _ => Proof.largeFits _⟩, rules_ok ok.plans, ok.fields.1,
    fun c => ?_⟩, fun C h => widen_spec ok.sizes.2 h⟩
  have := ok.fields.2 c
  rcases c with _ | _ | _ <;> exact this
theorem deployedBound (joined : JoinedOnEngine) : DeployedBound := fun p F D N d k ε a ok serve rings C C' few e P h h' h'' m b hP hb => by
  obtain ⟨x, y⟩ := deploys p F D k ok
  have := ((joined p F C C' (D.rules C C') N).2 d P h h' h'' m a serve hP).1 k b ε (x C C' (e ▸ (y C few).1)) rings hb
  rwa [bound_eq] at this

end MoulinCores.Run
