import MoulinTables.Statement.Engine.Deployed
import SeedEngine.Proof.PlainSeparates

/-! # A deployment in bounds gives rules in bounds for each pair of sets -/
noncomputable section
namespace MoulinTables.Run
namespace Deploy
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Frame
open MoulinCores.Run (Quad quad squared)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Plan}

theorem role_spec {x S φ} (h : (o.program (L.at C C')).role x = .kept S φ ∨ ∃ how, (o.program (L.at C C')).role x = .opened S φ how) :
    o.Has x.item ∧ S = L.panel x ∧ φ.prods.length = x.products ∧ ∀ t ∈ φ.prods, t.1.slot = slotOf x.item := by
  change o.role _ x = _ ∨ ∃ how, o.role _ x = _ at h
  have q {Pub V : Type} (s) (φ : Quad Pub V) (π w) : ∀ t ∈ (quad (G := F.setting C C') s φ π w).prods, t.1.slot = s := fun t ht => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht; rfl
  have c (a c) : ∀ t ∈ (coverForm (C := C) (C' := C') a c).prods, t.1.slot = F.nonceSlot a := fun t ht => by
    simp only [coverForm, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨i, -, e⟩ | ⟨i, -, e⟩ <;> exact e ▸ rfl
  have r {k} (ϱ : (F.setting C C').Wire k) : ∀ t ∈ (squared ϱ).prods, t.1.slot = ϱ.slot := fun t ht => by rw [List.mem_singleton.1 ht]
  rcases x with _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ <;> simp only [Order.role] at h <;> split_ifs at h with hx <;>
    rcases h with h | ⟨_, h⟩ <;> cases h <;>
    refine ⟨hx, rfl, by simp [quad, squared, coverForm, differenceForm, liftedForm, Spot.products], ?_⟩
  exacts [r _, q _ _ _ _, q _ _ _ _, q _ _ _ _, q _ _ _ _, q _ _ _ _, q _ _ _ _, q _ _ _ _, c _ _, nofun]
theorem checked_iff (x) : (o.program (L.at C C')).Checked x ↔ o.Has x.item := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨S, φ, h⟩ | ⟨how, S, φ, h⟩
    exacts [(role_spec (.inl h)).1, (role_spec (.inr ⟨_, h⟩)).1]
  · cases x <;> first | exact .inl ⟨_, _, if_pos h⟩ | exact .inr ⟨_, _, _, if_pos h⟩
theorem lies {c : Option Bool} {l} (h : (o.program (L.at C C')).Lies (ringAt C C' c) l) : ∃ x, l = .place x ∧ ∃ b, c = L.ring b ∧ o.Checks b x := by
  cases l with
  | place x =>
    have hx := (checked_iff x).1 h.1
    have := h.2
    refine ⟨x, rfl, ?_⟩
    rcases c with _ | c
    · refine ⟨false, rfl, hx, ?_⟩
      cases x <;> first | exact absurd this Bool.false_ne_true | simp
    · refine ⟨true, ?_, hx, ?_⟩
      · revert this
        generalize (F.setting C C').sort x = s
        cases c <;> cases z : L.small <;> cases s <;> simp [Plan.ring, ringAt, Order.program, Plan.at, z]
      · cases c <;> cases x <;> first | exact absurd this Bool.false_ne_true | simp
  | claim n => exact n.elim
  | coin b => exact absurd h.2 not_nonempty_empty
  | layer j i => exact absurd h.2.1 (notMem_empty _)
  | leaves j => exact absurd h.2 (notMem_empty _)
theorem lies' {c : Bool} {l} (h : (o.program (L.at C C')).Lies (ringAt C C' (L.ring c)) l) : ∃ x, l = .place x ∧ o.Checks c x := by
  obtain ⟨x, e, b, z, k⟩ := lies h
  refine ⟨x, e, ?_⟩
  cases b <;> cases c <;> first | exact k | cases z
theorem unused {l} : ¬ (o.program (L.at C C')).Lies (.more !L.small) l := fun h => by
  obtain ⟨x, -, b, z, -⟩ := lies (c := some !L.small) h
  cases b <;> simp [Plan.ring] at z
theorem row_le (c : Bool) (u W v s x) : (((o.program (L.at C C')).row (ringAt C C' (L.ring c)) u W v (.place x)).prods.filter fun t => t.1 = s).length ≤
    if o.Checks c x ∧ slotOf x.item = s then x.products else 0 := by
  by_cases h : (o.program (L.at C C')).Lies (ringAt C C' (L.ring c)) (.place x)
  swap
  · rw [row_of_not_lies h]; exact Nat.zero_le _
  obtain ⟨_, ⟨⟩, ch⟩ := lies' h
  have key {S φ} (e : (o.program (L.at C C')).role x = .kept S φ ∨ ∃ how, (o.program (L.at C C')).role x = .opened S φ how) {β : Type}
      (g : _ → F.R.Slot × β) (hg : ∀ t, (g t).1 = t.1.slot) :
      ((φ.prods.map g).filter fun t => t.1 = s).length ≤ if o.Checks c x ∧ slotOf x.item = s then x.products else 0 := by
    obtain ⟨-, -, n, sl⟩ := role_spec e
    split_ifs with z
    · exact (List.length_filter_le _ _).trans (by rw [List.length_map, n])
    · rw [List.filter_eq_nil_iff.2 fun t ht => ?_]; · rfl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      simpa using fun e' => z ⟨ch, (sl y hy).symm.trans ((hg y).symm.trans e')⟩
  simp only [Program.row]
  split
  · rename_i e _; exact key (.inl e) _ fun _ => rfl
  · rename_i e _; exact key (.inr ⟨_, e⟩) _ fun _ => rfl
  · exact Nat.zero_le _
theorem entries_le (c : Bool) (u W v s) : ((o.program (L.at C C')).entries (ringAt C C' (L.ring c)) u W v s).length ≤
    (L.rows.map fun x => if o.Checks c x ∧ slotOf x.item = s then x.products else 0).sum := by
  rw [Program.entries, List.length_flatMap]
  change (List.map _ (L.rows.map (fun x : F.Spot => Line.place (G := F.setting C C') x) ++ _)).sum ≤ _
  rw [List.map_append, List.sum_append, List.map_map, List.sum_eq_zero (l := List.map _ (Finset.toList _)) fun n hn => ?_, add_zero]
  · exact List.sum_le_sum fun x _ => by rw [comp_apply, List.length_map]; exact row_le c u W v s x
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    rw [row_of_not_lies fun h => ?_]; · rfl
    obtain ⟨x, e, -⟩ := lies h
    exact Set.mem_toFinset.1 (mem_toList.1 hl) x e
theorem ring_cases (L : F.Plan) (c : (F.setting C C').Rg) : (∃ b, c = ringAt C C' (L.ring b)) ∨ c = .more !L.small := by
  rcases c with _ | m | b
  exacts [.inl ⟨false, rfl⟩, m.elim, if z : b = L.small then .inl ⟨true, z ▸ rfl⟩ else .inr (congrArg _ (Bool.eq_not.2 z))]
theorem blocks_ring (b : Bool) : (o.program (L.at C C')).blocks (ringAt C C' (L.ring b)) = L.blocks b := by
  cases b
  exacts [rfl, if_pos rfl]
theorem blocks_unused : (o.program (L.at C C')).blocks (.more !L.small) = [] := if_neg (by simp)
theorem inside (c : (F.setting C C').Rg) (A) (s : Sort' p) : (o.program (L.at C C')).Inside c A s := by
  intro ι e
  have nat {Λ : Type} [CommRing Λ] (A : Subring Λ) (g : F.words.R →+* Λ) : ∀ w ∈ F.words.alg.range, g w ∈ A := by
    rintro _ ⟨b, rfl⟩
    rw [← ZMod.natCast_zmod_val b, map_natCast, map_natCast]
    exact natCast_mem A _
  cases s <;> rcases c with _ | m | _ | _ <;> first | cases e | skip
  · refine ⟨one_mem _, ?_⟩
    rintro _ ⟨b, rfl⟩
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl
    exacts [by rw [map_zero, map_zero]; exact zero_mem _, by rw [map_one, map_one]; exact one_mem _]
  · simp only [Order.program] at e
    split_ifs at e; cases e
    exact ⟨pow_mem (ofNat_mem A 2) _, nat A _⟩
  · simp only [Order.program] at e
    split_ifs at e; cases e
    exact ⟨pow_mem (ofNat_mem A 2) _, nat A _⟩
theorem separates (ok : L.Ok o) : (o.program (L.at C C')).Separates := basesSeparate _ _ fun c a => by
  obtain ⟨b, rfl⟩ | rfl := ring_cases L c
  swap
  · have : IsEmpty {l // (o.program (L.at C C')).Lies (.more !L.small) l ∧ (o.program (L.at C C')).pair l = a} := ⟨fun l => unused l.2.1⟩
    exact ⟨⊤, fun l h => (unused h).elim, linearIndependent_empty_type⟩
  obtain ⟨A, free⟩ := ok.groups b a
  let T := {l // (o.program (L.at C C')).Lies (ringAt C C' (L.ring b)) l ∧ (o.program (L.at C C')).pair l = a}
  have ex (l : T) : ∃ x : {x // o.Checks b x ∧ L.pair x = a}, l.1 = .place x.1 := by
    obtain ⟨l, h, e⟩ := l
    obtain ⟨x, rfl, c⟩ := lies' h
    exact ⟨⟨x, c, e⟩, rfl⟩
  choose g hg using ex
  have inj : Injective g := fun l l' e => Subtype.ext (by rw [hg l, hg l', e])
  have w (A') (l) (h : (o.program (L.at C C')).Lies (ringAt C C' (L.ring b)) l) : (o.program (L.at C C')).Within (ringAt C C' (L.ring b)) A' l := by
    obtain ⟨x, rfl, -⟩ := lies h
    exact inside _ _ _
  have same : (fun l : T => (o.program (L.at C C')).scale (ringAt C C' (L.ring b)) l.1) =
      fun l => (o.program (L.at C C')).scale (ringAt C C' (L.ring b)) (.place (g l).1) := funext fun l => by rw [hg l]
  cases b <;> refine ⟨A, fun l h _ => w _ l h, ?_⟩ <;> rw [same] <;> exact free.comp g inj
theorem checks (ok : L.Ok o) (x) (h : (o.program (L.at C C')).Checked x) : (o.program (L.at C C')).Checks x.sort := by
  have hx := (checked_iff x).1 h
  have ring (n) (e : x.sort = .ring n) : (o.program (L.at C C')).Checks (.ring n) := by
    cases z : L.small
    · exact ⟨.more false, by simp [Order.program, Plan.at, z]⟩
    · exact ⟨.more true, by simp [Order.program, Plan.at, z, ok.sizes z x n hx e]⟩
  cases x <;> first | exact ⟨.two, rfl⟩ | exact ring _ rfl

/-- The two forms of coins. -/
def coinsEquiv (C : Finset p.Party) (C' : Sets p.Party p.f) : (F.setting C C').Coins ≃ F.Coins where
  toFun := Coins.of C C'
  invFun := Coins.at C C'
  left_inv z := funext fun c => by rcases c with _ | m | _; exacts [rfl, m.elim, rfl]
  right_inv z := funext fun c => by cases c <;> rfl
theorem fair (ok : L.Ok o) : (o.program (L.at C C')).Fair := by
  refine ⟨fun r => ?_, fun _ => ext_mean fun _ => by simp [Order.program, mean_unif_prod]⟩
  have a : (o.program (L.at C C')).coins r = (coinsEquiv C C').symm ∘ L.coins r ∘ (coinsEquiv C C').prodCongr (.refl F.Tail) := rfl
  rw [a, ← PMF.map_comp, ← PMF.map_comp, unif_map_equiv, ok.fair, unif_map_equiv]

theorem rules_ok {D : F.Deployment} (many : 2 * p.f + 1 ≤ #p.preparers) (ok : ∀ o : F.Order, o.Fits → (D.plan o).Ok o) : (D.rules C C').Ok := fun o ho => by
  have ok := ok o ho
  refine ⟨fun x S φ h => ?_, ⟨Subset.rfl, many⟩, ⟨Subset.rfl, le_trans (by omega) many⟩, ⟨?_, fun l => ?_⟩, fun c => ?_, fun c u W v s => ?_,
    separates ok, fun x b h => ?_, fair ok, checks ok, fun z => z blocks_unused⟩
  · obtain ⟨hx, rfl, n, -⟩ := role_spec (L := D.plan o) h
    obtain ⟨a, b, c⟩ := ok.panels x hx
    exact ⟨a, b, fun z => c fun e => z (List.eq_nil_of_length_eq_zero (n.trans e))⟩
  · refine List.Nodup.append (ok.rows.1.map fun _ _ e => Line.place.inj e) (nodup_toList _) fun l hl hl' => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
    exact Set.mem_toFinset.1 (mem_toList.1 hl') x rfl
  · by_cases z : ∃ x, l = .place x
    · obtain ⟨x, rfl⟩ := z
      exact List.mem_append_left _ (List.mem_map.2 ⟨x, ok.rows.2 x, rfl⟩)
    · exact List.mem_append_right _ (mem_toList.2 (Set.mem_toFinset.2 fun x e => z ⟨x, e⟩))
  · obtain ⟨b, rfl⟩ | rfl := ring_cases (D.plan o) c
    · exact (blocks_ring (o := o) (L := D.plan o) (C := C) (C' := C') b).symm ▸ ok.blocks b
    · exact (blocks_unused (o := o) (L := D.plan o) (C := C) (C' := C')).symm ▸ ⟨Nat.zero_le _, nofun⟩
  · obtain ⟨b, rfl⟩ | rfl := ring_cases (D.plan o) c
    swap
    · refine (if_neg fun z => z blocks_unused).mpr (.inl ?_)
      exact List.flatMap_eq_nil_iff.2 fun l _ => by erw [row_of_not_lies (unused (L := D.plan o))]; rfl
    have f := ok.folds b s
    have le := entries_le (o := o) (L := D.plan o) (C := C) (C' := C') b u W v s
    have bl := blocks_ring (o := o) (L := D.plan o) (C := C) (C' := C') b
    have la : (o.program ((D.plan o).at C C')).layout (ringAt C C' ((D.plan o).ring b)) = (D.plan o).layout b := by cases b <;> rfl
    dsimp only at f
    by_cases z : (D.plan o).blocks b ≠ []
    · rw [if_pos z, ← bl, ← la] at f
      exact (if_pos fun e => z (bl.symm.trans e)).mpr fun i hi => f i (hi.trans le)
    · rw [if_neg z] at f
      exact (if_neg fun e => z fun e' => e (bl.trans e')).mpr (f.imp_left fun e => List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (le.trans_eq e)))
  · have r {y} (hy : (D.plan o).bundle y = some b) : (o.program ((D.plan o).at C C')).round y = y.round := if_pos (ok.bundles y b hy).2.1
    exact ⟨(ok.bundles x b h).1, (checked_iff x).2 (ok.bundles x b h).2.1, le_antisymm (le_sup (f := Program.round _) (mem_filter.2 ⟨mem_univ x, h⟩))
      (Finset.sup_le fun y hy => (((r (mem_filter.1 hy).2).trans ((ok.bundles x b h).2.2 y (mem_filter.1 hy).2)).trans (r h).symm).le)⟩
end Deploy
open Deploy Finset SeedEngine

theorem deploys : Deploys := fun p F D k ε ok => by
  refine ⟨fun C C' h => ⟨ok.profile, ok.rings, ok.frame, rules_ok ok.frame.preparers ok.plans, ⟨ok.one, h⟩, ok.fields⟩, fun C h => ?_⟩
  have := ok.frame.preparers
  obtain ⟨s, a, -, b⟩ := exists_subsuperset_card_eq (subset_univ C) h (show p.f ≤ #univ from le_trans (by omega) (card_le_univ p.preparers))
  exact ⟨⟨s, b⟩, a⟩
theorem deployedBound (j : JoinedOnEngine) : DeployedBound := fun p F D k ε d N ok fit dev hN C hC =>
  ⟨(deploys p F D k ε ok).2 C hC, fun C' sub P h h' h'' m b a calls =>
    ((j p F C C' _ N).2 d P k h h' h'' m b ε a ((deploys p F D k ε ok).1 C C' sub) fit dev hN calls).2⟩

end MoulinTables.Run
