import OutsideTables.Statement.Engine.Deployed
import SeedEngine.Proof.PlainSeparates

/-! # A deployment in bounds gives rules in bounds for each pair of sets -/
noncomputable section
namespace OutsideTables.Run
namespace Deploy
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Frame
open MoulinCores.Run (Quad quad squared)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {o : F.Order} {L : F.Plan}

theorem role_spec {x S φ} (h : (o.program (L.at C C')).role x = .kept S φ ∨ ∃ how, (o.program (L.at C C')).role x = .opened S φ how) :
    o.Has x.item ∧ S = L.panel x ∧ φ.prods.length = x.products ∧ ∀ t ∈ φ.prods, t.1.slot = slotAt x.item := by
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
theorem lies {c : Bool} {l} (h : (o.program (L.at C C')).Lies (ringAt C C' c) l) : ∃ x, l = .place x ∧ o.Checks c x := by
  cases l with
  | place x =>
    refine ⟨x, rfl, (checked_iff x).1 h.1, ?_⟩
    have := h.2
    cases c <;> cases x <;> first | exact absurd this Bool.false_ne_true | simp
  | claim n => exact n.elim
  | coin b => exact absurd h.2 not_nonempty_empty
  | layer j i => exact absurd h.2.1 (notMem_empty _)
  | leaves j => exact absurd h.2 (notMem_empty _)
theorem row_le (c : Bool) (u W v s x) : (((o.program (L.at C C')).row (ringAt C C' c) u W v (.place x)).prods.filter fun t => t.1 = s).length ≤
    if o.Checks c x ∧ slotAt x.item = s then x.products else 0 := by
  by_cases h : (o.program (L.at C C')).Lies (ringAt C C' c) (.place x)
  swap
  · rw [row_of_not_lies h]; exact Nat.zero_le _
  obtain ⟨_, ⟨⟩, ch⟩ := lies h
  have key {S φ} (e : (o.program (L.at C C')).role x = .kept S φ ∨ ∃ how, (o.program (L.at C C')).role x = .opened S φ how) {β : Type}
      (g : _ → Wire.Slot F.R × β) (hg : ∀ t, (g t).1 = t.1.slot) :
      ((φ.prods.map g).filter fun t => t.1 = s).length ≤ if o.Checks c x ∧ slotAt x.item = s then x.products else 0 := by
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
theorem entries_le (c : Bool) (u W v s) : ((o.program (L.at C C')).entries (ringAt C C' c) u W v s).length ≤
    (L.rows.map fun x => if o.Checks c x ∧ slotAt x.item = s then x.products else 0).sum := by
  rw [Program.entries, List.length_flatMap]
  change (List.map _ (L.rows.map (fun x : F.Spot => Line.place (G := F.setting C C') x) ++ _)).sum ≤ _
  rw [List.map_append, List.sum_append, List.map_map, List.sum_eq_zero (l := List.map _ (Finset.toList _)) fun n hn => ?_, add_zero]
  · exact List.sum_le_sum fun x _ => by rw [comp_apply, List.length_map]; refine le_of_eq_of_le ?_ (row_le (L := L) c u W v s x); congr!
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    rw [row_of_not_lies fun h => ?_]; · rfl
    obtain ⟨x, e, -⟩ := lies h
    exact Set.mem_toFinset.1 (mem_toList.1 hl) x e
theorem ring_cases (c : (F.setting C C').Rg) : ∃ b, c = ringAt C C' b := by
  rcases c with _ | m | _
  exacts [⟨false, rfl⟩, m.elim, ⟨true, rfl⟩]
theorem inside (c : (F.setting C C').Rg) (A) (s : Sort') : (o.program (L.at C C')).Inside c A s := by
  intro ι e
  cases s <;> rcases c with _ | m | _ <;> cases e
  · refine ⟨one_mem _, ?_⟩
    rintro _ ⟨b, rfl⟩
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl
    exacts [by rw [map_zero, map_zero]; exact zero_mem _, by rw [map_one, map_one]; exact one_mem _]
  · refine ⟨pow_mem (ofNat_mem A 2) _, ?_⟩
    rintro _ ⟨b, rfl⟩
    rw [← ZMod.natCast_zmod_val b, map_natCast, map_natCast]
    exact natCast_mem A _
theorem separates (ok : L.Ok o) : (o.program (L.at C C')).Separates := basesSeparate _ _ fun c a => by
  obtain ⟨b, rfl⟩ := ring_cases c
  obtain ⟨A, free⟩ := ok.groups b a
  let T := {l // (o.program (L.at C C')).Lies (ringAt C C' b) l ∧ (o.program (L.at C C')).pair l = a}
  have ex (l : T) : ∃ x : {x // o.Checks b x ∧ L.pair x = a}, l.1 = .place x.1 := by
    obtain ⟨l, h, e⟩ := l
    obtain ⟨x, rfl, c⟩ := lies h
    exact ⟨⟨x, c, e⟩, rfl⟩
  choose g hg using ex
  have inj : Injective g := fun l l' e => Subtype.ext (by rw [hg l, hg l', e])
  have w (A') (l) (h : (o.program (L.at C C')).Lies (ringAt C C' b) l) : (o.program (L.at C C')).Within (ringAt C C' b) A' l := by
    obtain ⟨x, rfl, -⟩ := lies h
    exact inside _ _ _
  have same : (fun l : T => (o.program (L.at C C')).scale (ringAt C C' b) l.1) =
      fun l => (o.program (L.at C C')).scale (ringAt C C' b) (.place (g l).1) := funext fun l => by rw [hg l]
  cases b <;> refine ⟨A, fun l h _ => w _ l h, ?_⟩ <;> rw [same] <;> exact free.comp g inj

theorem spare (h : F.Spare) (P : (F.setting C C').Program) (e : P.preparers = (univ : Finset p.Helper)) : P.Spare := by
  have card : #(univ : Finset p.Helper) = p.M := card_univ.trans (Fintype.card_fin _)
  have k : Fintype.card (F.setting C C').σ = F.R.κ := Fintype.card_fin _
  have same {d d' : DecidableEq p.Helper} {j O} {S : Finset (Finset p.Helper)} (z : @insert _ _ (@instInsert _ d) j O ∈ S) :
      @insert _ _ (@instInsert _ d') j O ∈ S := Subsingleton.elim d d' ▸ z
  refine ⟨by rw [e, k]; exact h.1.trans_eq card.symm, k ▸ h.2.1, k ▸ h.2.2.1, fun A _ hA => ?_⟩
  rw [e] at hA
  obtain ⟨O, o₁, o₂, o₃⟩ := h.2.2.2 A (card.symm.trans_le hA)
  exact ⟨O, o₁, o₂.trans k.symm, fun j _ hj => same (o₃ j hj)⟩
theorem rules_ok {D : F.Deployment} (many : 2 * p.h + 1 ≤ p.M) (ok : ∀ o : F.Order, o.toOrder.Fits → (D.plan o).Ok o) : (D.rules C C').Ok := fun o ho => by
  have ok := ok o ho
  have card : #(univ : Finset p.Helper) = p.M := card_univ.trans (Fintype.card_fin _)
  replace many : 2 * p.h + 1 ≤ #(univ : Finset p.Helper) := many.trans_eq card.symm
  refine ⟨fun x S φ h => ?_, ⟨Subset.rfl, many⟩, ⟨Subset.rfl, le_trans (by omega) many⟩, ⟨?_, fun l => ?_⟩, fun c => ?_, fun c u W v s => ?_,
    separates ok, fun x b h => ?_⟩
  · obtain ⟨hx, rfl, n, -⟩ := role_spec (L := D.plan o) h
    obtain ⟨b, c⟩ := ok.panels x hx
    exact ⟨subset_univ _, b, fun z => c fun e => z (List.eq_nil_of_length_eq_zero (n.trans e))⟩
  · refine List.Nodup.append (ok.rows.1.map fun _ _ e => Line.place.inj e) (nodup_toList _) fun l hl hl' => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
    exact Set.mem_toFinset.1 (mem_toList.1 hl') x rfl
  · by_cases z : ∃ x, l = .place x
    · obtain ⟨x, rfl⟩ := z
      exact List.mem_append_left _ (List.mem_map.2 ⟨x, ok.rows.2 x, rfl⟩)
    · exact List.mem_append_right _ (mem_toList.2 (Set.mem_toFinset.2 fun x e => z ⟨x, e⟩))
  · obtain ⟨b, rfl⟩ := ring_cases c
    have := ok.blocks b
    cases b <;> exact this
  · obtain ⟨b, rfl⟩ := ring_cases c
    have f := ok.folds b s
    have le := entries_le (o := o) (L := D.plan o) (C := C) (C' := C') b u W v s
    have bl : (o.program ((D.plan o).at C C')).blocks (ringAt C C' b) = (D.plan o).blocks b := by cases b <;> rfl
    have la : (o.program ((D.plan o).at C C')).layout (ringAt C C' b) = (D.plan o).layout b := by cases b <;> rfl
    dsimp only at f
    by_cases z : (D.plan o).blocks b ≠ []
    · rw [if_pos z, ← bl, ← la] at f
      exact (if_pos fun e => z (bl.symm.trans e)).mpr fun i hi => f i (hi.trans le)
    · rw [if_neg z] at f
      exact (if_neg fun e => z fun e' => e (bl.trans e')).mpr (f.imp (fun e => List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (le.trans_eq e))) fun e => e.trans_eq card.symm)
  · have r {y} (hy : (D.plan o).bundle y = some b) : (o.program ((D.plan o).at C C')).round y = y.round := if_pos (ok.bundles y b hy).2.1
    exact ⟨spare (ok.bundles x b h).1 _ rfl, (checked_iff x).2 (ok.bundles x b h).2.1, le_antisymm (le_sup (f := Program.round _) (mem_filter.2 ⟨mem_univ x, h⟩))
      (Finset.sup_le fun y hy => (((r (mem_filter.1 hy).2).trans ((ok.bundles x b h).2.2 y (mem_filter.1 hy).2)).trans (r h).symm).le)⟩
end Deploy
open Deploy Finset SeedEngine

theorem deploys : Deploys := fun p F D k ε ε' ok => by
  refine ⟨fun C C' Cs h few => ⟨⟨ok.profile, ok.rings, h, C'.2, few⟩, ok.frame, rules_ok ok.frame.majority ok.plans, ok.one, ok.fields⟩, fun C h => ?_⟩
  have := ok.frame.majority
  obtain ⟨s, a, -, b⟩ := exists_subsuperset_card_eq (subset_univ C) h (show p.h ≤ #(univ : Finset p.Helper) by rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨⟨s, b⟩, a⟩
theorem deployedBound (j : JoinedOnEngine) : DeployedBound := fun p F D k ε ε' d cap ok fit dev hc C Cs hC few =>
  ⟨(deploys p F D k ε ε' ok).2 C hC, fun C' sub P h g h' m u b a calls =>
    ((j p F C C' Cs _ cap).2 d P k h g h' m u b ε ε' a ((deploys p F D k ε ε' ok).1 C C' Cs sub few) fit dev hc calls).2⟩

end OutsideTables.Run
