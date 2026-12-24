import Model.AM.WithC
namespace E2E.AD
open Lean.Grind MM Fields Classical

theorem upd_same {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : upd g a b a = b := by simp [upd]
theorem upd_other {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β) (h : x ≠ a) : upd g a b x = g x := by simp [upd, h]
theorem addC_C (R : Par) (i j : Id) : (R.addC i).C j = (decide (j = i) || R.C j) := by
  show upd R.C i true j = _; unfold upd; by_cases e : j = i <;> simp [e]
theorem addC_self (R : Par) (i : Id) : (R.addC i).C i = true := upd_same _ _ _
theorem addC_ne (R : Par) {i j : Id} (h : j ≠ i) : (R.addC i).C j = R.C j := upd_other _ _ h
theorem addC_sub (R : Par) (i : Id) : ∀ j, R.C j = true → (R.addC i).C j = true := fun j h => by simp [addC_C, h]
theorem addC_false {R : Par} {i j : Id} : (R.addC i).C j = false ↔ j ≠ i ∧ R.C j = false := by simp [addC_C]

theorem view_ext {v w : View} (a : v.s.p = w.s.p) (b : v.s.q = w.s.q) (c : v.blk = w.blk) : v = w := by
  obtain ⟨⟨_, _⟩, _⟩ := v; obtain ⟨⟨_, _⟩, _⟩ := w; cases a; cases b; cases c; rfl
theorem mix_wider {F : Type} [Field F] {C C' link : Id → Bool} {alt alt' : Id → Alt} {j : Id} {t t' : Ix → F} {kn kn' : Lab → Id → Id → Nat → F}
    (sub : ∀ k, C k = true → C' k = true) (hj : C' j = false) (ha : ∀ k, C' k = false → alt' k = alt k)
    (ht : ∀ x : Ix, (x.2.2.1 = j ∨ x.2.2.2.1 = j) → C' x.2.2.1 = false → C' x.2.2.2.1 = false → t' x = t x)
    (hk : ∀ l a b n, (a = j ∨ b = j) → (C' a = true ∨ C' b = true) → kn' l a b n = mix C link alt j t kn l a b n) :
    mix C' link alt' j t' kn' = mix C link alt j t kn := by
  funext l a b n
  by_cases e : a ≠ j ∧ b ≠ j
  · unfold mix; simp only [e, ne_eq, not_false_eq_true, and_self, if_true]
  have e' : a = j ∨ b = j := by grind
  by_cases c : C' (if a = j then b else a) = true
  · rw [← hk l a b n e' (by grind)]; unfold mix; simp only [if_neg e, c, if_true]
  · have c0 : ¬ C (if a = j then b else a) = true := fun z => c (sub _ z)
    unfold mix rdS; simp only [if_neg e, if_neg c, if_neg c0, ha _ (Bool.eq_false_iff.2 c)]
    split
    · exact ht _ e' (by grind) (by grind)
    · rfl
theorem mix_known {F : Type} [Field F] {C link : Id → Bool} {alt : Id → Alt} {j : Id} {t : Ix → F} {kn : Lab → Id → Id → Nat → F} (hj : C j = false)
    {l a b n} (e : a = j ∨ b = j) (c : C a = true ∨ C b = true) : mix C link alt j t kn l a b n = kn l a b n := by
  unfold mix
  have e1 : ¬ (a ≠ j ∧ b ≠ j) := by grind
  have e2 : C (if a = j then b else a) = true := by grind
  simp only [if_neg e1, e2, if_true]
theorem view_wider {C C' : Id → Bool} {ω ω' : Om} {j : Id} {J J' : Join} (sub : ∀ k, C k = true → C' k = true) (hj : C' j = false)
    (hl : J'.link = J.link) (ha : ∀ k, C' k = false → altOf J'.known j k = altOf J.known j k)
    (ht : ∀ x : Ix, (x.2.2.1 = j ∨ x.2.2.2.1 = j) → C' x.2.2.1 = false → C' x.2.2.2.1 = false → ω'.1 x = ω.1 x ∧ ω'.2.1 x = ω.2.1 x)
    (hb : ∀ b : Bx, b.1 = j → ω'.2.2 b = ω.2.2 b)
    (hk : ∀ l a b n, (a = j ∨ b = j) → (C' a = true ∨ C' b = true) →
      J'.known.p l a b n = (view C ω j J).s.p l a b n ∧ J'.known.q l a b n = (view C ω j J).s.q l a b n) :
    view C' ω' j J' = view C ω j J := by
  refine view_ext ?_ ?_ ?_
  · show mix C' J'.link _ j ω'.1 J'.known.p = mix C J.link _ j ω.1 J.known.p
    rw [hl]; exact mix_wider sub hj ha (fun x a b c => (ht x a b c).1) fun l a b n x y => (hk l a b n x y).1
  · show mix C' J'.link _ j ω'.2.1 J'.known.q = mix C J.link _ j ω.2.1 J.known.q
    rw [hl]; exact mix_wider sub hj ha (fun x a b c => (ht x a b c).2) fun l a b n x y => (hk l a b n x y).2
  · funext c n k; unfold view; dsimp only; split
    · rw [hb _ rfl]
    · rfl
theorem view_congr {C : Id → Bool} {ω ω' : Om} {j : Id} (J : Join) (hj : C j = false)
    (ht : ∀ x : Ix, (x.2.2.1 = j ∨ x.2.2.2.1 = j) → C x.2.2.1 = false → C x.2.2.2.1 = false → ω'.1 x = ω.1 x ∧ ω'.2.1 x = ω.2.1 x)
    (hb : ∀ b : Bx, b.1 = j → ω'.2.2 b = ω.2.2 b) : view C ω' j J = view C ω j J :=
  view_wider (fun _ h => h) hj rfl (fun _ _ => rfl) ht hb fun _ _ _ _ x y => ⟨(mix_known hj x y).symm, (mix_known hj x y).symm⟩
theorem view_wipe {C : Id → Bool} (ω : Om) {j : Id} (J : Join) (hj : C j = false) : view C (wipe C ω) j J = view C ω j J :=
  view_congr J hj (fun x _ a b => by simp [wipe, a, b]) fun b e => by simp [wipe, e, hj]
theorem view_of_wipe_eq {C : Id → Bool} {ω ω' : Om} (e : wipe C ω' = wipe C ω) {j : Id} (J : Join) (hj : C j = false) :
    view C ω' j J = view C ω j J := by rw [← view_wipe ω' J hj, e, view_wipe ω J hj]
theorem view_slice {C : Id → Bool} (ω : Om) {i : Id} (J : Join) (hi : C i = false) : view C (slice C i ω) i J = view C ω i J :=
  view_congr J hi (fun x e a b => by
    have : touches C i x = true := by unfold touches; rcases e with e | e <;> simp [e, a, b] <;> simp_all
    simp [slice, this]) fun b e => by simp [slice, e]
theorem view_of_slice_eq {C : Id → Bool} {ω ω' : Om} {i : Id} (e : slice C i ω' = slice C i ω) (J : Join) (hi : C i = false) :
    view C ω' i J = view C ω i J := by rw [← view_slice ω' J hi, e, view_slice ω J hi]
theorem view_key (C : Id → Bool) (ω : Om) (j : Id) (J : Join) (k : Vec) : view C ω j { J with key := k } = view C ω j J := rfl
theorem view_freeze {C : Id → Bool} (ω : Om) {i j : Id} (J : Join) (hj : C j = false) (ne : j ≠ i) :
    view (upd C i true) ω j (freeze C ω i j J) = view C ω j J :=
  view_wider (fun k h => by unfold upd; split <;> simp [h]) (by rw [upd_other _ _ ne, hj]) rfl
    (fun k hk => funext fun _ => by
      have : ¬ (j = i ∨ k = i) := fun z => z.elim ne fun e => by rw [e, upd_same] at hk; cases hk
      simp only [altOf, freeze, this, if_false]) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => rfl) fun l a b n x y => by
      by_cases c : a = i ∨ b = i
      · simp only [freeze, c, if_true, and_self]
      · have y' : C a = true ∨ C b = true := by
          rw [upd_other _ _ (fun z => c (.inl z)), upd_other _ _ (fun z => c (.inr z))] at y; exact y
        simp only [freeze, c, if_false]
        exact ⟨(mix_known hj x y').symm, (mix_known hj x y').symm⟩
theorem view_expo {R : Par} (ω : Om) {i j : Id} (J : Join) (hj : R.C j = false) (ne : j ≠ i) :
    view (R.addC i).C (wipe (R.addC i).C ω) j (freeze R.C ω i j J) = view R.C ω j J := by
  rw [view_wipe _ _ (addC_false.2 ⟨ne, hj⟩)]; exact view_freeze ω J hj ne
theorem freeze_slice {C : Id → Bool} (ω : Om) (i : Id) {j : Id} (J : Join) (hj : C j = false) :
    freeze C (slice C i ω) i j J = freeze C ω i j J := by
  have k : ∀ {F : Type} [Field F] (t : Ix → F) (kn : Lab → Id → Id → Nat → F) l a b n, (a = i ∨ b = i) →
      mix C J.link (altOf J.known j) j (fun x => if touches C i x then t x else 0) kn l a b n = mix C J.link (altOf J.known j) j t kn l a b n := by
    intro F _ t kn l a b n e
    unfold mix rdS
    by_cases e1 : a ≠ j ∧ b ≠ j
    · simp only [if_pos e1]
    by_cases c : C (if a = j then b else a) = true
    · simp only [if_neg e1, c, if_true]
    simp only [if_neg e1, if_neg c]
    split
    · rw [if_pos]; unfold touches; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']; grind
    · rfl
  unfold freeze; congr 2 <;> funext l a b n <;> split
  · exact k ω.1 _ l a b n ‹_›
  · rfl
  · exact k ω.2.1 _ l a b n ‹_›
  · rfl
theorem freeze_of_slice_eq {C : Id → Bool} {ω ω' : Om} {i : Id} (e : slice C i ω' = slice C i ω) {j : Id} (J : Join)
    (hj : C j = false) : freeze C ω' i j J = freeze C ω i j J := by rw [← freeze_slice ω' i J hj, e, freeze_slice ω i J hj]
theorem wipe_wipe {C C' : Id → Bool} (sub : ∀ k, C k = true → C' k = true) (ω : Om) : wipe C' (wipe C ω) = wipe C' ω := by
  have k : ∀ a b, (C' a || C' b) = false → (C a || C b) = false := fun a b h => by
    have := sub a; have := sub b; cases ha : C a <;> cases hb : C b <;> simp_all
  unfold wipe; congr 1
  · funext x; cases e : C' x.2.2.1 || C' x.2.2.2.1
    · simp [k _ _ e]
    · simp
  congr 1
  · funext x; cases e : C' x.2.2.1 || C' x.2.2.2.1
    · simp [k _ _ e]
    · simp
  · funext b; have := sub b.1; cases e : C' b.1 <;> cases e' : C b.1 <;> simp_all
theorem wipe_idem (C : Id → Bool) (ω : Om) : wipe C (wipe C ω) = wipe C ω := wipe_wipe (fun _ h => h) ω

variable {R : Par} {i j : Id}
theorem hon_addC (R : Par) (i : Id) (l : List Id) : (R.addC i).hon l = (R.hon l).filter (· ≠ i) := by
  unfold Par.hon; rw [List.filter_filter]; exact List.filter_congr fun j _ => by simp [addC_C]
theorem mem_hon_addC {l : List Id} : j ∈ (R.addC i).hon l ↔ j ∈ R.hon l ∧ j ≠ i := by simp [hon_addC]
theorem hon_addC_sub (R : Par) (i : Id) (l : List Id) : (R.addC i).hon l ⊆ R.hon l := fun _ h => (mem_hon_addC.1 h).1
theorem hon_addC_of_not_mem {l : List Id} (h : i ∉ l) : (R.addC i).hon l = R.hon l := by
  unfold Par.hon; exact List.filter_congr fun j hj => by rw [addC_ne R (i := i) (j := j) fun e => h (by rw [← e]; exact hj)]
theorem hon_wider {C' : Id → Bool} (sub : ∀ k, R.C k = true → C' k = true) (l : List Id) : (withC R C').hon l ⊆ R.hon l := fun j h => by
  have := PE.mem_hon.1 h
  refine PE.mem_hon.2 ⟨this.1, ?_⟩
  have a := sub j; have b : C' j = false := this.2
  cases e : R.C j <;> simp_all
theorem mem_cOld_iff : j ∈ R.cOld ↔ j.val < 128 ∧ R.C j = true := by simp [Par.cOld, Par.cor, and_comm]
theorem mem_cNew_iff : j ∈ R.cNew ↔ 128 ≤ j.val ∧ R.C j = true := by simp [Par.cNew, Par.cor, and_comm]
theorem mem_cOld_addC : j ∈ (R.addC i).cOld ↔ j ∈ R.cOld ∨ (j = i ∧ i.val < 128) := by
  simp only [mem_cOld_iff, addC_C, Bool.or_eq_true, decide_eq_true_eq]; grind
theorem mem_cNew_addC : j ∈ (R.addC i).cNew ↔ j ∈ R.cNew ∨ (j = i ∧ 128 ≤ i.val) := by
  simp only [mem_cNew_iff, addC_C, Bool.or_eq_true, decide_eq_true_eq]; grind
theorem cOld_addC_new (h : 128 ≤ i.val) : (R.addC i).cOld = R.cOld := by
  unfold Par.cOld Par.cor; exact List.filter_congr fun j hj => addC_ne R fun e => by
    have := (List.mem_filter.1 hj).2; simp only [decide_eq_true_eq] at this; subst e; omega
theorem cNew_addC_old (h : i.val < 128) : (R.addC i).cNew = R.cNew := by
  unfold Par.cNew Par.cor; exact List.filter_congr fun j hj => addC_ne R fun e => by
    have := (List.mem_filter.1 hj).2; simp only [decide_eq_true_eq] at this; subst e; omega
theorem cOld_nodup (R : Par) : R.cOld.Nodup := ((List.nodup_finRange 256).sublist List.filter_sublist).sublist List.filter_sublist
theorem cNew_nodup (R : Par) : R.cNew.Nodup := ((List.nodup_finRange 256).sublist List.filter_sublist).sublist List.filter_sublist
theorem ell_addC_old {F : Type} [Field F] (pt : Id → F) (h : i.val < 128) : ell pt (R.addC i).cOld (pt i) = 0 :=
  ell_pt pt (mem_cOld_addC.2 (.inr ⟨rfl, h⟩))
theorem ell_addC_new {F : Type} [Field F] (pt : Id → F) (h : 128 ≤ i.val) : ell pt (R.addC i).cNew (pt i) = 0 :=
  ell_pt pt (mem_cNew_addC.2 (.inr ⟨rfl, h⟩))
theorem ell_addC_cor {F : Type} [Field F] (pt : Id → F) (h : j ∈ R.cOld) : ell pt (R.addC i).cOld (pt j) = 0 :=
  ell_pt pt (mem_cOld_addC.2 (.inl h))
theorem ok_of_wider {C' : Id → Bool} (sub : ∀ k, R.C k = true → C' k = true) (h : (withC R C').Ok) : R.Ok :=
  have a : R.cOld.length ≤ (withC R C').cOld.length := List.Nodup.length_le_of_subset (cOld_nodup R) fun j x =>
    mem_cOld_iff.2 ⟨(mem_cOld_iff.1 x).1, sub j (mem_cOld_iff.1 x).2⟩
  have b : R.cNew.length ≤ (withC R C').cNew.length := List.Nodup.length_le_of_subset (cNew_nodup R) fun j x =>
    mem_cNew_iff.2 ⟨(mem_cNew_iff.1 x).1, sub j (mem_cNew_iff.1 x).2⟩
  ⟨h.f_pos, h.f_le, h.S_sorted, h.S_old, h.S_len, Nat.le_trans a h.S_cor, h.K_ok, h.N_nil, h.P_ok, fun k =>
    let ⟨x1, x2, x3, x4, x5⟩ := h.N_ok k; ⟨x1, x2, x3, x4, Nat.le_trans b x5⟩⟩
end E2E.AD
