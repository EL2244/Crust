import Refine.SeedEngineFirm.Proof.Fit.Lowest
/-! # The calls on points that fit, ring by ring -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {t : keys.Terms} {ring : program.Ring} {count : Usize}

theorem small_set {H S : ℕ} (h : Valid t) (hH : H < 2 ^ t.n.val) (e : S &&& H = S) : S < 2 ^ t.n.val ∧ S < 2 ^ 32 := by
  have : S ≤ H := e ▸ Nat.and_le_right
  have := Nat.pow_le_pow_right (n := 2) (by decide) ((sizes h).1.trans (by decide : 31 ≤ 32))
  omega
/-- A set that holds all others is the one that agreed names. -/
theorem agreed_eq {c H G : ℕ} {y} (q : Quorum t ring c H y G) (top : ∀ S, Quorum t ring c H y S → S &&& G = S) :
    agreed t ring c H y = some G := by
  have ex : ∃ S, Quorum t ring c H y S ∧ ∀ S', Quorum t ring c H y S' → S' &&& S = S' := ⟨G, q, top⟩
  rw [agreed, dif_pos ex, ← top _ ex.choose_spec.1, Nat.and_comm, ex.choose_spec.2 G q]

theorem calls {A B : Type} [CommRing B] [_root_.Field A] {fd} (C : Chart t ring count B) (N : Lane t fd A) (of : firm.fit.Field.of t ring = ok fd)
    (V : Valued C N) (H : U32) (d : Slice store.Data) (y) (F : Fitting t ring count.val H.val) (P : ArePoints t ring count.val H.val d.val y) :
    firm.fit.fits t ring count H d ⦃ r => (r = true ↔ Lie t ring count.val H.val y) ⦄ ∧
    (∀ a, H.val ≠ 0 → Reads t (ring = .Residue) a → firm.fit.read t ring count H d a ⦃ r =>
      IsVec (degreeOf t) (degreeOf t) ring count.val r (through t ring count.val H.val y (pointAt t a)) ⦄) ∧
    (#(members H.val) ≤ 3 * t.f.val + 1 → firm.fit.agree t ring count H d ⦃ r => r.map (·.val) = agreed t ring count.val H.val y ⦄) := by
  have h := F.terms
  let _ : Inhabited B := ⟨0⟩
  obtain ⟨v, hv⟩ := choose_along (Q := fun a l u => C.Has a u ∧ C.Shows (y l) u) (listed_nodup _) (P.imp fun _ _ k => C.has _ _ k.1 k.2)
  have hd := hv.imp fun _ _ k => k.1
  have hs (l) (hl : l ∈ members H.val) : C.Shows (y l) (v l) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_listed'.2 hl)
    simpa only [getElem!_pos (listed H.val) i hi] using (along_at hv hi).2
  have quorum {S} (e : S &&& H.val = S) : Lie t ring count.val S y ↔ C.Fits v (members S) :=
    C.lie S y v (small_set h F.holders e).1 fun l hl => hs l ((inside_iff (small_set h F.holders e).2).1 e hl)
  refine ⟨?_, fun a h0 ha => ?_, fun few => spec_mono (agree_spec C N h of V H d F.holders few hd) fun r ⟨r1, r2⟩ => ?_⟩
  · unfold firm.fit.fits
    step with gap_spec C h H H d F.holders subset_rfl hd as ⟨o, ho⟩
    rw [quorum (Nat.and_self _)]
    cases o
    · exact ⟨fun _ i hi => not_not.1 (ho i hi), fun _ => rfl⟩
    · obtain ⟨i, hi, bad, -⟩ := ho
      exact ⟨nofun, fun k => absurd (k i hi) bad⟩
  · unfold firm.fit.read
    refine panel_spec h H fun U e hU => spec_mono (C.through a H U d v ⟨h, ha, F.holders, hU.1, U.hBounds⟩ ?_ hd) fun r hr => ?_
    · rw [listed_length, card_pos, nonempty_iff_ne_empty]
      exact fun c => h0 (members_inj H.hBounds (by decide) (c.trans members_zero.symm))
    · have := hr.2 y fun l hl => hs l (hU.1 hl)
      rwa [e] at this
  · have all {S} (q : Quorum t ring count.val H.val y S) := r2 _ ((inside_iff (small_set h F.holders q.1).2).1 q.1) q.2.1 ((quorum q.1).1 q.2.2)
    cases r with
    | none => rw [agreed, dif_neg fun k => by simpa using all k.choose_spec.1]; rfl
    | some G =>
      obtain ⟨k1, k2, k3⟩ := r1 G rfl
      have e := (inside_iff G.hBounds).2 k1
      refine (agreed_eq ⟨e, k2, (quorum e).2 k3⟩ fun S q => (inside_iff (small_set h F.holders q.1).2).2 ?_).symm
      simpa using all q

theorem fitCalls : FitCalls := by
  intro W t ring count H d y F P
  have h := F.terms
  have hc := F.count.2
  have := cap_eq
  obtain ⟨e, small, he⟩ := spec_imp_exists (small_spec t h)
  suffices k : _ ∧ (∀ a, H.val ≠ 0 → Reads t (ring = .Residue) a → _) ∧ _ from ⟨k.1, fun a h0 ha => k.2.1 a h0 (by cases a <;> exact ha), fun S hS =>
    kept_spec H S d P ((inside_iff S.hBounds).1 hS) fun l j k => F.ring.2.2 (by cases c : y j <;> rw [c] at k <;> first | exact k.1.1 | exact k.1.elim), k.2.2⟩
  rcases F.ring.1.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, h1, hn⟩ | ⟨n, rfl, h1, hn⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · let _ := asField
    refine calls (chartB W h count hc) (laneK W h he) (by simp [firm.fit.Field.of, small]) (valued _ _ trivial rfl (by simp) ?_) H d y F P
    rintro _ u p ⟨a, rfl, ha⟩ hp
    exact spec_mono (bit_cell h count a ha p hp) fun r hr => hr.trans (by rw [getD_range, if_pos (show p.val < count.val from hp)])
  · exact calls (chartQ W h count hc) (laneQ W h) rfl (valued _ _ trivial rfl (by simp) (flat_cell W (by simp) (len := count.val) (by omega))) H d y F P
  · let _ := asField
    refine calls (chartK W h count hc) (laneK W h he) (by simp [firm.fit.Field.of, small]) (valued _ _ trivial rfl (by simp) ?_) H d y F P
    rintro _ u p ⟨a, rfl, ha⟩ hp
    simp only [firm.fit.coordinate, store.Data.k, bind_tc_ok, slice_at a.deref p (by rw [deref_val, ha.1]; exact hp), deref_val]
    exact (spec_ok _).2 (ha.2 _ hp)
  · exact calls (chartF W h count hc) (laneQ W h) rfl (valued _ _ trivial rfl (by simp) (flat_cell W (by simp) (len := 11 * count.val) (by omega))) H d y F P
  · let _ := asField
    exact calls _ (laneK W h he) (by simp [firm.fit.Field.of, small]) (valued_wide (gridded_Z W h he hc h1 hn F.count.1) W h he small) H d y F P
  · let _ := asField
    exact calls _ (laneK W h he) (by simp [firm.fit.Field.of, small]) (valued_wide (gridded_L W h he hc h1 hn F.count.1) W h he small) H d y F P
  · exact absurd rfl F.ring.2.1
  · exact absurd rfl F.ring.2.2
  · exact calls (chartG W h count hc) (laneG W h) rfl (valued _ _ trivial rfl (by simp) (long_cell W (by simp) (len := count.val) (by omega))) H d y F P
  · exact calls (chartSix W h count hc) (laneG W h) rfl (valued _ _ trivial rfl (by simp) (long_cell W (by simp) (len := 6 * count.val) (by omega))) H d y F P
  · exact calls (chartS W h count hc) (laneS W h) rfl (valued _ _ trivial rfl (by simp) (flat_cell W (by simp) (len := count.val) (by omega))) H d y F P
  · exact calls (chartP W h count hc) (laneS W h) rfl (valued _ _ trivial rfl (by simp) (flat_cell W (by simp) (len := 26 * count.val) (by omega))) H d y F P

/-- Two sets that fit and share f + 1 holders fit together. -/
def Joins (t : keys.Terms) (ring : program.Ring) (c : ℕ) : Prop := ∀ y S S', S < 2 ^ t.n.val → Lie t ring c S y → Lie t ring c S' y →
  t.f.val < #(members S ∩ members S') → Lie t ring c (S ||| S') y
theorem Reading.joins {c} {A R : Type} [CommRing A] [CommRing R] (G : Reading t ring c A R) : Joins t ring c := fun y S S' hS a b k => by
  rw [G.lie] at a b ⊢
  intro i hi
  rw [members_or]
  exact Curve.union (a i hi) (b i hi) ((G.apart.mono (members_range hS)).map G.ι fun _ => rfl) k
theorem agreedAll : Agreed := by
  refine ⟨fun t ring c H y F few S q => ?_, fun n hn R _ π x hx f c S hS y => forall₂_congr fun i _ => exists_congr fun g => and_congr_right fun _ => ?_⟩
  · have h := F.terms
    obtain ⟨count, rfl⟩ : ∃ count : Usize, count.val = c := ⟨_, usize_mk_val c (by have := F.count.2; have := cap_eq; have := @usize_big; omega)⟩
    have J : Joins t ring count.val := by
      rcases F.ring.1.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, h1, -⟩ | ⟨n, rfl, h1, -⟩ | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(readB h count).joins, (readQ h count).joins, (readK h count).joins, (readF h count).joins, (readZ h count n h1).joins,
        (readL h count n h1).joins, absurd rfl F.ring.2.1, absurd rfl F.ring.2.2, (readG h count).joins, (readSix h count).joins,
        (readS h count).joins, (readP h count).joins]
    have mem {S} (q : Quorum t ring count.val H y S) : S ∈ (range (2 ^ t.n.val)).filter (Quorum t ring count.val H y) :=
      mem_filter.2 ⟨mem_range.2 (small_set h F.holders q.1).1, q⟩
    obtain ⟨G, hG, top⟩ := exists_max_image _ (fun S => #(members S)) ⟨S, mem q⟩
    have g := (mem_filter.1 hG).2
    have all (S) (q : Quorum t ring count.val H y S) : S &&& G = S := by
      have s := small_set h F.holders q.1
      have s' := small_set h F.holders g.1
      have sub : members (S ||| G) ⊆ members H := members_or S G ▸ union_subset ((inside_iff s.2).1 q.1) ((inside_iff s'.2).1 g.1)
      have c1 := card_le_card sub
      have c2 := card_union_add_card_inter (members S) (members G)
      have c3 := q.2.1
      have c4 := g.2.1
      have c5 := card_le_card (subset_union_right (s₁ := members S) (s₂ := members G))
      rw [← members_or] at c2 c5
      have c6 := top _ (mem ⟨(inside_iff (Nat.or_lt_two_pow s.2 s'.2)).2 sub, by omega, J y S G s.1 q.2.2 g.2.2 (by omega)⟩)
      rw [members_or] at c6
      exact (inside_iff s.2).2 (eq_of_subset_of_card_le subset_union_right c6 ▸ subset_union_left)
    exact ⟨G, agreed_eq g all, g, all S q⟩
  · simp only [Rings.members_eq hn hS, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Fin.valEmbedding_apply, hx, mem_coe]

end Refine.SeedEngineFirm.Proof.Fit
