import Model.Ideal
import Model.Fun
namespace E2E.PR
open Lean.Grind MM Fields Classical

structure Pts {F : Type} [Field F] (R : Par) (pt : Id → F) : Prop where
  ne : ∀ i, pt i ≠ 0
  S : Distinct pt R.S
  N : Distinct pt R.N
  old : ∀ i ∈ R.hon R.S, ∀ c ∈ R.cOld, pt i ≠ pt c
theorem nodup_of_sorted {l : List Id} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun h => Fin.ne_of_lt h
theorem mem_hon {R : Par} {l : List Id} {i : Id} : i ∈ R.hon l ↔ i ∈ l ∧ R.C i = false := by
  simp [Par.hon]
theorem mem_cOld {R : Par} {c : Id} : c ∈ R.cOld ↔ c.val < 128 ∧ R.C c = true := by
  simp [Par.cOld, Par.cor, List.mem_finRange, and_comm]
theorem mem_cNew {R : Par} {c : Id} : c ∈ R.cNew ↔ 128 ≤ c.val ∧ R.C c = true := by
  simp [Par.cNew, Par.cor, List.mem_finRange, and_comm]
theorem pts_gen {p : Nat} [FermatPrime p] (hp : 256 < p) {R : Par} (h : R.Ok) (hk : R.kind = .reshare) :
    Pts R (placePt : Id → Zp p) where
  ne i := placePt_ne hp i
  S := placePt_distinct hp (nodup_of_sorted h.S_sorted) (Or.inl h.S_old)
  N := placePt_distinct hp (nodup_of_sorted (h.N_ok hk).2.1) (Or.inr (h.N_ok hk).2.2.1)
  old i hi c hc e := by
    have h1 := mem_hon.1 hi
    have h2 := mem_cOld.1 hc
    have hne : i ≠ c := fun e' => by rw [e', h2.2] at h1; exact absurd h1.2 (by decide)
    have hd : Distinct (placePt : Id → Zp p) [i, c] :=
      placePt_distinct hp (by simp [hne]) (Or.inl fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h.S_old _ h1.1
        · rw [List.mem_singleton.1 hx]; exact h2.1)
    exact hne (hd.inj i (by simp) c (by simp) e)
theorem ptsP {R : Par} (h : R.Ok) (hk : R.kind = .reshare) : Pts R ptP := pts_gen (lt_P_q (Nat.le_refl 256)).1 h hk
theorem ptsQ {R : Par} (h : R.Ok) (hk : R.kind = .reshare) : Pts R ptQ := pts_gen (lt_P_q (Nat.le_refl 256)).2 h hk

theorem hon_add_cor (R : Par) (l : List Id) : (R.hon l).length + (R.cor l).length = l.length := by
  unfold Par.hon Par.cor
  induction l with
  | nil => rfl
  | cons a l ih => cases h : R.C a <;> simp [h] <;> omega
theorem cor_S_le {R : Par} (hR : R.Ok) : (R.cor R.S).length ≤ R.f :=
  Nat.le_trans (((nodup_of_sorted hR.S_sorted).sublist List.filter_sublist).length_le_of_subset fun c hc =>
    mem_cOld.2 ⟨hR.S_old c (List.mem_filter.1 hc).1, (List.mem_filter.1 hc).2⟩) hR.S_cor
theorem D_eq {R : Par} (hk : R.kind = .reshare) : R.D = R.S := by simp [Par.D, hk]
theorem wd_facts {R : Par} (hR : R.Ok) (hk : R.kind = .reshare) : 0 < R.wd ∧ R.wd ≤ (R.hon R.S).length := by
  have h1 := hon_add_cor R R.S
  have h2 := cor_S_le hR
  have h3 := hR.S_len
  unfold Par.wd
  rw [D_eq hk]; omega
theorem seeded_facts {F : Type} [Field F] {R : Par} {pt : Id → F} (hR : R.Ok) (hk : R.kind = .reshare) (hp : Pts R pt)
    (kept : Bool) {i : Id} (hi : i ∈ R.S) :
    R.seeded kept i ⊆ R.recv kept ∧ Distinct pt (R.seeded kept i) ∧ (R.seeded kept i).length = R.deg kept + 1 ∧
      i ∉ R.seeded kept i := by
  have h1 := hR.S_len
  have h2 := hR.f_pos
  obtain ⟨h3, -, h4, h5, -⟩ := hR.N_ok hk
  cases kept with
  | false =>
    have e1 : R.seeded false i = circle R.S (R.S.idxOf i) R.f := by simp [Par.seeded, Par.deg, D_eq hk]
    have e2 : R.recv false = R.S := by simp [Par.recv, hk]
    have e3 : R.deg false = R.f := by simp [Par.deg]
    rw [e1, e2, e3]
    have c := circle_spec hp.S.nodup (R.S.idxOf i) (dg := R.f) (by omega)
    exact ⟨c.1, hp.S.subset c.2.1 c.1, c.2.2, circle_omits hp.S.nodup hi (by omega)⟩
  | true =>
    have e1 : R.seeded true i = circle R.N (R.S.idxOf i) R.f' := by simp [Par.seeded, Par.deg, D_eq hk, hk]
    have e2 : R.recv true = R.N := by simp [Par.recv, hk]
    have e3 : R.deg true = R.f' := by simp [Par.deg, hk]
    rw [e1, e2, e3]
    have c := circle_spec hp.N.nodup (R.S.idxOf i) (dg := R.f') (by omega)
    exact ⟨c.1, hp.N.subset c.2.1 c.1, c.2.2, fun hx => by have := h4 i (c.1 hx); have := hR.S_old i hi; omega⟩

theorem exists_pd {F : Type} [Field F] {R : Par} (hR : R.Ok) (u : Nat → Id → F) (hu : ∀ n, lsum (R.hon R.S) (u n) = 0) :
    ∃ pd : Nat → Id → Id → F, (∀ n a b, ¬ (a ∈ R.hon R.S ∧ b ∈ R.hon R.S) → pd n a b = 0) ∧
      ∀ n, ∀ i ∈ R.hon R.S, pad Fin.val R.S (pd n) i = u n i := by
  have hn := nodup_of_sorted hR.S_sorted
  have h := fun n => pad_move Fin.val hn (hn.sublist List.filter_sublist) (H := R.hon R.S) List.filter_sublist.subset
    (fun i _ j _ e => Fin.ext e) (u n) (hu n)
  exact ⟨fun n => choose (h n), fun n => (choose_spec (h n)).1, fun n => (choose_spec (h n)).2⟩
theorem hon_len {R : Par} (hR : R.Ok) (hk : R.kind = .reshare) :
    R.f + 1 ≤ (R.hon R.S).length ∧ R.f' + 1 ≤ (R.hon R.N).length ∧ (∀ c ∈ R.S, R.C c = true → c ∈ R.cOld) ∧
    (∀ c ∈ R.N, R.C c = true → c ∈ R.cNew) ∧ ∀ i ∈ R.S, i ∉ R.N := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hR.N_ok hk
  have a1 := hon_add_cor R R.S
  have a2 := cor_S_le hR
  have a3 := hR.S_len
  have b1 := hon_add_cor R R.N
  have b2 : (R.cor R.N).length ≤ R.f' :=
    Nat.le_trans (((nodup_of_sorted h2).sublist List.filter_sublist).length_le_of_subset fun c hc =>
      mem_cNew.2 ⟨h3 c (List.mem_filter.1 hc).1, (List.mem_filter.1 hc).2⟩) h5
  exact ⟨by omega, by omega, fun c hc hC => mem_cOld.2 ⟨hR.S_old c hc, hC⟩, fun c hc hC => mem_cNew.2 ⟨h3 c hc, hC⟩,
    fun i hi hn => by have := hR.S_old i hi; have := h3 i hn; omega⟩

theorem few_coins' {F E : Type} [Field F] [Field E] [FinT E] (X : Ext F E) {pt : Id → F} {f f' n : Nat} {So No : List Id}
    (hS : Distinct pt So) (hN : Distinct pt No) (hf : f + 1 ≤ So.length) (hf' : f' + 1 ≤ No.length)
    (b b' : Id → E) (k m : Nat → Id → F) (kv d : Nat → F) (db g : E)
    (hk : ∀ t, t < n → Fit pt f So (k t) (kv t)) (hbad : ¬ ∀ t, t < n → Fit pt f' No (fun j => m t j + d t) (kv t)) :
    cnt (fun δ : E => ∃ vo vn,
      Fit (fun i => X.emb (pt i)) f So (fun i => MM.Reshare.cmb X n (g + δ) (b i) fun t => k t i) vo ∧
      Fit (fun i => X.emb (pt i)) f' No (fun j => MM.Reshare.cmb X n (g + δ) (b' j) fun t => m t j) vn ∧
      vo - vn = MM.Reshare.cmb X n (g + δ) db d) ≤ n := by
  have hN0 : Distinct pt (No.take (f' + 1)) := hN.take _
  have lN0 : (No.take (f' + 1)).length = f' + 1 := by rw [List.length_take]; omega
  have sN0 : No.take (f' + 1) ⊆ No := (List.take_sublist _ _).subset
  by_cases hc : ∀ t, t < n → Cons pt f' No (m t)
  · have hne : ∃ t, t < n ∧ kv t - interp pt No (m t) 0 - d t ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      apply hbad
      intro t ht
      obtain ⟨a, ha⟩ := (hc t ht).fit
      have e1 := ha.eq_interp hN hf'
      have e2 : kv t - interp pt No (m t) 0 - d t = 0 := Classical.byContradiction fun h => hn ⟨t, ht, h⟩
      have := ha.add (Fit.const pt f' No (d t))
      rwa [show a + d t = kv t by grind] at this
    refine Nat.le_trans (cnt_mono ?_) (MM.Reshare.cnt_cmb_le X n g
      (interp (fun i => X.emb (pt i)) So b (X.emb 0) - interp (fun i => X.emb (pt i)) No b' (X.emb 0) - db) _ hne)
    rintro δ ⟨vo, vn, ho, hn, ha⟩
    have e1 := ho.eq_interp (X.hom.distinct hS) hf
    have e2 := hn.eq_interp (X.hom.distinct hN) hf'
    rw [← X.hom.zero, MM.Reshare.interp_cmb] at e1 e2
    rw [MM.Reshare.cmb_congr X n _ _ (w := kv) fun t ht => ((hk t ht).eq_interp hS hf).symm] at e1
    rw [← MM.Reshare.cmb_sub, ← MM.Reshare.cmb_sub, ← e1, ← e2, ha]; grind
  · have ⟨t, ht, hnc⟩ : ∃ t, t < n ∧ ¬ Cons pt f' No (m t) :=
      Classical.byContradiction fun hn => hc fun t ht => Classical.byContradiction fun h => hn ⟨t, ht, h⟩
    rw [cons_iff_syn hN0 lN0 sN0] at hnc
    have ⟨j, hj, hsyn⟩ : ∃ j, j ∈ No ∧ syn pt (No.take (f' + 1)) (m t) j ≠ 0 :=
      Classical.byContradiction fun hn => hnc fun j hj => Classical.byContradiction fun h => hn ⟨j, hj, h⟩
    refine Nat.le_trans (cnt_mono ?_) (MM.Reshare.cnt_cmb_le X n g (syn (fun i => X.emb (pt i)) (No.take (f' + 1)) b' j)
      (fun t => syn pt (No.take (f' + 1)) (m t) j) ⟨t, ht, hsyn⟩)
    rintro δ ⟨vo, vn, _, hn, _⟩
    have h1 := (cons_iff_syn (X.hom.distinct hN0) lN0 sN0 _).1 hn.cons j hj
    unfold syn at h1
    rw [MM.Reshare.interp_cmb, MM.Reshare.cmb_sub] at h1
    exact h1

end E2E.PR
