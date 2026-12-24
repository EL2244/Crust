import Model.PA.Inv
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups sym FirstRound SecondRound LongOpens)

theorem judge_ok {a : At} {tags nm pre ok e len e'} (H : a.judge tags nm pre ok e len = .ok e') :
    pre ∧ e' = e ∧ FitV a.f a.G e len ∧ ∀ j ∈ a.G, j ≠ a.i → a.C j = false → (⟨a.n, nm, j, a.i, a.th, e j⟩ : PTag) ∈ tags := by
  unfold At.judge at H
  by_cases hp : pre
  · rw [if_neg (not_not_intro hp)] at H
    split at H
    · cases H
    · rename_i hf
      by_cases hv : FitV a.f a.G e len
      · rw [if_pos hv] at H
        refine ⟨hp, (Verdict.ok.inj H).symm, hv, fun j hj hne hc => ?_⟩
        have := List.filter_eq_nil_iff.1 hf j hj
        have h2 : ok j = true ∧ (a.C j = true ∨ (a.link j = true ∧ (⟨a.n, nm, j, a.i, a.th, e j⟩ : PTag) ∈ tags)) :=
          Classical.byContradiction fun hn => this (decide_eq_true ⟨hne, hn⟩)
        rcases h2.2 with h3 | h3
        · rw [hc] at h3; cases h3
        · exact h3.2
      · rw [if_neg hv] at H; cases H
  · rw [if_pos hp] at H; cases H

theorem echo_ok {a : At} {tags nm sent len wd x e} (H : a.echo tags nm sent len wd x = .ok e) :
    e = x.com.ents ∧ wd x.com.word ∧ (∀ j ∈ a.G, (e j).Len len) ∧ e a.i = sent ∧ FitV a.f a.G e len ∧
      ∀ j ∈ a.G, j ≠ a.i → a.C j = false → (⟨a.n, nm, j, a.i, a.th, e j⟩ : PTag) ∈ tags := by
  obtain ⟨⟨_, h2, h3, h4⟩, rfl, h5, h6⟩ := judge_ok H
  exact ⟨rfl, h2, h3, h4, h5, h6⟩
theorem spread_ok {a : At} {tags nm sent x e} (H : a.spread tags nm sent x = .ok e) :
    e a.i = syms a.f sent a.i ∧ FitV a.f a.G e (groups a.f sent.p.length, groups a.f sent.q.length) ∧
      ∀ j ∈ a.G, j ≠ a.i → a.C j = false → (⟨a.n, nm, j, a.i, a.th, e j⟩ : PTag) ∈ tags := by
  obtain ⟨_, rfl, h5, h6⟩ := judge_ok H
  exact ⟨if_pos rfl, h5, h6⟩
theorem mem_mkTags {a : At} {nm x t} (H : t ∈ a.mkTags nm x) : ∃ j, t = ⟨a.n, nm, a.i, j, a.th, x j⟩ := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 H
  exact ⟨j, rfl⟩

theorem length_tab {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem getD_tab {α : Type} {n t : Nat} (g : Nat → α) (z : α) (ht : t < n) : (tab n g).getD t z = g t := by
  simp [tab, List.getD_eq_getElem?_getD, ht]

section gen
variable {F : Type} [Field F] {pt : Id → F} {f : Nat} {S H : List Id}

theorem fit_valAt (hS : Distinct pt S) (hl : f + 1 ≤ S.length) {e : Id → List F} {n : Nat}
    (c : Cons pt f S fun i => (e i).getD n 0) : Fit pt f S (fun i => (e i).getD n 0) (valAt pt S e n) := by
  obtain ⟨v, hv⟩ := c.fit
  have := hv.eq_interp hS hl
  unfold valAt; rw [← this]; exact hv

theorem first_gen (hS : Distinct pt S) (hl : f + 1 ≤ S.length) {e v : Id → List F} {len : Nat} {j : Id}
    (fit : FitAll pt f S e 0 (groups f len))
    (hv : ∀ i ∈ H, e i = tab (groups f len) fun g => sym f len ((v i).getD · 0) g (pt j)) {g : Nat} (hg : g < groups f len) :
    FirstRound pt f len S H (fun t i => (v i).getD t 0) g j ((tab (groups f len) (valAt pt S e)).getD g 0) :=
  ⟨fun i => (e i).getD g 0, fun i hi => by simp only [hv i hi, getD_tab _ _ hg],
    by rw [getD_tab _ _ hg]; exact fit_valAt hS hl (fit g (Nat.zero_le _) hg)⟩

theorem coefs_spec {y : Id → F} (c : Cons pt f S y) :
    ∀ j ∈ S, y j = MM.lsum (List.range (f + 1)) fun r => coefs pt f S y r * pt j ^ r := by
  obtain ⟨g, h1, h2⟩ := c
  obtain ⟨c, hc⟩ := h1.exists_coeffs
  have ex : ∃ c : Nat → F, ∀ j ∈ S, y j = MM.lsum (List.range (f + 1)) fun r => c r * pt j ^ r :=
    ⟨c, fun j hj => (h2 j hj).trans (hc _)⟩
  unfold coefs; rw [dif_pos ex]; exact choose_spec ex

theorem long_gen {e v : Id → List F} {len l : Nat} (fit : FitAll pt f S e 0 l) (hl : groups f len ≤ l)
    (hv : ∀ j ∈ H, ∀ g, g < groups f len → FirstRound pt f len S H (fun t i => (v i).getD t 0) g j ((e j).getD g 0)) :
    (readLong pt f S e len).length = len ∧
    LongOpens pt f len S H (fun _ => H) (fun t j => (v j).getD t 0) ((readLong pt f S e len).getD · 0) :=
  ⟨length_tab _ _, fun g j => (e j).getD g 0, fun g => coefs pt f S fun j => (e j).getD g 0,
    fun g hg => ⟨fun j hj => hv j hj g hg, fun j => (e j).getD g 0, fun _ _ => rfl,
      coefs_spec (fit g (Nat.zero_le _) (by omega))⟩,
    fun t ht => by unfold readLong; exact getD_tab _ _ ht⟩

theorem long_unique (hH : Distinct pt H) (hs : H ⊆ S) (hl : f + 1 ≤ H.length) {len : Nat} {sh sh' : Nat → Id → F}
    {a b : Nat → F} (x : LongOpens pt f len S H (fun _ => H) sh a) (y : LongOpens pt f len S H (fun _ => H) sh' b)
    (he : ∀ t, ∀ j ∈ H, sh t j = sh' t j) : ∀ t, t < len → a t = b t := by
  obtain ⟨Q, c, h1, h2⟩ := x
  obtain ⟨Q', c', h3, h4⟩ := y
  intro t ht
  have hg : t / (f + 1) < groups f len := MM.Share.div_lt_groups ht
  obtain ⟨a1, l, a2, a3⟩ := h1 _ hg
  obtain ⟨b1, l', b2, b3⟩ := h3 _ hg
  have hQ : ∀ j ∈ H, Q (t / (f + 1)) j = Q' (t / (f + 1)) j := fun j hj => by
    refine Fit.unique hH hl ((a1 j hj).fit hs) (((b1 j hj).fit hs).congr fun i hi => ?_)
    have : (fun t => sh t i) = fun t => sh' t i := funext fun t => he t i hi
    simp only [this]
  rw [h2 t ht, h4 t ht]
  refine coeffs_eq_of_agree (xs := H.map pt) hH (by simpa using hl) (fun x hx => ?_) _ (Nat.mod_lt _ (by omega))
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  rw [← a3 j (hs hj), ← b3 j (hs hj), a2 j hj, b2 j hj, hQ j hj]

theorem first_congr {v v' : Id → List F} {len g : Nat} {j : Id} {Q : F}
    (x : FirstRound pt f len S H (fun t i => (v i).getD t 0) g j Q) (he : ∀ i ∈ H, v' i = v i) :
    FirstRound pt f len S H (fun t i => (v' i).getD t 0) g j Q :=
  let ⟨l, h1, h2⟩ := x
  ⟨l, fun i hi => by simp only [h1 i hi, he i hi], h2⟩
end gen

theorem mem_hon {R : Par} {l : List Id} {i : Id} : i ∈ R.hon l ↔ i ∈ l ∧ R.C i = false := by
  simp [Par.hon]

section
variable {R : Par} (ok : R.Ok)
include ok
theorem nodup_S : R.S.Nodup := ok.S_sorted.imp fun h e => by subst e; exact Nat.lt_irrefl _ h
theorem distP : Distinct ptP R.S := placePt_distinct (by decide) (nodup_S ok) (Or.inl ok.S_old)
theorem distQ : Distinct ptQ R.S := placePt_distinct (by decide) (nodup_S ok) (Or.inl ok.S_old)
theorem len_S : R.f + 1 ≤ R.S.length := by have := ok.S_len; omega
theorem hon_len : R.f + 1 ≤ (R.hon R.S).length := by
  have h := MM.Share.honest_ge (nodup_S ok) ok.S_cor ok.S_len
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  congr 1
  refine List.filter_congr fun i hi => ?_
  have := ok.S_old i hi
  cases hc : R.C i <;> simp [Par.cOld, Par.cor, hc, this]
theorem hon_exists : ∃ i, i ∈ R.hon R.S :=
  List.exists_mem_of_length_pos (by have := hon_len ok; omega)
theorem shortP_of_fit {e v : Id → Vec} {len : Nat × Nat} {o lo n : Nat} (fit : FitV R.f R.S e len) (hn : o + lo + n ≤ len.1)
    (hv : ∀ j ∈ R.hon R.S, ∀ t, t < n → (e j).p.getD (o + lo + t) 0 = (v j).p.getD (lo + t) 0) :
    ShortP R v lo n ((((valV R.S e len).p.drop o).drop lo).take n) := by
  have hlen : (valV R.S e len).p.length = len.1 := length_tab _ _
  refine ⟨by simp only [List.length_take, List.length_drop, hlen]; omega, fun t ht => ?_⟩
  have e1 : ((((valV R.S e len).p.drop o).drop lo).take n).getD t 0 = valAt ptP R.S (fun j => (e j).p) (o + lo + t) := by
    rw [← getD_tab (n := len.1) (valAt ptP R.S fun j => (e j).p) 0 (show o + lo + t < len.1 by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ht, if_true, List.getElem?_drop, valV, Nat.add_assoc]
  rw [e1]
  exact ⟨fun j => (e j).p.getD (o + lo + t) 0, fun j hj => hv j hj t ht,
    fit_valAt (distP ok) (len_S ok) (fit.1 _ (Nat.zero_le _) (by omega))⟩
theorem shortP_all {e : Id → Vec} {n m : Nat} (fit : FitV R.f R.S e (n, m)) : ShortP R e 0 n (valV R.S e (n, m)).p := by
  have h := shortP_of_fit ok (v := e) (o := 0) (lo := 0) (n := n) fit (by simp) fun _ _ _ _ => rfl
  have hlen : (valV R.S e (n, m)).p.length = n := length_tab _ _
  rwa [List.drop_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen)] at h
theorem firstP_of_fit {e v : Id → Vec} {len m m' : Nat} {j : Id} (fit : FitV R.f R.S e (groups R.f len, m))
    (hv : ∀ i ∈ R.hon R.S, e i = syms R.f (v i) j ∧ (v i).p.length = len) :
    FirstP R v len j (valV R.S e (groups R.f len, m')).p := fun _ hg =>
  first_gen (e := fun i => (e i).p) (v := fun i => (v i).p) (distP ok) (len_S ok) fit.1
    (fun i hi => by simp only [(hv i hi).1, syms, (hv i hi).2]) hg
theorem firstQ_of_fit {e v : Id → Vec} {len m m' : Nat} {j : Id} (fit : FitV R.f R.S e (m, groups R.f len))
    (hv : ∀ i ∈ R.hon R.S, e i = syms R.f (v i) j ∧ (v i).q.length = len) :
    FirstQ R v len j (valV R.S e (m', groups R.f len)).q := fun _ hg =>
  first_gen (e := fun i => (e i).q) (v := fun i => (v i).q) (distQ ok) (len_S ok) fit.2
    (fun i hi => by simp only [(hv i hi).1, syms, (hv i hi).2]) hg
theorem LongP.unique {e e' : Id → Vec} {len : Nat} {a b : List FP} (x : LongP R e len a) (y : LongP R e' len b)
    (he : ∀ j ∈ R.hon R.S, e j = e' j) : a = b := by
  have h := long_unique ((distP ok).filter _) List.filter_sublist.subset (hon_len ok) x.2 y.2
    fun t j hj => by simp only [he j hj]
  refine List.ext_getElem (x.1.trans y.1.symm) fun t h1 h2 => ?_
  have := h t (x.1 ▸ h1)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] using this
theorem LongQ.unique {e e' : Id → Vec} {len : Nat} {a b : List Fq} (x : LongQ R e len a) (y : LongQ R e' len b)
    (he : ∀ j ∈ R.hon R.S, e j = e' j) : a = b := by
  have h := long_unique ((distQ ok).filter _) List.filter_sublist.subset (hon_len ok) x.2 y.2
    fun t j hj => by simp only [he j hj]
  refine List.ext_getElem (x.1.trans y.1.symm) fun t h1 h2 => ?_
  have := h t (x.1 ▸ h1)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] using this
end
theorem longP_of_fit {R : Par} (_ok : R.Ok) {e v : Id → Vec} {len : Nat} {l : Nat × Nat} (fit : FitV R.f R.S e l)
    (hl : groups R.f len ≤ l.1) (hv : ∀ j ∈ R.hon R.S, FirstP R v len j (e j).p) :
    LongP R v len (readLong ptP R.f R.S (fun j => (e j).p) len) :=
  long_gen (e := fun j => (e j).p) (v := fun j => (v j).p) fit.1 hl hv
theorem longQ_of_fit {R : Par} (_ok : R.Ok) {e v : Id → Vec} {len : Nat} {l : Nat × Nat} (fit : FitV R.f R.S e l)
    (hl : groups R.f len ≤ l.2) (hv : ∀ j ∈ R.hon R.S, FirstQ R v len j (e j).q) :
    LongQ R v len (readLong ptQ R.f R.S (fun j => (e j).q) len) :=
  long_gen (e := fun j => (e j).q) (v := fun j => (v j).q) fit.2 hl hv
theorem FirstP.congr {R : Par} {e e' : Id → Vec} {len j Q} (x : FirstP R e len j Q) (he : ∀ i ∈ R.hon R.S, e' i = e i) :
    FirstP R e' len j Q := fun g hg =>
  first_congr (v := fun i => (e i).p) (v' := fun i => (e' i).p) (x g hg) fun i hi => by simp only [he i hi]
theorem FirstQ.congr {R : Par} {e e' : Id → Vec} {len j Q} (x : FirstQ R e len j Q) (he : ∀ i ∈ R.hon R.S, e' i = e i) :
    FirstQ R e' len j Q := fun g hg =>
  first_congr (v := fun i => (e i).q) (v' := fun i => (e' i).q) (x g hg) fun i hi => by simp only [he i hi]
theorem FirstP.append {R : Par} {e len j Q} (x : FirstP R e len j Q) (hQ : Q.length = groups R.f len) (l : List FP) :
    FirstP R e len j (Q ++ l) := fun g hg => by
  have : (Q ++ l).getD g 0 = Q.getD g 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show g < Q.length by omega)]
  rw [this]; exact x g hg
theorem FirstQ.append {R : Par} {e len j Q} (x : FirstQ R e len j Q) (hQ : Q.length = groups R.f len) (l : List Fq) :
    FirstQ R e len j (Q ++ l) := fun g hg => by
  have : (Q ++ l).getD g 0 = Q.getD g 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show g < Q.length by omega)]
  rw [this]; exact x g hg

end E2E.PA
