import Judge
namespace Moulin.Ident
open Classical

variable {N : Nat}

theorem samePair_refl (p : Pair N) : samePair p p = true := by simp [samePair]

theorem meets_of_samePair {p q : Pair N} (h : samePair p q = true) (s : PSet N) : meets s p = meets s q := by
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [meets, a, b, Bool.or_comm]

theorem addPairs_spec (D ps : List (Pair N)) : ∃ ex, addPairs D ps = D ++ ex ∧ (∀ p ∈ ex, p ∈ ps) ∧
    ∀ p ∈ ps, ∃ q ∈ D ++ ex, samePair p q = true := by
  induction ps generalizing D with
  | nil => exact ⟨[], by simp [addPairs], by simp, by simp⟩
  | cons p ps ih =>
    simp only [addPairs, List.foldl_cons] at ih ⊢
    obtain ⟨ex, h1, h2, h3⟩ := ih (addPair D p)
    by_cases h : D.any (samePair p) = true
    · simp only [addPair, h, if_true] at h1 h3 ⊢
      refine ⟨ex, h1, fun q hq => List.mem_cons_of_mem _ (h2 q hq), fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with e | e
      · subst e; obtain ⟨r, hr, hr'⟩ := List.any_eq_true.1 h
        exact ⟨r, by simp [hr], hr'⟩
      · exact h3 q e
    · simp only [addPair, h] at h1 h3 ⊢
      refine ⟨p :: ex, by simpa using h1, fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.1 hq with e | e
        · simp [e]
        · exact List.mem_cons_of_mem _ (h2 q e)
      · rcases List.mem_cons.1 hq with e | e
        · subst e; exact ⟨q, by simp, samePair_refl q⟩
        · obtain ⟨r, hr, hr'⟩ := h3 q e
          exact ⟨r, by simpa using hr, hr'⟩

theorem degree_honest {D : List (Pair N)} {C : PSet N} (hD : ∀ p ∈ D, meets C p = true) {x}
    (hx : C x = false) : degree D x ≤ card C :=
  card_mono (fun y hy => by
    obtain ⟨p, hp, hs⟩ := List.any_eq_true.1 hy
    have := meets_of_samePair hs C
    rw [hD p hp] at this
    simpa [meets, hx] using this)

theorem degree_append {D ex : List (Pair N)} {x} (h : ends ex x = false) :
    degree (D ++ ex) x = degree D x :=
  card_congr (fun y => by
    rw [List.any_append]
    have : ex.any (samePair (x, y)) = false := by
      rw [List.any_eq_false]; intro p hp hs
      have : ends ex x = true := mem_ends.2 ⟨p, hp, by
        simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases hs with ⟨a, _⟩ | ⟨a, _⟩
        · exact Or.inl a.symm
        · exact Or.inr a.symm⟩
      simp [h] at this
    simp [this])

structure Inv0 (P : Params) (wd : World N) (s : State N) : Prop where
  idC : Sub s.Id wd.C
  pairs : ∀ p ∈ s.Disp, p.1 ≠ p.2 ∧ meets wd.C p = true
  lateB : ∀ x ∈ s.Late, wd.B x = true
  deg : ∀ x, P.f < degree s.Disp x → s.Id x = true
  wideSusp : s.wide = true → IsEmpty s.Susp
  suspId : ∀ x, s.Susp x = true → s.Id x = false

theorem choose1_Id (P : Params) (s : State N) : (choose1 P s).Id = s.Id := by
  simp only [choose1]; split <;> split <;> rfl
theorem choose1_Disp (P : Params) (s : State N) : (choose1 P s).Disp = s.Disp := by
  simp only [choose1]; split <;> split <;> rfl
theorem choose1_Late (P : Params) (s : State N) : (choose1 P s).Late = s.Late := by
  simp only [choose1]; split <;> split <;> rfl
theorem choose1_stuck (P : Params) (s : State N) : (choose1 P s).stuck = s.stuck := by
  simp only [choose1]; split <;> split <;> rfl

theorem choose1_cases (P : Params) (s : State N) :
    ((¬ IsEmpty s.Susp ∧ P.j0 N < s.psi) ∧ (choose1 P s).Susp = emp ∧
      (choose1 P s).wide = !decide (P.f ≤ 2 * card s.Id)) ∨
    ((IsEmpty s.Susp ∨ s.psi ≤ P.j0 N) ∧ (choose1 P s).Susp = s.Susp ∧
      (choose1 P s).wide = (s.wide && !decide (P.f ≤ 2 * card s.Id))) := by
  simp only [choose1]
  by_cases h : ¬ IsEmpty s.Susp ∧ P.j0 N < s.psi
  · left; refine ⟨h, ?_⟩; rw [if_pos h]; split <;> simp_all
  · right
    refine ⟨by
      by_cases h' : IsEmpty s.Susp
      · exact Or.inl h'
      · exact Or.inr (by have : ¬ P.j0 N < s.psi := fun h2 => h ⟨h', h2⟩; omega), ?_⟩
    rw [if_neg h]; split <;> simp_all

theorem isEmpty_emp : IsEmpty (emp : PSet N) := fun _ => rfl

theorem Inv0.choose1 {P : Params} {wd : World N} {s} (h : Inv0 P wd s) : Inv0 P wd (choose1 P s) := by
  refine ⟨by rw [choose1_Id]; exact h.idC, by rw [choose1_Disp]; exact h.pairs,
    by rw [choose1_Late]; exact h.lateB, by rw [choose1_Id, choose1_Disp]; exact h.deg, ?_, ?_⟩
  · rcases choose1_cases P s with ⟨_, h1, _⟩ | ⟨_, h1, h2⟩
    · rw [h1]; intro _; exact isEmpty_emp
    · rw [h1, h2]; intro hw; simp at hw; exact h.wideSusp hw.1
  · rw [choose1_Id]
    rcases choose1_cases P s with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · rw [h1]; intro x hx; simp [emp] at hx
    · rw [h1]; exact h.suspId

theorem fits_of_cover {e : Nat} {D : List (Pair N)} {Z O : PSet N} (hZ : Covers Z D) (hO : Sub O Z)
    (he : card Z ≤ e) : Fits e D O := by
  refine ⟨diff Z O, fun p hp => ?_, by have := card_diff_add hO; omega⟩
  have h1 := mem_restrict.1 hp
  have h2 := hZ p h1.1
  have h3 := h1.2
  simp only [meets, diff, Bool.or_eq_false_iff] at h2 h3 ⊢
  simp [h3.1, h3.2, h2]

theorem sub_addLate (e : Nat) (D : List (Pair N)) (O : PSet N) (r) : Sub O (addLate e D O r) := by
  induction r generalizing O with
  | nil => exact fun _ h => h
  | cons i r ih =>
    simp only [addLate]; split
    · exact fun x hx => ih _ x (by simp [union, hx])
    · exact fun _ h => h

theorem addLate_sub (e : Nat) (D : List (Pair N)) (O : PSet N) (r) :
    Sub (addLate e D O r) (union O (ofList r)) := by
  induction r generalizing O with
  | nil => intro x hx; simp only [addLate] at hx; simp [union, hx]
  | cons i r ih =>
    simp only [addLate]; split
    · intro x hx; have := ih _ x hx
      simp only [union, single, ofList, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons] at this ⊢
      rcases this with (h | h) | h <;> simp [h]
    · intro x hx; simp [union, hx]

theorem fits_addLate {e : Nat} {D : List (Pair N)} {O : PSet N} (h : Fits e D O) (r) :
    Fits e D (addLate e D O r) := by
  induction r generalizing O with
  | nil => exact h
  | cons i r ih =>
    simp only [addLate]; split
    · rename_i h'; exact ih h'
    · exact h

theorem addLate_all {e : Nat} {D : List (Pair N)} {Z O : PSet N} (hZ : Covers Z D) (he : card Z ≤ e)
    (r : List (Fin N)) (hO : Sub (union O (ofList r)) Z) : addLate e D O r = union O (ofList r) := by
  induction r generalizing O with
  | nil => funext x; simp [addLate, union, ofList]
  | cons i r ih =>
    have e1 : union (union O (single i)) (ofList r) = union O (ofList (i :: r)) := by
      funext x; simp [union, single, ofList, Bool.or_assoc]
    have hf : Fits e D (union O (single i)) := fits_of_cover hZ (fun x hx => hO x (by
      rw [← e1]; simp only [union] at hx ⊢; simp [hx])) he
    simp only [addLate, hf, if_true]
    rw [ih (by rw [e1]; exact hO), e1]

theorem card_firstOf (n : Nat) (a : PSet N) : card (firstOf n a) = min n (card a) := by
  rw [firstOf, card_ofList_nodup _ (List.Nodup.sublist (List.take_sublist _ _)
    (List.Nodup.sublist List.filter_sublist (List.nodup_finRange N)))]
  simp [card, List.countP_eq_length_filter]

theorem firstOf_sub (n : Nat) (a : PSet N) : Sub (firstOf n a) a := by
  intro x hx
  simp only [firstOf, ofList, decide_eq_true_eq] at hx
  exact (List.mem_filter.1 (List.mem_of_mem_take hx)).2

structure PlanOK (P : Params) (t : State N) (pl : Plan N) (n : Nat) : Prop where
  notStuck : t.stuck = false
  WS : Sub pl.W pl.S
  SX : ∀ x, pl.S x = true → pl.X x = false
  covers : Covers pl.X t.Disp
  cardX : card pl.X ≤ P.e N
  O3X : Sub (t.O3 (P.e N) n) pl.X
  XM : Sub pl.X (union (t.O2 (P.e N)) (ends pl.Match))
  matching : Matching pl.Match
  mDisp : ∀ p ∈ pl.Match, p ∈ t.Disp ∧ meets (t.O2 (P.e N)) p = false
  mCases : ∀ p ∈ pl.Match, p ∈ (apartB (t.O2 (P.e N)) t.Disp).take n ∨ meets (t.O3 (P.e N) n) p = false
  wideW : t.wide = true → pl.W = compl pl.X
  cardW : P.T ≤ N → P.T ≤ card pl.W
  nle : n ≤ (apartB (t.O2 (P.e N)) t.Disp).length
  longest : ∀ n', n < n' → n' ≤ (apartB (t.O2 (P.e N)) t.Disp).length → ¬ Fits (P.e N) t.Disp (t.O3 (P.e N) n')

theorem State.O3_eq (t : State N) (e n : Nat) :
    t.O3 e n = union (t.O2 e) (ends ((apartB (t.O2 e) t.Disp).take n)) := by
  simp [State.O3, apart_restrict]

theorem Chooses.eq_choose1 {P : Params} {s t : State N} {o} (h : Chooses P s t o) : t = choose1 P s := by
  cases h <;> simp_all

theorem Chooses.planOK {P : Params} {s t : State N} {pl} (h : Chooses P s t (some pl)) :
    ∃ n, PlanOK P t pl n := by
  cases h with
  | plan _ n Cov M2 S ht hst hn hfit hlong hcov hM2 hM2m hsub hWS hSX =>
    refine ⟨n, ?_⟩
    rw [apart_restrict] at hn hlong
    have hXcov : Covers (union (t.O3 (P.e N) n) Cov) t.Disp := by
      intro p hp
      rw [meets_union]
      cases hm : meets (t.O3 (P.e N) n) p
      · simpa using hcov.1 p (mem_restrict.2 ⟨hp, hm⟩)
      · rfl
    have hcard : card (union (t.O3 (P.e N) n) Cov) ≤ P.e N := by
      obtain ⟨c, hc, hc'⟩ := hfit
      have := hcov.2 c hc
      have := card_union_le (t.O3 (P.e N) n) Cov
      omega
    refine ⟨hst, hWS, fun x hx => by simpa [compl] using hSX x hx, hXcov, hcard,
      fun x hx => by simp [union, hx], ?_, ?_, ?_, ?_, ?_, ?_, hn, hlong⟩
    · intro x hx
      simp only [apart_restrict, ends_append]
      rw [State.O3_eq] at hx
      simp only [union, Bool.or_eq_true] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (hsub x hx))
    · simp only [apart_restrict]
      refine List.pairwise_append.2 ⟨List.Pairwise.sublist (List.take_sublist _ _) (matching_apartB _ _), hM2m, ?_⟩
      intro a ha b hb
      have := (mem_restrict.1 (hM2 b hb)).2
      rw [State.O3_eq, meets_union, meets_ends] at this
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.all_eq_true] at this
      exact this.2 a ha
    · intro p hp
      simp only [apart_restrict] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact mem_apartB (List.mem_of_mem_take hp)
      · have := mem_restrict.1 (hM2 p hp)
        refine ⟨this.1, ?_⟩
        have h2 := this.2
        rw [State.O3_eq, meets_union] at h2
        simp only [Bool.or_eq_false_iff] at h2
        exact h2.1
    · intro p hp
      simp only [apart_restrict] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (mem_restrict.1 (hM2 p hp)).2
    · intro hw; simp [hw]
    · intro hT
      have h1 := card_compl (union (t.O3 (P.e N) n) Cov)
      simp only [Params.e] at hcard h1 ⊢
      split
      · omega
      · rw [card_firstOf]; omega

theorem State.sub_O2 (t : State N) (e : Nat) : Sub (union t.Id t.Susp) (t.O2 e) := sub_addLate _ _ _ _

theorem PlanOK.O2X {P : Params} {t : State N} {pl n} (h : PlanOK P t pl n) : Sub (t.O2 (P.e N)) pl.X :=
  fun x hx => h.O3X x (by simp [State.O3, union, hx])

theorem PlanOK.IdX {P : Params} {t : State N} {pl n} (h : PlanOK P t pl n) : Sub t.Id pl.X :=
  fun x hx => h.O2X x (t.sub_O2 _ x (by simp [union, hx]))

theorem PlanOK.SuspX {P : Params} {t : State N} {pl n} (h : PlanOK P t pl n) : Sub t.Susp pl.X :=
  fun x hx => h.O2X x (t.sub_O2 _ x (by simp [union, hx]))

theorem PlanOK.aside_eq {P : Params} {t : State N} {pl n} (h : PlanOK P t pl n) :
    aside pl.Match t.Id = pl.Match := by
  simp only [aside, restrict, List.filter_eq_self]
  intro p hp
  have := (h.mDisp p hp).2
  have h2 := t.sub_O2 (P.e N)
  have a := h2 p.1; have b := h2 p.2
  simp only [meets, union, Bool.or_eq_false_iff] at this a b ⊢
  cases h1 : t.Id p.1 <;> cases h2 : t.Id p.2 <;> simp_all

structure Note1OK (P : Params) (wd : World N) (t : State N) (pl : Plan N) (fd : Finding N P.f)
    (ex : List (Pair N)) : Prop where
  disp : (note1 P t fd).Disp = t.Disp ++ ex
  exS : ∀ p ∈ ex, pl.S p.1 = true ∧ pl.S p.2 = true ∧ p.1 ≠ p.2 ∧ meets wd.C p = true
  exNe : fd.pairs ≠ [] → ex ≠ []
  exNil : fd.pairs = [] → ex = []
  idSub : Sub t.Id (note1 P t fd).Id
  idNew : ∀ x, (note1 P t fd).Id x = true → t.Id x = true ∨ pl.S x = true
  idC : Sub (note1 P t fd).Id wd.C
  deg : ∀ x, P.f < degree (note1 P t fd).Disp x → (note1 P t fd).Id x = true
  late : ∀ x, x ∈ (note1 P t fd).Late ↔ x ∈ t.Late ∨ x ∈ fd.silent

theorem note1_ok {P : Params} {wd : World N} (hf : card wd.C ≤ P.f) {t pl n fd}
    (hi : Inv0 P wd t) (hp : PlanOK P t pl n) (hs : Sound wd pl fd) : ∃ ex, Note1OK P wd t pl fd ex := by
  obtain ⟨ex, h1, h2, h3⟩ := addPairs_spec t.Disp fd.pairs
  have hall : ∀ p ∈ t.Disp ++ ex, meets wd.C p = true := by
    intro p hp'; rcases List.mem_append.1 hp' with h | h
    · exact (hi.pairs p h).2
    · exact (hs.pairs p (h2 p h)).2.2.2
  refine ⟨ex, h1, fun p hp' => hs.pairs p (h2 p hp'), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne hex
    subst hex
    obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨q, hq, hpq⟩ := h3 p hp'
    have a := meets_of_samePair hpq pl.X
    rw [hp.covers q (by simpa using hq)] at a
    have b := hs.pairs p hp'
    simp [meets, hp.SX _ b.1, hp.SX _ b.2.1] at a
  · intro hn; cases ex with
    | nil => rfl
    | cons p ex => have := h2 p (by simp); simp [hn] at this
  · intro x hx; simp [note1, union, hx]
  · intro x hx
    simp only [note1, union, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (hs.cheaters x hx).1
    · rw [h1] at hx
      cases he : ends ex x
      · rw [degree_append he] at hx; exact Or.inl (hi.deg x hx)
      · obtain ⟨p, hp', hx'⟩ := mem_ends.1 he
        have := hs.pairs p (h2 p hp')
        rcases hx' with e | e <;> subst e
        · exact Or.inr this.1
        · exact Or.inr this.2.1
  · intro x hx
    simp only [note1, union, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with (hx | hx) | hx
    · exact hi.idC x hx
    · exact (hs.cheaters x hx).2
    · rw [h1] at hx
      cases hC : wd.C x
      · have := degree_honest hall hC; omega
      · rfl
  · intro x hx; simp only [note1] at hx ⊢; simp [union, hx]
  · intro x; simp only [note1, List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases h : x ∈ fd.silent <;> simp [h]

theorem Sound.none {f} (wd : World N) (pl : Plan N) : Sound wd pl (Finding.none : Finding N f) :=
  ⟨by simp [Finding.none], by simp [Finding.none], by simp [Finding.none, emp], by simp [Finding.none]⟩

theorem note1_list {P : Params} {wd : World N} {t pl fd L} (hi : Inv0 P wd t) (hs : Sound wd pl fd)
    (hL : fd.list = some L) : (note1 P t fd).Id = t.Id ∧ (note1 P t fd).Disp = t.Disp ∧
      (note1 P t fd).Late = t.Late := by
  obtain ⟨h1, h2, h3, _⟩ := hs.list L hL
  refine ⟨?_, by simp [note1, h2, addPairs], by simp [note1, h1]⟩
  funext x
  have a := hi.deg x; have b := h3 x
  simp only [note1, h2, addPairs, List.foldl_nil, union, b]
  cases h : t.Id x <;> simp_all

theorem Inv0.notes {P : Params} {wd : World N} (hf : card wd.C ≤ P.f) {t pl n fd u}
    (hi : Inv0 P wd t) (hp : PlanOK P t pl n) (hs : Sound wd pl fd) (hn : Notes P t pl fd u) :
    Inv0 P wd u := by
  obtain ⟨ex, h1⟩ := note1_ok hf hi hp hs
  have hMC : ∀ p ∈ pl.Match, meets wd.C p = true := fun p h => (hi.pairs p (hp.mDisp p h).1).2
  have base : Inv0 P wd (note1 P t fd) := by
    refine ⟨h1.idC, ?_, ?_, h1.deg, hi.wideSusp, ?_⟩
    · rw [h1.disp]; intro p hp'; rcases List.mem_append.1 hp' with h | h
      · exact hi.pairs p h
      · exact (h1.exS p h).2.2
    · intro x hx; rcases (h1.late x).1 hx with h | h
      · exact hi.lateB x h
      · exact (hs.silent x h).2
    · intro x hx
      cases hId : (note1 P t fd).Id x
      · rfl
      · rcases h1.idNew x hId with h | h
        · have := hi.suspId x hx; simp_all
        · have := hp.SX x h; have := hp.SuspX x hx; simp_all
  have judged : ∀ {L Id' r}, fd.list = some L → Judge L pl.W pl.Match (note1 P t fd).Id Id' r →
      Sub Id' wd.C ∧ (∀ x, P.f < degree (note1 P t fd).Disp x → Id' x = true) ∧
      (∀ x, t.Susp x = true → Id' x = false) := by
    intro L Id' r hL hJ
    refine ⟨judge_sound hp.matching hMC hf (hs.list L hL).2.2.2.1 hJ h1.idC,
      fun x hx => (judge_sub hJ).1 x (h1.deg x hx), fun x hx => ?_⟩
    cases hId : Id' x
    · rfl
    · rcases (judge_sub hJ).2 x hId with h | h
      · have := base.suspId x hx; simp_all
      · have := hp.SX x (hp.WS x h); have := hp.SuspX x hx; simp_all
  cases hn with
  | noList => exact base
  | stop L Id' r hL hJ _ =>
    have := judged hL hJ
    exact ⟨this.1, base.pairs, base.lateB, this.2.1, hi.wideSusp, this.2.2⟩
  | pop L Id' w x rest hL hJ _ _ hl =>
    have := judged hL hJ
    exact ⟨this.1, base.pairs, fun y hy => base.lateB y (by rw [hl]; exact List.mem_cons_of_mem _ hy),
      this.2.1, hi.wideSusp, this.2.2⟩
  | setStuck L Id' w hL hJ _ _ _ =>
    have := judged hL hJ
    exact ⟨this.1, base.pairs, base.lateB, this.2.1, hi.wideSusp, this.2.2⟩
  | suspect L Id' w p hL hJ hg hw _ =>
    have := judged hL hJ
    refine ⟨this.1, base.pairs, base.lateB, this.2.1, fun h => by simp [note1, hw] at h, fun x hx => ?_⟩
    simp only [union, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact this.2.2 x hx
    · have e := (note1_list hi hs hL).1
      rw [e] at hJ
      have e2 := (judge_first hJ hg).1
      simp only [off, Bool.and_eq_true] at hx
      have a := hp.SX x (hp.WS x hx.1)
      have b := hp.IdX x
      show Id' x = false
      rw [e2]; cases h : t.Id x <;> simp_all
  | widen L Id' w hL hJ _ _ _ =>
    have := judged hL hJ
    exact ⟨this.1, base.pairs, base.lateB, this.2.1, fun _ => isEmpty_emp, fun x hx => by simp [emp] at hx⟩

theorem Run.inv0 {P : Params} {wd : World N} (hf : card wd.C ≤ P.f) {s n} (h : Run P wd s n) :
    Inv0 P wd s := by
  induction h with
  | init => exact ⟨by simp [State.init, Sub, emp], by simp [State.init], by simp [State.init],
      by intro x hx; simp [State.init, degree, card] at hx, by simp [State.init], by simp [State.init, emp]⟩
  | finding fd _ hc hs _ hn ih =>
    obtain ⟨k, hp⟩ := hc.planOK
    exact Inv0.notes hf (hc.eq_choose1 ▸ ih.choose1) hp hs hn
  | noFinding _ hc hn ih =>
    obtain ⟨k, hp⟩ := hc.planOK
    exact Inv0.notes hf (hc.eq_choose1 ▸ ih.choose1) hp (Sound.none _ _) hn
  | retire _ hc ih => exact hc.eq_choose1 ▸ ih.choose1
  | signed _ ih => exact ⟨ih.idC, ih.pairs, ih.lateB, ih.deg, ih.wideSusp, ih.suspId⟩

end Moulin.Ident
