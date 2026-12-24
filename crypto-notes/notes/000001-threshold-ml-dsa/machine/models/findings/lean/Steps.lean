import NeverBot
import Poly
namespace Moulin.Ident
open Classical

variable {N : Nat}

def State.O0 (s : State N) : PSet N := union s.Id (ofList s.Late)

theorem State.O1_eq (s : State N) : s.O1 = union s.O0 s.Susp := rfl

theorem union_isEmpty {a b : PSet N} (h : IsEmpty b) : union a b = a := by
  funext x; simp [union, h x]

theorem Inv0.O0B {P : Params} {wd : World N} {t : State N} (hi : Inv0 P wd t) : Sub t.O0 wd.B := by
  intro x hx
  simp only [State.O0, union, ofList, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with h | h
  · exact wd.sub x (hi.idC x h)
  · exact hi.lateB x h

theorem meets_mono {a b : PSet N} (h : Sub a b) {p} (hp : meets a p = true) : meets b p = true := by
  simp only [meets, Bool.or_eq_true] at hp ⊢
  rcases hp with e | e
  · exact Or.inl (h _ e)
  · exact Or.inr (h _ e)

theorem not_meets_of_sub {a b : PSet N} (h : Sub a b) {p} (hp : meets b p = false) : meets a p = false := by
  cases e : meets a p
  · rfl
  · rw [meets_mono h e] at hp; exact absurd hp (by simp)

theorem Inv0.coversB {P : Params} {wd : World N} {t : State N} (hi : Inv0 P wd t) : Covers wd.B t.Disp :=
  fun p hp => meets_mono wd.sub (hi.pairs p hp).2

theorem O2_eq_O1 {P : Params} {wd : World N} {t : State N} (hi : Inv0 P wd t) (hj : card wd.B ≤ P.e N)
    (hs : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) : t.O2 (P.e N) = t.O1 := by
  have e : union (union t.Id t.Susp) (ofList t.Late.reverse) = t.O1 := by
    funext x; simp only [State.O1, union, ofList, List.mem_reverse]
    cases t.Id x <;> cases t.Susp x <;> simp
  rw [State.O2, ← e]
  rcases hs with hs | hs
  · apply addLate_all hi.coversB hj
    rw [e, State.O1_eq, union_isEmpty hs]; exact hi.O0B
  · apply addLate_all (covers_apartB t.O1 t.Disp)
    · have := card_O1_apart t; have := two_j0_le_e P N; omega
    · rw [e]; intro x hx; simp [union, hx]

theorem ends_take_mono (l : List (Pair N)) {a b : Nat} (h : a ≤ b) : Sub (ends (l.take a)) (ends (l.take b)) := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_ends.1 hx
  exact mem_ends.2 ⟨p, (List.take_prefix_take_left h).subset hp, hx⟩

theorem PlanOK.prefix_in_X {P : Params} {t : State N} {pl n} (hp : PlanOK P t pl n) {n' : Nat} {Z : PSet N}
    (hn' : n' ≤ (apartB (t.O2 (P.e N)) t.Disp).length) (hZ : Covers Z t.Disp) (he : card Z ≤ P.e N)
    (hsub : Sub (t.O3 (P.e N) n') Z) : Sub (ends ((apartB (t.O2 (P.e N)) t.Disp).take n')) pl.X := by
  have : n' ≤ n := by
    apply Classical.byContradiction; intro h
    exact hp.longest n' (by omega) hn' (fits_of_cover hZ hsub he)
  intro x hx
  apply hp.O3X
  rw [State.O3_eq]
  simp [union, ends_take_mono _ this x hx]

theorem PlanOK.early {P : Params} {wd : World N} {t : State N} {pl n} (hp : PlanOK P t pl n)
    (hi : Inv0 P wd t) (hj : card wd.B ≤ P.e N) (hs : t.psi ≤ P.j0 N) :
    Sub (union t.O1 (ends (apartB t.O1 t.Disp))) pl.X := by
  have e := O2_eq_O1 hi hj (Or.inr hs)
  have h := hp.prefix_in_X (Nat.le_refl _) (covers_apartB t.O1 t.Disp)
    (by have := card_O1_apart t; have := two_j0_le_e P N; omega)
    (by rw [State.O3_eq, e, List.take_length]; exact fun _ h => h)
  rw [e, List.take_length] at h
  intro x hx
  simp only [union, Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · exact hp.O2X x (by rw [e]; exact hx)
  · exact h x hx

theorem PlanOK.base {P : Params} {wd : World N} {t : State N} {pl n} (hp : PlanOK P t pl n)
    (hi : Inv0 P wd t) (hj : card wd.B ≤ P.e N) (hs : IsEmpty t.Susp) :
    Sub (union t.O0 (ends ((apartB t.O0 t.Disp).take (P.e N - card wd.B)))) pl.X := by
  have e : t.O2 (P.e N) = t.O0 := by rw [O2_eq_O1 hi hj (Or.inl hs), State.O1_eq, union_isEmpty hs]
  let A := apartB t.O0 t.Disp
  let n' := min (P.e N - card wd.B) A.length
  have hA : A.take n' = A.take (P.e N - card wd.B) := by
    simp only [n', List.take_eq_take_iff]; omega
  have hcard : card (union wd.B (ends (A.take n'))) ≤ P.e N := by
    have h1 := card_ends_diff_le (A.take n') wd.B
      (fun p hp' => hi.coversB p (mem_apartB (List.mem_of_mem_take hp')).1)
    have h2 := card_lin2 (union wd.B (ends (A.take n'))) emp wd.B (diff (ends (A.take n')) wd.B) (fun x => by
      simp only [union, diff, emp]; cases wd.B x <;> cases ends (A.take n') x <;> simp)
    simp only [List.length_take, card_emp] at h1 h2
    omega
  have h := hp.prefix_in_X (n' := n') (Z := union wd.B (ends (A.take n'))) (by rw [e]; exact Nat.min_le_right _ _)
    (fun p hp' => by rw [meets_union, hi.coversB p hp']; rfl) hcard
    (by
      rw [State.O3_eq, e]; intro x hx
      simp only [union, Bool.or_eq_true] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (hi.O0B x hx)
      · exact Or.inr hx)
  rw [e, hA] at h
  intro x hx
  simp only [union, Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · exact hp.O2X x (by rw [e]; exact hx)
  · exact h x hx

theorem apart_grow {O Z X : PSet N} {D ex : List (Pair N)}
    (hX : Sub (union O (ends (apartB O D))) X) (hZ : ∀ x, Z x = true → X x = false)
    (hex : ∀ p ∈ ex, meets X p = false) (hs : (∃ x, Z x = true) ∨ ex ≠ []) :
    card O ≤ card (union O Z) ∧ (apartB O D).length ≤ (apartB (union O Z) (D ++ ex)).length ∧
    (card O + 1 ≤ card (union O Z) ∨ (apartB O D).length + 1 ≤ (apartB (union O Z) (D ++ ex)).length) := by
  have h1 : Sub O (union O Z) := fun x hx => by simp [union, hx]
  have h2 : apartB O D <+: apartB (union O Z) (D ++ ex) := by
    apply prefix_apartB D ex O Z _ (List.prefix_refl _)
    intro p hp
    have a := hX p.1 (by simp only [union, Bool.or_eq_true]; exact Or.inr (mem_ends.2 ⟨p, hp, Or.inl rfl⟩))
    have b := hX p.2 (by simp only [union, Bool.or_eq_true]; exact Or.inr (mem_ends.2 ⟨p, hp, Or.inr rfl⟩))
    have c := hZ p.1; have d := hZ p.2
    simp only [meets]
    cases h1 : Z p.1 <;> cases h2 : Z p.2 <;> simp_all
  refine ⟨card_mono h1, h2.length_le, ?_⟩
  by_cases hz : ∃ x, Z x = true
  · obtain ⟨x, hx⟩ := hz
    left
    refine card_lt_of_sub h1 x (by simp [union, hx]) ?_
    have a := hZ x hx; have b := hX x
    cases h : O x <;> simp_all [union]
  · right
    have hz' : IsEmpty Z := fun x => by
      cases h : Z x
      · rfl
      · exact absurd ⟨x, h⟩ hz
    rw [union_isEmpty hz', apartB_append]
    rcases hs with hs | hs
    · exact absurd hs hz
    · cases ex with
      | nil => exact absurd rfl hs
      | cons p ex =>
        have := not_meets_of_sub hX (hex p (by simp))
        simp [apartB, this]

theorem psi_mono (O Z : PSet N) (D ex : List (Pair N)) :
    card O + (apartB O D).length ≤ card (union O Z) + (apartB (union O Z) (D ++ ex)).length := by
  have h1 := apartB_length_le D O (union O Z)
  have h2 := card_diff_add (a := union O Z) (b := O) (fun x hx => by simp [union, hx])
  rw [apartB_append, List.length_append]; omega

theorem psi_le_bad {O B : PSet N} {D : List (Pair N)} (hO : Sub O B) (hD : Covers B D) :
    card O + (apartB O D).length ≤ card B := by
  have h1 := matching_count (matching_apartB O D) B O (fun p hp => hD p (mem_apartB hp).1)
    (fun p hp => (mem_apartB hp).2)
  have := card_diff_add hO
  omega

structure Grow (wd : World N) (t u : State N) (pl : Plan N) (Z : PSet N) (ex : List (Pair N)) : Prop where
  o0 : u.O0 = union t.O0 Z
  zX : ∀ x, Z x = true → pl.X x = false
  disp : u.Disp = t.Disp ++ ex
  exX : ∀ p ∈ ex, meets pl.X p = false
  some : (∃ x, Z x = true) ∨ ex ≠ []
  susp : u.Susp = t.Susp
  wide : u.wide = t.wide
  idSub : Sub t.Id u.Id

structure Opened (P : Params) (wd : World N) (t u : State N) (pl : Plan N) : Prop where
  id : u.Id = t.Id
  disp : u.Disp = t.Disp
  late : u.Late = t.Late
  notWide : t.wide = false
  notHalf : ¬ P.f ≤ 2 * card t.Id
  res : (u.wide = true ∧ IsEmpty u.Susp ∧ ¬ 2 * card wd.C ≤ P.f) ∨
    (u.wide = false ∧ ∃ Z, u.Susp = union t.Susp Z ∧ (∃ x, Z x = true) ∧ (∀ x, Z x = true → pl.X x = false) ∧
      (2 * card wd.C ≤ P.f → Sub Z wd.C) ∧ (Sub (ends pl.Match) pl.X → P.T ≤ card Z + 2 * P.f))

theorem true_decodes {f} {F : Type} {K : Code N F f} {W C : PSet N} {w : Fin N → F} (hW : 2 * f + 1 ≤ card W)
    (hC : 2 * card C ≤ f) (h : Fit K (diff W C) w) : ∃ q, DecodesTo K W w q ∧ Sub (off W q w) C := by
  obtain ⟨q, hq, hqw⟩ := h
  have hs : Sub (off W q w) C := fun x => by
    have := hqw x
    simp only [off, diff] at this ⊢
    cases hW : W x <;> cases hC : C x <;> simp_all
  have := card_mono hs
  exact ⟨q, ⟨hq, by omega, by omega⟩, hs⟩

theorem union_diff_of_sub {a b : PSet N} (h : Sub a b) : b = union a (diff b a) := by
  funext x; have := h x; simp only [union, diff]; cases ha : a x <;> cases hb : b x <;> simp_all

theorem notes_cases {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hj : card wd.B ≤ P.e N) {t pl n fd u}
    (hi : Inv0 P wd t) (hp : PlanOK P t pl n) (hO : t.O2 (P.e N) = t.O1)
    (hs : Sound wd pl fd) (hh : HasFinding fd) (hn : Notes P t pl fd u) :
    (∃ Z ex, Grow wd t u pl Z ex) ∨ Opened P wd t u pl := by
  obtain ⟨ex, h1⟩ := note1_ok hf hi hp hs
  have hO0X : Sub t.O0 pl.X := fun x hx => hp.O2X x (by rw [hO, State.O1_eq]; simp [union, hx])
  have hexX : ∀ p ∈ ex, meets pl.X p = false := fun p h => by
    have := h1.exS p h; simp [meets, hp.SX _ this.1, hp.SX _ this.2.1]
  have notWide : ∀ {L Id' w}, fd.list = some L → Judge L pl.W pl.Match (note1 P t fd).Id Id' (some w) →
      ¬ Grew t.Id Id' → t.wide = false ∧ ¬ P.f ≤ 2 * card t.Id := by
    intro L Id' w hL hJ hg
    obtain ⟨_, _, h2, h3⟩ := open_facts hi hs hL hJ hg
    refine ⟨?_, fun hh => h3 (passes_half hT hN hf hi hp hh L h2)⟩
    cases hw : t.wide
    · rfl
    · exfalso
      refine h3 (passes_wide hT hN hf hi hp hw wd.sub hj ?_ L h2)
      rw [hO, State.O1_eq, union_isEmpty (hi.wideSusp hw)]; exact hi.O0B
  have diffW : diff pl.W t.Id = pl.W := by
    funext x; have a := hp.SX x; have b := hp.WS x; have c := hp.IdX x
    simp only [diff]; cases h1 : pl.W x <;> cases h2 : t.Id x <;> simp_all
  have grow : ∀ (Id' : PSet N), Sub (note1 P t fd).Id Id' → (∀ x, Id' x = true → t.Id x = true ∨ pl.S x = true) →
      ((fd.silent ≠ [] ∨ fd.pairs ≠ [] ∨ ¬ IsEmpty fd.cheaters) ∨ Grew t.Id Id') →
      ∃ Z ex, Grow wd t { note1 P t fd with Id := Id' } pl Z ex := by
    intro Id' hs1 hs2 hs3
    let u : State N := { note1 P t fd with Id := Id' }
    have hsub : Sub t.O0 u.O0 := by
      intro x hx
      simp only [State.O0, union, ofList, Bool.or_eq_true, decide_eq_true_eq, u] at hx ⊢
      rcases hx with h | h
      · exact Or.inl (hs1 x (h1.idSub x h))
      · exact Or.inr ((h1.late x).2 (Or.inl h))
    have hnew : ∀ x, u.O0 x = true → pl.S x = true → diff u.O0 t.O0 x = true := by
      intro x a b
      have c := hp.SX x b; have d := hO0X x
      simp only [diff, a]; cases h : t.O0 x <;> simp_all
    refine ⟨diff u.O0 t.O0, ex, union_diff_of_sub hsub, ?_, h1.disp, hexX, ?_, rfl, rfl,
      fun x hx => hs1 x (h1.idSub x hx)⟩
    · intro x hx
      simp only [diff, State.O0, union, ofList, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, u] at hx
      apply hp.SX
      rcases hx.1 with h | h
      · rcases hs2 x h with h' | h'
        · simp [hx.2.1] at h'
        · exact h'
      · rcases (h1.late x).1 h with h' | h'
        · exact absurd h' hx.2.2
        · exact (hs.silent x h').1
    · rcases hs3 with (h | h | h) | ⟨x, a, b⟩
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
        exact Or.inl ⟨x, hnew x (by
          simp only [State.O0, union, ofList, Bool.or_eq_true, decide_eq_true_eq, u]
          exact Or.inr ((h1.late x).2 (Or.inr hx))) (hs.silent x hx).1⟩
      · exact Or.inr (h1.exNe h)
      · have : ∃ x, fd.cheaters x = true := Classical.byContradiction fun hn => h fun x => by
          cases e : fd.cheaters x
          · rfl
          · exact absurd ⟨x, e⟩ hn
        obtain ⟨x, hx⟩ := this
        exact Or.inl ⟨x, hnew x (by
          simp only [State.O0, union, Bool.or_eq_true, u]
          exact Or.inl (hs1 x (by simp [note1, union, hx]))) (hs.cheaters x hx).1⟩
      · rcases hs2 x a with h | h
        · simp [b] at h
        · exact Or.inl ⟨x, hnew x (by simp [State.O0, union, u, a]) h⟩
  cases hn with
  | noList hL =>
    left
    refine grow _ (fun _ h => h) h1.idNew (Or.inl ?_)
    rcases hh with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · simp [hL] at h
  | stop L Id' r hL hJ hr =>
    left
    refine grow Id' (judge_sub hJ).1 (fun x hx => ?_) (Or.inr ?_)
    · rcases (judge_sub hJ).2 x hx with h | h
      · exact h1.idNew x h
      · exact Or.inr (hp.WS x h)
    · apply Classical.byContradiction; intro hg
      rcases hr with hr | hr
      · rw [(note1_list hi hs hL).1] at hJ
        obtain ⟨_, h | ⟨w, e, _⟩⟩ := judge_first hJ hg
        · obtain ⟨w, hw, hw'⟩ := (hs.list L hL).2.2.2.2
          have := h.2 w hw
          rw [diffW] at this
          exact hw' this
        · simp [hr] at e
      · exact hg hr
  | pop L Id' w x rest hL hJ hg hw _ => have := (notWide hL hJ hg).1; simp [hw] at this
  | setStuck L Id' w hL hJ hg hw _ => have := (notWide hL hJ hg).1; simp [hw] at this
  | suspect L Id' w p hL hJ hg hw hd =>
    right
    obtain ⟨e1, e2, e3, e4⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    refine ⟨e1, e.2.1, e.2.2, hw, (notWide hL hJ hg).2, Or.inr ⟨hw, off pl.W p w, rfl, ?_, ?_, ?_, ?_⟩⟩
    · rw [diffW] at e2; exact off_nonempty hd.1 e2.notFit
    · intro x hx; simp only [off, Bool.and_eq_true] at hx; exact hp.SX x (hp.WS x hx.1)
    · intro hc
      obtain ⟨q, hq, hq'⟩ := true_decodes (by have := hp.cardW hN; omega) hc e3
      rw [decodesTo_unique _ _ _ _ _ hd hq]; exact hq'
    · intro hM
      have eY : ySet pl.W pl.Match t.Id = pl.W := by
        rw [ySet, diffW, hp.aside_eq]
        funext x; have a := hp.SX x; have b := hp.WS x; have c := hM x
        simp only [diff]; cases h1 : pl.W x <;> cases h2 : ends pl.Match x <;> simp_all
      have a := card_agree_off pl.W p w
      have b := hp.cardW hN
      apply Classical.byContradiction; intro hlt
      exact e4 ⟨p, by rw [eY]; exact hd, by rw [eY]; omega⟩
  | widen L Id' w hL hJ hg hw hd =>
    right
    obtain ⟨e1, _, e3, _⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    refine ⟨e1, e.2.1, e.2.2, hw, (notWide hL hJ hg).2, Or.inl ⟨rfl, isEmpty_emp, fun hc => ?_⟩⟩
    obtain ⟨q, hq, _⟩ := true_decodes (by have := hp.cardW hN; omega) hc e3
    exact hd ⟨q, hq⟩

theorem notes_none {P : Params} {wd : World N} {t pl u} (hi : Inv0 P wd t)
    (hn : Notes P t pl Finding.none u) : u = { t with failed := true } := by
  have e : note1 P t Finding.none = { t with failed := true } := by
    simp only [note1, Finding.none, addPairs, List.foldl_nil, union_emp, List.append_nil]
    congr 1
    · funext x; have := hi.deg x; simp only [union]
      cases h : t.Id x
      · rw [h] at this; simp only [Bool.false_or]
        exact decide_eq_false (fun h' => by simpa using this h')
      · simp
    · simp
  cases hn with
  | noList => exact e
  | _ => simp [Finding.none] at *

end Moulin.Ident
