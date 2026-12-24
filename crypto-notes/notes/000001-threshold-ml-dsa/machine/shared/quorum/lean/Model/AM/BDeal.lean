import Model.AM.BPass
import Model.PP.Shift
set_option linter.unusedSectionVars false
namespace E2E.AD.FB
open Lean.Grind MM Fields Classical
open MM.Packed (corrSet dealPoly dealPoly_at dealPoly_isPoly lsum_split_at corrSet_sub)

theorem cons_add {F : Type} [Field F] {pt : Id → F} {d : Nat} {H : List Id} {s s' : Id → F} (c : Cons pt d H s')
    (e : ∃ g, IsPoly (d + 1) g ∧ ∀ j ∈ H, s j = s' j + g (pt j)) : Cons pt d H s :=
  let ⟨g, g1, g2⟩ := e; let ⟨u, u1, u2⟩ := c
  ⟨fun x => u x + g x, u1.add g1, fun j hj => by rw [g2 j hj, u2 j hj]⟩
theorem tab_at {α : Type} {n : Nat} {f g : Nat → α} (e : tab n f = tab n g) {i : Nat} (hi : i < n) : f i = g i :=
  List.map_inj_left.1 e i (List.mem_range.2 hi)
theorem flat_inj {α β γ : Type} (l : List α) (L : α → List β) (f g : α → β → γ)
    (e : (l.flatMap fun j => (L j).map (f j)) = l.flatMap fun j => (L j).map (g j)) : ∀ j ∈ l, ∀ x ∈ L j, f j x = g j x := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    simp only [List.flatMap_cons] at e
    have := List.append_inj e (by simp)
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact List.map_inj_left.1 this.1
    · exact ih this.2 j hj
theorem flat_len {α β γ : Type} (l : List α) (L : α → List β) (f g : α → β → γ) :
    (l.flatMap fun j => (L j).map (f j)).length = (l.flatMap fun j => (L j).map (g j)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih]

section Mix
variable {F : Type} [Field F] {C : Id → Bool}
theorem mix_link {l l' : Id → Bool} {u u' : Id → Alt} {d j : Id} (ne : d ≠ j) (hd : C d = false) (hj : C j = false) (a : l j = true) (b : l' d = true)
    (t : Ix → F) (kn kn' : Lab → Id → Id → Nat → F) (x : Lab) (n : Nat) : mix C l' u' j t kn' x d j n = mix C l u d t kn x d j n := by
  simp [mix, ne, hd, hj, a, b]
theorem mix_cor {l : Id → Bool} {u : Id → Alt} {d j : Id} (hd : C d = true) (hj : C j = false) (t t' : Ix → F) (kn : Lab → Id → Id → Nat → F)
    (x : Lab) (n : Nat) : mix C l u j t kn x d j n = mix C l u j t' kn x d j n := by
  have ne : d ≠ j := fun e => by rw [e, hj] at hd; cases hd
  simp [mix, ne, hd]
end Mix

structure Ends {F : Type} (C : Id → Bool) (S H : List Id) (st st' : Id → Lab → Id → Id → Nat → F) : Prop where
  hon : ∀ d ∈ S, C d = false → ∀ j ∈ H, d ≠ j → ∀ l n, st j l d j n = st d l d j n ∧ st' j l d j n = st' d l d j n
  cor : ∀ d ∈ S, C d = true → ∀ j ∈ H, ∀ l n, st j l d j n = st' j l d j n

theorem share_diff {p : Nat} [FermatPrime p] {R : Par} (h : R.Ok) (hp : 256 < p) (kept : Bool) {H : List Id}
    (hH : ∀ j ∈ H, j ∈ R.recv kept ∧ R.C j = false) {st st' : Id → Lab → Id → Id → Nat → Zp p} (E : Ends R.C R.D H st st')
    {cnt : Nat} (hP : ∀ d ∈ R.D, R.C d = false → ∀ j, R.piece placePt (st d) kept cnt d j = R.piece placePt (st' d) kept cnt d j)
    {n : Nat} (hn : n < cnt) (del : Id → Id → List (Zp p)) : ∃ g, IsPoly (R.deg kept + 1) g ∧
      ∀ j ∈ H, R.share placePt (st j) kept (del j) j n = R.share placePt (st' j) kept (del j) j n + g (placePt j) := by
  have hw : 0 < R.wd := by have := PE.D_len h; unfold Par.wd; omega
  have hι := div_lt_ndeal hw hn
  refine ⟨fun x => lsum R.D fun d => if R.C d = true then 0 else (placePt d : Zp p) ^ (n % R.wd) *
    (R.dpoly placePt (st d) kept (n / R.wd) d x - R.dpoly placePt (st' d) kept (n / R.wd) d x), IsPoly.lsum fun d hd => ?_, fun j hj => ?_⟩
  · obtain ⟨_, s2, s3, _⟩ := PE.seeded_facts h kept hd
    by_cases c : R.C d = true
    · simp only [c, if_true]; exact IsPoly.zero _
    · simp only [c]
      exact ((s3 ▸ interp_isPoly s2 _ : IsPoly (R.deg kept + 1) _).sub (s3 ▸ interp_isPoly s2 _)).smul _
  · unfold Par.share
    rw [← lsum_add]
    refine lsum_congr fun d hd => ?_
    obtain ⟨s1, s2, _, _⟩ := PE.seeded_facts h kept hd
    by_cases c : R.C d = true
    · have ne : j ≠ d := fun e => by rw [← e, (hH j hj).2] at c; cases c
      simp only [c, if_true, ne, if_false, E.cor d hd c j hj]; grind
    · have c' : R.C d = false := by simpa using c
      simp only [c]
      by_cases e : j = d
      · subst e; simp only [if_true]; grind
      · have en := E.hon d hd c' j hj (Ne.symm e)
        by_cases s : j ∈ R.seeded kept d
        · have dist : Distinct (placePt : Id → Zp p) (R.seeded kept d) := placePt_distinct hp s2 ((PE.recv_facts h kept).2.2.imp
            (fun y j hj => y j (s1 hj)) fun y j hj => y j (s1 hj))
          simp only [e, s, if_true, if_false, Par.dpoly, interp_pt dist _ s, (en _ _).1, (en _ _).2]; grind
        · have sd : R.Sends kept d j := ⟨hd, (hH j hj).1, e, s⟩
          have q := hP d hd c' j
          unfold Par.piece at q
          rw [if_pos sd, if_pos sd] at q
          have q := tab_at q hι
          simp only [e, s, if_false, (en _ _).1, (en _ _).2]; grind

theorem pshare_diff {F : Type} [Field F] {pt : Id → F} {C : Id → Bool} {S G H : List Id} {dg wd cnt : Nat} (hS : S.Nodup)
    (hG : Distinct pt G) (ho : ∀ ι, Packed.Open G (openSet G dg ι) dg) (hw : 0 < wd) (hH : ∀ j ∈ H, j ∈ S ∧ j ∈ G ∧ C j = false)
    {st st' : Id → Lab → Id → Id → Nat → F} (E : Ends C S H st st') (l : Lab)
    (hP : ∀ d ∈ S, C d = false → corrs pt G dg wd cnt (st d l) d = corrs pt G dg wd cnt (st' d l) d)
    {n : Nat} (hn : n < cnt) (got : Id → List F) : ∃ g, IsPoly (dg + 1) g ∧
      ∀ j ∈ H, pshare pt S G dg wd cnt (st j l) (got j) j n = pshare pt S G dg wd cnt (st' j l) (got j) j n + g (pt j) := by
  have hι := Index.div_lt_cdiv hw hn
  refine ⟨fun x => lsum S fun d => if C d = true then 0 else pt d ^ (n % wd) *
    (dealPoly pt G (openSet G dg (n / wd)) d (fun b => st d l d b (n / wd)) x -
      dealPoly pt G (openSet G dg (n / wd)) d (fun b => st' d l d b (n / wd)) x), IsPoly.lsum fun d _ => ?_, fun j hj => ?_⟩
  · by_cases c : C d = true
    · simp only [c, if_true]; exact IsPoly.zero _
    · simp only [c]
      exact ((dealPoly_isPoly (ho _) d _).sub (dealPoly_isPoly (ho _) d _)).smul _
  · obtain ⟨jS, jG, jC⟩ := hH j hj
    have key : lsum (S.filter (· ≠ j)) (fun a => pt a ^ (n % wd) * st j l a j (n / wd)) =
        lsum (S.filter (· ≠ j)) (fun a => pt a ^ (n % wd) * st' j l a j (n / wd)) +
        lsum (S.filter (· ≠ j)) fun d => if C d = true then 0 else pt d ^ (n % wd) *
          (dealPoly pt G (openSet G dg (n / wd)) d (fun b => st d l d b (n / wd)) (pt j) -
            dealPoly pt G (openSet G dg (n / wd)) d (fun b => st' d l d b (n / wd)) (pt j)) := by
      rw [← lsum_add]
      refine lsum_congr fun d hd => ?_
      have dS := (List.mem_filter.1 hd).1
      have ne : d ≠ j := by simpa using (List.mem_filter.1 hd).2
      by_cases c : C d = true
      · simp only [c, if_true, E.cor d dS c j hj]; grind
      · have c' : C d = false := by simpa using c
        have en := E.hon d dS c' j hj ne l (n / wd)
        have a := dealPoly_at (B := openSet G dg (n / wd)) hG (fun a b => st d l a b (n / wd)) jG ne
        have b := dealPoly_at (B := openSet G dg (n / wd)) hG (fun a b => st' d l a b (n / wd)) jG ne
        simp only [c, en.1, en.2]
        by_cases m : j ∈ corrSet G (openSet G dg (n / wd)) d
        · have q := flat_inj _ _ _ _ (hP d dS c') j jG (n / wd)
            (List.mem_filter.2 ⟨List.mem_range.2 hι, decide_eq_true m⟩)
          rw [if_pos m] at a b
          rw [a, b, q]; grind
        · rw [if_neg m] at a b
          rw [a, b]; grind
    unfold pshare Packed.share
    simp only []
    rw [key, lsum_split_at hS jS (fun d => if C d = true then 0 else _)]
    simp only [jC, Bool.false_eq_true, if_false]
    grind

end E2E.AD.FB
