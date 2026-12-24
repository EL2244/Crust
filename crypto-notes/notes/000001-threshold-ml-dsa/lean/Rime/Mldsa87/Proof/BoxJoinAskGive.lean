import Rime.Mldsa87.Proof.BoxJoinAskRel
import Rime.Mldsa87.Proof.BoxJoinAskUnfold
import Rime.Mldsa87.Proof.BoxJoinFacts
import Rime.Mldsa87.Proof.BoxJoinSum
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
  {g : (z : Sp W) → SV W Cn z} {s : Front ρ W (Wait ρ W)} {k : Relay ρ W} {t : Ideal.State ρ W.qC} {n tk : Fin W.qC} {mu : Dig}
  {i i₀ : Fin ρ.n} {a : Slot ρ W}
attribute [local irreducible] pickOf
variable (O g s a) in
def oneAt (c : At W) : Open ρ := fun j =>
  one O s a j (digitsAt g c j) (pickOf g (ptsAt g s.k.A a.total c (digitsAt g c) j)) (coinsAt g c j)
theorem test_digits {c : At W} {u} (h : testAt g c = some u) : u = digitsAt g c := by
  unfold testAt at h; split_ifs at h; exact (Option.some.inj h).symm
theorem oneAt_fst (c : At W) (j : Fin ρ.K) {i} (hi : i ∈ honest a.S) : (oneAt O g s a c j).1 i =
    ((pickOf g (ptsAt g s.k.A a.total c (digitsAt g c) j)).isSome && Ideal.heads ρ (coinsAt g c j i)) := by
  unfold oneAt one
  rcases pickOf g (ptsAt g s.k.A a.total c (digitsAt g c) j) with _ | y <;> simp [hi]
variable (h : Rel C' O g s (k, t)) (hm : s.book.may n tk mu = some (i, a))
include h hm
theorem plan_eq {q} (e : s.x.plan (tk, mu) = some q) : q = oneAt O g s a (tk, mu) := by
  obtain ⟨a', u, e', -, x, y⟩ := h.plans _ q e
  obtain ⟨-, hs, hi, hn, -⟩ := Book.may_iff.1 hm
  cases hs.symm.trans e'
  cases test_digits x
  refine funext fun j => Prod.ext (y j).1 ((y j).2 fun r => ?_)
  obtain ⟨m, hm', f, z, -⟩ := r i (h.ok.may_seat hm).2.1
  cases hi.symm.trans hm'
  rw [h.ok.said_none hn] at z; cases z
variable (full : (a.full s.x.img tk).isSome) (x : Fin ρ.K → Bytes)
include full
theorem said_flags {j m f} (e : a.mates j = some m) (y : (s.book.give n a (.inl (tk, mu))
    (fun l => (oneAt O g s a (tk, mu) l).1 i) x).said m = some (.inl (tk, mu), f)) : f = fun l => (oneAt O g s a (tk, mu) l).1 j := by
  have hs := (Book.may_iff.1 hm).2.1
  have seat {j' m} (p : a.mates j = some m) (p' : a.mates j' = some m) : j = j' :=
    (Prod.mk.inj (Option.some.inj ((h.ok.mate tk a j m hs p).symm.trans (h.ok.mate tk a j' m hs p')))).1
  change update s.book.said n _ m = _ at y
  by_cases c : m = n
  · subst c
    rw [update_self] at y
    rw [← (Prod.mk.inj (Option.some.inj y)).2, seat e (Book.may_iff.1 hm).2.2.1]
  · rw [update_of_ne c] at y
    obtain ⟨q, p, j', p', rfl⟩ := h.said m _ f y a hs full
    rw [plan_eq h hm p, seat e p']
theorem mark_eq (f : Fin ρ.K → Bool) (q) (tk' : Fin W.qC) (j : Fin ρ.n) :
    markOf t tk i (some mu) tk' j = usedOf (anew s (s.book.give n a (.inl (tk, mu)) f x) q) tk' j := by
  rw [usedOf_step (b := s.book.give n a (.inl (tk, mu)) f x) h.ok hm q rfl rfl (some f) rfl, markOf, ← show t.used tk' j = _ from h.used tk' j]
  by_cases c : tk' = tk
  · subst c
    by_cases c : j = i
    · subst c; simp [full]
    · simp [c]
  · simp [c]
theorem released_iff (j : Fin ρ.K) : (s.book.give n a (.inl (tk, mu)) (fun l => (oneAt O g s a (tk, mu) l).1 i) x).Released a
    (.inl (tk, mu)) j ↔ outOf t (dataOf C' s k.shares tk a i₀) tk mu i
      (fun l => pickOf g (ptsAt g s.k.A a.total (tk, mu) (digitsAt g (tk, mu)) l)) (coinsAt g (tk, mu)) j := by
  have hs := (Book.may_iff.1 hm).2.1
  have us (l) := (mark_eq h hm full x (fun l => (oneAt O g s a (tk, mu) l).1 i) s.x.plan tk l ▸
    usedOf_iff (s := anew s (s.book.give n a (.inl (tk, mu)) (fun l => (oneAt O g s a (tk, mu) l).1 i) x) s.x.plan) (mu := mu)
      (h.ok.give hm _ x) hs full l)
  refine ⟨fun r => ?_, fun ⟨p, ⟨_, b⟩, m⟩ l hl => ?_⟩
  · have fl (l) (hl : l ∈ honest a.S) : (oneAt O g s a (tk, mu) j).1 l := by
      obtain ⟨m, e, f, y, z⟩ := r l hl
      rw [said_flags h hm full x e y] at z; exact z
    have one := fl i (h.ok.may_seat hm).2.1
    rw [oneAt_fst _ _ (h.ok.may_seat hm).2.1, Bool.and_eq_true] at one
    refine ⟨one.1, ⟨full, fun l hl => ?_⟩, fun l hl => (us l).2 ?_⟩
    · have := fl l hl
      rw [oneAt_fst _ _ hl, Bool.and_eq_true] at this; exact this.2
    · obtain ⟨m, e, f, y, -⟩ := r l hl; exact ⟨m, f, e, y⟩
  · obtain ⟨m, f, e, y⟩ := (us l).1 (m l hl)
    refine ⟨m, e, f, y, ?_⟩
    rw [said_flags h hm full x e y]
    show (oneAt O g s a (tk, mu) j).1 l = true
    rw [oneAt_fst _ _ hl, Bool.and_eq_true]; exact ⟨p, b l hl⟩
theorem Rel.give (test : testAt g (tk, mu) = some (digitsAt g (tk, mu))) (z z') :
    let p := fun l => pickOf g (ptsAt g s.k.A a.total (tk, mu) (digitsAt g (tk, mu)) l)
    Rel C' O g (showsMk s n tk mu i a x (oneAt O g s a (tk, mu)) z).2
      ({ k with book := k.book.note n (.inl (tk, mu)) fun l => (p l).isSome && Ideal.heads ρ (coinsAt g (tk, mu) l i) },
        (peekMk t (dataOf C' s k.shares tk a i₀) tk mu i x p (coinsAt g (tk, mu)) z').2) := by
  intro p
  have hs := (Book.may_iff.1 hm).2.1
  refine h.after hm rfl rfl rfl rfl (h.ok.give hm _ x) ?_ (mark_eq h hm full x _ _) ?_ (fun c y e => ?_) fun m c f e a' y w => ?_
  · rw [show k.book = _ from h.book, ← funext fun l => oneAt_fst (O := O) (s := s) (tk, mu) l (h.ok.may_seat hm).2.1]; rfl
  · rw [show t.given = _ from h.given]
    exact congrArg (fun l => List.map x l ++ s.book.given) (List.filter_congr fun j _ =>
      decide_eq_decide.2 (released_iff h hm full x j).symm)
  · by_cases c' : c = (tk, mu)
    · subst c'
      rw [update_self] at e
      rw [← Option.some.inj e]
      exact ⟨a, _, hs, full, test, fun j => ⟨rfl, fun r => if_neg r⟩⟩
    · rw [update_of_ne c'] at e
      exact (h.plans c y e).after (b := s.book.give n a (.inl (tk, mu)) _ x) h.ok hm _ rfl rfl
  · by_cases c' : c = (tk, mu)
    · subst c'
      cases hs.symm.trans y
      obtain ⟨a', j, y', e'⟩ := (h.ok.give hm _ x).onto m tk mu f e
      cases hs.symm.trans y'
      exact ⟨_, update_self .., j, e', said_flags h hm full x e' e⟩
    · change update s.book.said n _ m = _ at e
      rw [update_of_ne fun v => by
        subst v; rw [update_self] at e; exact c' (Sum.inl.inj (Prod.mk.inj (Option.some.inj e)).1).symm] at e
      rw [update_of_ne c']; exact h.said m c f e a' y w
theorem sums_law (hf : Facts C' O) {S} (ht : s.book.toks tk = some (i₀, S)) (j : Fin ρ.K) :
    (if (s.book.give n a (.inl (tk, mu)) (fun l => (oneAt O g s a (tk, mu) l).1 i) x).Released a (.inl (tk, mu)) j
      then (oneAt O g s a (tk, mu) j).2 else pure none) =
    (zLaw O t (dataOf C' s k.shares tk a i₀) tk mu i (digitsAt g (tk, mu))
      (fun l => pickOf g (ptsAt g s.k.A a.total (tk, mu) (digitsAt g (tk, mu)) l)) (coinsAt g (tk, mu)) j).map
      (Option.map (· + a.mixed s.x.img (digitsAt g (tk, mu) j))) := by
  have hs := (Book.may_iff.1 hm).2.1
  have r := released_iff (i₀ := i₀) h hm full x j
  unfold zLaw
  split_ifs with c
  · have o := r.1 c
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 o.1
    obtain ⟨l, e, hl, hi⟩ := h.ok.slot tk a hs
    cases ht.symm.trans e
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 full
    obtain ⟨hd, all⟩ := Option.filter_eq_some_iff.1 hd
    replace all : ∀ j ∈ honest a.S, (a.mates j).isSome := by simpa using all
    obtain ⟨R, hR⟩ : ∃ R, s.x.img tk = .lead R d := by
      cases e : s.x.img tk <;> rw [e] at hd <;> cases hd
      exact ⟨_, rfl⟩
    have law := sum_law C' O hf.V hf.D hf.Dq hf.t hf.C hf.w s k.shares h.shares a tk i₀ hl.1 hi R d hR (fun l' h' ne => by
        obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 (all l' h')
        obtain ⟨R', w, e'⟩ := h.kinds m l' a.S (h.ok.mate tk a l' m hs e) fun v => ne (v.unique hl)
        exact ⟨m, R', w, e, e'⟩)
      (fun l' h' => h.full (by have := (h.ok.tok tk _ ht).1; omega) l' (mem_sdiff.1 h').2) all j (digitsAt g (tk, mu) j) y.c
    simp only [oneAt, one, hy, Option.elim_some, Option.filter_some, decide_eq_true o, if_true]
    rw [if_pos (show ∀ l ∈ honest a.S, Ideal.heads ρ (coinsAt g (tk, mu) j l) from o.2.1.2), law, PMF.map_comp, PMF.map_comp]; rfl
  · rw [Option.filter_eq_none_iff.2 fun _ _ => by simpa using fun o => c (r.2 o)]
    exact (PMF.pure_map (Option.map (· + a.mixed s.x.img (digitsAt g (tk, mu) j))) none).symm
end Rime.Mldsa87.Box.Join
