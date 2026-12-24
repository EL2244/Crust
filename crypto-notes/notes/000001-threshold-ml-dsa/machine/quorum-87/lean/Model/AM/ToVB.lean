import Model.AM.ToVA
/-! The ideal engine in two parts: resharings. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD.UB E2E.AB
open E2E.PE (mem_hon IsPass)
attribute [local irreducible] unifT tab Par.send Par.out Par.conv Par.emit
variable {R : Par} {v w : Om} {t u : RunSt} {i : Id} {H : Id → Sec}

theorem adv_join (e : blankT u = blankT t) (y : RunIn) : (adv R t y (R.step w u y).1).join = t.join ∨
    ∃ i J, y = .join i J ∧ t.join i = none ∧ (adv R t y (R.step w u y).1).join = upd t.join i (some J) := by
  cases y with
  | join i J =>
    cases x : (R.step w u (.join i J)).1 with
    | msg m =>
      refine .inr ⟨i, J, rfl, ?_, rfl⟩
      simp only [Par.step] at x
      split at x
      · rename_i c
        have := blank_some e i
        rw [Option.isNone_iff_eq_none.1 c.2.2] at this
        exact Option.not_isSome_iff_eq_none.1 (by rw [← this]; nofun)
      · cases x
    | _ => exact .inl rfl
  | reply i x =>
    generalize (R.step w u (.reply i x)).1 = o
    refine .inl ?_
    simp only [adv]
    split <;> (try split) <;> rfl
  | fin i => generalize (R.step w u (.fin i)).1 = o; cases o <;> exact .inl rfl
  | peek i J => exact .inl rfl
attribute [local irreducible] Par.step
theorem adv_blank (e : blankT u = blankT t) (y : RunIn) : blankT (R.step w u y).2 = blankT (adv R t y (R.step w u y).1) := by
  rw [hopAdv, blankT_adv, blankT_adv, e]
def KeyOn (t : RunSt) (ky : Id → Vec) : Prop := ∀ j J, t.join j = some J → ky j = J.key
theorem key_load {z : VS} (et : z.1.t = blankT t) (k : KeyOn t z.2.key) (y : RunIn) :
    KeyOn t (load z y).2.key ∧ ∀ R w u, blankT u = blankT t → KeyOn (adv R t y (R.step w u y).1) (load z y).2.key := by
  have s : ∀ j, (z.1.t.join j).isSome = (t.join j).isSome := fun j => by rw [et]; exact blank_some (blank_blank t) j
  have a : KeyOn t (load z y).2.key := fun j J e => by
    cases y <;> simp only [load, s] <;> (try split) <;> (try exact k j J e)
    rename_i c
    exact (upd_other _ _ fun x => c (by rw [← x, e]; rfl)).trans (k j J e)
  refine ⟨a, fun R w u e j J x => ?_⟩
  rcases adv_join (R := R) (w := w) e y with b | ⟨i, J', rfl, b, c⟩
  · exact a j J (b ▸ x)
  · rw [c] at x
    by_cases d : j = i
    · subst d; rw [upd_same] at x; cases x
      simp only [load, s, b, Option.isSome_none, Bool.false_eq_true, if_false, upd_same]
    · exact a j J (upd_other (g := t.join) _ d ▸ x)
theorem join_keep (e : blankT u = blankT t) (y : RunIn) {j : Id} (h : (t.join j).isSome) : (adv R t y (R.step w u y).1).join j = t.join j := by
  rcases adv_join (R := R) (w := w) e y with b | ⟨i, J, rfl, b, c⟩
  · rw [b]
  · rw [c, upd_other _ _ fun x => by rw [x, b] at h; cases h]

section
variable {F : Type} [Field F] {pt : Id → F} {f : Nat} {G L : List Id} (dG : Distinct pt G) (l : f + 1 ≤ G.length) (sub : G ⊆ L)
include dG l sub
theorem fit_wide {s : Id → F} {c : F} (a : Cons pt f L s) (b : Fit pt f G s c) : Fit pt f L s c :=
  let ⟨_, x⟩ := a.fit; Fit.unique dG l (x.subset sub) b ▸ x
theorem cons_first {o h : Id → F} {d c : F} (a : Cons pt f L h) (b : Fit pt f G (fun j => interp pt G o (pt j) + h j + d) c) :
    Cons pt f L fun j => interp pt G o (pt j) + h j := by
  obtain ⟨_, x⟩ := a.fit
  have y : Cons pt f G o := ((b.sub (x.subset sub)).sub (Fit.const pt f G d)).cons.congr fun j hj => by rw [interp_pt dG _ hj]; grind
  exact (Fit.add ⟨_, PP.cons_poly dG l y, fun _ _ => rfl, rfl⟩ x).cons
end
def ConsN (R : Par) (g : Id → Sec) : Prop :=
  (∀ n, n < 3968 → Cons ptP R.f' news' fun j => (g j).p n) ∧ ∀ n, n < 1792 → Cons ptQ R.f' news' fun j => (g j).q n
theorem stored_at (o : Sec) (d : Vec) (n : Nat) : (stored .reshare o d).sec.p n = (if n < 3968 then o.p n + d.p.getD n 0 else 0) ∧
    (stored .reshare o d).sec.q n = if n < 1792 then o.q n + d.q.getD n 0 else 0 := by
  simp only [stored, reduceCtorEq, if_false, Vec.sec, getD_tab, and_self]
section
variable (h : R.Ok) (k : R.kind = .reshare) {d : Vec} {κ : Sec}
include h k
theorem hon_news : R.hon R.N ⊆ news' := fun j hj => by have := (h.N_ok k).2.2.1 j (mem_hon.1 hj).1; simp [news', this]
theorem test_wide {g g' : Id → Sec} (c : ConsN R g) (e : ∀ j : Id, 128 ≤ j.val → g' j = g j)
    (x : FitS R.f' (R.hon R.N) (fun j => (stored .reshare (g j) d).sec) κ) : FitS R.f' news' (fun j => (stored .reshare (g' j) d).sec) κ := by
  have e : ∀ j ∈ news', g' j = g j := fun j hj => e j (by simpa [news'] using hj)
  refine ⟨fun n => (fit_wide ((PR.ptsP h k).N.filter _) (PR.hon_len h k).2.1 (hon_news h k) ?_ (x.1 n)).congr fun j hj => by
      simp only [e j hj], fun n => (fit_wide ((PR.ptsQ h k).N.filter _) (PR.hon_len h k).2.1 (hon_news h k) ?_ (x.2 n)).congr fun j hj => by
      simp only [e j hj]⟩ <;> simp only [stored_at] <;> split
  · exact let ⟨_, y⟩ := (c.1 n ‹_›).fit; (y.add (Fit.const _ _ _ _)).cons
  · exact (Fit.const _ _ _ _).cons
  · exact let ⟨_, y⟩ := (c.2 n ‹_›).fit; (y.add (Fit.const _ _ _ _)).cons
  · exact (Fit.const _ _ _ _).cons
theorem consN_first {o : Id → Sec} {y : Raw} (x : FitS R.f' (R.hon R.N)
    (fun j => (stored .reshare ((extS (R.hon R.N) o j).add (hidN R t y H j)) d).sec) κ) :
    ConsN R fun j => (extS (R.hon R.N) o j).add (hidN R t y H j) := by
  have l := (h.N_ok k).2.2.2.2
  have e : ∀ j ∈ news', hidN R t y H j = ((R.kappa t).at R.cNew j).add (zeroN R y j) := fun j hj =>
    if_neg (by have : 128 ≤ j.val := by simpa [news'] using hj
               omega)
  refine ⟨fun n c => cons_first (d := d.p.getD n 0) ((PR.ptsP h k).N.filter _) (PR.hon_len h k).2.1 (hon_news h k)
      (((PR.fit_ell (PR.ptsP h k).ne l ((R.kappa t).p n)).add (zero1_fit ptP l (fun r => (rawOf y r).p n) _)).cons.congr fun j hj => by
        simp only [e j hj, Sec.add, Sec.at, zeroN, if_pos c]) ((x.1 n).congr fun j _ => by simp only [stored_at, if_pos c]; rfl),
    fun n c => cons_first (d := d.q.getD n 0) ((PR.ptsQ h k).N.filter _) (PR.hon_len h k).2.1 (hon_news h k)
      (((PR.fit_ell (PR.ptsQ h k).ne l ((R.kappa t).q n)).add (zero1_fit ptQ l (fun r => (rawOf y r).q n) _)).cons.congr fun j hj => by
        simp only [e j hj, Sec.add, Sec.at, zeroN, if_pos c]) ((x.2 n).congr fun j _ => by simp only [stored_at, if_pos c]; rfl)⟩
end

/-- The hidden parts H are the secrets less the visible family. -/
structure Hides (R : Par) (t : RunSt) (O : Option (Id → Sec)) (z : VS) (H : Id → Sec) : Prop where
  md : z.1.md = some true
  jn : Joined R t
  fit : ∃ a, FitS R.f olds z.2.K a ∧ z.2.κ = a.vec.sec
  key : ∀ j ∈ R.hon R.S, z.2.K j = Par.keyAt t j
  old : ∀ j : Id, j.val < 128 → (z.2.K j).sub (z.1.A j) = H j
  cs : z.1.cs.isSome = O.isSome
  new : ∀ g, O = some g → ConsN R g ∧ ∀ j : Id, 128 ≤ j.val → z.2.O j = g j ∧ (g j).sub (z.1.A j) = H j
def MdZ (s : ZS) (z : VS) : Option (Option (Id → Sec)) → Prop
  | none => z.1.md = none ∧ s.O = none ∧ z.1.cs = none
  | some none => z.1.md = some false
  | some (some H) => Hides s.R s.t s.O z H
structure RelZ (s : ZS) (z : VS) : Prop where
  ok : s.R.Ok
  k : s.R.kind = .reshare
  hon : Hon s.R s.t
  eR : z.1.R = s.R
  ev : z.1.v = s.v
  et : z.1.t = blankT s.t
  key : KeyOn s.t z.2.key
  md : MdZ s z s.md
theorem Hides.kappa {O z} (x : Hides R t O z H) (h : R.Ok) : z.2.κ = R.kappa t := by
  obtain ⟨a, f, e⟩ := x.fit
  have s : R.hon R.S ⊆ olds := fun j hj => mem_olds.2 (h.S_old j (mem_hon.1 hj).1)
  rw [e, Par.kappa, sec_of_fit h ⟨fun n => ((f.1 n).subset s).congr fun j hj => by rw [x.key j hj],
    fun n => ((f.2 n).subset s).congr fun j hj => by rw [x.key j hj]⟩]

theorem RelZ.corruption {X : Explain} {s : ZS} {z : VS} (r : RelZ s z) (c : Corruptible s.R i) :
    (corruptionV X z i).1 = shows s.R i (corruptionZ s i).1 ∧ RelZ (corruptionZ s i).2 (corruptionV X z i).2 := by
  obtain ⟨R, v, t, md, O⟩ := s
  obtain ⟨⟨R', v', t', cz, mz, A, lead, Fz⟩, hr⟩ := z
  obtain ⟨ok, k, hon, e1, e2, e3, ky, f⟩ := r
  dsimp only at e1 e2 e3; subst R' v' t'
  dsimp only at ok k hon f c ky
  have fr : far R i = false := by simp [far, k]
  have sh : ∀ w lt, shown R w lt = w := fun _ _ => if_neg (by rw [k]; decide)
  have ky' : ∀ w, KeyOn (release R.C w t i) hr.key := fun w j J e => by
    simp only [release] at e; split at e
    · cases e
    · obtain ⟨J', a, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ky j J' a
  have jn : ∀ w, Joined R t → Joined (R.addC i) (release R.C w t i) := fun w a j hj => by
    have m := mem_hon_addC.1 hj
    simp only [release, if_neg m.2, Option.isSome_map]; exact a j m.1
  simp only [corruptionV, LR.corruption, LR.Moves, k, ne_eq, _root_.not_true, false_and, if_false, if_true, shows, fr, Bool.false_eq_true, sh, ite_self,
    tgt, true_and]
  obtain _ | _ | H := md
  · obtain ⟨rfl, f2, f3⟩ := f
    simp only [reduceCtorEq, false_and, not_false_eq_true, if_true, if_false, corruptionZ]
    exact ⟨trivial, c.2, k, hon_release hon, rfl, rfl, release_blank _, ky' _, rfl, f2, f3⟩
  · obtain rfl : mz = some false := f
    simp only [Option.some.injEq, Bool.false_eq_true, false_and, not_false_eq_true, if_true, if_false, corruptionZ]
    exact ⟨trivial, c.2, k, hon_release hon, rfl, rfl, release_blank _, ky' _, rfl⟩
  · obtain ⟨rfl, f2, f3, f4, f5, f6, f7⟩ := f
    dsimp only at f2 f3 f4 f5 f6 f7
    have k4 : ∀ w, ∀ j ∈ (R.addC i).hon R.S, hr.K j = Par.keyAt (release R.C w t i) j := fun w j hj => by
      rw [keyAt_release _ _ _ (mem_hon_addC.1 hj).2]; exact f4 j (mem_hon_addC.1 hj).1
    simp only [true_and, corruptionZ, f6]
    by_cases m : i.val < 128 ∨ O.isSome = true
    · have d : (if i.val < 128 then hr.K i else hr.O i).sub (A i) = H i := by
        split
        · exact f5 i ‹_›
        · obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 (m.resolve_left ‹_›)
          have := (f7 g e).2 i (by omega)
          rw [this.1, this.2]
      have mv : ∀ {a : Sec} {j}, a.sub (A j) = H j → a.sub ((A j).add (((overR (H i) R i).at (AD.side R j) j).sub
          ((overR (H i) R i).at (AD.side (R.addC i) j) j))) = corruptionH H R i j := fun e => by
        rw [corruptionH, ← e]
        refine secx (fun n => ?_) fun n => ?_ <;> simp only [Sec.add, Sec.sub] <;> grind
      simp only [m, _root_.not_true, if_true, if_false, d]
      exact ⟨trivial, c.2, k, hon_release hon, rfl, rfl, release_blank _, ky' _, rfl, jn _ f2, f3, k4 _, fun j hj => mv (f5 j hj), f6,
        fun g e => ⟨(f7 g e).1, fun j hj => ⟨((f7 g e).2 j hj).1, mv ((f7 g e).2 j hj).2⟩⟩⟩
    · simp only [m, not_false_eq_true, if_true, if_false]
      exact ⟨trivial, c.2, k, hon_release hon, rfl, rfl, release_blank _, ky' _, rfl, jn _ f2, f3, k4 _, f5, f6, f7⟩

end E2E.AD
