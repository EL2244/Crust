import Seed.Proof.PhaseIdeal
/-! # The real run on the image of the draws follows the simulator's run -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
variable {j : F} {x : Inbox F w.τ} {m : Member F w.τ} {zs : List w.Call}

theorem secret_other (real : Bool) {c : w.Call} (hc : ∀ j y, c ≠ .round j y) : (step z σ real c).secret = σ.secret := by
  cases c <;> simp only [step] <;> (try split_ifs) <;> first | rfl | exact absurd rfl (hc _ _)
theorem Rel.quorum {δ b} (h : Rel δ b σ σ') {n g} (a : Quorum σ n g) : Quorum σ' n g := by
  simpa only [Quorum, Sig, h.exposed, h.log] using a

theorem rel_init (δ : w.Shift) (b) : Rel δ b w.init w.init := by
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
  iterate 4 rfl
  exact (lift_bare (m := { out := w.first }) rfl rfl).symm

variable (z ys m xs) in
def whole : w.Shift := (dataOf z (after true z ys) m).finish (after false z xs).exposed (after false z xs).shift
variable (z ys m xs) in
def image : w.Draws := bake z (whole z xs ys m) (family (after true z ys) m 0)

/-- All that the proof fixes on a path xs on which the simulator moves. -/
structure Scene (z z' : w.Draws) (xs ys zs : List w.Call) (j : F) (x : Inbox F w.τ) (y : w.Data) (δs : w.Shift) : Prop
    where
  path : xs = zs ++ .round j x :: ys
  goes : Goes z ys j x y.m
  data : y = dataOf z (after true z ys) y.m
  fixed : Fixed z (after true z ys) y δs
  moved : Moved y (after false z (.round j x :: ys))
  last : Moved y (after false z xs)
  agree : Data.Agree (after false z xs).exposed (after false z xs).shift δs
  raw : raw z' = tables z δs
theorem scene (hw : w.Ok N B η) (hc : Clean z xs) (hp : xs = zs ++ .round j x :: ys) (hg : Goes z ys j x m) :
    Scene z (image z xs ys m) xs ys zs j x (dataOf z (after true z ys) m) (whole z xs ys m) := by
  have hi : Inv z (after true z ys) := inv_after hw
  have hs := settled hw hg.trigger (hc _ _ _ (hp ▸ List.suffix_append _ _) hg.trigger) hg.small
  have m0 := moved_move hw hi hs
  have m1 : Moved (dataOf z (after true z ys) m) (after false z (.round j x :: ys)) := by
    rw [after_cons, step, hg.before]
    exact m0.record j x
  have m2 : Moved (dataOf z (after true z ys) m) (after false z xs) := hp ▸ (m1.after hw (data_ok hw hi hs) zs).1
  exact ⟨hp, hg, rfl, fixed_of hw hi hs m2, m1, m2,
    (Data.keeps_finish (data_ok hw hi hs) m2.sub m2.small m2.keeps m2.tails).2.1, rfl⟩

variable {z' : w.Draws} {y : w.Data} {δs : w.Shift} (hw : w.Ok N B η) (h : Scene z z' xs ys zs j x y δs)
include hw h
theorem Scene.tables {t} : tables z' (after true z' t).shift = tables z δs :=
  (tables_zero (inv_after hw).shift.1).trans h.raw

theorem Scene.out_pre {t i u} (ht : .round i u :: t <:+ ys)
    (hr : Rel δs δs.moved (after true z t) (after true z' t)) :
    before z (after true z t) true i u = after true z t ∧ (∀ n o, out z (after true z t) i u = some (n, o) → ¬ n.went) ∧
    out z' (after true z' t) i u = (out z (after true z t) i u).map (liftOut (amtA δs i ((after true z t).mem i))
      (amtB δs δs.moved i ((after true z t).mem i))) := by
  have s1 := secret_none h.goes.secret ht
  have s0 := secret_none h.goes.secret ((List.suffix_cons _ _).trans ht)
  have hi : Inv z (after true z t) := inv_after hw
  rcases before_cases (z := z) (σ := after true z t) i u with ⟨a, b⟩ | ⟨n, o, s, -, -, a⟩
  · refine ⟨a, fun n o e c => b n o e c s0, hr.out (fun _ => ?_) fun n _ _ e c => absurd s0 (b n _ e c)⟩
    rw [h.tables hw, tables_zero hi.shift.1, env_zero (z := z) hi.shift.2]
    exact quiet_pre hw h.fixed hi (le_after true ((List.suffix_cons _ _).trans ht)) s0 _
  · rw [after_cons, step, secret_record, a] at s1
    cases s1
theorem Scene.pre {t} (ht : t <:+ ys) : Rel δs δs.moved (after true z t) (after true z'
    t) ∧
    (after true z' t).secret = none := by
  induction t with
  | nil => exact ⟨rel_init _ _, rfl⟩
  | cons c t ih =>
    obtain ⟨hr, hs⟩ := ih ((List.suffix_cons _ _).trans ht)
    by_cases hc : ∀ j y, c ≠ .round j y
    · exact ⟨Rel.step true (fun _ => δs.moved) hr (inv_after hw).shift.2
        (fun _ => by rwa [clean_none (inv_after hw).shift.2]) hc, (secret_other true hc).trans hs⟩
    push Not at hc
    obtain ⟨i, u, rfl⟩ := hc
    obtain ⟨a, b, c⟩ := h.out_pre hw ht hr
    have : before z' (after true z' t) true i u = after true z' t := by
      rcases before_cases (z := z') (σ := after true z' t) i u with ⟨a, -⟩ | ⟨n, o, s, e, e', -⟩
      · exact a
      · obtain ⟨⟨n', o'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 (c ▸ e)
        cases e2
        exact absurd e' (b n' o' e1)
    rw [after_cons, after_cons, step, step, a, this]
    exact ⟨hr.record c ((inv_after hw).good i).bare, (secret_record i u).trans hs⟩
theorem Scene.reply_pre {c t} (ht : c :: t <:+ ys) : rep true z' t c = rep false z t c := by
  have ht' := (List.suffix_cons _ _).trans ht
  rw [rep_none false (secret_none h.goes.secret ht)]
  obtain ⟨hr, hs⟩ := h.pre hw ht'
  have hi : Inv z (after true z t) := inv_after hw
  by_cases hc : ∀ j y, c ≠ .round j y
  · refine reply_agree (δ := { δs with poly := 0 }) (C := y.C) true hr (hs.trans (secret_none h.goes.secret ht').symm)
      (h.fixed.exposed ▸ (le_after true ht').exposed) ⟨rfl, fun κ i x a => ?_⟩
      ((tables_zero hi.shift.1).trans (tables_zero rfl).symm)
      (h.tables hw) (congrArg Tables.weigh h.raw) (fun i _ a => ?_) (h.fixed.keys hw :) hc
    · rcases a with a | a
      · exact congrFun (h.fixed.keeps.off κ i (by simp [a])) x
      · exact h.fixed.keeps.van κ i x a
    · have := (quorum_one hw h.fixed.inv h.fixed.settled.quorum (h.fixed.inv.log _ _ _ ((le_after true ht').log a)).2
        (by rw [h.fixed.keeps.m])).2
      cases this
  · push Not at hc
    obtain ⟨i, u, rfl⟩ := hc
    obtain ⟨a, -, c⟩ := h.out_pre hw ht hr
    obtain ⟨s, e⟩ := before_real (z := z') (σ := after true z' t) i u
    simp only [rep, reply, a, e]
    rw [show out z' { after true z' t with secret := s } i u = _ from c, Option.map_map]
    rfl

theorem Scene.static : Quorum (after true z' ys) (nameOf w.plan y.m) (some (countedOf w.plan y.m, w.squaresOf (y.W
    0))) ∧
    ∀ i ∈ y.M \ y.C, valuesC z' (countedOf w.plan y.m) i = y.W i + δs.moved i := by
  have hr := (h.pre hw List.suffix_rfl).1
  refine ⟨hr.quorum (h.fixed.family ▸ h.fixed.settled.quorum), fun i hi => ?_⟩
  obtain ⟨o1, o2⟩ := h.fixed.settled.holders i (h.fixed.exposed ▸ hi)
  have g := (inv_after (z := z') (xs := ys) hw).good i
  rw [hr.mem] at g
  refine (o2 ▸ (g.values _ ?_).1).symm
  have e : runOf w.plan ((after true z ys).mem i) = runOf w.plan δs.m := h.fixed.keeps.m ▸ congrArg Prod.fst o2
  simp only [up, lift, amtB, if_pos e, o1, h.fixed.family, Option.map_some, Option.mem_def]
/-- A round after the move. -/
theorem Scene.out_post {t} (ht : ys <:+ t) {σ : w.State} (hm : Moved y σ)
    (hr : Rel δs (δs.moved - σ.shift.moved) σ (after true z' t)) (i u) :
    out z' (after true z' t) i u = (out z σ i u).map (liftOut (amtA δs i (σ.mem i))
      (amtB δs (δs.moved - σ.shift.moved) i (σ.mem i))) := by
  have hi : Inv z' (after true z' t) := inv_after hw
  refine hr.out (fun c => ?_) fun _ _ _ _ _ l => by
    obtain ⟨T, -, -, -, sh⟩ := hm.tails
    unfold amtB
    split_ifs
    · exact sub_eq_zero.2 (((h.fixed.shows i).1 l).trans ((sh i).1 l).symm)
    · rfl
  rw [h.tables hw, env_zero (z := z') hi.shift.2]
  exact quiet_post hw h.fixed hi hr ((h.static hw).1.mono (le_after true ht)) (h.static hw).2 hm.sub hm.keeps.m c
      hm.tails
end Seed.Phase.Game
