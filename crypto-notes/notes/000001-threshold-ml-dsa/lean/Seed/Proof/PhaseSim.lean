import Seed.Proof.PhaseFollow
/-! # The simulation -/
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

variable {z' : w.Draws} {y : w.Data} {δs : w.Shift} (hw : w.Ok N B η) (h : Scene z z' xs ys zs j x y δs)
include hw h
theorem Scene.counted {t} (ht : ys <:+ t) {σ : w.State} {b} (hr : Rel δs b σ (after true z' t)) (i : F)
    (e : runOf w.plan (σ.mem i) = runOf w.plan δs.m) (hv : (σ.mem i).values.isSome) :
    countedOf w.plan (σ.mem i) = countedOf w.plan y.m := by
  have hi : Inv z' (after true z' t) := inv_after hw
  have g := hi.good i
  rw [hr.mem] at g
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hv
  exact AllGood.unique hw hi (g.values _ (congrArg (Option.map _) ha)).2.1
    (((h.static hw).1.mono (le_after true ht)).said hw hi).2.1 ((name_eq e).trans (congrArg _ h.fixed.keeps.m))
theorem Scene.rel_move : Rel δs (δs.moved - (move z (after true z ys) y.m).shift.moved) (move z (after true z ys) y.m)
    (after true z' ys) := by
  have hr := (h.pre hw List.suffix_rfl).1
  have := hr.push (δ := ⟨y.m, 0, y.ω, y.W, 0, some y.τ⟩) (congrArg _ h.fixed.keeps.m.symm)
    (h.counted hw List.suffix_rfl hr) (y.M \ y.C) y.d
  have e : move z (after true z ys) y.m = { push (after true z ys) ⟨y.m, 0, y.ω, y.W, 0, some y.τ⟩ (y.M \ y.C) y.d with
      secret := some (some y.t) } := by
    conv_rhs => rw [h.data]
    rfl
  rw [e]
  exact ⟨this.1, this.2, this.3, this.4, by simpa only [push, zero_add] using this.5⟩
theorem Scene.rel_clean {t} (ht : ys <:+ t) {σ : w.State} (hm : Moved y σ)
    (hr : Rel δs (δs.moved - σ.shift.moved) σ (after true z' t)) (i : F) :
    Rel δs (δs.moved - (clean σ i).shift.moved) (clean σ i) (after true z' t) := by
  unfold clean
  split
  · exact hr
  · dsimp only [push_shift, Data.pushed]
    rw [← sub_sub]
    exact hr.push (by exact congrArg _ (hm.keeps.m.trans h.fixed.keeps.m.symm))
      (fun l e v => (h.counted hw ht hr l e v).trans (by exact congrArg _ hm.keeps.m.symm)) _ _
/-- The real run on the image goes on at the same round, with the target as its true values. -/
theorem Scene.real_goes : ∃ a b o, out z' (after true z' ys) j x = some (lift a b y.m, o) ∧
    family (after true z' ys) (lift a b y.m) = y.W + δs.moved ∧
    before z' (after true z' ys) true j x = { after true z' ys with secret := some (some y.t) } := by
  obtain ⟨hr, hs⟩ := h.pre hw List.suffix_rfl
  obtain ⟨o, e⟩ := h.goes.out
  have e1 : (out z' (after true z' ys) j x).map (·.1) = some (lift (amtA δs j ((after true z ys).mem j))
      (amtB δs δs.moved j ((after true z ys).mem j)) y.m) := by
    rw [hr.out_fst (z := z) fun _ => ?_, e]
    · rfl
    rw [h.tables hw, tables_zero h.fixed.inv.shift.1, env_zero (z := z) h.fixed.inv.shift.2]
    exact quiet_pre hw h.fixed h.fixed.inv (.refl _) h.goes.secret _
  obtain ⟨⟨n, o'⟩, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  have lo : Low f (y.W + δs.moved) :=
    h.fixed.ok.low.add h.fixed.keeps.low
  have th : ∀ a b, Through (after true z' ys) (lift a b y.m) (y.W + δs.moved) :=
    fun a b => ⟨lo, fun i v hv c => by
      rw [hr.mem] at hv c
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
      rw [h.fixed.settled.through.2 i u hu c, amtB, if_pos (h.fixed.keeps.m ▸ congrArg Prod.fst c), h.fixed.family]
      rfl⟩
  have fam : ∀ a b, family (after true z' ys) (lift a b y.m) = y.W + δs.moved :=
    fun a b => by
      refine (th a b).family_eq (J := y.M \ (after true z ys).exposed) (sdiff_subset.trans sdiff_subset)
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left f two_pos) h.fixed.settled.many) fun i hi => ?_
      obtain ⟨o1, o2⟩ := h.fixed.settled.holders i hi
      rw [hr.mem]
      exact ⟨Option.isSome_iff_exists.2 ⟨_, congrArg (Option.map _) o1⟩, o2⟩
  refine ⟨_, _, o', e2, fam _ _, ?_⟩
  rw [before, e2]
  dsimp only
  rw [if_pos ⟨h.goes.went, hs⟩, goOn, if_neg (by rw [hr.exposed]; exact not_lt.2 h.goes.small), if_pos rfl, fam]
  exact congrArg (fun t => { after true z' ys with secret := some (some t) }) h.fixed.ends
theorem Scene.post {t} (ht : t <:+ zs) :
    Rel δs (δs.moved - (after false z (t ++ .round j x :: ys)).shift.moved) (after false z (t ++ .round j x :: ys))
    (after true z' (t ++ .round j x :: ys)) ∧ (after true z' (t ++ .round j x :: ys)).secret = some (some y.t) := by
  induction t with
  | nil =>
    obtain ⟨a, b, o, -, -, e⟩ := h.real_goes hw
    have hr := h.rel_move hw
    have m0 : Moved y (move z (after true z ys) y.m) := by
      have := moved_move hw h.fixed.inv h.fixed.settled
      rwa [← h.data] at this
    rw [List.nil_append, after_cons, after_cons, step, step, h.goes.before, e, (record_same j x).1]
    refine ⟨Rel.record (σ' := { after true z' ys with secret := some (some y.t) }) ⟨hr.1, hr.2, hr.3, hr.4, hr.5⟩
      (h.out_post hw List.suffix_rfl m0 hr j x) fun hl => ?_, secret_record j x⟩
    have := ((inv_after (z := z') (xs := ys) hw).good j).bare (by rw [hr.mem]; exact hl)
    rw [hr.mem] at this
    exact ⟨funext fun l => Option.map_eq_none_iff.1 (congrFun this.1 l), Option.map_eq_none_iff.1 this.2⟩
  | cons c t ih =>
    obtain ⟨hr, hs⟩ := ih ((List.suffix_cons _ _).trans ht)
    have hm := (h.moved.after hw h.fixed.ok t).1
    rw [List.cons_append, after_cons, after_cons]
    by_cases hc : ∀ j y, c ≠ .round j y
    · exact ⟨Rel.step false (δs.moved - ·.moved) hr (inv_after hw).shift.2
        (h.rel_clean hw ((List.suffix_cons _ _).trans (List.suffix_append _ _)) hm hr) hc, (secret_other true
            hc).trans hs⟩
    push Not at hc
    obtain ⟨i, u, rfl⟩ := hc
    rw [step, step, before_of_ne false (by simp [hm.secret]), before_of_ne true (by simp [hs]), (record_same i u).1]
    refine ⟨hr.record (h.out_post hw ((List.suffix_cons _ _).trans (List.suffix_append _ _)) hm hr i u) fun hl => ?_,
      (secret_record i u).trans hs⟩
    have := ((inv_after (z := z') (xs := t ++ .round j x :: ys) hw).good i).bare (by rw [hr.mem]; exact hl)
    rw [hr.mem] at this
    exact ⟨funext fun l => Option.map_eq_none_iff.1 (congrFun this.1 l), Option.map_eq_none_iff.1 this.2⟩
theorem Scene.reply {c t} (ht : c :: t <:+ xs) : rep true z' t c = rep false z t c := by
  rw [h.path] at ht
  by_cases a : c :: t <:+ ys
  · exact h.reply_pre hw a
  obtain ⟨u, hu⟩ : ∃ u, c :: t = u ++ .round j x :: ys ∧ u <:+ zs := by
    rcases List.suffix_or_suffix_of_suffix ht (List.suffix_append _ _) with b | ⟨u, b⟩
    · exact ⟨[], (List.suffix_cons_iff.1 b).resolve_right a, List.nil_suffix⟩
    · obtain ⟨v, hv⟩ := ht
      exact ⟨u, b.symm, v, List.append_cancel_right (by rw [List.append_assoc, b, hv])⟩
  cases u with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu.1
    obtain ⟨a, b, o, -, -, e⟩ := h.real_goes hw
    have m0 : Moved y (move z (after true z t) y.m) := by
      have := moved_move hw h.fixed.inv h.fixed.settled
      rwa [← h.data] at this
    simp only [rep, Game.reply, h.goes.before, e]
    rw [show out z' { after true z' t with secret := some (some y.t) } j x = _ from
      h.out_post hw List.suffix_rfl m0 (h.rel_move hw) j x, Option.map_map]
    rfl
  | cons c' u =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu.1
    have hu := (List.suffix_cons _ _).trans hu.2
    obtain ⟨hr, hs⟩ := h.post hw hu
    have hm := (h.moved.after hw h.fixed.ok u).1
    have hy : ys <:+ u ++ .round j x :: ys := (List.suffix_cons _ _).trans (List.suffix_append _ _)
    by_cases hc : ∀ j y, c ≠ .round j y
    · obtain ⟨v, hv⟩ := hu
      have e : xs = v ++ (u ++ .round j x :: ys) := by rw [h.path, ← hv, List.append_assoc]
      have ag := (hm.after hw h.fixed.ok v).2
      rw [← e] at ag
      refine reply_agree false hr (hs.trans hm.secret.symm) Subset.rfl (ag.trans h.agree
        (le_after false (e ▸ List.suffix_append _ _)).exposed) rfl (h.tables hw)
        (congrArg Tables.weigh h.raw) (fun i _ a => ?_) (fun i hi => ?_) hc
      · rw [hm.keeps.m, ← hr.log] at a
        have := (quorum_one hw (inv_after hw) ((h.static hw).1.mono (le_after true hy))
          ((inv_after hw).log _ _ _ a).2 rfl).2
        cases this
      · rw [hm.keeps.m, ← h.fixed.keeps.m] at hi ⊢
        exact (h.fixed.keys hw i hi).imp_left (@hm.sub i)
    · push Not at hc
      obtain ⟨i, v, rfl⟩ := hc
      change Option.map _ (out z' (before z' (after true z' (u ++ _)) true i v) i v) =
        Option.map _ (out z (before z (after false z (u ++ _)) false i v) i v)
      rw [before_of_ne false (by simp [hm.secret]), before_of_ne true (by simp [hs]), h.out_post hw hy hm hr i v,
        Option.map_map]
      rfl
omit h

theorem lift_public {τ : Types} {a a' b b'} {m m' : Member F τ} (e : lift a b m = lift a' b' m') :
    m.batch = m'.batch ∧ m.out = m'.out ∧ m.joins = m'.joins ∧ m.held = m'.held ∧ m.squares = m'.squares :=
  ⟨(congrArg Member.batch e :), (congrArg Member.out e :), (congrArg Member.joins e :), (congrArg Member.held e :),
    (congrArg Member.squares e :)⟩
theorem image_inj {z₁ z₂ : w.Draws} {m₁ m₂} (c₁ : Clean z₁ xs) (c₂ : Clean z₂ xs) (hp : xs = zs ++ .round j x :: ys)
    (g₁ : Goes z₁ ys j x m₁) (g₂ : Goes z₂ ys j x m₂) (e : image z₁ xs ys m₁ = image z₂ xs ys m₂) : z₁ = z₂ := by
  have s₁ := scene hw c₁ hp g₁
  have s₂ := scene hw c₂ hp g₂
  rw [← e] at s₂
  obtain ⟨a₁, b₁, o₁, p₁, q₁, r₁⟩ := s₁.real_goes hw
  obtain ⟨a₂, b₂, o₂, p₂, q₂, r₂⟩ := s₂.real_goes hw
  have em : lift a₁ b₁ m₁ = lift a₂ b₂ m₂ := congrArg Prod.fst (Option.some.inj (p₁.symm.trans p₂))
  obtain ⟨e1, e2, e3, e4, e5⟩ := lift_public hw em
  have er : runOf w.plan m₁ = runOf w.plan m₂ := by simp only [runOf, frameOf, nameOf, Frame.run, e1, e2, e3]
  have et := Option.some.inj (Option.some.inj (congrArg State.secret (r₁.symm.trans r₂)))
  have eC : (after true z₁ ys).exposed = (after true z₂ ys).exposed :=
    (s₁.pre hw List.suffix_rfl).1.exposed.symm.trans (s₂.pre hw List.suffix_rfl).1.exposed
  have eF : (after false z₁ xs).exposed = (after false z₂ xs).exposed := by
    rw [hp]; exact (s₁.post hw List.suffix_rfl).1.exposed.symm.trans (s₂.post hw List.suffix_rfl).1.exposed
  have ef : z₁.flip = z₂.flip := (congrArg Draws.flip e :)
  change target _ _ = target _ _ at et
  have e0 : family (after true z₁ ys) m₁ 0 = family (after true z₂ ys) m₂ 0 := funext fun v => by
    have h1 := congrFun et v
    have h2 := congrFun (congrArg Draws.fresh e) v
    simp only [target, image, bake, ef] at h1 h2
    split_ifs at h1 h2
    exacts [neg_injective h1, h1, h2]
  have hf : ∀ v, (¬ ∃ s, w.base.square s = some v) → z₁.fresh v = z₂.fresh v := fun v hv => by
    simpa only [target, if_neg hv] using congrFun et v
  have f₁ : (after false z₁ (.round j x :: ys)).shift = (dataOf z₁ (after true z₁ ys) m₁).first := by
    rw [after_cons, step, g₁.before, (record_same j x).1, move_shift]
  have f₂ : (after false z₂ (.round j x :: ys)).shift = (dataOf z₂ (after true z₂ ys) m₂).first := by
    rw [after_cons, step, g₂.before, (record_same j x).1, move_shift]
  have eu : (dataOf z₁ (after true z₁ ys) m₁).u = (dataOf z₂ (after true z₂ ys) m₂).u := by simp only [dataOf, et, e5]
  change (dataOf z₁ (after true z₁ ys) m₁).t = (dataOf z₂ (after true z₂ ys) m₂).t at et
  change (dataOf z₁ (after true z₁ ys) m₁).W 0 = (dataOf z₂ (after true z₂ ys) m₂).W 0 at e0
  change (dataOf z₁ (after true z₁ ys) m₁).C = (dataOf z₂ (after true z₂ ys) m₂).C at eC
  change (dataOf z₁ (after true z₁ ys) m₁).m.squares = (dataOf z₂ (after true z₂ ys) m₂).m.squares at e5
  have eM : (dataOf z₁ (after true z₁ ys) m₁).M = (dataOf z₂ (after true z₂ ys) m₂).M := active_eq er
  change family _ (lift a₁ b₁ m₁) = _ at q₁
  rw [em] at q₁
  replace q₁ := q₁.symm.trans q₂
  suffices (whole z₁ xs ys m₁).poly = (whole z₂ xs ys m₂).poly from bake_inj e (by
    rw [s₁.fixed.keeps.m, s₂.fixed.keeps.m]; exact er) (by rw [s₁.fixed.keeps.m, s₂.fixed.keeps.m]; exact e4) this hf
  have k₁ := s₁.last.keeps
  have k₂ := s₂.last.keeps
  have n₁ := s₁.moved.secret
  have n₂ := s₂.moved.secret
  have x₁ := (s₁.post hw List.nil_suffix).1
  have x₂ := (s₂.post hw List.nil_suffix).1
  unfold whole at q₁ ⊢
  generalize dataOf z₁ (after true z₁ ys) m₁ = y₁ at *
  generalize dataOf z₂ (after true z₂ ys) m₂ = y₂ at *
  have eω : y₁.ω = y₂.ω := by funext l; simp only [Data.ω, et]
  have ed : y₁.d = y₂.d := by funext x; simp only [Data.d, eC, eu, e0]
  have eτ : y₁.τ = y₂.τ := by simp only [Data.τ, eC, eu]
  have al : ∀ t, Alike (y₁.W = y₂.W) (after false z₁ (t ++ .round j x :: ys))
      (after false z₂ (t ++ .round j x :: ys)) := fun t => by
    induction t with
    | cons c t ih => exact ih.step c
    | nil =>
      rw [List.nil_append] at *
      refine ⟨x₁.exposed.symm.trans x₂.exposed, x₁.wiped.symm.trans x₂.wiped, fun eW => ?_, ?_, ?_, by simp [n₁],
        by simp [n₂]⟩ <;> rw [f₁, f₂]
      · exact ⟨by simp only [Data.first, Data.pushed, eM, eC, eW, ed], eW⟩
      · exact ⟨congrArg some eτ, congrArg (0 + ·) ed, eω⟩
      · exact ⟨eM, e5⟩
  have al := hp ▸ al zs
  have er : y₁.rest (after false z₁ xs).exposed (after false z₁ xs).shift =
      y₂.rest (after false z₂ xs).exposed (after false z₂ xs).shift := by
    funext x; simp only [Data.rest, Data.cover, eF, e5, eω, et, e0, al.rest.1, al.rest.2.1]
  have eW : y₁.W = y₂.W := by
    simp only [Data.finish, Data.pushed, er, al.rest.2.1] at q₁
    exact add_right_cancel q₁
  simp only [Data.finish, Data.pushed, er, eM, (al.poly eW).1, (al.poly eW).2, al.rest.2.1, al.act.1]
  rw [eF]

omit hw in
/-- The map of the draws on the path xs. -/
def carry (xs : List w.Call) (z : w.Draws) : w.Draws :=
  if h : Moves z xs then image z xs h.choose.2.2.2.1 h.choose.2.2.2.2 else z
theorem carry_inj (xs : List w.Call) : Set.InjOn (carry xs) {z : w.Draws | Clean z xs} := by
  have key : ∀ z, Clean z xs → Moves z xs → (after true (carry xs z) xs).secret.join ≠ none := fun z c h => by
    obtain ⟨hp, g⟩ := h.choose_spec
    have := ((scene hw c hp g).post hw List.suffix_rfl).2
    rw [← hp] at this
    rw [carry, dif_pos h, this]
    simp
  have key' : ∀ z, ¬ Moves z xs → (after true (carry xs z) xs).secret.join = none := fun z h => by
    rw [carry, dif_neg h, ← after_same (join_of_not_moves h)]
    exact join_of_not_moves h
  intro z₁ c₁ z₂ c₂ e
  by_cases h₁ : Moves z₁ xs <;> by_cases h₂ : Moves z₂ xs
  · rw [carry, carry, dif_pos h₁, dif_pos h₂] at e
    obtain ⟨p₁, g₁⟩ := h₁.choose_spec
    obtain ⟨p₂, g₂⟩ := h₂.choose_spec
    generalize h₁.choose = v₁ at *
    generalize h₂.choose = v₂ at *
    obtain ⟨t₁, j₁, x₁, y₁, m₁⟩ := v₁
    obtain ⟨t₂, j₂, x₂, y₂, m₂⟩ := v₂
    dsimp only at *
    have s₁ := scene hw c₁ p₁ g₁
    have s₂ := scene hw c₂ p₂ g₂
    rw [← e] at s₂
    have n₁ := (s₁.pre hw List.suffix_rfl).2
    have n₂ := (s₂.pre hw List.suffix_rfl).2
    have u₁ := (s₁.post hw List.nil_suffix).2
    have u₂ := (s₂.post hw List.nil_suffix).2
    have : Call.round j₁ x₁ :: y₁ = .round j₂ x₂ :: y₂ := by
      rcases List.suffix_or_suffix_of_suffix (p₁ ▸ List.suffix_append t₁ _) (p₂ ▸ List.suffix_append t₂ _) with a | a
      · refine (List.suffix_cons_iff.1 a).resolve_right fun a => ?_
        rw [List.nil_append, secret_none n₂ a] at u₁
        cases u₁
      · refine ((List.suffix_cons_iff.1 a).resolve_right fun a => ?_).symm
        rw [List.nil_append, secret_none n₁ a] at u₂
        cases u₂
    cases this
    exact image_inj hw c₁ c₂ p₁ g₁ g₂ e
  · exact absurd (e ▸ key' z₂ h₂) (key z₁ c₁ h₁)
  · exact absurd (e ▸ key' z₁ h₁) (key z₂ c₂ h₂)
  · rwa [carry, carry, dif_neg h₁, dif_neg h₂] at e
theorem carry_reply (c : Clean z xs) {x t} (ht : x :: t <:+ xs) : rep true (carry xs z) t x = rep false z t x := by
  unfold carry
  split_ifs with h
  · exact (scene hw c h.choose_spec.1 h.choose_spec.2).reply hw ht
  · have : (after false z (x :: t)).secret.join = none := by
      obtain ⟨u, rfl⟩ := ht
      have := join_of_not_moves h
      clear h c
      induction u with
      | nil => exact this
      | cons a u ih => exact ih (join_step false a this)
    unfold rep
    rw [← after_same (join_step false x this)]
    cases x <;> try rfl
    rw [after_cons, step, secret_record] at this
    simp only [reply, before_same _ _ this]

theorem simulated : w.Simulated N B η := fun 𝒜 l n hl hn => by
  rw [play_eq, play_eq]
  exact (Tree.close_good (ideal := rep false) (good := Clean) carry (fun _ z => z) (carry_inj hw)
    (fun _ => Set.injOn_id _) (fun _ _ c _ _ ht => carry_reply hw c ht) (fun _ _ _ _ _ _ => rfl) 𝒜 (· = true)).trans
    (split_le hw false 𝒜 l n hl hn)
end Seed.Phase.Game
