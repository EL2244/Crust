import LargeTables.Proof.Many.States

/-! # The call pass -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable (M : Fin k → Mat) (key : KeyOnly.Key) {X i} {l : F.Homes k × F.setting.Func} {u : Right F k}
variable (j : p.Party) (n : ℕ) (e : List F.setting.Pub) (a : F.setting.Vals) (y : F.setting.Vectors)
theorem val_pass (f : F.setting.Func) (K : Unit × F.setting.Func → PU F k Prop) (T) :
    val (primed (adversary C C' (.pass j n e a y) f) >>= K) T = (opening C f j n).elim (val (K ((), f)) T) fun o =>
      mean (lawWith (ro lawU) (primed (descend e 0 o.1)) T) fun r => mean (afterPass C' f j n a y o.1 o.2 r.1) fun f' => val (K ((), f')) r.2 := by
  rw [val, primed, up, (((pass_same C C' j n e a y f).via _).left K) _ _ T]
  cases opening C f j n with
  | none => rfl
  | some o =>
    simp only [Option.elim, via_bind, via_map, via_sample, LawfulMonad.bind_assoc, bind_map_left]
    exact (val_seq ..).trans (congrArg _ (funext fun r => val_sample ..))
theorem opening_some {f : F.setting.Func} {rid B} : opening C f j n = some (rid, B) ↔
    f.joined j n = some rid ∧ f.records rid = some B ∧ f.passed j n = none ∧ ∀ j ∉ C, (B.priv j).isSome := by
  unfold opening
  rcases f.joined j n with _ | d
  · simp
  · simp only [Option.bind_some, Option.some.injEq]
    rcases h : f.records d with _ | D
    · simp only [reduceCtorEq, false_iff]; rintro ⟨rfl, c, -⟩; cases h.symm.trans c
    · dsimp only
      constructor
      · intro c; split at c <;> cases c; exact ⟨rfl, h, ‹_›⟩
      · rintro ⟨rfl, c, c'⟩; cases h.symm.trans c; exact if_pos c'
theorem copy_opening (R : Rel X i l u) : Option.Rel (fun o o' => o.1 = o'.1 ∧ Alike o.2 o'.2 ∧ (¬ Ours i l.1 o.2.x → o.2 = o'.2))
    (opening C u.1.2 j n) (opening C l.2 j n) := by
  unfold opening
  rw [R.copy.joined, R.copy.passed]
  rcases l.2.joined j n with _ | d
  · exact .none
  · have := R.copy.records d
    simp only [Option.bind_some]
    generalize u.1.2.records d = b, l.2.records d = b' at this
    cases this with
    | none => exact .none
    | some h =>
      simp only [h.1.2.2.2]
      split
      exacts [.some ⟨rfl, h⟩, .none]
theorem given_eq {f t : F.setting.Func} {s : F.Homes k} (I : Inv X s f) {rid B} (h : f.records rid = some B) (st : t.store = f.store)
    (m : ∀ r g y, B.x = .inl y → s.owner y = some r → Owned s f r g → t.made g = f.made g) : givenOf t B.prog = givenOf f B.prog := by
  obtain ⟨z, r, a₁, a₂, a₃, a₄, -⟩ := I.record rid B h
  funext ρ x b
  rw [givenOf, givenOf, st, given_congr a₃ b f.store (held' := f.outs b) fun g hg => by rw [Func.outs, Func.outs, m r g z a₁ a₂ (a₄ g hg)]]
theorem outs_shape (P : F.setting.Program) (v v' b b' a y x x') : (fun j ρ z => (outsOf C' P v b a y x j ρ z).map (·.1)) =
    fun j ρ z => (outsOf C' P v' b' a y x' j ρ z).map (·.1) := by
  funext j ρ z; simp only [outsOf, Program.outs]; split <;> rfl
theorem engine_pass (R : Rel X i l u) (r) : Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .engine (.pass j n e a y))) l)
    (hostR C C' N X ν i M key (.inr (r, .engine (.pass j n e a y))) u) := by
  refine engine_of C C' N ν M key R r _ fun l u R ours ho K K' b T => ?_
  subst ho
  simp only [Frame.shadow, serve_seq]
  rw [own_eq, bind_map_left, bind_map_left, bind_map_left, LawfulMonad.bind_assoc, val_pass, val_pass]
  have stay {t T} (c : ¬ ((∃ B ∈ (u.1.2.joined j n).bind u.1.2.records, Ours i l.1 B.x) ∧ u.1.2.passed j n = none ∧ t.passed j n ≠ none)) :
      val ((if (∃ B ∈ (u.1.2.joined j n).bind u.1.2.records, Ours i l.1 B.x) ∧ u.1.2.passed j n = none ∧ t.passed j n ≠ none then
        (·, t) <$> handed (.engine (.pass j n e a y)) else pure ((), t)).serve (outer C C' N X ν key) u.2 >>= fun o => K' (o.1.1, (u.1.1, o.1.2), o.2)) T =
      val (K' ((), (u.1.1, t), u.2)) T := by rw [if_neg c]; rfl
  have O := copy_opening C j n R
  generalize ho : opening C u.1.2 j n = o, ho' : opening C l.2 j n = o' at O
  cases O with
  | none => exact (b _ _ _ R T).trans_eq (stay fun c => c.2.2 c.2.1).symm
  | @some o o' O =>
    obtain ⟨rid, B'⟩ := o
    obtain ⟨_, B⟩ := o'
    obtain ⟨rfl, al, eq⟩ := O
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (opening_some C j n).1 ho'
    refine mean_mono _ fun d hd => ?_
    have I := R.inv
    have mt : u.1.2.made d.1 = none ↔ l.2.made d.1 = none :=
      ⟨fun h => Option.map_eq_none_iff.1 ((R.copy.made d.1).1.symm.trans (by rw [h]; rfl)),
        fun h => Option.map_eq_none_iff.1 ((R.copy.made d.1).1.trans (by rw [h]; rfl))⟩
    dsimp only at al eq ⊢
    by_cases ru : Runs l.1 l.2 i j n
    · have ours : Ours i l.1 B.x := by
        obtain ⟨_, _, z, c₁, c₂, c₃, c₄⟩ := ru
        cases h₁.symm.trans c₁; cases h₂.symm.trans c₂; exact ⟨z, c₃, c₄⟩
      have ow : opening C u.2.2 j n = some (rid, B) := (opening_some C j n).2 ⟨(part_record R ru).1.trans h₁,
        by rw [R.part.records, h₂, Option.filter_some, if_pos (decide_eq_true ours)], by rw [R.part.passed, if_pos ru, h₃], h₄⟩
      have go {t} (c : t.passed j n ≠ none) :
          val ((if (∃ B ∈ (u.1.2.joined j n).bind u.1.2.records, Ours i l.1 B.x) ∧ u.1.2.passed j n = none ∧ t.passed j n ≠ none then
            (·, t) <$> handed (.engine (.pass j n e a y)) else pure ((), t)).serve (outer C C' N X ν key) u.2 >>= fun o => K' (o.1.1, (u.1.1, o.1.2), o.2)) d.2 =
          mean (afterPass C' u.2.2 j n a y rid B d.1) fun w => val (K' ((), (u.1.1, t), u.2.1, w)) d.2 := by
        rw [if_pos ⟨(runs_iff R j n).2 ru, R.copy.passed ▸ h₃, c⟩, serve_map, handed_eq, left_engine, bind_map_left, bind_map_left, val_pass, ow, Option.elim,
          again _ (primed_noDraw _ (noDraw_descend ..)) T d hd d.2 fun _ _ e => e, mean_pure]
      have pt (v : p.Party → ℕ → Option F.Dg) : Setting.put (G := F.setting) v j n (some d.1) j n ≠ none := by rw [put_apply, if_pos ⟨rfl, rfl⟩]; nofun
      simp only [afterPass, al.2.2.1, al.2.1, mt]
      split
      · next c =>
        rw [mean_pure, mean_pure, go (pt _), afterPass, if_pos c, mean_pure]
        exact b _ _ _ (R.func (I.mark h₁ h₂ c) R.copy.mark (R.part.mark ru)) _
      · next c =>
        split
        · next c' =>
          rw [mean_map, mean_map]
          refine le_mean _ fun x' _ => ?_
          have mw : u.2.2.made d.1 = none := by rw [R.part.made, c'.2.1, ite_self]
          rw [go (pt _), afterPass, if_neg c, if_pos ⟨c'.1, mw, c'.2.2⟩, mean_map,
            given_eq I h₂ R.part.store fun r g z c₁ c₂ c₃ => by
              obtain ⟨z', c₄, c₅⟩ := ours
              cases c₁.symm.trans c₄; cases c₂.symm.trans c₅
              rw [R.part.made, if_pos c₃]]
          refine mean_mono _ fun x _ => b _ _ _ (R.func (f := mark (shut ..) ..) (t := mark (shut ..) ..) (w := mark (shut ..) ..)
            ((I.shut h₂ c'.1 c'.2.1).mark h₁ shut_self rfl) (R.copy.shut h₂ c'.1 al (fun h => (h ours).elim) (outs_shape ..)).mark
            ((R.part.shut h₂ c'.1 ours).mark ((runs_shut h₂).2 ru))) _
        · rw [mean_pure, mean_pure]
          exact (b _ _ _ R _).trans_eq (stay fun c => c.2.2 c.2.1).symm
    · have no : ¬ Ours i l.1 B.x := fun ⟨z, c₁, c₂⟩ => ru ⟨rid, B, z, h₁, h₂, c₁, c₂⟩
      cases eq (al.1 ▸ no)
      simp only [stay fun c => ru ((runs_iff R j n).1 c.1), afterPass, mt]
      split
      · next c =>
        rw [mean_pure, mean_pure]
        exact b _ _ _ (R.func (I.mark h₁ h₂ c) R.copy.mark (R.part.skip ru)) _
      · split
        · next c' =>
          rw [mean_map, mean_map, given_eq I h₂ R.copy.store fun r g z c₁ c₂ c₃ => (R.copy.made g).2 fun c₄ => no ⟨z, c₁, I.unique c₃ c₄ ▸ c₂⟩]
          refine mean_mono _ fun x _ => b _ _ _ (R.func (f := mark (shut ..) ..) (t := mark (shut ..) ..)
            ((I.shut h₂ c'.1 c'.2.1).mark h₁ shut_self rfl) (R.copy.shut h₂ c'.1 al (fun _ => ⟨rfl, rfl⟩) rfl).mark
            ((R.part.shutSkip h₂ c'.1 I c'.2.1 no).skip fun h => ru ((runs_shut h₂).1 h))) _
        · rw [mean_pure, mean_pure]; exact b _ _ _ R _

end LargeTables.Run.Many
