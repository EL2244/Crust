import LargeTables.Proof.Join.Mid.Host
import LargeTables.Proof.Join.Keeps.Defs

/-! # The call pass in a normal form, and what other calls leave in place -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (X : F.Rules) {α : Type}

/-- The name and record on which a pass acts, if any. -/
def opening (f : F.setting.Func) (i : p.Party) (n : ℕ) : Option (F.Dg × F.setting.Record) := match f.joined i n, (f.joined i n).bind f.records with
  | some rid, some R => if f.passed i n = none ∧ ∀ j ∉ C, (R.priv j).isSome then some (rid, R) else none
  | _, _ => none
/-- The functionality after a pass with the digest g. -/
def afterPass (f : F.setting.Func) (i : p.Party) (n : ℕ) (shift : F.setting.Vals) (y : F.setting.Vectors) (rid : F.Dg) (B : F.setting.Record) (g : F.Dg) :
    PMF F.setting.Func :=
  if B.first = some g then .pure { f with passed := put f.passed i n (some g) }
  else if B.first = none ∧ f.made g = none ∧ B.prog.Within shift then
    B.prog.pieces.map fun u => firstAt f i n rid g B (outsOf C' B.prog (givenOf f B.prog) (fun j => (B.priv j).getD 0) shift y u)
  else .pure f
/-- The change at the first pass of a first batch. -/
def changed (change : F.setting.Func → F.Dg → F.setting.Func) (f : F.setting.Func) (i : p.Party) (n : ℕ) (f' : F.setting.Func) : F.setting.Func :=
  match f'.passed i n with
  | some g => if f.made g = none ∧ orderOf f i n = some .first then change f' g else f'
  | none => f'
theorem via_bind' {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} (x : Prog Q R α) (f : α → Prog Q R β) (k : (z : Q) → Prog Q' R' (R z)) :
    (x >>= f).via k = x.via k >>= fun a => (f a).via k := by
  induction x with
  | ret a => rfl
  | draw l g ih => exact congrArg _ (funext ih)
  | ask z g ih =>
    show (k z).bind _ = ((k z).bind _).bind _
    exact Eq.trans (congrArg _ (funext ih)) (bind_assoc (k z) _ _).symm
theorem pass_same (i n e shift y) (f : F.setting.Func) : (onPrime (adversary C C' (.pass i n e shift y) f)).Same ((opening C f i n).elim (pure ((), f)) fun o =>
    onPrime (descend e 0 o.1) >>= fun g => (fun f' => ((), f')) <$> sample (afterPass C' f i n shift y o.1 o.2 g)) := by
  simp only [adversary, opening]
  generalize (f.joined i n).bind f.records = b
  generalize f.joined i n = a
  rcases a with _ | rid
  · exact .refl _
  rcases b with _ | R
  · exact .refl _
  dsimp only
  split
  · simp only [onPrime, via_bind', Option.elim]
    refine Prog.Same.right _ fun g => ?_
    simp only [afterPass]
    split
    · exact (Prog.Same.sample_pure _ fun f' => pure ((), f')).symm
    · split
      · exact (Prog.Same.sample_map _ _ fun f' => pure ((), f')).symm
      · exact (Prog.Same.sample_pure _ fun f' => pure ((), f')).symm
  · exact .refl _
theorem copy_pass (change) (i n e shift y) (f : F.setting.Func) : copyBy C C' X change (.inr (.pass i n e shift y)) f =
    (fun r => ((), changed change f i n r.2)) <$> onPrime (adversary C C' (.pass i n e shift y) f) := by
  simp only [copyBy]
  congr 1; funext r
  simp only [changed]
  cases r.2.passed i n with
  | none => rfl
  | some g => dsimp only; split <;> rfl
variable {C C' X}
theorem opening_some {f : F.setting.Func} {i n rid B} (h : opening C f i n = some (rid, B)) :
    f.joined i n = some rid ∧ f.records rid = some B ∧ f.passed i n = none ∧ ∀ j ∉ C, (B.priv j).isSome := by
  simp only [opening] at h
  split at h
  · next rid' B' h₁ h₂ =>
    split at h
    · next c => cases h; rw [h₁] at h₂; exact ⟨h₁, h₂, c⟩
    · cases h
  · cases h
theorem order_at {f : F.setting.Func} {i n rid B x} (h : f.joined i n = some rid) (h' : f.records rid = some B) (e : B.x = .inl x) : orderOf f i n = some x.1 := by
  simp only [orderOf, h, h', Option.bind_some, e, Sum.elim_inl]

/-- The calls other than a pass. -/
def Mild : F.setting.Both → Prop | .inr (.pass ..) => False | _ => True
/-- Such a call leaves the outputs and the first passes. -/
theorem mild_lands {z : F.setting.Both} (hz : Mild z) (f : F.setting.Func) :
    Leaves (fun r => r.2.made = f.made ∧ Passed r.2 = Passed f) (engineL C C' X z f) := by
  rcases z with z | z
  · cases z with
    | start i x priv =>
      simp only [engineL, user]
      split
      · exact ⟨rfl, rfl⟩
      · next y _ =>
        split
        · intro rid
          show (_ : F.setting.Func).made = _ ∧ Passed _ = _
          dsimp only
          split
          · next c =>
            refine ⟨rfl, funext fun o => funext fun g => propext ⟨?_, ?_⟩⟩
            · rintro ⟨rid', B, x', h₁, h₂, h₃⟩
              by_cases e : rid' = rid
              · subst e
                simp only [update_self, Option.some.injEq] at h₁; subst h₁
                cases hr : f.records rid' with
                | none => simp [hr] at h₃
                | some B₀ => simp only [hr, Option.getD_some] at h₂ h₃; exact ⟨rid', B₀, x', hr, h₂, h₃⟩
              · exact ⟨rid', B, x', by simpa only [update_of_ne e] using h₁, h₂, h₃⟩
            · rintro ⟨rid', B, x', h₁, h₂, h₃⟩
              by_cases e : rid' = rid
              · subst e
                refine ⟨rid', { B with priv := update B.priv i (some priv) }, x', ?_, h₂, h₃⟩
                simp only [update_self, h₁, Option.getD_some]
              · exact ⟨rid', B, x', by simpa only [update_of_ne e] using h₁, h₂, h₃⟩
          · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    | draw i =>
      simp only [engineL, user]
      split
      exacts [fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
    | _ => exact ⟨rfl, rfl⟩
  · cases z with
    | pass => exact hz.elim
    | hash z => exact fun _ => ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
theorem mild_passed {z : F.setting.Both} (hz : Mild z) (f : F.setting.Func) : Leaves (fun r => r.2.passed = f.passed) (engineL C C' X z f) := by
  rcases z with z | z
  · cases z with
    | start i x priv =>
      simp only [engineL, user]
      split
      · rfl
      · split
        · intro rid
          show (_ : F.setting.Func).passed = _
          dsimp only
          split <;> rfl
        · rfl
    | draw i =>
      simp only [engineL, user]
      split
      exacts [fun _ => rfl, rfl]
    | _ => rfl
  · cases z with
    | pass => exact hz.elim
    | hash z => exact fun _ => rfl
    | _ => rfl
/-- A call that is neither a pass nor a result reads of the outputs only which stand, and in which slots. -/
theorem mild_made {z : F.setting.Both} (hz : Mild z) (hz' : ∀ i n, z ≠ .inl (.result i n)) (f : F.setting.Func) (m)
    (hm : ∀ j g ρ x, (({ f with made := m } : F.setting.Func).outs j g ρ x).map (·.1) = (f.outs j g ρ x).map (·.1)) :
    engineL C C' X z { f with made := m } = (fun r => (r.1, { r.2 with made := m })) <$> engineL C C' X z f := by
  rcases z with z | z
  · cases z with
    | start i x priv =>
      simp only [engineL, user]
      split
      · rfl
      · next y _ =>
        have e (ρ w) : (y.prog.given i f.store (({ f with made := m } : F.setting.Func).held i) ρ w).isSome = (y.prog.given i f.store (f.held i) ρ w).isSome := by
          simp only [Program.given]
          split
          · rfl
          · next ρ' g x' _ _ =>
            have : (({ f with made := m } : F.setting.Func).held i g ρ' x').map (·.1) = (f.held i g ρ' x').map (·.1) := by
              simp only [Func.held]; split; exacts [hm .., rfl]
            revert this
            rcases ({ f with made := m } : F.setting.Func).held i g ρ' x' with _ | a <;> rcases f.held i g ρ' x' with _ | b <;> simp
            intro e; simp only [e]; split <;> rfl
          · rfl
        simp only [e]
        split
        · refine congrArg (Prog.ask _) (funext fun rid => ?_)
          show Prog.ret _ = Prog.ret _
          dsimp only
          split <;> rfl
        · rfl
    | draw i => simp only [engineL, user]; split <;> rfl
    | result i n => exact absurd rfl (hz' i n)
    | _ => rfl
  · cases z with
    | pass => exact hz.elim
    | _ => rfl
theorem slotsAt_congr {f f' : F.setting.Func} {g} (h : f'.made g = f.made g) : slotsAt f' g = slotsAt f g := by
  funext ρ x a; simp only [slotsAt, Func.outs, h]
theorem refill_congr {f f' : F.setting.Func} {g} (h : f'.made g = f.made g) : refill C' f' g = refill C' f g := by
  funext new j ρ x; simp only [refill, Func.outs, h]
theorem itemSlots_congr {f f' : F.setting.Func} {g} (h : f'.made g = f.made g) (s) : itemSlots s f' g = itemSlots s f g := by
  funext n d ρ x; cases ρ <;> cases x <;> simp only [itemSlots, slotsAt_congr h]
theorem setKey_made {f f' : F.setting.Func} {g} (h : f'.made g = f.made g) (key) : (setKey C' key f' g).made g = (setKey C' key f g).made g := by
  simp only [setKey, update_self, refill_congr h, slotsAt_congr h]
/-- Only two orders carry wires. -/
theorem carried_of {o : F.Order} {P} (h : X.program o = some P) {ρ x ρ' g x' m} (e : P.role ρ x = .carried ρ' g x' m) :
    (∃ n, o = .attempts (some g) n) ∨ ∃ v, o = .second g v := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b, hm⟩ : ∃ a b, s.made ρ x = some (a, .source (.carried ρ' g x' m), b) := by
    simp only [Sketch.program] at e
    split at e
    · next a r b h => exact ⟨a, b, e ▸ h⟩
    all_goals cases e
  clear e h
  cases o with
  | attempts kid n =>
    simp only [Frame.sketch] at hs; split at hs <;> cases hs
    cases kid <;> simp only [Frame.attempts] at hm <;> split at hm <;> (try split at hm) <;> cases hm
    exact .inl ⟨n, rfl⟩
  | kits kid n =>
    simp only [Frame.sketch] at hs; split at hs <;> cases hs
    simp only [Frame.kits] at hm; split at hm <;> (try split at hm) <;> cases hm
  | first =>
    cases hs
    simp only [Frame.firstBatch] at hm; split at hm <;> cases hm
  | second g' v =>
    cases hs
    simp only [Frame.secondBatch] at hm; split at hm <;> (try split at hm) <;> cases hm <;> exact .inr ⟨v, rfl⟩
theorem copy_mild {z : F.setting.Both} (hz : Mild z) (change) (f : F.setting.Func) : copyBy C C' X change z f = engineL C C' X z f := by
  rcases z with z | z
  · rfl
  · cases z <;> first | rfl | exact hz.elim
/-- The first passes after a first pass. -/
theorem passed_firstAt {f : F.setting.Func} {i n rid g B out} (h : f.records rid = some B) (h' : B.first = none) (o g') :
    Passed (firstAt f i n rid g B out) o g' ↔ Passed f o g' ∨ (g' = g ∧ ∃ x, B.x = .inl (o, x)) := by
  constructor
  · rintro ⟨rid', B', x', h₁, h₂, h₃⟩
    by_cases e : rid' = rid
    · subst e
      simp only [firstAt, update_self, Option.some.injEq] at h₁; subst h₁
      exact .inr ⟨(Option.some.inj h₃).symm, x', h₂⟩
    · exact .inl ⟨rid', B', x', by simpa only [firstAt, update_of_ne e] using h₁, h₂, h₃⟩
  · rintro (⟨rid', B', x', h₁, h₂, h₃⟩ | ⟨rfl, x, e⟩)
    · have e : rid' ≠ rid := by rintro rfl; rw [h] at h₁; cases h₁; simp [h'] at h₃
      exact ⟨rid', B', x', by simpa only [firstAt, update_of_ne e] using h₁, h₂, h₃⟩
    · exact ⟨rid, { B with first := some g' }, x, by simp only [firstAt, update_self], e, rfl⟩

end LargeTables.Run.Over
