import LargeTables.Proof.Join.Blank.Plan

/-! # What a first pass leaves in place -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {s : Pair} {μ b : Sums}

section Same
variable {f f' e e' : F.setting.Func} {g g₂ : F.Dg}
theorem slotsAt_same (h : ∀ j, e.outs j g = f.outs j g) : slotsAt e g = slotsAt f g := by funext ρ x a; simp only [slotsAt, h]
theorem trueOpened_same (h : ∀ j, e.outs j g = f.outs j g) : trueOpened e g = trueOpened f g := by simp only [trueOpened, h]
theorem maskIn_same (h : ∀ j, e.outs j g = f.outs j g) : maskIn e g = maskIn f g := by funext a; simp only [maskIn, slotsAt_same h]
theorem namedFor_same (h : ∀ j, e.outs j g = f.outs j g) : namedFor e g = namedFor f g := by
  funext o n a z; simp only [namedFor, h, slotsAt_same h]
theorem Firsts.same (h : ∀ j, e.outs j g = f.outs j g) (h' : ∀ j, e'.outs j g = f'.outs j g) (a : Firsts s f f' g) : Firsts s e e' g := by
  refine ⟨fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h, h']; exact a.first j
  · rw [h, h']; exact a.third j
  all_goals simp only [slotsAt_same h, slotsAt_same h', maskIn_same h, maskIn_same h', trueOpened_same h]
  exacts [a.r, a.bits, a.mask, a.equal]
theorem Rows.same (h : ∀ j, e.outs j g = f.outs j g) (h' : ∀ j, e'.outs j g = f'.outs j g) (a : Rows μ b f f' g) : Rows μ b e e' g := by
  simpa only [Rows, slotsAt_same h, slotsAt_same h'] using a
theorem Seconds.same {o} (h : ∀ j, e.outs j g = f.outs j g) (h' : ∀ j, e'.outs j g = f'.outs j g) (k : ∀ j, e.outs j g₂ = f.outs j g₂)
    (k' : ∀ j, e'.outs j g₂ = f'.outs j g₂) (a : Seconds s f f' g o g₂) : Seconds s e e' g o g₂ := by
  refine ⟨?_, ?_⟩
  · simpa only [slotsAt_same k, slotsAt_same k'] using a.copy
  · simpa only [h, h', k, k', trueOpened_same h] using a.less
end Same

variable {f f' : F.setting.Func} {i : p.Party} {n : ℕ} {rid g g' : F.Dg} {B B' : F.setting.Record} {o o' : p.Party → F.setting.Outs}
theorem outs_ne (h : g' ≠ g) (j) : (firstAt f i n rid g B o).outs j g' = f.outs j g' := by simp [firstAt, Func.outs, update_of_ne h]
theorem outs_new (j) : (firstAt f i n rid g B o).outs j g = o j := by simp [firstAt, Func.outs]
theorem passed_new {x : F.Order} (h : Passed (firstAt f i n rid g B o) x g') : (g' = g ∧ ∃ y, B.x = .inl (x, y)) ∨ Passed f x g' := by
  obtain ⟨r, D, y, hr, hx, hg⟩ := h
  by_cases e : r = rid
  · subst e
    simp only [firstAt, update_self, Option.some.injEq] at hr; subst hr
    exact .inl ⟨(Option.some.inj hg).symm, y, hx⟩
  · exact .inr ⟨r, D, y, by simpa [firstAt, update_of_ne e] using hr, hx, hg⟩
theorem veiled_eq (h : veiled C' B = veiled C' B') : B.x = B'.x ∧ B.prog = B'.prog ∧ B.first = B'.first ∧ (∀ j, (B.priv j).isSome = (B'.priv j).isSome) :=
  ⟨congrArg (·.x) h, congrArg (·.prog) h, congrArg (·.first) h, fun j => by simpa [veiled] using congrArg (fun D => (D.priv j).isSome) h⟩
theorem Funcs.twin (a : Funcs C' f f') (h : f.records rid = some B) : ∃ B', f'.records rid = some B' ∧ veiled C' B = veiled C' B' := by
  have := a.records rid; rw [h] at this
  obtain ⟨B', e, e'⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨B', e, e'.symm⟩
theorem Funcs.firstAt (a : Funcs C' f f') (hB : veiled C' B = veiled C' B') (used : ∀ j ρ x, (o j ρ x).map (·.1) = (o' j ρ x).map (·.1)) (known : ∀ l ∈ C', o l = o' l) :
    Funcs C' (firstAt f i n rid g B o) (firstAt f' i n rid g B' o') := by
  refine ⟨a.ready, a.salts, a.joined, by simp only [Over.firstAt, a.passed], fun r => ?_, a.store, fun d => ?_, fun j d ρ x => ?_, fun l hl d => ?_⟩
  · by_cases e : r = rid
    · subst e
      simp only [Over.firstAt, update_self, Option.map_some, Option.some.injEq]
      exact congrArg (fun D : F.setting.Record => { D with first := some g }) hB
    · simpa only [Over.firstAt, update_of_ne e] using a.records r
  · by_cases e : d = g
    · subst e; simp [Over.firstAt]
    · simpa only [Over.firstAt, update_of_ne e] using a.made d
  · by_cases e : d = g
    · subst e; rw [outs_new, outs_new]; exact used j ρ x
    · rw [outs_ne e, outs_ne e]; exact a.used j d ρ x
  · by_cases e : d = g
    · subst e; rw [outs_new, outs_new]; exact known l hl
    · rw [outs_ne e, outs_ne e]; exact a.known l hl d
theorem outs_used (P : F.setting.Program) (w w' y) (j ρ x) : (P.outs C' w y j ρ x).map (·.1) = (P.outs C' w' y j ρ x).map (·.1) := by
  simp only [Program.outs]; split_ifs <;> rfl
theorem outs_known (P : F.setting.Program) (w w' y) {l} (hl : l ∈ C') : P.outs C' w y l = P.outs C' w' y l := by
  funext ρ x; simp only [Program.outs]; split_ifs
  · rw [Ring.fill_mem _ _ _ hl, Ring.fill_mem _ _ _ hl]
  · rfl

namespace Case
variable {c : Case} {u v : Right c.F}
theorem Pair'.made_of (h : c.Pair' μ b u v) {x d} (a : Passed u.1.2 x d) : (u.1.2.made d).isSome := by
  obtain ⟨r, D, y, hr, -, hg⟩ := a
  obtain ⟨w, y, e⟩ := h.left.filled c.ok (rewrites_setKey c.key) hr hg
  rw [e]; rfl
/-- A first pass keeps the relation if the new outputs meet it. -/
theorem Pair'.firstAt (h : c.Pair' μ b u v) {i n rid g} {B B' : c.F.setting.Record} {W W' y} (hB : u.1.2.records rid = some B) (hB' : v.1.2.records rid = some B')
    (new : u.1.2.made g = none) : let e := Over.firstAt u.1.2 i n rid g B (B.prog.outs c.C' W y); let e' := Over.firstAt v.1.2 i n rid g B' (B.prog.outs c.C' W' y)
    (∀ x, B.x = .inl (.first, x) → Firsts c.key.2 e e' g ∧ Rows μ b e e' g) → (∀ g₀ o x, B.x = .inl (.second g₀ o, x) → Seconds c.key.2 e e' g₀ o g) →
    (∀ o x m, B.x = .inl (o, x) → size? o = some m → ∀ a z, trim c.C' (namedFor e g o m a z) = trim c.C' (namedFor e' g o m a z)) →
    Alike c.C' c.key.2 μ b (u.1.1, e) (v.1.1, e') := by
  intro e e' h₁ h₂ h₃
  have tw : veiled c.C' B = veiled c.C' B' := by simpa [hB, hB'] using h.alike.funcs.records rid
  have ne {x d} (a : Passed u.1.2 x d) : d ≠ g := fun e => by have := h.made_of a; rw [e, new] at this; cases this
  refine ⟨h.alike.homes, h.alike.funcs.firstAt tw (fun j ρ x => outs_used _ _ _ _ j ρ x) fun l hl => outs_known _ _ _ _ hl, ?_, fun d a => ?_, fun d o d₂ a => ?_,
    fun o d m a hm => ?_⟩
  · intro r D D' x j a a' hr hr' hx ha ha'
    by_cases er : r = rid
    · subst er
      simp only [e, e', Over.firstAt, update_self, Option.some.injEq] at hr hr'; subst hr hr'
      exact h.alike.masks r B B' x j a a' hB hB' hx ha ha'
    · exact h.alike.masks r D D' x j a a' (by simpa [e, Over.firstAt, update_of_ne er] using hr) (by simpa [e', Over.firstAt, update_of_ne er] using hr') hx ha ha'
  · rcases passed_new a with ⟨rfl, x, hx⟩ | a
    · exact h₁ x hx
    · exact ⟨(h.alike.firsts d a).1.same (outs_ne (ne a)) (outs_ne (ne a)), (h.alike.firsts d a).2.same (outs_ne (ne a)) (outs_ne (ne a))⟩
  · rcases passed_new a with ⟨rfl, x, hx⟩ | a
    · exact h₂ d o x hx
    · have ⟨r, D, x, hr, hx, _⟩ := a
      have := ne (h.left.second_first hr hx)
      exact (h.alike.seconds d o d₂ a).same (outs_ne this) (outs_ne this) (outs_ne (ne a)) (outs_ne (ne a))
  · rcases passed_new a with ⟨rfl, x, hx⟩ | a
    · exact h₃ o x m hx hm
    · rw [namedFor_same (outs_ne (ne a)), namedFor_same (outs_ne (ne a))]; exact h.alike.items o d m a hm
end Case

end LargeTables.Run.Blank
