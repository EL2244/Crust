import LargeTables.Proof.Join.Blank.Still

/-! # Starts -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over

section
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {f f' : F.setting.Func}
theorem given_iff (a : Funcs C' f f') (P : F.setting.Program) (j ρ x) :
    (P.given j f.store (f.held j) ρ x).isSome = (P.given j f'.store (f'.held j) ρ x).isSome := by
  unfold Program.given
  cases P.role ρ x with
  | stored l =>
    simp only; split_ifs
    · simpa using congrArg Option.isSome (a.store ρ l)
    · rfl
  | carried ρ' g x' m =>
    have : (f.held j g ρ' x').map (·.1) = (f'.held j g ρ' x').map (·.1) := by
      unfold Func.held; rw [a.passed]; split_ifs
      exacts [a.used j g ρ' x', rfl]
    simp only
    cases h : f.held j g ρ' x' <;> cases h' : f'.held j g ρ' x' <;> simp only [h, h', Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at this ⊢
    simp only [Option.bind_some, this]; split_ifs <;> rfl
  | _ => rfl
theorem veiled_getD (a : Funcs C' f f') (rid) (D : F.setting.Record) : veiled C' ((f.records rid).getD D) = veiled C' ((f'.records rid).getD D) := by
  have := a.records rid
  cases h : f.records rid <;> cases h' : f'.records rid <;> simp_all
theorem next_bare {x y : F.Stage} (e : bare x = bare y) (o : F.Order) : (x.next o).map bare = (y.next o).map bare := by
  cases x <;> cases y <;> simp only [bare, reduceCtorEq, Stage.listed.injEq, Stage.opened.injEq, Stage.second.injEq, Stage.stored.injEq] at e <;>
    cases o <;> simp only [Stage.next, Option.map_none, Option.map_some]
  all_goals first | (obtain ⟨rfl, -, rfl⟩ := e; split_ifs <;> rfl) | (subst e; rfl)
theorem next_cases {x y : F.Stage} {o : F.Order} (e : x.next o = some y) :
    (x = .idle ∧ o = .first ∧ y = .joined) ∨ (o ≠ .first ∧ ((∃ l o₁, y = .second l o₁) ∨ y = x ∧ ∃ k, x = .stored k)) := by
  cases x <;> cases o <;> simp only [Stage.next, reduceCtorEq] at e
  all_goals first | (cases e; simp; done) | (split_ifs at e; cases e; simp)
theorem not_leads {row j} (hj : j ∈ C') : ¬ Leads F C' row j := fun h => (mem_sdiff.1 (mem_of_min h)).2 hj
theorem Masked.eq {s j μ b} {x y : F.setting.Priv} (h : Masked C' s j μ b x y) (hj : j ∈ C') : x = y := by
  simp only [Masked, not_leads hj, if_false, Int.cast_zero, add_zero] at h
  exact Prod.ext (Prod.ext (funext fun i => (h.1 i).1.symm) (funext fun k => (h.2 k).1)) (Prod.ext (funext fun i => (h.1 i).2.symm) (funext fun k => (h.2 k).2))
theorem early_at {h : F.Home} (e : Early h) {j y r} (h₁ : ∀ l a b z, y ≠ .listed l a b z) (h₂ : ∀ k, y = .stored (some k) → h.stage j = y) :
    Early { h.at j y with runs := r } := by
  refine ⟨e.1, fun i => ?_⟩
  by_cases hi : i = j
  · subst hi
    simp only [Home.at, update_self]
    exact ⟨fun l a b z w => (h₁ l a b z w).elim, fun k w => (e.2 i).2 k ((h₂ k w).trans w)⟩
  · simpa only [Home.at, update_of_ne hi] using e.2 i
end

namespace Case
variable {c : Case} {j : c.p.Party} {x : c.F.Order × (c.p.Party → c.F.Dg)} {n n' : c.F.Stage} {a a' : c.F.setting.Priv} {u v : c.St} {μ b : Sums}
/-- A start fails on both sides with the same change, or is taken on both. -/
theorem started_cases (h : Funcs c.C' u.2 v.2) :
    (∀ n a n' a', c.started j x n a u = (none, u) ∧ c.started j x n' a' v = (none, v)) ∨
    (∀ n a n' a', c.started j x n a u = (none, u.1, { u.2 with salts := u.2.salts.spend j }) ∧ c.started j x n' a' v = (none, v.1, { v.2 with salts := v.2.salts.spend j })) ∨
    (u.2.salts.newest j).isSome ∧ ∃ rid B B' D, B = (u.2.records rid).getD D ∧ B' = (v.2.records rid).getD D ∧ D.first = none ∧ (∀ i, D.priv i = none) ∧ B.x = .inl x ∧ ∀ n a n' a',
      c.started j x n a u = (some (rid, u.2.salts.count j), { u.1.at j n with runs := put (G := c.F.setting) u.1.runs j (u.1.salts j) (some x.1) }, joinedAt u.2 j rid B a) ∧
      c.started j x n' a' v = (some (rid, v.2.salts.count j), { v.1.at j n' with runs := put (G := c.F.setting) v.1.runs j (v.1.salts j) (some x.1) }, joinedAt v.2 j rid B' a') := by
  unfold started
  cases c.X.profile (.inl x) with
  | none => exact .inl fun _ _ _ _ => ⟨rfl, rfl⟩
  | some y =>
    have t : (u.2.salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j u.2.store (u.2.held j) ρ w).isSome) ↔
        v.2.salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j v.2.store (v.2.held j) ρ w).isSome := by simp only [h.salts, given_iff h]
    obtain ⟨e₁, -, -, e₂⟩ := veiled_eq (veiled_getD h (c.prime (.name (.inl x))) { x := .inl x, prog := y.prog })
    have flip {β : Type} {o o' : Option β} (e : o.isSome = o'.isSome) : o = none ↔ o' = none := by cases o <;> cases o' <;> simp_all
    have e₃ := flip (e₂ j)
    by_cases h₁ : u.2.salts.newest j = some (y.salt j) ∧ ∀ ρ w, (y.prog.given j u.2.store (u.2.held j) ρ w).isSome
    · simp only [if_pos h₁, if_pos (t.1 h₁)]
      by_cases h₂ : ((u.2.records (c.prime (.name (.inl x)))).getD { x := .inl x, prog := y.prog }).x = .inl x ∧
          ((u.2.records (c.prime (.name (.inl x)))).getD { x := .inl x, prog := y.prog }).priv j = none
      · exact .inr (.inr ⟨by rw [h₁.1]; rfl, _, _, _, _, rfl, rfl, rfl, fun _ => rfl, h₂.1, fun _ _ _ _ => ⟨if_pos h₂, if_pos ⟨e₁ ▸ h₂.1, e₃.1 h₂.2⟩⟩⟩)
      · exact .inr (.inl fun _ _ _ _ => ⟨if_neg h₂, if_neg fun z => h₂ ⟨e₁.trans z.1, e₃.2 z.2⟩⟩)
    · exact .inl fun _ _ _ _ => ⟨if_neg h₁, if_neg fun z => h₁ (t.2 z)⟩
theorem alike_spend (h : Alike c.C' c.key.2 μ b u v) :
    Alike c.C' c.key.2 μ b (u.1, { u.2 with salts := u.2.salts.spend j }) (v.1, { v.2 with salts := v.2.salts.spend j }) :=
  h.kept h.homes ⟨h.funcs.ready, by simp only [h.funcs.salts], h.funcs.joined, h.funcs.passed, h.funcs.records, h.funcs.store, h.funcs.made, h.funcs.used,
    h.funcs.known⟩ rfl rfl rfl rfl
theorem alike_join (h : Alike c.C' c.key.2 μ b u v) {rid B B'} {D : c.F.setting.Record} (hB : B = (u.2.records rid).getD D) (hB' : B' = (v.2.records rid).getD D)
    (d₁ : D.first = none) (d₂ : ∀ i, D.priv i = none) (hx : B.x = .inl x) (e : bare n = bare n') (m : x.1 = .first → Masked c.C' c.key.2 j μ b a a') (k : j ∈ c.C' → a = a') :
    Alike c.C' c.key.2 μ b ({ u.1.at j n with runs := put (G := c.F.setting) u.1.runs j (u.1.salts j) (some x.1) }, joinedAt u.2 j rid B a)
      ({ v.1.at j n' with runs := put (G := c.F.setting) v.1.runs j (v.1.salts j) (some x.1) }, joinedAt v.2 j rid B' a') := by
  have tw : veiled c.C' B = veiled c.C' B' := hB ▸ hB' ▸ veiled_getD h.funcs rid D
  refine h.still ⟨h.homes.salts, by simp only [h.homes.runs, h.homes.salts], h.homes.seeded, h.homes.split, h.homes.book, h.homes.desk, fun i => ?_⟩
    ⟨h.funcs.ready, by simp only [joinedAt, h.funcs.salts], by simp only [joinedAt, h.funcs.salts, h.funcs.joined], h.funcs.passed, fun r => ?_, h.funcs.store,
      h.funcs.made, h.funcs.used, h.funcs.known⟩ rfl rfl (fun o g ⟨r, E, y, hr, ex, hf⟩ => ?_) fun r E E' y i z z' hr hr' ex hz hz' => ?_
  · by_cases hi : i = j
    · subst hi; simpa only [Home.at, update_self] using e
    · simpa only [Home.at, update_of_ne hi] using h.homes.stage i
  · by_cases hr : r = rid
    · subst hr
      simp only [joinedAt, update_self, Option.map_some, Option.some.injEq]
      obtain ⟨t₁, t₂, t₃, -⟩ := veiled_eq tw
      have t₄ (i) := congrArg (fun E : c.F.setting.Record => E.priv i) tw
      simp only [veiled] at t₄ ⊢
      rw [t₁, t₂, t₃]; congr 1; funext i
      by_cases hi : i = j
      · subst hi; simp only [update_self, Option.map_some]; split_ifs with hc; exacts [by rw [k hc], rfl]
      · simpa only [update_of_ne hi] using t₄ i
    · simpa only [joinedAt, update_of_ne hr] using h.funcs.records r
  · by_cases e' : r = rid
    · subst e'
      simp only [joinedAt, update_self, Option.some.injEq] at hr; subst hr
      cases w : u.2.records r with
      | none => rw [w] at hB; subst hB; exact absurd (d₁.symm.trans hf) nofun
      | some E => rw [w] at hB; subst hB; exact ⟨r, _, y, w, ex, hf⟩
    · exact ⟨r, E, y, by simpa only [joinedAt, update_of_ne e'] using hr, ex, hf⟩
  · by_cases e' : r = rid
    · subst e'
      simp only [joinedAt, update_self, Option.some.injEq] at hr hr'; subst hr hr'
      by_cases hi : i = j
      · subst hi
        simp only [update_self, Option.some.injEq] at hz hz'; subst hz hz'
        exact m (congrArg Prod.fst (Sum.inl.inj (hx.symm.trans ex)))
      · simp only [update_of_ne hi] at hz hz'
        cases w : u.2.records r with
        | none => rw [w] at hB; subst hB; exact absurd ((d₂ i).symm.trans hz) nofun
        | some E =>
          cases w' : v.2.records r with
          | none => rw [w'] at hB'; subst hB'; exact absurd ((d₂ i).symm.trans hz') nofun
          | some E' => rw [w] at hB; rw [w'] at hB'; subst hB hB'; exact h.masks r _ _ y i z z' w w' ex hz hz'
    · exact h.masks r E E' y i z z' (by simpa only [joinedAt, update_of_ne e'] using hr) (by simpa only [joinedAt, update_of_ne e'] using hr') ex hz hz'
theorem idle_at {h : c.F.Home} {r} (hn : n ≠ .idle) (i) (e : ({ h.at j n with runs := r } : c.F.Home).stage i = .idle) : h.stage i = .idle := by
  by_cases hi : i = j
  · subst hi; simp only [Home.at, update_self] at e; exact (hn e).elim
  · simpa only [Home.at, update_of_ne hi] using e
end Case

end LargeTables.Run.Blank
