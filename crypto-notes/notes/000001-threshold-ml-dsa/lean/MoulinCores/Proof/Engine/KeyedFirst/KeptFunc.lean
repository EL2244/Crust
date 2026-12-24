import MoulinCores.Proof.Engine.Keyed.Func

/-! # Requests, programs and named streams at the functionality -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinCores.Run.Follow
open Common Finset Function Classical SeedEngine SeedEngine.Setting
variable {G : Setting} [G.Chosen] (X : G.Profile) {M : G.Program → G.Matching}

/-- A record holds the request of its name, a run that went on notes the program of its record, and streams are named before a salt. -/
structure Deep (f : G.Func) : Prop where
  req : ∀ rid B, f.records rid = some B → X.parse B.x = some B.req ∧ f.known ≠ none
  going : ∀ j m rid r, f.stand j m = .going rid r → ∃ B, f.records rid = some B ∧ f.went j m = some (B.req.prog, rid)
  passed : ∀ j m out, f.stand j m = .passed out → ∃ rid B y, f.records rid = some B ∧ f.went j m = some (B.req.prog, rid) ∧ B.first = some (out.digest, y)
  salt : ∀ j, f.salt j ≠ none → f.known ≠ none
/-- Records keep their requests and first passes. -/
def Grows (f f' : G.Func) : Prop := ∀ rid B, f.records rid = some B → ∃ B', f'.records rid = some B' ∧ B'.x = B.x ∧ B'.req = B.req ∧ ∀ y, B.first = some y → B'.first = some y
/-- The named streams after a call. -/
def fixing (k : Option (G.Program → G.Dg → G.Sets → G.Stream)) : G.Both → Option (G.Program → G.Dg → G.Sets → G.Stream)
  | .inr (.fix k') => some (k.getD k') | _ => k
variable {X} {f f' : G.Func}
theorem Grows.refl (f : G.Func) : Grows f f := fun _ B e => ⟨B, e, rfl, rfl, fun _ h => h⟩
theorem Grows.note {rid B B'} (e : f.records rid = some B) (a : B'.x = B.x) (b : B'.req = B.req) (c : ∀ y, B.first = some y → B'.first = some y)
    (r : f'.records = update f.records rid (some B')) : Grows f f' := fun k B₀ z => by
  rw [r]
  by_cases w : k = rid
  · subst w; cases e.symm.trans z; exact ⟨B', update_self .., a, b, c⟩
  · exact ⟨B₀, (update_of_ne w ..).trans z, rfl, rfl, fun _ h => h⟩
/-- A step that sets at most one record and the state of one run. -/
theorem Deep.move (h : Deep X f) (g : Grows f f') (k : f.known ≠ none → f'.known ≠ none)
    (new : ∀ rid B, f'.records rid = some B → (∃ B₀, f.records rid = some B₀) ∨ X.parse B.x = some B.req ∧ f'.known ≠ none)
    (salt : ∀ j, f'.salt j ≠ none → f.salt j ≠ none ∨ f'.known ≠ none)
    (stand : ∀ j m, (f'.stand j m = f.stand j m ∧ f'.went j m = f.went j m) ∨
      (∀ rid r, f'.stand j m = .going rid r → ∃ B, f'.records rid = some B ∧ f'.went j m = some (B.req.prog, rid)) ∧
      ∀ out, f'.stand j m = .passed out → ∃ rid B y, f'.records rid = some B ∧ f'.went j m = some (B.req.prog, rid) ∧ B.first = some (out.digest, y)) :
    Deep X f' := by
  refine ⟨fun rid B e => (new rid B e).elim (fun ⟨B₀, e₀⟩ => ?_) id, fun j m rid r e => (stand j m).elim (fun z => ?_) fun z => z.1 rid r e,
    fun j m out e => (stand j m).elim (fun z => ?_) fun z => z.2 out e, fun j e => (salt j e).elim (fun z => k (h.salt j z)) id⟩
  · obtain ⟨B', e', a, b, -⟩ := g rid B₀ e₀
    cases e.symm.trans e'
    exact ⟨a ▸ b ▸ (h.req _ _ e₀).1, k (h.req _ _ e₀).2⟩
  · obtain ⟨B, a, b⟩ := h.going j m rid r (z.1 ▸ e)
    obtain ⟨B', a', -, c, -⟩ := g _ _ a
    exact ⟨B', a', c ▸ z.2.trans b⟩
  · obtain ⟨rid, B, y, a, b, d⟩ := h.passed j m out (z.1 ▸ e)
    obtain ⟨B', a', -, c, d'⟩ := g _ _ a
    exact ⟨rid, B', y, a', c ▸ z.2.trans b, d' _ d⟩
theorem Deep.same (h : Deep X f) (e₁ : f'.records = f.records) (e₂ : f'.stand = f.stand) (e₃ : f'.went = f.went) (k : f.known ≠ none → f'.known ≠ none)
    (salt : ∀ j, f'.salt j ≠ none → f.salt j ≠ none ∨ f'.known ≠ none) : Deep X f' ∧ Grows f f' :=
  have g : Grows f f' := fun _ B e => ⟨B, e₁ ▸ e, rfl, rfl, fun _ h => h⟩
  ⟨h.move g k (fun _ B e => .inl ⟨B, e₁ ▸ e⟩) salt fun _ _ => .inl ⟨by rw [e₂], by rw [e₃]⟩, g⟩
theorem Deep.note (h : Deep X f) {rid B B'} (e : f.records rid = some B) (a : B'.x = B.x) (b : B'.req = B.req) (c : ∀ y, B.first = some y → B'.first = some y)
    (r : f'.records = update f.records rid (some B')) (k : f'.known = f.known) (salt : f'.salt = f.salt) {j m s} (e₂ : f'.stand = put f.stand j m s)
    (e₃ : f'.went = f.went) (x : f.went j m = some (B.req.prog, rid)) (hs : (∃ n, s = .going rid n) ∨ ∃ out y, s = .passed out ∧ B'.first = some (out.digest, y)) :
    Deep X f' ∧ Grows f f' := by
  have g := Grows.note e a b c r
  have at' : f'.records rid = some B' := r ▸ update_self ..
  refine ⟨h.move g (k ▸ id) (fun q B₁ z => .inl ?_) (fun _ z => .inl (salt ▸ z)) fun l n => ?_, g⟩
  · by_cases w : q = rid
    exacts [⟨B, w ▸ e⟩, ⟨B₁, (update_of_ne w ..).symm.trans (r ▸ z)⟩]
  · rw [e₂, e₃, put_apply]
    split_ifs with w
    · obtain ⟨rfl, rfl⟩ := w
      rcases hs with ⟨n', rfl⟩ | ⟨out, y, rfl, z⟩
      · exact .inr ⟨(by rintro _ _ ⟨⟩; exact ⟨B', at', b ▸ x⟩), nofun⟩
      · exact .inr ⟨nofun, by rintro _ ⟨⟩; exact ⟨rid, B', y, at', b ▸ x, z⟩⟩
    · exact .inl ⟨rfl, rfl⟩
theorem Deep.noted (h : Deep X f) {rid B} (e : f.records rid = some B) (B' : G.Record) (a : B'.x = B.x) (b : B'.req = B.req) (c : B'.first = B.first) :
    Deep X (f.note rid B') ∧ Grows f (f.note rid B') := by
  have g : Grows f (f.note rid B') := .note e a b (fun _ z => c ▸ z) rfl
  refine ⟨h.move g id (fun q B₁ z => .inl ?_) (fun _ z => .inl z) fun _ _ => .inl ⟨rfl, rfl⟩, g⟩
  by_cases w : q = rid
  exacts [⟨B, w ▸ e⟩, ⟨B₁, (update_of_ne w ..).symm.trans z⟩]
theorem Deep.over (h : Deep X f) (j m) : Deep X { f with stand := put f.stand j m .over } ∧ Grows f { f with stand := put f.stand j m .over } := by
  refine ⟨h.move (.refl f) id (fun _ B e => .inl ⟨B, e⟩) (fun _ z => .inl z) fun l n => ?_, .refl f⟩
  dsimp only
  rw [put_apply]
  split_ifs
  exacts [.inr ⟨nofun, nofun⟩, .inl ⟨rfl, rfl⟩]

variable {u : G.Func × G.oracle.σ}
/-- A start that is taken has a record. -/
theorem deep_start (h : Deep X u.1) {j x v r} (hr : r ∈ ((func X M).answer (.inl (.start j x v)) u).support) :
    (Deep X r.2.1 ∧ Grows u.1 r.2.1) ∧ r.2.1.known = u.1.known ∧ ∀ y, r.1 = some y → ∃ B, r.2.1.records y.1 = some B ∧ B.x = x := by
  have hr := mem_answer hr
  simp only [user] at hr
  obtain ⟨a, f, T⟩ := r
  split at hr
  · cases mem_lawWith_pure.1 hr; exact ⟨⟨h, .refl _⟩, rfl, nofun⟩
  rename_i y parse
  split_ifs at hr with fits
  swap
  · cases mem_lawWith_pure.1 hr; exact ⟨⟨h, .refl _⟩, rfl, nofun⟩
  obtain ⟨⟨rid, T'⟩, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨e, rfl⟩ := Prod.mk.inj (mem_lawWith_pure.1 hr)
  dsimp only at e
  have less (l) (z : update u.1.salt j none l ≠ none) : u.1.salt l ≠ none := by by_cases w : l = j <;> simp_all
  split_ifs at e with ok
  swap
  · cases e; exact ⟨h.same rfl rfl rfl id fun l z => .inl (less l z), rfl, nofun⟩
  have known : u.1.known ≠ none := h.salt j (by rw [fits.2.1]; nofun)
  generalize hB : (u.1.records rid).getD _ = B at e ok
  cases e
  have g : Grows u.1 { ({ u.1 with salt := update u.1.salt j .none } : G.Func).note rid { B with priv := update B.priv j (some v) } with
      stand := put u.1.stand j (u.1.count j) (.joined rid) } := fun q B₀ z => by
    by_cases w : q = rid
    · subst w
      obtain rfl : B₀ = B := by rw [z] at hB; exact hB
      exact ⟨{ B₀ with priv := update B₀.priv j (some v) }, by simp only [Func.note, update_self], rfl, rfl, fun _ h => h⟩
    · exact ⟨B₀, (update_of_ne w ..).trans z, rfl, rfl, fun _ h => h⟩
  refine ⟨⟨h.move g id (fun q B₁ z => ?_) (fun l z => .inl (less l z)) fun l n => ?_, g⟩, rfl,
    by rintro _ ⟨⟩; exact ⟨{ B with priv := update B.priv j (some v) }, by simp only [Func.note, update_self], ok.1⟩⟩
  · by_cases w : q = rid
    · subst w
      simp only [Func.note, update_self] at z
      cases z
      rcases z : u.1.records q with _ | B₀ <;> rw [z] at hB <;> cases hB
      exacts [.inr ⟨parse, known⟩, .inl ⟨_, rfl⟩]
    · exact .inl ⟨B₁, (update_of_ne w ..).symm.trans z⟩
  · dsimp only
    rw [put_apply]
    split_ifs
    exacts [.inr ⟨nofun, nofun⟩, .inl ⟨rfl, rfl⟩]
theorem deep_judge (h : Deep X u.1) {j m o r} (hr : r ∈ ((func X M).answer (.inr (.judge j m o)) u).support) :
    (Deep X r.2.1 ∧ Grows u.1 r.2.1) ∧ r.2.1.known = u.1.known := by
  have hr := mem_lawWith_pure.1 (mem_answer hr)
  obtain ⟨a, f, T⟩ := r
  replace hr := (Prod.mk.inj (Prod.mk.inj hr).1).2
  dsimp only at hr ⊢
  subst hr
  split
  · next rid n g v got y hs =>
    split
    · next B hB =>
      split
      · split_ifs with ok
        · obtain ⟨B₀, e, went⟩ := h.going _ _ _ _ hs
          cases hB.symm.trans e
          refine ⟨h.note hB (B' := { B with first := some (g, (B.first.map (·.2)).getD y) }) rfl rfl (fun z w => ?_) rfl rfl rfl rfl rfl
            went (.inr ⟨_, _, rfl, rfl⟩), rfl⟩
          have := ok.2
          rw [w] at this ⊢
          cases this; rfl
        · exact ⟨h.over j m, rfl⟩
      · exact ⟨h.over j m, rfl⟩
    · exact ⟨h.over j m, rfl⟩
  · exact ⟨h.over j m, rfl⟩
  · exact ⟨h.over j m, rfl⟩
  · exact ⟨⟨h, .refl _⟩, rfl⟩
/-- **Each call keeps the invariant.** -/
theorem Deep.step (h : Deep X u.1) {c r} (hr : r ∈ ((func X M).answer c u).support) : (Deep X r.2.1 ∧ Grows u.1 r.2.1) ∧ r.2.1.known = fixing u.1.known c := by
  rcases c with (_ | i | _ | _ | _ | _) | (z | _ | _ | ⟨i, n⟩ | ⟨rid, e⟩ | _ | ⟨i, n, e, o⟩ | rid | _)
  case inl.start => exact ⟨(deep_start h hr).1, (deep_start h hr).2.1⟩
  case inr.judge => exact deep_judge h hr
  all_goals replace hr := mem_answer hr; obtain ⟨a, f, T⟩ := r; obtain ⟨f₀, T₀⟩ := u; simp only [user, adversary] at hr
  case inl.draw =>
    split_ifs at hr with w
    · obtain ⟨⟨b, T'⟩, -, e⟩ := mem_lawWith_map.1 hr
      cases e
      exact ⟨h.same rfl rfl rfl id fun _ _ => .inr (Option.isSome_iff_ne_none.1 w.2), rfl⟩
    · cases mem_lawWith_pure.1 hr; exact ⟨⟨h, .refl _⟩, rfl⟩
  case inr.hash =>
    obtain ⟨⟨b, T'⟩, -, e⟩ := mem_lawWith_map.1 hr
    cases e; exact ⟨⟨h, .refl _⟩, rfl⟩
  case inr.fix => cases mem_lawWith_pure.1 hr; exact ⟨h.same rfl rfl rfl (fun _ => nofun) fun _ z => .inl z, rfl⟩
  case inr.go =>
    cases mem_lawWith_pure.1 hr
    dsimp only
    split
    · next rid hs =>
      split
      · next B hB =>
        split_ifs
        · refine ⟨⟨h.move (.refl _) id (fun _ B e => .inl ⟨B, e⟩) (fun _ z => .inl z) fun l k => ?_, .refl _⟩, rfl⟩
          dsimp only
          rw [put_apply, put_apply]
          split_ifs
          exacts [.inr ⟨(by rintro _ _ ⟨⟩; exact ⟨B, hB, rfl⟩), nofun⟩, .inl ⟨rfl, rfl⟩]
        · exact ⟨⟨h, .refl _⟩, rfl⟩
      · exact ⟨⟨h, .refl _⟩, rfl⟩
    · exact ⟨⟨h, .refl _⟩, rfl⟩
  case inr.name =>
    cases mem_lawWith_pure.1 hr
    dsimp only
    split
    · next B hB =>
      split_ifs
      · exact ⟨h.noted hB _ rfl rfl rfl, rfl⟩
      · exact ⟨⟨h, .refl _⟩, rfl⟩
    · exact ⟨⟨h, .refl _⟩, rfl⟩
  case inr.enter =>
    repeat' split at hr
    any_goals (cases mem_lawWith_pure.1 hr; exact ⟨⟨h, .refl _⟩, rfl⟩)
    rename_i rid n' _ hs _ _ B hB _ _ _ _
    obtain ⟨⟨b, T'⟩, -, e⟩ := mem_lawWith_map.1 hr
    cases e
    obtain ⟨B₀, e, went⟩ := h.going _ _ _ _ hs
    cases hB.symm.trans e
    refine ⟨h.note hB (B' := ?_) ?_ ?_ (fun _ z => ?_) ?_ rfl rfl rfl rfl went (.inl ⟨_, rfl⟩), rfl⟩
    rotate_right
    · rfl
    all_goals first | rfl | exact z
  case inr.spoil =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (mem_lawWith_pure.1 hr)
    split at e
    · next B hB =>
      split_ifs at e <;> cases e
      exacts [⟨h.noted hB _ rfl rfl rfl, rfl⟩, ⟨⟨h, .refl _⟩, rfl⟩]
    · cases e; exact ⟨⟨h, .refl _⟩, rfl⟩
  all_goals cases mem_lawWith_pure.1 hr; exact ⟨h.same rfl rfl rfl id fun _ z => .inl z, rfl⟩
theorem deep_first {u} (hu : u ∈ (func X M).start.support) : Deep X u.1 ∧ u.1.known = none := by
  obtain ⟨g, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  exact ⟨⟨nofun, nofun, nofun, fun _ h => absurd rfl h⟩, rfl⟩

end MoulinCores.Run.Follow
