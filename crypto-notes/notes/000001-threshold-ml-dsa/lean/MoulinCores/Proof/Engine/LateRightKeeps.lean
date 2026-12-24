import MoulinCores.Proof.Engine.Unread

/-! # The translator's copy: an invariant on names and runs -/
noncomputable section
namespace MoulinCores.Run.LateRight
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}

/-- How a call on the side of the adversary moves records and runs. -/
structure Moves (f f' : (F.setting C C').Func) : Prop where
  records : ∀ rid, (f'.records rid).map (·.x) = (f.records rid).map (·.x)
  (count : f'.count = f.count) (salt : f'.salt = f.salt) (born : ∀ rid, Unread.Born f rid → Unread.Born f' rid)
  stand : ∀ j m, f'.stand j m = f.stand j m ∨ f'.stand j m = .over ∨ ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧
    ((∃ r, f'.stand j m = .going rid r) ∨ (∃ out, f'.stand j m = .passed out) ∧ Unread.Born f rid)
theorem Moves.refl (f : (F.setting C C').Func) : Moves f f := ⟨fun _ => rfl, rfl, rfl, fun _ => id, fun _ _ => .inl rfl⟩
theorem map_update {f : (F.setting C C').Func} {rid B B'} (hB : f.records rid = some B) (hx : B'.x = B.x) (rid') :
    (update f.records rid (some B') rid').map (·.x) = (f.records rid').map (·.x) := by
  by_cases a : rid' = rid
  · subst a; rw [update_self, hB]; exact congrArg some hx
  · rw [update_of_ne a]
theorem put_at {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  unfold Setting.put
  by_cases a : j = i
  · subst a; by_cases c : m = n <;> simp [c]
  · simp [a]
theorem put_stand {f : (F.setting C C').Func} {i n b} (h : b = .over ∨ ∃ rid, (f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) ∧
    ((∃ r, b = .going rid r) ∨ (∃ out, b = .passed out) ∧ Unread.Born f rid)) (j m) : put f.stand i n b j m = f.stand j m ∨ put f.stand i n b j m = .over ∨
    ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧ 
      ((∃ r, put f.stand i n b j m = .going rid r) ∨ (∃ out, put f.stand i n b j m = .passed out) ∧ Unread.Born f rid) := by
  rw [put_at]
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c; exact .inr h
  · exact .inl rfl
theorem adversary_moves (g : Given X) {f} (h : Inv X f) (z) (hz : ¬ FirstTerms f z) :
    Leaves (fun r => Kept X f r.2 ∧ Moves f r.2) (adversary X.matching z f) := by
  have both {P P' : _ → Prop} {x : Prog (F.setting C C').Hash (Hash.Ans _) (Adv.Ans _ z × (F.setting C C').Func)} (a : Leaves P x)
      (b : Leaves (fun r => P r → P' r) x) : Leaves (fun r => P r ∧ P' r) x := by
    induction x with
    | ret _ => exact ⟨a, b a⟩
    | draw _ _ ih => exact fun y => ih y (a y) (b y)
    | ask _ _ ih => exact fun y => ih y (a y) (b y)
  refine both (adversary_kept g h z hz) ?_
  have fail (i n) : Moves f { f with stand := put f.stand i n .over } := ⟨fun _ => rfl, rfl, rfl, fun _ => id, put_stand (.inl rfl)⟩
  cases z with
  | hash z => exact leaves_map (leaves_all _ fun _ _ => .refl f)
  | fix k => exact fun _ => ⟨fun _ => rfl, rfl, rfl, fun _ => id, fun _ _ => .inl rfl⟩
  | points => exact fun _ => .refl f
  | «show» rid places => exact fun _ => .refl f
  | go i n =>
    show Kept X f _ → Moves f _
    split
    · split
      · rename_i rid hs _ B hB
        split_ifs
        · exact fun _ => ⟨fun _ => rfl, rfl, rfl, fun _ => id, put_stand (.inr ⟨rid, .inl hs, .inl ⟨1, rfl⟩⟩)⟩
        · exact fun _ => .refl f
      · exact fun _ => .refl f
    · exact fun _ => .refl f
  | name rid e =>
    show Kept X f _ → Moves f _
    split
    · rename_i B hB
      split_ifs
      · exact fun k => ⟨map_update hB rfl, rfl, rfl, fun r => (k.2.2 r).2, fun _ _ => .inl rfl⟩
      · exact fun _ => .refl f
    · exact fun _ => .refl f
  | spoil rid =>
    show Kept X f (Prod.snd _) → Moves f (Prod.snd _)
    split
    · rename_i B hB
      split_ifs
      · exact fun k => ⟨map_update hB rfl, rfl, rfl, fun r => (k.2.2 r).2, fun _ _ => .inl rfl⟩
      · exact fun _ => .refl f
    · exact fun _ => .refl f
  | enter i n e offset =>
    simp only [adversary]
    split
    · rename_i rid r y hs hy
      split
      · rename_i B hB
        split
        · split_ifs
          · exact leaves_map (leaves_all _ fun u k => ⟨map_update hB rfl, rfl, rfl, fun r => (k.2.2 r).2,
              put_stand (.inr ⟨rid, .inr ⟨r, hs⟩, .inl ⟨_, rfl⟩⟩)⟩)
          · exact fun _ => .refl f
        · exact fun _ => .refl f
      · exact fun _ => .refl f
    · exact fun _ => .refl f
  | judge i n o =>
    show Kept X f _ → Moves f _
    dsimp only
    split
    · rename_i rid r _ _ _ _ hs
      split
      · rename_i B hB
        split
        · split_ifs with c
          · refine fun k => ⟨map_update hB rfl, rfl, rfl, fun r => (k.2.2 r).2, put_stand (.inr ⟨rid, .inr ⟨r, hs⟩, .inr ⟨⟨_, rfl⟩, by_contra fun b => ?_⟩⟩)⟩
            obtain ⟨-, o, hx, -, hr⟩ := h.records rid B hB
            obtain ⟨B', hB', hj⟩ := h.going i n rid r hs
            obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
            exact not_allows g hr (unborn hB hx hj b).1 (unborn hB hx hj b).2 _ _ _ c.1
          · exact fun _ => fail i n
        · exact fun _ => fail i n
      · exact fun _ => fail i n
    · exact fun _ => fail i n
    · exact fun _ => fail i n
    · exact fun _ => .refl f

theorem adv_moves (g : Given X) {f} (h : Inv X f) (z) (hz : ¬ FirstTerms f z) : Leaves (fun r => Kept X f r.2 ∧ Moves f r.2) (adv X z f) := by
  rcases adv_form (X := X) z f with e | ⟨-, t, e⟩ <;> rw [e]
  · exact adversary_moves g h z hz
  · exact leaves_map (leaves_mono (adversary_moves g (h.hid t) z (by cases z <;> exact hz)) fun _ a =>
      ⟨⟨a.1.1.hid _, rfl, a.1.2.2⟩, a.2.1, a.2.2, a.2.3, a.2.4, a.2.5⟩)

/-- The run in this state belongs to the request `o`. -/
def On (f : (F.setting C C').Func) (o : F.Order) : (F.setting C C').Stand → Prop
  | .joined rid | .going rid _ => (f.records rid).map (·.x) = some (.inl o)
  | .passed _ => ∃ rid, (f.records rid).map (·.x) = some (.inl o) ∧ Unread.Born f rid
  | _ => True
/-- The invariant of the copy. -/
structure Good (X : F.Rules C C') (c : F.Copy C C') : Prop where
  inv : Inv X c.func
  named : ∀ n rid, c.name n = some rid → ∃ o, c.orders[n]? = some o ∧ (c.func.records rid).map (·.x) = some (.inl o)
  salts : c.salts = c.func.count
  fresh : ∀ j m n, c.runs j m = some n → m < c.func.count j ∨ m = c.func.count j ∧ c.func.salt j = none
  runs : ∀ j m n, c.runs j m = some n → ∃ o, c.orders[n]? = some o ∧ On c.func o (c.func.stand j m)
theorem On.mono {f f' : (F.setting C C').Func} {o y} (h : On f o y)
    (r : ∀ rid, (f.records rid).map (·.x) = some (.inl o) → (f'.records rid).map (·.x) = some (.inl o))
    (b : ∀ rid, Unread.Born f rid → Unread.Born f' rid) : On f' o y := by
  cases y with
  | joined rid => exact r rid h
  | going rid _ => exact r rid h
  | passed _ => exact h.imp fun rid c => ⟨r rid c.1, b rid c.2⟩
  | _ => trivial
/-- The front changes in its desk alone, and the functionality moves. -/
theorem Good.moves {c c' : F.Copy C C'} (h : Good X c) (i : Inv X c'.func) (m : Moves c.func c'.func) (name : c'.name = c.name)
    (orders : c'.orders = c.orders) (salts : c'.salts = c.salts) (runs : c'.runs = c.runs) : Good X c' := by
  refine ⟨i, fun n rid e => ?_, by rw [salts, m.count, h.salts], fun j k n e => ?_, fun j k n e => ?_⟩
  · rw [orders, m.records]; exact h.named n rid (name ▸ e)
  · rw [m.count, m.salt]; exact h.fresh j k n (runs ▸ e)
  · obtain ⟨o, a, b⟩ := h.runs j k n (runs ▸ e)
    refine ⟨o, orders ▸ a, ?_⟩
    rcases m.stand j k with d | d | ⟨rid, d, d'⟩
    · rw [d]; exact b.mono (fun rid => (m.records rid).trans) m.born
    · rw [d]; trivial
    · have x : (c'.func.records rid).map (·.x) = some (.inl o) := by
        rw [m.records]; rcases d with d | ⟨r, d⟩ <;> rw [d] at b <;> exact b
      rcases d' with ⟨r, d'⟩ | ⟨⟨out, d'⟩, e'⟩ <;> rw [d']
      exacts [x, ⟨rid, x, m.born rid e'⟩]

end MoulinCores.Run.LateRight
