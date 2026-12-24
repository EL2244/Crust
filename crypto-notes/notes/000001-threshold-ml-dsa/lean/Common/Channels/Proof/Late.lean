import Common.Channels.Proof.LayerBase
/-! # An ideal commitment may get its value at the opening -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)
namespace Late
/-- The value `x` of an unopened commitment is the one that the opening will compute. -/
def Pend (s : Lay Γ) (u : Ix Γ → Part Γ) (c : ρ.Cx) (j : τ.Id) (x : Γ.W) : Prop := (s.loc j).used c ∧
  ∀ a h cm r, ρ.ctx a.1 = c → (s.loc j).own a = some (h, cm, r) → ∃ H st, u (.padD (a, h)) = .realD H st ∧
    ((st.2 j).isSome ∨ j ∉ H) ∧ x = Γ.enc ((st.2 j).getD 0 + s.side a j)
def Link (P : Γ.W → Prop) (o o' : Option (Γ.Com × Option Γ.W × Option Γ.Rnd)) : Prop := (o = none ∧ o' = none) ∨
  (∃ c x x' r, o = some (c, x, some r) ∧ o' = some (c, x', some r)) ∨
    ∃ c x, o = some (c, some x, none) ∧ o' = some (c, none, none) ∧ P x
theorem Link.mono {P P' : Γ.W → Prop} {o o'} (h : Link P o o') (m : ∀ x, P x → P' x) : Link P' o o' :=
  h.imp_right (.imp_right fun ⟨c, x, a, b, p⟩ => ⟨c, x, a, b, m x p⟩)
structure Inv (s : Lay Γ) (u u' : Ix Γ → Part Γ) : Prop where
  same : ∀ i, (∀ c j, i ≠ .com c j) → u i = u' i
  pads : ∀ v, ∃ H st, u (.padD v) = .realD H st
  coms : ∀ c j, ∃ T o o', u (.com c j) = .com false (T, o) ∧ u' (.com c j) = .com false (T, o') ∧ Link (Pend s u c j) o o'
  used : ∀ j a, ((s.loc j).own a).isSome → (s.loc j).used (ρ.ctx a.1)
variable {s s' : Lay Γ} {u u' : Ix Γ → Part Γ}
abbrev Rel (s : Lay Γ) {β : Type} (r r' : β × (Ix Γ → Part Γ)) : Prop := r.1 = r'.1 ∧ Inv s r.2 r'.2
/-- The instance of a commitment moves to linked states. -/
theorem Inv.com (i : Inv s u u') (c j T) {o o'} (l : Link (Pend s u c j) o o') :
    Inv s (update u (.com c j) (.com false (T, o))) (update u' (.com c j) (.com false (T, o'))) := by
  refine ⟨fun x hx => by rw [update_of_ne (hx c j), update_of_ne (hx c j), i.same x hx],
    fun v => by rw [update_of_ne (by simp)]; exact i.pads v, fun c' j' => ?_, i.used⟩
  have m (c₁ j₁ x) (p : Pend s u c₁ j₁ x) : Pend s (update u (.com c j) (.com false (T, o))) c₁ j₁ x :=
    ⟨p.1, fun a h cm r e o => by rw [update_of_ne (by simp)]; exact p.2 a h cm r e o⟩
  by_cases e : (Ix.com c' j' : Ix Γ) = .com c j
  · cases e; exact ⟨T, o, o', update_self .., update_self .., l.mono (m _ _)⟩
  · obtain ⟨T', a, b, h1, h2, h3⟩ := i.coms c' j'
    exact ⟨T', a, b, by rwa [update_of_ne e], by rwa [update_of_ne e], h3.mono (m _ _)⟩
/-- Another instance moves on both sides, and keeps the messages that are fixed. -/
theorem Inv.other (i : Inv s u u') {x : Ix Γ} (hx : ∀ c j, x ≠ .com c j) {p : Part Γ}
    (hp : ∀ v H st, x = .padD v → u x = .realD H st → ∃ st', p = .realD H st' ∧
      ∀ j, (st.2 j).isSome ∨ j ∉ H → st'.2 j = st.2 j) : Inv s (update u x p) (update u' x p) := by
  refine ⟨fun y hy => ?_, fun v => ?_, fun c j => ?_, i.used⟩
  · by_cases e : y = x
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, i.same y hy]
  · obtain ⟨H, st, h⟩ := i.pads v
    by_cases e : Ix.padD v = x
    · obtain ⟨st', e', -⟩ := hp v H st e.symm (e ▸ h)
      exact ⟨H, st', by rw [e, update_self, e']⟩
    · exact ⟨H, st, by rwa [update_of_ne e]⟩
  · obtain ⟨T, a, b, h1, h2, h3⟩ := i.coms c j
    refine ⟨T, a, b, by rwa [update_of_ne (hx c j).symm], by rwa [update_of_ne (hx c j).symm], h3.mono fun w p' =>
      ⟨p'.1, fun a h cm r e o => ?_⟩⟩
    obtain ⟨H, st, k1, k2, k3⟩ := p'.2 a h cm r e o
    by_cases e : Ix.padD (a, h) = x
    · obtain ⟨st', e', k⟩ := hp _ H st e.symm (e ▸ k1)
      exact ⟨H, st', by rw [e, update_self, e'], by rwa [k j k2], by rwa [k j k2]⟩
    · exact ⟨H, st, by rwa [update_of_ne e], k2, k3⟩
theorem Inv.congr (i : Inv s u u') (h : ∀ j, (s'.loc j).own = (s.loc j).own ∧ (s'.loc j).used = (s.loc j).used)
    (e : s'.side = s.side) : Inv s' u u' :=
  ⟨i.same, i.pads, fun c j => let ⟨T, a, b, h1, h2, h3⟩ := i.coms c j
    ⟨T, a, b, h1, h2, h3.mono fun x p => by unfold Pend at p ⊢; rwa [(h j).1, (h j).2, e]⟩,
    fun j a => by rw [(h j).1, (h j).2]; exact i.used j a⟩
/-- Calls that neither commit nor open. -/
def Safe : Ix Γ × Op Γ → Prop | (_, .com (.commit _)) | (_, .com (.reveal _)) => False | _ => True
theorem safe (x : Ix Γ × Op Γ) (u u') (hx : Safe x) (i : Inv s u u') : Cp (Rel s) (par part' x u) (par part' x u') := by
  obtain ⟨x, y⟩ := x
  by_cases hc : ∃ c j, x = .com c j
  · obtain ⟨c, j, rfl⟩ := hc
    obtain ⟨T, o, o', h1, h2, l⟩ := i.coms c j
    simp only [par, h1, h2]
    rcases y with y | y | (r | _ | _) | _
    case com.G =>
      simp only [part', Commit.host, PMF.map_comp]
      exact Cp.maps _ fun _ _ => ⟨rfl, i.com c j _ l⟩
    all_goals first | exact hx.elim | (simp only [part', PMF.pure_map]; exact Coupled.pure ⟨rfl, i.com c j T l⟩)
  · have hc' c j : x ≠ .com c j := fun e => hc ⟨c, j, e⟩
    simp only [par, ← i.same x hc']
    refine Cp.maps _ fun r hr => ⟨rfl, i.other hc' fun v H st e h => ?_⟩
    rw [h] at hr
    rcases y with y | (⟨k, δ⟩ | k) | y | _
    case padD.fix =>
      simp only [part', Pads.real] at hr
      split_ifs at hr with c
      · simp only [PMF.map_comp, PMF.mem_support_map_iff] at hr
        obtain ⟨w, -, rfl⟩ := hr
        refine ⟨_, rfl, fun j hj => update_of_ne (fun e => ?_) _ _⟩
        subst e; simp [c] at hj
      · rw [PMF.pure_map, PMF.mem_support_pure_iff] at hr; exact ⟨st, by rw [hr], fun _ _ => rfl⟩
    all_goals
      simp only [part', Pads.real, PMF.pure_map, PMF.mem_support_pure_iff] at hr
      exact ⟨st, by rw [hr], fun _ _ => rfl⟩
theorem run {β : Type} {p : Parts Γ β} (hp : Only Safe p) (i : Inv s u u') :
    Cp (Rel s) (lawWith (par part') p u) (lawWith (par part') p u') := Cp.run safe hp i
theorem only_prims {β : Type} (k : Named Γ) (i : τ.Id) (p : Γ.Code β) : Only Safe (p.via (prims bad k i)) := by
  refine Only.via (fun x _ => ?_) (Only.all p)
  cases x with
  | stream j x => rw [prims]; split_ifs; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  | G => exact ⟨trivial, fun _ => trivial⟩
  | key => trivial
/-- The layer's state changes in fields that the invariant does not read. -/
def Keeps (s s' : Lay Γ) : Prop := (∀ j, (s'.loc j).own = (s.loc j).own ∧ (s'.loc j).used = (s.loc j).used) ∧ s'.side = s.side
abbrev Out {β : Type} (r r' : (β × Lay Γ) × (Ix Γ → Part Γ)) : Prop := r.1 = r'.1 ∧ Inv r.1.2 r.2 r'.2
theorem keeps_set (i : τ.Id) {l : Γ.Local} (h : l.own = (s.loc i).own ∧ l.used = (s.loc i).used) (cur named) :
    Keeps s ⟨update s.loc i l, cur, named, s.side⟩ := ⟨fun j => by
  by_cases e : j = i
  · subst e; simpa using h
  · simp [update_of_ne e], rfl⟩
theorem kept {β : Type} {p : Parts Γ (β × Lay Γ)} (hp : Only Safe p) (hl : Leaves (fun r => Keeps s r.2) p) (i : Inv s u u') :
    Cp Out (lawWith (par part') p u) (lawWith (par part') p u') :=
  ((run hp i).left (lawWith_leaves hl u)).imp fun _ _ h => ⟨h.1.1, h.1.2.congr h.2.1 h.2.2⟩
theorem after_keeps {V D : Type} (i : τ.Id) (l : Γ.Local) (n e) (x : Act ρ V D) :
    (l.after i n e x).own = l.own ∧ (l.after i n e x).used = l.used := by
  cases x <;> simp only [Local.after] <;> (repeat' split) <;> trivial
theorem Inv.vow (I : Inv s u u') {i a} (hn : ¬ (s.loc i).used (ρ.ctx a.1)) (n c r z) : Inv
    { s with loc := update s.loc i ((s.loc i).vow n a c r), side := update s.side a (update (s.side a) i z) } u u' := by
  refine ⟨I.same, I.pads, fun c' j => ?_, fun j b => ?_⟩
  · obtain ⟨T, o, o', h1, h2, l⟩ := I.coms c' j
    refine ⟨T, o, o', h1, h2, l.mono fun x p => ?_⟩
    by_cases e : j = i
    · subst e
      refine ⟨by simpa [Local.vow] using .inl p.1, fun b h cm r' e o => ?_⟩
      have ne : b ≠ a := by rintro rfl; exact hn (e ▸ p.1)
      simp only [update_self, Local.vow, update_of_ne ne] at o ⊢
      exact p.2 b h cm r' e o
    · refine ⟨by simpa [update_of_ne e] using p.1, fun b h cm r' e' o => ?_⟩
      have : update s.side a (update (s.side a) i z) b j = s.side b j := by
        by_cases e'' : b = a
        · subst e''; simp [update_of_ne e]
        · simp [update_of_ne e'']
      simp only [update_of_ne e, this] at o ⊢
      exact p.2 b h cm r' e' o
  · by_cases e : j = i
    · subst e
      by_cases e' : b = a
      · subst e'; simp [Local.vow]
      · simpa [Local.vow, update_of_ne e'] using fun h => .inl (I.used j b h)
    · simpa [update_of_ne e] using I.used j b
theorem Inv.own (I : Inv s u u') {i a h c r₀} (ho : (s.loc i).own a = some (h, c, r₀)) {l : Γ.Local}
    (hl : l.used = (s.loc i).used) (r) : Inv { s with loc := update s.loc i { l with own := update (s.loc i).own a (some (h, c, r)) } } u u' := by
  have own (j b h' c' r') (o : (update s.loc i { l with own := update (s.loc i).own a (some (h, c, r)) } j).own b = some (h', c', r')) :
      ∃ r'', (s.loc j).own b = some (h', c', r'') := by
    by_cases e : j = i
    · subst e
      by_cases e' : b = a
      · subst e'; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at o; exact ⟨r₀, by rw [ho, o.1, o.2.1]⟩
      · exact ⟨r', by simpa [update_of_ne e'] using o⟩
    · exact ⟨r', by simpa [update_of_ne e] using o⟩
  have used (j) : (update s.loc i { l with own := update (s.loc i).own a (some (h, c, r)) } j).used = (s.loc j).used := by
    by_cases e : j = i
    · subst e; simpa using hl
    · rw [update_of_ne e]
  refine ⟨I.same, I.pads, fun c' j => ?_, fun j b hb => ?_⟩
  · obtain ⟨T, o, o', h1, h2, k⟩ := I.coms c' j
    exact ⟨T, o, o', h1, h2, k.mono fun x p => ⟨(used j).symm ▸ p.1, fun b h' cm r' e o =>
      let ⟨_, o'⟩ := own j b h' cm r' o; p.2 b h' cm _ e o'⟩⟩
  · obtain ⟨⟨h', c', r'⟩, o⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨_, o'⟩ := own j b h' c' r' o
    exact (used j).symm ▸ I.used j b (by rw [o']; rfl)
theorem law_reveal {v H st} (h : u (.padD v) = .realD H st) (i : τ.Id) :
    lawWith (par part') (op (.padD v) (.padD (.reveal i))) u = .pure ((st.2 i).getD 0, u) := by
  rw [law_oneOp, h, part', Pads.real, PMF.pure_map, PMF.pure_map, ← h, update_eq_self]
theorem emit (I : Inv s u u') (i n e) (x : Act ρ ρ.V ρ.D) :
    Cp Out (lawWith (par part') (s.emit bad false i n e x) u) (lawWith (par part') (s.emit bad true i n e x) u') := by
  cases x with
  | send a y =>
    simp only [Lay.emit]
    split_ifs
    · exact kept ((only_prims ..).bind fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩)
        (leaves_bind _ fun _ _ _ => keeps_set i (after_keeps ..) _ _) I
    · exact Coupled.pure ⟨rfl, I⟩
  | commit a δ =>
    simp only [Lay.emit]
    split_ifs with hc
    swap
    · exact Coupled.pure ⟨rfl, I⟩
    refine (run (only_prims ..) I).seq ?_
    rintro ⟨z, u⟩ ⟨_, u'⟩ ⟨rfl, I⟩
    dsimp only at I ⊢
    have fx : ∀ r ∈ (lawWith (par part') (op (.padD (a, (s.loc i).hist n)) (.padD (.fix i δ))) u).support,
        ∃ H st, r.2 (.padD (a, (s.loc i).hist n)) = .realD H st ∧ ((st.2 i).isSome ∨ i ∉ H) := fun r hr => by
      obtain ⟨H, st, h⟩ := I.pads (a, (s.loc i).hist n)
      rw [law_oneOp, h, part', Pads.real] at hr
      split_ifs at hr with c
      · simp only [PMF.map_comp, PMF.mem_support_map_iff] at hr
        obtain ⟨w, -, rfl⟩ := hr
        exact ⟨H, (w.2, update st.2 i (some (δ + w.1))), by simp, by simp⟩
      · simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr
        refine ⟨H, st, by simp [hr], by_contra fun k => c ?_⟩
        simpa [and_comm] using k
    refine ((run (p := op (.padD (a, (s.loc i).hist n)) (.padD (.fix i δ))) ⟨trivial, fun _ => trivial⟩ I).left fx).seq ?_
    rintro ⟨_, u⟩ ⟨_, u'⟩ ⟨⟨-, I⟩, H, st, h1, h2⟩
    dsimp only at I h1 ⊢
    simp only [early, Bool.false_eq_true, if_false, if_true, pure_bind, bind_map_left]
    rw [lawWith_seq, law_reveal h1, PMF.pure_bind]
    dsimp only
    obtain ⟨T, o, o', k1, k2, l⟩ := I.coms (ρ.ctx a.1) i
    refine Cp.seq (Rel := fun r r' : (Γ.Com × Γ.Rnd) × _ => r.1 = r'.1 ∧ Inv ⟨update s.loc i ((s.loc i).vow n a r.1.1 default),
      s.cur, s.named, update s.side a (update (s.side a) i z)⟩ r.2 r'.2) ?_ ?_
    · rw [law_oneOp, law_oneOp, k1, k2]
      rcases l with ⟨rfl, rfl⟩ | ⟨c, x, x', r, rfl, rfl⟩ | ⟨c, x, rfl, rfl, p⟩
      · simp only [part', Commit.host, PMF.map_comp]
        refine Cp.maps _ fun c _ => ⟨rfl, (I.vow hc.2 n c default z).com _ _ _ (.inr (.inr ⟨c, _, rfl, rfl, by simp [Local.vow],
          fun b h cm r e o => ?_⟩))⟩
        obtain rfl : b = a := by_contra fun ne => hc.2 (e ▸ I.used i b (by
          simp only [update_self, Local.vow, update_of_ne ne] at o; rw [o]; rfl))
        simp only [update_self, Local.vow, Option.some.injEq, Prod.mk.injEq] at o ⊢
        exact ⟨H, st, o.1 ▸ h1, h2, rfl⟩
      · simp only [part', Commit.host, PMF.pure_map]
        exact Coupled.pure ⟨rfl, (I.vow hc.2 n _ default z).com _ _ _ (.inr (.inl ⟨c, x, x', r, rfl, rfl⟩))⟩
      · exact absurd p.1 hc.2
    · rintro ⟨c, u⟩ ⟨_, u'⟩ ⟨rfl, I⟩
      exact (run (only_prims ..) I).seq fun _ _ k => Coupled.pure ⟨by rw [k.1], k.2⟩
  | release a =>
    simp only [Lay.emit]
    split
    swap
    · exact Coupled.pure ⟨rfl, I⟩
    rename_i h c r₀ ho
    obtain ⟨H, st, h1⟩ := I.pads (a, h)
    rw [lawWith_seq, lawWith_seq, law_reveal h1, law_reveal ((I.same (.padD (a, h)) (by simp)).symm.trans h1), PMF.pure_bind, PMF.pure_bind]
    obtain ⟨T, o, o', k1, k2, l⟩ := I.coms (ρ.ctx a.1) i
    simp only [bind_map_left]
    refine Cp.seq (Rel := Rel s) ?_ ?_
    · rw [law_oneOp, law_oneOp, k1, k2]
      rcases l with ⟨rfl, rfl⟩ | ⟨c, x, x', r, rfl, rfl⟩ | ⟨c', x, rfl, rfl, p⟩
      · simp only [part', Commit.host, PMF.pure_map]
        exact Coupled.pure ⟨rfl, I.com _ _ _ (.inl ⟨rfl, rfl⟩)⟩
      · simp only [part', Commit.host, PMF.pure_map]
        exact Coupled.pure ⟨rfl, I.com _ _ _ (.inr (.inl ⟨c, x, x', r, rfl, rfl⟩))⟩
      · obtain ⟨H', st', m1, -, rfl⟩ := p.2 a h c r₀ rfl ho
        cases h1.symm.trans m1
        simp only [part', Commit.host, PMF.map_comp, Option.getD]
        exact Cp.maps _ fun r _ => ⟨rfl, I.com _ _ _ (.inr (.inl ⟨c', _, _, r, rfl, rfl⟩))⟩
    · rintro ⟨c, u⟩ ⟨_, u'⟩ ⟨rfl, I⟩
      exact (run (only_prims ..) (I.own ho (after_keeps ..).2 c.2)).seq fun _ _ k => Coupled.pure ⟨by rw [k.1], k.2⟩
  | passes a =>
    simp only [Lay.emit]
    split_ifs
    · rw [map_eq_pure_bind]
      exact (run (only_prims ..) I).seq fun _ _ k =>
        Coupled.pure ⟨by rw [k.1], k.2.congr (keeps_set i (after_keeps ..) s.cur s.named).1 rfl⟩
    · exact Coupled.pure ⟨rfl, I.congr (keeps_set i (after_keeps ..) s.cur s.named).1 rfl⟩
  | follow a => exact Coupled.pure ⟨rfl, I.congr (keeps_set i (after_keeps ..) s.cur s.named).1 rfl⟩
end Late
theorem stepLate (Z : Prog (Core Γ) Core.Ans Prop) : StepLate bad Z := by
  refine win_le_of_cp (I := fun a b => a.1 = b.1 ∧ Late.Inv a.1 a.2 b.2) ?_ Z ⟨rfl, fun _ _ => rfl, fun _ => ⟨_, _, rfl⟩,
    fun _ _ => ⟨_, _, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, fun _ _ h => nomatch h⟩
  rintro x ⟨s, u⟩ ⟨_, u'⟩ ⟨rfl, I⟩
  dsimp only at I
  rw [layered_eq, layered_eq]
  refine Coupled.map (Cp.imp (Rel := Late.Out) ?_ fun _ _ h => ⟨congrArg (·.1) h.1, congrArg (·.2) h.1, h.2⟩)
  cases x with
  | hear i e =>
    simp only [layer]
    split_ifs
    · exact Coupled.pure ⟨rfl, I⟩
    · exact Late.kept ((Late.only_prims ..).map _) (leaves_bind' (leaves_via (leaves_hear i _ e) _) fun r h =>
        Late.keeps_set i ⟨h.1, h.2.2.1⟩ _ _) I
  | emit i n x =>
    simp only [layer]
    split_ifs
    exacts [Coupled.pure ⟨rfl, I⟩, Late.emit bad I i n _ x]
  | prim c y =>
    simp only [layer]
    split_ifs
    · cases y
      · exact Coupled.pure ⟨rfl, I⟩
      · exact Late.kept ⟨trivial, fun _ => trivial⟩ (fun _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩) I
      · exact Coupled.pure ⟨rfl, I.congr (fun _ => ⟨rfl, rfl⟩) rfl⟩
    · exact Coupled.pure ⟨rfl, I⟩
end Common.Channels
