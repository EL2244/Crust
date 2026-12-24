import RobustTables.Witness.Names.Tools

/-! # What the cheaters answer in a batch and in an account -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {t : Twist X} {fixed : Set Item} {T : Shifts p} {b a : Name} {j : p.Party}
namespace Ahead
/-- A cheater forms the values of (A1) and its Commit from its true keys. -/
theorem holds_forms (hj : j ∈ C) (ha : .attempt a ∈ fixed) : Holds (Sees C g fixed T) (· = (shown g a j, mine key g a j)) (forms key.1.2 a j) := by
  refine (peek_sees (.keys a)).bind fun κ hκ => ?_
  have e : shows a j κ = shown g a j := by
    have m (l) : Owner.Known C (.inr s(j, l)) := ⟨j, Sym2.mem_mk_left j l, hj⟩
    simp only [hκ ha, shown, shows, if_pos (m _), if_pos (show Owner.Known C (.inl j) from hj)]
  rw [e]
  refine Holds.bind (P := (· = mine key g a j)) ((peek_sees (.early (.noise ..))).bind fun y hy => ?_) fun _ e => Holds.pure (by rw [e])
  refine (Signs.holds_each (v := fun l => if l ∈ (members a).erase j then g.early (.pad a s(j, l) ((shown g a j).keys l)) else 0) fun l => ?_).bind fun π hπ => ?_
  · split_ifs
    exacts [peek_sees (.early (.pad ..)), rfl]
  · exact Holds.pure (by rw [hπ, show y = _ from hy]; rfl)
variable (fx : ∀ y ∈ X.items b, y ∈ fixed)
include fx
/-- The attempts of a batch are named. -/
theorem fixed_leaf (ha : a ∈ X.leaves b j) : Item.attempt a ∈ fixed := fx _ (Sound.Batch.mem_attempts.1 (Sound.Batch.mem_leaves.1 ha).1)
/-- Its leaves. -/
theorem holds_leafs (hj : j ∈ C) : Holds (Sees C g fixed T) (· = leafs key g b j)
    ((X.leaves b j).mapM fun a => (do peek (.early (.leaf a j 0 (← forms key.1.2 a j).2)) : Code X Dig)) :=
  holds_mapM fun a ha => (holds_forms hj (fixed_leaf fx ha)).bind fun _ e => by rw [e]; exact peek_sees (.early (.leaf ..))
/-- Its root. -/
theorem holds_rooted (hj : j ∈ C) : Holds (Sees C g fixed T) (· = root key g b j) (rooted key.1.2 b j) :=
  (holds_leafs fx hj).bind fun _ e => by rw [e]; exact peek_sees (.early (.root ..))
/-- It calls the oracle on its root. -/
theorem asks_root (hj : j ∈ C) : Asks (Sees C g fixed T) (.inr (.early (.root b j (leafs key g b j)))) (rooted key.1.2 b j) :=
  .right (holds_leafs fx hj) fun _ e => by rw [e]; exact .inl rfl
/-- It calls the oracle on each leaf. -/
theorem asks_leaf (hj : j ∈ C) (ha : a ∈ X.leaves b j) : Asks (Sees C g fixed T) (.inr (.early (.leaf a j 0 (mine key g a j)))) (rooted key.1.2 b j) :=
  .left (.mapM ha (.right (holds_forms hj (fixed_leaf fx ha)) fun _ e => by rw [e]; exact .inl rfl)) _
/-- Its openings. -/
theorem holds_openings (hj : j ∈ C) : Holds (Sees C g fixed T) (fun o => ∀ x ∈ X.leaves b j, o.1 x = (0, mine key g x j + t.commit) ∧
    o.2 x = (0, { shown g x j with keys := fun l => (shown g x j).keys l + t.keys })) (openings t key.1.2 b j) := by
  suffices s : ∀ (l : List Name), (∀ x ∈ l, .attempt x ∈ fixed) → ∀ (D : Set Name) (o₀ : (Name → Salt × Sent) × (Name → Salt × X.Claimed)),
      (∀ x ∈ D, o₀.1 x = (0, mine key g x j + t.commit) ∧ o₀.2 x = (0, { shown g x j with keys := fun l => (shown g x j).keys l + t.keys })) →
      Holds (Sees C g fixed T) (fun o : (Name → Salt × Sent) × (Name → Salt × X.Claimed) => ∀ x, x ∈ D ∨ x ∈ l → o.1 x = (0, mine key g x j + t.commit) ∧
        o.2 x = (0, { shown g x j with keys := fun l => (shown g x j).keys l + t.keys })) (l.foldlM (fun o a => (fun x : X.Claimed × Sent =>
          (update o.1 a (0, x.2 + t.commit), update o.2 a (0, { x.1 with keys := fun l => x.1.keys l + t.keys }))) <$> forms key.1.2 a j) o₀) from
    (s _ (fun x hx => fixed_leaf fx hx) ∅ _ nofun).mono fun o h x hx => h x (.inr hx)
  intro l
  induction l with
  | nil => exact fun _ D o₀ h x hx => h x (hx.resolve_right List.not_mem_nil)
  | cons a l ih =>
    intro f D o₀ h
    rw [List.foldlM_cons]
    refine (Holds.map (P' := fun o : (Name → Salt × Sent) × (Name → Salt × X.Claimed) => ∀ x ∈ insert a D, o.1 x = (0, mine key g x j + t.commit) ∧
        o.2 x = (0, { shown g x j with keys := fun l => (shown g x j).keys l + t.keys })) ((holds_forms hj (f a List.mem_cons_self)).mono fun v hv x hx => ?_)).bind fun o ho =>
      (ih (fun x hx => f x (List.mem_cons_of_mem _ hx)) _ o ho).mono fun o h x hx => h x (by simp only [List.mem_cons, Set.mem_insert_iff] at hx ⊢; tauto)
    by_cases c : x = a
    · rw [c, hv]; exact ⟨update_self .., update_self ..⟩
    · exact ⟨(update_of_ne c ..).trans (h x (hx.resolve_left c)).1, (update_of_ne c ..).trans (h x (hx.resolve_left c)).2⟩
end Ahead
open Ahead

/-- The answers in a batch. -/
theorem saysAhead : SaysAhead := by
  intro p X C C' Q ε key g t fine u u' b S
  have no {s : X.State} : Drawn (fun _ => none) s := drawn_none
  refine ⟨fun K r h => ?_, fun a fx hT h j hj => ?_, fun K a fx h j hj => ?_, fun K s a h j hj => ?_, fun x a h j hj => ?_⟩
  · obtain ⟨⟨a, N⟩, s, h1, h⟩ := path_bind.1 (runs_order.1 h).1
    obtain rfl : a = none := tell_holds h1 no (fun y => y.1 = none) rfl
    rcases path_ite.1 h with ⟨⟨y, hy, -⟩, -⟩ | ⟨-, e, -⟩
    exacts [(nomatch hy), (Prod.mk.inj e).1]
  · obtain ⟨c, s, r, -, h2, e, -, e'⟩ := runs_says h
    obtain ⟨y, hy, rfl⟩ := tell_holds h2 no (fun y => ∀ j ∈ C, ∃ x, y.1 j = some x ∧ x = root key g b j)
      (Holds.map (holds_each_cheater fun j hj => holds_rooted fx hj)) j hj
    have held : g.Holds r.2.asked := (tell_quiet h2).holds hT
    have known {z} (hz : Asks (Sees C g u.1.fixed fun _ => none) (.inr (.early z)) (rooted key.1.2 b j)) : u'.1.asked z = some (g.early z) := by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (tell_asks (z := z) h2 (Asks.map (Asks.each j (by rw [if_pos hj]; exact hz.map _)) _))
      rw [e', hy, held z y hy]
    exact ⟨(e j hj).trans hy, known (asks_root fx hj), fun x hx => known (asks_leaf fx hj hx)⟩
  · obtain ⟨c, s, r, -, h2, e, -⟩ := runs_says h
    rw [e j hj]
    exact tell_holds h2 no (fun y => ∀ j ∈ C, ∃ o, y.1 j = some o ∧ ∀ x ∈ X.leaves b j, o.1 x = (0, mine key g x j + t.commit) ∧
      o.2 x = (0, { shown g x j with keys := fun l => (shown g x j).keys l + t.keys })) (Holds.map (holds_each_cheater fun j hj => holds_openings fx hj)) j hj
  · obtain ⟨c, s, r, -, h2, e, -⟩ := runs_says h
    exact (e j hj).trans (tell_holds h2 no (fun y => y.1 j = some 0) rfl)
  · obtain ⟨c, s, r, -, h2, e, -⟩ := runs_says h
    exact (e j hj).trans (tell_holds h2 no (fun y => y.1 j = some 0) rfl)

/-- In an account each cheater is judged. -/
theorem saysJudged : SaysJudged := by
  intro p X C C' Q ε key g t fine u u' S c r h
  obtain ⟨b, s₀, h0, h⟩ := path_bind.1 (runs_order.1 h).1
  obtain ⟨⟨w, N⟩, s, h1, h⟩ := path_bind.1 h
  obtain ⟨a, h2, e⟩ := path_map.1 h
  obtain ⟨rfl, -⟩ := path_each_still (P := fun _ _ => True) (fun j a t h => by
    rcases path_ite.1 h with ⟨-, h₁⟩ | ⟨m, rfl, rfl⟩
    · obtain ⟨b, h₂, rfl⟩ := path_map.1 h₁
      exact ⟨(plays_judge h₂).1, trivial⟩
    · exact ⟨rfl, trivial⟩) h0
  obtain rfl : w = fun _ => some true := tell_holds h1 drawn_none (fun y => y.1 = fun _ => some true) rfl
  have q := tell_quiet h1
  obtain ⟨U, hv, -⟩ := q.vault
  have es : s = (u.2.1, u.2.2.1, { u.2.2.2 with shifts := U }) := Prod.ext q.front (Prod.ext q.held hv)
  have tr (j) : True' C' key g s j (c j) ↔ True' C' key g u.2 j (c j) := by rw [es]; rcases c j with (_ | _) | (_ | _) <;> rfl
  obtain ⟨-, hP⟩ := path_each_still (P := fun j (a : Option Prop) => j ∈ S ∩ C → ∃ τ : Prop, a = some τ ∧ (τ ↔ True' C' key g s j (c j))) (fun j a t h => by
    rcases path_ite.1 h with ⟨m, h₁⟩ | ⟨m, rfl, rfl⟩
    · obtain ⟨x, h₃, rfl⟩ := path_map.1 h₁
      obtain ⟨e, hx⟩ := plays_judge h₃
      exact ⟨e, fun _ => ⟨x, rfl, hx.trans (and_iff_left (.inl (mem_inter.1 m).2))⟩⟩
    · exact ⟨rfl, fun n => (m n).elim⟩) h2
  intro j hj
  rw [show r = a from (Prod.mk.inj e).1, ← tr]
  exact hP j hj

/-- The true values of a holder whose points are named are those of the cheaters. -/
theorem trueAhead : TrueAhead := by
  intro p X C C' Q ε key g t fine s z j hj a
  have hR := fine.ok.rings
  have at' : s.1.at' (some (.attempt a)) = {} := by
    rw [Front.at']
    cases e : s.1.names (some (.attempt a))
    exacts [rfl, z.1 _ _ e]
  have tr : g.truth C' s.1 s.2.2 a j = shown g a j := by
    simp only [Fixed.truth, claimed, at', shown, shows]
    congr 1
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [Named.share₁, Points.fill_mem (hR.slots _).2.1 _ _ hj]
      · simp [Named.share₂, Points.fill_mem (hR.slots _).2.2 _ _ hj]
    · funext i; simp [Named.atZero, Points.fill_mem hR.zero.2.2 _ _ hj]
  have kp : keyPoints C' (s.1.points a) a (g.keys a) j = 0 := by
    funext o; simp [keyPoints, z.2, Points.fill_mem hR.zero.1 _ _ hj]
  refine ⟨tr, by rw [Fixed.honest, tr]; rfl, kp.symm, fun K x => ?_⟩
  simp only [True', sums, kp, at', Named.atZero, Points.fill_mem (hR.slots _).2.1 _ _ hj, Points.fill_mem (hR.slots _).2.2 _ _ hj, Points.fill_mem hR.zero.2.2 _ _ hj]
  simp; rfl

end RobustTables.Witness.Names
