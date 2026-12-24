import RobustTables.Proof.Chain.Over.KeepsRFunc
import RobustTables.Proof.Chain.Over.KeepsRFront

/-! # What a move of the batches keeps on the right side -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace KeepR
variable {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {α β : Type}

/-- The copy keeps its runs, and each run stays on its name. -/
def Holds (s s' : Copy Y E) : Prop := s'.home.runs = s.home.runs ∧ Lasts s.func s'.func
theorem Holds.refl (s : Copy Y E) : Holds s s := ⟨rfl, .refl _⟩
theorem holds_engOn (h : Hashes E) (s : Copy Y E) (c : E.Call) (q : ∀ j t v, c ≠ .inr (.start j t v)) :
    ∀ a ∈ (engOn X h s c).support, a.2.home = s.home ∧ Lasts s.func a.2.func := fun a m => by
  obtain ⟨b, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨rfl, eng_lasts h c q _ b m₁⟩
variable (N g key) in
/-- The code tells nothing and keeps all names, and its results meet the test. -/
def Tame (c : Batch.Relay Y E α) (P : α → Prop) : Prop := ∀ w, ∀ a ∈ (runR N g key c w).support, P a.1 ∧ Mild w.1 a.2.1
namespace Tame
variable {P : α → Prop} {J : β → Prop}
theorem pure {a : α} (h : P a) : Tame N g key (Pure.pure a) P := fun w r m => by
  rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨h, .refl _⟩
theorem bind {c : Batch.Relay Y E β} {f : β → Batch.Relay Y E α} (h : Tame N g key c J) (h' : ∀ b, J b → Tame N g key (f b) P) : Tame N g key (c >>= f) P := by
  intro w a m
  rw [runR_bind] at m
  obtain ⟨b, m₁, m₂⟩ := (PMF.mem_support_bind_iff ..).1 m
  have := h' _ (h w b m₁).1 _ a m₂
  exact ⟨this.1, (h w b m₁).2.trans this.2⟩
theorem map {c : Batch.Relay Y E β} {f : β → α} (h : Tame N g key c J) (h' : ∀ b, J b → P (f b)) : Tame N g key (f <$> c) P := by
  rw [map_eq_pure_bind]; exact h.bind fun b j => pure (h' b j)
theorem ite {c : Prop} [Decidable c] {x y : Batch.Relay Y E α} (h : Tame N g key x P) (h' : Tame N g key y P) : Tame N g key (if c then x else y) P := by
  split_ifs <;> assumption
theorem elim {o : Option β} {x : Batch.Relay Y E α} {y : β → Batch.Relay Y E α} (h : Tame N g key x P) (h' : ∀ b, Tame N g key (y b) P) :
    Tame N g key (o.elim x y) P := by cases o; exacts [h, h' _]
theorem relay (x : Y.firm.Move) (h : Mute x) : Tame N g key (Batch.relay (E := E) x) fun _ => True := fun w a m => by
  rw [runR_relay] at m; exact ⟨trivial, Early.fixed_leaves (mild_move x h w) _ a m⟩
theorem own (z : Y.firm.Early) : Tame N g key (RobustTables.own (V := Own.Val (E := E)) (.inr z)) fun _ => True := fun w a m => by
  rw [runR_own] at m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨trivial, .refl _⟩
theorem sample (μ : PMF α) : Tame N g key (Common.sample μ : Batch.Relay Y E α) fun _ => True := fun w a m => by
  rw [runR_sample] at m; obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨trivial, .refl _⟩
theorem engine (s : Copy Y E) (c : E.Call) (q : ∀ j t v, c ≠ .inr (.start j t v)) :
    Tame N g key (s.engine X c) fun r => r.2.home = s.home ∧ Lasts s.func r.2.func := fun w a m => by
  rw [runR_engine] at m; obtain ⟨b, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨holds_engOn _ s c q b m₁, .refl _⟩
theorem each {n : ℕ} {f : Fin n → Batch.Relay Y E α} (h : ∀ i, Tame N g key (f i) fun _ => True) : Tame N g key (Common.each n f) fun _ => True := by
  induction n with
  | zero => exact pure trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => pure trivial
theorem mapM {l : List β} {f : β → Batch.Relay Y E α} (h : ∀ b, Tame N g key (f b) fun _ => True) : Tame N g key (l.mapM f) fun _ => True := by
  induction l with
  | nil => exact pure trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ _ => ih.bind fun _ _ => pure trivial
theorem forM {l : List β} {f : β → Batch.Relay Y E Unit} (h : ∀ b, Tame N g key (f b) fun _ => True) : Tame N g key (l.forM f) fun _ => True := by
  induction l with
  | nil => exact pure trivial
  | cons b l ih => exact (h b).bind fun _ _ => ih
end Tame

theorem tame_remake (A a j) (c : Y.firm.Claimed) : Tame N g key (remake (fun z => Batch.relay (E := E) (.ask z)) A a j c) fun _ => True := by
  have ask (z : Y.firm.Early) : Tame N g key (Batch.relay (E := E) (.ask z)) fun _ => True := Tame.relay _ trivial
  unfold remake
  refine Tame.bind (ask _) fun _ _ => ?_
  refine Tame.bind (J := fun _ => True) (Tame.each fun l => ?_) fun _ _ => .pure trivial
  split_ifs
  exacts [ask (.pad ..), .pure trivial]
theorem tame_moved (s : Copy Y E) (x : Y.firm.Move) (h : Mute x) : Tame N g key (s.moved x) fun r => Holds s r.2 := by
  have same := Holds.refl s
  have plain (y : Y.firm.Move) (i : Mute y) :
      Tame N g key ((fun r => (some r, s.note y)) <$> Batch.relay (E := E) y) fun r => Holds s r.2 := (Tame.relay y i).map fun _ _ => by
    refine ⟨?_, .refl _⟩; rfl
  cases x with
  | ask z =>
    cases z with
    | leaf a j t m => exact Tame.map (J := fun _ => True) (.elim (.own _) fun _ => .pure trivial) fun _ _ => same
    | root b j l => exact (Tame.own _).map fun _ _ => same
    | _ => exact plain _ (by trivial)
  | pass j b K => exact .ite ((Tame.relay _ (by trivial)).map fun _ _ => same) (.pure same)
  | hold j y => exact .ite ((Tame.relay _ (by trivial)).map fun _ _ => same) (.pure same)
  | commit j a => exact (Tame.relay _ (by trivial)).map fun r _ => by dsimp only; cases r.join <;> exact same
  | audit j a =>
    refine (Tame.relay _ (by trivial)).bind fun r _ => .elim (.pure same) fun y => Tame.map (J := fun _ => True) ?_ fun _ _ => same
    exact tame_remake _ _ _ _
  | sums | single => exact h.elim
  | _ => exact plain _ (by trivial)
theorem tame_move (s : Copy Y E) (x : Batch.Turn Y E) (h : (∀ rid S, x ≠ .read rid S) ∧ (∀ j t, x ≠ .start j t) ∧ ∀ y, x = .move y → Mute y) :
    Tame N g key (s.move X x) fun r => Holds s r.2 := by
  have same := Holds.refl s
  cases x with
  | hash z => exact fun w a m => let t := Tame.engine s _ (by rintro _ _ _ ⟨⟩) w a m; ⟨⟨congrArg (·.runs) t.1.1, t.1.2⟩, t.2⟩
  | key n => exact .ite (.pure same) ((Tame.map (J := fun _ => True) (P := fun _ => True) (Tame.relay _ (by trivial)) fun _ _ => trivial).bind fun _ _ =>
      (Tame.relay _ (by trivial)).bind fun _ _ => .pure same)
  | read rid S => exact (h.1 rid S rfl).elim
  | start j t => exact (h.2.1 j t rfl).elim
  | fix k marks beside => exact .ite (.pure same) ((Tame.engine s _ (by rintro _ _ _ ⟨⟩)).map fun _ e => ⟨rfl, e.2⟩)
  | draw j =>
    refine .ite (.pure same) ((Tame.engine s _ (by rintro _ _ _ ⟨⟩)).map fun r e => ?_)
    dsimp only
    split
    exacts [⟨rfl, e.2⟩, ⟨congrArg (·.runs) e.1, e.2⟩]
  | post j n z =>
    refine (Tame.engine s _ (by cases z <;> rintro _ _ _ ⟨⟩)).bind fun r e => ?_
    have e' : Holds s r.2 := ⟨congrArg (·.runs) e.1, e.2⟩
    split
    · exact .ite ((Tame.mapM fun _ => (Tame.sample _).map fun _ _ => trivial).bind fun _ _ => (Tame.own _).bind fun _ _ => .pure ⟨rfl, e.2⟩) (.pure e')
    · exact .pure e'
  | collect j n =>
    refine .elim (.pure same) fun ⟨rid, o⟩ => .ite ((Tame.engine s _ (by rintro _ _ _ ⟨⟩)).bind fun r e => ?_) (.pure same)
    split
    · refine Tame.bind (J := fun _ => True) (Tame.forM fun a => ?_) fun _ _ => (Tame.relay _ (by trivial)).bind fun _ _ => (Tame.relay _ (by trivial)).bind fun _ _ =>
        .pure ⟨rfl, e.2⟩
      exact (Tame.relay _ (by trivial)).bind fun _ _ => (Tame.relay _ (by trivial)).bind fun _ _ => Tame.relay _ (by trivial)
    · exact .pure ⟨congrArg (·.runs) e.1, e.2⟩
  | cover a => exact .pure same
  | move y =>
    show Tame N g key (if Stays y then _ else _) _
    split_ifs with e
    exacts [tame_moved s y (h.2.2 y rfl), .pure same]

/-- All runs of the copy stand on their names. -/
def AllEnd (s : Copy Y E) : Prop := ∀ j m rid o, s.home.runs j m = some (rid, o) → Ends s.func j m rid
theorem Holds.allEnd {s s' : Copy Y E} (h : Holds s s') (a : AllEnd s) : AllEnd s' := fun j m rid o e => h.2 j m rid (a j m rid o (h.1 ▸ e))
/-- What the claim says of one result. -/
def Fine (r : Right Y E) (x : Batch.Turn Y E) (a : x.Reply × Right Y E) : Prop :=
  a.2.2.1.told = telling r.2.1 r.2.1.told x a.1 ∧ Grown r.2.1 a.2.2.1 ∧ (AllEnd r.1 → AllEnd a.2.1)
theorem touched_keeps (v : Raw F) (r : Right Y E) (rid S) : let z := touched key true v r rid S
    z.1.home = r.1.home ∧ z.1.func = r.1.func ∧ z.2.1 = r.2.1 := by
  unfold touched; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
theorem right_fine (x : Batch.Turn Y E) (h : (∀ rid S, x ≠ .read rid S) ∧ ∀ j t, x ≠ .start j t) (r : Right Y E) :
    ∀ a ∈ (right X N g key x r).support, Fine r x a := by
  intro a m₀
  obtain ⟨b, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
  clear m₀
  by_cases e : ∀ y, x = .move y → Mute y
  · obtain ⟨u, v⟩ := tame_move r.1 x ⟨h.1, h.2, e⟩ r.2 b m
    refine ⟨v.1.trans ?_, v.2, u.allEnd⟩
    cases x with
    | move y => cases y <;> first | rfl | exact (e _ rfl).elim
    | _ => rfl
  push Not at e
  obtain ⟨y, rfl, e⟩ := e
  cases y <;> try exact (e trivial).elim
  case sums j n t =>
    rw [Copy.move, if_pos (show Stays (X := Y.firm) (.sums j n t) from trivial)] at m
    simp only [Copy.moved, runR_map] at m
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨u, v⟩ := Early.fixed_leaves (sums_move j n t r.2) _ z (by rwa [runR_relay] at hz)
    refine ⟨v.trans ?_, u, id⟩
    cases z.1 <;> rfl
  case single j n =>
    rw [Copy.move, if_pos (show Stays (X := Y.firm) (.single j n) from trivial)] at m
    simp only [Copy.moved, runR_map] at m
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨u, v⟩ := Early.fixed_leaves (single_move j n r.2) _ z (by rwa [runR_relay] at hz)
    refine ⟨v.trans ?_, u, id⟩
    cases z.1 <;> rfl
theorem start_fine (ω : Drawn F) (j t) (r : Right Y E) (count : r.1.home.salts = r.1.func.count) :
    ∀ a ∈ (ahead X N g key true ω (.start j t) r).support, Fine r (.start j t) a := by
  have no : Fine r (.start j t) (.refused, r) := ⟨rfl, .refl _, id⟩
  intro a m
  simp only [Batch.Over.ahead] at m
  split_ifs at m
  swap
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact no
  cases e : X.request t with
  | none => rw [e] at m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact no
  | some o =>
    rw [e] at m
    obtain ⟨b, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨hm, fn, fr⟩ := touched_keeps (key := key) (ω.1 (g.hash (.inl (.name (.inr t)))) o.crew) r (g.hash (.inl (.name (.inr t)))) o.crew
    generalize touched key true _ r _ o.crew = r' at m₁ hm fn fr ⊢
    refine ⟨congrArg (·.told) fr, fr ▸ .refl _, fun all => ?_⟩
    obtain ⟨d, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
    rw [eng_start, fn] at m₂
    have st := started_ends (X := X) g.hash j t r.1.func
    dsimp only at m₂ st
    generalize started X g.hash j t r.1.func = z at m₂ st
    obtain ⟨_ | w, f'⟩ := z
    · rw [(PMF.mem_support_pure_iff ..).1 m₂]
      intro i n rid o' q
      have q' : r.1.home.runs i n = some (rid, o') := by
        rw [← hm]; revert q; dsimp only; split_ifs <;> exact id
      have := st.1 rfl i n rid (all i n rid o' q')
      dsimp only
      split_ifs <;> exact this
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
      obtain ⟨new, old⟩ := st.2 w rfl
      intro i n rid o' q
      have : Ends f' i n rid := by
        have q : update r.1.home.runs j (update (r.1.home.runs j) (r.1.home.salts j) (some (w.1, o))) i n = some (rid, o') := q
        by_cases c : i = j ∧ n = r.1.func.count j
        · obtain ⟨rfl, rfl⟩ := c
          rw [update_self, count, update_self] at q
          cases q; exact new
        · refine old i n rid c (all i n rid o' ?_)
          by_cases d : i = j
          · subst d
            rwa [update_self, count, update_of_ne fun u => c ⟨rfl, u⟩] at q
          · rwa [update_of_ne d] at q
      dsimp only
      split_ifs <;> exact this
end KeepR
open KeepR

theorem keepsR : KeepsR := by
  intro p F Y C C' E R _ _ X code N ε _ g key c υ ω x l r _ T a m
  suffices h : KeepR.Fine r x a from ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩
  have other (h : (∀ rid S, x ≠ .read rid S) ∧ ∀ j t, x ≠ .start j t) := right_fine (X := X) (N := N) (g := g) (key := key) x h r a
  cases x with
  | start j t => exact start_fine ω j t r (T.copied.salts.trans (T.noted.salts.trans (by rw [T.twin.same]))) a m
  | read rid S =>
    rw [(PMF.mem_support_pure_iff ..).1 m]
    split_ifs
    · obtain ⟨hm, fn, fr⟩ := touched_keeps (key := key) (ω.1 rid S) r rid S
      refine ⟨congrArg (·.told) fr, fr ▸ .refl _, fun all => ?_⟩
      unfold AllEnd
      dsimp only
      rw [hm, fn]; exact all
    · exact ⟨rfl, .refl _, id⟩
  | fix k marks beside =>
    simp only [Batch.Over.ahead] at m
    by_cases h : r.1.home.fixed.isSome
    · rw [if_pos h] at m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, .refl _, id⟩
    · rw [if_neg h] at m
      obtain ⟨b, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact ⟨rfl, .refl _, Holds.allEnd ⟨rfl, (holds_engOn _ _ _ (by rintro _ _ _ ⟨⟩) b m₁).2⟩⟩
  | _ => exact other ⟨nofun, nofun⟩ m

end RobustTables.Chain.Onto
