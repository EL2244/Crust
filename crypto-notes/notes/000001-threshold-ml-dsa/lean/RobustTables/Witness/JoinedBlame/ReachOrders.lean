import RobustTables.Witness.JoinedBlame.ReachRules

/-! # Blame with joined accounts: the orders from the key up to the run are played -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (Net Dossier ending noted fails Adds Gathers)
open RobustTables.Knitting (Fns Hid)
open RobustTables.Sworn (Keys)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
namespace Run
open RobustTables.Witness.Run (Rules Fixed mv ends_mv)
variable {Y : X.Course} {r : Rules} {N : ℕ} {E : Fixed Y C} {τ : (Y.tallying C).commits.State} {T : Y.Track} {br : Prop} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party}
theorem on_named {y : Option Item} {m : Named X.R} {P} (z : m.x₁ = 0 ∧ m.x₂ = 0) (h : F.names y = none ∧ ∀ z ∈ y, z ∈ W.desk.book.made) (nx : ∀ m n, m.x₁ = 0 ∧ m.x₂ = 0 →
      P () ((({ F with names := update F.names y (some m), points := n }, W, V), T, br), τ)) :
    Witness.Run.Ends r U N key E P (mv (.name y m 0)) (((F, W, V), T, br), τ) := ends_mv fun x hx => by
  rcases y with _ | _ | _ | _ <;>
  · simp only [Course.moved, Firm.move, Front.note, if_pos h, fixed_pure, PMF.mem_support_pure_iff] at hx
    rw [hx]; exact nx _ _ z
theorem on_locked {P} (h : F.MayLock C j n) (nx : ∀ t m, P (some t) ((({ F.move j n .locked with formed := m }, W, V), T, br), τ)) :
    Witness.Run.Ends r U N key E P (mv (.lock j n)) (((F, W, V), T, br), τ) := ends_mv fun z hz => by
  simp only [Course.moved, Firm.move, if_pos h, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, -, _, -, rfl⟩ := hz
  exact nx _ _
/-- Taking an item changes the desk alone. -/
theorem on_held {y : Item} {P} (nx : ∀ W', P () (((F, W', V), T, br), τ)) : Witness.Run.Ends r U N key E P (mv (.hold j y)) (((F, W, V), T, br), τ) := ends_mv fun z hz => by
  obtain ⟨B, e⟩ : ∃ B, Book.step C U.1 N (.hold j y) W.desk.book = pure ((), B) := by
    unfold Book.step; split
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have e' : fixed (MoulinTables.Wire.Witness.Controls.oracles E.G.table E.G.H) (booked C N key U.1 (.hold j y) (W.desk, V)) = .pure (((), B), V) := by
    rw [MoulinTables.Wire.Witness.Controls.fixed_booked, e]; rfl
  simp only [Course.moved, Firm.move] at hz
  split_ifs at hz
  · simp only [Firm.step, Desk.Admits, Allows, and_self, if_true, fixed_map, Controls.all_lift, fixed_bind, Controls.rear_lift, e', PMF.pure_bind] at hz
    simp only [Core.note, Desk.note, fixed_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hz
    rw [hz]; exact nx _
  · rw [(PMF.mem_support_pure_iff ..).1 hz]; exact nx _
end Run
namespace Clerk
open RobustTables.Witness.Run (blankKnown blankOffer)

/-- Up to the run on the batch `n` the cheaters name zeros, give a root at the lock, make no call and keep their memory. -/
structure Meek (Z : J.Cheats C) (n : Name) : Prop where
  hear : ∀ x r N, tell Z (.word (.hear x r)) N = pure ((), N)
  cover : ∀ a N, tell Z (.word (.cover a)) N = pure (0, N)
  pool : ∀ a N, tell Z (.word (.pool a)) N = pure (0, N)
  name : ∀ y N, tell Z (.word (.name y)) N = pure (({}, 0), N)
  fix : ∀ N, tell Z .fix N = pure ((({}, 0, 0), blankKnown J.R), N)
  settle : ∀ N, tell Z (.word (.settle n none)) N = pure (none, N)
  lock : ∀ S a N, tell Z (.word (.round S (.lock n) a)) N = pure (fun _ => some 0, N)
  notice : ∀ S x N, tell Z (.word (.notice S x)) N = pure ((), N)
  offer : ∀ N, tell Z (.offer n) N = pure ((blankOffer J.R, []), N)
variable {Z : J.Cheats C} {N : J.Net Z.σ}
variable (Z) in
/-- Nobody is noted, there is no stall, and the record of the clerk holds names for the key and the items in `D`. -/
def Blank (D : Set Item) (N : J.Net Z.σ) : Prop := (N.front.names none ≠ none ∧ ∀ y ∈ D, N.front.names (some y) ≠ none) ∧ N.off = ∅ ∧ ¬ N.stalled
theorem names_note (F : X.Front) (y : Option Item) (m k) (x : Option Item) (h : x = y ∨ F.names x ≠ none) : (F.note Set.univ (.name y m k)).names x ≠ none := by
  simp only [Front.note]
  split_ifs with c
  · by_cases e : x = y
    · simp [e]
    · simpa [e] using h
  · exact h.elim (fun e d => c ⟨e ▸ d, fun _ _ => trivial⟩) id
/-- The items in `D` are made and named, the known streams are named, and no run has an offer. -/
def Laid (key : Key) (D : Set Item) (v : Run.World J.R C) : Prop := Run.Stocked key D v.1.1 ∧ v.1.2 = ({ known := some (blankKnown J.R) }, False) ∧ v.2 = .start _
theorem trimmed_laid (y : Option Item) : Ledger.trimmed (.name y (J.placed y {}) 0 : X.Move) = .name y (J.placed y {}) 0 := by
  rcases y with _ | _ | _ | _ <;> (simp only [Ledger.trimmed, placed]; congr 2 <;> funext <;> simp)
theorem laid_zero (y : Option Item) : (J.placed y {}).x₁ = 0 ∧ (J.placed y {}).x₂ = 0 := by rcases y with _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩
variable (m : Meek Z n)
include m
theorem aloud_goes {x : Call p} {pre} {post : x.Reply → Run.World J.R C → Prop}
    (h : ∀ v, pre v → Run.Ends {} U Q key (fixedOf w g) (fun a v => ∀ r₀, seen (J := J) (C := C) (.inl (.late (.call x fun _ => {}))) r₀ = a → post r₀.1 v) (Run.calling x) v) :
    Goes U w Q key g t pre (aloud Z x N) fun r v => r.2 = N ∧ post r.1 v := by
  rw [Knit.aloud, Knit.signers, Firm.signers, passed_play]
  refine Goes.bind (mid := post) (Goes.map (Goes.shown ⟨id, rfl⟩ h)) fun r => ?_
  rw [m.hear, pure_bind]
  exact Goes.pure fun _ e => ⟨rfl, e⟩
theorem naming_goes {y : Option Item} {pre post} (h : ∀ v, pre v → Run.Ends {} U Q key (fixedOf w g) (fun _ => post) (Run.mv (.name y (J.placed y {}) 0)) v) :
    Goes U w Q key g t pre (naming Z y N) fun r v =>
      ((∀ x, x = y ∨ N.front.names x ≠ none → r.2.front.names x ≠ none) ∧ r.2.off = N.off ∧ r.2.stalled = N.stalled) ∧ post v := by
  rw [Knit.naming, m.name, pure_bind]
  exact Goes.bind (mid := fun _ => post) (Goes.move ⟨id, trimmed_laid y⟩ h) fun _ => Goes.pure fun _ e => ⟨⟨names_note _ _ _ _, rfl, rfl⟩, e⟩
/-- The order for the key. -/
theorem key_goes (hk : KeyTest key.2) (hN : N.off = ∅ ∧ ¬ N.stalled) : Goes U w Q key g t (· = Run.World.first J.R C) (network Z (.inr .key) N) fun r v =>
    r.1 = some key.pub ∧ Blank Z ∅ r.2 ∧ Laid key ∅ v ∧ v.1.1.1.stage = fun _ _ => .fresh := by
  let s : X.State := ({}, { desk := { book := { key := some key.pub, keyed := True } } }, {})
  refine Goes.bind (aloud_goes m (post := fun r v => r = some key.pub ∧ v = ((s, {}, False), .start _)) ?_) ?_
  · rintro _ rfl
    refine Run.ends_mv (x := .late (.call .key fun _ => {})) fun y hy => ?_
    simp only [Course.moved, Run.move_eq] at hy
    rw [(Controls.key_ends hk).1 hy]
    rintro _ rfl; exact ⟨rfl, rfl⟩
  rintro ⟨k, M⟩
  refine Goes.fact ?_
  rintro _ ⟨e, rfl, rfl⟩
  obtain rfl : M = N := e
  refine Goes.bind (Goes.forM (I := fun _ v => v = ((s, {}, False), .start _)) (fun j _ => Goes.map (Goes.deed fun _ c => by cases c)) _) fun _ => ?_
  rw [m.fix, pure_bind]
  refine Goes.bind (Goes.deed fun _ c => by cases c) fun _ => Goes.bind (mid := fun _ v => v = ((s, { known := some (blankKnown J.R) }, False), .start _)) (Goes.step ?_) fun _ => ?_
  · rintro _ rfl; exact Run.on_fix rfl
  refine Goes.bind (naming_goes m (post := fun v => Laid key ∅ v ∧ v.1.1.1.stage = fun _ _ => .fresh) ?_) fun _ => Goes.pure fun _ e =>
    ⟨rfl, ⟨⟨e.1.1 _ (.inl rfl), nofun⟩, e.1.2.1.trans hN.1, e.1.2.2 ▸ hN.2⟩, e.2⟩
  rintro _ rfl
  exact Run.on_named (laid_zero _) (by simp) fun _ _ _ => ⟨⟨⟨rfl, rfl, by simp, by simp [Front.at'], ⟨rfl, rfl⟩, by simp⟩, rfl, rfl⟩, rfl⟩
theorem making_eq (y : Item) : making Z y N = Prod.snd <$> aloud Z (Run.making y) N := by
  cases y
  exacts [by rw [Knit.making, m.cover, pure_bind]; rfl, by rw [Knit.making, m.pool, pure_bind]; rfl, rfl]
/-- The order that makes the items. -/
theorem stock_goes {l : List Item} (nd : l.Nodup) {D : Set Item} (new : ∀ y ∈ l, y ∉ D) {s : (Name → X.R.Slot) × J.Net Z.σ} (hN : Blank Z D s.2) {st} :
    Goes U w Q key g t (fun v => Laid key D v ∧ v.1.1.1.stage = st) (l.foldlM (fun (s : (Name → X.R.Slot) × J.Net Z.σ) y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) s)
      fun r v => Blank Z (D ∪ {y | y ∈ l}) r.2 ∧ Laid key (D ∪ {y | y ∈ l}) v ∧ v.1.1.1.stage = st := by
  induction l generalizing D s with
  | nil => exact Goes.pure fun _ e => ⟨by simpa using hN, by simpa using e⟩
  | cons y l ih =>
    obtain ⟨hy, nd⟩ := List.nodup_cons.1 nd
    have fresh := new y List.mem_cons_self
    have e : D ∪ {x | x ∈ y :: l} = insert y D ∪ {x | x ∈ l} := by ext; simp [or_assoc, or_left_comm]
    rw [List.foldlM_cons, e]
    refine Goes.bind (mid := fun r v => Blank Z (insert y D) r.2 ∧ Laid key (insert y D) v ∧ v.1.1.1.stage = st) ?_ fun r => Goes.fact fun v k =>
      (ih nd (fun x hx c => c.elim (fun e => hy (e ▸ hx)) (new x (List.mem_cons_of_mem _ hx))) k.1).mono (fun _ c => c ▸ k.2) fun _ _ => id
    rw [making_eq m]
    refine Goes.bind (mid := fun M v => M = s.2 ∧ Run.Ends {} U Q key (fixedOf w g) (fun _ v => Laid key (insert y D) v ∧ v.1.1.1.stage = st)
      (Run.mv (.name (some y) (J.placed (some y) {}) 0)) v) (Goes.map (aloud_goes m (post := fun _ v => Run.Ends {} U Q key (fixedOf w g)
        (fun _ v => Laid key (insert y D) v ∧ v.1.1.1.stage = st) (Run.mv (.name (some y) (J.placed (some y) {}) 0)) v) ?_)) fun M => Goes.fact ?_
    · rintro ⟨⟨⟨F, W, V⟩, _⟩, _⟩ ⟨⟨h, rfl, rfl⟩, rfl⟩
      refine Run.on_make ⟨h.keyed, h.made ▸ fresh⟩ fun _ V' same now _ _ => Run.on_named (laid_zero _)
        ⟨by_contra fun c => fresh ((h.names.2 y).1 c), by simp [MoulinTables.Witness.made]⟩ fun m n z => ⟨⟨⟨h.keyed, congrArg (insert y) h.made,
          ⟨by simpa using h.names.1, fun x => ?_⟩, fun a => ?_, h.calm, fun a ha => ?_⟩, rfl, rfl⟩, rfl⟩
      · by_cases c : x = y
        · simp [c]
        · simpa [c] using h.names.2 x
      · by_cases c : .attempt a = y
        · subst c; simpa [Front.at'] using z
        · simpa [Front.at', c] using h.zero a
      · by_cases c : y = .attempt a
        · exact now a c
        · simpa [Course.trueUnder, Run.trueReply, same a c] using h.true a (ha.resolve_left (Ne.symm c))
    · rintro v ⟨rfl, k⟩
      exact Goes.bind (naming_goes m fun _ c => c ▸ k) fun _ => Goes.pure fun _ e => ⟨⟨⟨e.1.1 _ (.inr hN.1.1), fun x hx =>
        e.1.1 _ (hx.imp (congrArg some) (hN.1.2 x))⟩, e.1.2.1.trans hN.2.1, e.1.2.2 ▸ hN.2.2⟩, e.2⟩
/-- The round at the lock. All preparers give a root. -/
theorem lock_goes {D : Set Item} (all : ∀ y ∈ X.items n, y ∈ D) (hN : Blank Z D N) :
    Goes U w Q key g t (fun v => Laid key D v ∧ v.1.1.1.stage = fun _ _ => .fresh) (network Z (.inr (.round (X.crew n) (.lock n))) N) fun r v =>
      (∀ j ∈ X.crew n, r.1 j ≠ none) ∧ Blank Z D r.2 ∧ Laid key D v ∧ ∀ j ∈ X.crew n \ C, v.1.1.1.stage j n = .locked := by
  refine Goes.bind ((Goes.gather (fun v j => v.1.1.1.stage j n) (I := Laid key D) (A := fun _ o => o = .fresh) (B := fun _ x o => x ≠ none ∧ o = .locked)
    (fun a => m.lock _ a N) ?_).mono (fun v e => ⟨e.1, fun j _ => by rw [e.2]⟩) fun _ _ => id) ?_
  · rintro j hj ⟨⟨⟨F, W, V⟩, _⟩, _⟩ ⟨h, rfl, rfl⟩ o
    rw [Round.honest, passed_play]
    refine Goes.map (Goes.move ⟨id, rfl⟩ ?_)
    rintro _ rfl
    exact Run.on_locked ⟨hj, o, h.names.1, fun y hy => (h.names.2 y).2 (all y hy)⟩ fun _ _ =>
      ⟨⟨⟨h.keyed, h.made, h.names, h.zero, h.calm, h.true⟩, rfl, rfl⟩, ⟨nofun, by simp [Front.move]⟩, fun l hl => by simp [Front.move, hl]⟩
  rintro ⟨a, M⟩
  refine Goes.pure fun v ⟨e, k, got, told⟩ => ⟨fun j hj => ?_, (show M = N from e) ▸ hN, k, fun j hj => (got j hj).2⟩
  by_cases c : j ∈ C
  exacts [(told j (mem_inter.2 ⟨hj, c⟩)).trans_ne nofun, (got j (mem_sdiff.2 ⟨hj, c⟩)).1]
omit m in
/-- An honest preparer takes kits and coins. -/
theorem holds_goes (j : p.Party) (l : List Item) {P : X.Front → Vault p → J.R.Track × Prop → (J.R.tallying C).commits.State → Prop} :
    Goes U w Q key g t (fun v => P v.1.1.1 v.1.1.2.2 v.1.2 v.2) (passed (l.forM fun | .attempt _ => pure () | y => Firm.play (.hold j y)))
      fun _ v => P v.1.1.1 v.1.1.2.2 v.1.2 v.2 := by
  induction l with
  | nil => exact Goes.pure fun _ => id
  | cons y l ih =>
    rw [List.forM, passed_bind]
    refine Goes.bind (mid := fun _ v => P v.1.1.1 v.1.1.2.2 v.1.2 v.2) ?_ fun r => by cases r; exacts [Goes.pure fun _ => id, ih]
    cases y
    · exact Goes.pure fun _ => id
    all_goals
      dsimp only
      rw [passed_play]
      exact Goes.move ⟨id, rfl⟩ fun ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩ e => Run.on_held fun _ => e
/-- The notice *ready*. It ends in the state before the offer. -/
theorem ready_goes {D : Set Item} (all : ∀ y ∈ X.items n, y ∈ D) :
    Goes U w Q key g t (fun v => Laid key D v ∧ ∀ j ∈ X.crew n \ C, v.1.1.1.stage j n = .locked) (network Z (.inr (.notice (X.crew n) (.ready n))) N) fun r v =>
      r.2 = N ∧ Unoffered key n v := by
  have mem {a} (ha : a ∈ X.attempts n) : Item.attempt a ∈ D := by
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 ha
    cases y <;> simp_all
  let P (l : List p.Party) (F : X.Front) (V : Vault p) (T : J.R.Track × Prop) (τ : (J.R.tallying C).commits.State) : Prop := l.Nodup ∧
    (∀ a ∈ X.attempts n, F.names (some (.attempt a)) ≠ none ∧ (V.nonces a).reply = Run.trueReply (Course.trueUnder key V) a) ∧
    (∀ a, (F.at' (some (.attempt a))).x₁ = 0 ∧ (F.at' (some (.attempt a))).x₂ = 0) ∧ (F.spoiled = ∅ ∧ F.chosen = fun _ => none) ∧
    T = ({ known := some (blankKnown J.R) }, False) ∧ τ = .start _ ∧ ∀ j ∈ X.crew n \ C, F.stage j n = if j ∈ l then .locked else .ready
  refine Goes.bind ((Goes.forM (I := fun l v => (∀ j ∈ l, j ∈ X.crew n \ C) ∧ P l v.1.1.1 v.1.1.2.2 v.1.2 v.2) (fun j l => Goes.map ?_) _).mono
    (fun v ⟨⟨h, a, b⟩, e⟩ => ⟨fun _ => mem_toList.1, nodup_toList _, fun a ha => ⟨(h.names.2 _).2 (mem ha), h.true a (mem ha)⟩, h.zero, h.calm, a, b,
      fun j hj => by rw [if_pos (mem_toList.2 hj)]; exact e j hj⟩) fun _ _ => id) fun _ => ?_
  · rw [Notice.honest, passed_bind, passed_play]
    refine Goes.fact fun v₀ ⟨sub, k⟩ => (Goes.bind (mid := fun _ v => P l v.1.1.1 v.1.1.2.2 v.1.2 v.2) (Goes.move ⟨id, rfl⟩ ?_) fun r => ?_).mono (fun _ => id)
      fun _ _ e => ⟨fun x hx => sub x (List.mem_cons_of_mem _ hx), e⟩
    · rintro ⟨⟨⟨F, W, V⟩, _, _⟩, _⟩ rfl
      obtain ⟨nd, a, z, c, e₁, e₂, st⟩ := k
      obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
      refine Run.on_ready ⟨by simpa using st j (sub j List.mem_cons_self), by simp [show F.spoiled = ∅ from c.1]⟩ ⟨nd, a, z, c, e₁, e₂, fun x hx => ?_⟩
      by_cases e : x = j
      · simp [Front.move, e, new]
      · simpa [Front.move, e] using st x hx
    · cases r
      exacts [Goes.pure fun _ => id, holds_goes j _]
  · rw [m.notice]
    rintro u b ⟨-, -, a, z, c, e₁, e₂, st⟩
    refine ends_pure ⟨rfl, ?_⟩
    generalize outOf u.1 = v at a z c e₁ e₂ st
    obtain ⟨⟨s, _⟩, _⟩ := v
    obtain rfl := e₁
    obtain rfl := e₂
    exact ⟨⟨nofun, rfl, fun x hx => (a x hx).1⟩, fun μ => ⟨fun j hj => by simpa using st j hj, rfl, c.2, id, rfl, z, fun x hx => (a x hx).2⟩⟩
end Clerk

end RobustTables.Witness.Knitted
