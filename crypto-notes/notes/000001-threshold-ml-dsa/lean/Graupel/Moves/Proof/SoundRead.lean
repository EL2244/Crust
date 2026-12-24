import Graupel.Moves.Proof.SoundOrder
import Graupel.Moves.Proof.SoundDoor
/-! # One mark and one read -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-- Inputs that go with a party's string. -/
def Coined : PrfIn CT → Prop | .base (.coins ..) | .draw .. | .capsule .. => True | _ => False
/-- The string of the input is new or belongs to h, and a fresh input was not read. -/
def Sole (w : World E L kem) (h : Label L kem.CT) (x : PrfIn kem.CT) : Prop :=
  (Coined x → (∃ k x' b, tagOf x' = tagOf x ∧ .used h k x' b ∈ w.v.log) ∨ ∀ h' k x' b, tagOf x' = tagOf x → .used h' k x' b ∉ w.v.log) ∧
  (Once x → ∀ k b, .used h k x b ∉ w.v.log)
/-- A stream of a run asks that the run has its mark. -/
def Marked (w : World E L kem) : PrfIn kem.CT → Prop | .point rid .. => .joined rid ∈ w.l | _ => True
variable {e : Mark L kem.CT} {h : Label L kem.CT} {k : Key} {x : PrfIn kem.CT}
theorem claims_cases (u : e.Claims h k x) : e = .event (.used h k x true) ∨ ∃ s a c, e = .kept s k a c ∧ h = .hk s ∧ x = .coinKey a c := by
  unfold Mark.Claims at u; split at u
  · obtain ⟨rfl, rfl, rfl⟩ := u; exact .inl rfl
  · obtain ⟨rfl, rfl, rfl⟩ := u; exact .inr ⟨_, _, _, rfl, rfl, rfl⟩
  · exact u.elim
theorem uses_cases (u : e.Uses h k x) : (∃ b, e = .event (.used h k x b)) ∨ ∃ s a c, e = .kept s k a c ∧ h = .hk s ∧ x = .coinKey a c :=
  u.elim (fun u => (claims_cases u).imp_left fun u => ⟨_, u⟩) fun u => .inl ⟨_, u⟩
theorem uses_used (b : Bool) : (Mark.event (.used h k x b)).Uses h k x := by
  cases b; exacts [.inr rfl, .inl ⟨rfl, rfl, rfl⟩]
theorem KeyFits.unique (i : Inv C w) (f : Fine C w) {k'} (a : KeyFits w k h) (a' : KeyFits w k' h) : k = k' := by
  cases h with
  | hk s => exact a.trans a'.symm
  | coin s o => exact a.2.trans a'.2.symm
  | pair c o x y =>
    obtain ⟨p, q, n, rfl, rfl, u, rfl⟩ := a; obtain ⟨p', q', n', lo, hi, u', rfl⟩ := a'
    have : p = p' ∧ q = q' ∨ p = q' ∧ q = p' := by
      simp only [Fin.ext_iff, Fin.coe_min, Fin.coe_max, ne_eq] at *; omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, (i.base f).pairs c _ _ o n u u']
  | capsule c x y => exact (wrap_unique f.2.1 ((i.log _).1 a) ((i.log _).1 a')).1
  | link =>
    obtain ⟨s, r, j, u, rfl⟩ := a; obtain ⟨s', r', j', u', rfl⟩ := a'
    exact (i.base f).links _ _ _ _ _ _ _ u u'
/-- Before a mark that keeps the ledger calm, the state is fine. -/
theorem Inv.fine (i : Inv C w) (a : w.tr.Alive C.F C.handle) (c : Calm C (e :: w.l)) : Fine C w ∧ ¬ Steady.Rare w.l e :=
  have c' := c.mono (List.suffix_cons ..)
  ⟨⟨a, c'.1, i.clean.clash c'⟩, fun u => c.1 (ever_cons.2 (.inl u))⟩
theorem Fine.last {w' : World E L kem} (f : Fine C w') {l} (m : e :: l <:+ w'.l) : ¬ Steady.Rare l e ∧ ¬ Clash l e :=
  ⟨fun u => f.2.1 ⟨e, l, m, u⟩, fun u => f.2.2 ⟨e, l, m, u⟩⟩
/-- A mark that is no event, no kept share and not odd. -/
theorem Inv.mark (i : Inv C w) (n : (∀ y, e ≠ .event y) ∧ (∀ s k a c, e ≠ .kept s k a c) ∧ e ≠ .odd)
    (fit : Fine C (w.mark e) → Fits C (w.mark e) e) : Inv C (w.mark e) where
  log y := (i.log y).trans ⟨List.mem_cons_of_mem _, fun m => (List.mem_cons.1 m).resolve_left fun u => n.1 y u.symm⟩
  clean := i.clean.cons fun _ => by
    rintro (u | ⟨h, k, x, u, -⟩)
    · exact n.2.2 u
    · rcases uses_cases u with ⟨_, u⟩ | ⟨_, _, _, u, -⟩; exacts [n.1 _ u, n.2.1 _ _ _ _ u]
  base f := (i.base (f.anti (Quiet.mark w e).toGrows)).quiet (Quiet.mark w e) fun _ m =>
    (List.mem_cons.1 m).elim (fun u => .inr (u ▸ fit f)) .inl
theorem Inv.log_note (i : Inv C w) (y z : Event L kem.CT) : z ∈ (w.note y).v.log ↔ .event z ∈ (w.note y).l := by
  simp [World.note, Vault.note, i.log]
/-- An event that is no read under a name. -/
theorem Inv.note (i : Inv C w) {y : Event L kem.CT} (n : ∀ h k x b, y ≠ .used h k x b) : Inv C (w.note y) where
  log := i.log_note y
  clean := i.clean.cons fun _ => by
    rintro (u | ⟨h, k, x, u, -⟩)
    · cases u
    · rcases uses_cases u with ⟨_, u⟩ | ⟨_, _, _, u, -⟩ <;> cases u; exact n _ _ _ _ rfl
  base f := (i.base (f.anti (Quiet.note w y).toGrows)).quiet (Quiet.note w y) fun _ m => (List.mem_cons.1 m).elim
    (fun u => .inr (by subst u; cases y <;> first | trivial | exact (n _ _ _ _ rfl).elim)) .inl
/-- The warning on a call that is not odd. -/
theorem Inv.odd (i : Inv C w) (a : w.tr.Alive C.F C.handle) {p : Prop} [Decidable p] (n : Fine C w → ¬ p) :
    Inv C { w with l := (if p then [.odd] else []) ++ w.l } := by
  split
  · exact ⟨fun y => by simp [i.log], i.clean.cons fun c _ => n (i.fine a c).1 ‹_›,
      fun f => ((f.last (List.suffix_refl _)).2 (.inl rfl)).elim⟩
  · exact i
theorem three {α : Type} {A B : α → Prop} (a : ∀ x y, A x → A y → x = y) (b : ∀ x y, B x → B y → x = y) {x y z : α} (p : A x ∨ B x)
    (q : A y ∨ B y) (r : A z ∨ B z) (n : y ≠ x) (n' : z ≠ x) (n'' : y ≠ z) : False := by
  rcases p with p | p <;> rcases q with q | q <;> rcases r with r | r <;>
    first | exact n (a _ _ q p) | exact n (b _ _ q p) | exact n' (a _ _ r p) | exact n' (b _ _ r p) | exact n'' (a _ _ q r) | exact n'' (b _ _ q r)
theorem no_clash (i : Inv C w) (f : Fine C w) {b : Bool} (n : ∀ c d, x ≠ .coinKey c d) (key : KeyFits w k h) (fit : InFits C w h b x)
    (sole : Sole w h x) (marked : Marked w x) : ¬ Clash w.l (.event (.used h k x b)) := by
  have B := i.base f
  have old {e h' k' x'} (m : e ∈ w.l) (u : e.Uses h' k' x') (t : tagOf x' = tagOf x) : ∃ b, .used h' k' x' b ∈ w.v.log ∧ InFits C w h' b x' := by
    rcases uses_cases u with ⟨b, rfl⟩ | ⟨_, _, _, -, -, rfl⟩
    exacts [⟨b, (i.log _).2 m, (B.marks _ m).2⟩, (n _ _ (tagOf_eq (.inr (.inl ⟨_, _, rfl⟩)) t.symm)).elim]
  have claimed {e h' k' x'} (m : e ∈ w.l) (u : e.Claims h' k' x') (t : ∀ c d, x' ≠ .coinKey c d) : KeyFits w k' h' ∧ InFits C w h' true x' := by
    rcases claims_cases u with rfl | ⟨_, _, _, -, -, rfl⟩
    exacts [B.marks _ m, (t _ _ rfl).elim]
  have kept {s rid} (u : Keeps w.v s (some rid)) : .joined rid ∈ w.l := by
    obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 u.1.symm
    obtain ⟨_, _, -, -, j, -⟩ := B.origin s o e; exact j
  rintro (u | ⟨h₀, k₀, x₀, u, c⟩)
  · cases u
  obtain ⟨rfl, rfl, rfl⟩ : h₀ = h ∧ k₀ = k ∧ x₀ = x := by
    rcases uses_cases u with ⟨_, u⟩ | ⟨_, _, _, u, -⟩ <;> cases u; exact ⟨rfl, rfl, rfl⟩
  rcases c with ⟨t, h', ne, k', x', g, e', m, u'⟩ | ⟨t, h₁, n₁, h₂, n₂, ne, ⟨k₁, e₁, m₁, u₁⟩, k₂, e₂, m₂, u₂⟩ | ⟨k', ne, x', e', m, u'⟩ |
    ⟨rid, lo, hi, pad, rfl, u, h', k', lo', hi', pad', p, p', ne, e', m, u'⟩ | ⟨t, e', m, u'⟩ | ⟨_, _, _, _, _, _, u, -⟩ |
    ⟨_, _, _, u, -⟩ | ⟨rid, ⟨s, rfl⟩ | ⟨c, x, y, rfl⟩ | ⟨_, _, _, rfl⟩, ne⟩
  · obtain ⟨b', m', fit'⟩ := old m u' g
    have coined (c : Coined x₀) : False := by
      rcases sole.1 c with ⟨κ, z, a, g', m''⟩ | no
      · exact ne (name_unique f.2.2 ((i.log _).1 m'') m (uses_used a) u' (fun v => t (tagOf_eq (.inl v) g'.symm ▸ v)) (g.trans g'.symm)).symm
      · exact no _ _ _ _ g m'
    rcases x₀ with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> try first | exact coined trivial | exact t trivial | exact n _ _ rfl
    · obtain rfl := tagOf_eq (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) g
      obtain ⟨c, o, rfl, z⟩ := fit; obtain ⟨c', o', rfl, z'⟩ := fit'
      obtain ⟨rfl, rfl⟩ := z.unique f.1 B.top z'; exact ne rfl
    · obtain rfl := tagOf_eq (.inr (.inr (.inr ⟨_, _, _, _, rfl⟩))) g
      obtain ⟨c, o, rfl, z⟩ := fit; obtain ⟨c', o', rfl, z'⟩ := fit'
      obtain ⟨rfl, rfl⟩ := z.unique f.1 B.top z'; exact ne rfl
  · obtain ⟨a₁, b₁⟩ := claimed m₁ u₁ n; obtain ⟨a₂, b₂⟩ := claimed m₂ u₂ n
    have T (rid a b) (x y : Label L kem.CT) : Toward w x rid a b → Toward w y rid a b → x = y := Toward.unique B f
    rcases x₀ with _ | _ | _ | _ | _ | _ | _ | _ <;> try exact t.elim
    · obtain ⟨c, s, d, rfl, z⟩ := b₁; obtain ⟨c', s', d', rfl, z'⟩ := b₂
      obtain rfl := Option.some.inj (z.symm.trans z')
      obtain ⟨-, rfl, rfl⟩ := wrap_unique f.2.1 ((i.log _).1 a₁) ((i.log _).1 a₂); exact ne rfl
    · exact three (T _ _ _) (T _ _ _) fit b₁ b₂ n₁ n₂ ne
    · exact three (T _ _ _) (T _ _ _) fit.1 b₁.1 b₂.1 n₁ n₂ ne
    · exact three (T _ _ _) (T _ _ _) fit b₁ b₂ n₁ n₂ ne
  · refine ne (KeyFits.unique i f ?_ key)
    rcases uses_cases u' with ⟨b, rfl⟩ | ⟨_, _, _, rfl, rfl, -⟩
    exacts [(B.marks _ m).1, (B.marks _ m).1]
  · obtain rfl : b = true := by rcases claims_cases u with u | ⟨_, _, _, u, -⟩ <;> cases u; rfl
    obtain ⟨l, g, s, r, y, a, v, rfl⟩ := fit.2 rfl
    obtain ⟨l', g', s', r', y', a', v', rfl⟩ := (claimed m u' fun _ _ => nofun).2.2 rfl
    obtain rfl : lo' = lo := by rw [← old_party l, ← old_party l', p]
    obtain rfl : hi' = hi := by rw [← new_party g, ← new_party g', p']
    obtain ⟨rfl, rfl, rfl⟩ := a.unique B f a'
    exact ne (by rw [Option.some.inj (v'.symm.trans v)])
  · obtain ⟨b', m', -⟩ := old m u' rfl; exact sole.2 t _ _ m'
  · cases u
  · cases u; exact n _ _ rfl
  · exact ne (kept key.1)
  · obtain ⟨_, _, -, -, -, u, -⟩ := key; exact ne (kept u)
  · exact ne marked
theorem Inv.used (i : Inv C w) (a : w.tr.Alive C.F C.handle) {b : Bool} (n : ∀ c d, x ≠ .coinKey c d)
    (fit : Fine C w → ¬ Steady.Rare w.l (.event (.used h k x b)) → KeyFits w k h ∧ InFits C w h b x ∧ Sole w h x ∧ Marked w x) :
    Inv C (w.note (.used h k x b)) where
  log := i.log_note _
  clean := i.clean.cons fun c => have f := i.fine a c; have u := fit f.1 f.2; no_clash i f.1 n u.1 u.2.1 u.2.2.1 u.2.2.2
  base f :=
    have q := Quiet.note w (.used h k x b); have f' := f.anti q.toGrows; have u := fit f' (f.last (List.suffix_refl _)).1
    (i.base f').quiet q fun _ m => (List.mem_cons.1 m).elim (fun v => .inr (v ▸ ⟨u.1.mono q.le, u.2.1.mono q.le⟩)) .inl
/-- The three forms of a read. -/
theorem read_cases {ek u y} (R : needs C s ek (.prf u k x) w y w') :
    (∃ h, w.v.label s u = some h ∧ w.v.Hidden h ∧ (w' = w.note (.used h k x true) ∨ w' = w ∧ ∃ c d, x = .coinKey c d) ∧
      (Plain x → y = value C h x)) ∨
    (∃ h, w.v.label s u = some h ∧ ¬ w.v.Hidden h ∧ Asks C k x (w.note (.used h k x false)) y w') ∨
    w.v.label s u = none ∧ Asks C k x w y w' := by
  simp only [needs] at R; split at R
  · split at R
    · refine .inl ⟨_, ‹_›, ‹_›, ?_, R.2⟩
      cases x <;> first | exact .inl R.1 | exact .inr ⟨R.1, _, _, rfl⟩
    · exact .inr (.inl ⟨_, ‹_›, ‹_›, R⟩)
  · exact .inr (.inr ⟨‹_›, R⟩)
/-- One read of the store of s. -/
theorem Inv.read (i : Inv C w) (a : w.tr.Alive C.F C.handle) {ek u y} (R : needs C s ek (.prf u k x) w y w') (n : ∀ c d, x ≠ .coinKey c d)
    (fit : ∀ h b, w.v.label s u = some h → (b = true ↔ w.v.Hidden h) → Fine C w → ¬ Steady.Rare w.l (.event (.used h k x b)) →
      KeyFits w k h ∧ InFits C w h b x ∧ Sole w h x ∧ Marked w x) : Inv C w' := by
  rcases read_cases R with ⟨h, l, v, rfl | ⟨-, _, _, u⟩, -⟩ | ⟨h, l, v, rfl, -⟩ | ⟨-, rfl, -⟩
  exacts [i.used a n (fit h _ l (by simp [v])), (n _ _ u).elim, (i.used a n (fit h _ l (by simp [v]))).note nofun, i.note nofun]
/-- What a read adds. -/
theorem read_adds {ek u y} (R : needs C s ek (.prf u k x) w y w') : Quiet w w' ∧ w'.tr = w.tr ∧
    (∀ e ∈ w'.l, e ∈ w.l ∨ e = .event (.asked k x) ∨ ∃ h b, w.v.label s u = some h ∧ e = .event (.used h k x b)) ∧
    (∀ e ∈ w'.v.log, e ∈ w.v.log ∨ e = .asked k x ∨ ∃ h b, w.v.label s u = some h ∧ e = .used h k x b) ∧
    ∀ h, w.v.label s u = some h → w.v.Hidden h → (∀ c d, x ≠ .coinKey c d) → .used h k x true ∈ w'.v.log := by
  rcases read_cases R with ⟨h, l, v, rfl | ⟨rfl, _, _, u⟩, -⟩ | ⟨h, l, v, rfl, -⟩ | ⟨l, rfl, -⟩
  · refine ⟨.note .., rfl, ?_, ?_, ?_⟩ <;> simp +contextual [World.note, Vault.note, l]
  · exact ⟨.refl _, rfl, fun _ => .inl, fun _ => .inl, fun _ _ _ n => (n _ _ u).elim⟩
  · refine ⟨(Quiet.note ..).trans (.note ..), rfl, ?_, ?_, ?_⟩ <;> simp +contextual [World.note, Vault.note, l, v]
  · refine ⟨.note .., rfl, ?_, ?_, ?_⟩ <;> simp +contextual [World.note, Vault.note, l]
/-- A read under a name that is hidden, or that was hidden at an earlier read of this input, gives the value of the name. -/
theorem read_value (i : Inv C w) {ek u y} (R : needs C s ek (.prf u k x) w y w') (f : Fine C w') (l : w.v.label s u = some h) (p : Plain x)
    (c : w.v.Hidden h ∨ .used h k x true ∈ w.v.log) : y = value C h x ∧ .used h k x true ∈ w'.v.log := by
  have q := (read_adds R).1
  rcases read_cases R with ⟨h', l', v, e | ⟨-, _, _, rfl⟩, z⟩ | ⟨h', l', v, e, z⟩ | ⟨l', -⟩
  · obtain rfl := Option.some.inj (l.symm.trans l'); exact ⟨z p, e ▸ List.mem_cons_self⟩
  · exact p.elim
  · obtain rfl := Option.some.inj (l.symm.trans l')
    have m := c.resolve_left v
    refine ⟨?_, q.log m⟩
    rcases g : (w.note (.used h k x false)).v.shown k x with _ | h'
    · have := List.findSome?_eq_none_iff.1 g _ (List.mem_cons_of_mem _ m)
      exact absurd this (by simpa [Vault.Hidden, World.note, Vault.note] using not_and.1 v)
    · obtain ⟨a, ma, ea⟩ := List.exists_of_findSome?_eq_some g
      split at ea
      · split_ifs at ea with t
        obtain ⟨rfl, t, -⟩ := t; cases ea
        obtain rfl := tagOf_eq (.inl (by cases x <;> trivial)) t
        have ma := (List.mem_cons.1 ma).resolve_left nofun
        obtain rfl := claim_unique f.2.1 f.2.2 (q.l.subset ((i.log _).1 m)) (q.l.subset ((i.log _).1 ma)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
        exact z _ g p
      · cases ea
  · cases l.symm.trans l'
end Graupel.Reshare.Moves.Sound
