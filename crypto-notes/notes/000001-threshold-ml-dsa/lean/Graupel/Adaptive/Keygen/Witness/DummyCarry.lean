import Graupel.Adaptive.Keygen.Witness.DummyMirror
/-! # Pads that carry an offset: the run follows a run on the moved secrets -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Dummy
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure)
open Graupel.Keygen.Whole (Names View Reply Message Padded honest lead handed)
open Graupel.Keygen.Whole.Relay (sure_pos sure_neg mem_honest)
open Padding
abbrev Values := Keygen.Whole.Cell → Moulin.Fp
abbrev asPad (y : Values) : Padded := (y, 0, 0, 0)
abbrev asHeld (y : Values) : Keygen.Whole.Held := (y, 0, 0, 0)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {α : Type} {g : (z : Ask) → z.Ans} {d d' : Keygen.Whole.Drawn}
  {u : Party → Keygen.Whole.Held} {U : Pads.Edge → Padded} {y : Values}

/-! ## The layer of pads with another rule for falls -/
variable (T N D F d u U) in
def carried (o : Padded) (x : Pads.Call T N F) (s : Pads.Cover × Bool × Stand T N D F) : Code (x.Ans T N D F × Pads.Cover × Bool × Stand T N D F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((Pads.answer T N D F (Back.carry N o) x s.1).via (Padding.table T N D F U)).serve (game T N D F d u) s.2
theorem sure_carried {o : Padded} {p : Actor T N D F α} {s} {P : α × Bool × Stand T N D F → Prop}
    (h : ∀ U, Sure g (p.serve (carried T N D F d u U o) (.start (Back.carrier N o), s)) fun r => P (r.1, r.2.2)) :
    Sure g ((aside (fun _ => unif Padded) (Prod.fst <$> p.serve (Pads.answer T N D F (Back.carry N o)) (.start (Back.carrier N o)))).serve
      (game T N D F d u) s) P := by
  have nest (U) (p : Actor T N D F α) (k s) (h : Sure g (p.serve (carried T N D F d u U o) (k, s)) fun r => P (r.1, r.2.2)) :
      Sure g (((p.serve (Pads.answer T N D F (Back.carry N o)) k).via (Padding.table T N D F U)).serve (game T N D F d u) s) fun r => P (r.1.1, r.2) := by
    induction p generalizing k s with
    | ret a => exact h
    | draw q f ih => exact fun b m => ih b k s (h b m)
    | ask x f ih =>
      show Sure g (Prog.serve _ (Prog.via _ (Pads.answer T N D F (Back.carry N o) x k >>= _)) s) _
      rw [via_bind]
      exact sure_serve_bind.2 ((sure_map.1 (sure_bind.1 h)).mono fun r a => ih _ _ _ a)
  unfold aside
  rw [serve_map]
  refine sure_map.2 (sure_kept (P := P) _ _ _ fun U _ => ?_)
  rw [via_map, serve_map]
  exact sure_map.2 (nest U p _ _ (h U))

/-! ## Shares that differ at party 1 -/
def lifted (y : Values) (s : Run) : Run := { s with held := update s.held 1 (s.held 1 + asHeld y) }
/-- The vector y has entries on s₂ alone. -/
def OnKey (y : Values) : Prop := ∀ c, (∀ i, c ≠ .secret (.s2 i)) → y c = 0
theorem form_key (key : OnKey y) {v : View} (zero : v.weights = 0) (f z one) : v.form f (z + y) one = v.form f z one := by
  suffices ∑ c, (f.factor v.table v.bits v.weights c : Moulin.Fp) * (z + y) c = ∑ c, (f.factor v.table v.bits v.weights c : Moulin.Fp) * z c by
    unfold View.form Keygen.Whole.Form.on; rw [this]
  refine sum_congr rfl fun c _ => ?_
  by_cases e : ∃ i, c = .secret (.s2 i)
  · obtain ⟨i, rfl⟩ := e
    have : f.factor v.table v.bits v.weights (.secret (.s2 i)) = 0 := by
      cases f <;> try rfl
      simp [Keygen.Whole.Form.factor, zero, Keygen.Whole.Relay.Rates.weight_zero, Keygen.Whole.Cells.digit_zero]
    rw [this]; simp
  · rw [Pi.add_apply, key c fun i q => e ⟨i, q⟩, add_zero]
theorem share_key (key : OnKey y) {v : View} (zero : v.weights = 0) (h : Keygen.Whole.Held) (own one ι) :
    v.share (h + asHeld y) own one ι = v.share h own one ι + if ι = 23 then (asPad y) else 0 := by
  have form (f) : v.form f ((h + asHeld y).1 + one • v.shift) one = v.form f (h.1 + one • v.shift) one := by
    rw [Prod.fst_add, add_right_comm]; exact form_key key zero ..
  have rest : (h + asHeld y).2 = h.2 := add_zero _
  unfold View.share View.check
  simp only [form, rest]
  split
  · simp; funext c; simp only [Pi.add_apply]; ring
  iterate 6 simp
  · rw [if_neg ‹_›, add_zero]
theorem check_key (v : View) (h : Keygen.Whole.Held) : v.check (h + asHeld y) = v.check h := by
  have rest : (h + asHeld y).2 = h.2 := add_zero _
  unfold View.check; rw [rest]
theorem take_value {v : View} {ι r p} (none : ∀ ω, g (.inr (.claims ω)) = 0) (zero : v.weights = 0) (e : v.take ι r = some p) :
    ∃ v' : View, Sure (still g) p (· = v') ∧ v'.weights = 0 := by
  unfold View.take at e
  split at e <;> cases e
  all_goals first | exact ⟨_, rfl, zero⟩ | exact ⟨_, rfl, none _⟩
theorem take_begin {v : View} {ι r p} (e : v.take ι r = some p) : ι = 22 ↔ r = .begin := by
  unfold View.take at e
  split at e <;> cases e <;> simp
variable {s : Run} {C : Finset Party} {i : Party} {r : Reply} {O a}
/-- All views have the weights 0. -/
def Flat (s : Run) : Prop := ∀ j ι v, s.sent j ι = some v → v.weights = 0
theorem Flat.view (h : Flat s) (i) : (s.view i).weights = 0 := by
  unfold Run.view
  rcases e : s.sent i (s.round i) with _ | v
  exacts [rfl, h _ _ _ e]
/-- The message with y added to the padded field. -/
def raised (y : Values) (c : Prop) : Message ⊕ Secrets → Message ⊕ Secrets
  | .inl m => .inl { m with padded := m.padded + if c then (asPad y) else 0 }
  | z => z
theorem step_key (key : OnKey y) (none : ∀ ω, g (.inr (.claims ω)) = 0) (flat : Flat s) : ∃ z,
    Sure g (s.step T N C (fun _ => True) i r O a) (· = z) ∧ Flat z.2 ∧ ((∀ j, s.round j = 21) → z = (Option.none, s)) ∧
    Sure g ((lifted y s).step T N C (fun _ => True) i r O a) (· = (z.1.map (raised y (i = 1 ∧ r = .begin)), lifted y z.2)) := by
  unfold Run.step
  dsimp only
  show ∃ z, _ ∧ _ ∧ _ ∧ Sure g (((s.view i).take (s.round i) r).elim _ _) _
  rcases e : (s.view i).take (s.round i) r with _ | p
  · exact ⟨_, rfl, flat, fun _ => rfl, rfl⟩
  obtain ⟨v, run, zero⟩ := take_value none (flat.view i) e
  refine ⟨_, sure_map.2 ((sure_views run).mono fun _ q => by subst q; rfl), ?_, fun q => ?_, sure_map.2 ((sure_views run).mono ?_)⟩
  · have keeps : (s.note T N C i O r).sent = s.sent := by cases r <;> first | rfl | (simp only [Run.note]; split_ifs <;> rfl)
    split_ifs
    · exact fun j ι v q => flat j ι v (keeps ▸ q)
    · intro j ι v' q
      change update (s.note T N C i O r).sent i (update ((s.note T N C i O r).sent i) _ (some v)) j ι = some v' at q
      rw [keeps] at q
      by_cases c : j = i
      · subst c
        rw [update_self] at q
        by_cases c : ι = s.round j + 1
        · rw [c, update_self] at q; cases q; exact zero
        · rw [update_of_ne c] at q; exact flat _ _ _ q
      · rw [update_of_ne c] at q; exact flat _ _ _ q
    · exact flat
  · rw [q i] at e; cases r <;> cases e
  rintro _ rfl
  have note : (lifted y s).note T N C i O r = lifted y (s.note T N C i O r) := by
    cases r <;> try rfl
    show (if s.handle.isSome then _ else _) = lifted y (if s.handle.isSome then _ else _)
    split_ifs <;> rfl
  have held : (s.note T N C i O r).held = s.held := by cases r <;> first | rfl | (simp only [Run.note]; split_ifs <;> rfl)
  show (if ¬ s.Passes T N C (fun _ => True) i O (s.view i) _ (s.round i) then _ else if s.round i = 31 then _ else _) = _
  rw [note]
  split_ifs with pass last
  · rfl
  swap
  · rfl
  have first : s.round i + 1 = 23 ↔ r = .begin := by rw [← take_begin e]; omega
  generalize s.note T N C i O r = t
  show (some (Sum.inl ((lifted y t).send T N C a i (s.round i + 1) _).1), ((lifted y t).send T N C a i (s.round i + 1) _).2) = _
  generalize s.round i + 1 = ι at first
  by_cases one : i = 1
  · subst one
    have e₁ : (lifted y t).held 1 = t.held 1 + asHeld y := by simp [lifted]
    simp only [Run.send, e₁, share_key key zero, check_key, Option.map_some, raised, true_and, ← first]
    split_ifs <;> rfl
  · have e₁ : (lifted y t).held i = t.held i := by simp [lifted, one]
    simp only [Run.send, e₁, Option.map_some, raised, one, false_and, if_false, add_zero]
    rfl

/-! ## The two runs -/
variable (y U) in
def shifted (z : Pads.Edge) : Padded := U z + if z.2.1 = 23 then (Pi.single (0, 1) (asPad y) : Party × Party → Padded) z.1 else 0
/-- A party other than 0 has fallen. -/
def Other (a : Bool × Stand T N D F) : Prop := ∃ i, i ≠ 0 ∧ i ∈ fallen T N F a.2.2.2.1
/-- The state of the run on the moved secrets. -/
def ahead (y : Values) (a : Pads.Cover × Bool × Stand T N D F) : Pads.Cover × Bool × Stand T N D F :=
  ({ a.1 with moved := 0, adds := 0 }, a.2.1, a.2.2.1, if a.2.1 then lifted y a.2.2.2.1 else a.2.2.2.1, a.2.2.2.2)
structure Fine (y : Values) (a : Pads.Cover × Bool × Stand T N D F) : Prop where
  adds : a.1.adds = Back.carrier N (asPad y)
  sync : a.1.fallen = fallen T N F a.2.2.2.2.1
  moved : a.1.fallen = ∅ ∧ a.1.moved = 0 ∨ a.1.fallen = {0} ∧ a.1.moved = Pi.single (0, 1) (asPad y)
  flat : Flat a.2.2.2.1 ∧ ∀ j, (a.1.view j).weights = 0
  early : ¬ a.2.1 → ∀ j, a.2.2.2.1.round j = 21
theorem lead_none (two : 2 ≤ N) : lead N ∅ = 0 := le_antisymm (lead_le (mem_honest.2 ⟨by show 0 < N; omega, notMem_empty _⟩)) (Fin.zero_le _)
theorem lead_zero (two : 2 ≤ N) : lead N {0} = 1 := by
  have m : (1 : Party) ∈ honest N {0} := mem_honest.2 ⟨by show 1 < N; omega, by decide⟩
  have n : lead N {0} ∈ honest N {0} := by rw [lead, dif_pos ⟨_, m⟩]; exact min'_mem _ _
  have := (mem_honest.1 n).2
  exact le_antisymm (lead_le m) (Fin.one_le_of_ne_zero fun e => this (mem_singleton.2 e))
theorem other_stays {x a} (easy : EasyCall T N F x) (bad : Other a) : Sure g (game T N D F d u x a) (Other ·.2) := by
  obtain ⟨β, ω, s, c, l⟩ := a
  obtain ⟨j, e, m⟩ := bad
  rcases x with ((((z | z) | _ | _ | _)) | z | ⟨i, r, O, y⟩ | i) | n <;> try exact easy.elim
  · exact sure_map.2 (sure_pos trivial ⟨j, e, m⟩)
  · exact ⟨j, e, m⟩
  · by_cases hi : i ∈ honest N (fallen T N F c)
    · rw [game_reply hi]
      refine sure_map.2 (Graupel.Control.sure_all _ fun y => ⟨j, e, ?_⟩)
      rcases y.1.bind Sum.getRight? with _ | p
      exacts [m, (fallen_congr (events_pub _ _)).symm ▸ m]
    · exact sure_map.2 (sure_pos hi ⟨j, e, m⟩)
  · by_cases lt : N ≤ i.val
    · exact sure_map.2 (sure_pos lt ⟨j, e, m⟩)
    refine (fall_does lt).mono ?_
    rintro _ rfl
    split_ifs
    exacts [⟨j, e, Small.fallen_add ▸ mem_insert_of_mem m⟩, ⟨j, e, m⟩]
  · exact ⟨j, e, m⟩
theorem other_kept {p : Player T N D F α} (easy : Only (EasyCall T N F) p) {a} (bad : Other a) : Sure g (p.serve (game T N D F d u) a) (Other ·.2) := by
  induction p generalizing a with
  | ret x => exact bad
  | draw q k ih => exact fun b _ => ih b (easy b) bad
  | ask x k ih => exact sure_bind.2 ((other_stays easy.1 bad).mono fun r m => ih _ (easy.2 _) m)
theorem side_shift (two : 2 ≤ N) {k : Pads.Cover} (adds : k.adds = Back.carrier N (asPad y))
    (moved : k.fallen = ∅ ∧ k.moved = 0 ∨ k.fallen = {0} ∧ k.moved = Pi.single (0, 1) (asPad y)) (hi : i ∉ k.fallen) (ι v) :
    side N (-1) (fun p => shifted U y (p, ι, v) + if ι = 23 then (0 : Party × Party → Padded) p else 0) i + (if ι = 23 ∧ i = 1 then (asPad y) else 0) =
      side N (-1) (fun p => U (p, ι, v) + if ι = 23 then k.moved p else 0) i + if ι = 23 then k.adds k.fallen i else 0 := by
  by_cases c : ι = 23
  swap
  · simp [shifted, c]
  simp only [shifted, c, if_true, true_and, Pi.zero_apply, add_zero, adds, Back.carrier]
  rcases moved with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · rw [lead_none two, show (fun p => U (p, 23, v) + (Pi.single (0, 1) (asPad y) : Party × Party → Padded) p) =
      (fun p => U (p, 23, v)) + Pi.single (0, 1) (asPad y) from rfl, side_add, side_single _ _ (by decide) (by show 1 < N; omega)]
    simp only [Pi.zero_apply, add_zero]
    split_ifs with e e' e' <;> first | (subst e; exact absurd e' (by decide)) | (rw [neg_smul, one_smul]; abel) | simp
  · rw [lead_zero two]
theorem handed_key (hC : (1 : Party) ∉ C) (one : 1 < N) (n : Names) (w : Keygen.Whole.Held) :
    handed N C (mixed C n (update u 1 (u 1 + asHeld y))) (w + asHeld y) =
      update (handed N C (mixed C n u) w) 1 (handed N C (mixed C n u) w 1 + asHeld y) := by
  have each (j : Party) : mixed C n (update u 1 (u 1 + asHeld y)) (some j) = mixed C n u (some j) + if j = 1 then asHeld y else 0 := by
    by_cases e : j = 1
    · subst e; simp [mixed, hC]
    · simp [mixed, e]
  have all (j : Party) : handed N C (mixed C n (update u 1 (u 1 + asHeld y))) (w + asHeld y) j =
      handed N C (mixed C n u) w j + if j = 1 then asHeld y else 0 := by
    unfold handed
    by_cases l : j = lead N C
    · rw [if_pos l, if_pos l, sum_congr rfl fun i _ => each i, sum_add_distrib, sum_ite_eq']
      have : mixed C n (update u 1 (u 1 + asHeld y)) none = mixed C n u none := rfl
      rw [this]
      by_cases e : j = 1
      · rw [if_neg (by simp [e]), if_pos e]; abel
      · rw [if_pos (mem_filter.2 ⟨mem_univ _, one, Ne.symm e⟩), if_neg e]; abel
    · rw [if_neg l, if_neg l, each]
  funext j
  rw [all]
  by_cases e : j = 1
  · subst e; simp
  · simp [e]
theorem covered_key {k : Pads.Cover} {ι y₁ y₂} {c : Prop} {_ : Decidable (i = 1 ∧ c)} (first : ι = 23 ↔ c) (m : Message)
    (sides : y₁ + (if ι = 23 ∧ i = 1 then asPad y else 0) = y₂ + if ι = 23 then k.adds k.fallen i else 0) :
    Pads.covered { k with moved := 0, adds := 0 } i ι y₁ { m with padded := m.padded + if i = 1 ∧ c then asPad y else 0 } = Pads.covered k i ι y₂ m := by
  unfold Pads.covered
  dsimp only
  congr 1
  by_cases e : ι = 23
  · subst e
    have a : ¬ ((23 : ℕ) = 24 ∨ (23 : ℕ) = 30) := by decide
    have b : ¬ (23 : ℕ) = 31 := by decide
    simp only [a, b, if_false, if_true, first.1 rfl, and_true, true_and, Pi.zero_apply, add_zero] at sides ⊢
    rw [← sides]; abel
  · rw [if_neg (fun q => e q.1), if_neg e, add_zero, add_zero] at sides
    rw [if_neg (fun q : i = 1 ∧ c => e (first.2 q.2)), if_neg e, if_neg e, add_zero, sides]
variable (T N D F g d d' u U y) in
/-- Both hosts give one answer, and the states follow, if no party other than 0 falls. -/
def Step (x : Pads.Call T N F) (a : Pads.Cover × Bool × Stand T N D F) : Prop := ∃ z b b',
  Sure g (Padding.served T N D F d' (update u 1 (u 1 + asHeld y)) (shifted U y) x (ahead y a)) (· = (z, b)) ∧
  Sure g (carried T N D F d u U (asPad y) x a) (· = (z, b')) ∧ (Other b.2 ∨ b = ahead y b' ∧ Fine y b')
variable {k : Pads.Cover} {β : Bool} {ω : Party → D.Ω} {c : Config (scheme F T N)} {l : List Release.Entry}
/-- A reply through the layer of pads, for any rule on falls. -/
theorem sure_answer {fell p v} {a : Bool × Stand T N D F} {P} (e : (k.view i).take (k.round i) r = some p) (run : Sure (still g) p (· = v))
    (h : let ι := k.round i + 1; let x := side N (-1) (fun p => U (p, ι, v) + if ι = 23 then k.moved p else 0) i
      Sure g (game T N D F d u (.inl (.reply i r O x.2.2.2)) a) fun z => P (z.1.map (Pads.covered k i ι x), z.1.elim k fun _ => { k with
        round := update k.round i ι, view := update k.view i v, check := if ι = 30 then update k.check i x.2.2.2 else k.check }, z.2)) {b} :
    Sure g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((Pads.answer T N D F fell (.inl (.inl (.reply i r O b))) k).via
      (Padding.table T N D F U)).serve (game T N D F d u) a) P := by
  refine sure_map.2 ?_
  simp only [Pads.answer, e, Option.elim_some, via_bind, total_via, pure_bind]
  refine sure_serve_bind.2 ((sure_views' run).mono ?_)
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine sure_bind.2 (h.mono ?_)
  rintro ⟨_ | m, _⟩ b <;> exact b
theorem sure_absent' {P} (hi : i ∉ honest N (fallen T N F c)) (h : P (Option.none, β, ω, s, c, l)) :
    Sure g (game T N D F d u (.inl (.reply i r O a)) (β, ω, s, c, l)) P := sure_map.2 (sure_pos hi h)
attribute [local irreducible] side Pads.covered Run.step in
theorem step_reply (two : 2 ≤ N) (key : OnKey y) (none : ∀ ω, g (.inr (.claims ω)) = 0) (f : Fine y (k, β, ω, s, c, l)) {b} :
    Step T N D F g d d' u U y (.inl (.inl (.reply i r O b))) (k, β, ω, s, c, l) := by
  have ⟨adds, sync, moved, flat, early⟩ := f
  dsimp only at adds sync moved flat early
  rcases e : (k.view i).take (k.round i) r with _ | p
  · refine ⟨Option.none, _, _, ?_, ?_, .inr ⟨rfl, f⟩⟩
    · unfold Padding.served; simp only [Pads.answer, ahead, e]; rfl
    · unfold carried; simp only [Pads.answer, e]; rfl
  obtain ⟨v, run, zero⟩ := take_value none (flat.2 i) e
  by_cases hi : i ∈ honest N (fallen T N F c)
  swap
  · refine ⟨Option.none, ahead y (k, β, ω, s, c, l), (k, β, ω, s, c, l), sure_answer (k := { k with moved := 0, adds := 0 })
      (a := (β, ω, if β then lifted y s else s, c, l)) e run ?_, sure_answer e run ?_, .inr ⟨rfl, f⟩⟩ <;> exact sure_absent' hi rfl
  have sides := side_shift (U := U) two adds moved (sync ▸ (mem_honest.1 hi).2) (k.round i + 1) v
  generalize e₁ : side N (-1) (fun p => shifted U y (p, k.round i + 1, v) + if k.round i + 1 = 23 then (0 : Party × Party → Padded) p else 0) i = y₁ at sides
  generalize e₂ : side N (-1) (fun p => U (p, k.round i + 1, v) + if k.round i + 1 = 23 then k.moved p else 0) i = y₂ at sides
  have last : y₁.2.2.2 = y₂.2.2.2 := by
    have := congrArg (·.2.2.2) sides
    simp only [Prod.snd_add, adds, Back.carrier] at this
    split_ifs at this <;> simpa using this
  obtain ⟨z, s₁, flat', stays, s₂⟩ := step_key (T := T) (N := N) (C := fallen T N F c) (i := i) (r := r) (O := O) (a := y₂.2.2.2) key none flat.1
  have first : k.round i + 1 = 23 ↔ r = .begin := by rw [← take_begin e]; omega
  have same : fallen T N F (stored c i (z.1.bind Sum.getRight?)) = fallen T N F c := by
    rcases z.1.bind Sum.getRight? with _ | p
    exacts [rfl, fallen_congr (events_pub _ _)]
  refine ⟨(z.1.bind Sum.getLeft?).map (Pads.covered k i (k.round i + 1) y₂), _, ((z.1.bind Sum.getLeft?).elim k fun _ => { k with
    round := update k.round i (k.round i + 1), view := update k.view i v
    check := if k.round i + 1 = 30 then update k.check i y₂.2.2.2 else k.check }, β, ω, z.2, stored c i (z.1.bind Sum.getRight?), l),
    sure_answer (k := { k with moved := 0, adds := 0 }) (a := (β, ω, if β then lifted y s else s, c, l)) e run ?_, sure_answer e run ?_,
    .inr ⟨rfl, ?_⟩⟩
  · dsimp only
    rw [e₁, last]
    cases β
    · obtain rfl := stays (early nofun)
      exact game_reply hi ▸ sure_map.2 (s₁.mono fun _ q => by subst q; rfl)
    refine game_reply hi ▸ sure_map.2 (s₂.mono ?_)
    rintro _ rfl
    rcases z with ⟨_ | m | p, t⟩
    · rfl
    · exact congrArg (fun x => (some x, _)) (covered_key first m sides)
    · rfl
  · dsimp only
    rw [e₂]
    exact game_reply hi ▸ sure_map.2 (s₁.mono fun _ q => by subst q; rfl)
  have late (n : ¬ β) (j) : z.2.round j = 21 := by rw [stays (early n)]; exact early n j
  rcases z.1.bind Sum.getLeft? with _ | m
  · exact ⟨adds, sync.trans same.symm, moved, ⟨flat', flat.2⟩, late⟩
  refine ⟨adds, sync.trans same.symm, moved, ⟨flat', fun j => ?_⟩, late⟩
  show (update k.view i v j).weights = 0
  by_cases c : j = i
  · subst c; rwa [update_self]
  · rw [update_of_ne c]; exact flat.2 j
theorem step_fall (two : 2 ≤ N) (f : Fine y (k, β, ω, s, c, l)) (zero : ¬ N ≤ i.val → i ∉ fallen T N F c ∧ #(fallen T N F c) + 1 < T → i = 0) :
    Step T N D F g d d' u U y (.inl (.inl (.fall i))) (k, β, ω, s, c, l) := by
  have ⟨adds, sync, moved, flat, early⟩ := f
  dsimp only at adds sync moved flat early
  by_cases lt : N ≤ i.val
  · exact ⟨Option.none, _, _, sure_map.2 (sure_bind.2 (sure_map.2 (sure_pos lt rfl))), sure_map.2 (sure_bind.2 (sure_map.2 (sure_pos lt rfl))), .inr ⟨rfl, f⟩⟩
  by_cases room : i ∉ fallen T N F c ∧ #(fallen T N F c) + 1 < T
  swap
  · exact ⟨Option.none, _, _, sure_map.2 (sure_bind.2 ((fall_does lt).mono fun _ q => by rw [q, if_neg room]; rfl)),
      sure_map.2 (sure_bind.2 ((fall_does lt).mono fun _ q => by rw [q, if_neg room]; rfl)), .inr ⟨rfl, f⟩⟩
  have inside (n : i ≠ 1) : (if β then lifted y s else s).inside T ω i = s.inside T ω i := by
    cases β
    · rfl
    · simp only [Run.inside, lifted, if_true, update_of_ne n]
  obtain rfl := zero lt room
  rcases moved with ⟨a, b⟩ | ⟨a, -⟩
  swap
  · exact (room.1 (by rw [← sync, a]; exact mem_singleton_self _)).elim
  refine ⟨some (s.inside T ω 0, c.state 0), _, (Back.carry N (asPad y) 0 k, β, ω, s, { c with log := c.log.add (.corrupt 0) }, l),
    sure_map.2 (sure_bind.2 ((fall_does (s := if β then lifted y s else s) lt).mono fun _ q => by rw [q, if_pos room, inside (by decide)]; rfl)),
    sure_map.2 (sure_bind.2 ((fall_does lt).mono fun _ q => by rw [q, if_pos room]; rfl)),
    .inr ⟨rfl, adds, (congrArg (insert 0) sync).trans Small.fallen_add.symm, .inr ⟨by simp [Back.carry, a], ?_⟩, flat, early⟩⟩
  simp only [Back.carry, a, b, lead_none two, if_true, insert_empty_eq, lead_zero two, Pi.zero_apply, zero_add]
  rfl
theorem fine_step (two : 2 ≤ N) (key : OnKey y) (none : ∀ ω, g (.inr (.claims ω)) = 0) (whole : d'.whole = d.whole + asHeld y)
    {x a} (easy : EasyPad x) (f : Fine y a) : Step T N D F g d d' u U y x a ∨
      Sure g (Padding.served T N D F d' (update u 1 (u 1 + asHeld y)) (shifted U y) x (ahead y a)) (Other ·.2.2) := by
  obtain ⟨k, β, ω, s, c, l⟩ := a
  by_cases other : ∃ i, x = .inl (.inl (.fall i)) ∧ ¬ N ≤ i.val ∧ (i ∉ fallen T N F c ∧ #(fallen T N F c) + 1 < T) ∧ i ≠ 0
  · obtain ⟨i, rfl, lt, room, n⟩ := other
    refine .inr (sure_map.2 (sure_bind.2 ((fall_does (s := if β then lifted y s else s) lt).mono fun _ q => ?_)))
    rw [q, if_pos room]
    exact ⟨i, n, Small.fallen_add ▸ mem_insert_self ..⟩
  left
  have ⟨adds, sync, moved, flat, early⟩ := f
  dsimp only at adds sync moved flat early
  rcases x with ((x | z | ⟨i, r, O, b⟩ | i) | n) | z
  · rcases x with (z | z) | _ | _ | _ <;> try exact easy.elim
    exact ⟨g (.inl (.inl z)), _, (k, β, ω, s, c, _), sure_map.2 (sure_bind.2 (sure_map.2 (sure_pos trivial rfl))),
      sure_map.2 (sure_bind.2 (sure_map.2 (sure_pos trivial rfl))), .inr ⟨rfl, adds, sync, moved, flat, early⟩⟩
  · exact ⟨g (.inr z), _, _, rfl, rfl, .inr ⟨rfl, f⟩⟩
  · exact step_reply two key none f
  · exact step_fall two f fun lt room => not_not.1 fun n => other ⟨i, rfl, lt, room, n⟩
  · have one : (1 : Party) ∉ fallen T N F c := by rcases moved with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [← sync, a] <;> decide
    cases β
    · refine ⟨(), _, (k, true, ω, { s with held := handed N (fallen T N F c) (mixed (fallen T N F c) n u) d.whole, round := fun _ => 22 }, c, l),
        rfl, rfl, .inr ⟨?_, adds, sync, moved, flat, nofun⟩⟩
      have := handed_key (N := N) (u := u) (y := y) one (by omega) n d.whole
      rw [← whole] at this
      exact congrArg (fun h => (_, true, ω, ({ s with held := h, round := fun _ => 22 } : Run), c, l)) this
    · exact ⟨(), _, _, rfl, rfl, .inr ⟨rfl, f⟩⟩
  · by_cases c : z.1.1 ∈ k.fallen ∨ z.1.2 ∈ k.fallen
    · rcases moved with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a] at c; simp at c
      refine ⟨some (shifted U y z), _, _, ?_, ?_, .inr ⟨rfl, f⟩⟩
      · unfold Padding.served; simp only [Pads.answer, ahead, if_pos c]
        exact congrArg (fun x => (some x, _)) (by simp)
      · unfold carried; simp only [Pads.answer, if_pos c]
        exact congrArg (fun x => (some x, _)) (by rw [b]; rfl)
    · refine ⟨Option.none, _, _, ?_, ?_, .inr ⟨rfl, f⟩⟩
      · unfold Padding.served; simp only [Pads.answer, ahead, if_neg c]; rfl
      · unfold carried; simp only [Pads.answer, if_neg c]; rfl
theorem other_ends {p : Actor T N D F α} (easy : Only EasyPad p) {a Q} (run : Sure g (p.serve (Padding.served T N D F d u U) a) Q)
    (bad : Other a.2) : ∃ r, Q r ∧ Other r.2.2 := by
  induction p generalizing a with
  | ret x => exact ⟨_, run, bad⟩
  | draw q f ih => exact ih _ (easy _) (run _ q.support_nonempty.some_mem) bad
  | ask x f ih =>
    have stays : Sure g (Padding.served T N D F d u U x a) (Other ·.2.2) := sure_map.2 (other_kept ((answer_only x a.1 easy.1).via (by
      rintro (z | z) m; exacts [⟨m, fun _ => trivial⟩, trivial])) bad)
    obtain ⟨r, e, n⟩ := sure_some (sure_and (sure_bind.1 run) stays)
    exact ih _ (easy.2 _) e n
attribute [local irreducible] Padding.served carried in
/-- A whole run. -/
theorem follows (two : 2 ≤ N) (key : OnKey y) (none : ∀ ω, g (.inr (.claims ω)) = 0) (whole : d'.whole = d.whole + asHeld y)
    {p : Actor T N D F α} (easy : Only EasyPad p) {a Q}
    (run : Sure g (p.serve (Padding.served T N D F d' (update u 1 (u 1 + asHeld y)) (shifted U y)) (ahead y a)) Q)
    (good : ∀ r, Q r → ¬ Other r.2.2) (f : Fine y a) :
    Sure g (p.serve (carried T N D F d u U (asPad y)) a) fun r => Q (r.1, ahead y r.2) := by
  induction p generalizing a with
  | ret x => exact run
  | draw q k ih => exact fun b m => ih b (easy b) (run b m) f
  | ask x k ih =>
    have void {z b} (e : Sure g ((k z).serve (Padding.served T N D F d' (update u 1 (u 1 + asHeld y)) (shifted U y)) b) Q) (n : Other b.2) : False := by
      obtain ⟨z, q, m⟩ := other_ends (easy.2 _) e n
      exact good z q m
    rcases fine_step (U := U) (u := u) two key none whole easy.1 f with ⟨z, b, b', s₁, s₂, n | ⟨rfl, f'⟩⟩ | bad
    · exact (void (does_of s₁ _ (sure_bind.1 run)) n).elim
    · exact sure_bind.2 (s₂.mono fun _ q => q ▸ ih _ (easy.2 _) (does_of s₁ _ (sure_bind.1 run)) f')
    · obtain ⟨r, e, n⟩ := sure_some (sure_and (sure_bind.1 run) bad)
      exact (void e n).elim
end Graupel.Adaptive.Keygen.Control.Dummy
