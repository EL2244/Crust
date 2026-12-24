import Glaze.Finer.Game.Proof.Generated.WireSealsBase
-- A copy of `Glaze.Game.Proof.Generated.WireSealsGuardsStep` for cells of 11 bits and more signers.
/-! # Steps of the inner game raise no flag -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Guard
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop} {n : Numbers} {Qr : ℕ} {z : Stock π R₀}
  {i : Party Γ.ρ} {run : ℕ} {d d' : Desk π test} {P : Name Γ → Prop} {α : Type}

/-- The program asks for pads and masks of the pairs in `P` alone. -/
def Uses (P : Name Γ → Prop) : Chan Γ → Prop | .hid x _ => P x | _ => True
/-- Both: the pairs that the program uses, and what holds at its end. -/
def Safe (P : Name Γ → Prop) (p : OnChan Γ α) (Q : α → Prop) : Prop := Only (Uses P) p ∧ Leaves Q p
theorem Safe.pure {Q : α → Prop} {a : α} (h : Q a) : Safe P (pure a) Q := ⟨trivial, h⟩
theorem Safe.bind {β : Type} {p : OnChan Γ α} {f : α → OnChan Γ β} {Q Q'} (h : Safe P p Q) (hf : ∀ a, Q a → Safe P (f a) Q') : Safe P (p >>= f) Q' := by
  refine ⟨?_, lv_bind h.2 fun a q => (hf a q).2⟩
  obtain ⟨o, l⟩ := h
  induction p with
  | ret a => exact (hf a l).1
  | draw _ k ih => exact fun b => ih b (o b) (l b)
  | ask x k ih => exact ⟨o.1, fun b => ih b (o.2 b) (l b)⟩
theorem Safe.map {β : Type} {p : OnChan Γ α} {f : α → β} {Q} (h : Safe P p fun a => Q (f a)) : Safe P (f <$> p) Q := ⟨h.1.map, lv_map h.2⟩
theorem Safe.mono {p : OnChan Γ α} {Q Q'} (h : Safe P p Q) (e : ∀ a, Q a → Q' a) : Safe P p Q' := ⟨h.1, lv_mono h.2 e⟩
theorem Safe.any {p : OnChan Γ α} (h : Only (Uses P) p) {Q : α → Prop} (q : ∀ a, Q a) : Safe P p Q := ⟨h, lv_all _ q⟩
theorem Safe.and {p : OnChan Γ α} {Q Q'} (h : Safe P p Q) (e : Leaves Q' p) : Safe P p fun a => Q a ∧ Q' a := ⟨h.1, lv_and h.2 e⟩
theorem only_closed {Q : Type} {R : Q → Type} {P : Q → Prop} (p : Prog Empty Nil α) : Only P (closed p : Prog Q R α) := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask x => exact x.elim
theorem only_ask {y : Chan Γ} (h : Uses P y := by trivial) : Only (Uses P) (ask y) := Only.call h
theorem only_board {Q : Type} {R : Q → Type} {P : Q → Prop} (bad c x) (b : Board Γ) : Only P (board bad c x b : Prog Q R _) := by
  cases x <;> simp only [board] <;> first | trivial | skip
  · cases c; · trivial
    · refine Only.map ?_; unfold cell; cases b.masks _ <;> first | trivial | exact Only.map fun _ => trivial
  · exact Only.ite (Only.map fun _ => trivial) (Only.map fun _ => trivial)
theorem board_signed {Q : Type} {R : Q → Type} (bad c x) (b : Board Γ) (h : ¬ x matches .sign _) :
    Leaves (fun r => r.2.signed = b.signed) (board bad c x b : Prog Q R _) := by
  cases x <;> simp only [board] <;> first | exact rfl | skip
  · simp at h
  · refine lv_pure ?_; dsimp only; split_ifs <;> rfl
  · cases c; exacts [rfl, lv_map (lv_all _ fun _ => rfl)]
  · exact lv_ite (fun _ => lv_map (lv_all _ fun _ => rfl)) fun _ => lv_map (lv_all _ fun _ => rfl)
theorem only_mixed (v l) : Only (Uses P) (d.mixed v i l) := by
  unfold Desk.mixed; cases anyOf _; exacts [trivial, Only.map (only_ask trivial)]
theorem only_pads (v Q) : Only (Uses P) (d.pads C v i Q) := only_across fun _ => Only.ite (Only.bind (only_mixed _ _) fun _ => only_ask trivial) trivial

/-- The board changes, short of its signatures, and no flag goes up. -/
def Still (d d' : Desk π test) : Prop := Inside d d' ∧ (d'.odd → d.odd) ∧ d'.board.signed = d.board.signed
theorem Still.refl (d : Desk π test) : Still d d := ⟨.refl d, id, rfl⟩
theorem Still.trans {d'' : Desk π test} (h : Still d d') (h' : Still d' d'') : Still d d'' := ⟨h.1.trans h'.1, fun x => h.2.1 (h'.2.1 x), h'.2.2.trans h.2.2⟩
theorem Still.first (h : Still d d') : d'.first = d.first := by obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h; rfl
theorem Still.dealt (h : Still d d') : d'.dealt = d.dealt := by obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h; rfl
theorem ideal_still (c x) (h : ¬ x matches .sign _) : Safe P (d.ideal C c x) fun r => Still d r.2 :=
  Safe.map ⟨only_board .., lv_mono (board_signed _ c x d.board h) fun r e => ⟨⟨r.2, d.odd, rfl, id⟩, id, e⟩⟩
variable (C z i) in
/-- A run of `i` sent the first message in `v`, and its keys with honest parties are hidden. -/
def Owns (d : Desk π test) (v : Entries Γ.ρ) : Prop := (∃ run s, d.first (i, run) = some (v i, s)) ∧ ∀ l ∉ C, l ≠ i → Hidden C z (named v i l)
variable (C z i P) in
def Fine (d : Desk π test) : Hash₅ Γ ⊕ Ask₅ Γ → Prop
  | .inr (.sign _) => False
  | .inr (.send v U l _) => d.dealt (v, U, l) = none
  | .inr (.mask v l) => Owns C z i d v ∧ l ≠ i ∧ P (named v i l)
  | _ => True
theorem hosting_still {y} (h : Fine C z i P d y) : Safe P (hosting C 0 z i y d) fun r => Still d r.2 := by
  rcases y with y | x
  · exact Safe.map (.any (only_ask (y := .hash y)) fun _ => .refl d)
  · cases x with
    | sign x => exact h.elim
    | send v U l s =>
      exact (ideal_still (d := d.flag (d.dealt (v, U, l) ≠ none)) (some i) (.send v U l s) (by simp)).mono fun _ =>
        Still.trans ⟨flag_inside _ d, fun o => o.resolve_right (not_not.2 h), rfl⟩
    | mask v l =>
      simp only [hosting, show ¬ 2 ≤ 0 by omega, if_false]
      split_ifs with e
      · obtain ⟨⟨⟨r, s, f⟩, -⟩, -⟩ := h
        rw [Desk.mixed, anyOf, dif_pos ⟨_, rfl, r, f⟩, Option.elim_some, bind_map_left]
        refine Safe.bind (Q := fun _ => True) (.any (by exact Only.call trivial) fun _ => trivial) fun κ _ => ?_
        exact Safe.map (.any (only_ask (y := .pub (.mask κ v (min i l) (max i l)))) fun _ => .refl d)
      · exact Safe.map (.any (only_ask (y := .hid (named v i l) none) h.2.2) fun _ => ⟨flag_inside (¬ Hidden C z (named v i l)) d, fun o => o.resolve_right (not_not.2 (h.1.2 l e h.2.1)), rfl⟩)
    | check l x => exact ideal_still (some i) (.check l x) (by simp)
    | read v U => exact ideal_still (some i) (.read v U) (by simp)
    | coins x y => exact ideal_still (some i) (.coins x y) (by simp)
theorem Fine.still {y} (h : Fine C z i P d y) (s : Still d d') : Fine C z i P d' y := by
  rcases y with y | x; · trivial
  cases x <;> first | exact h | simpa only [Fine, Owns, s.first, s.dealt] using h
theorem serve_still {p : Calls₅ Γ α} (h : Only (Fine C z i P d) p) : Safe P (p.serve (hosting C 0 z i) d) fun r => Still d r.2 := by
  suffices ∀ d', Still d d' → Safe P (p.serve (hosting C 0 z i) d') fun r => Still d r.2 from this d (.refl d)
  induction p with
  | ret a => exact fun _ s => .pure s
  | draw _ k ih => exact fun d' s => ⟨fun b => (ih b (h b) d' s).1, fun b => (ih b (h b) d' s).2⟩
  | ask x k ih => exact fun d' s => (hosting_still (h.1.still s)).bind fun r q => ih r.1 (h.2 _) r.2 (s.trans q)
theorem only_mono {Q : Type} {R : Q → Type} {P P' : Q → Prop} {p : Prog Q R α} (h : Only P p) (e : ∀ x, P x → P' x) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨e x h.1, fun b => ih b (h.2 b)⟩

/-! ## One step -/
variable (C i run) in
/-- A step of `i` in `run`, which may sign what `new` allows and leaves a state that meets `T`. -/
structure Step (new : Item Γ.ρ → Prop) (T : Option (Run Γ.ρ) → Prop) (d d' : Desk π test) : Prop where
  (odd : d'.odd → d.odd) (dealt : d'.dealt = d.dealt) (first : d'.first = d.first) (count : d'.count = d.count)
  signed : ∀ j ∉ C, ∀ a ∈ d'.board.signed j, a ∈ d.board.signed j ∨ j = i ∧ new a
  others : ∀ j run', (j, run') ≠ (i, run) → d'.runOf j run' = d.runOf j run'
  here : T (d'.runOf i run)
variable {new : Item Γ.ρ → Prop} {T : Option (Run Γ.ρ) → Prop}
variable (i run) in
/-- The end of a step, before it is stored. -/
def Ends (new : Item Γ.ρ → Prop) (T : Option (Run Γ.ρ) → Prop) (d : Desk π test) (r : Stepped Γ test × Desk π test) : Prop :=
  Inside d r.2 ∧ (r.2.odd → d.odd) ∧ (∀ j, ∀ a ∈ r.2.board.signed j, a ∈ d.board.signed j ∨ j = i ∧ new a) ∧
    ∃ o c, r.1.2.1 = update (d.game.state i).1 run (o, c) ∧ T o
theorem play_safe {x} {M : Board Γ → Option (Run Γ.ρ) → Prop}
    (h : Safe P ((step₅ test i run x (d.game.state i)).serve (hosting C 0 z i) d) fun r => Ends i run new T d r ∧ M r.2.board (r.1.2.1 run).1) :
    Safe P (play C n Qr 0 z i run x d) fun r => Step C i run new T d r.2 ∧ M r.2.board (r.2.runOf i run) := by
  rw [play, if_pos (by omega)]
  refine Safe.map (h.mono ?_)
  rintro ⟨y, d'⟩ ⟨⟨⟨b, o, e, -⟩, odd, sg, o', c, u, t⟩, m⟩
  dsimp only at e u m; subst e
  refine ⟨⟨odd, rfl, rfl, rfl, fun j _ => sg j, fun j run' ne => ?_, ?_⟩, ?_⟩
  · by_cases q : j = i
    · subst q; simp only [Desk.runOf, update_self, u]; rw [update_of_ne fun e => ne (by rw [e])]
    · simp only [Desk.runOf, update_of_ne q]
  · simpa only [Desk.runOf, update_self, u] using t
  · simp only [Desk.runOf, update_self]; exact m
theorem acting_safe {x t} (h : Safe P ((step₅ test i run x (d.game.state i)).serve (hosting C 0 z i) d) (Ends i run new T d)) :
    Safe P (acting C n Qr 0 z i run x t d) fun r => Step C i run new T d r.2 := by
  refine (play_safe (M := fun _ _ => True) (h.mono fun _ e => ⟨e, trivial⟩)).bind fun r ⟨s, _⟩ => ?_
  dsimp only; split
  · exact (Safe.any (only_closed _) fun _ => trivial).bind fun _ _ => .pure ⟨s.1, s.2, s.3, s.4, s.5, s.6, s.7⟩
  · exact .pure s
  · exact .pure ⟨s.1, s.2, s.3, s.4, s.5, s.6, s.7⟩
  · refine .pure ?_; dsimp only; split_ifs; exacts [⟨s.1, s.2, s.3, s.4, s.5, s.6, s.7⟩, s]
theorem Still.ends (h : Still d d') {y o c} (t : T o) : Ends i run new T d (ended test run (d.game.state i) y o c, d') :=
  ⟨h.1, h.2.1, fun j a m => .inl (h.2.2 ▸ m), o, c.1, rfl, t⟩
theorem closing_safe (h : Still d d') {o} (t : T none) (t' : ∀ a ∈ o.1, new a.1 ∧ T (some a.2)) :
    Safe P ((closing test run (d.game.state i) o).serve (hosting C 0 z i) d') (Ends i run new T d) := by
  rcases o with ⟨_ | a, c⟩
  · exact .pure (h.ends t)
  · simp only [closing, Option.elim_some, serve_map, ask₅, serve_call, hosting_sign, map_pure]
    refine .pure ⟨h.1.trans ⟨{ d'.board with signed := update d'.board.signed i (insert a.1 (d'.board.signed i)) }, d'.odd, rfl, id⟩, h.2.1, fun j b m => ?_, _, _, rfl, (t' a rfl).2⟩
    by_cases q : j = i
    · subst q
      simp only [Desk.setBoard, Desk.board, update_self] at m
      exact m.elim (fun e => .inr ⟨rfl, e ▸ (t' a rfl).1⟩) fun m => .inl (h.2.2 ▸ m)
    · simp only [Desk.setBoard, Desk.board, update_of_ne q] at m
      exact .inl (h.2.2 ▸ m)

/-! ## The inputs -/
/-- The item is no message of step 2. -/
def Tame (a : Item Γ.ρ) : Prop := ∀ v b, a ≠ .inl ([v], b)
variable (i run) in
/-- The run keeps its view of step 1. -/
def Kept (d : Desk π test) (o : Option (Run Γ.ρ)) : Prop := ∀ r' ∈ o, ∃ r ∈ d.runOf i run, r'.trail.step 1 = r.trail.step 1 ∧ (r'.trail = [] ↔ r.trail = [])
theorem Kept.none : Kept i run d none := fun _ h => by cases h
theorem Kept.same : Kept i run d (d.runOf i run) := fun r h => ⟨r, h, rfl, .rfl⟩
abbrev Mild (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (run : ℕ) (d d' : Desk π test) := Step C i run Tame (Kept i run d) d d'
theorem session_safe (x y) : Safe P ((inSession test i run x y (d.game.state i)).serve (hosting C 0 z i) d) (Ends i run Tame (Kept i run d) d) := by
  refine ((serve_still (only_mono (inSession_only test i run x y _) fun q h => ?_)).and (lv_serve (inSession_leaves test i run x y _) _ _)).mono ?_
  · rcases q with q | q; · trivial
    cases q <;> first | exact h.elim | trivial
  · rintro ⟨r, d'⟩ ⟨s, e, -⟩
    exact ⟨s.1, s.2.1, fun j a m => .inl (s.2.2 ▸ m), _, _, e.trans (update_eq_self run _).symm, Kept.same⟩
theorem act_session (x y t) : Safe P (acting C n Qr 0 z i run (.inr (.session x y)) t d) fun r => Mild C i run d r.2 :=
  acting_safe (by rw [step_session]; exact session_safe ..)
theorem act_command (x t) (h : ¬ x matches .keygen ..) : Safe P (acting C n Qr 0 z i run (.inl x) t d) fun r => Mild C i run d r.2 := by
  refine acting_safe ?_
  by_cases e : ∃ q, x = .sign q
  · obtain ⟨q, rfl⟩ := e; rw [step_sign]; exact session_safe ..
  · rw [step_other _ _ _ _ _ (by cases x <;> simp_all)]; exact .pure ((Still.refl d).ends Kept.same)
theorem act_last (t) : Safe P (acting C n Qr 0 z i run (.inr .last) t d) fun r => Mild C i run d r.2 := by
  refine acting_safe ?_
  rw [step_last]
  cases ((d.game.state i).1 run).1.bind (·.ident) with
  | none => exact .pure ((Still.refl d).ends Kept.none)
  | some x =>
    simp only [Option.elim_some, serve_map, serve_checks_hosting, map_pure]
    refine .pure ?_
    split_ifs <;> exact (Still.refl d).ends Kept.none
theorem act_idle {tag t} (h : ∀ r ∈ d.runOf i run, r.dealt = false) :
    Safe P (acting C n Qr 0 z i run (.inr (.seal tag)) t d) fun r => Step C i run (fun _ => False) (· = none) d r.2 := by
  refine acting_safe ?_
  have e : ((d.game.state i).1 run).1.filter (·.dealt) = none := Option.filter_eq_none_iff.2 fun r m => by simp [h r m]
  rw [step_seal, e]; exact .pure ((Still.refl d).ends rfl)
theorem act_seal {tag t r} (h : d.runOf i run = some r) (hd : r.dealt) : Safe P (acting C n Qr 0 z i run (.inr (.seal tag)) t d) fun y =>
    Step C i run (· = .inl (r.trail, { tag })) (∀ r' ∈ ·, r'.trail = r.trail) d y.2 := by
  refine acting_safe ?_
  have e : ((d.game.state i).1 run).1.filter (·.dealt) = some r := by rw [show ((d.game.state i).1 run).1 = some r from h]; simp [hd]
  rw [step_seal, e, Option.elim_some]
  refine closing_safe (.refl d) (by simp) fun a m => ?_
  cases m; exact ⟨rfl, by simp⟩
theorem step_one {t : Trail Γ.ρ} (h : t ≠ []) (es) : (t ++ [es]).step 1 = t.step 1 := by cases t; exacts [absurd rfl h, rfl]
theorem act_next {es t} (h : ∀ r ∈ d.runOf i run, r.trail ≠ [] ∧ Owns C z i d (r.trail.step 1) ∧ ∀ l, P (named (r.trail.step 1) i l)) :
    Safe P (acting C n Qr 0 z i run (.inr (.next es)) t d) fun r => Mild C i run d r.2 := by
  refine acting_safe ?_
  rw [step_next]
  rcases e : ((d.game.state i).1 run).1 with _ | r
  · exact .pure ((Still.refl d).ends Kept.none)
  obtain ⟨ne, own, use⟩ := h r e
  simp only [Option.elim_some, serve_seq, serve_checks_hosting, pure_bind, if_neg ne]
  split_ifs
  · rw [serve_seq]
    refine ((serve_still (only_mono (middle_only test i run ..) fun q h => ?_)).and (lv_serve (middle_leaves test i run ..) _ _)).bind ?_
    · rcases q with q | q; · trivial
      cases q <;> first | exact h.elim | trivial | skip
      obtain ⟨-, rfl, l⟩ := h
      rw [step_one ne]; exact ⟨own, l, use _⟩
    · rintro ⟨o, d'⟩ ⟨s, p, -⟩
      refine closing_safe s Kept.none fun a m => ⟨fun v b q => ?_, fun r' m' => ?_⟩
      · rcases (p a m).2.2 with ⟨q', -, l⟩ | ⟨x, q', -⟩ <;> rw [q] at q'
        · rw [← (Prod.mk.inj (Sum.inl.inj q')).1] at l; simp at l
        · cases q'
      · cases m'; exact ⟨r, e, by rw [(p a m).1, step_one ne], by rw [(p a m).1]; simp [ne]⟩
  · exact .pure ((Still.refl d).ends Kept.none)
theorem act_keygen (c a t) : Safe P (acting C n Qr 0 z i run (.inl (.keygen c a)) t d) fun r => Step C i run Tame (∀ r' ∈ ·, r'.trail = []) d r.2 := by
  refine acting_safe ?_
  rw [step_keygen]; simp only [serve_seq]
  refine (serve_still (by exact fun _ => trivial)).bind fun x s => (serve_still (by exact Only.call trivial)).bind fun y s' =>
    closing_safe (s.trans s') (by simp) fun a m => ?_
  cases m; exact ⟨fun _ _ q => by simp at q, by simp⟩

/-! ## The seeds go out -/
theorem safe_each {Q σ ι : Type} {R : Q → Type} {h : (x : Q) → σ → OnChan Γ (R x × σ)} {I : σ → Prop} {M : ι → σ → Prop} {m : ℕ} {f : Fin m → Prog Q R α}
    (e : Fin m → ι) (hf : ∀ k s, I s → Safe P ((f k).serve h s) fun r => I r.2 ∧ M (e k) r.2 ∧ ∀ j, M j s → M j r.2) (s : σ) (hs : I s) :
    Safe P ((each m f).serve h s) fun r => I r.2 ∧ (∀ k, M (e k) r.2) ∧ ∀ j, M j s → M j r.2 := by
  induction m generalizing s with
  | zero => exact .pure ⟨hs, fun k => k.elim0, fun _ => id⟩
  | succ m ih =>
    simp only [each_succ, serve_seq]
    exact (hf 0 s hs).bind fun r ⟨a, b, c⟩ => (ih (fun k => e k.succ) (fun k => hf k.succ) r.2 a).bind fun r' ⟨a', b', c'⟩ =>
      .pure ⟨a', Fin.cases (c' _ b) b', fun j x => c' j (c j x)⟩
theorem sends_safe {v x} (h : ∀ U l, Deals i U → d.dealt (v, U, l) = none) : Safe P ((sends i v x).serve (hosting C 0 z i) d) fun r =>
    Still d r.2 ∧ ∀ U l, Deals i U → l ∉ U.1 → r.2.board.mail (v, U, l) ≠ none := by
  simp only [sends, across, serve_map]
  refine Safe.map ((safe_each (I := Still d) (M := fun (y : PieceSet Γ.ρ × Party Γ.ρ) d => Deals i y.1 → y.2 ∉ y.1.1 → d.board.mail (v, y) ≠ none)
    (Fintype.equivFin _).symm (fun k d' s => ?_) d (.refl d)).mono fun r ⟨a, b, _⟩ => ⟨a, fun U l => by simpa using b (Fintype.equivFin _ (U, l))⟩)
  generalize (Fintype.equivFin _).symm k = y
  rcases y with ⟨U, l⟩
  dsimp only; split_ifs with c
  · rw [ask₅, serve_call]
    refine ((hosting_still (y := .inr (.send v U l (x U))) (show d'.dealt _ = none by rw [s.dealt]; exact h U l c.1)).and (Q' := fun r => r.2.board.mail = update d'.board.mail (v, U, l) (some (x U))) ?_).mono
      fun r ⟨a, b⟩ => ⟨s.trans a, fun _ _ => by simp [b], fun j m p q => ?_⟩
    · refine lv_map (lv_pure ?_)
      dsimp only; rw [if_pos ⟨i, rfl, c.1⟩]; rfl
    · rw [b]; by_cases e : (v, j) = (v, U, l)
      · rw [e]; simp
      · rw [update_of_ne e]; exact m p q
  · exact .pure ⟨s, fun a b => absurd ⟨a, b⟩ c, fun _ => id⟩
/-- The first part of step 2: the run ends, or all signatures pass and all seeds are out. -/
theorem play_deal {v r} (e : d.runOf i run = some r) (t : r.trail = []) (h : v i = r.own → ∀ U l, Deals i U → d.dealt (v, U, l) = none) :
    Safe P (play C n Qr 0 z i run (.inr (.next v)) d) fun y => Step C i run (fun _ => False)
      (fun o => o = none ∨ o = some { r with trail := [v], dealt := true } ∧ v i = r.own ∧ ∀ l, .inl ([], v l) ∈ d.board.signed l) d y.2 ∧
      (y.2.runOf i run ≠ none → ∀ U l, Deals i U → l ∉ U.1 → y.2.board.mail (v, U, l) ≠ none) := by
  refine play_safe (M := fun b o => o ≠ none → ∀ U l, Deals i U → l ∉ U.1 → b.mail (v, U, l) ≠ none) ?_
  rw [step_next, show ((d.game.state i).1 run).1 = some r from e]
  simp only [Option.elim_some, serve_seq, serve_checks_hosting, pure_bind, if_pos t, t]
  split_ifs with c
  · simp only [serve_seq, serve_sample, bind_map_left]
    exact Safe.bind (Q := fun _ => True) (.any (by exact fun _ => trivial) fun _ => trivial) fun x _ => (sends_safe (h c.2.1)).bind fun y ⟨s, m⟩ =>
      .pure ⟨s.ends (.inr ⟨rfl, c.2.1, c.1⟩), fun _ => m⟩
  · exact .pure ⟨(Still.refl d).ends (.inl rfl), fun ne => absurd (by simp [halted, ended]) ne⟩

end Glaze.Game.Generated.Seal.Guard
