import Glaze.Game.Quantum.Proof.Pool.Match
/-! # Secrets behind listed commitments, as lists are measured and commitments are made and opened -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Sides (Hosts)
open scoped ENNReal
variable {Γ : Setting} {Z Q Q' : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} {level Qr : ℕ}

/-! ## Measuring a list -/
abbrev Found (Γ : Setting) := Label Γ × Dig → Option (Option (Ext × Option B32))
/-- Measures the listed commitments that are not honest and not yet measured. -/
def finds (R : Q → Type) (made : Label Γ → Option Dig) (l : List (Label Γ × Dig)) (f : Found Γ) : On Γ R (Found Γ) :=
  l.foldlM (fun f x => if made x.1 = some x.2 ∨ f x ≠ none then pure f else
    (fun c => update f x (some (c.map (·.2)))) <$> call (R := Call.Reply Dig R) (.extract x)) f
/-- The entries of a list of commitments. -/
def entries (k : Fin 3) (id : B32) (S : Finset (Party Γ.ρ)) (cms : Party Γ.ρ → Dig) : List (Label Γ × Dig) := S.toList.map fun l => ((k, id, l), cms l)
theorem mem_entries {k id} {S : Finset (Party Γ.ρ)} {cms x} : x ∈ entries k id S cms ↔ ∃ l ∈ S, ((k, id, l), cms l) = x := by simp [entries]
theorem length_entries {k id} {S : Finset (Party Γ.ρ)} {cms} : (entries k id S cms).length = #S := by simp [entries]
/-- The bureau after the entries l were measured. -/
def took (s : Bureau Γ) (l : List (Label Γ × Dig)) (f : Found Γ) : Bureau Γ := { s with found := f, listed := {x | x ∈ l} ∪ s.listed }
theorem hold_eq (h : 3 ≤ level) (s : Bureau Γ) (k id S cms) :
    s.hold (V := V) level k id S cms = took s (entries k id S cms) <$> finds (Ground V) s.made (entries k id S cms) s.found := by
  rw [Bureau.hold, if_pos h, entries, finds]
  induction S.toList generalizing s with
  | nil => simp only [List.map_nil, List.foldlM_nil, map_pure, took, List.not_mem_nil, Set.setOf_false, Set.empty_union]
  | cons l L ih =>
    have e (f : Found Γ) : took { s with found := f, listed := insert ((k, id, l), cms l) s.listed } (L.map fun l => ((k, id, l), cms l)) =
        took s (((k, id, l), cms l) :: L.map fun l => ((k, id, l), cms l)) := funext fun g => by
      simp only [took, List.mem_cons, Set.setOf_or, Set.setOf_eq_eq_singleton, Set.union_insert, Set.singleton_union, Set.insert_union]
    simp only [List.map_cons, List.foldlM_cons, bind_map_left, _root_.map_bind, ih]
    rw [Lists.find]
    split_ifs
    · simp only [lifted, via_pure, pure_bind]; rw [← e s.found]
    · simp only [lifted, via_map, via_call, bind_map_left]; exact congrArg _ (funext fun c => by rw [e])
theorem finds_via {r : (x : Call (Cell₂ Γ) (Label Γ × Dig) Q) → On Γ R' (x.Reply Dig R)} (h : ∀ t, r (.extract t) = call (R := Call.Reply Dig R') (.extract t))
    (made l f) : (finds R made l f).via r = finds R' made l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [finds, List.foldlM_cons, via_bind] at ih ⊢
    split_ifs <;> simp only [via_pure, via_map, via_call, h, ih]
/-- What measuring the entries l does to the found preimages. -/
structure Took (made : Label Γ → Option Dig) (l : List (Label Γ × Dig)) (f f' : Found Γ) : Prop where
  keep : ∀ x, made x.1 = some x.2 ∨ f x ≠ none → f' x = f x
  new : ∀ x, x ∉ l → f' x = f x
  held : ∀ x ∈ l, made x.1 = some x.2 ∨ f' x ≠ none
/-- Both sides measure alike. -/
theorem sim_finds {H : Hosts R R'} (made : Label Γ → Option Dig) (l f e t t') :
    H.Sim (fun e' r r' => r.1 = r'.1 ∧ Took made l f r.1 ∧ e' = e ∧ r.2 = t ∧ r'.2 = t') e (finds R made l f) t (finds R' made l f) t' := by
  induction l generalizing f with
  | nil => exact .pure ⟨rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, nofun⟩, rfl, rfl, rfl⟩
  | cons x l ih =>
    have step {f₁ f'} (a : ∀ y, y ≠ x → f₁ y = f y) (b : made x.1 = some x.2 ∨ f x ≠ none → f₁ x = f x) (c : made x.1 = some x.2 ∨ f₁ x ≠ none)
        (u : Took made l f₁ f') : Took made (x :: l) f f' := by
      have same (y) (h : made y.1 = some y.2 ∨ f y ≠ none) : f₁ y = f y := if d : y = x then by subst d; exact b h else a y d
      refine ⟨fun y h => (u.keep y (h.imp_right fun h' => (same y h).symm ▸ h')).trans (same y h),
        fun y h => (u.new y fun m => h (List.mem_cons_of_mem _ m)).trans (a y fun d => h (d ▸ List.mem_cons_self)), fun y h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      exacts [c.imp_right fun h => (u.keep _ c).symm ▸ h, u.held y h]
    simp only [finds, List.foldlM_cons] at ih ⊢
    split_ifs with c
    · exact (ih f).mono fun _ _ _ u => ⟨u.1, step (fun _ _ => rfl) (fun _ => rfl) c u.2.1, u.2.2⟩
    · exact .extract x fun y => (ih _).mono fun _ _ _ u =>
        ⟨u.1, step (fun _ d => update_of_ne d ..) (fun h => (c h).elim) (.inr (by simp)) u.2.1, u.2.2⟩

/-! ## Making and opening -/
/-- The bureau after the commitment v to x was made, and after the salt r was drawn and opened. -/
def fixing (level : ℕ) (s : Bureau Γ) (h : Label Γ) (x : Ext) (v : Dig) : Bureau Γ :=
  { s with made := update s.made h (some v), value := update s.value h x, bad := s.bad ∨ 6 ≤ level ∧ (h, v) ∈ s.listed }
def showing (level : ℕ) (s : Bureau Γ) (h : Label Γ) (r : B32) : Bureau Γ := { s with
  salts := update s.salts h (some r), opened := update s.opened h ((s.made h).map (r, s.value h, ·))
  bad := s.bad ∨ 6 ≤ level ∧ ∀ k : Fin 32, k ≠ 0 → (r k : ℕ) = 0 }
theorem make_eq (l : 2 ≤ level) (s : Bureau Γ) (h x) :
    s.make (V := V) level h x = .draw (Common.unif Dig) fun v => pure (v, fixing level s h x v) := by rw [Bureau.make, if_pos l]; rfl
theorem show_eq (l : 2 ≤ level) {s : Bureau Γ} {h} (e : s.salts h = none) :
    s.show (V := V) level h = .draw (Common.unif B32) fun r => pure (r, showing level s h r) := by
  simp only [Bureau.show, cell, e, if_pos l]
  refine congrArg (Prog.draw _) (funext fun r => ?_)
  exact congrArg (fun t : Label Γ → Option B32 => (Prog.ret (r, { showing level s h r with salts := t }) : Work V Γ (B32 × Bureau Γ)))
    (show @update _ _ (fun _ _ => propDecidable _) s.salts h (some r) = update s.salts h (some r) by congr; exact Subsingleton.elim _ _)
theorem secret_congr {s s' : Lists Γ} {h cm} (a : s'.made h = s.made h) (b : s'.opened h = s.opened h) (c : s'.found (h, cm) = s.found (h, cm)) :
    s'.secret h cm = s.secret h cm := by simp only [Lists.secret, a, b, c]
/-- The commitment is honest or was measured. -/
def Held (s : Lists Γ) (h : Label Γ) (cm : Dig) : Prop := s.made h = some cm ∨ s.found (h, cm) ≠ none
variable {s : Bureau Γ} {h h' : Label Γ} {cm : Dig}
theorem secret_took {l f} (t : Took s.made l s.found f) (u : Held s.toLists h cm) : (took s l f).secret h cm = s.secret h cm :=
  secret_congr rfl rfl (t.keep (h, cm) u)
theorem Held.took {l f} (u : Held s.toLists h cm) (t : Took s.made l s.found f) : Held (took s l f).toLists h cm :=
  u.imp_right fun c d => c ((t.keep (h, cm) u).symm.trans d)
theorem secret_fixing (m : s.made h = none) (o : s.opened h = none) (x v) : (fixing level s h x v).secret h' cm = s.secret h' cm ∨
    h' = h ∧ cm = v ∧ (fixing level s h x v).secret h' cm = none := by
  by_cases e : h' = h
  · subst e
    by_cases c : cm = v
    · exact .inr ⟨rfl, c, by simp [Lists.secret, fixing, c, o]⟩
    · exact .inl (by simp [Lists.secret, fixing, m, Ne.symm c])
  · exact .inl (secret_congr (update_of_ne e ..) rfl rfl)
theorem Held.fixing (u : Held s.toLists h' cm) (m : s.made h = none) (x v) : Held (fixing level s h x v).toLists h' cm :=
  u.imp_left fun c => (update_of_ne (by rintro rfl; simp [m] at c) ..).trans c
theorem secret_showing (m : s.made h ≠ none) (o : s.opened h = none) (r) : (showing level s h r).secret h' cm = s.secret h' cm ∨
    h' = h ∧ s.secret h' cm = none ∧ (showing level s h r).secret h' cm = some r := by
  by_cases e : h' = h
  · subst e
    obtain ⟨v, m⟩ := Option.ne_none_iff_exists'.1 m
    by_cases c : v = cm
    · exact .inr ⟨rfl, by simp [Lists.secret, m, c, o], by simp [Lists.secret, showing, m, c]⟩
    · rcases y : (s.found (h', cm)).join with _ | ⟨x, _ | a⟩
      · exact .inl (by simp [Lists.secret, showing, m, c, y])
      · exact .inr ⟨rfl, by simp [Lists.secret, m, c, o, y], by simp [Lists.secret, showing, m, c, y]⟩
      · exact .inl (by simp [Lists.secret, showing, m, c, y])
  · exact .inl (secret_congr rfl (update_of_ne e ..) rfl)
theorem secret_own (m : s.made h = some cm) (o : s.opened h = none) (r) : s.secret h cm = none ∧ (showing level s h r).secret h cm = some r :=
  ⟨by simp [Lists.secret, m, o], by simp [Lists.secret, showing, m]⟩

/-! ## The point of a list -/
/-- The point of the seed of a list, once all its secrets are known. -/
def target (s : Lists Γ) (k : Bool) (id : B32) (p : Sheet Γ) : Option {z : Ora₂ Γ // z.Ans = Dig} :=
  (s.secrets (kind k) id p.set (p.cms k)).map (p.point k id)
theorem point_congr {p : Sheet Γ} {k id x x'} (e : ∀ l ∈ p.set, x l = x' l) : p.point k id x = p.point k id x' := by
  cases k <;> simp only [Sheet.point, Subtype.mk.injEq] <;> congr 1 <;> funext l <;> simp only [onSet] <;> split_ifs with c <;> simp [*]
theorem target_some {s : Lists Γ} {k id p z} : target s k id p = some z ↔
    ∃ x, (∀ l ∈ p.set, s.secret (kind k, id, l) (p.cms k l) = some (x l)) ∧ p.point k id x = z := by
  simp only [target, Lists.secrets]
  constructor
  · intro e
    split_ifs at e with c
    · refine ⟨_, fun l hl => ?_, Option.some.inj e⟩
      obtain ⟨a, u⟩ := Option.ne_none_iff_exists'.1 (c l hl); simp [u]
    · cases e
  · rintro ⟨x, u, rfl⟩
    rw [if_pos fun l hl => by simp [u l hl]]
    exact congrArg some (point_congr fun l hl => by simp [u l hl])
theorem target_congr {s s' : Lists Γ} {k id} {p : Sheet Γ} (e : ∀ l ∈ p.set, s'.secret (kind k, id, l) (p.cms k l) = s.secret (kind k, id, l) (p.cms k l)) :
    target s' k id p = target s k id p := Option.ext fun z => by
  simp only [target_some]; exact exists_congr fun x => and_congr_left fun _ => forall₂_congr fun l hl => by rw [e l hl]
/-- The lists of the pool whose secrets are known, with their points. -/
def ready (s : Lists Γ) (k : Bool) (w : Scene Γ) (id : B32) (i : Party Γ.ρ) : Option (Sheet Γ × {z : Ora₂ Γ // z.Ans = Dig}) :=
  (w.sheet k id i).bind fun p => (target s k id p).map (p, ·)
theorem ready_some {s : Lists Γ} {k w id i p z} : ready s k w id i = some (p, z) ↔ w.sheet k id i = some p ∧ target s k id p = some z := by
  simp only [ready, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, a, _, b, rfl, rfl⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, _, b, rfl, rfl⟩⟩
theorem settle_eq (k w id) (s : Bureau Γ) : settle (V := V) level k w id s = (List.finRange Γ.ρ.N).foldlM (fun s i =>
    (ready s.toLists k w id i).elim (pure s) fun y => do
      let s ← s.draw level y.2 (y.1.under k); s.fill level (y.1.views k (cast y.2.2 <$> s.written y.2.1 |>.getD 0))) s := by
  refine congrArg (List.foldlM · s _) (funext fun s => funext fun i => ?_)
  simp only [ready, target]
  cases w.sheet k id i with
  | none => rfl
  | some p => dsimp only [bind, Option.bind]; cases s.secrets (kind k) id p.set (p.cms k) <;> rfl

/-! ## The bureau and the scene -/
/-- The bureau holds the commitments of the scene, nothing has opened outside it, and the lists of the scene were measured. -/
structure Knows (w : Scene Γ) (s : Bureau Γ) : Prop where
  made : s.made = w.made
  salts : ∀ h, h ∉ w.shown → s.salts h = none
  opened : ∀ h, h ∉ w.shown → s.opened h = none
  held : ∀ k id i p, w.sheet k id i = some p → ∀ k', ∀ l ∈ p.set, Held s.toLists (kind k', id, l) (p.cms k' l)
variable {w w' : Scene Γ}
theorem knows_start (K bad) : Knows (scene {}) ({ K := K, bad := bad } : Bureau Γ) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun k _ _ _ e => by cases k <;> cases e⟩
theorem Knows.took (u : Knows w s) {l f} (t : Took s.made l s.found f) : Knows w (took s l f) :=
  ⟨u.made, u.salts, u.opened, fun k id i p e k' l m => (u.held k id i p e k' l m).took t⟩
theorem Knows.fixing (u : Knows w s) (m : w.made h = none) (x v) : Knows { w with made := update w.made h (some v) } (fixing level s h x v) :=
  ⟨congrArg (fun m : Label Γ → Option Dig => update m h (some v)) u.made, u.salts, u.opened, fun k id i p e k' l n => (u.held k id i p e k' l n).fixing (u.made ▸ m) x v⟩
theorem Knows.showing (u : Knows w s) (r) : Knows { w with shown := insert h w.shown } (showing level s h r) :=
  ⟨u.made, fun g n => (update_of_ne (fun e => n (.inl e)) ..).trans (u.salts g fun m => n (.inr m)),
    fun g n => (update_of_ne (fun e => n (.inl e)) ..).trans (u.opened g fun m => n (.inr m)), u.held⟩
variable {k : Bool} {id : B32} {i : Party Γ.ρ} {p : Sheet Γ}
theorem Scene.Opens.fresh (o : w.Opens Qr w' k id i p) : (kind k, id, i) ∉ w.shown := fun m => (o.before.sheet k id i).2 m o.new
theorem Scene.Opens.own (o : w.Opens Qr w' k id i p) : i ∈ p.set ∧ w.made (kind k, id, i) = some (p.cms k i) :=
  ⟨(o.after.own k id i p o.now).1, o.made ▸ (o.after.own k id i p o.now).2 k⟩
theorem Scene.Opens.sheet (o : w.Opens Qr w' k id i p) {k' id' i' p'} (e : w'.sheet k' id' i' = some p') :
    w.sheet k' id' i' = some p' ∨ (k', id', i') = (k, id, i) ∧ p' = p :=
  if c : (k', id', i') = (k, id, i) then .inr ⟨c, by cases c; exact Option.some.inj (e.symm.trans o.now)⟩ else .inl (o.other _ _ _ c ▸ e)
theorem Scene.Opens.keep (o : w.Opens Qr w' k id i p) {k' id' i' p'} (e : w.sheet k' id' i' = some p') : w'.sheet k' id' i' = some p' :=
  (o.other _ _ _ fun c => by cases c; rw [o.new] at e; cases e).trans e
/-- The list for the check was measured at step 2. -/
theorem Knows.late (u : Knows w s) (o : w.Opens Qr w' true id i p) (k') : ∀ l ∈ p.set, Held s.toLists (kind k', id, l) (p.cms k' l) := by
  obtain ⟨p', e, a, b⟩ := o.after.late id i p o.now
  have := u.held false id i p' (o.other false id i (by simp) ▸ e) k'
  have c : p'.cms k' = p.cms k' := by cases k' <;> funext l <;> simp only [Sheet.cms, b]
  rwa [a, c] at this
theorem Knows.opening (u : Knows w s) (o : w.Opens Qr w' k id i p) (held : ∀ k', ∀ l ∈ p.set, Held s.toLists (kind k', id, l) (p.cms k' l)) (r) :
    Knows w' (Seeds.showing level s (kind k, id, i) r) := by
  have v := u.showing (level := level) (h := (kind k, id, i)) r
  refine ⟨v.made.trans o.made.symm, o.shown ▸ v.salts, o.shown ▸ v.opened, fun k' id' i' p' e => ?_⟩
  rcases o.sheet e with e | ⟨c, rfl⟩
  exacts [u.held _ _ _ _ e, by cases c; exact held]
/-- The lists at step 2, after both were measured. -/
theorem held_accept {f f'} (t : Took s.made (entries 0 id p.set fun l => (p.lines l).2.1) s.found f)
    (t' : Took s.made (entries 1 id p.set fun l => (p.lines l).2.2) f f') (k') : ∀ l ∈ p.set,
    Held (took (took s (entries 0 id p.set fun l => (p.lines l).2.1) f) (entries 1 id p.set fun l => (p.lines l).2.2) f').toLists (kind k', id, l) (p.cms k' l) := by
  intro l m
  cases k'
  · exact Held.took (s := took s _ f) (t.held _ (mem_entries.2 ⟨l, m, rfl⟩)) t'
  · exact t'.held _ (mem_entries.2 ⟨l, m, rfl⟩)
/-- Points of the lists of the scene do not move when lists are measured, and do not appear when a commitment is made or a salt opens. -/
theorem Knows.target_took (u : Knows w s) {l f} (t : Took s.made l s.found f) (e : w.sheet k id i = some p) :
    target (Seeds.took s l f).toLists k id p = target s.toLists k id p := target_congr fun l m => secret_took t (u.held _ _ _ _ e k l m)
theorem target_fixing (m : s.made h = none) (o : s.opened h = none) {x v z} (e : target (fixing level s h x v).toLists k id p = some z) :
    target s.toLists k id p = some z := by
  obtain ⟨y, a, b⟩ := target_some.1 e
  exact target_some.2 ⟨y, fun l n => (secret_fixing m o x v).elim (fun c => c.symm.trans (a l n)) fun c => (Option.some_ne_none _ ((a l n).symm.trans c.2.2)).elim, b⟩
theorem target_showing_other {r} (n : ∀ l, h ≠ (kind k, id, l)) : target (showing level s h r).toLists k id p = target s.toLists k id p :=
  target_congr fun l _ => secret_congr rfl (update_of_ne (n l).symm ..) rfl
/-- After a secret has opened, a point is as before, or it was not known before and holds the new secret. -/
theorem target_showing (m : s.made (kind k, id, i) ≠ none) (o : s.opened (kind k, id, i) = none) {r z}
    (e : target (showing level s (kind k, id, i) r).toLists k id p = some z) : target s.toLists k id p = some z ∨
    i ∈ p.set ∧ s.secret (kind k, id, i) (p.cms k i) = none ∧ ∃ x, x i = r ∧ p.point k id x = z ∧
      ∀ l ∈ p.set, (showing level s (kind k, id, i) r).secret (kind k, id, l) (p.cms k l) = some (x l) := by
  obtain ⟨x, a, b⟩ := target_some.1 e
  by_cases c : ∀ l ∈ p.set, (showing level s (kind k, id, i) r).secret (kind k, id, l) (p.cms k l) = s.secret (kind k, id, l) (p.cms k l)
  · exact .inl (target_congr c ▸ e)
  push Not at c
  obtain ⟨l, n, c⟩ := c
  obtain ⟨d, u, v⟩ := (secret_showing (level := level) m o r).resolve_left c
  obtain rfl : l = i := congrArg (·.2.2) d
  exact .inr ⟨n, u, x, Option.some.inj ((a l n).symm.trans v), b, a⟩
/-- Known points stay known when a secret or salt opens. -/
theorem target_showing_keep (m : s.made h ≠ none) (o : s.opened h = none) {r z} (e : target s.toLists k id p = some z) :
    target (showing level s h r).toLists k id p = some z := by
  obtain ⟨y, a, b⟩ := target_some.1 e
  exact target_some.2 ⟨y, fun l n => (secret_showing m o r).elim (fun c => c.trans (a l n)) fun c => (Option.some_ne_none _ ((a l n).symm.trans c.2.1)).elim, b⟩

/-! ## The number of lists -/
def sheets (w : Scene Γ) : Set (Bool × B32 × Party Γ.ρ) := {x | w.sheet x.1 x.2.1 x.2.2 ≠ none}
theorem Scene.Fine.sheets (f : w.Fine Qr) : (sheets w).ncard ≤ 2 * Qr := by
  obtain ⟨A, a, b⟩ := f.few
  have : Seeds.sheets w ⊆ ↑((univ : Finset Bool) ×ˢ A) := fun x m => by
    simpa using b _ (f.shown _ ((f.sheet x.1 x.2.1 x.2.2).1 m))
  refine (Set.ncard_le_ncard this (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, card_product, card_univ, Fintype.card_bool]; omega
theorem Scene.Opens.sheets (o : w.Opens Qr w' k id i p) : sheets w' = insert (k, id, i) (sheets w) ∧ (k, id, i) ∉ sheets w := by
  refine ⟨Set.ext fun x => ?_, fun m => m o.new⟩
  by_cases c : x = (k, id, i)
  · subst c; simp [Seeds.sheets, o.now]
  · simp only [Seeds.sheets, Set.mem_insert_iff, c, false_or, Set.mem_setOf_eq, o.other _ _ _ c]
theorem Scene.Opens.count (o : w.Opens Qr w' k id i p) : (Seeds.sheets w').ncard = (Seeds.sheets w).ncard + 1 ∧ (Seeds.sheets w).ncard < 2 * Qr := by
  have e : (Seeds.sheets w').ncard = (Seeds.sheets w).ncard + 1 := by rw [o.sheets.1, Set.ncard_insert_of_notMem o.sheets.2]
  exact ⟨e, by have := o.after.sheets; omega⟩

end Glaze.Game.Quantum.Pool.Seeds
