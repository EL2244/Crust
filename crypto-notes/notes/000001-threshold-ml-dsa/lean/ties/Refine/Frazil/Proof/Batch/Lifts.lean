import Refine.Frazil.Statement.Layout
import Refine.Frazil.Proof.Batch.Gives
import Refine.Frazil.Proof.Batch.Frame
/-! # Sources, lifts and kept bits follow their scripts -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical ControlFlow
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout Builder)
open frazil.tables (Table Constants Terms)
open seed_engine.program (Plan Program Wire Public)
open Script Tables Tables.Proof Refine.Frazil.Proof

abbrev builder := Builder.Insts.FrazilTablesGatesWire
theorem set_self (x : U32) : Script.set x.val = x := by
  obtain ⟨n⟩ := x
  exact congrArg UScalar.mk (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _))
theorem set_of {x : U32} {n : ℕ} (h : x.val = n) : x = Script.set n := h ▸ (set_self x).symm
theorem word_zero : word 0 = 0#usize := (word_of (x := 0#usize) (by simp)).symm
theorem vector_of {α : Type} {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : v = vector l := h ▸ (vector_val v).symm
theorem map_ok {α β : Type} (g : α → β) (a : α) : g <$> (ok a : Result α) = ok (g a) := map_pure g a
theorem map_sim {α β : Type} (x : Result α) (g : α → β) : Sim x (g <$> x) fun a s => s = g a :=
  fun _ k k' h => by rw [bind_map_left]; exact bind_congr fun a => h a _ rfl
/-- A call on the program. -/
theorem call_sim {α : Type} {f : ℕ → Calls α} {b : Builder} {x : Result (α × Program)} (h : f b.all.val b.program = x) :
    Sim x (call f b) fun a s => s = (a.1, { b with program := a.2 }) := h ▸ map_sim _ _
theorem call_bind {α β : Type} (x : ℕ → Calls α) (f : ℕ → α → Calls β) (b : Builder) :
    call (fun all => x all >>= f all) b = call x b >>= fun r => call (fun all => f all r.1) r.2 := by
  simp only [call, run_bind, map_bind, bind_map_left]
theorem call_pure {α : Type} (a : ℕ → α) (b : Builder) : call (fun all => pure (a all)) b = ok (a b.all.val, b) := map_ok _ _
theorem call_map {α β : Type} (g : α → β) (x : ℕ → Calls α) (b : Builder) :
    call (fun all => g <$> x all) b = call x b >>= fun r => ok (g r.1, r.2) := by
  simp only [call, run_map, map_bind, bind_map_left, map_ok]
theorem calls_eq : Tables.calls builder = gates := by
  unfold Tables.calls gates
  congr 1
  funext l x b
  simp only [call, keep, set_self]
  rfl
/-- The builder opens no verdict bit, and the scripts keep this. -/
def Bare (b : Builder) : Prop := b.fixed = false ∧ b.opened = vector []
theorem call_keeps {α : Type} (f : ℕ → Calls α) : Keeps Bare (call f) := ⟨fun b h s e => by
  unfold call at e
  rw [map_eq_pure_bind] at e
  obtain ⟨x, -, e⟩ := bind_inv e
  obtain rfl : (x.1, { b with program := x.2 }) = s := by simpa [pure] using e
  exact h⟩
theorem framed : Framed Bare gates := ⟨fun l one => call_keeps fun _ c => Program.sum_of c (slice l) one, fun l x => call_keeps (keep ⟨vector l, x, none⟩)⟩
theorem fair_keeps (count lanes) : Keeps Bare (fair count lanes) := .mapM _ fun _ => call_keeps _
theorem lifts_keeps (n count lanes) : Keeps Bare (newLifts n count lanes) := .mapM _ fun _ => call_keeps _
theorem under_keeps (further) : ∀ forms lifts, Keeps Bare (under further forms lifts)
  | _ :: forms, _ :: lifts => (framed.close _ _).bind fun _ => (call_keeps _).bind fun _ => (call_keeps _).bind fun _ =>
      (under_keeps further forms lifts).bind fun _ => .pure _
  | [], [] | [], _ :: _ | _ :: _, [] => .pure _
theorem digits_keeps (lanes) : ∀ l lifts, Keeps Bare (digits lanes l lifts)
  | (_, _) :: more, _ => (fair_keeps _ _).bind fun _ => (framed.alias _ _ _ _).bind fun _ => (under_keeps _ _ _).bind fun _ =>
      (digits_keeps lanes more _).bind fun _ => .pure _
  | [], _ => .pure _
theorem part_keeps (p k o a lanes) : Keeps Bare (part p k o a lanes) :=
  (fair_keeps _ _).bind fun _ => (lifts_keeps _ _ _).bind fun _ => (call_keeps _).bind fun _ =>
    .bind (.ite (framed.alias _ _ _ _) (framed.rows _ _ _)) fun _ => (call_keeps _).bind fun _ => under_keeps _ _ _
theorem forms_keeps (T w bits) : Keeps Bare (digitForms T w bits) := framed.alias _ _ _ _
theorem join_keeps (l) : Keeps Bare (lanesOf.join l) := by unfold lanesOf; dsimp only; exact call_keeps _
theorem open_keeps (x) : Keeps Bare (lanesOf.open x) := call_keeps (opens (linear x))
theorem times_keeps (x e) : Keeps Bare (lanesOf.times x e) := call_keeps fun _ c => Program.and c x e
theorem framed' : Framed Bare lanesOf.toOps := framed
theorem counted_keeps (g z n d i) : Keeps Bare (counted lanesOf g z n d i) := by
  refine (framed'.sum _ _).bind fun _ => ?_
  dsimp only
  split
  · exact (join_keeps _).bind fun _ => (join_keeps _).bind fun _ => framed'.sum _ _
  · exact (Keeps.pure _).bind fun _ => (join_keeps _).bind fun _ => framed'.sum _ _
theorem counter_keeps (g d) : Keeps Bare (counter lanesOf g d) :=
  (join_keeps _).bind fun _ => (framed'.sum _ _).bind fun _ => (framed'.sum _ _).bind fun _ => (counted_keeps ..).bind fun _ =>
    .bind (.foldlM _ (fun _ _ => (join_keeps _).bind fun _ => (framed'.keep _ _).bind fun _ => (counted_keeps ..).map _) _) fun _ => .pure _
theorem lent_keeps (g j) : ∀ x, Keeps Bare (lent lanesOf g j x)
  | .Bits _ => (join_keeps _).map _
  | .Fixed _ => .pure _
theorem shared_keeps (g T w own coins) : Keeps Bare (shared lanesOf g T w own coins) :=
  (framed'.rows ..).bind fun _ => .bind (.mapM _ framed'.settle) fun _ => (framed'.products _).bind fun _ => (framed'.prefixes _).bind fun _ =>
    .bind (.bind (.foldlM _ (fun _ _ => (framed'.function _ _).map _) _) fun _ => framed'.settle _) fun _ => (counter_keeps ..).bind fun _ =>
    .bind (.mapM _ fun _ => join_keeps _) fun _ => .mapM _ fun _ =>
      .bind ((framed'.bitForm ..).bind fun _ => (framed'.total _ _).map _) fun _ => .foldlM _ (fun _ _ => (lent_keeps ..).map _) _
theorem column_keeps (bits) : Keeps Bare (column lanesOf bits) :=
  .bind (.foldlM _ (fun _ _ => (framed'.sum _ _).bind fun _ => (framed'.sum _ _).bind fun _ => (framed'.sum _ _).map _) _) fun _ =>
    .ite ((framed'.sum _ _).map _) (.pure _)
theorem column_add_keeps (bits x) : Keeps Bare (addColumn lanesOf bits x) := (column_keeps _).bind fun _ => .bind (.mapM _ framed'.kept) fun _ =>
  .ite ((framed'.sum _ _).bind fun _ => (open_keeps _).bind fun _ => (times_keeps ..).bind fun _ => (framed'.sum _ _).map _) ((open_keeps _).map _)
theorem adders_keeps (x pieces up) : Keeps Bare (adders lanesOf x pieces up) :=
  .bind (.foldlM _ (fun _ _ => (column_add_keeps ..).map _) _) fun _ => (column_keeps _).bind fun _ => .pure _
theorem sources_keeps (p k short a lanes) : Keeps Bare (sourcesOf p k short a lanes) :=
  .ite ((fair_keeps ..).map _) (.ite ((fair_keeps ..).map _) ((fair_keeps ..).bind fun _ => (fair_keeps ..).map _))
theorem magnitudes_keeps (p k short a x) : Keeps Bare (magnitudes p k short a x) :=
  .ite (forms_keeps ..) (.ite ((call_keeps _).bind fun _ => shared_keeps ..) (framed.rows ..))
theorem any_keeps (p k o a lanes) : Keeps Bare (anyPart p k o a lanes) :=
  .ite ((part_keeps ..).map _) (.ite
    ((sources_keeps ..).bind fun _ => (fair_keeps ..).bind fun _ => .bind (.mapM _ fun _ => call_keeps _) fun _ => (magnitudes_keeps ..).bind fun _ =>
      .bind (.mapM _ framed.kept) fun _ => .bind (.mapM _ fun _ => framed.sum _ _) fun _ => (framed.sum _ _).bind fun _ => (adders_keeps ..).bind fun _ =>
      (call_keeps _).bind fun _ => .bind (.mapM _ fun _ => call_keeps _) fun _ => (under_keeps ..).map _)
    ((sources_keeps ..).bind fun _ => (lifts_keeps ..).bind fun _ => (call_keeps _).bind fun _ => (magnitudes_keeps ..).bind fun _ =>
      (call_keeps _).bind fun _ => (under_keeps ..).map _))
theorem nonces_keeps (p k o count) : Keeps Bare (nonces p k o count) :=
  (any_keeps ..).bind fun _ => (any_keeps ..).bind fun _ => call_keeps _
theorem kits_keeps (p k lanes panel) : Keeps Bare (kits p k lanes panel) :=
  (lifts_keeps ..).bind fun _ => (lifts_keeps ..).bind fun _ => (digits_keeps ..).bind fun _ => (call_keeps _).bind fun _ =>
    (call_keeps _).bind fun _ => (fair_keeps ..).bind fun _ => .bind (.mapM _ fun _ => call_keeps _) fun _ =>
      (framed.verdicts ..).bind fun _ => .bind (.forM _ fun _ => call_keeps _) fun _ => .pure _
theorem slot_keeps (p k o s) : Keeps Bare (slot p k o s) :=
  (call_keeps _).bind fun _ => .bind (.ite ((nonces_keeps ..).map _) (.pure _)) fun _ => (call_keeps _).bind fun _ =>
    .bind (.ite ((kits_keeps ..).map _) (.pure _)) fun _ => .pure _
/-- The state that the code gives is bare, if it is that of the script. -/
theorem bare {α β : Type} {x : Result α} {m : Builds β} {b : Builder} {R : α → β × Builder → Prop} (h : Sim x (m b) R) (φ : α → Builder)
    (e : ∀ a s, R a s → φ a = s.2) (k : Keeps Bare m) (hb : Bare b) : Sim x (m b) fun a s => R a s ∧ Bare s.2 :=
  h.also (fun a => Bare (φ a)) (fun s => Bare s.2) (fun a s r => by rw [e a s r]) (k.out b hb)
theorem last_eq (l : List (Wire × Wire)) (x) (b : Builder) (h : Bare b) : builder.last b (vector l) x = gates.keep l x b := by
  rw [← calls_eq]
  show Builder.Insts.FrazilTablesGatesWire.last b _ x = _
  unfold Builder.Insts.FrazilTablesGatesWire.last
  rw [h.1]; rfl
theorem product_eq (a b : Wire) (c) : seed_engine.program.Form.product a b c = ok (product a b c) := by
  simp only [seed_engine.program.Form.product, Std.lift, bind_tc_ok, product]
  rw [toVec_of (into_val _ _)]
theorem linear_eq (a : Wire) : seed_engine.program.Form.impl.linear a = ok (linear a) := by
  simp only [seed_engine.program.Form.impl.linear, linear, toVec_nil]

theorem fair_sim (b : Builder) (count lanes : Usize) : Sim (Builder.bits b count lanes) (fair count.val lanes.val b) (Same id count.val) := by
  unfold Builder.bits Builder.bits_loop fair
  rw [mapM_eq, List.range_eq_range', foldlM_run]
  refine Sim.loop _ _ (fun k (s : Builder × alloc.vec.Vec Wire) t => Same id k (s.2, s.1) t) _ count ?_ ?_ _ 0#usize _ _ (by simp)
    ⟨by simp, by simp, rfl⟩
  · rintro i it it' ⟨c, v⟩ ⟨l, c'⟩ hi e ⟨h1, h2, rfl⟩
    dsimp only at h1 h2
    simp only [Builder.bits_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .bind' (call_sim (by rw [source, word_self])) ?_
    rintro ⟨w, p⟩ _ rfl
    refine .step (alloc.vec.Vec.push_spec v w (by scalar_tac)) fun v' hv => .ret ⟨_, rfl, ?_, ?_, rfl⟩
    · simp [hv, ← h1]
    · simp [hv, h2]
  · rintro it it' ⟨c, v⟩ t e h
    exact ⟨(v, c), by simp only [Builder.bits_loop.body, e, bind_tc_ok, uncurry_apply_pair], h⟩

theorem lift_sim (b : Builder) (n lanes : Usize) : Sim (Builder.lift b n lanes) (newLift n.val lanes.val b) Eq := by
  unfold Builder.lift newLift
  rw [call_bind]
  refine .bind' (call_sim (by rw [source, word_self, word_self])) ?_
  rintro ⟨w, p⟩ _ rfl
  simp only [uncurry_apply_pair]
  by_cases h : 1 < n.val
  · rw [if_pos (by scalar_tac), product_eq, bind_tc_ok]
    simp only [if_pos h]
    rw [call_map]
    refine .bind' (call_sim (by rw [opens, set_self, word_zero])) ?_
    rintro ⟨s, p'⟩ _ rfl
    exact .ret rfl
  · rw [if_neg (by scalar_tac)]
    simp only [if_neg h]
    rw [call_pure]
    exact .ret rfl

theorem lifts_sim (b : Builder) (n count lanes : Usize) (h : count.val ≤ n.val ∧ count.val < 2 ^ 30) :
    Sim (Builder.lifts b n count lanes) (newLifts n.val count.val lanes.val b) (Same id count.val) := by
  unfold Builder.lifts Builder.lifts_loop newLifts
  refine .step (Usize.add_spec (by scalar_tac)) fun _ _ => ?_
  rw [mapM_eq, List.range_eq_range', foldlM_run]
  refine Sim.loop _ _ (fun k (s : Builder × alloc.vec.Vec Lift) t => Same id k (s.2, s.1) t) _ count ?_ ?_ _ 0#usize _ _ (by simp)
    ⟨by simp, by simp, rfl⟩
  · rintro i it it' ⟨c, v⟩ ⟨l, c'⟩ hi e ⟨h1, h2, rfl⟩
    dsimp only at h1 h2
    simp only [Builder.lifts_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (Usize.sub_spec (x := n) (y := i) (by omega)) fun j hj => ?_
    rw [show n.val - i.val = j.val by omega]
    refine .bind' (lift_sim c j lanes) ?_
    rintro ⟨w, p⟩ _ rfl
    refine .step (alloc.vec.Vec.push_spec v w (by scalar_tac)) fun v' hv => .ret ⟨_, rfl, ?_, ?_, rfl⟩
    · simp [hv, ← h1]
    · simp [hv, h2]
  · rintro it it' ⟨c, v⟩ t e h
    exact ⟨(v, c), by simp only [Builder.lifts_loop.body, e, bind_tc_ok, uncurry_apply_pair], h⟩

/-- What form asks of the terms. -/
def Closes (further : Option Wire) (t : Terms Wire) : Prop := Short t 256 ∧ (t.one = true → further ≠ none)
theorem keep_under_sim (b : Builder) (t : Terms Wire) (further : Option Wire) (drawn : Wire) (h : Closes further t) :
    Sim (Builder.keep_under b t further drawn)
      ((close gates (form t) further >>= fun x => call fun all => keepUnder ⟨vector x.1, x.2, none⟩ all drawn) b) Eq := by
  unfold Builder.keep_under
  rw [run_bind, ← calls_eq]
  refine .bind' (form_sim builder b t further (by have := h.1.2; omega) fun o => .inr (.inr (h.2 o))) ?_
  rintro ⟨⟨ps, l⟩, c⟩ _ rfl
  simp only [uncurry_apply_pair, call, keepUnder, set_self, vector_val, Functor.map_map]
  exact .left (map_sim _ _) fun ⟨⟨_, _⟩, _⟩ _ e => (spec_ok _).2 e.symm

theorem under_loop_eq (further : Option Wire) (sums b lifts ready i) : Builder.under_loop sums b further lifts ready i =
    Builder.under_loop.body further sums b lifts ready i >>= fun r => match r with
      | cont x => Builder.under_loop x.1 x.2.1 further x.2.2.1 x.2.2.2.1 x.2.2.2.2
      | done x => ok x := by
  unfold Builder.under_loop
  rw [loop.eq_def]
  exact bind_congr (m := Result) fun r => by cases r <;> rfl
theorem under_loop_sim (further : Option Wire) (post : List Lift) : ∀ (forms : List (Terms Wire)) (these pre : List Lift)
    (sums : alloc.vec.Vec (Terms Wire)) (b : Builder) (lifts : Slice Lift) (ready i : Usize), sums.val = forms.reverse →
    (∀ t ∈ forms, Closes further t) → lifts.val = pre ++ these ++ post → i.val = pre.length → forms.length ≤ these.length →
    Sim (Builder.under_loop sums b further lifts ready i) (under further (forms.map form) these b) fun a s =>
      a.1.val = max ready.val s.1.2 ∧ a.2.1 = s.2 ∧ a.2.2.val = pre ++ s.1.1 ++ post ∧ s.1.1.length = these.length := by
  intro forms
  induction forms with
  | nil =>
    intro these pre sums b lifts ready i hs _ hl _ _
    rw [under_loop_eq]
    obtain ⟨⟨o, v⟩, e, h1, -⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global sums)
    rw [hs] at h1
    obtain rfl : o = none := h1
    simp only [Builder.under_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.map_nil, under, run_pure]
    refine .ret ?_
    exact ⟨by simp, rfl, hl, rfl⟩
  | cons t forms ih =>
    intro these pre sums b lifts ready i hs hc hl hi hn
    obtain ⟨l, these, rfl⟩ := List.exists_cons_of_length_pos (show 0 < these.length by simp at hn; omega)
    have lt : i.val < lifts.val.length := by rw [hl, hi]; simp
    have at' : lifts.val[i.val] = l := by simp [hl, hi]
    rw [under_loop_eq]
    obtain ⟨⟨o, v⟩, e, h1, h2⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global sums)
    rw [hs, List.reverse_cons] at h1 h2
    obtain rfl : o = some t := by simpa using h1
    rw [List.dropLast_concat] at h2
    simp only [Builder.under_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.map_cons, under, bind_assoc_eq]
    rw [← bind_assoc (m := Builds), run_bind]
    refine .step (Slice.index_usize_spec lifts i lt) fun x hx => ?_
    rw [hx, at']
    refine .bind' (keep_under_sim b t further l.drawn (hc t List.mem_cons_self)) ?_
    rintro ⟨u, c⟩ _ rfl
    simp only [uncurry_apply_pair, bind_assoc_eq, run_bind, call, readyAt, Functor.map_map]
    refine .bind' (map_sim _ _) ?_
    rintro r _ rfl
    refine .step (core.cmp.Ord.max.trait_default_Usize.spec ready r) fun m hm => ?_
    have := lifts.property
    refine .step (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) fun j hj => ?_
    refine .step (Slice.index_mut_usize_spec lifts i lt) ?_
    rintro ⟨y, back⟩ ⟨hy, rfl⟩
    simp only [uncurry_apply_pair, bind_tc_ok]
    have := ih these (pre ++ [{ l with kept := some u }]) v c (lifts.set i { y with kept := some u }) m j h2
      (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by rw [show y = l from hy.trans at']; simp [hl, hi]) (by simp; scalar_tac)
      (by simpa using hn)
    intro γ k k' hk
    rw [bind_assoc]
    refine this γ k _ fun a s ⟨a1, a2, a3, a4⟩ => ?_
    rw [run_pure, bind_tc_ok]
    refine hk a _ ⟨?_, a2, by simpa using a3, by simp [a4]⟩
    rw [a1, show m.val = max ready.val r.val by rw [hm]; simp, max_assoc]

theorem under_sim (b : Builder) (sums : alloc.vec.Vec (Terms Wire)) (further : Option Wire) (lifts : Slice Lift) (i : Usize)
    {pre these post : List Lift} (hc : ∀ t ∈ sums.val, Closes further t) (hl : lifts.val = pre ++ these ++ post) (hi : i.val = pre.length)
    (hn : sums.val.length ≤ these.length) :
    Sim (Builder.under b sums further lifts i) (under further (sums.val.map form) these b) fun a s =>
      a.1.val = s.1.2 ∧ a.2.1 = s.2 ∧ a.2.2.val = pre ++ s.1.1 ++ post ∧ s.1.1.length = these.length := by
  unfold Builder.under
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  exact (under_loop_sim further post sums.val these pre _ b lifts 0#usize i (by simp [alloc.vec.Vec.val, core.slice.Slice.reverse]) hc hl hi hn).mono
    fun _ _ h => ⟨by simpa using h.1, h.2⟩

end Refine.Frazil.Batch
