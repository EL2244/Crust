import MoulinTables.Proof.Engine.Values

/-! # The program of a batch reads the stored key modulo `2^17` and `2^16` only -/
noncomputable section
namespace KeyMoves.OnEngine.Upper
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame
open MoulinCores.Run (Lin Quad val drawn const times total lin quad squared)
open MoulinCores.Run.Wired (wire_times)

section Bare
variable {G : Setting} {k k' : Kind G.H G.σ}
/-- The wire reads no lasting wire. -/
structure Bare (w : G.Wire k) : Prop where off : ∀ s l e, w.lasting s l e = none
def BareForm (φ : G.Form k) : Prop := (∀ t ∈ φ.prods, Bare t.1 ∧ Bare t.2) ∧ ∀ w ∈ φ.lin, Bare w
theorem Bare.add {w w' : G.Wire k} (a : Bare w) (b : Bare w') : Bare (w.add w') := ⟨fun s l e => by
  simp only [Wire.add, a.off, b.off]; rfl⟩
theorem Bare.map {w : G.Wire k} (a : Bare w) (m : G.Replies → k.Map k') : Bare (w.map m) := ⟨fun s l e => by
  simp only [Wire.map, a.off]; rfl⟩
theorem bare_total (s) {ws : List (G.Wire k)} (h : ∀ w ∈ ws, Bare w) : Bare (total s ws) := by
  induction ws with
  | nil => exact ⟨fun _ _ _ => rfl⟩
  | cons w ws ih => exact (h w List.mem_cons_self).add (ih fun v hv => h v (List.mem_cons_of_mem _ hv))
theorem bare_const (s c) : Bare (const s k c) := ⟨fun _ _ _ => rfl⟩
theorem bare_lin {Pub V : Type} (s) (l : Lin Pub V) (π) {w : V → G.Wire G.bits} (h : ∀ v, Bare (w v)) : Bare (lin s l π w) :=
  bare_total s (List.forall_mem_cons.2 ⟨bare_const .., List.forall_mem_map.2 fun _ _ => (h _).map _⟩)
theorem bare_quad {Pub V : Type} (s) (φ : Quad Pub V) (π) {w : V → G.Wire G.bits} (h : ∀ v, Bare (w v)) : BareForm (quad s φ π w) :=
  ⟨List.forall_mem_map.2 fun _ _ => ⟨bare_lin _ _ _ h, bare_lin _ _ _ h⟩, List.forall_mem_singleton.2 (bare_lin _ _ _ h)⟩
variable (P : G.Program) (h : G.Hand) (a : G.Lass) (e : G.Replies)
theorem wire_las {w : G.Wire k} (b : Bare w) (o) : P.wire w o { h with las := a } e = P.wire w o h e := by
  simp only [Program.wire, b.off, Option.map_none]
theorem form_las {φ : G.Form k} (b : BareForm φ) (c o) : P.form φ c o { h with las := a } e = P.form φ c o h e := by
  unfold Program.form Program.linear
  congr 2
  · exact List.map_congr_left fun t m => by rw [wire_las P h a e (b.1 t m).1, wire_las P h a e (b.1 t m).2]
  · exact List.map_congr_left fun w m => by rw [wire_las P h a e (b.2 w m)]
end Bare

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
theorem bare_draw (s k g) : Bare (draw (F := F) (C := C) (C' := C') s k g) := ⟨fun _ _ _ => rfl⟩
theorem bare_held (x : F.Spot) : Bare (held (C := C) (C' := C') x) := ⟨fun _ _ _ => rfl⟩
theorem bare_up (r : F.Root) : Bare (upWire (C := C) (C' := C') r) := ((bare_draw ..).add (bare_const ..)).map _
theorem bare_bit (l : F.Lifted) : Bare (bitWire (C := C) (C' := C') l) := (bare_const ..).add ((bare_up _).map _)
theorem bare_nonce (a : F.Index) (n c i) : Bare (nonceWire (C := C) (C' := C') a n c i) := by
  cases i <;> exact bare_total _ (List.forall_mem_cons.2 ⟨(bare_up _).map _, List.forall_mem_map.2 fun _ _ => (bare_bit _).map _⟩)
theorem bare_wide (a : F.Index) (i v) : Bare (wideWire (C := C) (C' := C') a i v) := by
  rcases v with (_ | _) | _ <;> exact ⟨fun _ _ _ => rfl⟩
theorem bare_narrow (a : F.Index) (i v) : Bare (narrowWire (C := C) (C' := C') a i v) := by
  rcases v with (_ | _) | _ <;> exact ⟨fun _ _ _ => rfl⟩
theorem bare_toss (a : F.Index) (v) : Bare (tossWire (C := C) (C' := C') a v) := by
  rcases v with _ | _ <;> exact ⟨fun _ _ _ => rfl⟩
theorem bare_cells (a : F.Index) (v) : Bare (cellsWire (C := C) (C' := C') a v) := by
  rcases v with (_ | _) | _
  exacts [⟨fun _ _ _ => rfl⟩, bare_lin _ _ _ (bare_toss a), ⟨fun _ _ _ => rfl⟩]
theorem bare_lifted (l : F.Lifted) : BareForm (liftedForm (C := C) (C' := C') l) := by
  cases l
  exacts [bare_quad _ _ _ (bare_wide _ _), bare_quad _ _ _ (bare_narrow _ _), bare_quad _ _ _ (bare_toss _)]
theorem bare_difference (a : F.Index) : BareForm (differenceForm (C := C) (C' := C') a) :=
  ⟨nofun, List.forall_mem_cons.2 ⟨bare_draw .., List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun _ _ => (bare_up _).map _, List.forall_mem_map.2 fun _ _ => (bare_bit _).map _⟩⟩⟩
theorem bare_out (o : F.Order) (k x u) (e : o.out (C := C) (C' := C') k x = some u) : Bare u.wire := by
  rcases k with _ | n | _ | s | _ | _ | _ | _
  case wide =>
    obtain ⟨a, _ | c⟩ := x <;> simp only [Order.out] at e <;> split_ifs at e <;> cases e <;> exact (bare_draw ..).add (bare_const ..)
  case key => obtain ⟨a, l, b⟩ := x; simp only [Order.out] at e; split_ifs at e; cases e; exact ⟨fun _ _ _ => rfl⟩
  case guard => obtain ⟨a, l, b⟩ := x; simp only [Order.out] at e; split_ifs at e <;> cases e <;> exact ⟨fun _ _ _ => rfl⟩
  case toss =>
    obtain ⟨a, y⟩ := x; simp only [Order.out] at e; split_ifs at e; cases e
    split <;> exact ⟨fun _ _ _ => rfl⟩
  all_goals obtain ⟨a, i⟩ := x; simp only [Order.out] at e; split_ifs at e; cases e
  exacts [bare_lin _ _ _ (bare_cells a), bare_nonce .., ⟨fun _ _ _ => rfl⟩, ⟨fun _ _ _ => rfl⟩]

/-- The stored values differ by multiples of `2^17` in the first part, and of `2^16` in the second. -/
def Near (a a' : (F.setting C C').Lass) : Prop :=
  ∀ l, ∃ y : F.words.R, a (.ring 16) l = a' (.ring 16) l + 2 ^ l.2.elim (fun _ => 17) (fun _ => 16) * y
theorem pr_high (y y' : F.words.R) {u : F.words.R} (hu : u = 2 ^ 17 * y') : (F.kind (.ring 16)).pr y + (F.kind (.ring 16)).pr u = (F.kind (.ring 16)).pr y := by
  have z (m : Short) : (2 ^ 17 : ℕ) • m = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hu, show (2 : F.words.R) ^ 17 * y' = (2 ^ 17 : ℕ) • y' by rw [nsmul_eq_mul]; norm_num, map_nsmul]
  exact (congrArg _ (z _)).trans (add_zero _)
theorem pr_sum {ι M N : Type} [AddCommGroup M] [AddCommGroup N] (r : M →+ N) (l : List ι) {f f' : ι → M} (e : ∀ i, r (f i) = r (f' i)) :
    r (l.map f).sum = r (l.map f').sum := by
  simp only [map_list_sum, List.map_map]; exact congrArg _ (List.map_congr_left fun i _ => e i)
variable (P : (F.setting C C').Program) {h : (F.setting C C').Hand} {a : (F.setting C C').Lass} (n : Near a h.las) (e : F.Values)
include n
theorem cover_las (i c) : (F.kind (.ring 16)).pr (P.form (coverForm i c) 1 none { h with las := a } e) =
    (F.kind (.ring 16)).pr (P.form (coverForm i c) 1 none h e) := by
  rw [form_one, form_one, coverForm, List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_map, List.map_map, List.map_map,
    List.map_map, map_add, map_add, map_add, map_add]
  refine congrArg₂ _ (congrArg₂ _ (pr_sum _ _ fun m => ?_) (pr_sum _ _ fun m => ?_)) (congrArg _ (congrArg _ (List.map_congr_left fun w hw => ?_)))
  · simp only [comp_apply, wire_times, wire_last, wire_las P h a e (bare_nonce ..)]
    obtain ⟨y, hy⟩ := n (F.nonceSlot i, .inl (finProdFinEquiv (m.divNat, m.modNat - c)))
    rw [hy, mul_add, add_mul, map_add, Sum.elim_inl, mul_left_comm, mul_assoc (2 ^ 17)]
    exact pr_high _ _ rfl
  · simp only [comp_apply, wire_times, wire_last, wire_las P h a e (bare_nonce ..)]
    obtain ⟨y, hy⟩ := n (F.nonceSlot i, .inr (finProdFinEquiv (m.divNat, m.modNat - c)))
    obtain ⟨u, hu⟩ := Worth.even_two (c ≤ m.modNat)
    rw [hy, mul_add, add_mul, map_add, Sum.elim_inr]
    refine pr_high _ ((u : F.words.R) * y * P.wire (nonceWire i 16 1 (.inr m)) none h e) ?_
    refine (congrArg (fun n : ℕ => F.words.alg n * (2 ^ 16 * y) * P.wire (nonceWire i 16 1 (.inr m)) none h e) hu).trans ?_
    simp only [map_natCast, Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  · obtain rfl := List.mem_singleton.1 hw
    exact wire_las P h a e ((bare_draw ..).map _) _
omit P
variable (o : F.Order) (L : F.Layout C C')
theorem truth_las (x y) : (o.program L).truth { h with las := a } x e y = (o.program L).truth h x e y := by
  by_cases u : o.Has y.item
  swap
  · simp only [Program.truth, Worth.role_idle u]
  cases y
  case cover i c => rw [Worth.opened' (y := .cover i c) (if_pos u), Worth.opened' (y := .cover i c) (if_pos u)]; exact cover_las _ n _ i c
  case square r =>
    rw [Worth.opened' (y := .square r) (if_pos u), Worth.opened' (y := .square r) (if_pos u), form_las]
    exact ⟨List.forall_mem_singleton.2 ⟨⟨fun _ _ _ => rfl⟩, ⟨fun _ _ _ => rfl⟩⟩, List.forall_mem_singleton.2 ⟨fun _ _ _ => rfl⟩⟩
  case lifted l =>
    rw [Worth.opened' (y := .lifted l) (if_pos u), Worth.opened' (y := .lifted l) (if_pos u), form_las]
    exact ⟨(bare_lifted l).1, List.forall_mem_cons.2 ⟨⟨fun _ _ _ => rfl⟩, (bare_lifted l).2⟩⟩
  case difference i => rw [Worth.opened' (y := .difference i) (if_pos u), Worth.opened' (y := .difference i) (if_pos u), form_las _ _ _ _ (bare_difference i)]
  case wide i j z => rw [Worth.kept' (y := .wide i j z) (if_pos u), Worth.kept' (y := .wide i j z) (if_pos u), form_las _ _ _ _ (bare_quad _ _ _ (bare_wide _ _))]
  case narrow i j z =>
    rw [Worth.kept' (y := .narrow i j z) (if_pos u), Worth.kept' (y := .narrow i j z) (if_pos u), form_las _ _ _ _ (bare_quad _ _ _ (bare_narrow _ _))]
  case toss i z => rw [Worth.kept' (y := .toss i z) (if_pos u), Worth.kept' (y := .toss i z) (if_pos u), form_las _ _ _ _ (bare_quad _ _ _ (bare_toss _))]
  case cells i z => rw [Worth.kept' (y := .cells i z) (if_pos u), Worth.kept' (y := .cells i z) (if_pos u), form_las _ _ _ _ (bare_quad _ _ _ (bare_cells _))]
omit e
theorem run_las (x named r) : (o.program L).run { h with las := a } x named r = (o.program L).run h x named r := by
  induction r with
  | zero => rfl
  | succ r ih => funext y; simp only [Program.run, ih, truth_las n]

end KeyMoves.OnEngine.Upper
