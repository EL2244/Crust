import NistP.Small.Aeneas.Writers.Shadow
import NistP.Small.Aeneas.Fields
/-! # From a run of the shadows on a dump to what Kit asks -/
namespace NistP.Small.Aeneas.Shadow
open _root_.Aeneas _root_.Aeneas.Std WP fastp

def shapeOf (D : Dump) (i : ℕ) (sides : ℕ) : Shape :=
  let c := D.comb i
  ⟨c.shape.columns, c.shape.teeth - (if c.shape.shift = 0 then 0 else 1), c.shape.count, i != 0, sides, i == 2, c.offset, padded c,
    if i = 0 then (if sides = 2 then D.top.toNat else 0) else c.shape.join, c.shape.shift⟩
theorem abs_shape {D i h s} (S : Shaped D i h s) : abs s = shapeOf D i h := by
  obtain ⟨a, b, c, d, e, f, g, j, l, n⟩ := S
  simp only [shapeOf, ← a, ← b, ← c, ← d, ← f, ← g, ← j, ← l, ← n, Nat.add_sub_cancel]; rw [← e]; rfl

def programsOk (f : Field) (D : Dump) (room : ℕ) (k : List ℕ) (layout := 0) : Bool :=
  match curve.Program.write_programs ⟨(), [], f, false, 0, 0⟩ ⟨D.method + 256 * layout, [shapeOf D 0 2, shapeOf D 1 1, shapeOf D 2 1, shapeOf D 0 1], k⟩ () ⟨[], [], room⟩ with
  | some (((start, made, win), _), s) => made == D.made && (if D.method = 0 then win == [0, 0] else 27 ≤ win.headD 0 && win == [win.headD 0, D.tabled] && (D.extra ++ D.tabling).isPrefixOf (s.saved.drop (win.headD 0 - 27))) && start.getD 21 0 == s.saved.length && (s.saved.length + 7) / 8 * 8 ≤ room && room < 2 ^ 32 &&
    (List.range 21).all (fun j => (D.programs.getD j []).isPrefixOf (s.saved.drop (start.getD j 0))) && 13 ≤ start.getD 15 0 &&
    (D.programs.getD 21 []).isPrefixOf (s.saved.drop (start.getD 15 0 - 13))
  | none => false
def combOk (f : Field) (D : Dump) (i : ℕ) : Bool :=
  match comb.Program.new_comb ⟨(), [], f, true, 0, 0⟩ (shapeOf D i (if i = 0 then 2 else 1)) () (i == 3) ⟨turned (D.writers.getD i []).tail, [], 0⟩ with
  | some (_, s) => s.todo.isEmpty
  | none => false

variable {C : Curve} {K : Kit C}
theorem abs_fresh {p : comb.Program} {b} (f : p.field = K.f) (l : p.live = b) (n : p.length.val = 0) (t : p.top.val = 0) : abs p = Program.mk () [] (abs K.f) b 0 0 := by
  simp [← f, ← l, abs, n, t, nl]

theorem programs (h : programsOk (abs K.f) K.D K.room (K.D.constants.take 50) K.layout) : WritesPrograms K := fun p P w f l n t ⟨_, ⟨me, _⟩, ⟨a, b, c, d, e, sa, ⟨sb, _⟩, sc, sd⟩, kc, _⟩ r => by
  let E : Env := ⟨K.f, fun l _ _ => l = [], w.length, nofun, nofun⟩
  have S := curve.Program.write_programs.sim (E := E) (t₀ := []) (fun _ _ _ _ => id) p P w
  rw [abs_fresh f l n t, show abs P = Parameters.mk (K.D.method + 256 * K.layout) [abs a, abs b, abs c, abs d] (K.D.constants.take 50) by simp [abs, e, me, kc], abs_shape sa, abs_shape sb, abs_shape sc, abs_shape sd] at S
  unfold programsOk at h
  split at h; swap; cases h
  rename_i start made win _ s q
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.isPrefixOf_iff_prefix] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine spec_mono (S _ _ _ ⟨f, rfl, rfl, r, h4, List.nil_prefix⟩ q) fun y ⟨u, _, _, v, _, _, x⟩ => ?_
  obtain ⟨rfl, rfl, rfl⟩ : start = y.1.1.val.map (·.val) ∧ made = y.1.2.1.val ∧ win = y.1.2.2.val.map (·.val) := ⟨congrArg (·.1.1) u, congrArg (·.1.2.1) u, congrArg (·.1.2.2) u⟩
  have g (j) (hj : j < 22) : (y.1.1.val[j]!).val = (y.1.1.val.map (·.val)).getD j 0 := by simp [hj]
  refine ⟨h1, ?_, v, by rwa [g 21 (by decide), h2], fun j hj => ?_, fun _ => ?_⟩
  · unfold Tabling; split at h0 <;> rename_i z
    · rw [if_pos z]; exact beq_iff_eq.1 h0
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at h0
      rw [if_neg z, g 21 (by decide), h2, nl, List.map_take]
      exact ⟨_, by rw [Nat.sub_add_cancel h0.1.1]; exact h0.1.2, (List.prefix_iff_eq_take.1 x) ▸ h0.2⟩
  · rw [g 21 (by decide), g j (by omega), h2, nl, List.map_take]
    exact (List.prefix_iff_eq_take.1 x) ▸ h5 j hj
  rw [g 21 (by decide), g 15 (by omega), h2, nl, List.map_take]
  exact ⟨h6, (List.prefix_iff_eq_take.1 x) ▸ h7⟩

theorem combs (h : ∀ i ∈ [0, 1, 3], combOk (abs K.f) K.D i) : WritesCombs K := fun i hi I run table p s w f l n t sh H => by
  have S := comb.Program.new_comb.sim (E := ⟨K.f, I, 0, run, table⟩) (d₀ := []) p s w (i == 3)
  rw [abs_fresh f l n t, abs_shape sh] at S
  have h := h i hi
  unfold combOk at h
  split at h; swap; cases h
  rename_i q
  exact spec_mono (S _ _ _ ⟨f, H, rfl, le_rfl, Nat.two_pow_pos 32, List.nil_prefix⟩ q) fun y ⟨_, _, v, _⟩ => List.isEmpty_iff.1 h ▸ v

/-- The checks on a dump, which read only the moduli among its constants. -/
def Ok (f : Field) (D : Dump) (layout := 0) : Prop := programsOk f D (40880 - (Seam.words D 0 + 7) / 8 * 8 - Seam.words D 1) (D.constants.take 50) layout ∧ combOk f D 0 ∧ combOk f D 1 ∧ combOk f D 3
theorem Ok.writes {D : Dump} {cpu c y} (h : Ok (abs K.f) D y) (e : K.D = forCpu (D.chosen c) cpu) (z : K.layout = y := by rfl) : WritesPrograms K ∧ WritesCombs K :=
  ⟨programs (by
    have : (forCpu (D.chosen c) cpu).constants.take 50 = D.constants.take 50 := by simp only [forCpu, Dump.chosen]; repeat rw [List.take_set_of_le (by decide)]
    unfold Kit.room; rw [e, this, z]; exact h.1), combs (by rw [e]; exact List.forall_mem_cons.2 ⟨h.2.1, List.forall_mem_cons.2 ⟨h.2.2.1, List.forall_mem_singleton.2 h.2.2.2⟩⟩)⟩

end NistP.Small.Aeneas.Shadow
