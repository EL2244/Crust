import NistP.Small.A64.Cleared
import NistP.Small.A64.Frame.Check
/-! # The frame after a run that clears -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64

variable {env : Env} {p pq : Program} {C : Curve} {R : C.S} {X : Format C.p} {U : Setup} {d : Done} {g : Call} {dit : W}

/-- From any state that begins it the call returns with zeros in its stack, all but the 160 bytes below the caller's sp, where the caller's registers were saved. -/
def Emptied (env : Env) (p : Program) (g : Call) (dit : W) : Prop := ∀ β x s u, Begins env p g dit β x s →
  ∃ n t e, Isa.Core.run env n u s = some (t, e) ∧ t.rip = x.getD g.nArg 0 ∧ ∀ o, o + 160 < g.stack → t.mem (addr β p.data.length o) = 0

theorem emptied {c f M} (v : Isa.Valid env p c f fun _ => True) (o : g.opens (aapcs dit) p.data.length c) (out : c.exit = .inp g.nArg) (k : g.stack = 8 * (M / 8) + 160)
    (w : g.wipes (aapcs dit) p.data.length M c) : Emptied env p g dit := fun β x s u b => by
  obtain ⟨T, v⟩ := v
  obtain ⟨n, t, e, P, -⟩ := v β x s u (b.of o).1 (b.of o).2 trivial
  simp only [Call.wipes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at w
  have regions : c.regions = g.regions (aapcs dit) p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o; exact o.1.1.1.2
  refine ⟨n, t, _, e, by simpa [out, Val.Is] using P.rip, fun o h => ?_⟩
  have m : Place.cell p.data.length (o / 8) ∈ (List.range fieldAt ++ g.memIn).map (Place.cell (p.data.length + 2)) ++ (List.range (M / 8)).map (Place.cell p.data.length) :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))
  obtain ⟨y, hy, ey⟩ := List.mem_filterMap.1 (Sym.placeTrie_mem (w.2 _ m))
  obtain ⟨pl, val⟩ := y
  split at ey <;> cases ey
  rename_i c0
  cases (show val = .c 0 by simpa using c0)
  have q : 8 * (o / 8) + o % 8 = o := Nat.div_add_mod o 8
  obtain ⟨_, i, j⟩ := show Place.Is env β (c.all p) x (f x) t (.cell p.data.length (o / 8), .c 0) from P.places _ hy
  have hR : (⟨p.data.length, 0, g.stack, true⟩ : Region) ∈ g.regions (aapcs dit) p.data.length := List.mem_filter.2 ⟨by simp, by simp; omega⟩
  have has : (⟨p.data.length, 0, g.stack, true⟩ : Region).Has p.data.length o := ⟨rfl, Nat.zero_le _, by simp; omega⟩
  have j := j _ (List.mem_append_right _ (regions ▸ hR)) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
  rw [q, show _ = (0 : W) from i] at j
  exact j.trans ((by decide : ∀ i < 8, byteOf [0] i = 0) _ (Nat.mod_lt _ (by decide)))

/-- The contract behind it -/
def Framed (env : Env) (p : Program) (g : Call) (dit : W) : Prop :=
  ∃ c f, Isa.Valid env p c f (fun _ => True) ∧ g.opens (aapcs dit) p.data.length c ∧ c.exit = .inp g.nArg ∧ g.stack = 8 * ((g.stack - 160) / 8) + 160 ∧ g.wipes (aapcs dit) p.data.length (g.stack - 160) c

theorem Framed.emptied (h : Framed env p g dit) : Emptied env p g dit := let ⟨_, _, v, o, e, k, w⟩ := h; A64.emptied v o e k w

theorem wipes_full {A nD M c} (h : g.wipes A nD M c) : g.wipes A nD M (full g A nD c) := h

theorem frameOk_sound [Routines] (hl : Loaded env p) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F env p) {ks} (h : frameOk p d ks g dit) : Framed env p g dit := by
  unfold frameOk at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨calls, e⟩, a⟩, b⟩ := h
  obtain ⟨p1, p2, o⟩ := opens_full (n := 0) (uses := d.uses.reverse) (check_shape w)
  exact ⟨full g (aapcs dit) p.data.length c, f.eval F, valid_full p1 p2 ((check_sound hl w fun u hu => G.uses u (List.mem_reverse.1 hu)).mono (fun y _ => calls_pre hp calls y) fun _ _ => rfl), o, e, a, wipes_full b⟩

theorem framePasses_sound [Routines] {quiet} (hl : Loaded env p) (e : only quiet p = pq) (P : Planned (onlyEnv quiet env) pq C R X d) {D ms k run} (h : framePasses p pq U d D ms k run) : ∀ m ∈ ms,
    Framed env p (call p U.F (run (forMode D m.1))) m.2 := fun m hm => by
  subst e
  obtain ⟨F, hp, G⟩ := P
  replace G : (k.units d).Good X (ideal C R) F (onlyEnv quiet env) (only quiet p) := by
    unfold Kind.units; split_ifs <;> first | exact G | exact ⟨fun u hu => G.uses u (List.mem_filter.1 hu).1, G.same, G.lanes, G.opened⟩
  unfold framePasses at h
  generalize k.units d = d at G h
  obtain ⟨x, h⟩ := foundOk_elim h
  obtain ⟨r, e, t⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, List.all_eq_true (l := ms)] at t
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, u⟩, t⟩ := t
  obtain ⟨F', hp', G', -⟩ := extend_good (only_loaded hl) hp G e a b c u
  exact frameOk_sound hl hp' (good_all G') (t m hm)

theorem framed_base (h : Framed (onlyEnv plain env) base g dit) : Framed env machine g dit := by
  rw [← base_eq] at h
  obtain ⟨c, f, v, r⟩ := h
  exact ⟨c, f, only_valid v, r⟩

end NistP.Small.A64
