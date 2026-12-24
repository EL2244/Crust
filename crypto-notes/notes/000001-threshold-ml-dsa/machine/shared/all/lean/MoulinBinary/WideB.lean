import MoulinBinary.WideA
import Small.LowR
import Small.VecEdge
/-! Words in one access. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {y : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {m : Lang.St} {s : Ir.St} {n dep : Nat} {b r : Code} {o : Opd} {f : Flow}
  {body : Stmt} {res : Expr}

/-- The codes b and r do what body and result do; o is the result. -/
def Does (G : Globe) (y : Ctx) (n dep : Nat) (d : Dyn) (bl : List Blk) (ρ : Places) (b r : Code) (o : Opd) (F : Nat → Processor.K Nat)
    (body : Stmt) (res : Expr) (m : Lang.St) (s : Ir.St) : Prop :=
  ∀ t e, Big G.E.O G.E.durable body ρ m s.done t e → ∃ m' k', e = some (m', k') ∧ ∀ v, res.eval (ρ.view m') = some v →
    v < (res.width y.h).lim ∧ ∃ u1 s1 u2 s', exec G.E (run G.E dep) d.fp y.frame b s = some (u1, false, s1) ∧
      exec G.E (run G.E dep) d.fp y.frame r s1 = some (u2, false, s') ∧ o.val s' = v ∧ s'.done = k' ∧ Mem G bl m' s' (d.fp + y.frame) ∧
      Keeps G y n d.fp bl s s' ∧ noLeak (u1 ++ u2) = noLeak t ∧
      ∀ κ, Turns (F s.done κ) (t ++ [.leak (res.leak (ρ.view m'))]) (u1 ++ u2) (κ k')

theorem at_val {c : Acc} {a len fp : Nat} (h : Leads c n fp s a len) (k : Nat) : (at_ c k).at fp s = a + k := by
  rw [← h.at_]; simp only [Ref.at, at_, Option.elim_none, Nat.zero_shiftLeft]; omega
theorem skips (l : List (List Nat)) (x : List Nat) (κ : Unit → Tr) :
    Turns (Vec.K.skip (l.length + 1) κ) (l.map .leak ++ [.leak x]) [] (κ ()) := by
  have := Vec.skip_turns (l ++ [x]) κ
  rwa [List.length_append, List.map_append] at this
theorem sum_load {a : Nat} {A : Array Nat} (h : Holds s a .u8 A) : ∀ k, k ≤ A.size → sum A ((List.range k).map fun j => (j, 8 * j)) = Small.load s.mem a k
  | 0, _ => rfl
  | k + 1, hk => by
    have e : Small.load s.mem (a + k) 1 = rd A k := h.2 k (by omega)
    have := sum_load h k (by omega)
    simp only [sum, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
    rw [this, load_add, e, Nat.shiftLeft_eq, Nat.mul_comm (rd A k)]; rfl

theorem load_does (h : wideGet y body res n = some (b, r, o, f)) (hr : Rel G y n d bl ρ m s) : Does G y n dep d bl ρ b r o (f d) body res m s := by
  intro t e hb
  simp only [wideGet, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, hc, env, cnt, h1, T, h2, _, gd, h⟩ := h
  obtain ⟨w8, hT, lim⟩ := guard_some gd
  obtain ⟨m', l, rfl, ar, -, rfl, rfl, ok⟩ := gathers_sound body h1 hr.nv.1 rfl nofun hb
  refine ⟨m', _, rfl, fun v ev => ?_⟩
  obtain ⟨rfl, inb⟩ := terms_sound (s := ρ.view m') ok (by rw [view_arr]; simp only [Lang.St.read, Lang.St.arr, ar]) res h2 ev
  obtain ⟨ld, -, ly, -⟩ := hr.arr 0 c hc
  obtain ⟨-, ho, -⟩ := hr.mem.holds ly
  rw [w8] at ho
  generalize T.length = k at *
  subst hT
  have le : 0 < k → k ≤ (m.read (ρ.at 0)).size := fun p => by
    have := inb (k - 1, 8 * (k - 1)) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)
    simp only at this; omega
  have ins : 0 < k → ∀ j z, j + z ≤ k → inside (s.read ++ s.write) (d.ad.getD 0 0 + j) z = true := fun p j z q =>
    inside_sub ho.1 (Nat.le_add_right ..) (by have := le p; rw [show nb .u8 = 1 from rfl]; omega)
  have mm := hr.mem.vars ar
  split at h
  · subst k
    cases h
    rw [sum_load ho 3 (le (by decide))]
    have k1 : Same n s (s.set n (Small.load s.mem (d.ad.getD 0 0 + 0) 2)) := .set (Nat.le_refl _)
    have e1 := Vec.exec_get (E := G.E) (enter := run G.E dep) (frame := y.frame) (v := n) (at_val ld 0) (ins (by decide) 0 2 (by decide))
    have e2 := Vec.exec_get (E := G.E) (enter := run G.E dep) (frame := y.frame) (v := n + 1) (k := 1) (at_val (ld.same k1 (Nat.le_refl _)) 2)
      (ins (by decide) 2 1 (by decide))
    generalize hx : Small.load s.mem (d.ad.getD 0 0 + 0) 2 = x at *
    have hz : Small.load (s.set n x).mem (d.ad.getD 0 0 + 2) 1 = Small.load s.mem (d.ad.getD 0 0 + 2) 1 := rfl
    rw [hz] at e2
    generalize hz' : Small.load s.mem (d.ad.getD 0 0 + 2) 1 = z at *
    have x16 : x < 2 ^ 16 := hx ▸ load_lt (n := 2)
    have z8 : z < 2 ^ 8 := by rw [← hz']; exact load_lt (n := 1)
    have e3 := exec_alu (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := y.frame) (op := .shl) (w := 64) (d := n + 1) (a := .var (n + 1))
      (b := .lit 16) (s := (s.set n x).set (n + 1) z) (by simp only [Opd.val, var_set_same]; omega) (show 16 < 2 ^ 64 by decide) nofun
    have v3 : Alu.shl.eval 64 (Opd.val ((s.set n x).set (n + 1) z) (.var (n + 1))) (Opd.val ((s.set n x).set (n + 1) z) (.lit 16)) = z * 2 ^ 16 := by
      simp only [Opd.val, var_set_same, Alu.eval, Nat.shiftLeft_eq, Nat.reduceMod]; omega
    rw [v3] at e3
    have a1 : (((s.set n x).set (n + 1) z).set (n + 1) (z * 2 ^ 16)).var n = x := by
      rw [var_set_ne _ _ (by omega), var_set_ne _ _ (by omega), var_set_same]
    have e4 := exec_alu (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := y.frame) (op := .add) (w := 64) (d := n) (a := .var n)
      (b := .var (n + 1)) (s := ((s.set n x).set (n + 1) z).set (n + 1) (z * 2 ^ 16)) (by simp only [Opd.val, a1]; omega)
      (by simp only [Opd.val, var_set_same]; omega) nofun
    have k4 := fun v => ((k1.trans (Same.set (n := n) (y := n + 1) (v := z) (by omega)) (Nat.le_refl _)).trans
      (Same.set (n := n) (y := n + 1) (v := z * 2 ^ 16) (by omega)) (Nat.le_refl _)).trans (Same.set (y := n) (v := v) (Nat.le_refl _)) (Nat.le_refl _)
    refine ⟨Nat.lt_of_lt_of_le load_lt lim, _, _, [], _, exec_seq e1 (exec_seq e2 (exec_seq e3 e4)), exec_skip, ?_, rfl, mm.same (k4 _),
      .of_same (k4 _) (Nat.le_refl _), (noLeak_leaks l).symm, fun κ => ?_⟩
    · rw [show (3 : Nat) = 2 + 1 from rfl, load_add, hz', show Small.load s.mem (d.ad.getD 0 0) 2 = x from hx]
      simp only [Opd.val, var_set_same, a1, Alu.eval]; omega
    · exact ((skips l _ _).trans (((Turns.put_one _ _).put _).put _)).cast (List.append_nil _) rfl
  · split at h <;> cases h
    rename_i p
    have p : 0 < k := by omega
    rw [sum_load ho k (le p)]
    have k1 : Same n s (s.set n (Small.load s.mem (d.ad.getD 0 0 + 0) k)) := .set (Nat.le_refl _)
    exact ⟨Nat.lt_of_lt_of_le load_lt lim, _, _, [], _, Vec.exec_get (at_val ld 0) (ins p 0 k (by omega)), exec_skip, var_set_same .., rfl,
      mm.same k1, .of_same k1 (Nat.le_refl _), (noLeak_leaks l).symm,
      fun κ => ((skips l _ _).trans (Turns.put_one _ _)).cast (List.append_nil _) rfl⟩

theorem chain_le {q : Region} {x : Nat} {m' : Lang.St} : ∀ {k j m}, Chain q x j (k + 1) m m' → j + (k + 1) ≤ q.len
  | 0, _, _, h => h.1
  | k + 1, j, _, ⟨_, _, _, h⟩ => by have := chain_le h; omega
theorem chain_mem (hG : G.Ok) {q : Region} {x a lim fp : Nat} {m' : Lang.St} (hl : Lies bl q .u8 true a) : ∀ {k j m} {s : Ir.St}, Mem G bl m s lim →
    Chain q x j k m m' → Mem G bl m' { s with mem := Small.store s.mem (a + j) (x >>> (8 * j)) k } lim ∧
      Framed G bl fp s { s with mem := Small.store s.mem (a + j) (x >>> (8 * j)) k }
  | 0, _, _, _, h, c => ⟨h.vars c, .refl⟩
  | k + 1, j, m, s, h, ⟨p, m1, e, c⟩ => by
    obtain ⟨-, a1, a2⟩ := h.put (fp := fp) (v := x >>> (8 * j) % 256) hG hl p (Nat.mod_lt _ (by decide))
    obtain ⟨b1, b2⟩ := chain_mem hG hl (a1.vars e) c
    have z : Small.store (Small.store s.mem (a + j <<< sh .u8) (x >>> (8 * j) % 256) (nb .u8)) (a + (j + 1)) (x >>> (8 * (j + 1))) k =
        Small.store s.mem (a + j) (x >>> (8 * j)) (k + 1) := by
      show Small.store (wr s.mem (a + j) (x >>> (8 * j) % 256 % 256)) _ _ _ = Small.store (wr s.mem (a + j) (x >>> (8 * j) % 256)) (a + j + 1) _ k
      rw [Nat.mod_mod, Nat.mul_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ (8 * 1)]; rfl
    simp only [z] at b1 b2
    exact ⟨b1, a2.trans b2⟩

theorem store_does (hG : G.Ok) (h : widePut y body res n = some (b, r, o, f)) (hr : Rel G y n d bl ρ m s) :
    Does G y n dep d bl ρ b r o (f d) body res m s := by
  intro t e hb
  simp only [widePut, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, hc, k, cnt, h1, _, gd, h⟩ := h
  obtain ⟨w8, wr, nv, h0⟩ := guard_some gd
  obtain rfl := lit_eq h0
  obtain ⟨m', l, rfl, rfl, rfl, ch⟩ : ∃ m' l, e = some (m', s.done) ∧ t = List.map .leak l ∧ l.length = cnt ∧ Chain (ρ.at 0) (m.var 0) 0 k m m' := by
    simp only [Option.or_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, h1, rfl, rfl⟩ | ⟨-, _, h1, rfl, rfl⟩
    · obtain ⟨m', l, j, a1, -, a2, a3, a4, a5⟩ := spells_sound body h1 hb
      obtain rfl : _ = j := a4.trans (Nat.zero_add _)
      exact ⟨m', l, a1, a2, a3, a5⟩
    · exact looped_sound h1 hr.nv.1 hb
  refine ⟨m', _, rfl, fun v ev => ?_⟩
  cases ev
  obtain ⟨ld, -, ly, -⟩ := hr.arr 0 c hc
  rw [w8, wr] at ly
  obtain ⟨-, -, wi⟩ := hr.mem.holds ly
  obtain ⟨vx, x64⟩ := hr.vars 0 nv
  have x64 := Nat.lt_of_lt_of_le x64 (lim_64 _)
  have vx : s.var y.vb = m.var 0 := vx
  obtain ⟨mm, fr⟩ := chain_mem (fp := d.fp) hG ly hr.mem ch
  have ins : 0 < k → ∀ j z, j + z ≤ k → inside s.write (d.ad.getD 0 0 + j) z = true := fun p j z q => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have := chain_le ch
    exact inside_sub (wi rfl) (Nat.le_add_right ..) (by rw [show nb .u8 = 1 from rfl]; omega)
  have low := hr.nv.2
  generalize m.var 0 = x at *
  split at h
  · subst k
    cases h
    have e1 := Vec.exec_put (E := G.E) (enter := run G.E dep) (frame := y.frame) (o := .var y.vb) (at_val ld 0) (ins (by decide) 0 2 (by decide))
    simp only [Opd.val, vx] at e1
    have e2 := exec_alu (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := y.frame) (op := .shr) (w := 64) (d := n) (a := .var y.vb)
      (b := .lit 16) (s := { s with mem := Small.store s.mem (d.ad.getD 0 0 + 0) x 2 }) (by simp only [Opd.val, vx]; exact x64) (show 16 < 2 ^ 64 by decide) nofun
    have v2 : Alu.shr.eval 64 (Opd.val { s with mem := Small.store s.mem (d.ad.getD 0 0 + 0) x 2 } (.var y.vb))
        (Opd.val { s with mem := Small.store s.mem (d.ad.getD 0 0 + 0) x 2 } (.lit 16)) = x / 256 / 256 := by
      simp only [Opd.val, vx, Alu.eval, Nat.shiftRight_eq_div_pow, Nat.reduceMod]; omega
    rw [v2] at e2
    have k2 : Same n { s with mem := Small.store s.mem (d.ad.getD 0 0 + 0) x 2 }
        (St.set { s with mem := Small.store s.mem (d.ad.getD 0 0 + 0) x 2 } n (x / 256 / 256)) := .set (Nat.le_refl _)
    have e3 := Vec.exec_put (E := G.E) (enter := run G.E dep) (frame := y.frame) (o := .var n) (k := 1)
      (at_val (Leads.same (s := { s with mem := Small.store s.mem (d.ad.getD 0 0 + 0) x 2 }) (len := (ρ.at 0).len) ⟨ld.at_, by rw [← ld.len]; cases c.len <;> rfl, ld.low⟩ k2
        (Nat.le_refl _)) 2) (ins (by decide) 2 1 (by decide))
    simp only [Opd.val, var_set_same] at e3
    refine ⟨lim_pos _, _, _, [], _, exec_seq e1 (exec_seq e2 e3), exec_skip, rfl, rfl, mm.same (n := 0) ⟨rfl, rfl, rfl, rfl, nofun⟩,
      ⟨fr, rfl, fun z p => var_set_ne _ _ (Nat.ne_of_lt p.1)⟩, (noLeak_leaks l).symm, fun κ => ?_⟩
    exact ((skips l _ _).trans (((Turns.put_one _ _).put _).put _)).cast (List.append_nil _) rfl
  · split at h <;> cases h
    rename_i p
    have e1 := Vec.exec_put (E := G.E) (enter := run G.E dep) (frame := y.frame) (o := .var y.vb) (at_val ld 0) (ins (by omega) 0 k (by omega))
    simp only [Opd.val, vx] at e1
    exact ⟨lim_pos _, _, _, [], _, e1, exec_skip, rfl, rfl, mm, ⟨fr, rfl, fun _ _ => rfl⟩, (noLeak_leaks l).symm,
      fun κ => ((skips l _ _).trans (Turns.put_one _ _)).cast (List.append_nil _) rfl⟩

end Small.Wide
