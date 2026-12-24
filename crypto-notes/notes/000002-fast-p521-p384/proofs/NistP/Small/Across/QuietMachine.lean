import NistP.Small.Across.Machine
import NistP.Small.Across.QuietBack
/-! # What a program on secrets leaves shows nothing of them -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi Aeneas Aeneas.Join Classical

/-- The programs on secrets wipe; they give no cell of the memory as a result, and do not take PACE as an input. -/
structure Silent (env : Env) (p : Program) (As : List Abi) (call : Run → Call) (D : Dump) : Prop where
  wipes : ∀ A ∈ As, ∀ v, ∀ i ∈ reach D, v ∈ Paces.of (D.runOf i) → ((D.runOf i).secret && i < 100) = true → ∃ c y margin, let g := call ((D.paced v).runOf i)
    Halts env p c y ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ g.wipes A p.data.length margin c
  bare : ∀ i ∈ reach D, ((D.runOf i).secret && i < 100) = true → (D.runOf i).memOut = [] ∧ 119 ∉ (D.runOf i).memIn

/-- Convention and addresses of a call on secrets depend on no word of tables, inputs or output, and on no cell that the program reads as an input.  With Foreign, this has the output apart from the inputs. -/
def Blind (D : Dump) (place : Handed → Abi × (ℕ → W)) : Prop :=
  ∀ i ∈ reach D, ((D.runOf i).secret && i < 100) = true → ∀ x x' : Handed, x.prog = (D.runOf i).prog → x'.prog = (D.runOf i).prog → (x.tables.length, x.n0, x.n1, x.n) = (x'.tables.length, x'.n0, x'.n1, x'.n) →
    (∀ k ∉ (D.runOf i).memIn, x.mem.getD k 0 = x'.mem.getD k 0) → place x = place x'

variable {env : Env} {p : Program} {As : List Abi} {entry stack : ℕ} {symbol more control} {place : Handed → Abi × (ℕ → W)} {Y : Edge.Outside} {x : Handed}

def silent (env : Env) (p : Program) (c : Contract) (r : Run) (β : ℕ → W) (control : W) (mem : List W) (k : ℕ) : W :=
  if k ∈ r.memIn then 0 else match c.post.lookup (.cell (p.data.length + 2) k) with
    | some (.inp j) => if j = r.nArg then control else mem.getD k 0
    | some (.low _ hi) => lowWith control hi
    | some u => Small.word env β [] [] u
    | none => mem.getD k 0

theorem all_at {g : Call} (F : x.For g) (l) : (x.all g.toRun control ++ l).getD g.atControl 0 = control ∧
    ∀ k < memoryWords, (x.all g.toRun control ++ l).getD (g.atControl + 1 + k) 0 = x.mem.getD k 0 := by
  obtain ⟨-, ⟨f2, -, -, -, f6, f7, -⟩, lm, -⟩ := F
  have ln : (words x.mem g.memIn ++ x.tables ++ x.in0 ++ x.in1).length = g.atControl := by simp [words, f2, f6, f7, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt]; omega
  have e : x.all g.toRun control ++ l = (words x.mem g.memIn ++ x.tables ++ x.in0 ++ x.in1) ++ control :: (x.mem ++ (x.out ++ l)) := by simp [Handed.all]
  rw [e]
  refine ⟨by rw [List.getD_append_right _ _ _ _ ln.le, ln, Nat.sub_self]; rfl, fun k hk => ?_⟩
  rw [List.getD_append_right _ _ _ _ (by omega), ln, show g.atControl + 1 + k - g.atControl = k + 1 by omega, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)]

theorem silent_word {z : Place} {g : Call} {c y s s' margin} {r : Run} (F : x.For g) (op : g.opens z.A p.data.length c) (wi : g.wipes z.A p.data.length margin c) (k' : Entered env p g.entry g.stack z control x s)
    (e1 : g.memIn = r.memIn) (e2 : g.memOut = []) (e3 : g.atControl = r.nArg) (post : c.Post env p z.β (x.all g.toRun control ++ z.back :: z.saved) y s s') {k} (hk : k < memoryWords) :
    WordIs p s'.mem z.β k (silent env p c r z.β control x.mem k) := by
  have o2 : c.regions = g.regions z.A p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at op; exact op.1.1.1.2
  obtain ⟨td, ze⟩ := Bool.and_eq_true_iff.1 wi
  obtain ⟨a1, a2⟩ := all_at (control := control) F (z.back :: z.saved)
  unfold silent
  split
  · rename_i mi
    have := List.all_eq_true.1 ze (.cell (p.data.length + 2) k) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ (e1 ▸ mi))))
    obtain ⟨⟨pl, u⟩, hu, q⟩ := List.mem_filterMap.1 (placeTrie_mem (beq_iff_eq.1 this))
    split at q <;> simp only [Option.some.injEq, reduceCtorEq] at q
    rename_i zero
    obtain ⟨v', a', b'⟩ := named o2 post hk (show (_, Val.c 0) ∈ c.post from q ▸ beq_iff_eq.1 zero ▸ hu)
    exact (show v' = 0 from a') ▸ b'
  cases l : c.post.lookup (.cell (p.data.length + 2) k) with
  | none => exact fun j hj => (untold o2 (k'.layouts F op).2 post hk (fun v hv => by simpa using List.lookup_eq_none_iff.1 l _ hv) j hj).trans (old_word k' hk j hj)
  | some u =>
    obtain ⟨v', a, b⟩ := named o2 post hk (Join.lookup_mem l)
    have t := List.all_eq_true.1 td _ (Join.lookup_mem l)
    cases u with
    | c _ | ptr _ _ | code _ => cases a; exact b
    | any => cases t
    | low j hi => dsimp only; rw [← a1, ← beq_iff_eq.1 t]; exact (show v' = _ from a) ▸ b
    | out j =>
      have := List.mem_of_getElem? (l := g.outs z.A p.data.length) (i := j) (by simpa using t)
      simp [Call.outs, e2] at this
    | inp j =>
      dsimp only
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Isa.Place.cell.injEq, true_and] at t
      have a : v' = _ := a
      rcases t with (t | t) | t
      · omega
      · rw [if_pos (e3 ▸ t), ← a1, ← t]; exact a ▸ b
      · rw [if_neg (by omega), ← a2 k hk, show g.atControl + 1 + k = j by omega]; exact a ▸ b

theorem read_sizes {r free i} (F : x.Fits r free) (lm : x.mem.length = memoryWords) : let z := Handed.read r (mask i r (x.all r control))
    (z.tables.length, z.n0, z.n1, z.n) = (x.tables.length, x.n0, x.n1, x.n) := by
  obtain ⟨-, ⟨f2, f3, f4, f5, -⟩, -⟩ := F
  have l : (mask i r (x.all r control)).length = (x.all r control).length := by unfold mask; split <;> simp
  simp only [Handed.read, List.length_take, List.length_drop, l, f2, f3, f4, f5, Prod.mk.injEq, and_true]
  simp [Handed.all, words, Run.tableAt, f2]

theorem read_mask {r free i} (F : x.Fits r free) (lm : x.mem.length = memoryWords) (sec : (r.secret && i < 100) = true) :
    (Handed.read r (mask i r (x.all r control))).prog = r.prog ∧ ∀ k ∉ r.memIn, (Handed.read r (mask i r (x.all r control))).mem.getD k 0 = x.mem.getD k 0 := by
  refine ⟨rfl, fun k hk => ?_⟩
  have rd := congrArg (·.mem) (read_all (control := control) F lm)
  simp only [Handed.read] at rd ⊢
  conv_rhs => rw [← rd]
  rw [mask, if_pos sec]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, List.getElem?_mapIdx]
  split
  · have : ¬ hidden r (r.nArg + 1 + k) := by
      rintro (h | h | ⟨k', a, b⟩) <;> first | omega | exact hk ((show k = k' by omega) ▸ a)
    cases (x.all r control)[r.nArg + 1 + k]? <;> simp [this]
  · rfl

variable {call : Run → Call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free : List ℕ}

/-- STATUS: as `foreign_does`, where what a program on secrets leaves is told from the masked words. -/
theorem foreign_quiet (M : Assembly env p As entry stack call C D R X free) (S : Silent env p As call D) (bl : Blind D place) (h : Foreign env p entry stack As symbol more control place Y) :
    ∃ f J : ℕ → List W → List W, (∀ i ∈ reach D, ∀ y, Computes C D R X i y (f i y) ∧ (f i y).length = (D.runOf i).results) ∧ (∀ i y, (J i y).length = memoryWords) ∧
      ∀ runs : List (ℕ × Run), runs ≠ [] → (∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1) → ∀ pr w t a b o m v m', Does runs free f (fun i y => J i (mask i (D.runOf i) y)) control pr w t a b o m v m' →
        Y symbol ([pr, w, t, a, b, o] ++ more) m = some (v, m') := by
  have sv := M.performed
  choose! G hG using sv
  have tl := fun A hA v i hi hv => Told.fn (control := control) (M.told A hA v i hi hv)
  choose! c y T hT using tl
  have sw := S.wipes
  choose! c' y' mg hW using sw
  obtain ⟨A0, h0⟩ := List.exists_mem_of_ne_nil _ M.some
  let x (i) (y : List W) := Handed.read (D.runOf i) y
  let A (i y) := if (h.full (x i y)).A ∈ As then (h.full (x i y)).A else A0
  let v (i y) := if ((x i y).mem.getD 119 0).toNat ∈ Paces.of (D.runOf i) then ((x i y).mem.getD 119 0).toNat else (Paces.of (D.runOf i)).head (Paces.some _)
  let Z (i y) := words y (List.range (D.runOf i).all) ++ (h.full (x i y)).back :: (h.full (x i y)).saved
  have so := M.sound
  simp only [sound, fits, Bool.and_eq_true, List.all_eq_true (l := reach D)] at so
  refine ⟨fun i y => low ((List.range (D.runOf i).results).map ((G (A i y) (v i y) i (Z i y)).getD · 0)),
    fun i y => (List.range memoryWords).map fun k => if (D.runOf i).secret && i < 100 then silent env p (c' (A i y) (v i y) i) (D.runOf i) (h.full (x i y)).β control (x i y).mem k
      else (T (A i y) (v i y) i (h.full (x i y)).β (Z i y) k).getD ((x i y).mem.getD k 0), fun i hi y => ⟨?_, by simp [low_length]⟩, fun _ _ => by simp, ?_⟩
  · obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, -⟩, -⟩ := so.2 i hi
    refine Computes.low s2 s3 (Computes.within (Computes.pad (n := (D.runOf i).all) (List.all_eq_true.2 fun g hg => ?_) (computes_paced ((hG (A i y) ?_ (v i y) i hi ?_).2 _))) (so.1.1.1 i hi))
    · have := List.all_eq_true.1 s1 g hg
      have le : (D.runOf i).nArg ≤ (D.runOf i).all := by unfold Run.all; omega
      cases g <;> simp only [Given.below, List.all_eq_true, decide_eq_true_eq] at this ⊢ <;> first | omega | exact fun k hk => (this k hk).trans_le le
    · simp only [A]; split <;> assumption
    · simp only [v]; split <;> first | assumption | exact List.head_mem _
  rintro runs ne hr pr w t a b o m r m' ⟨z, hz, ⟨F, rfl, B⟩ | ⟨e, he, F, rfl, B⟩⟩
  · obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [List.headD_cons, (hr e (.head _)).2, consts_runOf] at F
    obtain ⟨m2, q, B'⟩ := wipe_done M h hz ⟨F.prog, F.sizes, F.pace, F.consts⟩
    exact B.unique B' ▸ q
  obtain ⟨i, r⟩ := e
  obtain ⟨n, rfl⟩ : i ∈ reach D ∧ r = D.runOf i := hr _ he
  have rd : x i (z.all (D.runOf i) control) = z := read_all F hz.sizes.1
  have hA := h.full_A hz
  have ea : A i (z.all (D.runOf i) control) = (h.full z).A := by simp only [A, rd, hA, if_true]
  have ev : v i (z.all (D.runOf i) control) = (z.mem.getD 119 0).toNat := by simp only [v, rd, F.pace, if_true]
  have ez : Z i (z.all (D.runOf i) control) = z.all (D.runOf i) control ++ (h.full z).back :: (h.full z).saved := by
    have ln : (z.all (D.runOf i) control).length = (D.runOf i).all := by
      obtain ⟨-, ⟨f2, -, -, -, f6, f7, f8⟩, -⟩ := F
      simp [Handed.all, words, f2, f6, f7, f8, hz.sizes.1, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt]; omega
    simp only [Z, rd]; congr 1
    exact List.ext_getElem (by simp [words, ln]) fun j h1 h2 => by simp [words, h2]
  dsimp only at B ⊢
  rw [ea, ev, ez] at B ⊢
  obtain ⟨m2, q, B'⟩ := run_done M h hz n F (hG _ hA _ i n F.pace).1 rfl (J := (List.range memoryWords).map fun k => if (D.runOf i).secret && i < 100 then
      silent env p (c' (h.full z).A (z.mem.getD 119 0).toNat i) (D.runOf i) (h.full z).β control z.mem k
      else (T (h.full z).A (z.mem.getD 119 0).toNat i (h.full z).β (z.all (D.runOf i) control ++ (h.full z).back :: (h.full z).saved) k).getD (z.mem.getD k 0)) fun lt => by
    by_cases sec : ((D.runOf i).secret && i < 100) = true
    · obtain ⟨t1, t2, t3, t4⟩ := hW _ hA _ i n F.pace sec
      obtain ⟨_, _, _, form, -⟩ := M.form ((D.paced (z.mem.getD 119 0).toNat).runOf i)
      refine ⟨_, _, t1, t2, t3, fun s s' a b d k hk => ?_⟩
      rw [getD_range hk, if_pos sec]
      have rp := run_paced (D := D) (z.mem.getD 119 0).toNat i
      exact silent_word (r := D.runOf i) a t2 t4 b (by rw [form, rp]) (by rw [form, rp]; exact (S.bare i n sec).1) (by rw [form, rp]; rfl) (by rw [form, rp]; exact d) hk
    · obtain ⟨t1, t2, t3, t4⟩ := hT _ hA _ i n F.pace
      exact ⟨_, _, t1, t2, t3, fun s s' a b d k hk => by rw [getD_range hk, if_neg sec]; exact t4 _ z s s' _ rfl a b d k hk⟩
  refine B.unique (?_ : Becomes _ m2 _ _ _ _ _) ▸ q
  convert B' using 2
  by_cases sec : ((D.runOf i).secret && i < 100) = true
  · obtain ⟨e1, e2⟩ := read_mask (control := control) F hz.sizes.1 sec
    have pl : place (x i (mask i (D.runOf i) (z.all (D.runOf i) control))) = place z := bl i n sec _ _ e1 F.prog (read_sizes F hz.sizes.1) e2
    have fa (u) : (h.full u).A = (place u).1 ∧ (h.full u).β = (place u).2 := by unfold Foreign.full; split <;> exact ⟨rfl, rfl⟩
    have a' : A i (mask i (D.runOf i) (z.all (D.runOf i) control)) = (h.full z).A := by
      simp only [A]; rw [(fa _).1, pl, ← (fa z).1, if_pos hA]
    have v' : v i (mask i (D.runOf i) (z.all (D.runOf i) control)) = (z.mem.getD 119 0).toNat := by
      simp only [v]; rw [e2 119 (S.bare i n sec).2, if_pos F.pace]
    refine List.map_congr_left fun k _ => ?_
    rw [if_pos sec, if_pos sec, a', v', (fa _).2, pl, ← (fa z).2]
    unfold silent
    split <;> [rfl; rw [e2 k ‹_›]]
  · rw [show mask i (D.runOf i) (z.all (D.runOf i) control) = z.all (D.runOf i) control from if_neg sec, ea, ev, ez, rd]

end NistP.Small.Across
