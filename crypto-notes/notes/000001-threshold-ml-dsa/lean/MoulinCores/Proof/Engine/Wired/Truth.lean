import MoulinCores.Proof.Engine.Wired.Places

/-! # True replies, claims, gaps and outputs of the three programs, on any replies -/
noncomputable section
namespace MoulinCores.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-! ## Values modulo powers of 2 -/
section Words
variable (P : (F.setting C C').Program) {h : (F.setting C C').Hand} (hV : P.Values h) (e : F.Values) {n : ℕ} {w : Words p.Party F.Position n}
  {m : Fin (n + 1)} {s : F.Position}
include hV
theorem mem {k : Kind p.Party F.Position} (y : (F.setting C C').Wire k) : P.wire y none h e ∈ k.W := wire_mem P h e (fun s c => (hV.1 s c).1) hV.2 y
omit hV in
theorem rd_drawn (g : F.Sources × F.Values → ZMod (2 ^ (m.val + 1))) :
    rd w m (P.wire (drawn (G := F.setting C C') s (w.kind m) g) none h e) = tot h.t g := by
  rw [wire_draw_none, rd, map_sum]; exact sum_congr rfl fun U _ => rd_up w m _
theorem rd_times (c : F.Values → ZMod (2 ^ (m.val + 1))) (y : (F.setting C C').Wire (w.kind m)) :
    rd w m (P.wire (times c y) none h e) = c e * rd w m (P.wire y none h e) := by
  rw [wire_times, rd_mul w m ((w.kind m).up_mem _) (mem P hV e y), rd_up]
theorem rd_liftedBit (y : (F.setting C C').Wire (w.kind m)) (θ : F.Values → ZMod (2 ^ (m.val + 1))) :
    rd w m (P.wire (liftedBit y θ) none h e) = lifted (rd w m (P.wire y none h e)) (θ e) := by
  rw [liftedBit, rd_times P hV, wire_plus, wire_const, rd, map_add, (w.kind m).pr_up, lifted, mul_comm, sub_eq_add_neg (_ : ZMod _) (root _)]
theorem rd_map (m' : Fin (n + 1)) {c : ℤ} (hc : (2 : ℤ) ^ (m'.val + 1) ∣ c * 2 ^ (m.val + 1)) (y : (F.setting C C').Wire (w.kind m)) :
    rd w m' (P.wire (y.map fun _ => w.scale m m' c) none h e) = c * ((rd w m (P.wire y none h e)).val : ZMod (2 ^ (m'.val + 1))) := by
  rw [wire_map]; exact rd_scale w m m' hc (mem P hV e y)
theorem rd_squared (g : F.Sources × F.Values → ZMod (2 ^ (m.val + 1))) :
    rd w m (P.form (squared (drawn (G := F.setting C C') s (w.kind m) g)) 1 none h e) = square (tot h.t g) := by
  rw [form_one]
  simp only [squared, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [rd, map_add]
  exact congrArg₂ (· + ·) ((rd_mul w m (mem P hV e (k := w.kind m) _) (mem P hV e (k := w.kind m) _)).trans (by rw [rd_drawn, sq])) (rd_drawn P e g)
omit hV in
theorem two_dvd (n b : ℕ) (hb : b ≤ n) (s : ℤ) : (2 : ℤ) ^ (n + 1) ∣ s * 2 ^ b * 2 ^ (n - b + 1) :=
  Dvd.intro_left s (by rw [mul_assoc, ← pow_add]; congr 2; omega)
omit hV in
theorem cast_pow (R : Type) [Ring R] (b : ℕ) : ((2 ^ b : ℤ) : R) = 2 ^ b ∧ ((-2 ^ b : ℤ) : R) = -2 ^ b := by simp
theorem rd_nonceWire (a i) : rd F.short ⟨16, by omega⟩ (P.wire (nonceWire a i ⟨16, by omega⟩) none h e) = nonceValue h.t e a i := by
  rw [nonceWire, wire_total, List.map_cons, List.sum_cons, List.map_map, rd, map_add, map_list_sum, List.map_map, nonceValue, weighed,
    Fin.sum_univ_def, sub_eq_add_neg]
  refine (add_comm _ _).trans <| congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun b _ => ?_)) ?_
  · refine (rd_map P hV e (m := ⟨16 - b.val, by omega⟩) _ (by simpa using two_dvd 16 b (by omega) 1) _).trans ?_
    rw [wire_plus, wire_const, rd, map_add, Kind.pr_up]
    refine congrArg₂ (· * ·) (cast_pow Short b).1 (congrArg (fun y : ZMod (2 ^ (16 - b.val + 1)) => (y.val : Short)) ?_)
    refine congrArg _ ((rd_times P hV e _ _).trans (congrArg _ ((rd_liftedBit P hV e _ _).trans ?_)))
    exact congrArg (lifted · _) (rd_drawn P e _)
  · refine (rd_map P hV e (m := ⟨16, by omega⟩) _ (Dvd.intro_left _ rfl) _).trans ?_
    rw [ZMod.natCast_zmod_val, rd_liftedBit P hV, neg_mul_eq_neg_mul]
    exact congrArg₂ (· * ·) (by push_cast; rfl) (congrArg (lifted · _) (rd_drawn P e _))
/-- `x` as an element of the ring of points. -/
theorem wire_nonceWire (a i) : P.wire (nonceWire a i ⟨16, by omega⟩) none h e = F.short.alg (nonceValue h.t e a i) :=
  eq_of_exact (words_exact F.short ⟨16, by omega⟩ rfl) (mem P hV e _) ⟨_, rfl⟩ ((rd_nonceWire P hV e a i).trans
    ((rd_alg F.short ⟨16, by omega⟩ _).trans (RingHom.congr_fun (Subsingleton.elim _ (RingHom.id _)) _)).symm)
/-- The lasting wires in a slot, read modulo `2^17`. -/
def keyAt (h : (F.setting C C').Hand) (s : F.Position) (i : Entry) : Short := rd F.short ⟨16, by omega⟩ (h.las (.short ⟨16, by omega⟩) (s, i))
/-- Coefficient `c` of the product of `x` with the conjugate of `s`. -/
def twisted (x s : Entry → Short) (c : Fin 256) : Short :=
  ∑ i : Entry, x i * ((if c ≤ i.modNat then 1 else -1) * s (finProdFinEquiv (i.divNat, i.modNat - c)))
theorem rd_coverForm (a c) : rd F.short ⟨16, by omega⟩ (P.form (coverForm a c) 1 none h e) =
    twisted (nonceValue h.t e a) (keyAt h (F.nonceSlot a)) c - tot h.t (·.1.r a c) := by
  rw [form_one, coverForm, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rd, map_add, map_list_sum,
    List.map_map, twisted, Fin.sum_univ_def, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun i _ => ?_)) ?_
  · refine (rd_mul F.short _ (mem P hV e (k := F.short.kind _) _) (mem P hV e (k := F.short.kind _) _)).trans (congrArg₂ (· * ·) (rd_nonceWire P hV e a i) ?_)
    refine (rd_times P hV e _ _).trans ?_
    exact congrArg₂ (· * ·) rfl (congrArg (rd F.short _) (wire_last P none h e (.short _) _))
  · exact (rd_times P hV e _ _).trans ((congrArg _ (rd_drawn P e _)).trans (neg_one_mul _))
omit hV in
theorem top_long : 40 < 40 + 1 := Nat.lt_succ_self 40
theorem rd_difference (a) : rd F.long ⟨40, top_long⟩ (P.form (differenceForm a) 1 none h e) =
    Circuits.difference (tot h.t fun y => (down (y.1.mask a) : ZMod (2 ^ 41))) (fun b => tot h.t (·.1.beta a b)) fun b => e (.root a b) := by
  rw [form_one, differenceForm, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons, List.map_map, rd, map_add, map_list_sum,
    List.map_map, Circuits.difference, weighed, sub_eq_add_neg, ← sum_neg_distrib, Fin.sum_univ_def]
  refine congrArg₂ (· + ·) (rd_drawn P e _) (congrArg _ (List.map_congr_left fun b _ => ?_))
  refine (rd_map P hV e (m := ⟨40 - b.val, by omega⟩) _ (by simpa using two_dvd 40 b (by omega) (-1)) _).trans ?_
  rw [rd_liftedBit P hV, neg_mul_eq_neg_mul]
  exact congrArg₂ (· * ·) (cast_pow (ZMod (2 ^ 41)) b).2 (congrArg (fun y : ZMod (2 ^ (40 - b.val + 1)) => (y.val : ZMod (2 ^ 41)))
    (congrArg (lifted · _) (rd_drawn P e _)))
theorem rd_differenceForm (a) : rd F.long ⟨40, by omega⟩ (P.form (differenceForm a) 1 none h e) =
    Circuits.difference (tot h.t fun y => (down (y.1.mask a) : ZMod (2 ^ 41))) (fun b => tot h.t (·.1.beta a b)) fun b => e (.root a b) :=
  (congrArg (fun l : 40 < 40 + 1 => rd F.long ⟨40, l⟩ (P.form (differenceForm a) 1 none h e) =
    Circuits.difference (tot h.t fun y => (down (y.1.mask a) : ZMod (2 ^ 41))) (fun b => tot h.t (·.1.beta a b)) fun b => e (.root a b))
    (proof_irrel _ top_long)).mpr (rd_difference P hV e a)
end Words

/-! ## True replies -/
section General
variable {G : Setting} [G.Chosen] {P : G.Program} {h : G.Hand} {x : G.H → G.Priv} {e : G.Replies} {y : G.Place}
theorem truth_kept {S φ} (hy : P.role y = .kept S φ) :
    P.truth h x e y = (G.kind _).pr (P.form φ 1 none h (P.before (P.round y) e)) - ∑ U, P.mask y (h.t U) := by
  rw [← pr_masked_kept P h hy, ← map_sub]; simp only [Program.truth, hy]
theorem truth_loose {S φ j} (hy : P.role y = .loose S φ j) :
    P.truth h x e y = (G.kind _).pr (P.form φ 1 none h (P.before (P.round y) e)) - ∑ U, P.mask y (h.t U) := by
  rw [← pr_masked_loose P h hy, ← map_sub]; simp only [Program.truth, hy]
theorem truth_opened {S φ how} (hy : P.role y = .opened S φ how) :
    P.truth h x e y = (G.kind _).pr (P.form φ 1 none h (P.before (P.round y) e)) := by
  have : P.masked y none h = 0 := masked_other P none h (by simp [Program.Masked, hy])
  simp only [Program.truth, hy, this, sub_zero]
theorem truth_input {j v} (hy : P.role y = .input j v) : P.truth h x e y =
    v (P.own j h (x j)) (P.pub (P.before (P.round y) e)) - ∑ U : G.Sets, if j ∈ U.1 then 0 else P.mask y (h.t U) := by
  rw [← pr_masked_input P h hy]; simp only [Program.truth, hy]
theorem summed_sum {S a ws c b} (hy : P.role y = .sum S a ws c b) :
    P.summed h e y = (G.kind _).pr (P.linear ws 1 none h (P.before (P.round y) e)) := by simp only [Program.summed, hy]
theorem privately_sum {S a ws c b} (hy : P.role y = .sum S a ws c b) (j v u) :
    P.privately j v e u y = a j v (P.pub (P.before (P.round y) e)) u := by simp only [Program.privately, hy]
end General

variable (h : (F.setting C C').Hand) (x : p.Party → F.Index → Vec 6 Fq) (e : F.Values)
theorem mine_own {β : Type} [AddCommMonoid β] (j v) (g : F.Sources → β) : mine ((o.program' L).own j h v) g = part h.t j (g ·.1) := by
  rw [mine, ← show _ = part h.t j (g ·.1) from sum_without j _]
  refine sum_congr rfl fun U _ => ?_
  change (if j ∈ U.1 then none else some (h.t U)).elim 0 _ = _
  split_ifs <;> rfl
/-- The replies that a place reads. -/
abbrev prior (o : F.Order) (L : F.Layout C C') (y : F.Spot) (e : F.Values) : F.Values := (o.program' L).before (o.round y) e
theorem truth_inputAt {c i} (hx : o.New c.1 (F.home c.2.1)) : (o.program' L).truth h x e (.input c i) =
    spell (larger (part h.t (o.dealer c) (·.1.xi c))) i - part h.t (o.dealer c) (·.2 (.input c i)) := by
  rw [truth_input (role_input hx), mine_own, sum_without]; rfl
theorem truth_make {a g y} (hx : o.New a (F.home g)) : (o.program' L).truth h x e (.make a g y) =
    (F.core.make.form y).value () (makeBits o h.t (prior o L (.make a g y) e) a g) - tot h.t (·.2 (.make a g y)) := by
  rw [truth_kept (role_make hx), round_uses (x := .make a g y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_makeWire _ h _ a g v]
  exact congrArg (· - _) (prE_up _)
theorem truth_carry (hc : ∀ c, h.car .bit c ∈ (F.kind .bit).W) {a i y} (hx : o.Has .attempts a) : (o.program' L).truth h x e (.carry a i y) =
    (F.core.carry.form y).value (reply a (prior o L (.carry a i y) e) i) (carryBits o h.t (prior o L (.carry a i y) e) h.car a i) -
      tot h.t (·.2 (.carry a i y)) := by
  rw [truth_kept (role_carry hx), round_uses (x := .carry a i y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_carryWire _ h _ hc a i v]
  exact congrArg (· - _) (prE_up _)
theorem truth_gate {a i y} (hx : o.Has .nonces a) : (o.program' L).truth h x e (.gate a i y) =
    (F.nonce.gates.form y).value () (gateBits h.t (prior o L (.gate a i y) e) a i) - tot h.t (·.2 (.gate a i y)) := by
  rw [truth_kept (role_gate hx), round_uses (x := .gate a i y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_gateWire _ h _ a i v]
  exact congrArg (· - _) (prE_up _)
theorem truth_toss {a y} (hx : o.Has .kits a) : (o.program' L).truth h x e (.toss a y) =
    (F.kit.toss.form y).value () (tossBits h.t (prior o L (.toss a y) e) a) - tot h.t (·.2 (.toss a y)) := by
  rw [truth_kept (role_toss hx), round_uses (x := .toss a y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_tossWire _ h _ a v]
  exact congrArg (· - _) (prE_up _)
theorem truth_add {a y} (hx : o.Has .kits a) : (o.program' L).truth h x e (.add a y) =
    (F.kit.add.form y).value (prior o L (.add a y) e (.difference a)) (addBits h.t (prior o L (.add a y) e) a) - tot h.t (·.2 (.add a y)) := by
  rw [truth_kept (role_add hx), round_uses (x := .add a y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_addWire _ h _ a v]
  exact congrArg (· - _) (prE_up _)
theorem truth_lifted {a i b} (hx : o.Has .nonces a) : (o.program' L).truth h x e (.lifted a i b) =
    (F.nonce.out b).value () (gateBits h.t (prior o L (.lifted a i b) e) a i) + parity (tot h.t (·.1.roots a i b)) := by
  have := quad_value (s := F.nonceSlot a) (o.program' L) h (prior o L (.lifted a i b) e) (F.nonce.out b) (fun _ => ()) (gateWire a i) _ (Quad.reads_all _)
    fun v _ => wire_gateWire _ h _ a i v
  rw [form_one] at this
  rw [truth_opened (role_lifted hx), round_uses (x := .lifted a i b) hx, form_one, List.map_cons, List.sum_cons, add_left_comm, this,
    wire_drawBit, add_comm, tot, tot, parity_sum]
  exact (map_add F.prE _ _).trans (congrArg₂ (· + ·) (prE_up _) (prE_up _))
variable {h} (hV : (o.program' L).Values h)
include hV
theorem truth_square {a i b} (hx : o.Has .nonces a) : (o.program' L).truth h x e (.square a i b) = square (tot h.t (·.1.roots a i b)) :=
  (truth_opened (role_square hx)).trans (rd_squared _ hV _ (m := ⟨16 - b.val, by omega⟩) _)
theorem truth_sign {a i} (hx : o.Has .nonces a) : (o.program' L).truth h x e (.sign a i) = square (tot h.t (·.1.sign a i)) :=
  (truth_opened (role_sign hx)).trans (rd_squared _ hV _ (m := ⟨16, by omega⟩) _)
theorem truth_root {a b} (hx : o.Has .kits a) : (o.program' L).truth h x e (.root a b) = square (tot h.t (·.1.beta a b)) :=
  (truth_opened (role_root hx)).trans (rd_squared _ hV _ (m := ⟨40 - b.val, by omega⟩) _)
theorem truth_cover {a c} (hx : o.Has .nonces a) : (o.program' L).truth h x e (.cover a c) =
    twisted (nonceValue h.t (prior o L (.cover a c) e) a) (keyAt h (F.nonceSlot a)) c - tot h.t (·.1.r a c) := by
  rw [truth_opened (role_cover hx), round_uses (x := .cover a c) hx]; exact rd_coverForm _ hV _ a c
theorem truth_difference {a} (hx : o.Has .kits a) : (o.program' L).truth h x e (.difference a) =
    Circuits.difference (tot h.t fun y => (down (y.1.mask a) : ZMod (2 ^ 41))) (fun b => tot h.t (·.1.beta a b)) fun b => e (.root a b) := by
  rw [truth_opened (role_difference hx), round_uses (x := .difference a) hx]
  exact (rd_difference _ hV _ a).trans (congrArg _ (funext fun b => before_uses (x := .root a b) hx Nat.one_lt_two e))
omit hV

/-! ## The terms, claims, ties and outputs -/
theorem summed_terms (h : (F.setting C C').Hand) {a} (hx : o.Has .attempts a) :
    (o.program' L).summed h e (.terms a) = fun i => -16⁻¹ * coreValue o h.t h.car a i := by
  refine (summed_sum (role_terms hx)).trans ((AddMonoidHom.id_apply _ _).trans ?_)
  rw [linear_one, List.map_map, ← Fin.sum_univ_def]
  funext i
  rw [Finset.sum_apply, sum_eq_single i (fun l _ hl => ?_) (by simp)]
  · rw [comp_apply, wire_map, wire_coreWire]; exact Pi.single_eq_same (M := fun _ => Fq) i _
  · rw [comp_apply, wire_map]; exact Pi.single_eq_of_ne (M := fun _ => Fq) hl.symm _
theorem privately_terms {a} (hx : o.Has .attempts a) (j y e u) : (o.program' L).privately j y e u (.terms a) = o.ownTerm a j y :=
  privately_sum (role_terms hx) j y u
theorem ownTerm_own (h : (F.setting C C').Hand) (a j v) : o.ownTerm a j ((o.program' L).own j h v) = v a + fun i =>
    ((∑ l with F.holder o.crew i l = j, number fun b => part h.t j (·.1.dither a l i b) : ℕ) : Fq) * 16⁻¹ := by
  simp only [ownTerm, mine_own]; rfl
theorem holds_iff (h : (F.setting C C').Hand) (c) : (o.program' L).Holds h e c ↔ (o.New c.1.1 (F.home c.1.2.1) →
    (F.core.upper c.2).value () (inputBit o h.t ((o.program' L).before ((o.program' L).depth + 1) e) c.1) = 0) := by
  have v := quad_value (s := F.groupSlot c.1.1 c.1.2.1) (o.program' L) h ((o.program' L).before ((o.program' L).depth + 1) e) (F.core.upper c.2) (fun _ => ()) (o.inputWire c.1) _
    (Quad.reads_all _) fun v _ => wire_inputWire _ h _ c.1 v
  have v' := (congrArg F.prE v).trans (prE_up _)
  refine ⟨fun H hx => v' ▸ H _ _ (if_pos hx), fun H j φ hc => ?_⟩
  by_cases hx : o.New c.1.1 (F.home c.1.2.1)
  · cases (if_pos hx).symm.trans hc; exact v'.trans (H hx)
  · cases (if_neg hx).symm.trans hc
theorem num_eq (h : (F.setting C C').Hand) (j c) : (o.program' L).num h e j c =
    ∑ i, gammaWeight i * (inputBit o h.t ((o.program' L).before 2 e) c (.inl i)).val := by
  have v (i) : (o.program' L).wire ((o.program' L).bit j c i) none h ((o.program' L).before ((o.program' L).tied + 1) e) =
      upE F (inputBit o h.t ((o.program' L).before 2 e) c (.inl i)) := wire_inputWire _ h _ c _
  simp only [Program.num, SeedEngine.number, v]
  refine sum_congr rfl fun i _ => congrArg (gammaWeight i * ·) ?_
  generalize inputBit o h.t _ c (.inl i) = b
  have : upE F 1 ≠ 0 := fun z => by simpa [z] using prE_up (F := F) 1
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl
  · simp
  · rw [decide_eq_true this]; rfl
theorem gap_eq (h : (F.setting C C').Hand) (c : F.Column) {u : Unit} : (o.program' L).gap h e ⟨u, c⟩ = if o.New c.1 (F.home c.2.1) then
    ((∑ i, gammaWeight i * (inputBit o h.t ((o.program' L).before 2 e) c (.inl i)).val : ℕ) : Fq) - part h.t (o.dealer c) (·.1.xi c) else 0 := by
  have s : ∑ j ∈ (o.program' L).dealers, ∑ l ∈ (o.program' L).numbers j, (if l = c then (1 : Fq) else 0) * (o.program' L).num h e j l =
      if o.New c.1 (F.home c.2.1) then ((o.program' L).num h e (o.dealer c) c : Fq) else 0 := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq']
    split_ifs with hx
    · exact (sum_eq_single (o.dealer c) (fun j _ hj => if_neg fun z => hj (mem_filter.1 z).2.2.symm)
        (fun z => (z (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩))).elim)).trans (if_pos (mem_filter.2 ⟨mem_univ _, hx, rfl⟩))
    · exact sum_eq_zero fun j _ => if_neg fun z => hx (mem_filter.1 z).2.1
  refine (congrArg (· - _) s).trans ?_
  change _ - (o.program' L).wire (if o.New c.1 (F.home c.2.1) then o.dealtWire c else total default []) none h _ = _
  split_ifs
  · rw [wire_dealtWire, num_eq]
  · rw [wire_total]; exact sub_self _
/-! ## Tags -/
theorem form_low (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (a v) : P.form (o.lowForm a v) 1 none h e =
    ∑ m, h.las .low (v, m) * ∑ i, F.sumLow m i * F.embQ (P.wire (o.coreWire a i) none h e) := by
  rw [form_one, lowForm, List.map_map, List.map_nil, List.sum_nil, add_zero, Fin.sum_univ_def]
  refine congrArg _ (List.map_congr_left fun m _ => congrArg₂ (· * ·) (wire_last P none h e .low (v, m)) ?_)
  rw [wire_total, List.map_map, Fin.sum_univ_def]
  exact congrArg _ (List.map_congr_left fun i _ => wire_map P none h e _ _)
theorem form_top (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (a v) : P.form (o.topForm a v) 1 none h e =
    ∑ s, ∑ m, h.las .high (s, v, m) * ∑ y : Place × Fin 4 with o.bitSlot a y.1 = s, F.sumTop m y * F.embE (P.wire (o.topWire a y.1 y.2) none h e) := by
  rw [form_one, topForm, List.map_map, List.map_nil, List.sum_nil, add_zero, ← Fintype.sum_prod_type', Finset.sum_map_toList]
  refine sum_congr rfl fun y _ => congrArg₂ (· * ·) (wire_last P none h e .high (y.1, v, y.2)) ?_
  rw [wire_total, List.map_map, Finset.sum_map_toList]
  exact sum_congr rfl fun i _ => wire_map P none h e _ _
theorem truth_tagLow (h : (F.setting C C').Hand) {a v} (hx : o.Tags a v) : (o.program' L).truth h x e (.tagLow a v) =
    ∑ m, h.las .low (v, m) * ∑ i, F.sumLow m i * F.embQ (coreValue o h.t h.car a i) - tot h.t (·.2 (.tagLow a v)) := by
  rw [truth_loose (role_tagLow hx), form_low, funext (wire_coreWire (o := o) (o.program' L) h _ a) |> congrArg fun g : Place → Fq =>
    ∑ m, h.las .low (v, m) * ∑ i, F.sumLow m i * F.embQ (g i)]
  rfl
theorem truth_tagTop (h : (F.setting C C').Hand) {a v} (hx : o.Tags a v) : (o.program' L).truth h x e (.tagTop a v) =
    ∑ s, ∑ m, h.las .high (s, v, m) * ∑ y : Place × Fin 4 with o.bitSlot a y.1 = s,
      F.sumTop m y * F.embE ((o.program' L).wire (o.topWire a y.1 y.2) none h (prior o L (.tagTop a v) e)) - tot h.t (·.2 (.tagTop a v)) := by
  rw [truth_loose (role_tagTop hx), form_top, round_uses (x := .tagTop a v) hx]; rfl
section Outputs
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand)
theorem wire_top (hc : ∀ c, h.car .bit c ∈ (F.kind .bit).W) (a i b) :
    P.wire (o.topWire a i b) none h e =
      upE F ((F.core.top b).value (reply a e i) (carryBits o h.t e h.car a i)) :=
  lin_value P h e _ _ _ _ (Lin.reads_all _) fun v _ => wire_carryWire P h e hc a i v
theorem wire_cell (a : F.Index) (c) : P.wire (lin (G := F.setting C C') (F.kitSlot a) (F.kit.cell c) (· (.difference a)) (addWire a)) none h e =
    upE F ((F.kit.cell c).value (e (.difference a)) (addBits h.t e a)) :=
  lin_value P h e _ _ _ _ (Lin.reads_all _) fun v _ => wire_addWire P h e a v
theorem wire_point (a i) : P.wire ((o.coreWire a i).add (const default _ fun e => 16 * p.moved (sumOfCells a e) i)) none h e =
    coreValue o h.t h.car a i + 16 * p.moved (sumOfCells a e) i := by rw [wire_plus, wire_coreWire, wire_const]; rfl
theorem wire_drawWide (g : F.Sources → Fp) : P.wire (draw default .wide g) none h e = tot h.t (g ·.1) := wire_draw_none P h e _
theorem wire_product (a c) : P.wire ((draw default .wide fun t => (up (t.r a c) : Fp)).add (const default _ fun e => (up (e (.cover a c)) : Fp))) none h e =
    tot h.t (fun y => (up (y.1.r a c) : Fp)) + up (e (.cover a c)) := by rw [wire_plus, wire_drawWide, wire_const]; rfl
end Outputs

end MoulinCores.Run.Wired
