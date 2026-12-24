import Refine.MoulinUnaided.Proof.Program.Defs
import Refine.MoulinUnaided.Proof.Program.Layout
/-! # What a later program keeps, and the calls on vectors and factors that change no program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable {R : Run} {p p' p'' : program.Program} {ws : program.Wires} {n c c' : ℕ} {X : ℕ → Val} {a : ℕ → ℕ}

theorem prefix_get {α : Type} [Inhabited α] {l l' : List α} (h : l <+: l') {i : ℕ} (hi : i < l.length) : l'[i]! = l[i]! := by
  obtain ⟨t, rfl⟩ := h
  rw [getElem!_pos (l ++ t) i (by simp; omega), getElem!_pos l i hi, List.getElem_append_left hi]
theorem fp_word {s : U64} {t : Fp} (h : Word s t) : fp s = t := by rw [fp, h, ZMod.natCast_zmod_val]
theorem word_lt {s : U64} {t : Fp} (h : Word s t) : s.val < Moulin.P := h ▸ t.val_lt
theorem word_fp {s : U64} (h : s.val < Moulin.P) : Word s (fp s) := (ZMod.val_cast_of_lt h).symm

theorem Later.refl (R p) : Later R p p := ⟨rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, List.prefix_rfl⟩
theorem Later.trans (h : Later R p p') (h' : Later R p' p'') : Later R p p'' := 
  ⟨h'.layout.trans h.layout, h'.holds.trans h.holds, h.wires.trans h'.wires,
    fun w hw => (h'.den w (hw.trans_le h.wires)).trans (h.den w hw), fun w hw r => h'.rdy w (hw.trans_le h.wires) (h.rdy w hw r),
    h.lists.trans h'.lists, h.greatest.trans h'.greatest, h.stored.trans h'.stored, h.count.trans h'.count, h.values.trans h'.values⟩
theorem Step.refl (h : Good R p) : Quiet R p p 0 := ⟨.refl R p, h, rfl, by simp, fun _ h => .inl h, le_rfl⟩
theorem Step.trans {new new' m m'} (h : Step R p p' c new m) (h' : Step R p' p'' c' new' m') :
    Step R p p'' (c + c') (new ++ new') (m ∪ m') := 
  ⟨h.toLater.trans h'.toLater, h'.good, h'.same.trans h.same, by rw [h'.opens, h.opens, List.append_assoc],
    fun s u => (h'.used s u).elim (fun u => (h.used s u).imp_right .inl) fun u => .inr (.inr u),
    by have := h.size; have := h'.size; omega⟩
theorem Step.weaken {new m m'} (h : Step R p p' c new m) (hc : c ≤ c') (hm : m ⊆ m') : Step R p p' c' new m' := 
  ⟨h.toLater, h.good, h.same, h.opens, fun s u => (h.used s u).imp_right fun u => hm u, by have := h.size; omega⟩
theorem Formed.opens_length (h : Formed R p) : (opens R p).length = p.count.val := by
  rw [h.count, opens, List.length_flatMap]; simp
theorem Step.count_eq {new m} (g : Good R p) (h : Step R p p' c new m) : p'.count.val = p.count.val + new.length := by
  rw [← h.good.opens_length, ← g.opens_length, h.opens, List.length_append]
theorem Later.wireAt (e : Later R p p') (h : Valid p ws) {i} (hi : i < ws.len.val) : wireAt p' ws i = wireAt p ws i := by
  unfold Prog.wireAt; split
  · rfl
  · rw [prefix_get e.lists (by have := (h.listed ‹_›).2.1; omega)]
theorem Later.valid (e : Later R p p') (h : Valid p ws) : Valid p' ws := by
  have w := e.wires
  refine ⟨fun i hi => by rw [e.wireAt h hi]; exact (h.below i hi).trans_le w, fun hl => ⟨(h.run hl).1, by have := (h.run hl).2; omega⟩,
    fun hl => ?_, h.one⟩
  obtain ⟨h1, h2, h3⟩ := h.listed hl
  refine ⟨h1.trans e.greatest.length_le, h2.trans e.lists.length_le, fun i hi => ?_⟩
  rw [e.wireAt h hi, prefix_get e.greatest (by omega)]; exact h3 i hi
theorem Later.unit (e : Later R p p') : unit p' = unit p := by
  unfold Prog.unit oneAt; rw [e.layout]
theorem Has.mono (h : Has R p ws n X) (e : Later R p p') : Has R p' ws n X := 
  ⟨e.valid h.valid, h.len, fun i hi => by
    rw [e.wireAt h.valid (h.len ▸ hi), e.den _ (h.valid.below i (h.len ▸ hi)), h.den i hi]⟩
theorem At.mono (h : At p ws n a) (e : Later R p p') : At p' ws n a := 
  ⟨e.valid h.valid, h.len, fun i hi => by rw [e.wireAt h.valid (h.len ▸ hi), h.wire i hi]⟩
theorem Rdys.mono (h : Rdys p ws) (v : Valid p ws) (e : Later R p p') : Rdys p' ws := fun i hi => by
  rw [e.wireAt v hi]; exact e.rdy _ (v.below i hi) (h i hi)
theorem Is.mono {w x} (h : Is R p w x) (e : Later R p p') : Is R p' w x := ⟨h.1.trans_le e.wires, (e.den _ h.1).trans h.2⟩
theorem Holds.mono {s x} (h : Holds p s n x) (e : Later R p p') : Holds p' s n x := 
  ⟨h.1.trans e.stored.length_le, fun i hi => by rw [prefix_get e.stored (by have := h.1; omega), h.2 i hi]⟩
theorem Has.congr {Y} (h : Has R p ws n X) (e : ∀ i < n, X i = Y i) : Has R p ws n Y := ⟨h.valid, h.len, fun i hi => (h.den i hi).trans (e i hi)⟩
theorem At.congr {b} (h : At p ws n a) (e : ∀ i < n, a i = b i) : At p ws n b := ⟨h.valid, h.len, fun i hi => (h.wire i hi).trans (e i hi)⟩
theorem after_below {w : ℕ} : ∀ (l : List program.Node) (d : ℕ → Val), (∀ n ∈ l, w < n.out.val) →
    l.foldl (fun d n w => if n.out.val ≤ w ∧ w < n.out.val + n.len.val
      then output R p d n (w - n.out.val) + supplied p d n (w - n.out.val) else d w) d w = d w
  | [], _, _ => rfl
  | n :: l, d, h => by
    rw [List.foldl_cons, after_below l _ fun m hm => h m (.tail _ hm), if_neg]
    have := h n (.head _); omega
theorem Formed.out_gt (h : Formed R p) {n} (hn : n ∈ p.nodes.val) : oneAt p < n.out.val := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
  have := h.outs k hk; rw [getElem!_pos _ k hk] at this; omega
/-- Base wires denote themselves and never wait. -/
theorem Formed.den_base (h : Formed R p) {w} (hw : w ≤ oneAt p) : den R p w = cell w ∧ Rdy p w ∧ w < p.wires.val := by
  refine ⟨after_below _ _ fun n hn => hw.trans_lt (h.out_gt hn), fun k hk => ?_, by have := h.wires; omega⟩
  have hl := (h.waiting.2 k hk).1
  have := h.out_gt (n := p.nodes.val[k.val]!) (by rw [getElem!_pos p.nodes.val _ hl]; exact List.getElem_mem hl)
  dsimp only; omega
theorem At.has (h : At p ws n a) (e : ∀ i < n, den R p (a i) = X i) : Has R p ws n X := ⟨h.valid, h.len, fun i hi => by rw [h.wire i hi, e i hi]⟩
theorem At.base (g : Formed R p) (h : At p ws n a) (ha : ∀ i < n, a i ≤ oneAt p) :
    Has R p ws n (fun i => cell (a i)) ∧ Rdys p ws := 
  ⟨h.has fun i hi => (g.den_base (ha i hi)).1, fun i hi => by
    rw [h.wire i (h.len ▸ hi)]; exact (g.den_base (ha i (h.len ▸ hi))).2.1⟩
theorem Valid.at (h : Valid p ws) : At p ws ws.len.val (wireAt p ws) := ⟨h, rfl, fun _ _ => rfl⟩
theorem rdy_of_none (h : p.waiting.val = []) (w) : Rdy p w := fun k hk => by simp [h] at hk
theorem list_sum_apply {α : Type} (f : α → Val) (l : List α) (σ) : (l.map f).sum σ = (l.map (f · σ)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Pi.add_apply, ih]
/-- Each wire is 0 on zero shares. -/
theorem den_zero (w) : den R p w 0 = 0 := by
  suffices H : ∀ (l : List program.Node) (d : ℕ → Val), (∀ w, d w 0 = 0) → ∀ w, l.foldl (fun d n w =>
      if n.out.val ≤ w ∧ w < n.out.val + n.len.val
      then output R p d n (w - n.out.val) + supplied p d n (w - n.out.val) else d w) d w 0 = 0 from
    H _ _ (fun _ => rfl) w
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons n l ih =>
    refine fun d h => ih _ fun w => ?_
    dsimp only; split
    · rw [Pi.add_apply, supplied, list_sum_apply, List.sum_eq_zero fun x hx => ?_, add_zero]
      · unfold output; cases n.kind <;> simp [Finset.sum_apply, h]
      · obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
        split <;> simp [Finset.sum_apply, h]
    · exact h w

theorem cast32 {x : Usize} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem castSize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
theorem Formed.wires_lt (g : Formed R p) : p.wires.val < 2 ^ 31 := by have := g.small.2.2; unfold size at this; omega
theorem Formed.lists_lt (g : Formed R p) : p.lists.val.length < 2 ^ 31 := by have := g.small.2.2; unfold size at this; omega

variable [Ext]
theorem len_spec (ws : program.Wires) : program.Wires.impl.len ws ⦃ r => r.val = ws.len.val ⦄ := by
  unfold program.Wires.impl.len; exact spec.ret (castSize _)
theorem none_at (p : program.Program) : At p program.Wires.NONE 0 a := by
  unfold program.Wires.NONE
  exact ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨by simp, by simp⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem slot_spec {w : Usize} (h : w.val < 2 ^ 32) : program.Wire.slot w ⦃ r => r.val = w.val ⦄ := by
  unfold program.Wire.slot; simp only [Std.lift, bind_tc_ok]; exact spec.ret (cast32 h)
theorem run_spec (g : Formed R p) {w : U32} {len : Usize} (h : w.val + len.val ≤ p.wires.val) :
    program.Wires.run w len ⦃ r => At p r len.val fun i => w.val + i ⦄ := by
  have := g.wires_lt
  have e := cast32 (x := len) (by omega)
  unfold program.Wires.run; simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨fun i hi => ?_, fun _ => ⟨by simp, ?_⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩, e, fun i _ => by simp [wireAt]⟩
  · simp only [wireAt, e] at hi ⊢; simp; omega
  · simp only [e]; simp; omega
theorem repeat_spec (g : Formed R p) {w : U32} {len : Usize} (h : w.val < p.wires.val) (hl : len.val < 2 ^ 31) :
    program.Wires.repeat w len ⦃ r => At p r len.val fun _ => w.val ⦄ := by
  have e := cast32 (x := len) (by omega)
  unfold program.Wires.repeat; simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨fun i hi => ?_, fun _ => ⟨by simp, ?_⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩, e, fun i _ => by simp [wireAt]⟩
  · simpa [wireAt] using h
  · simp; omega
theorem slice_spec (g : Formed R p) (h : Valid p ws) {s e : Usize} (hs : s.val ≤ e.val) (he : e.val ≤ ws.len.val) :
    ws.slice s e ⦃ r => At p r (e.val - s.val) (fun i => wireAt p ws (s.val + i)) ∧ r.listed = ws.listed ∧ r.step = ws.step ⦄ := by
  have hw := g.wires_lt; have hl := g.lists_lt
  have b32 : ws.len.val < 2 ^ 32 := by scalar_tac
  have e1 := cast32 (x := s) (by omega)
  unfold program.Wires.slice program.Wires.impl.len
  have m1 : s ≤ e := hs
  have m2 : e ≤ UScalar.cast .Usize ws.len := by show e.val ≤ _; rw [castSize]; exact he
  simp only [massert, m1, m2, if_true, bind_tc_ok, Std.lift]
  by_cases l : ws.listed.val = 0
  · have l' : ws.listed = 0#u32 := UScalar.eq_of_val_eq l
    obtain ⟨r1, r2⟩ := h.run l
    have b1 : ws.step.val * s.val ≤ ws.step.val * e.val := Nat.mul_le_mul_left _ hs
    have b2 : ws.step.val * e.val ≤ ws.step.val * ws.len.val := Nat.mul_le_mul_left _ he
    simp only [l', bne_self_eq_false, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (U32.mul_spec ?_) fun a ha => ?_
    · rw [e1]; scalar_tac
    rw [e1] at ha
    refine spec_bind (U32.add_spec ?_) fun b hb => ?_
    · scalar_tac
    refine spec_bind (Usize.sub_spec hs) fun d hd => ?_
    have e2 : (UScalar.cast .U32 d).val = e.val - s.val := by rw [cast32 (by omega), hd.1]
    have key (i : ℕ) : wireAt p ⟨b, UScalar.cast .U32 d, ws.step, 0#u32⟩ i = wireAt p ws (s.val + i) := by
      simp only [wireAt, l, if_true, hb, ha, Nat.mul_add]; simp; omega
    refine spec.ret ⟨⟨⟨fun i hi => ?_, fun _ => ⟨r1, ?_⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩, e2, fun i _ => key i⟩, rfl, rfl⟩
    · rw [key]; exact h.below _ (by simp only [e2] at hi; omega)
    · simp only [e2, hb, ha, Nat.mul_sub]; omega
  · have l' : (ws.listed != 0#u32) = true := by simpa using fun h => l (by simp [h])
    obtain ⟨r1, r2, r3⟩ := h.listed l
    simp only [l', if_true, bind_tc_ok]
    refine spec_bind (U32.mul_spec ?_) fun a ha => ?_
    · rw [e1]; scalar_tac
    rw [e1] at ha
    refine spec_bind (U32.add_spec ?_) fun b hb => ?_
    · scalar_tac
    refine spec_bind (Usize.sub_spec hs) fun d hd => ?_
    have e2 : (UScalar.cast .U32 d).val = e.val - s.val := by rw [cast32 (by omega), hd.1]
    have e3 : b.val = ws.at.val + s.val := by simpa [ha] using hb
    have key (i : ℕ) : wireAt p ⟨b, UScalar.cast .U32 d, ws.step, ws.listed⟩ i = wireAt p ws (s.val + i) := by
      simp only [wireAt, l, if_false, e3, Nat.add_assoc]
    refine spec.ret ⟨⟨⟨fun i hi => ?_, fun h => absurd h l, fun _ => ⟨r1, ?_, fun i hi => ?_⟩, h.one⟩, e2, fun i _ => key i⟩, rfl, rfl⟩
    · rw [key]; exact h.below _ (by simp only [e2] at hi; omega)
    · simp only [e2, e3]; omega
    · rw [key]; exact r3 _ (by simp only [e2] at hi; omega)
theorem every_other_spec (g : Formed R p) (h : Valid p ws) (hl : ws.listed.val = 0) (hs : ws.step.val ≤ 1) :
    ws.every_other ⦃ r => At p r ((ws.len.val + 1) / 2) fun i => wireAt p ws (2 * i) ⦄ := by
  have hw := g.wires_lt
  have l' : ws.listed = 0#u32 := UScalar.eq_of_val_eq hl
  obtain ⟨r1, r2⟩ := h.run hl
  have half : core.num.U32.div_ceil ws.len 2#u32 ⦃ r => r.val = (ws.len.val + 1) / 2 ⦄ := by
    exact spec_mono (Rust.roundUp_spec _ _ (by simp)) fun r hr => by scalar_tac
  unfold program.Wires.every_other
  simp only [massert, l', if_true, bind_tc_ok]
  refine spec_bind half fun a ha => ?_
  refine spec_bind (U32.mul_spec ?_) fun b hb => ?_
  · scalar_tac
  have hb : b.val = 2 * ws.step.val := by simpa using hb
  have key (i : ℕ) : wireAt p ⟨ws.at, a, b, 0#u32⟩ i = wireAt p ws (2 * i) := by
    simp only [wireAt, hl, if_true, hb]; simp; ring
  refine spec.ret ⟨⟨fun i hi => ?_, fun _ => ⟨by simp only [hb]; omega, ?_⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩, ha,
    fun i _ => key i⟩
  · rw [key]; exact h.below _ (by simp only [ha] at hi; omega)
  · simp only [ha, hb]
    rcases Nat.eq_zero_or_pos ws.len.val with z | z
    · simp only [z] at r2 ⊢; omega
    · have := h.below (ws.len.val - 1) (by omega)
      simp only [wireAt, hl, if_true] at this
      obtain s | s : ws.step.val = 0 ∨ ws.step.val = 1 := by omega
      all_goals simp only [s] at this r2 ⊢; omega
theorem wire_spec (g : Formed R p) {b} (h : Under p b ws) (hb : b ≤ p.wires.val) {i : Usize} (hi : i.val < ws.len.val) :
    ws.wire p.lists.deref i ⦃ r => r.val = wireAt p ws i.val ⦄ := by
  have hw := g.wires_lt; have hl := g.lists_lt
  have b32 : ws.len.val < 2 ^ 32 := by scalar_tac
  have e1 := cast32 (x := i) (by omega)
  unfold program.Wires.wire
  split
  · rename_i l'
    have l : ws.listed.val = 0 := by simp [l']
    obtain ⟨r1, r2⟩ := h.run l
    have b1 : ws.step.val * i.val ≤ ws.step.val * ws.len.val := Nat.mul_le_mul_left _ hi.le
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (U32.mul_spec ?_) fun a ha => ?_
    · rw [e1]; scalar_tac
    rw [e1] at ha
    refine spec_bind (U32.add_spec ?_) fun b hb => spec.ret ?_
    · scalar_tac
    rw [castSize, hb, ha, wireAt, if_pos l]
  · rename_i l'
    have l : ws.listed.val ≠ 0 := fun h => l' (UScalar.eq_of_val_eq h)
    obtain ⟨r1, r2, r3⟩ := h.listed l
    have e2 := castSize ws.at
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (Usize.add_spec ?_) fun a ha => ?_
    · scalar_tac
    rw [e2] at ha
    refine spec_bind (Slice.index_usize_spec _ _ ?_) fun w hw => spec.ret ?_
    · simp; omega
    rw [castSize, hw, wireAt, if_neg l, ← ha, getElem!_pos p.lists.val _ (by omega)]; simp
theorem at_spec (g : Formed R p) (h : Valid p ws) {i : Usize} (hi : i.val < ws.len.val) :
    p.at ws i ⦃ r => r.val = wireAt p ws i.val ∧ r.val < p.wires.val ⦄ := by
  have hw := g.wires_lt
  unfold program.Program.at program.Wires.impl.len
  have m : i < UScalar.cast .Usize ws.len := by show i.val < _; rw [castSize]; exact hi
  simp only [massert, m, if_true, bind_tc_ok]
  refine spec_bind (wire_spec g h le_rfl hi) fun w e => ?_
  have := h.below _ hi
  exact spec_mono (slot_spec (by omega)) fun r hr => by omega
theorem one_spec (g : Formed R p) : p.one ⦃ r => r.val = oneAt p ⦄ := by
  unfold program.Program.one
  have s := g.small
  refine spec_bind (products_spec ⟨s.1, s.2.1⟩) fun r hr => ?_
  exact spec_mono (slot_spec (by omega)) fun _ h => h.trans hr.2
theorem ones_spec (g : Formed R p) {len : Usize} (hl : len.val < 2 ^ 31) :
    p.ones len ⦃ r => Has R p r len.val (fun _ => unit p) ∧ Rdys p r ⦄ := by
  unfold program.Program.ones
  refine spec_bind (one_spec g) fun w e => ?_
  refine spec_mono (repeat_spec g (e ▸ (g.den_base le_rfl).2.2) hl) fun r hr => ?_
  have := hr.base g fun _ _ => e.le
  exact ⟨this.1.congr fun _ _ => by rw [e]; rfl, this.2⟩
theorem half_spec : program.HALF ⦃ r => Word r (2⁻¹ : Fp) ⦄ := by
  have hP : moulin_core.field.P ⦃ r => r.val = 16476570255361 ⦄ := by
    unfold moulin_core.field.P moulin_core.field.Q
    step*
  unfold program.HALF
  refine spec_bind hP fun i hi => ?_
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  have e : d.val = 8238285127681 := by
    have : a.val = 16476570255361 := by rw [ha, UScalar.hcast_val_eq, hi]; rfl
    rw [hd, hb, this]; rfl
  refine spec_mono (fp_from_i64 _) fun r hr => ?_
  rw [e] at hr
  have : ((8238285127681 : ℤ) : Fp) = 2⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    show ((8238285127681 : ℤ) : ZMod 16476570255361) * 2 = 1
    decide +kernel
  exact this ▸ hr

/-- In len lanes the factor f gives x, and reads opened values below n alone. -/
def Scales (R : Run) (p : program.Program) (f : program.Factor) (n len : ℕ) (x : ℕ → Fp) : Prop :=
  FactorOk p n len f ∧ ∀ i < len, lane R p f i = x i
theorem Scales.mono {f m m' len x} (h : Scales R p f m len x) (e : Later R p p') (hm : m ≤ m') : Scales R p' f m' len x := by
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
  have ok (s : program.Source) (hs : SourceOk p m len s) : SourceOk p' m' len s ∧ ∀ i < len, source R p' s i = source R p s i := by
    cases s with
    | Nothing _ _ => exact ⟨trivial, fun _ _ => rfl⟩
    | Opened a b => exact ⟨fun h => (hs h).trans_le hm, fun _ _ => rfl⟩
    | Stored a _ =>
      have hs : a.val + len ≤ p.stored.val.length := hs
      exact ⟨hs.trans e.stored.length_le, fun i hi => congrArg fp (prefix_get e.stored (by omega))⟩
  exact ⟨⟨h0, (ok _ h1).1, (ok _ h2).1⟩, fun i hi => by rw [lane, (ok _ h1).2 i hi, (ok _ h2).2 i hi]; exact h3 i hi⟩
/-- Lane i reads the opened value first + step i, which lies below n in len lanes. -/
def Reach (o : program.Opened) (n len : ℕ) : Prop :=
  o.first.val < 2 ^ 32 ∧ o.step.val < 2 ^ 32 ∧ (0 < len → o.first.val + o.step.val * (len - 1) < n)
variable {s : U64} {t : Fp} {m len : ℕ} {o o' : program.Opened} {k : U32} {x : ℕ → Fp}
theorem factor_number (R p m len) (hs : Word s t) : program.Factor.number s ⦃ f => Scales R p f m len fun _ => t ⦄ := by
  unfold program.Factor.number
  exact spec.ret ⟨⟨word_lt hs, trivial, trivial⟩, fun _ _ => by simp [lane, source, fp_word hs]⟩
theorem factor_one (R p m len) : program.Factor.ONE ⦃ f => Scales R p f m len (fun _ => 1) ∧ f = ⟨1#u64, .Nothing 0#u32 0#u32, .Nothing 0#u32 0#u32⟩ ⦄ := by
  have e : moulin_core.field.Fp.ONE = 1#u64 := UScalar.eq_of_val_eq (fp_one.trans (ZMod.val_one _))
  unfold program.Factor.ONE program.Factor.number
  exact spec.ret ⟨⟨⟨word_lt fp_one, trivial, trivial⟩, fun _ _ => by simp [lane, source, fp_word fp_one]⟩, by rw [e]⟩
theorem factor_opened (R p) (hs : Word s t) (ho : Reach o m len) :
    program.Factor.opened s o ⦃ f => Scales R p f m len fun i => t * R.vals (o.first.val + o.step.val * i) ⦄ := by
  unfold program.Factor.opened; simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨word_lt hs, ?_, trivial⟩, fun _ _ => ?_⟩
  · simpa only [SourceOk, cast32 ho.1, cast32 ho.2.1] using ho.2.2
  · simp only [lane, source, fp_word hs, cast32 ho.1, cast32 ho.2.1, mul_one]
theorem factor_both (R p) (ho : Reach o m len) (ho' : Reach o' m len) :
    program.Factor.both_opened o o' ⦃ f => Scales R p f m len fun i =>
      R.vals (o.first.val + o.step.val * i) * R.vals (o'.first.val + o'.step.val * i) ⦄ := by
  unfold program.Factor.both_opened; simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨word_lt fp_one, ?_, ?_⟩, fun _ _ => ?_⟩
  · simpa only [SourceOk, cast32 ho.1, cast32 ho.2.1] using ho.2.2
  · simpa only [SourceOk, cast32 ho'.1, cast32 ho'.2.1] using ho'.2.2
  · simp only [lane, source, fp_word fp_one, cast32 ho.1, cast32 ho.2.1, cast32 ho'.1, cast32 ho'.2.1, one_mul]
theorem factor_stored (R m) (hs : Word s t) (hk : Holds p k len x) :
    program.Factor.stored s k ⦃ f => Scales R p f m len fun i => t * x i ⦄ := by
  unfold program.Factor.stored
  exact spec.ret ⟨⟨word_lt hs, hk.1, trivial⟩, fun i hi => by simp only [lane, source, fp_word hs, hk.2 i hi, mul_one]⟩
theorem factor_opened_stored (R) (ho : Reach o m len) (hk : Holds p k len x) :
    program.Factor.opened_and_stored o k ⦃ f => Scales R p f m len fun i => R.vals (o.first.val + o.step.val * i) * x i ⦄ := by
  unfold program.Factor.opened_and_stored; simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨word_lt fp_one, ?_, hk.1⟩, fun i hi => ?_⟩
  · simpa only [SourceOk, cast32 ho.1, cast32 ho.2.1] using ho.2.2
  · simp only [lane, source, fp_word fp_one, cast32 ho.1, cast32 ho.2.1, hk.2 i hi, one_mul]
end Refine.MoulinUnaided.Prog
