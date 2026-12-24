import NistP.Edge.Sym.MemSound
/-!
# Calls by summary, and rules
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {Γ : Ctx} {s t : S} {E : Env} {P : Program} {X : Outside} {v : Array Val} {m : Mem}

/-- The values of the arguments. -/
def Args (Γ : Ctx) (σ : Nat → W) (s : S) (args : List V) (xs : List Val) : Prop :=
  xs.length = args.length ∧ ∀ x ∈ args.zip xs, x.1.Is Γ σ s x.2

theorem Args.mono {args xs} (h : Args Γ σ s args xs) (l : Le F s t) : Args Γ σ t args xs :=
  ⟨h.1, fun x hx => (h.2 x hx).mono l⟩
theorem Args.nil {xs} (h : Args Γ σ s [] xs) : xs = [] := List.eq_nil_of_length_eq_zero h.1
theorem Args.cons {a args xs} (h : Args Γ σ s (a :: args) xs) : ∃ x r, xs = x :: r ∧ a.Is Γ σ s x ∧ Args Γ σ s args r := by
  cases xs with
  | nil => cases h.1
  | cons x r => exact ⟨x, r, rfl, h.2 (a, x) (by simp), by simpa using h.1, fun y hy => h.2 y (by simp [hy])⟩
theorem Args.getD {args xs} (h : Args Γ σ s args xs) (i : Nat) : (args.getD i .unset).Is Γ σ s (xs.getD i .unset) := by
  induction args generalizing xs i with
  | nil => trivial
  | cons a r ih =>
    obtain ⟨x, l, rfl, h1, h2⟩ := h.cons
    cases i with
    | zero => exact h1
    | succ i => exact ih h2 i

/-- A range of whole elements may be read. -/
theorem ok_of_spans (h : Rel Γ σ s v m) {r o lo hi off ex n p} (pl : Γ.Placed m r o) (a : Γ.At r lo hi off ex p)
    (sp : spans o lo hi off n = true) : m.ok p n o.ew = true :=
  let ⟨s1, _, s3, s4, s5⟩ := spans_iff sp
  a.ok pl h.frame s3 s4 s5 (.inr ⟨rfl, s1⟩)

theorem fitArgs_good (O : E.Ok P X F) (G : Γ.Ok E P) (objs : List Shape) (ps : List Param) (args : List V) :
    Good F σ (fitArgs E s objs ps args) fun ins => ∀ v m xs, Rel Γ σ s v m → Args Γ σ s args xs →
      Ins m objs ps xs (ins.map (den σ)) := by
  induction ps generalizing args with
  | nil =>
    cases args with
    | nil => exact .pure' fun _ _ _ _ a => by rw [a.nil]; rfl
    | cons => exact .fail'
  | cons p ps ih =>
    cases args with
    | nil => cases p <;> exact .fail'
    | cons a args =>
      cases p with
      | word =>
        refine (num_good a).bind' fun c => (ih args).bind' fun l => .pure' fun h1 h2 v m xs h k => ?_
        obtain ⟨x, r, rfl, k1, k2⟩ := k.cons
        obtain ⟨n, rfl, hn⟩ := h2 _ _ _ k1
        exact ⟨_, _, rfl, by rw [hn.1], h1 v m r h k2⟩
      | num n =>
        cases a <;> try exact .fail'
        refine .check' fun c => (ih args).mono fun l h1 v m xs h k => ?_
        obtain ⟨x, r, rfl, k1, k2⟩ := k.cons
        exact ⟨(Nat.eq_of_beq_eq_true c) ▸ k1, h1 v m r h k2⟩
      | arr i reads writes =>
        cases a <;> try exact .fail'
        rename_i r lo hi off ex
        refine .some?' fun h eh => .some?' fun o eo => .check' fun c => .some?' fun l el => (ih args).bind' fun l' =>
          .pure' fun h1 v m xs R k => ?_
        obtain ⟨x, rest, rfl, k1, k2⟩ := k.cons
        obtain ⟨p, rfl, a⟩ := k1.2 (objOf_live eo)
        obtain ⟨pl, ce⟩ := objOf_rel O G R eo
        simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at c
        obtain ⟨⟨⟨sp, ew⟩, c3⟩, c4⟩ := c
        refine ⟨h, p, l.map (den σ ·.v), _, eh, rfl, ew ▸ ok_of_spans R pl a sp, fun ho => ?_, fun hw => ?_, ?_, ?_,
          by simp, h1 v m rest R k2⟩
        · have := pl.2.2.2.2.1
          rw [a.1, this, c3.resolve_left (by simp [ho])]; rfl
        · exact c4.resolve_left (by simp [hw])
        · cases reads
          · cases el; rfl
          · simpa using (cellsAt_some (show cellsAt o (off / o.ew) 1 (width h) = _ from el)).1
        · intro j w hw
          cases reads
          · cases el; cases hw
          obtain ⟨c, hc, rfl⟩ := by simpa only [List.getElem?_map, Option.map_eq_some_iff] using hw
          obtain ⟨-, n, hn, has⟩ := ce _ _ ((cellsAt_some (show cellsAt o (off / o.ew) 1 (width h) = _ from el)).2 j c hc)
          rw [a.1, a.2.1, ← ew, ← hn.1]
          rwa [Nat.mul_add, mul_div_of (spans_iff sp).1, Nat.one_mul, ← Nat.add_assoc] at has

theorem fitArgs_le {objs} : ∀ {ps args b r b'}, fitArgs E s objs ps args b = some (r, b') → b.le b' := by
  suffices ∀ ps args, Good ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => 0) (fitArgs E s objs ps args) fun _ => True from
    fun {_ _ _ _ _} e => (this _ _ _ _ _ e).1
  intro ps
  induction ps with
  | nil => intro args; cases args; exact .pure' trivial; exact .fail'
  | cons p ps ih =>
    intro args
    cases args with
    | nil => cases p <;> exact .fail'
    | cons a args =>
      cases p with
      | word => exact (num_good a).bind' fun c => (ih args).bind' fun l => .pure' fun _ _ => trivial
      | num n =>
        cases a <;> try exact .fail'
        exact .check' fun _ => ih args
      | arr i reads writes =>
        cases a <;> try exact .fail'
        exact .some?' fun _ _ => .some?' fun _ _ => .check' fun _ => .some?' fun _ _ => (ih args).bind' fun _ => .pure' fun _ => trivial

theorem callFault_some {g ins u} (e : callFault g ins s = some (u, t)) :
    ∃ b f, t = { s with b, fault := f } ∧ Le F s t ∧ ∀ σ, Fine F σ t → ∀ i, g = some i → (F.fn i (ins.map (den σ))).headD 0 = 0 := by
  cases g with
  | none => obtain ⟨-, rfl⟩ := pure_some e; exact ⟨_, _, rfl, Le.refl _, fun _ _ _ h => nomatch h⟩
  | some g =>
    obtain ⟨y, s1, e1, e2⟩ := bind_some e
    obtain ⟨b1, e3, rfl⟩ := lift_some e1
    obtain ⟨b, f, rfl, l, z⟩ := addFault_some (F := F) e2
    have k := fun σ => app_good (F := F) (σ := σ) g ins 1 _ _ _ e3
    refine ⟨b, f, rfl, (Le.withB (k fun _ => 0).1).trans l, fun σ c i hi => ?_⟩
    cases hi
    obtain ⟨h1, h2⟩ := (k σ).2 (l.fine σ c).1
    have := z σ c
    match y, h1 with
    | [a], _ =>
      have h := h2 0 Nat.one_pos
      simp only [List.getD_cons_zero, List.headD_cons] at h this
      rw [this] at h
      revert h; cases F.fn g (ins.map (den σ)) <;> intro h
      · rfl
      · exact h.symm

theorem pairOk_sound (O : E.Ok P X F) (G : Γ.Ok E P) (R : Rel Γ σ s v m) {u : Sum} {p a q b x y} (e : pairOk E s u p a q b = true)
    (ha : a.Is Γ σ s x) (hb : b.Is Γ σ s y) : PairOk u (p, x) (q, y) := by
  intro i r w j r' w' p1 q1 h h' e1 e2 eh eh'
  cases e1; cases e2
  simp only [pairOk] at e
  split at e
  case h_2 => cases e
  rename_i ra _ _ o _ rb _ _ o' _
  rw [eh, eh'] at e
  split at e
  case h_2 => cases e
  rename_i _ _ oa ob e3 e4 ea eb
  cases e3; cases e4
  obtain ⟨_, e5, a⟩ := ha.2 (objOf_live ea)
  obtain ⟨_, e6, b⟩ := hb.2 (objOf_live eb)
  cases e5; cases e6
  constructor
  · rintro rfl
    simp only [Nat.beq_refl, cond_true, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨a.1.trans b.1.symm, a.2.1.trans b.2.1.symm⟩
  · intro n o1 o2
    rw [show Nat.beq i j = false from Bool.eq_false_iff.2 fun c => n (Nat.eq_of_beq_eq_true c), cond_false] at e
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at e
    rcases e with (e | e) | e
    · rcases o1 with o1 | o1 <;> simp_all
    · rcases o2 with o2 | o2 <;> simp_all
    · have := sepRanges_sound O G R ea eb e.1.1 e.1.2 e.2
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, a.1, a.2.1, b.1, b.2.1]
      omega

theorem mem_zip_args {ps : List Param} {args xs} (A : Args Γ σ s args xs) {y} (h : y ∈ ps.zip xs) :
    ∃ a, (y.1, a) ∈ ps.zip args ∧ a.Is Γ σ s y.2 := by
  induction ps generalizing args xs with
  | nil => cases h
  | cons p ps ih =>
    cases args with
    | nil => rw [A.nil] at h; cases h
    | cons a args =>
      obtain ⟨x, r, rfl, k1, k2⟩ := A.cons
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, by simp, k1⟩
      · obtain ⟨b, h1, h2⟩ := ih k2 h
        exact ⟨b, by simp [h1], h2⟩

theorem pairsOk_sound (O : E.Ok P X F) (G : Γ.Ok E P) (R : Rel Γ σ s v m) {u : Sum} {ps : List Param} {args xs}
    (e : pairsOk E s u (ps.zip args) = true) (A : Args Γ σ s args xs) : (ps.zip xs).Pairwise (PairOk u) := by
  induction ps generalizing args xs with
  | nil => simp
  | cons p ps ih =>
    cases args with
    | nil => rw [A.nil]; simp
    | cons a args =>
      obtain ⟨x, r, rfl, k1, k2⟩ := A.cons
      simp only [List.zip_cons_cons, pairsOk, Bool.and_eq_true, List.all_eq_true] at e
      refine List.Pairwise.cons (fun y hy => ?_) (ih e.2 k2)
      obtain ⟨b, h1, h2⟩ := mem_zip_args k2 hy
      exact pairOk_sound O G R (e.1 _ h1) k1 h2

/-- The bytes that the parameters write. -/
def Wr (objs : List Shape) (ps : List Param) (args : List Val) (b o : Nat) : Prop :=
  ∃ i r p h, (Param.arr i r true, Val.ptr p) ∈ ps.zip args ∧ objs[i]? = some h ∧ b = p.blk ∧ p.off ≤ o ∧ o < p.off + h.len

theorem Wr.tail {objs p ps x xs b o} (h : Wr objs (p :: ps) (x :: xs) b o) (n : ∀ i r, p ≠ .arr i r true) : Wr objs ps xs b o := by
  obtain ⟨i, r, q, h, h1, h2⟩ := h
  rcases List.mem_cons.1 h1 with h1 | h1
  · cases h1; exact (n _ _ rfl).elim
  · exact ⟨i, r, q, h, h1, h2⟩

theorem backs_le {objs ps args y} : ∀ {s t u}, backs E objs ps args y s = some (u, t) → Le F s t := by
  fun_induction backs E objs ps args y <;> intro s t u e
  · rename_i ih
    replace e := bind_some e
    obtain ⟨_, _, e1, e⟩ := e
    obtain ⟨rfl, rfl⟩ := peek_some e1
    replace e := bind_some e
    obtain ⟨o, _, e2, e⟩ := e
    obtain ⟨eo, rfl⟩ := some?_some e2
    replace e := bind_some e
    obtain ⟨_, _, e3, e⟩ := e
    obtain ⟨-, rfl⟩ := check_some e3
    replace e := bind_some e
    obtain ⟨_, _, e4, e⟩ := e
    rw [wrote_eq] at e4; cases e4
    exact (after_le (w := (_, o, _)) eo).trans (ih e)
  · exact (fail_some e).elim
  · rename_i ih; exact ih e
  · obtain ⟨-, rfl⟩ := pure_some e; exact Le.refl _

theorem cell_graft (m m' : Mem) (p : Ptr) (n al : Nat) (h : m.ok p n al = true) (b o : Nat) :
    (m.write p (m'.read p n)).cell b o = if b = p.blk ∧ p.off ≤ o ∧ o < p.off + n then m'.cell b o else m.cell b o := by
  obtain ⟨-, -, h3, h4, -⟩ := (Mem.ok_iff ..).1 h
  rw [Mem.cell_write, Mem.length_read]
  by_cases c : b = p.blk ∧ p.off ≤ o ∧ o < p.off + n
  · obtain ⟨rfl, c1, c2⟩ := c
    rw [if_pos ⟨rfl, c1, by omega, by omega⟩, if_pos ⟨rfl, c1, c2⟩, getD_read (by omega), show p.off + (o - p.off) = o by omega]
  · rw [if_neg c, if_neg fun d => c ⟨d.1, d.2.1, by omega⟩]

theorem backs_sound (O : E.Ok P X F) (G : Γ.Ok E P) {objs} {m' : Mem} {ps args y} : ∀ {s t u xs m yy rest},
    backs E objs ps args y s = some (u, t) → Rel Γ σ s v m → Args Γ σ s args xs → m'.size = m.size → Frame m m' (Wr objs ps xs) →
    Ins m' objs (writtenVals ps xs).1 (writtenVals ps xs).2 yy → y.map (den σ) = yy ++ rest → Rel Γ σ t v m' := by
  have done : ∀ {s m out}, Rel Γ σ s v m → m'.size = m.size → Frame m m' out → (∀ b o, ¬out b o) → Rel Γ σ s v m' := by
    intro s m out R hs hf n
    have : m' = m := Mem.ext_cells (fun b => by
        by_cases hb : b < m.size
        · exact (hf b hb).1
        · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]) fun b o => by
      by_cases hb : b < m.size
      · exact (hf b hb).2 o (n b o)
      · simp [Mem.cell, Array.getElem?_eq_none (show m.size ≤ b by omega), Array.getElem?_eq_none (show m'.size ≤ b by omega)]
    exact this ▸ R
  fun_induction backs E objs ps args y <;> intro s t u xs m yy rest e R A hs hf I hy
  · rename_i i r ps j st lo hi off ex vs y h0 ih
    simp only [h0] at e ih
    replace e := bind_some e
    obtain ⟨_, _, e1, e⟩ := e
    obtain ⟨rfl, rfl⟩ := peek_some e1
    replace e := bind_some e
    obtain ⟨o, _, e2, e⟩ := e
    obtain ⟨eo, rfl⟩ := some?_some e2
    replace e := bind_some e
    obtain ⟨_, _, e3, e⟩ := e
    obtain ⟨c, rfl⟩ := check_some e3
    replace e := bind_some e
    obtain ⟨_, _, e4, e⟩ := e
    rw [wrote_eq] at e4; cases e4
    obtain ⟨x, xs, rfl, k1, k2⟩ := A.cons
    obtain ⟨p, rfl, a⟩ := k1.2 (objOf_live eo)
    obtain ⟨h, q, l, yr, eh, eq, -, -, -, hl, hw, rfl, I⟩ := I
    cases eq
    simp only [List.getD_eq_getElem?_getD, eh, Option.getD_some, Bool.and_eq_true, Nat.beq_eq] at c e ih
    obtain ⟨⟨sp, ew⟩, out⟩ := c
    obtain ⟨pl, ce⟩ := objOf_rel O G R eo
    have ok := ok_of_spans R pl a sp
    obtain ⟨s1, s2, s3, s4, s5⟩ := spans_iff sp
    have cell := cell_graft m m' p h.len _ ok
    simp only [if_true] at hl
    have hy1 : (y.take (width h)).map (den σ) = l := by rw [List.map_take, hy, List.append_assoc, ← hl, List.take_left]
    have hy2 : (y.drop (width h)).map (den σ) = yr ++ rest := by rw [List.map_drop, hy, List.append_assoc, ← hl, List.drop_left]
    have len : (y.take (width h)).length = width h := by rw [← hl, ← List.length_map (den σ), hl, hy1, hl]
    have wd : o.ew * width h = h.len := by rw [width, ← ew]; exact mul_div_of s2
    have od := mul_div_of s1
    refine ih e (after_rel (w := (j, o, _)) G R eo out (m' := m.write p (m'.read p h.len)) (by simp) ?_ ?_)
      (k2.mono (F := F) (after_le (w := (j, o, _)) eo)) (by simpa using hs) ?_ I hy2
    · intro b hb
      refine ⟨Mem.shape_write .., fun x hx => ?_⟩
      rw [cell, if_neg]
      intro c; apply hx; rw [← a.1]
      have := a.2.1
      exact ⟨c.1, by dsimp only; omega⟩
    · intro k c hk
      dsimp only at hk ⊢
      rw [get_setRun, List.length_map, len] at hk
      split at hk
      · rename_i hr
        obtain ⟨z, hz, rfl⟩ := by simpa only [List.getElem?_map, Option.map_eq_some_iff] using hk
        obtain ⟨d, rfl⟩ : ∃ d, k = off / o.ew + d := ⟨k - off / o.ew, by omega⟩
        rw [Nat.add_sub_cancel_left] at hz
        have has := hw d (den σ z) (by rw [← hy1, List.getElem?_map, hz]; rfl)
        have hd : o.ew * (d + 1) ≤ h.len := wd ▸ Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hd
        refine ⟨by rw [Nat.add_assoc, Nat.add_mul, Nat.mul_comm _ o.ew, od, Nat.mul_comm _ o.ew, Nat.mul_succ]; omega,
          _, ⟨rfl, by have := has.1; rw [← ew] at this; dsimp only; omega⟩, ?_⟩
        rw [← a.1, Nat.mul_add, od, ← Nat.add_assoc, ← a.2.1]
        rw [← ew] at has
        exact has.congr fun z hz => by rw [cell, if_pos ⟨rfl, by omega, by omega⟩]
      · rename_i hr
        obtain ⟨h1, n, h2, has⟩ := ce k c hk
        refine ⟨h1, n, h2, has.congr fun z hz => ?_⟩
        rw [cell, if_neg]
        rintro ⟨-, c1, c2⟩
        rw [a.2.1] at c1 c2
        apply hr
        have p0 := pl.1
        constructor
        · refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := o.ew) ?_)
          rw [od, Nat.mul_succ]; omega
        · refine Nat.lt_of_mul_lt_mul_left (a := o.ew) ?_
          rw [Nat.mul_add, od, wd]; omega
    · intro b hb
      rw [Mem.size_write] at hb
      refine ⟨(hf b hb).1.trans (Mem.shape_write ..).symm, fun x hx => ?_⟩
      rw [cell]
      split
      · rfl
      · rename_i c
        refine (hf b hb).2 x fun ⟨i', r', q, h', h1, h2, h3⟩ => ?_
        rcases List.mem_cons.1 h1 with h1 | h1
        · cases h1; rw [eh] at h2; cases h2; exact c h3
        · exact hx ⟨i', r', q, h', h1, h2, h3⟩
  · exact (fail_some e).elim
  · rename_i p ps a vs y n1 n2 ih
    obtain ⟨x, xs, rfl, k1, k2⟩ := A.cons
    have n : ∀ i r, p ≠ .arr i r true := fun i r c => n2 i r c
    have w : writtenVals (p :: ps) (x :: xs) = writtenVals ps xs := by
      rcases p with _ | ⟨i, r, _ | _⟩ <;> first | rfl | exact (n _ _ rfl).elim
    rw [w] at I
    exact ih e R k2 hs (fun b hb => ⟨(hf b hb).1, fun o c => (hf b hb).2 o fun d => c (d.tail n)⟩) I hy
  · rename_i ps args y n1 n2 n3
    obtain ⟨-, rfl⟩ := pure_some e
    refine done R hs hf fun b o ⟨_, _, _, _, h, _⟩ => ?_
    cases ps with
    | nil => cases h
    | cons p ps =>
      cases args with
      | cons a args => exact n3 _ _ _ _ rfl rfl
      | nil => rw [A.nil] at h; cases h

theorem length_written {m m' : Mem} {objs} : ∀ {ps xs x y}, Ins m objs ps xs x →
    Ins m' objs (writtenVals ps xs).1 (writtenVals ps xs).2 y → y.length = nOut objs ps
  | [], [], _, _, _, h => by cases h; rfl
  | [], _ :: _, _, _, h, _ => h.elim
  | .word :: _, [], _, _, h, _ | .arr .. :: _, [], _, _, h, _ | .num _ :: _, [], _, _, h, _ => h.elim
  | .word :: _, _ :: _, _, _, ⟨_, _, _, _, h⟩, k => (length_written h k :)
  | .num _ :: _, _ :: _, _, _, ⟨_, h⟩, k => (length_written h k :)
  | .arr _ _ false :: _, _ :: _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩, k => (length_written h k :)
  | .arr _ _ true :: _, _ :: _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩, ⟨_, _, _, _, e, _, _, _, _, l, _, rfl, k⟩ => by
    simp [nOut, e, l, length_written h k]

theorem bySum_le {u args r} (e : bySum E u args s = some (r, t)) : Le F s t := by
  replace e := bind_some e
  obtain ⟨ins, _, e1, e⟩ := e
  obtain ⟨b1, e0, rfl⟩ := lift_some e1
  replace e := bind_some e
  obtain ⟨_, _, e2, e⟩ := e
  obtain ⟨-, rfl⟩ := need_some e2
  replace e := bind_some e
  obtain ⟨_, _, e3, e⟩ := e
  obtain ⟨_, _, -, l3, -⟩ := callFault_some (F := F) e3
  replace e := bind_some e
  obtain ⟨y, _, e4, e⟩ := e
  obtain ⟨b4, rfl, l4, -⟩ := lift_good e4 (app_good (F := F) (σ := fun _ => 0) _ _ _)
  replace e := bind_some e
  obtain ⟨_, _, e5, e⟩ := e
  obtain ⟨-, rfl⟩ := pure_some e
  exact (Le.withB (fitArgs_le e0)).trans (l3.trans ((Le.withB l4).trans (backs_le e5)))

theorem bySum_sound (O : E.Ok P X F) (G : Γ.Ok E P) {u args r xs} (hu : u.Holds P X F)
    (e : bySum E u args s = some (r, t)) (fine : Fine F σ t) (h : Rel Γ σ s v m) (a : Args Γ σ s args xs) :
    Call P X u.name xs m fun x m' => Rel Γ σ t v m' ∧ r.Is Γ σ t x := by
  replace e := bind_some e
  obtain ⟨ins, _, e1, e⟩ := e
  obtain ⟨b1, rfl, l1, k1⟩ := lift_good e1 (fitArgs_good (σ := σ) O G _ _ _)
  replace e := bind_some e
  obtain ⟨_, _, e2, e⟩ := e
  obtain ⟨c2, rfl⟩ := need_some e2
  replace e := bind_some e
  obtain ⟨_, _, e3, e⟩ := e
  obtain ⟨b3, f3, rfl, l3, k3⟩ := callFault_some (F := F) e3
  replace e := bind_some e
  obtain ⟨y, _, e4, e⟩ := e
  obtain ⟨b4, rfl, l4, k4⟩ := lift_good e4 (app_good (F := F) (σ := σ) _ _ _)
  replace e := bind_some e
  obtain ⟨_, _, e5, e⟩ := e
  obtain ⟨rfl, rfl⟩ := pure_some e
  have f4 := (backs_le (F := F) e5).fine σ fine
  have f3' := (Le.withB (F := F) l4).fine σ f4
  have I := k1 (l3.fine σ f3').1 v m xs h a
  have a1 := a.mono (Le.withB (F := F) l1)
  refine (hu m xs _ (h.loaded G) I (pairsOk_sound O G (h.withB b1 s.fault) c2 a1) (k3 σ f3')).mono ?_
  rintro x m' ⟨hs, hf, yy, ey, I', hr⟩
  obtain ⟨n1, n2⟩ := k4 f4.1
  have ly := length_written I I'
  have hy : y.map (den σ) = F.fn u.id (ins.map (den σ)) := by
    have l : (F.fn u.id (ins.map (den σ))).length = nOut u.objs u.params + u.ret.toNat := by
      rw [ey, List.length_append, ly]; cases u.ret <;> rfl
    refine List.ext_getElem (by simp [n1, l]) fun j h1 h2 => ?_
    have := n2 j (l ▸ h2)
    simp only [List.length_map] at h1
    simpa [List.getD, h1, h2] using this
  refine ⟨backs_sound O G e5 (h.withB b4 f3) ((a1.mono l3).mono (Le.withB (F := F) l4)) hs hf I' (hy.trans ey), ?_⟩
  cases hu : u.ret <;> simp only [hu, cond_true, cond_false, if_true, Bool.false_eq_true, if_false] at hr ey n2 ⊢
  · exact hr
  · obtain ⟨w, rfl⟩ := hr
    have := n2 (nOut u.objs u.params) (Nat.lt_succ_self _)
    rw [ey, ← ly] at this
    simp only [Val.nat, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.getD_eq_getElem?_getD, List.getElem?_concat_length] at this
    have z : den σ (y.getD (nOut u.objs u.params) (cst 0)) = w := by rw [← ly, List.getD_eq_getElem?_getD]; exact this
    rw [← z]
    exact mk_is (Nat.le_of_lt_succ (BitVec.isLt _))

theorem bySums_pick {f args r} : ∀ {l}, bySums E f args l s = some (r, t) → ∃ u ∈ l, u.name = f ∧ bySum E u args s = some (r, t)
  | [], e => (fail_some e).elim
  | u :: l, e => by
    have more : bySums E f args l s = some (r, t) → ∃ u' ∈ u :: l, u'.name = f ∧ bySum E u' args s = some (r, t) := fun e =>
      let ⟨u', h1, h2⟩ := bySums_pick e; ⟨u', List.mem_cons_of_mem _ h1, h2⟩
    simp only [bySums] at e
    cases c : u.name == f <;> simp only [c, cond_true, cond_false] at e
    · exact more e
    · split at e
      · rename_i h; cases e; exact ⟨u, List.mem_cons_self .., eq_of_beq c, h⟩
      · exact more e

theorem bySums_le {f args l r} (e : bySums E f args l s = some (r, t)) : Le F s t :=
  let ⟨_, _, _, e⟩ := bySums_pick e; bySum_le e
theorem bySums_sound (O : E.Ok P X F) (G : Γ.Ok E P) {f args l r xs} (hl : ∀ u ∈ l, u.Holds P X F)
    (e : bySums E f args l s = some (r, t)) (fine : Fine F σ t) (h : Rel Γ σ s v m) (a : Args Γ σ s args xs) :
    Call P X f xs m fun x m' => Rel Γ σ t v m' ∧ r.Is Γ σ t x := by
  obtain ⟨u, h1, rfl, e'⟩ := bySums_pick e
  exact bySum_sound O G (hl u h1) e' fine h a

/-! ## Rules -/

theorem srcOf_good (E : Env) (s : S) (args : List V) (ret : V) (c : Src) : Good F σ (srcOf E s args ret c) fun a =>
    match c with
    | .arg i => ∀ Γ x, (args.getD i .unset).Is Γ σ s x → ∃ n, x = .int n ∧ a.Is σ n
    | .ret => ∀ Γ x, ret.Is Γ σ s x → ∃ n, x = .int n ∧ a.Is σ n
    | .lo | .hi => a.most = top
    | .cell i => ∃ r lo hi off ex o, args.getD i .unset = .ptr r lo hi off ex ∧ objOf E s r = some o ∧ o.cells.get (off / o.ew) = some a := by
  cases c with
  | arg i => exact (num_good _).mono fun a h Γ x => h Γ s x
  | ret => exact (num_good _).mono fun a h Γ x => h Γ s x
  | lo => exact (wide_good _).bind' fun _ => .pure' fun _ => rfl
  | hi => exact (wide_good _).bind' fun _ => .pure' fun _ => rfl
  | cell i =>
    simp only [srcOf]
    split
    · rename_i h
      refine .some?' fun o eo => .check' fun _ b a b' e => ?_
      obtain ⟨e', rfl⟩ := some?_some e
      exact ⟨Bld.le_refl _, fun _ => ⟨_, _, _, _, _, o, h, eo, e'⟩⟩
    · exact .fail'

theorem srcs_good (O : E.Ok P X F) (G : Γ.Ok E P) (args : List V) : ∀ l : List Src, Good F σ (srcs E s args .unset l) fun r =>
    ∀ v m xs, Rel Γ σ s v m → Args Γ σ s args xs → ∀ a ∈ r, ∃ n, a.Is σ n
  | [] => .pure' fun _ _ _ _ _ _ h => nomatch h
  | c :: l => (srcOf_good E s args .unset c).bind' fun a => (srcs_good O G args l).bind' fun _ => .pure' fun h1 h2 v m xs R A b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · cases c with
      | arg i => exact (h2 Γ _ (A.getD i)).imp fun _ h => h.2
      | ret => exact (h2 Γ .unset trivial).imp fun _ h => h.2
      | lo | hi => exact ⟨_, rfl, h2 ▸ Nat.le_of_lt_succ (BitVec.isLt _)⟩
      | cell i =>
        obtain ⟨r, _, _, _, _, o, -, eo, ec⟩ := h2
        exact ((objOf_rel O G R eo).2 _ _ ec).2.imp fun _ h => h.1
    · exact h1 v m xs R A b hb

theorem srcs_any (E : Env) (s : S) (args : List V) (ret : V) : ∀ l : List Src, Good F σ (srcs E s args ret l) fun _ => True
  | [] => .pure' trivial
  | c :: l => (srcOf_good E s args ret c).bind' fun _ => (srcs_any E s args ret l).bind' fun _ => .pure' fun _ _ => trivial

theorem prepare_both {f args} {Q : Bld → List Num → Prop} (mono : ∀ b b' l, b.le b' → Q b l → Q b' l)
    (hq : ∀ b l r b', srcs E { s with b } args .unset l b = some (r, b') → Q b' r) :
    ∀ {l b r t}, prepare E f args l { s with b } = some (r, t) →
      (∃ b', t = { s with b := b' } ∧ b.le b') ∧ ∀ u ∈ r, u.1 ∈ l ∧ Q t.b u.2
  | [], b, _, _, e => by obtain ⟨rfl, rfl⟩ := pure_some e; exact ⟨⟨b, rfl, b.le_refl⟩, fun _ h => nomatch h⟩
  | u :: l, b, r, t, e => by
    have more : prepare E f args l { s with b } = some (r, t) → (∃ b', t = { s with b := b' } ∧ b.le b') ∧
        ∀ u' ∈ r, u'.1 ∈ u :: l ∧ Q t.b u'.2 := fun e =>
      let ⟨h1, h2⟩ := prepare_both mono hq e; ⟨h1, fun u' h => ⟨List.mem_cons_of_mem _ (h2 u' h).1, (h2 u' h).2⟩⟩
    simp only [prepare] at e
    cases c : u.name == f <;> simp only [c, cond_true, cond_false] at e
    · exact more e
    · split at e
      · rename_i x s1 e1
        obtain ⟨b1, e0, rfl⟩ := lift_some e1
        replace e := bind_some e
        obtain ⟨r', _, e2, e⟩ := e
        obtain ⟨rfl, rfl⟩ := pure_some e
        obtain ⟨⟨b2, rfl, l2⟩, h2⟩ := prepare_both mono hq (b := b1) e2
        refine ⟨⟨b2, rfl, Bld.le_trans (srcs_any (F := ⟨fun _ _ => [], fun _ _ => True⟩) (σ := fun _ => 0) _ _ _ _ _ _ _ _ e0).1 l2⟩,
          fun u' h => ?_⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨List.mem_cons_self .., mono _ _ _ l2 (hq _ _ _ _ e0)⟩
        · exact ⟨List.mem_cons_of_mem _ (h2 u' h).1, (h2 u' h).2⟩
      · exact more e

theorem prepare_some {f args l r} (e : prepare E f args l s = some (r, t)) :
    (∃ b, t = { s with b } ∧ s.b.le b) ∧ ∀ u ∈ r, u.1 ∈ l :=
  let h := prepare_both (s := s) (Q := fun _ _ => True) (fun _ _ _ _ h => h) (fun _ _ _ _ _ => trivial) (b := s.b) e
  ⟨h.1, fun u k => (h.2 u k).1⟩

theorem prepare_sound (O : E.Ok P X F) (G : Γ.Ok E P) {f args l r xs} (e : prepare E f args l s = some (r, t))
    (fine : t.b.Holds F σ) (h : Rel Γ σ s v m) (a : Args Γ σ s args xs) : ∀ u ∈ r, ∀ a ∈ u.2, ∃ n, a.Is σ n := fun u k =>
  ((prepare_both (s := s) (Q := fun b l => b.Holds F σ → ∀ a ∈ l, ∃ n, a.Is σ n) (fun _ _ _ l q c => q (c.mono l))
    (fun b _ _ _ e c => (srcs_good O G args _ _ _ _ e).2 c v m xs (h.withB b s.fault)
      ⟨a.1, fun x hx => (a.2 x hx).move (Nat.le_refl _) fun r _ k => by cases r <;> exact k⟩) (b := s.b) e).2 u k).2 fine

theorem below_of_within : ∀ {l : List Num} {bs}, within l bs = true → (∀ a ∈ l, ∃ n, a.Is σ n) → Below (l.map (den σ ·.v)) bs
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h
  | a :: l, _ :: _, h, k => by
    simp only [within, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨n, h1, h2⟩ := k a (List.mem_cons_self ..)
    exact ⟨Nat.le_trans (h1 ▸ h2) h.1, below_of_within h.2 fun b hb => k b (List.mem_cons_of_mem _ hb)⟩

theorem niceOf_good (u : Rule) (args ins ret) : Good F σ (niceOf E u args ins ret s) fun y =>
    u.Ok F → (∀ a ∈ ins, ∃ n, a.Is σ n) → Below (y.map (den σ)) u.most ∧ ∃ now b b', srcs E s args ret u.outs b = some (now, b') ∧
      b'.Holds F σ ∧ now.map (den σ ·.v) = y.map (den σ) := by
  refine .check' fun c b y b' e => ?_
  replace e := bind_some e
  obtain ⟨now, b1, e1, e⟩ := e
  have k : Good F σ (do check (← sameAll (now.map (·.v)) (← inline u.raw (ins.map (·.v)))); inline u.nice (ins.map (·.v)))
      fun y => now.map (den σ ·.v) = u.raw.eval F (ins.map (den σ ·.v)) ∧ y.map (den σ) = u.nice.eval F (ins.map (den σ ·.v)) :=
    (inline_good _ _).bind' fun r => (sameAll_good _ _).bind' fun z => .check' fun hz => (inline_good _ _).mono fun y h1 h2 h3 => by
      simp only [List.map_map] at h1 h2 h3
      exact ⟨(h2 hz).trans h3, h1⟩
  obtain ⟨l2, k2⟩ := k _ _ _ e
  refine ⟨Bld.le_trans (srcs_any (F := F) (σ := σ) _ _ _ _ _ _ _ _ e1).1 l2, fun hb ok hi => ?_⟩
  obtain ⟨h1, h2⟩ := k2 hb
  obtain ⟨o1, o2⟩ := ok _ (below_of_within c hi)
  exact ⟨h2 ▸ o2, now, b, b1, e1, hb.mono l2, by rw [h1, h2, o1]⟩

theorem setCell_live {j o st c} (e : objOf E s (.obj j st) = some o) (r : Ref) :
    S.Live { s with objs := s.objs.set j { o with cells := c } } r → s.Live r := by
  cases r with
  | glob => exact id
  | obj i st' =>
    rintro ⟨h1, o', h2, h3⟩
    dsimp only at h1 h2
    rw [Trie.get_set] at h2
    split at h2
    · rename_i c; subst c; cases h2
      obtain ⟨-, o', h4, h5⟩ := objOf_live e
      simp only [objOf, h4, Option.filter_eq_some_iff, Option.some.injEq] at e
      exact ⟨h1, o', h4, e.1 ▸ h3⟩
    · exact ⟨h1, o', h2, h3⟩

theorem replace_le {args outs y most r} (e : replace E args outs y most s = some (r, t)) : Le F s t := by
  unfold replace at e
  split at e
  · obtain ⟨-, rfl⟩ := pure_some e; exact Le.refl _
  · obtain ⟨-, rfl⟩ := pure_some e; exact Le.refl _
  · generalize args.getD _ V.unset = a at e
    cases a <;> try exact (fail_some e).elim
    rename_i r _ _ _ _
    cases r <;> try exact (fail_some e).elim
    · replace e := bind_some e
      obtain ⟨_, _, e1, e⟩ := e
      obtain ⟨rfl, rfl⟩ := peek_some e1
      replace e := bind_some e
      obtain ⟨o, _, e2, e⟩ := e
      obtain ⟨eo, rfl⟩ := some?_some e2
      replace e := bind_some e
      obtain ⟨_, _, e3, e⟩ := e
      cases e3
      obtain ⟨-, rfl⟩ := pure_some e
      exact ⟨Bld.le_refl _, fun _ h => h, Nat.le_refl _, fun r _ => setCell_live eo r⟩
  · exact (fail_some e).elim

theorem applyRules_pick {args ret r} : ∀ {l}, applyRules E args ret l s = some (r, t) →
    r = ret ∧ t = s ∨ ∃ u ∈ l, applyRule E u.1 args u.2 ret s = some (r, t)
  | [], e => .inl (pure_some e)
  | u :: l, e => by
    simp only [applyRules] at e
    split at e
    · rename_i h; cases e; exact .inr ⟨u, List.mem_cons_self .., h⟩
    · exact (applyRules_pick e).imp id fun ⟨u', h1, h2⟩ => ⟨u', List.mem_cons_of_mem _ h1, h2⟩

theorem applyRules_le {args ret l r} (e : applyRules E args ret l s = some (r, t)) : Le F s t := by
  rcases applyRules_pick e with ⟨-, rfl⟩ | ⟨u, -, e⟩
  · exact Le.refl _
  replace e := bind_some e
  obtain ⟨y, _, e1, e⟩ := e
  obtain ⟨b, rfl, l1, -⟩ := lift_good e1 (niceOf_good (F := F) (σ := fun _ => 0) _ _ _ _)
  exact (Le.withB l1).trans (replace_le e)

theorem is_new {z : SV} {k : Nat} (h : (den σ z).toNat ≤ k) : Num.Is σ ⟨z, min k top, top⟩ (den σ z).toNat :=
  ⟨rfl, Nat.le_min.2 ⟨h, Nat.le_of_lt_succ (BitVec.isLt _)⟩⟩

/-- A rule changes the description only: the inputs are any words within the bounds that are checked. -/
theorem applyRules_sound (O : E.Ok P X F) (G : Γ.Ok E P) {args ret l r xs x} (hl : ∀ u ∈ l, u.1.Ok F ∧ ∀ a ∈ u.2, ∃ n, a.Is σ n)
    (e : applyRules E args ret l s = some (r, t)) (fine : Fine F σ t) (h : Rel Γ σ s v m) (_a : Args Γ σ s args xs)
    (k : ret.Is Γ σ s x) : Rel Γ σ t v m ∧ r.Is Γ σ t x := by
  rcases applyRules_pick e with ⟨rfl, rfl⟩ | ⟨u, hu, e⟩
  · exact ⟨h, k⟩
  replace e := bind_some e
  obtain ⟨y, _, e1, e⟩ := e
  obtain ⟨b, rfl, l1, k1⟩ := lift_good e1 (niceOf_good (F := F) (σ := σ) _ _ _ _)
  obtain ⟨bl, now, b0, b1, es, hb1, en⟩ := k1 ((replace_le (F := F) e).fine σ fine).1 (hl u hu).1 (hl u hu).2
  have R := h.withB b s.fault
  generalize u.1.outs = outs at e es
  generalize u.1.most = most at e bl
  unfold replace at e
  split at e
  · obtain ⟨rfl, rfl⟩ := pure_some e
    obtain ⟨a, b2, e1, e2⟩ := bind_some es
    replace e2 := bind_some e2
    obtain ⟨_, b3, e3, e2⟩ := e2
    obtain ⟨rfl, rfl⟩ := pure_some e3
    obtain ⟨rfl, rfl⟩ := pure_some e2
    obtain ⟨n, rfl, hn⟩ := (srcOf_good (F := F) (σ := σ) _ _ _ _ _ _ _ _ e1).2 hb1 Γ x k
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at en
    exact ⟨R, by rw [hn.1, en]; exact mk_is bl.1⟩
  · obtain ⟨rfl, rfl⟩ := pure_some e
    obtain ⟨a, b2, e1, e2⟩ := bind_some es
    replace e2 := bind_some e2
    obtain ⟨_, b3, e3, e2⟩ := e2
    obtain ⟨rfl, rfl⟩ := pure_some e2
    replace e3 := bind_some e3
    obtain ⟨a', b4, e4, e3⟩ := e3
    replace e3 := bind_some e3
    obtain ⟨_, b5, e5, e3⟩ := e3
    obtain ⟨rfl, rfl⟩ := pure_some e5
    obtain ⟨rfl, rfl⟩ := pure_some e3
    replace e1 := bind_some e1
    obtain ⟨w1, _, f1, e1⟩ := e1
    obtain ⟨rfl, rfl⟩ := pure_some e1
    replace e4 := bind_some e4
    obtain ⟨w2, _, f2, e4⟩ := e4
    obtain ⟨rfl, rfl⟩ := pure_some e4
    have g2 := wide_good (F := F) (σ := σ) _ _ _ _ f2
    have x1 := (wide_good (F := F) (σ := σ) _ _ _ _ f1).2 (hb1.mono g2.1) Γ s x k
    have x2 := g2.2 hb1 Γ s x k
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at en
    refine ⟨R, ?_⟩
    have : x = .int ((den σ w1.1).toNat + 2 ^ 64 * (den σ w2.2).toNat) := by
      rw [x1] at x2 ⊢
      have := (den σ w1.1).isLt; have := (den σ w2.1).isLt
      simp only [Val.int.injEq] at x2 ⊢
      omega
    rw [this, en.1, en.2]
    exact pair_is (is_new bl.1) (is_new bl.2.1)
  · obtain ⟨a, b2, e1, e2⟩ := bind_some es
    replace e2 := bind_some e2
    obtain ⟨_, b3, e3, e2⟩ := e2
    obtain ⟨rfl, rfl⟩ := pure_some e2
    replace e3 := bind_some e3
    obtain ⟨a', b4, e4, e3⟩ := e3
    replace e3 := bind_some e3
    obtain ⟨_, b5, e5, e3⟩ := e3
    obtain ⟨rfl, rfl⟩ := pure_some e5
    obtain ⟨rfl, rfl⟩ := pure_some e3
    have g4 := srcOf_good (F := F) (σ := σ) _ _ _ _ _ _ _ _ e4
    obtain ⟨n, rfl, hn⟩ := (srcOf_good (F := F) (σ := σ) _ _ _ _ _ _ _ _ e1).2 (hb1.mono g4.1) Γ x k
    obtain ⟨r0, lo, hi, off, ex, o, ea, eo, ec⟩ := g4.2 hb1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at en
    rw [ea] at e
    rcases r0 with ⟨j, st⟩ | _
    case glob => exact (fail_some e).elim
    replace e := bind_some e
    obtain ⟨_, _, f1, e⟩ := e
    obtain ⟨rfl, rfl⟩ := peek_some f1
    replace e := bind_some e
    obtain ⟨o', _, f2, e⟩ := e
    obtain ⟨eo', rfl⟩ := some?_some f2
    replace e := bind_some e
    obtain ⟨_, _, f3, e⟩ := e
    cases f3
    obtain ⟨rfl, rfl⟩ := pure_some e
    cases (eo.symm.trans eo' : _ = _)
    refine ⟨⟨⟨R.vars.1, fun z a e => ⟨(R.vars.2 z a e).1, (R.vars.2 z a e).2.move (by exact Nat.le_refl s.fresh) fun r _ => setCell_live eo' r⟩⟩,
      R.size, R.frame, fun i hi => ?_, R.nz⟩, by rw [hn.1, en.1]; exact mk_is bl.1⟩
    obtain ⟨o1, g1, g2, g3, g5⟩ := R.objs i hi
    dsimp only
    rw [Trie.get_set]
    split
    · rename_i c; subst c
      have : o1 = o := by
        simp only [objOf, Option.filter_eq_some_iff] at eo
        exact Option.some.inj (g1.symm.trans eo.1)
      subst this
      refine ⟨_, rfl, g2, g3, fun q c hc => ?_⟩
      dsimp only at hc ⊢
      rw [Cells.get_set] at hc
      split at hc
      · rename_i eq; subst eq; cases hc
        obtain ⟨h1, n', h2, h3⟩ := g5 _ _ ec
        exact ⟨h1, n', by rw [h2.1, en.2]; exact is_new bl.2.1, h3⟩
      · exact g5 q c hc
    · exact ⟨o1, g1, g2, g3, g5⟩
  · exact (fail_some e).elim

end NistP.Edge.Sym
