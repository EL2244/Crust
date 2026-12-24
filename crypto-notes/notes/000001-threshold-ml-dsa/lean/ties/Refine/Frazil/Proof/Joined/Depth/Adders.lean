import Refine.Frazil.Proof.Joined.Depth.Shared
/-! # The cost and the rounds of adders -/
noncomputable section
namespace Refine.Frazil.Joined.Depth
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.Frazil.Tables
variable {C B P α β ι κ : Type} {o : Wide (StateT C Result) B P} {S : C → ℕ → Prop} {Ext : C → C → Prop} {R : ℕ → C → B → ℕ → Prop}
  {Q : ℕ → C → P → ℕ → Prop} {M N D ρ k : ℕ}

/-- A fold over related lists, at the cost j for each turn. I i holds before turn i. -/
theorem Law.along {o : Ops (StateT C Result) B} {R K} (L : Law o S Ext R K N D) (f : α → ι → StateT C Result α) (g : β → κ → Id β) (A : C → ι → κ → Prop)
    (I : ℕ → C → α → β → Prop) (j n : ℕ) (upA : ∀ {c c' a b}, Ext c c' → A c a b → A c' a b)
    (hs : ∀ i c m s t a b, i < n → S c m → m + j ≤ N → A c a b → I i c s t → Tr S Ext (f s a) c (m + j) fun c' s' => I (i + 1) c' s' (g t b)) :
    ∀ (l : List ι) (l' : List κ) (i : ℕ) (c : C) (m : ℕ) (s t), i + l.length ≤ n → S c m → m + l.length * j ≤ N → List.Forall₂ (A c) l l' → I i c s t →
    Tr S Ext (l.foldlM f s) c (m + l.length * j) fun c' s' => I (i + l.length) c' s' (l'.foldlM g t)
  | _, _, _, _, _, _, _, _, h, _, .nil, x => L.ret h (by omega) x
  | a :: l, b :: l', i, c, m, s, t, hi, h, hm, .cons p q, x => by
    rw [List.length_cons] at hi hm
    rw [List.foldlM_cons, List.foldlM_cons, List.length_cons, show m + (l.length + 1) * j = m + j + l.length * j by ring,
      show i + (l.length + 1) = i + 1 + l.length by omega]
    rw [show m + (l.length + 1) * j = m + j + l.length * j by ring] at hm
    exact L.bind (hs i c m s t a b (by omega) h (by omega) p x) fun c' s' u e y =>
      along L f g A I j n upA hs l l' (i + 1) c' _ s' _ (by omega) u hm (q.imp fun _ _ => upA e) y
theorem le_most {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ most l := upto_most l a h
theorem mem_mapM (f : α → Id β) {l : List α} {a} (h : a ∈ l) : f a ∈ Id.run (l.mapM f) := by
  induction l with
  | nil => cases h
  | cons b l ih => rw [List.mapM_cons]; exact (List.mem_cons.1 h).elim (fun e => e ▸ .head _) fun e => .tail _ (ih e)
theorem length_mapM (f : α → Id β) : ∀ l : List α, (Id.run (l.mapM f)).length = l.length
  | [] => rfl
  | a :: l => by rw [List.mapM_cons]; exact congrArg (· + 1) (length_mapM f l)
theorem last_eq [Inhabited α] (l : List α) : l.getLast! = l[l.length - 1]! := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, getElem!_def]; cases l[l.length - 1]? <;> rfl
/-- The rounds of one adder and of one column, and a sum that stands before some carry. -/
def adder (s : List ℕ) (t : ℕ × List (Form ℕ)) (j : ℕ) : Id (ℕ × List (Form ℕ)) := (most [t.1, s[2 * j + 1]!, s[2 * j + 2]!],
  t.2 ++ [⟨[(most [t.1, s[2 * j + 2]!], most [s[2 * j + 1]!, s[2 * j + 2]!])], [s[2 * j + 2]!], false⟩])
def across (t : List ℕ) (n : ℕ) (z : List ℕ × List ℕ) (y : ℕ × ℕ) : Id (List ℕ × List ℕ) :=
  (fun a => (a.1, z.2 ++ [a.2])) <$> addColumn wdepth ((t.drop (n * y.2)).take n ++ z.1) y.1
def Topped (z : ℕ × List (Form ℕ)) : Prop := ∃ f ∈ z.2, z.1 + 1 ≤ Id.run (kept depth f)
/-- A carry with its rounds. -/
def Carry (R : B → ℕ → Prop) (ρ : ℕ) (t : Form B) (s : Form ℕ) : Prop := (FormRel R t s ∧ FormUpto ρ s) ∧ Form.Small 1 t ∧ Form.Named t

variable [Inhabited B] (H : Lanes o S Ext R Q M N D) (k0 : 0 < k) (kM : k ≤ M) {c : C} {m : ℕ} (h : S c m)
include H k0 kM h
theorem column_tr {bits s} (hm : m + 16 ≤ N) (hb : List.Forall₂ (R k c) bits s) (len : 1 ≤ bits.length ∧ bits.length ≤ 10) (u : Upto ρ s) :
    Tr S Ext (column o bits) c (m + 16) fun c' y => (R k c' y.1 (column wdepth s).1 ∧ (column wdepth s).1 ≤ ρ) ∧
      List.Forall₂ (Carry (R k c') ρ) y.2 (column wdepth s).2 ∧ y.2.length = bits.length / 2 ∧ Upto (column wdepth s).1 s ∧
      (bits.length % 2 = 1 → 3 ≤ bits.length → Topped (column wdepth s)) := by
  have L := H.law k k0 kM
  have up {c c' t s} (e : Ext c c') (p : Carry (R k c) ρ t s) : Carry (R k c') ρ t s := ⟨⟨L.form e p.1.1, p.1.2⟩, p.2⟩
  have el := hb.length_eq
  have all {a : ℕ} (x : ∀ i < s.length, s[i]! ≤ a) : Upto a s := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact getElem!_pos s i hi ▸ x i hi
  unfold column
  rw [← el, List.range_eq_range']
  refine L.bind (L.fold _ (adder s) (fun j c' (y : B × List (Form B)) (t : ℕ × List (Form ℕ)) => (R k c' y.1 t.1 ∧ t.1 ≤ ρ) ∧ List.Forall₂ (Carry (R k c') ρ) y.2 t.2 ∧
      y.2.length = j ∧ (∀ i ≤ 2 * j, s[i]! ≤ t.1) ∧ (0 < j → Topped t)) 3 _ 0 c m _ (s[0]!, []) h (by omega)
    ⟨⟨get_rel hb (by omega), upto_get u 0⟩, .nil, rfl, fun i hi => by rw [show i = 0 by omega], by omega⟩ ?_) fun c1 r u1 e1 ⟨p1, p2, p3, p4, p5⟩ => ?_
  · intro j c' m' y t _ j2 e hs hm' ⟨p1, p2, p3, p4, _⟩
    have hb1 := get_rel (L.all e hb) (show 2 * j + 1 < _ by omega)
    have hd1 := get_rel (L.all e hb) (show 2 * j + 2 < _ by omega)
    have ub := upto_get u (2 * j + 1)
    have ud := upto_get u (2 * j + 2)
    dsimp only [adder]
    generalize hb' : s[2 * j + 1]! = b at *
    generalize hd' : s[2 * j + 2]! = d at *
    refine L.bind (L.sum_tr false hs (by omega) (by simp) (by simp) (.cons p1.1 (.cons hd1 .nil))) fun c2 x u2 e2 q2 => ?_
    refine L.bind (L.sum_tr false u2 (by omega) (by simp) (by simp) (.cons (L.lasts e2 hb1) (.cons (L.lasts e2 hd1) .nil))) fun c3 z u3 e3 q3 => .map ?_
    have e23 := L.trans e2 e3
    refine L.weak (L.sum_tr false u3 (by omega) (by simp) (by simp) (.cons (L.lasts e23 p1.1) (.cons (L.lasts e23 hb1) (.cons (L.lasts e23 hd1) .nil))))
      (by omega) fun c4 v e4 q4 => ?_
    have top : most [t.1, b, d] ≤ ρ := most_upto (by simp [Upto, p1.2, ub, ud])
    refine ⟨⟨q4, top⟩, snoc_rel (p2.imp fun _ _ => up (L.trans e23 e4)) ⟨⟨⟨.cons ⟨L.lasts (L.trans e3 e4) q2, L.lasts e4 q3⟩ .nil,
      .cons (L.lasts (L.trans e23 e4) hd1) .nil, rfl⟩, ?_, by simp [Upto, ud]⟩, by simp [Form.Small], .inl (by simp)⟩, by simp [p3], fun i hi => ?_,
      fun _ => ⟨_, List.mem_append_right _ (.head _), ?_⟩⟩
    · rintro _ (_ | ⟨_, ⟨⟩⟩)
      exact ⟨most_upto (upto_two p1.2 ud), most_upto (upto_two ub ud)⟩
    · show _ ≤ most [t.1, b, d]
      rcases (by omega : i ≤ 2 * j ∨ i = 2 * j + 1 ∨ i = 2 * j + 2) with a | rfl | rfl
      exacts [(p4 i a).trans (le_most (by simp)), hb' ▸ le_most (by simp), hd' ▸ le_most (by simp)]
    · show most [t.1, b, d] + 1 ≤ most [most [t.1, d], most [b, d], most [d]] + 1
      simp only [most, List.foldr]; omega
  change Tr S Ext _ c1 _ fun c' (y : B × List (Form B)) => (fun z : ℕ × List (Form ℕ) => (R k c' y.1 z.1 ∧ z.1 ≤ ρ) ∧ List.Forall₂ (Carry (R k c') ρ) y.2 z.2 ∧
    y.2.length = bits.length / 2 ∧ Upto z.1 s ∧ (bits.length % 2 = 1 → 3 ≤ bits.length → Topped z))
    ((fun r : ℕ × List (Form ℕ) => if bits.length % 2 = 0 then (most [r.1, s.getLast!], r.2 ++ [⟨[(r.1, s.getLast!)], [], false⟩]) else r)
      ((List.range' 0 ((bits.length - 1) / 2)).foldlM (m := Id) (adder s) (s[0]!, [])))
  generalize (List.range' 0 ((bits.length - 1) / 2)).foldlM (m := Id) (adder s) (s[0]!, []) = t at *
  by_cases ev : bits.length % 2 = 0
  · simp only [if_pos ev]
    have last : R k c1 bits.getLast! s.getLast! := by
      rw [last_eq, last_eq, ← el]; exact get_rel (L.all e1 hb) (by omega)
    have ul : s.getLast! ≤ ρ := by rw [last_eq]; exact upto_get u _
    refine .map (L.weak (L.sum_tr false u1 (by omega) (by simp) (by simp) (.cons p1.1 (.cons last .nil))) (by omega) fun c2 v e2 q => ?_)
    refine ⟨⟨q, most_upto (upto_two p1.2 ul)⟩, snoc_rel (p2.imp fun _ _ => up e2) ⟨⟨⟨.cons ⟨L.lasts e2 p1.1, L.lasts e2 last⟩ .nil, .nil, rfl⟩, ?_, by simp [Upto]⟩,
      by simp [Form.Small], .inl (by simp)⟩, by simp [p3]; omega, all fun i hi => ?_, by omega⟩
    · rintro _ (_ | ⟨_, ⟨⟩⟩)
      exact ⟨p1.2, ul⟩
    · rcases (by omega : i ≤ 2 * (0 + (bits.length - 1) / 2) ∨ i = s.length - 1) with a | rfl
      · exact (p4 i a).trans (le_most (.head _))
      · rw [← last_eq]; exact le_most (.tail _ (.head _))
  · simp only [if_neg ev]
    exact L.ret u1 (by omega) ⟨p1, p2, by omega, all fun i hi => p4 i (by omega), fun _ _ => p5 (by omega)⟩

theorem addColumn_tr {bits s x r} (hm : m + 60 ≤ N) (hb : List.Forall₂ (R k c) bits s) (hx : R k c x r) (len : 1 ≤ bits.length ∧ bits.length ≤ 9)
    (u : Upto ρ s) (ux : r ≤ ρ) (hD : ρ + 1 ≤ D) : Tr S Ext (addColumn o bits x) c (m + 60) fun c' y => let t := Id.run (addColumn wdepth s r)
      (List.Forall₂ (R k c') y.1 t.1 ∧ Q k c' y.2 t.2) ∧ (1 ≤ y.1.length ∧ y.1.length ≤ (bits.length + 1) / 2) ∧ Upto (ρ + 1) t.1 ∧ Upto t.2 s ∧
      ∃ z ∈ t.1, t.2 ≤ z := by
  have L := H.law k k0 kM
  have carries {c1 m1} {fs : List (Form B)} {ts} (u1 : S c1 m1) (hm1 : m1 + 30 ≤ N) (l : fs.length ≤ 5) (p : List.Forall₂ (Carry (R k c1) ρ) fs ts) :
      Tr S Ext (fs.mapM (kept o.toOps)) c1 (m1 + 30) fun c' y => List.Forall₂ (R k c') y (ts.mapM (kept depth)) ∧ y.length = fs.length ∧
        Upto (ρ + 1) (ts.mapM (kept depth)) :=
    L.weak (L.mapM _ _ (fun c' => Carry (R k c') ρ) (fun c' y z => R k c' y z ∧ z ≤ ρ + 1) 6 (fun e p => ⟨⟨L.form e p.1.1, p.1.2⟩, p.2⟩)
      (fun e p => ⟨L.lasts e p.1, p.2⟩) (fun c' m' t z hs hm' q => L.weak (kept_tr L hs (k := 1) hm' q.1.1 q.2.1.1 q.2.1.2 q.2.2 q.1.2 hD) le_rfl
        fun _ _ _ y => ⟨y.1.1, y.2⟩) fs ts c1 m1 u1 (by omega) p) (by omega) fun _ y _ q => ⟨q.imp fun _ _ a => a.1, q.length_eq.trans ((length_mapM ..).trans p.length_eq.symm), right_of q fun _ _ a => a.2⟩
  unfold addColumn
  rw [← hb.length_eq]
  by_cases odd : bits.length % 2 = 1
  · simp only [if_pos odd]
    refine L.bind (column_tr H k0 kM h (by omega) hb (by omega) u) fun c1 y u1 e1 ⟨p1, p2, p3, p4, _⟩ => ?_
    refine L.bind (carries u1 (by omega) (by omega) p2) fun c2 cs u2 e2 ⟨q1, q2, q3⟩ => ?_
    have x2 := L.lasts (L.trans e1 e2) hx
    refine L.bind (L.sum_tr false u2 (by omega) (by simp) (by simp) (.cons (L.lasts e2 p1.1) (.cons x2 .nil))) fun c3 a u3 e3 a3 => ?_
    have ua : most [(column wdepth s).1, r] ≤ ρ := most_upto (upto_two p1.2 ux)
    refine L.bind (H.opens u3 (by omega) k0 kM a3 (Nat.succ_le_succ ua |>.trans hD)) fun c4 e u4 e4 a4 => ?_
    refine L.bind (H.times u4 (by omega) k0 kM (L.lasts (L.trans e3 e4) x2) a4) fun c5 z u5 e5 a5 => .map ?_
    refine L.weak (L.sum_tr false u5 (by omega) (by simp) (by simp) (.cons (L.lasts (L.trans e3 (L.trans e4 e5)) x2) (.cons a5 .nil))) (by omega)
      fun c6 v e6 a6 => ⟨⟨snoc_rel (L.all (L.trans e3 (L.trans e4 (L.trans e5 e6))) q1) a6, H.shown (L.trans e5 e6) a4⟩, by simp [q2, p3]; omega,
        upto_snoc q3 (most_upto (upto_two (by omega) (max_le (by omega) (Nat.succ_le_succ ua)))),
        upto_mono p4 ((le_most (.head _)).trans (Nat.le_succ _)), _, List.mem_append_right _ (.head _), (le_max_right ..).trans (le_most (.tail _ (.head _)))⟩
  · simp only [if_neg odd]
    refine L.bind (column_tr H k0 kM h (by omega) (snoc_rel hb hx) (by simp; omega) (upto_snoc u ux)) fun c1 y u1 e1 ⟨p1, p2, p3, p4, p5⟩ => ?_
    simp only [List.length_append, List.length_singleton] at p3 p5
    refine L.bind (carries u1 (by omega) (by omega) p2) fun c2 cs u2 e2 ⟨q1, q2, q3⟩ => .map ?_
    obtain ⟨t, ht, le⟩ := p5 (by omega) (by omega)
    exact L.weak (H.opens u2 (by omega) k0 kM (L.lasts e2 p1.1) (Nat.succ_le_succ p1.2 |>.trans hD)) (by omega) fun c3 e e3 a =>
      ⟨⟨L.all e3 q1, a⟩, by dsimp only; omega, q3, fun z hz => (p4 z (List.mem_append_left _ hz)).trans (Nat.le_succ _), _, mem_mapM _ ht, le⟩

theorem adders_tr {x s pieces t up v} {n : ℕ} (hm : m + 380 ≤ N) (hx : List.Forall₂ (R k c) x s) (hp : List.Forall₂ (R k c) pieces t)
    (hu : List.Forall₂ (R k c) up v) (lx : 1 ≤ x.length ∧ x.length ≤ 6) (hn : 1 ≤ n ∧ n ≤ 4) (lp : pieces.length = n * x.length) (lu : up.length ≤ 1)
    (us : Upto ρ s) (ut : Upto ρ t) (uv : Upto ρ v) (hD : ρ + 6 ≤ D) : Tr S Ext (adders o x pieces up) c (m + 380) fun c' y =>
      let z := Id.run (adders wdepth s t v)
      List.Forall₂ (Q k c') y.1 z.1 ∧ y.1.length = x.length ∧ List.Forall₂ (Carry (R k c') (ρ + 6)) y.2 z.2 ∧ y.2.length ≤ 3 ∧
      ∃ top rest, z.2 = ⟨[], [top], false⟩ :: rest ∧ Upto top z.1 := by
  have L := H.law k k0 kM
  have en : pieces.length / x.length = n := by rw [lp, Nat.mul_div_cancel _ (by omega)]
  unfold adders
  rw [← hx.length_eq, ← hp.length_eq, en]
  refine L.bind (L.along _ (across t n) (fun c' (a : B × ℕ) (b : ℕ × ℕ) => R k c' a.1 b.1 ∧ a.2 = b.2 ∧ a.2 < x.length ∧ b.1 ≤ ρ)
    (fun i c' (y : List B × List P) (z : List ℕ × List ℕ) => List.Forall₂ (R k c') pieces t ∧ List.Forall₂ (R k c') y.1 z.1 ∧ List.Forall₂ (Q k c') y.2 z.2 ∧
      y.2.length = i ∧ y.1.length ≤ n + 1 ∧ (0 < i → 1 ≤ y.1.length) ∧ Upto (ρ + i) z.1 ∧ ∀ e ∈ z.2, ∃ a ∈ z.1, e ≤ a) 60 6
    (fun e p => ⟨L.lasts e p.1, p.2⟩) ?_ x.zipIdx s.zipIdx 0 c m _ (v, []) (by simp; omega) h (by simp; omega) ?_
    ⟨hp, hu, .nil, rfl, by simp; omega, by omega, uv, by simp⟩) fun c1 r u1 e1 ⟨_, p1, p2, p3, p4, p5, p6, p7⟩ => ?_
  · rintro i c' m' y z ⟨a, j⟩ ⟨b, _⟩ i6 hs hm' ⟨a1, rfl, a3, a4⟩ ⟨p0, p1, p2, p3, p4, -, p6, p7⟩
    have lt : ((pieces.drop (n * j)).take n).length = n := by
      have : n * (j + 1) ≤ n * x.length := Nat.mul_le_mul_left n a3
      rw [List.length_take, List.length_drop, lp]; rw [Nat.mul_succ] at this; omega
    refine .map (L.weak (addColumn_tr (ρ := ρ + i) H k0 kM hs hm' (List.rel_append (List.forall₂_take _ (List.forall₂_drop _ p0)) p1) a1
      (by rw [List.length_append, lt]; omega) (fun w hw => (List.mem_append.1 hw).elim
        (fun q => (ut w (List.mem_of_mem_drop (List.mem_of_mem_take q))).trans (by omega)) (p6 w)) (by omega) (by omega)) le_rfl
      fun c2 w e ⟨⟨q1, q2⟩, q3, q4, q5, q6⟩ => ⟨L.all e p0, q1, snoc_rel (p2.imp fun _ _ => H.shown e) q2, by simp [p3], ?_, fun _ => q3.1, q4, fun d hd => ?_⟩)
    · rw [List.length_append, lt] at q3; dsimp only; omega
    · obtain ⟨z', hz', le⟩ := q6
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨a', ha', le'⟩ := p7 d hd
        exact ⟨z', hz', le'.trans ((q5 a' (List.mem_append_right _ ha')).trans le)⟩
      · exact ⟨z', hz', List.mem_singleton.1 hd ▸ le⟩
  · refine List.forall₂_iff_get.2 ⟨by simpa using hx.length_eq, fun i h1 h2 => ?_⟩
    simp only [List.length_zipIdx] at h1 h2
    simpa using ⟨(List.forall₂_iff_get.1 hx).2 i h1 h2, h1, us _ (List.getElem_mem h2)⟩
  simp only [List.length_zipIdx, Nat.zero_add] at u1 p3 p5 p6
  refine L.bind (column_tr (ρ := ρ + 6) H k0 kM u1 (by omega) p1 ⟨p5 (by omega), by omega⟩ (upto_mono p6 (by omega))) fun c2 top u2 e2 ⟨q1, q2, q3, q4, _⟩ => ?_
  exact L.ret u2 (by omega) ⟨p2.imp fun _ _ => H.shown e2, p3, .cons ⟨⟨⟨.nil, .cons q1.1 .nil, rfl⟩, by simp, fun x hx => List.mem_singleton.1 hx ▸ q1.2⟩, by simp [Form.Small],
    .inr (by simp)⟩ q2, by simp only [List.length_cons]; omega, _, _, rfl, fun e he => let ⟨a, ha, le⟩ := p7 e he; le.trans (q4 a ha)⟩

end Refine.Frazil.Joined.Depth
