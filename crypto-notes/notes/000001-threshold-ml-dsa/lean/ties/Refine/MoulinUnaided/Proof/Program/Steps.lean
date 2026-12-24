import Refine.MoulinUnaided.Proof.Program.Meaning
import Refine.MoulinUnaided.Proof.Program.Cells
/-! # Steps that open nothing, on the formulas that vectors mean -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable {V : View} {R : Run} {p p' : program.Program} {ls ms : List Lab} {h c d n : ℕ} {u v : program.Wires} {X Y : ℕ → Lin}

theorem Go.st0 (g : Go V R p p' ls [] h c d) : St V R p' ls h (c + d) := by simpa using g.st
theorem Go.of {c'} (l : Later R p p') (s : St V R p' (ls ++ ms) h c') (hc : c' ≤ c + d) : Go V R p p' ls ms h c d := ⟨l, s.weaken hc⟩
theorem Go.of0 {c'} (l : Later R p p') (s : St V R p' ls h c') (hc : c' ≤ c + d) : Go V R p p' ls [] h c d :=
  .of l (by simpa using s) hc
theorem Fps.push {l : List U64} {x : ℕ → Fp} {w} (a : Fps l n x) (hw : Word w (x n)) : Fps (l ++ [w]) (n + 1) x := by
  refine ⟨by simp [a.1], fun i hi => ?_⟩
  by_cases e : i = n
  · subst e
    rw [show (l ++ [w])[i]! = w by rw [← a.1]; simp]; exact hw
  · rw [prefix_get (List.prefix_append l [w]) (by rw [a.1]; omega)]; exact a.2 i (by omega)
theorem Means.ext (a : Means V R p u n X) (e : ∀ i < n, X i = Y i) : Means V R p u n Y := a.congr fun i hi => by rw [e i hi]
/-- The list holds n wires, which mean X. If rdy, none waits. -/
def Wired (V : View) (R : Run) (p : program.Program) (l : List U32) (n : ℕ) (X : ℕ → Lin) (rdy : Prop) : Prop :=
  l.length = n ∧ ∀ i < n, IsL V R p l[i]! (X i) ∧ (rdy → Rdy p l[i]!.val)
theorem Wired.nil {rdy} : Wired V R p [] 0 X rdy := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Wired.push {l rdy w} (a : Wired V R p l n X rdy) (hw : IsL V R p w (X n) ∧ (rdy → Rdy p w.val)) :
    Wired V R p (l ++ [w]) (n + 1) X rdy := by
  refine ⟨by simp [a.1], fun i hi => ?_⟩
  by_cases e : i = n
  · subst e
    rw [show (l ++ [w])[i]! = w by rw [← a.1]; simp]; exact hw
  · rw [prefix_get (List.prefix_append l [w]) (by rw [a.1]; omega)]; exact a.2 i (by omega)
theorem Wired.mono {l rdy} (a : Wired V R p l n X rdy) (e : Later R p p') : Wired V R p' l n X rdy :=
  ⟨a.1, fun i hi => ⟨(a.2 i hi).1.mono e, fun r => e.rdy _ (a.2 i hi).1.1 ((a.2 i hi).2 r)⟩⟩
theorem At.wired {a rdy} {l : List U32} (b : At p u n a) (w : Wired V R p l n X rdy) (e : ∀ i < n, a i = l[i]!.val) :
    Means V R p u n X ∧ (rdy → Rdys p u) :=
  ⟨b.has fun i hi => by rw [e i hi]; exact (w.2 i hi).1.2, fun r i hi => by
    rw [b.len] at hi; rw [b.wire i hi, e i hi]; exact (w.2 i hi).2 r⟩

theorem branch_ok {α ε : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) ⦃ r =>
    r = .Continue a ⦄ := spec.ret rfl
theorem branch_err {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) ⦃ r =>
    r = .Break (.Err e) ⦄ := spec.ret rfl
theorem residual_err {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame ε) (.Err e) ⦃ r => r = .Err e ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

variable [Ext]
theorem m_at (g : Formed R p) (a : Means V R p u n X) {i : Usize} (hi : i.val < n) :
    p.at u i ⦃ w => IsL V R p w (X i) ∧ (Rdys p u → Rdy p w.val) ⦄ :=
  spec_mono (at_spec g a.valid (a.len ▸ hi)) fun w ⟨e, lt⟩ =>
    ⟨⟨lt, e ▸ a.den i hi⟩, fun r => e ▸ r i (a.len ▸ hi)⟩
theorem m_slice (g : Formed R p) (a : Means V R p u n X) {s e : Usize} (hs : s.val ≤ e.val) (he : e.val ≤ n) :
    u.slice s e ⦃ r => Means V R p r (e.val - s.val) (fun i => X (s.val + i)) ∧ (Rdys p u → Rdys p r) ⦄ :=
  spec_mono (slice_spec g a.valid hs (a.len ▸ he)) fun r ⟨b, _⟩ => ⟨b.has fun i hi => a.den _ (by omega), fun y i hi => by
    rw [b.len] at hi; rw [b.wire i hi]; exact y _ (by rw [a.len]; omega)⟩
/-- A loop that pushes one wire for each number below n. -/
theorem wire_loop {β : Type} {rdy : Prop} (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) β))
    {b : Usize} (hb : b.val = n) {v : alloc.vec.Vec U32} (h0 : v.val = []) (out : alloc.vec.Vec U32 → β)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec U32), i.val < n → nextOf it = ok (some i, it') → v.val.length = i.val →
      body (it, v) ⦃ t => ∃ v' w, t = .cont (it', v') ∧ v'.val = v.val ++ [w] ∧ IsL V R p w (X i) ∧ (rdy → Rdy p w.val) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done (out v))) :
    loop body (⟨0#usize, b⟩, v) ⦃ y => ∃ v, y = out v ∧ Wired V R p v.val n X rdy ⦄ := by
  refine index_loop body (fun i v => Wired V R p v.val i X rdy) _ _ b v (by simp) (by simpa [h0] using Wired.nil) ?_ ?_
  · intro i it it' v hi e w
    exact spec_mono (hs i it it' v (hb ▸ hi) e w.1) fun t ⟨v', a, e1, e2, ha⟩ => ⟨v', e1, e2 ▸ w.push ha⟩
  · intro it it' v e w
    rw [hd it it' v e]; exact spec.ret ⟨_, rfl, v, rfl, hb ▸ w⟩

variable (s : St V R p ls h c)
include s
theorem m_list {l : Slice U32} {rdy} (w : Wired V R p l.val n X rdy) (hc : c + (n + 1) < 2 ^ 31) :
    p.list l ⦃ y => Go V R p y.2 ls [] h c (n + 1) ∧ Means V R y.2 y.1 n X ∧ (rdy → Rdys y.2 y.1) ⦄ := by
  refine spec_mono (list_spec s.good (fun a ha => ?_) (s.room (w.1 ▸ hc))) fun y ⟨q, b⟩ => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := (w.2 i (w.1 ▸ hi)).1.1; rwa [getElem!_pos l.val i hi] at this
  · rw [w.1] at q b
    exact ⟨s.quiet q, b.wired (w.mono q.toLater) fun _ _ => rfl⟩
theorem m_combine {a b : U64} {x y : Fp} (hu : Means V R p u n X) (hv : Means V R p v n Y) (ha : Word a x) (hb : Word b y)
    (hc : c + (n + 3) < 2 ^ 31) : p.combine u a v b ⦃ r => Go V R p r.2 ls [] h c (n + 3) ∧
      Means V R r.2 r.1 n (fun i => x • X i + y • Y i) ∧ (Rdys p u → Rdys p v → Rdys r.2 r.1) ⦄ :=
  spec_mono (combine_spec s.good hu hv ha hb (s.room hc)) fun r ⟨q, b, y⟩ =>
    ⟨s.quiet q, b.congr fun i _ => by rw [map_add, map_smul, map_smul], y⟩
theorem m_map {m : maps.Map} (hu : Means V R p u n X) (hm : Fits m n) (hc : c + (n + 2) < 2 ^ 31) :
    p.map u m ⦃ r => Go V R p r.2 ls [] h c (n + 2) ∧
      Means V R r.2 r.1 n (fun i => ∑ j ∈ range n, mat m i j • X j) ∧ (Rdys p u → Rdys r.2 r.1) ⦄ :=
  spec_mono (map_spec s.good hu hm (s.room hc)) fun r ⟨q, b, y⟩ =>
    ⟨s.quiet q, b.congr fun i _ => by simp only [map_sum, map_smul], y⟩
theorem m_lanes {inputs : Slice program.Input} {m top : ℕ} (hm : inputs.val.length = m) (pos : 0 < m) {F : ℕ → ℕ → Fp}
    {Z : ℕ → ℕ → Lin} (ht : top ≤ p.count.val)
    (a : ∀ j < m, Means V R p inputs.val[j]!.wires n (Z j) ∧ Scales R p inputs.val[j]!.factor top n (F j))
    (hc : c + (m + n + 1) < 2 ^ 31) : p.lanes inputs ⦃ r => Go V R p r.2 ls [] h c (m + n + 1) ∧
      Means V R r.2 r.1 n (fun i => ∑ j ∈ range m, F j i • Z j i) ∧
      (top ≤ p.values.val.length → (∀ j < m, Rdys p inputs.val[j]!.wires) → Rdys r.2 r.1) ⦄ :=
  spec_mono (lanes_spec s.good hm pos ht a (s.room hc)) fun r ⟨q, b, _, _, y⟩ =>
    ⟨s.quiet q, b.congr fun i _ => by simp only [map_sum, map_smul], y⟩
theorem m_sum {terms : Slice program.Term} {x : ℕ → Fp} (hn : terms.val.length = n)
    (a : ∀ i < n, Word terms.val[i]!.factor (x i) ∧ IsL V R p terms.val[i]!.wire (X i)) (hc : c + (n + 2) < 2 ^ 31) :
    p.sum terms ⦃ r => Go V R p r.2 ls [] h c (n + 2) ∧ IsL V R r.2 r.1 (∑ i ∈ range n, x i • X i) ∧
      ((∀ i < n, Rdy p terms.val[i]!.wire.val) → Rdy r.2 r.1.val) ⦄ :=
  spec_mono (sum_spec s.good hn a (s.room hc)) fun r ⟨q, b, _, y⟩ =>
    ⟨s.quiet q, ⟨b.1, by rw [b.2]; simp only [map_sum, map_smul]⟩, y⟩
/-- One vector times a number. -/
theorem m_scale {f : program.Factor} {x : Fp} (hu : Means V R p u n X) (hf : Scales R p f 0 n fun _ => x)
    {inputs : Slice program.Input} (hi : inputs.val = [⟨u, f⟩]) (hc : c + (n + 2) < 2 ^ 31) :
    p.lanes inputs ⦃ r => Go V R p r.2 ls [] h c (n + 2) ∧ Means V R r.2 r.1 n (fun i => x • X i) ∧ (Rdys p u → Rdys r.2 r.1) ⦄ := by
  refine spec_mono (m_lanes s (m := 1) (top := 0) (F := fun _ _ => x) (Z := fun _ => X) (by rw [hi]; rfl) one_pos (Nat.zero_le _)
    (fun j hj => ?_) (by omega)) fun r ⟨g, b, y⟩ => ⟨g.weaken (by omega), b.ext fun i _ => by simp, fun z => y (Nat.zero_le _) fun j hj => ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [hi]; exact ⟨hu, hf⟩
  · obtain rfl : j = 0 := by omega
    rw [hi]; exact z
/-- Three vectors in a row. -/
theorem m_concat {w : program.Wires} {Z : ℕ → Lin} {n' n'' : ℕ} (hu : Means V R p u n X) (hv : Means V R p v n' Y)
    (hw : Means V R p w n'' Z) {parts : Slice program.Wires} (hp : parts.val = [u, v, w] ∨ n'' = 0 ∧ parts.val = [u, v])
    (hc : c + (n + n' + n'' + 1) < 2 ^ 31) : p.concat parts ⦃ r => Go V R p r.2 ls [] h c (n + n' + n'' + 1) ∧
      Means V R r.2 r.1 (n + n' + n'') (fun i => if i < n then X i else if i < n + n' then Y (i - n) else Z (i - n - n')) ∧
      (Rdys p u → Rdys p v → Rdys p w → Rdys r.2 r.1) ⦄ := by
  have e : parts.val.flatMap (wiresOf p) = wiresOf p u ++ (wiresOf p v ++ wiresOf p w) := by
    rcases hp with hp | ⟨z, hp⟩ <;> rw [hp]
    · simp
    · simp [wiresOf, hw.len, z]
  have l (a : program.Wires) : (wiresOf p a).length = a.len.val := by simp [wiresOf]
  have at' (a : program.Wires) {i} (hi : i < a.len.val) : (wiresOf p a)[i]! = wireAt p a i := by
    rw [getElem!_pos _ _ (by rw [l]; exact hi)]; simp [wiresOf]
  have get (i) (hi : i < n + n' + n'') : (parts.val.flatMap (wiresOf p))[i]! =
      if i < n then wireAt p u i else if i < n + n' then wireAt p v (i - n) else wireAt p w (i - n - n') := by
    rw [e]
    split_ifs with h1 h2
    · rw [prefix_get (List.prefix_append _ _) (by rw [l, hu.len]; exact h1), at' u (hu.len ▸ h1)]
    · conv_lhs => rw [show i = (wiresOf p u).length + (i - n) by rw [l, hu.len]; omega]
      rw [append_at _ _ (by rw [List.length_append, l, l, hv.len]; omega),
        prefix_get (List.prefix_append _ _) (by rw [l, hv.len]; omega), at' v (by rw [hv.len]; omega)]
    · conv_lhs => rw [show i = (wiresOf p u).length + ((wiresOf p v).length + (i - n - n')) by rw [l, l, hu.len, hv.len]; omega]
      rw [append_at _ _ (by rw [List.length_append, l, l, hv.len, hw.len]; omega),
        append_at _ _ (by rw [l, hw.len]; omega), at' w (by rw [hw.len]; omega)]
  refine spec_mono (concat_spec s.good (n := n + n' + n'') (fun a ha => ?_)
    (by rw [e]; simp only [List.length_append, l, hu.len, hv.len, hw.len]; omega) (s.room hc)) fun r ⟨q, b⟩ =>
      ⟨s.quiet q, b.has fun i hi => ?_, fun ru rv rw' i hi => ?_⟩
  · rcases hp with hp | ⟨-, hp⟩ <;> rw [hp] at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | rfl | rfl
      exacts [hu.valid, hv.valid, hw.valid]
    · rcases ha with rfl | rfl
      exacts [hu.valid, hv.valid]
  · rw [get i hi]
    beta_reduce
    split_ifs
    · rw [q.den _ (hu.valid.below _ (by rw [hu.len]; omega)), hu.den _ (by omega)]
    · rw [q.den _ (hv.valid.below _ (by rw [hv.len]; omega)), hv.den _ (by omega)]
    · rw [q.den _ (hw.valid.below _ (by rw [hw.len]; omega)), hw.den _ (by omega)]
  · rw [b.len] at hi
    rw [b.wire i hi, get i hi]
    split_ifs
    · exact q.rdy _ (hu.valid.below _ (by rw [hu.len]; omega)) (ru _ (by rw [hu.len]; omega))
    · exact q.rdy _ (hv.valid.below _ (by rw [hv.len]; omega)) (rv _ (by rw [hv.len]; omega))
    · exact q.rdy _ (hw.valid.below _ (by rw [hw.len]; omega)) (rw' _ (by rw [hw.len]; omega))
omit [moulin_unaided.Ext] in
/-- The value of a label that has returned. -/
theorem St.value (T : Told V R) (hp : ls <+: plan V) {j l} (hj : ls[j]? = some l) (back : j < h) :
    (shownOf V.k).length + j < p.values.val.length ∧ R.vals ((shownOf V.k).length + j) = V.sh l := by
  refine ⟨by rw [s.heard]; omega, T.sh j l ?_⟩
  obtain ⟨t, e⟩ := hp
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
end Refine.MoulinUnaided.Prog
