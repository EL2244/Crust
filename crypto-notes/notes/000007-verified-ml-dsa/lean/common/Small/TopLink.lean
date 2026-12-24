import Small.GlueEntry
import Small.TopImage
import Small.TopTwo
/-! What the checks give. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → K Unit))} {S : Source}
theorem checked_of {f : Nat} {q : Fn} {g : Frag} (h : D.frag f q = some g) :
    ∃ i, D.tbl f = some i ∧ ranked D.tbl i q = true ∧ Checked D.T D.image D.tbl i q g := by
  simp only [Data.frag, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, e, u, -, h⟩ := h
  obtain ⟨n, v, h, a, b, -, d⟩ := code_of h
  split at h
  case isFalse => cases h
  rename_i k
  rw [k.1] at a b d
  exact ⟨i, e, k.2, u.count, n, u.hints, a ▸ h, b, d⟩
theorem chain_of {c : Call} {s0 : State} {ins} (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : c.I = D.image) (h2 : Two D.T)
    {k count a : Nat} {L : Ops} (h : D.ops k count = some (a, L)) (hh : D.image.hooks.lookup a = none) : Chain c s0.mem a L := by
  obtain ⟨n, v, h, e, b, p, d⟩ := code_of h
  cases h
  have := hR.image.2
  rw [← e, ← hI, ← hT]
  exact chain_decodes hR.image.1 (hI ▸ unpack_lt _) (hT ▸ h2.ok) count (hI ▸ b) (hI ▸ hT ▸ d) (fun _ => hI ▸ hh)
    (p.imp (hT ▸ ·) (by omega))
theorem mem_of_lookup {β : Type} {l : List (Nat × β)} {k : Nat} {x : β} (h : l.lookup k = some x) : (k, x) ∈ l := by
  obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 h
  simp [e]
theorem hook_at (h : D.Ok vec S) {f a k : Nat} {d : Dom} {i : Info} (hk : D.hook f = some (a, d, k)) (hi : D.tbl f = some i) :
    i.at_ = a ∧ D.image.hooks.lookup a = some (d, k) ∧ a < D.image.bytes.length ∧ 24 + 16 * k ≤ i.room ∧ 1 ≤ i.cost := by
  have z := List.all_eq_true.1 h.hooks _ (mem_of_lookup hk)
  simp only [hi, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at z
  exact ⟨z.2.1.1, z.1.1.1.1.2, (length_unpack D.parts).symm ▸ z.1.2, z.2.1.2, z.2.2⟩
theorem hook_notOut (h : D.Ok vec S) {f : Nat} {x} (hk : D.hook f = some x) : isOut f = false := by
  have z := List.all_eq_true.1 h.hooks _ (mem_of_lookup hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at z
  exact z.1.1.1.2
/-- For the entry p and all procedures. -/
theorem linked_of (hS : S.Ok) (h : D.Ok vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) :
    Linked (D.cfg vec) (D.callee vec S) D.tbl D.image (p :: S.L.map (·.2)) := by
  have mem : ∀ q ∈ p :: S.L.map (·.2), ∃ x ∈ S.E ++ S.L, x.2 = q := fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨_, List.mem_append_left _ hp, rfl⟩
    · obtain ⟨x, a, b⟩ := List.mem_map.1 hq; exact ⟨x, List.mem_append_right _ a, b⟩
  refine ⟨fun k hk => ?_, fun p' hp' q hq => ?_, fun p' hp' x hx => ?_, fun p' hp' T hT => ?_⟩
  · have : isOut k = true := by revert k; decide
    simp only [Data.callee, this, if_true]
  · obtain ⟨x, hx, rfl⟩ := mem p' hp'
    obtain ⟨a, b⟩ := hS.calls x hx q hq
    have m := mem_of_lookup b
    refine ⟨List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, m, rfl⟩), fun e => ?_⟩
    obtain ⟨f1, f2, f3⟩ := h.fns _ (List.mem_append_right _ m)
    have fn : D.fn vec S (key q.head.name) = fnOf (D.cfg vec) q := by simp [Data.fn, Data.proc, a, b, e]
    simp only [Data.fnOk, fn] at f1 f2 f3
    cases k : fnOf (D.cfg vec) q with
    | none => simp [k, b, e] at f1
    | some f =>
      simp only [k, Bool.and_eq_true, Option.isSome_iff_exists] at f1
      obtain ⟨⟨g, k1⟩, -⟩ := f1
      obtain ⟨i, k2, k3, -⟩ := checked_of k1
      exact ⟨f, i, rfl, by simp [Data.callee, f2, f3, fn, k], k2, k3⟩
  · obtain ⟨y, hy, rfl⟩ := mem p' hp'
    obtain ⟨a, e⟩ := h.hashes y hy x hx
    simp [Data.callee, hook_notOut h e, e]
  · obtain ⟨y, hy, rfl⟩ := mem p' hp'
    exact table_of (h.tabs y (List.mem_append_left _ hy) T hT)
theorem gated_of (hS : S.Ok) (h : D.Ok vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) {c : Call} {s0 : State} {ins}
    (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : c.I = D.image) (hh : c.head = p.head) {g : Gate} {a : Nat} {L : Ops} {i : Info}
    (hg : D.gate p.head = some (g, a, L)) (hi : D.tbl (key p.head.name) = some i) (he : c.entry = a ∧ c.work = g.w + g.w')
    (h4 : c.lens.length = 4) :
    Gated c s0.mem g.w g.w' i L ∧ c.args.length - c.T.args.length = onStack D.T p.head := by
  have z := h.gates _ hp
  simp only [Data.gateOk, hi, hg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at z
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z1, z2⟩, -⟩, -⟩, z5⟩, z6⟩, z7⟩, z8⟩, z9⟩, -⟩, z11⟩, z12⟩, z13⟩ := z
  have ops : D.ops g.part g.count = some (a, L) := by
    simp only [Data.gate, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨_, -, _, e, k⟩ := hg
    cases k; exact e
  have ar : (9 ≤ c.args.length ∧ c.args.length ≤ 10 ∧ c.args.take 2 = [c.P.io, c.P.work]) ∧
      c.args.length = 2 + (p.head.params.map fun p => if p.size.isSome then 1 else 2).sum := by
    have s := (hS.entry _ hp).2.2.2
    have l4 : p.head.params.length = 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at s
      rcases s with s | s <;> simpa using congrArg List.length s
    unfold Call.args
    rw [hh]
    match c.P.arr, hR.lens.2.1, c.lens, h4, p.head.params, l4, s with
    | [_, _, _, _], _, [_, _, _, _], _, [_, _, _, _], _, s =>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, and_true] at s
      rcases s with ⟨s0, s1, s2, s3⟩ | ⟨s0, s1, s2, s3⟩ <;> simp [s0, s1, s2, s3]
  have pl : i.at_ ≤ c.I.bytes.length := by
    have f1 := (h.fns _ (List.mem_append_left _ hp)).1
    unfold Data.fnOk at f1
    split at f1
    · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at f1
      obtain ⟨⟨_, k1⟩, -⟩ := f1
      obtain ⟨i', k2, -, _, _, _, -, k3, -⟩ := checked_of k1
      rw [hi] at k2; cases k2
      rw [hI]; omega
    · simp [(hS.entry _ hp).1] at f1
  refine ⟨⟨hT ▸ h.two, ?_, he.1 ▸ chain_of hR hT hI h.two ops z2, pl, ar.1, ⟨he.2, z6, z7, z8, z5⟩, ?_⟩, ?_⟩
  · rw [ar.2, he.1, hT, hI]; exact z1
  · rw [hT, hI]; exact ⟨z9, z11, z12, z13⟩
  · rw [ar.2, hT]; rfl

end Small
