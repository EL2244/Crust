import Proof.Join.ActsPost
/-! # A routine that satisfies its contract on the machine satisfies it on the memory of C -/
namespace PQ.Join
open NistP.Edge Top

def chop {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | n :: r, l => l.take n :: chop r (l.drop n)

theorem chop_flatten {α : Type} : ∀ L : List (List α), chop (L.map (·.length)) L.flatten = L
  | [] => rfl
  | _ :: L => by simp [chop, chop_flatten L]

/-- The number of areas of an argument. -/
def areaCount : Param → Nat
  | .buffer .. => 1
  | .pointers _ _ _ _ _ n _ => n + 1
  | _ => 0

theorem Fit.chop {g m args L} (h : Fit g m args L) : chop (g.params.map areaCount) (g.touched m args) = events L := by
  rw [h.touched]
  refine Eq.trans (congrArg (Join.chop · _) ?_) (chop_flatten _)
  refine List.ext_getElem (by simp [events, h.count]) fun i h1 h2 => ?_
  obtain ⟨v, A, -, x, y⟩ := h.kind i _ (List.getElem?_eq_getElem (by simpa using h1))
  simp only [events, List.getElem_map, (List.getElem?_eq_some_iff.1 x).2, List.length_map]
  generalize g.params[i]'_ = a at y
  cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at y <;>
    first | (rw [← y.2]; rfl) | simp [← y, areaCount]

theorem count_public : ∀ {a : List Bytes} {b : List Bool}, a.length = b.length → ((a.zip b).filter (·.2)).length = b.count true
  | [], [], _ => rfl
  | _ :: _, x :: _, h => by cases x <;> simp [count_public (Nat.succ.inj h)]

theorem returns {p f μ} (h : Acts p f μ) (w : μ.sig.wordwise = true) :
    ∃ entry, p.labels.lookup f = some entry ∧
      ∃ T : Frame → List Event → List Bytes → List Isa.Core.Event, ∀ (ρ : Frame) m args s u seen,
        Covers μ m args → Sure μ m args seen → ρ.Calls μ.sig.a64 p m entry args s →
        ∃ r, Answer μ m args r ∧ ρ.Returns μ.sig.a64 p m u s (T ρ (μ.sig.touched m args) seen) r := by
  classical
  obtain ⟨entry, h1, h⟩ := h
  obtain ⟨k, w⟩ := wise w
  obtain ⟨T, h⟩ := Classical.skolem.1 fun env => (Classical.em _).elim
    (fun c => (h env c).imp fun _ x (_ : Isa.Core.Loaded env p) => x) fun c => ⟨fun _ _ _ => [], fun x => (c x).elim⟩
  let n := μ.sig.inPublic.count true
  refine ⟨entry, h1, fun ρ t seen => T ρ.env (bases ρ μ.sig k p.data.length (chop (μ.sig.params.map areaCount) t))
    (ρ.ret :: packed (seen.take n)) (seen.drop n), fun ρ m args s u seen ⟨fits, ⟨_, fill⟩, pre⟩ sure calls => ?_⟩
  obtain ⟨L, F⟩ := fit fits
  have S : Scene ρ μ.sig k p m entry args s L := ⟨w, F, calls⟩
  have fill := S.fills fill
  obtain ⟨s', y, run, post, ok, safe⟩ := h ρ.env calls.loaded _ _ s u S.layout S.base_lt S.pre (by simpa only [S.cut_words] using pre _ fill)
  simp only [S.cut_words, S.ret_at, S.public_words] at run ok safe
  have len := count_public (b := μ.sig.inPublic) (fill.1.symm.trans (by rw [← (F.ins 0).2.2.2, ← (F.ins 0).2.2.1]; simp))
  simp only [F.chop, ← sure _ fill, Meaning.seen]
  rw [List.take_left' (by rw [List.length_map, len]), List.drop_left' (by rw [List.length_map, len])]
  refine ⟨(if μ.sig.status then .int (s'.reg μ.sig.value).toNat else .unset, patch ρ m (μ.sig.Writes args) s'.mem),
    ⟨_, _, fill, ok, S.results post, ?_, by simp [patch], form_patch _ _ _ _, fun b o => ?_⟩,
    s', run, post.rip.trans S.ret_at, S.pointer_back post, fun l hl => ?_, ?_, S.holds post, form_patch _ _ _ _, fun e he => S.safe (safe e he)⟩
  · split
    · exact ⟨_, (s'.reg _).isLt, rfl⟩
    · rfl
  · rw [cell_patch]; split
    · exact .inr ⟨‹_ ∧ _›.1, _, rfl⟩
    · exact .inl rfl
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 hl
      refine Eq.trans (post.places (.reg l, .inp (μ.sig.size + i)) ?_) (S.saved_at e)
      simp only [Sig.contract, Sig.rest, List.mem_append, List.mem_cons]
      exact .inr (.inl (.inl (.inr (List.mem_map.2 ⟨(l, i), List.mem_zipIdx_iff_getElem?.2 e, rfl⟩))))
    · by_cases c : l ∈ μ.sig.fixed
      · exact post.regs l fun v hv => post_fixed hv c
      cases a : μ.sig.a64 <;> cases b : μ.sig.mx <;> simp only [Sig.fixed, Frame.abi, a, b, ite_true, ite_false, Bool.false_eq_true] at hl c <;>
        try exact (c hl).elim
      obtain rfl := List.mem_singleton.1 hl
      refine Eq.trans (post.places (.reg _, .c 0x1fbf) ?_) (calls.mxcsr a).symm
      simp [Sig.contract, Sig.rest, Sig.control, a, b]
  · split
    · exact .inr rfl
    · exact .inl rfl

end PQ.Join
