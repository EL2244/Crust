import TCB.Claim
/-! # Small facts about the definitions that give the claims their form -/
namespace PQ.Form
open NistP.Edge Top

/-- The registers that a routine preserves are those of the calling conventions. -/
theorem preserved : ∀ a64, let g : Sig := { a64, params := [], mx := false }
    (g.saved ++ g.fixed).Perm (if a64 then Isa.A64.calleeSaved else Isa.calleeSaved) := by
  decide

/-- Signatures whose meaning on the machine would differ from that in C. -/
theorem unwise : ∀ g ∈ ([
    { a64 := false, params := .replicate 7 (.word true) }, { a64 := true, params := .replicate 9 (.word true) },
    { a64 := false, params := [], stack := 4 }, { a64 := false, params := [], stack := 520 },
    { a64 := false, params := [.input 8 128] }, { a64 := false, params := [.input 8 0] },
    { a64 := false, params := [.buffer 16 1 [(4, 16)] [] [] false] }, { a64 := false, params := [.buffer 16 1 [] [(0, 4)] [] false] },
    { a64 := false, params := [.buffer 8 1 [] [] [(0, 16)] false] }, { a64 := false, params := [.buffer 16 1 [(8, 0)] [] [] false] },
    { a64 := false, params := [.pointers 8 8 [] false 0 1 (0, 8), .pointers 8 8 [] false 0 1 (0, 8)] },
    { a64 := false, params := [.pointers 8 8 [] false 0 2 (0, 8)] }, { a64 := false, params := [.pointers 16 8 [] false 4 1 (0, 8)] },
    { a64 := false, params := [.pointers 8 8 [] false 0 1 (4, 8)] }, { a64 := false, params := [.pointers 16 8 [(8, 24)] false 0 1 (0, 8)] },
    { a64 := false, params := [.pointers 8 128 [] false 0 1 (0, 8)] }] : List Sig), g.wordwise = false := by
  decide

/-- The stand-ins show none of their inputs, so their routines may show none. -/
theorem unseen {a64 s τ step size P C i} : (aims a64 s τ step size []).seen i = [] ∧ (aims a64 s τ step size [.scratch 4096]).seen i = [] ∧
    (readies a64 s P C).seen i = [] ∧ (readied P C).seen i = [] := by
  have h {l : List Bool} (h : l.all (!·) = true) : ((i.zip l).filter (·.2)).map (·.1) ++ [] = [] := by
    rw [List.append_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    exact fun x hx => by simpa using List.all_eq_true.1 h _ (List.of_mem_zip hx).2
  exact ⟨h rfl, h rfl, h rfl, h rfl⟩

/-- The library function sees both strings, and tells equal from unequal. -/
theorem compares {n a b s} : (memcmp n).seen [a, b] = [a, b] ∧ ((memcmp n).post [a, b] [s] → (Spec.Keccak.little s = 0 ↔ a = b)) := ⟨rfl, id⟩

/-- Strings of every length are admitted, and nothing else in the signature varies. -/
theorem lengths (n : Nat) : Like { a64 := false, params := [.output 8, .free] } { a64 := false, params := [.output 8, .input n] } ∧
    ¬Like { a64 := false, params := [.output 8, .free] } { a64 := false, params := [.output 16, .input n] } :=
  ⟨⟨rfl, rfl, by simpa [isFree, Param.free, Param.output] using ⟨n, rfl⟩⟩, fun h => by simpa [isFree, Param.output] using h.2.2 (.output 8, .output 16) (.head _)⟩

def copies : Program := ⟨[("f", ⟨3, 3, calling "fastpq_edge_copy_avx2" [.get 0, .get 1, .get 2]⟩)], []⟩
def points : Program := ⟨[("f", ⟨3, 3, calling "fastpq_dsa_aim44_avx2" [.get 0, .get 1, .get 2]⟩)], []⟩

/-- A stand-in that is called needs its routine. -/
theorem unbacked {api} : ¬Build.Proved ⟨false, [], copies⟩ api ∧ ¬Build.Proved ⟨false, [], points⟩ api := by
  have a : ("fastpq_edge_copy_avx2", Kind.copy false) ∈ called copies := List.mem_filter.2 ⟨.head _, by decide⟩
  have b : ("fastpq_dsa_aim44_avx2", Kind.aim 39) ∈ called points := List.mem_filter.2 ⟨.tail _ (.tail _ (.head _)), by decide⟩
  exact ⟨fun ⟨_, _, _, _, h, _⟩ => (nomatch (h _ a).2), fun ⟨_, _, _, _, h, _⟩ => nomatch h _ b⟩

/-- A routine of the other architecture backs nothing. -/
theorem mismatched {asm text f μ} (h : μ.sig.a64 = true) : ¬Build.Has ⟨false, asm, text⟩ f μ := fun k => nomatch h.symm.trans k.1

/-- Programs that would escape the stand-ins. -/
theorem mixed : ∀ P ∈ ([⟨[("fastpq_edge_copy_avx2", ⟨0, 0, .unset⟩)], []⟩, ⟨[("memcmp", ⟨0, 0, .unset⟩)], []⟩,
    ⟨[("f", ⟨0, 0, calling "spoil" []⟩)], []⟩, ⟨[("f", ⟨0, 0, calling "verify_c" []⟩)], []⟩,
    ⟨[], [(8, [.val 8 (.fn "fastpq_edge_copy_avx2")])]⟩] : List Program), ¬Separate P := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl) h
  · exact (h.1 _ (.head _)).1 (List.mem_append_right _ (.head _))
  · exact (h.1 _ (.head _)).1 (by simp [reserved])
  · exact absurd (h.1 _ (.head _)).2.1 (by decide)
  · exact absurd (h.1 _ (.head _)).2.2 (by decide)
  · exact h.2 _ (.head _) _ _ (.head _)

end PQ.Form
