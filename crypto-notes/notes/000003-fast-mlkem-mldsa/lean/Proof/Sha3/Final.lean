import Proof.Sha3.Steady
import Proof.Top.Hashing
/-! # The claim for a target -/
namespace PQ.Sha3
open NistP.Edge PQ.Top

def Pair.checks (N : Pair) (z : Nat × List Init) (t : String) (P : Program) : Bool :=
  ((N.part z).funcs.all (fun x => P.funcs.lookup x.1 == some x.2) && (N.part z).data.zipIdx.all fun x => P.data[x.2]? == some x.1) &&
  (N.part z).has loops N.name id && z.2.flatMap Init.cells == bytes (.replicate 136 0) &&
  [N.a, N.b].all (fun f => P.funcs.lookup f == none && (N.part z).funcs.lookup f == none) && (N.a != N.b && (N.a != "keccak_one" && N.b != "keccak_one")) &&
  (P.funcs.lookup "keccak_one" == some ⟨1, 1, text.keccak_one.body.rename N.name id⟩ && (N.part z).funcs.lookup "keccak_one" == none) &&
  P.funcs.lookup ("fastpq_sha3_absorb_" ++ t) == some text.fastpq_sha3_absorb &&
  P.funcs.lookup ("fastpq_sha3_squeeze_" ++ t) == some text.fastpq_sha3_squeeze

theorem Pair.formed {B : Build} {N : Pair} {P C} (ne : N.a ≠ N.b)
    (has : ∀ n, 1 ≤ n ∧ n ≤ 12 → B.Has N.a ((Common.one N.a64 17 n).meaning N.stack) ∧ B.Has N.b ((Common.one N.a64 21 n).meaning N.stack)) :
    B.Formed P C (@Pair.Routines · N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro π f μ ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(@Common.meaning · N.stack (.one N.a64 17 n)), rfl, fun _ => ⟨n, hn, .inl ⟨rfl, rfl⟩⟩, (Common.formed _ (by simp [Common.brief]; omega)).imp_right (⟨·, (has n hn).1⟩)⟩
    · exact ⟨(@Common.meaning · N.stack (.one N.a64 21 n)), rfl, fun _ => ⟨n, hn, .inr ⟨rfl, rfl⟩⟩, (Common.formed _ (by simp [Common.brief]; omega)).imp_right (⟨·, (has n hn).2⟩)⟩
  · rintro f μ ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.inl (has n hn).1, .inl (has n hn).2]
  · rintro f μ ⟨n, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
      exact ⟨Common.total _ rfl, by simp [Common.meaning, onWords, Keccak.oneSig, Sig.tidy, Param.both, Param.input, spansApart]⟩
  · rintro π f μ μ' m m' args ⟨n, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨n', -, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩ a b
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl

theorem formed {B : Build} {N : Pair} {z t l} (P C) (c : N.checks z t (linked B.text) = true)
    (quiet : ∀ X, Tame X [N.a, N.b, "keccak_one"] [] → ∀ e ∈ [("absorb_at", ([] : List Nat)), ("squeeze_at", [])], Quiet (N.part z) X e.1 e.2 [N.a, N.b, "keccak_one"])
    (ha : N.a64 = B.a64) (hs : N.stack ≤ 512 ∧ N.stack % 8 = 0) (h1 : (N.a, Family.absorbs N.a64 N.stack 17) ∈ l) (h2 : (N.b, Family.absorbs N.a64 N.stack 21) ∈ l)
    (acts : ∀ e ∈ callsOf l, ∃ p ∈ B.asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2)) :
    B.Formed P C (@Pair.Routines · N) ∧ Blind (linked B.text) (@Pair.Routines · N) fun _ : Perm => api Stands t := by
  simp only [Pair.checks, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_cons, List.all_nil, and_true] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4, c5⟩, ne⟩, one⟩, c6⟩, c7⟩ := c
  have I : N.In z t (linked B.text) := ⟨.of_check (by simpa using c1), .of_check c2, c3, ⟨c4.1, c5.1, c4.2, c5.2⟩, ne, one, c6, c7, quiet⟩
  have has {f r n} (k : (f, Family.absorbs N.a64 N.stack r) ∈ l) (hn : 1 ≤ n ∧ n ≤ 12) : B.Has f ((Common.one N.a64 r n).meaning N.stack) := by
    refine ⟨ha, ?_, acts (f, .one N.a64 r n, N.stack) (List.mem_flatMap.2 ⟨_, k, List.mem_map.2 ⟨_, List.mem_map.2 ⟨n, ?_, rfl⟩, rfl⟩⟩)⟩
    · simp [Common.meaning, onWords, Keccak.oneSig, Sig.wordwise, Param.both, Param.input, hs]; split <;> simp
    · exact (by decide : ∀ n < 13, 1 ≤ n → n ∈ Keccak.counts) n (by omega) hn.1
  exact ⟨Pair.formed ne.1 fun n hn => ⟨has h1 hn, has h2 hn⟩, blind I⟩

theorem proved {B : Build} {N : Pair} {z t P C l} (c : N.checks z t (linked B.text) = true)
    (quiet : ∀ X, Tame X [N.a, N.b, "keccak_one"] [] → ∀ e ∈ [("absorb_at", ([] : List Nat)), ("squeeze_at", [])], Quiet (N.part z) X e.1 e.2 [N.a, N.b, "keccak_one"])
    (ha : N.a64 = B.a64) (hs : N.stack ≤ 512 ∧ N.stack % 8 = 0) (h1 : (N.a, Family.absorbs N.a64 N.stack 17) ∈ l) (h2 : (N.b, Family.absorbs N.a64 N.stack 21) ∈ l)
    (acts : ∀ e ∈ callsOf l, ∃ p ∈ B.asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2))
    (stands : ∀ e ∈ called B.text, B.Stands P C e.1 e.2) :
    ∃ Is, Proper Is ∧ B.Proved fun _ : Perm => api Is t :=
  have k := formed P C c quiet ha hs h1 h2 acts; ⟨@Stands, stands_proper, k.1.proved stands k.2⟩

end PQ.Sha3
