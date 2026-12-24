import RecursiveNode.StampCheckWords
import RecursiveNode.StampStatement
import RecursiveNode.JoinedDerivation
/-! The recursive design on bytes: nodePub and linked, checked objects give Ev.Ok, the premise of Ev.sound, unless a header is lost (LostHeader). -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits CompiledCircuits.FrameRows List
variable {I : Inst} {P : Par} {Hs : Hist} {g : RgPool} {Ver : W4 → Bytes → Option W4} {blk : Bool} {sg lk rr : W4 → W4 → Bool} {d : Nat} {alg : U}
theorem tabl_ver : ∀ l r t, tabl g Ver false l r = some t → ∀ f k, (f, some k) ∈ t → ∃ y, Ver f y = some k
  | f :: l, y :: r, _, h => by
    simp only [tabl, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, e, t, h, rfl⟩ := h
    intro f' k' m; cases m with
    | tail _ m => exact tabl_ver l r t h _ _ m
    | head => refine ⟨y, ?_⟩; unfold kwOf at e; split at e; · cases e
              simp only [Bool.false_eq_true, ite_false] at e; split at e <;> simp_all
  | [], _, _, h | _ :: _, [], _, h => by cases h; nofun
theorem look {t : List (W4 × Option W4)} {f k} (h : (t.lookup f).join = some k) : (f, some k) ∈ t := by
  obtain ⟨l, r, e, -⟩ := lookup_eq_some_iff.1 (Option.join_eq_some_iff.1 h); simp [e]
theorem msk_facts {o : Ops W4} {t} (v : Nat → VPub W4 U Bool) (s : Nat → SPub W4 U) : ∀ l : List Nat, let fs := l.flatMap fun j => [Fact.v (v j)] ++ [.s (s j)]
    msk o t ((fs.map (word o)).map fun c => o.H c.1 c.2) = (fs.map (word2 o fun y => (t.lookup (itemS (val o) y)).join)).map (hc o)
  | [] => rfl
  | j :: l => by
    refine congrArg (_ :: ·) (congr (congrArg _ ?_) (msk_facts v s l))
    simp only [word2, show o.H (word o (.s (s j))).1 (word o (.s (s j))).2 = itemS (val o) (s j) from rfl]; split <;> simp only [*] <;> rfl
/-- ex: for the digest that Vf accepts, the objects are checked, linked, have signed S files, and one shows the digest -/
theorem bytes_2 {sd ev Vf p t au} {l : List O2} (on : ∀ c, P.off c = false) (n : 16 < len2 g blk) (h : nodePub I.o P g Ver blk sd ev Vf p = some t) (v : ∀ f y k, Ver f y = some k → rr f k)
    (ex : ∀ i r z, Vf i r z ev → (∀ x ∈ l, GoodFrame I P Hs sg lk rr d alg g.ka x) ∧ Links (l.map (·.1)) ∧ Files I.o P Hs sg d alg au (l.flatMap (·.2.2)) ∧ ∃ y ∈ l.map (·.1), z = Leaf.d4 y.2 169) :
    let a := anc I.o p; let ws := opens I.o P p; LostHeader g.ka (len2 g blk, hdr2 I.o g blk a ws ev t) l ∨ (evOf I.o blk a ws t (l.flatMap (·.2.2)) au).Ok I.o P Hs sg lk rr d alg 4094 p := by
  simp only [nodePub, readTable, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Bool.and_eq_true, all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨x, -, h⟩, -⟩, one, c⟩ := h
  obtain ⟨e1, e2, e3, y, u, e⟩ := ex _ _ _ c
  refine (derivedHeader e1 e2 u (by rw [kx, ite_eq_right (by omega), ← fB_eq]; exact e)).imp_right fun z => ⟨z.1, e3, one, ?_, ?_, fun y k q => ?_⟩
  · have := z.2; rwa [show Leaf.d4 _ 6 = encW _ by simp [hdr2, Leaf.d4, Leaf.D.l]; rfl, I.real.de] at this
  · simp only [evOf, els2, opens, unit2, flatten_cons, flatten_nil, append_nil, map_map (l := p), Function.comp_def, Body.facts, on, Bool.false_eq_true, ite_false, msk_facts]; exact Subset.refl _
  · cases blk
    · exact .inl (let ⟨_, e⟩ := tabl_ver _ _ _ h _ _ (look q); v _ _ _ e)
    · exact .inr (mem_filterMap.2 ⟨_, look q, rfl⟩)
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_2
