import LedgerRules.SortGridBuiltSlot
/-! L0 and the anchor's block, for every coalition, the pool too: lifts over empty blocks and cuts are in (relFn for plain0). -/
namespace LedgerRules.Priv.TallyMatch
theorem hk_block {g dc C x y} (D : DOk g) (a : corBase g dc x = true) (b : corBase g dc y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    (n : (noAsk g C x && relFn g C dc x x) = true) (n' : (noAsk g C y && relFn g C dc y y) = true)
    (h : LeakEq (leakBaseAnd .ancBlock dc C x) (leakBaseAnd .ancBlock dc C y)) : HK g C x y := by
  obtain ⟨_, B, h⟩ := dm_number h
  simp only [Bool.and_eq_true] at n n'
  have z : ∀ {x}, noAsk g C x = true → (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = List.replicate x.length none := fun {x} n => by
    refine List.eq_replicate_iff.2 ⟨?_, List.forall_mem_map.2 fun z u => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 n z u)⟩
    have := run_h g x.reverse; have := run_len g x.reverse; simp_all [zs]
  exact hk_of_R D (cor_ex a _).1 (cor_ex b _).1 hb B h n.2 n'.2 (cor_ex a _).2 (cor_ex b _).2
    (by rw [z n.1, z n'.1, show x.length = y.length by simpa using congrArg List.length hb])
end LedgerRules.Priv.TallyMatch
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
namespace LedgerRules.Sort
def inBlock (g : CoreLeakView.Dial) (dc : AllowedLeakage.Decl) (C : List Role) (x : List Ev) : Bool := inPool g x && decl g dc x && (noAsk g C x && relFn g C dc x x)
abbrev atB (g : CoreLeakView.Dial) (dc : AllowedLeakage.Decl) (C : List Role) : Leak := fun C' => if C' = C then leakBaseAnd .ancBlock dc C else leakK g C'
theorem block_hk {P : Par} {two R dc C} (ow : P.own = false) (C' x y) (a : inBlock (dialOf P two R) dc C x = true) (b : inBlock (dialOf P two R) dc C y = true)
    (hb : x.map PostAnswers.hbit = y.map PostAnswers.hbit) (l : LeakEq (atB (dialOf P two R) dc C C' x) (atB (dialOf P two R) dc C C' y)) : HK (dialOf P two R) C' x y := by
  have an := @Bool.and_eq_true_iff; have mx := P.MAX.toNat_lt
  by_cases e : C' = C
  · subst e; rw [show atB _ dc C' C' = _ from if_pos rfl] at l
    exact hk_block ⟨rfl, rfl, fun _ => rfl⟩ (cor_of_decl mx ow (an.1 (an.1 a).1).2) (cor_of_decl mx ow (an.1 (an.1 b).1).2) hb (an.1 a).2 (an.1 b).2 l
  · rw [show atB _ dc C C' = _ from if_neg e] at l; exact kk_of_iso ⟨rfl, rfl, fun _ => rfl⟩ l
theorem block {P two} (d : Dials P two) (R em mde) [Lives P two R] (ow : P.own = false) (dc a C) :
    Cores P two R em mde (inBlock (dialOf P two R) dc C) (leakBaseAnd .ancBlock dc) a C := by
  have an := @Bool.and_eq_true_iff
  have t := (twins_Q R d.ok d.vt d.lag d.win mde).sub (B := inBlock (dialOf P two R) dc C) fun x h => (an.1 (an.1 h).1).1
  have k := fun C' x y a b n => block_hk ow C' x y a b (hbit_pasv (t.cls x a).2.2 (t.cls y b).2.2 n)
  have h : All (design P two R) mde _ _ := ⟨t.law (dial_ok d.ok d.vt R) k, t.whole (dial_ok d.ok d.vt R) k⟩
  have e : atB (dialOf P two R) dc C C = leakBaseAnd .ancBlock dc C := if_pos rfl
  have r := all_rej d R em mde h
  exact ⟨((all d R mde h).at a C).leak e, (r.1.at a C).leak e, (r.2 a C).leak e⟩
end LedgerRules.Sort
namespace LedgerRules.QuadSorting
theorem block {P : Par} {two d m R} (em) (h : P.QuadOk two false d m R) [Flo P (hQuad P two false d m R)] (mde) (ow : P.own = false) (dc a C) :
    Cores P two d m R em (All · mde · (leakBaseAnd .ancBlock dc) a C) C (LedgerRules.Sort.inBlock (dialOf P two R) dc C) := by
  have an := @Bool.and_eq_true_iff
  have k := honest em h mde a C (.inl rfl) (B := LedgerRules.Sort.inBlock (dialOf P two R) dc C) (fun x b => (an.1 (an.1 b).1).1) (LedgerRules.Sort.block_hk ow)
  have e : LedgerRules.Sort.atB (dialOf P two R) dc C C = leakBaseAnd .ancBlock dc C := if_pos rfl
  exact ⟨k.1.leak e, k.2.1.leak e, k.2.2.leak e⟩
end LedgerRules.QuadSorting
#print axioms LedgerRules.Sort.block
#print axioms LedgerRules.QuadSorting.block
