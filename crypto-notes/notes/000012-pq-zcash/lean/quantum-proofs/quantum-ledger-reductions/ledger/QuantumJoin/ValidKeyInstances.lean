import QuantumJoin.KeyCallBits
import QuantumLedger.KeyStatements
import FlatLedger.RealWidthSpend
/-! The ledger with a key, on the deposit and spend at real widths of RealWidthSpend (toy hash, toy signer). -/
set_option linter.deprecated false
set_option maxRecDepth 4000
noncomputable section
namespace LedgerJoin.KeySpend
open FlatLedger FlatLedger.Par FlatLedger.Gate.OneCallLayout FlatLedger.SpendWidths LedgerJoin.KeyRoute

def es : List (En P) := [⟨⟨0, f true⟩, q true, w true⟩, ⟨⟨33280, f false⟩, q false, w false⟩]
theorem rels (b) : Rel (stmt V.ch (f b)) (q b) (w b) ∧ (w b).Rng (f b) := by
  obtain ⟨x, y⟩ := List.forall₂_cons.1 toyS.2.2.1
  cases b; exacts [(List.forall₂_cons.1 y).1, x]
theorem each {p : En P → Prop} (h : ∀ b, p ⟨⟨l b, f b⟩, q b, w b⟩) : ∀ e ∈ es, p e := fun e he => by
  rcases List.mem_pair.mp he with rfl | rfl
  exacts [h true, h false]
theorem item (b) : ((⟨l b, f b⟩, q b) : Key.Item P) ∈ V.items := by
  cases b; exacts [List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self]

/-- A chain with a real input meets Ctx. -/
theorem ctx_met : Key.Ctx V.len es (V.all [w true, w false]) V.short ∧ es[1].real 1 ∧ 1 < es[1].n := by
  refine ⟨⟨valid, clean.tr, each fun b => (rels b).1, each tie,
    fun a ha b hb e => (call a ha).eq (call b hb) fun i _ => congrArg (ex · _) e,
    each fun b j hj o a i v hc e => (cw b _ ?_).eq (call _ hc) fun i hi => congrFun e ⟨i + 1, show i + 1 < 456 by omega⟩, s1,
    each fun b c hc => List.mem_append_right _ (List.mem_flatMap.mpr ⟨(⟨l b, f b⟩, w b), ?_, hc⟩),
    each fun b c hc => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (f := (·.1)) (item b), hc⟩)))),
    each fun b c hc => List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, item b, hc⟩))⟩,
    rfl, (fn false).ge⟩
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [Wit.inCalls]⟩)
  · cases b; exacts [List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self]

/-- A length of ce that fits the encoded witness. -/
irreducible_def len : ℕ := code Z (Key.sw 2 (w false))
abbrev S := keyCall Z len
/-- The label of the spend, with its witness encrypted under ky. -/
def lab (ky : Bv 256) : Key.Label S :=
  (⟨V, fun u => (S.tg ky u.2.ν, S.cx (S.enc (Key.sw 2 (w false))) (S.pad ky u.2.ν)), fun _ _ => none⟩ : Key.KV S).label
    (⟨l false, f false⟩, q false)

/-- The hypotheses of witness_key_valid and of valid_key_witness hold together, for any key. -/
theorem key_met (ky) : (lab ky).Sound (fm Z) ∧ Rel (lab ky).x (lab ky).q (w false) ∧ (w false).Rng (lab ky).x.f ∧
    Key.KeyClause (lab ky) (w false) ky ∧ Key.ValidKey (lab ky) ky ∧ ((w false).ins 1).real = true := by
  have s : (lab ky).Sound (fm Z) := Key.KV.sound clean toyS.2.1 (item false)
  have k : Key.KeyClause (lab ky) (w false) ky := by
    rw [Key.KeyClause, show (lab ky).x.f.sd.n = 2 from fn false]
    refine ⟨rfl, ⟨fun y hy => ?_, by rw [len_def]; exact Nat.lt_two_pow_self⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have := (rels false).2 i (fn false ▸ List.mem_range.1 hi)
    exact ⟨this.1, this.2.1⟩
  have c : ∀ c ∈ (w false).calls (lab ky).x.f ++ (lab ky).calls, Can c := fun c h =>
    (List.mem_append.1 h).elim (cw false c) (cv false c)
  exact ⟨s, (rels false).1, (rels false).2, k,
    (BindingLedger.LedgerResults.witness_key_valid s (rels false).1 (rels false).2 k).resolve_right
      fun ⟨a, ha, b, hb, _, _, ne, e⟩ => ne ((c a ha).eq (c b hb) fun i _ => congrArg (ex · _) e), rfl⟩
/-- A key with another first bit is not valid. -/
theorem other_key (ky ky' : Bv 256) (h : ky 0 ≠ ky' 0) : ¬ Key.ValidKey (lab ky) ky' := fun ⟨_, k, _⟩ => h (by
  have e : H1 (stIn ky (q false).ν) = H1 (stIn ky' (q false).ν) := k.1
  have := (deep (ex ky) _ 1 22 (i := 0) (by omega)).symm.trans
    ((congrArg (ex · (57 + 0 + 1)) e).trans (deep (ex ky') _ 1 22 (i := 0) (by omega)))
  simpa [ex] using this)
end LedgerJoin.KeySpend
