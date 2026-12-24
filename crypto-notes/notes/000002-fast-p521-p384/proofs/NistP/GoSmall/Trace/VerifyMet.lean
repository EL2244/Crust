import NistP.GoSmall.Trace.Started
/-! # The premises of the checks with kept tables hold together, on words -/
namespace NistP.GoSmall.Trace
open Link Ssa
set_option exponentiation.threshold 600

/-- All premises of `Verifies` and `VerifiesDER`, with the key G, and a state that holds the inputs. -/
def VerifyMet {C : Curve} {F : Forms} (h : Pair C F) (lanes : Bool) (U : Use) : Prop :=
  ∀ digest sig : Bytes, digest.length ≤ 128 → sig.length < 2 ^ 63 → ∃ (ι : ℕ → List ℕ) (s : St (impl h lanes)), ι 0 = bytes digest ∧ ι 1 = bytes sig ∧ ι 6 = bytes (C.encodeU C.G) ∧ ι 999 = [] ∧
    HasBase C U ι 0 ∧ HasTables C U ι 200 0 1 C.G ∧ HasHead C U ι 310 1 C.G ∧ s.Kept U.keep ∧ ∀ k ∈ [0, 1, 6, 310, 999] ++ U.base ++ U.tables 200, is F C.p lanes (s.env k) (ι k)

theorem VerifyMet.of {C F} {h : Pair C F} {lanes secret U} (S : Started h lanes secret U) (a : 7 ≤ U.first ∧ U.first + U.shape.count ≤ 200 ∧ U.head = 300 ∧ U.shape.count ≤ 100)
    (z : ∀ x ∈ U.keep, x.cells.length = F.layout.limbs x.cls) (l : C.bytes ≤ 66) : VerifyMet h lanes U := by
  intro digest sig hd hs
  obtain ⟨ι, s, ⟨⟨t, t1, t2⟩, ⟨x, x1, x2⟩⟩, -, -, i⟩ := S (U, 0) (by simp)
  obtain ⟨a1, a2, a3, a4⟩ := a
  let f (k : ℕ) : ℕ := if k = 310 then 300 else if 200 ≤ k ∧ k < 300 then U.first + (k - 200) else k
  have f1 (m) (hm : m < U.shape.count) : f (U.first + m) = U.first + m ∧ f (200 + m) = U.first + m := by simp only [f]; constructor <;> split_ifs <;> omega
  have g {α : Type} (a b c d : α) (e : ℕ → α) (k) (hk : 7 ≤ k ∧ k < 999) : (if k = 0 then a else if k = 1 then b else if k = 6 then c else if k = 999 then d else e k) = e k := by split_ifs <;> first | rfl | omega
  have it (m) (hm : m < U.shape.count) : is F C.p lanes (s.env (U.first + m)) (ι (U.first + m)) := i _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))
  have ih : is F C.p lanes (s.env 300) (ι 300) := a3 ▸ i _ (.head _)
  refine ⟨fun k => if k = 0 then bytes digest else if k = 1 then bytes sig else if k = 6 then bytes (C.encodeU C.G) else if k = 999 then [] else ι (f k),
    ⟨fun _ => (impl h lanes).zero, fun k => if k = 0 then .bytes digest else if k = 1 then .bytes sig else if k = 6 then .bytes (C.encodeU C.G) else if k = 999 then .num 0 else s.env (f k)⟩,
    rfl, rfl, rfl, rfl, ⟨⟨t, t1, fun m hm => ?_⟩, ⟨x, x1, ?_⟩⟩, ⟨t, t1, fun m hm => ?_⟩, ⟨x, x1, ?_⟩,
    fun x hx => by simpa [List.map_const', z x hx] using (impl h lanes).rep_zero x.cls, fun k hk => ?_⟩
  · dsimp only; rw [g _ _ _ _ (fun k => ι (f k)) (U.first + m) (by omega), (f1 m hm).1]; exact t2 m hm
  · dsimp only at x2; rw [a3] at x2 ⊢; exact x2
  · dsimp only; rw [g _ _ _ _ (fun k => ι (f k)) (200 + m) (by omega), (f1 m hm).2]; exact t2 m hm
  · dsimp only at x2; rw [a3] at x2; exact x2
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Use.base, Use.tables, List.mem_map, List.mem_range] at hk
    rcases hk with ((rfl | rfl | rfl | rfl | rfl) | rfl | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, hs⟩
    · exact ⟨rfl, short C l⟩
    · exact ih
    · trivial
    · rw [a3]; exact ih
    · dsimp only; rw [g _ _ _ _ (fun k => ι (f k)) (U.first + m) (by omega), g _ _ _ _ (fun k => s.env (f k)) (U.first + m) (by omega), (f1 m hm).1]; exact it m hm
    · dsimp only; rw [g _ _ _ _ (fun k => ι (f k)) (200 + m) (by omega), g _ _ _ _ (fun k => s.env (f k)) (200 + m) (by omega), (f1 m hm).2]; exact it m hm

/-- STATUS: in each form, the premises of the checks with kept tables can be met together. -/
theorem verify_met : VerifyMet P384Six.pair false P384Six.publicUse ∧
    VerifyMet P384Words.pair false P384Words.publicUse ∧
    VerifyMet P384Narrow.pair true P384Narrow.publicUse ∧
    VerifyMet P384Pairs.pair true P384Pairs.publicUse ∧
    VerifyMet P384Trios.pair true P384Trios.publicUse ∧
    VerifyMet P384Wide.pair true P384Wide.publicUse ∧
    VerifyMet P521Narrow.pair true P521Narrow.publicUse ∧
    VerifyMet P521Pairs.pair true P521Pairs.publicUse ∧
    VerifyMet P521Trios.pair true P521Trios.publicUse ∧
    VerifyMet P521Wide.pair true P521Wide.publicUse ∧
    VerifyMet P521Words.pair false P521Words.publicUse :=
  ⟨.of P384Six.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P384Words.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P384Narrow.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P384Pairs.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P384Trios.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P384Wide.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P521Narrow.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P521Pairs.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P521Trios.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P521Wide.started (by decide +kernel) (by decide +kernel) (by decide),
    .of P521Words.started (by decide +kernel) (by decide +kernel) (by decide)⟩
end NistP.GoSmall.Trace
