import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFields
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.same (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    (3 ≤ n + 1 ∧ n + 1 ≤ 12 ∧ t.slots ≠ 0) ∧ Ok t ∧ LayoutIs c'.layout t ∧
    ((keeps = false → V' true = 0) ∧ (seat = false → V' = 0)) ∧ (keeps = true → seat = true) ∧
    (wordsP c'.covers = (if seat then (List.range (coverCount t)).map cov else []) ∧ OkP c'.covers) ∧
    (wordsQ c'.kept_q = (if keeps then (List.range (count t true).2).map vq else []) ∧ OkQ c'.kept_q) ∧
    (c'.kept : alloc.vec.Vec field.Fp).val = [] ∧ c'.zeros.val = start t (max (n + 1) 4) ∧
    c'.ties.val = ((c'.named.val.filter fun e => e.2.1.kind = .Tie).map (·.2.1.covers.val.length)).sum ∧
    (c'.served.val.length = (Packed.width t * (mixing t + tied t) + 63) / 64 ∧
      ∀ x < Packed.width t * (mixing t + tied t),
        servedBit c' x = decide (x ∈ c'.named.val.flatMap fun e => e.2.1.covers.val.map (·.val))) ∧
    c'.in_transit.val = [] ∧ c'.closed = false ∧
    (∀ e ∈ c'.named.val, ∀ x ∈ e.2.1.covers.val,
      Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates ≤ x.val → x.val < Packed.width t * (mixing t + tied t) →
        x.val < Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates + c'.ties.val) ∧
    ((c'.named.val.head?.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.length)) = some (0, .Square, roots t) ∧
      ∀ e ∈ c'.named.val.tail, e.2.1.kind ≠ .Square) := by
  obtain ⟨fL, fC, fQ, fK, fZ, fT, fS, fN, -, fF, -, -, -, fCl, -⟩ := H.fields
  have I := H.hI0
  have hn := H.hn
  refine ⟨⟨by have := I.round.1; omega, by omega, I.round.2.2⟩, I.okT, fL ▸ I.layout, ⟨H.hz', H.hz⟩, I.indexed,
    fC ▸ I.covers, fQ ▸ I.keptQ, fK ▸ I.kept, fZ ▸ H.hzs, ?_, ?_, by rw [fF]; exact H.x_nil, fCl ▸ I.closed, ?_,
    fN ▸ I.squares⟩
  · rw [fT, fN]; exact I.ties
  · have hserv : servedBit c' = servedBit c0 := by unfold servedBit; rw [fS]
    rw [hserv, fS, fN]; exact I.served
  · rw [fN, fT]; exact I.tieCovers
end Refine.MoulinMajorityFull.Packed
