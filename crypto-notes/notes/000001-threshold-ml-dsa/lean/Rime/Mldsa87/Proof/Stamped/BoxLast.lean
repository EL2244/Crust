import Rime.Mldsa87.Proof.Stamped.BoxSign
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g j : Table ρ W}
def acceptedAt (f : Bytes → Out) (k : PK) (mu : Dig) (y : Bytes) : Option Bytes := (Strong.sigDecode y).elim none fun s =>
  let x := mu.bytes ++ w1Encode (w1At k s (sampleInBall (f s.ct)))
  if size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (f x) then some x else none
attribute [local irreducible] take B.take sampleInBall w1Encode size centred Strong.unpackZ Strong.unpackH useHint
theorem fixed_accepted (k : PK) (mu y) :
    fixed (boxed g) (accepted (fun y => Box.cell (.f y)) k mu y) = .pure (acceptedAt g.f k mu y) := by
  unfold accepted acceptedAt; cases Strong.sigDecode y <;> rfl
theorem eval_pointOf (f : Bytes → Out) (k msg y) :
    Hop.eval f (pointOf call k msg y) = acceptedAt f k (B.take 64 (f (muIn f k msg))) y := by
  unfold pointOf acceptedAt
  cases Strong.sigDecode y with
  | none => rfl
  | some s =>
    simp only [Option.elim, verify, recompute, digest, muIn, w1At, eval_bind, eval_pure, eval_call, ← take_bytes]
    exact if_congr Iff.rfl rfl rfl
theorem ct_length {y s} (e : Strong.sigDecode y = some s) : s.ct.length = 64 := by
  (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
  split_ifs at e with l
  generalize Strong.unpackZ _ = z at e
  generalize Strong.unpackH _ = o at e
  cases o with
  | none => cases e
  | some h => cases e; exact (List.length_take ..).trans (l ▸ rfl)
attribute [local irreducible] B.bytes w1At in
theorem acceptedAt_congr {f f' : Bytes → Out} {mu : Dig} (short : ∀ y, y.length = 64 → f y = f' y)
    (point : ∀ w, f (mu.bytes ++ w) = f' (mu.bytes ++ w)) (k y) : acceptedAt f k mu y = acceptedAt f' k mu y := by
  have len := @ct_length y
  unfold acceptedAt
  generalize Strong.sigDecode y = o at len
  cases o with
  | none => exact (Option.elim_none ..).trans (Option.elim_none ..).symm
  | some s =>
    have x := congrArg (fun o => mu.bytes ++ w1Encode (w1At k s (sampleInBall o))) (short _ (len rfl))
    exact if_congr (and_congr_right' (congrArg (s.ct = take 64 ·) ((point _).trans (congrArg f' x))).to_iff) (congrArg some x) rfl
theorem last : Last C' g j := by
  intro o s a t live tie
  unfold final
  split_ifs with lost
  · simp [fixed_pure]
  rcases hG : s.base.group with _ | G
  · simp [fixed_pure]
  obtain ⟨hA, hrho, himg, -, U⟩ := live.tidy.named G hG
  have S := live.sound G hG
  have pk : (⟨t.rho, t.A, high (∑ C, G.img C)⟩ : PK) = G.pk := by rw [tie.rho.2, tie.A.2, ← hA, ← hrho]; rfl
  simp only [Option.elim, closing, toBox, tie.group, hG, tie.book, run_map, run_muOf, PMF.pure_map, avg_pure, ends, tie.img.2, himg,
    pk, fixed_map, fixed_accepted]
  rw [fixed_onF (noDraw_verdict noDraw_call ..), PMF.pure_map, PMF.pure_apply, PMF.pure_apply]
  split_ifs with h h'
  · exact le_rfl
  swap
  · exact bot_le
  swap
  · exact bot_le
  refine absurd ?_ h'
  simp only [Bool.not_true, Bool.false_or, Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq, verdict, eval_bind, eval_pure] at h ⊢
  obtain ⟨⟨-, x, hx, win⟩, good⟩ := h
  obtain ⟨A, head, -⟩ := of_decide_eq_true good
  obtain ⟨e, asked⟩ := pointOf_spec hx
  have new : (Low.f (muIn (hashAt g true true s.kept.book) G.pk (format o.1 o.2.1)), _) ∈ (heard g (verdict (Sg ρ W) .released call G.pk
      s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept).log := List.mem_append_left _ (List.mem_map_of_mem (by
    rw [verdict, asked_bind]; exact List.mem_append_right _ asked))
  have clear (w) : s.kept.book.over ((B.take 64 (hashAt g true true s.kept.book
      (muIn (hashAt g true true s.kept.book) G.pk (format o.1 o.2.1)))).bytes ++ w) = none := List.find?_eq_none.2 fun P m q => by
    refine head _ _ new ?_
    have tr : P.tr = B.take 64 (hashAt g true true s.kept.book G.pk.encode) := S.true _ (U.plans P m).2.1
    exact (List.take_left' (length_take _)).trans ((take_bytes _).trans ((congrArg B.bytes tr.symm).trans
      ((of_decide_eq_true q).1.symm.trans (List.take_left' (length_bytes _)))))
  rw [eval_pointOf, acceptedAt_congr (f' := g.f) (fun _ h => hashAt_base (uncovered h)) fun w => hashAt_base (clear w)] at hx
  refine ⟨tie.lost ▸ lost, x, hx, fun m => win ?_⟩
  obtain ⟨i, y, b, c, m, p, q⟩ := tie.books.given x m
  obtain ⟨tr, -, old⟩ := (S.signed _ _ _ _ m).2.2
  have := A _ (List.mem_append_right _ old) _ new (bytes_injective (p.symm.trans (e.trans (take_bytes _))))
  exact List.append_inj_right (Low.f.inj this) ((length_bytes tr).trans (length_take _).symm) ▸ q
end Rime.Mldsa87.Share.Over
