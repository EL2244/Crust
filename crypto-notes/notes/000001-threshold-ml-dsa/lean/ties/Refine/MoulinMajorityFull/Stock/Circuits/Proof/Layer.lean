import Common.Hops.Proof.ExpandA.Shape
import Common.Hops.Proof.SolveSteps
/-! # The layer for SHAKE128 above another layer

An oracle call costs one call more than below, for the private stream, and the layer makes no call of its own. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Circuits
open Common Common.Hop Common.ExpandA
variable {I Q α β I' Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {ask : Rho → Q} {rd : (rho : Rho) → R (ask rho) → Mat}
  {L : Layer I R α I' R' β} {o' : Q' → Bool}

theorem pointwise_narrow (ha : ∀ rho, o (ask rho)) (hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) 2 L.host) :
    Law.Pointwise (Ask.isOra o) (Sum.elim o' fun _ => true) 3 ((narrow I R α (fun _ => True) ask rd).comp L).host := by
  rintro (p | ⟨y, _⟩) ⟨u, t⟩ hx
  · obtain ⟨f, pf, e⟩ := hp (ask p.1) t (ha _)
    refine ⟨(right f).bind fun a => .ask (.inr (.inl p)) fun w => .ret (fill (ntt (rd p.1 a p.2.1 p.2.2)) w.1),
      (plain_right pf).bind (b := 1) fun a => ⟨rfl, one_pos, fun _ => trivial⟩, ?_⟩
    show Prog.bind (Prog.bind (right (L.host (ask p.1) t)) _) _ = _
    rw [e, right_map]
    refine (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans (Eq.symm ((Law.bind_assoc ..).trans ?_)))
    rfl
  · obtain ⟨f, pf, e⟩ := hp y t hx
    refine ⟨right f, (plain_right pf).mono (by norm_num), ?_⟩
    show Prog.bind (Prog.bind (right (L.host y t)) _) _ = _
    rw [e, right_map]
    exact (Law.bind_assoc ..).trans (Law.bind_assoc ..)
/-- The program with a fresh draw in the place of each call of SHAKE128. -/
def redrawn (p : Prog (Ask fun _ : Q => True) (Ask.Reply R) α) : Prog Q R α :=
  p.via fun | .x _ => .draw (unif ExpandA.Stream) .ret | .send y _ => .ask y .ret
theorem calls_redrawn (p : Prog (Ask fun _ : Q => True) (Ask.Reply R) α) (n : ℕ)
    (h : Law.Calls (!Ask.isOra o ·) p n) : Law.Calls (!o ·) (redrawn p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b n (h b hb)
  | ask x f ih =>
    rcases x with p | ⟨y, _⟩
    · exact fun b _ => ih b n (h.2 b)
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem mine_narrow (p : Prog (Ask fun _ : Q => True) (Ask.Reply R) α) (s : L.σ) (n : ℕ)
    (h : L.Mine o (Sum.elim o' fun _ => true) (redrawn p) s n) :
    ((narrow I R α (fun _ => True) ask rd).comp L).Mine (Ask.isOra o) (Sum.elim o' fun _ => true) p ((), s) n := by
  induction p generalizing s n with
  | ret a => exact Law.calls_iff.2 (Made.spends_right (Law.calls_iff.1 h))
  | draw q f ih => exact fun b hb => ih b s n (h b hb)
  | ask x f ih =>
    rcases x with p | ⟨y, _⟩
    · exact (if_pos rfl).mpr fun r => ih r s n (h r (PMF.mem_support_uniformOfFintype r))
    · by_cases hy : o y
      · exact (if_pos hy).mpr fun r => ih r s n ((if_pos hy).mp h r)
      · exact (if_neg hy).mpr (Law.spends_map.2 (Law.spends_bind.2
          ((Made.spends_right ((if_neg hy).mp h)).imp fun r m u => ih r.1 r.2 m u)))
theorem own_narrow {A : I → Prog (Ask fun _ : Q => True) (Ask.Reply R) α} {n : ℕ}
    (h : L.Own o (Sum.elim o' fun _ => true) (fun i => redrawn (A i)) n) :
    ((narrow I R α (fun _ => True) ask rd).comp L).Own (Ask.isOra o) (Sum.elim o' fun _ => true) A n :=
  fun i => Law.spends_bind.2 ((Made.spends_right (h i)).imp fun y m u => mine_narrow _ y.2 m u)
end Refine.MoulinMajorityFull.Stock.Circuits
