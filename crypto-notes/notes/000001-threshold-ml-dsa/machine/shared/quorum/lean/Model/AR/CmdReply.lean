import Model.AR.RpRun
import Model.AR.Emit
import Model.AR.Advance
import Model.AR.Last
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

theorem keeps_reply_of (A : Parts K) (c : Cx) (h : Nat) (x : RReply) (sum : Bytes) (rc : List Y) : Keeps (K := K) c (.reply h x sum rc) :=
    fun s y σ z H _ nf => by
  simp only [rstep, sstep0, rpShadow H]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    have q := H.procs P (List.mem_of_getElem? hP) (nf _ (by show (s.procs[h]?).map _ = _; rw [hP]; rfl))
    simp only [Option.map_some, show (eraseP P).dead = P.dead from rfl, show (eraseP P).rid = P.rid from rfl,
      show (eraseP P).cs = P.cs from rfl, show (eraseP P).hd = P.hd from rfl]
    cases hd : P.dead with
    | true => exact Tri.ret ⟨rfl, H⟩
    | false =>
    cases hr : P.rid with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some rid =>
    have rest : P.t.dead P.i = false → (∃ u ρ, AtRest c s y σ P u ρ ∧ ρ.rid = rid) ∨
        (P.hd.kind = .batch ∧ ∃ cs, P.cs = some cs ∧ (c.U.par P.hd).k + 9 ≤ cs.length) := fun a => by
      obtain ⟨P₀, u, ρ, a1, a2, a3, a4, a5⟩ := q.live rid hr hd a
      rcases a5 with rfl | ⟨⟨b1, b2, _, _, cm, _, _, e⟩, _⟩
      · exact .inl ⟨u, ρ, ⟨a1, a3, a4⟩, a2⟩
      · have := (H.inv.toInv0.says a1).round
        exact .inr ⟨by rw [e]; exact b1, csOf P₀ ++ [cm], by rw [e], by
          rw [show P.hd = P₀.hd by rw [e], List.length_append]; simp only [List.length_singleton]; omega⟩
    cases hc : P.cs with
    | none =>
      dsimp only
      by_cases n0 : P.t.dead P.i = true ∨ (c.U.par P.hd).stop P.i ≤ (P.t.tr P.i).length
      · unfold rrun sRun
        rw [if_pos n0, if_pos (show (eraseP P).t.dead (eraseP P).i = true ∨
          (c.U.par (eraseP P).hd).stop (eraseP P).i ≤ ((eraseP P).t.tr (eraseP P).i).length from n0)]
        exact Tri.ret ⟨rfl, H⟩
      · rcases rest (Bool.eq_false_iff.2 fun a => n0 (.inl a)) with ⟨u, ρ, R, rfl⟩ | ⟨_, _, e, _⟩
        · exact rpRun A H hP R hc (Nat.lt_of_not_le fun a => n0 (.inr a))
        · rw [hc] at e; cases e
    | some cs =>
      have td : P.t.dead P.i = false := Bool.eq_false_iff.2 fun a => by have := q.dead_t a; rw [hc] at this; cases this
      have ln : ∀ {u ρ}, AtRest c s y σ P u ρ → P.hd.kind ≠ .reshare → (c.U.par P.hd).stop P.i ≤ cs.length := fun R nk => by
        have e : csOf P = cs := by unfold csOf; rw [hc]; rfl
        rcases R.core.shape with a | a | a
        · rw [a.2.2.1] at hc; cases hc
        · exact e ▸ (a.2.2.2.2.1 (by rw [hc]; nofun)).2
        · have r := (R.says H.inv.toInv0).round; have b := a.1; have d := (rpStop (c.U.par P.hd) P.i).2
          rw [e] at r
          cases k : P.hd.kind with
          | keygen => rw [last_kg (R := c.U.par P.hd) k] at b; omega
          | batch => exact absurd k a.2.2.1
          | reshare => exact absurd k nk
      dsimp only
      cases hk : P.hd.kind with
      | keygen =>
        rcases rest td with ⟨u, ρ, R, rfl⟩ | ⟨k, _⟩
        · exact rpKeygen A H hP R hk hc (tw_stop_keygen (R := c.U.par P.hd) hk P.i ▸ ln R (by rw [hk]; decide))
        · rw [hk] at k; cases k
      | batch =>
        rcases rest td with ⟨u, ρ, R, rfl⟩ | ⟨_, cs', e, l⟩
        · exact rpBatch A H hP R hk hc (((tw_stop_ba (R := c.U.par P.hd) hk P.i).1
            (R.core.keeps (by rw [hc]; nofun))) ▸ ln R (by rw [hk]; decide))
        · rw [hc] at e; cases e
          unfold rbatch sBatch
          rw [show (eraseP P).hd = P.hd from rfl]
          simp only [l, if_true]; exact Tri.ret ⟨rfl, H⟩
      | reshare =>
        rcases rest td with ⟨u, ρ, R, rfl⟩ | ⟨k, _⟩
        · exact rpLast A H hP R hc (.inl hk)
        · rw [hk] at k; cases k
theorem keeps_reply (c : Cx) (h : Nat) (x : RReply) (sum : Bytes) (rc : List Y) : Keeps (K := K) c (.reply h x sum rc) :=
  keeps_reply_of ⟨emit_of K (advance_tri K), writeK K, writeR K, ready K, mark K⟩ c h x sum rc

end E2E.AR
