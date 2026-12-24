import Refine.Nunatak.Statement.Agrees
import Refine.Nunatak.Proof.ItemsFirst
/-! # The steps on bytes are the model's steps: proofs -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak (Abort)

variable {st : MState} {j : ℕ} {r r' : Protocol.AttemptRec etaMac} {n n' : Protocol.NonceRec}
theorem put_self (f : st.find j = some (r, n)) (more : Log) : (st.put j r' n' more).attempts[j]? = some r' := by
  have := (List.getElem?_eq_some_iff.1 (find_iff.1 f).1).1
  simp [State.put, this]

theorem agrees : Agrees := by
  refine ⟨fun c K st j r n L log msg f h h₁ h₂ h₃ => ⟨_, _, model_step1 c K msg f h h₁ h₂ h₃, rfl⟩, ?_, ?_, ?_, ?_,
    fun c K st j r n f h g l s => model_close c K f h g l s, ?_⟩
  · intro c K st j r n L log msg x f h h₁ h₂ l s got same
    have e := model_step2 c K msg (read1 x) (read1 x) f h h₁ h₂ got same
    unfold step2
    rw [if_neg (by omega), if_neg (not_not.2 s)]
    by_cases t : (read1 x).2 = etaMac.tag (r.key 0).2.2 (read1 x).1
    · rw [if_neg (not_not.2 t)]
      exact ⟨_, _, e.trans (by dsimp only; rw [if_pos t]), rfl, _, put_self f _, by simp⟩
    · rw [if_pos t]; exact ⟨rfl, _, e.trans (by dsimp only; rw [if_neg t])⟩
  · intro c K st j r n L log msg x f h h₁ h₂ h₃ l s got d
    have e := model_step3 c K msg (read2 x) (read2 x) f h h₁ h₂ h₃ got d
    unfold step3
    rw [if_neg (by omega), if_neg (not_not.2 s), if_neg d]
    by_cases t : (read2 x).2.1 = etaMac.tag (r.key 1).2.2 (read2 x).1
    · rw [if_neg (not_not.2 t)]
      dsimp only at e ⊢
      rw [if_pos t] at e
      split_ifs at e ⊢ <;> first
        | exact ⟨_, _, e, rfl, _, put_self f _, by simp, by simp⟩
        | exact ⟨⟨_, e⟩, rfl⟩
        | (exfalso; contradiction)
    · rw [if_pos t]; exact ⟨rfl, _, e.trans (by dsimp only; rw [if_neg t])⟩
  · intro c K st j r n L log msg ch x m f h h₁ h₂ h₃ h₄ l s rd got
    have e := model_step4 c K msg ch m m f h h₁ h₂ h₃ h₄ got
    unfold step4
    rw [if_neg (by omega), if_neg (not_not.2 s), rd]
    dsimp only
    by_cases t : m.2 = expectedTag r ch.2.2 0 m.1
    · rw [if_neg (not_not.2 t)]
      dsimp only at e ⊢
      rw [if_pos t] at e
      split_ifs at e ⊢ <;> first
        | exact ⟨_, _, e, by simp [*], by simp [*]⟩
        | (exfalso; contradiction)
    · rw [if_pos t]; exact ⟨rfl, _, e.trans (by dsimp only; rw [if_neg t])⟩
  · intro c K st j r n L log msg ch hi x named f h h₁ h₂ h₃ h₄ h₅ s sh got
    rcases sh with ⟨l, hd, rfl⟩ | ⟨l, hd, rd, ne⟩
    · refine ⟨_, _, model_reject c K (msg := msg) none f h h₁ h₂ h₃ h₄ h₅ got, ?_⟩
      unfold step5
      rw [if_neg (not_not.2 (.inr ⟨l, hd⟩)), if_neg (not_not.2 s), if_pos l]
    · obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 ne
      have e := model_release c K (msg := msg) (some m) m f h h₁ h₂ h₃ h₄ h₅ got (read4_range rd)
      unfold step5
      rw [if_neg (not_not.2 (.inl ⟨l, hd⟩)), if_neg (not_not.2 s), if_neg (by omega), rd]
      obtain ⟨lo, psi, τ, u, mask⟩ := m
      dsimp only at e ⊢
      by_cases t : τ = expectedTag r ch.2.2 1 (psi, joinBits hi lo)
      · rw [if_neg (not_not.2 t)]
        rw [if_pos t] at e
        split_ifs at e with o
        · refine ⟨_, _, e, ?_⟩
          split_ifs with o3
          · exact ⟨_, rfl, rfl⟩
          · exact (o3 ⟨o.1, o.2.1, o.2.2.1, congrFun o.2.2.2.1, o.2.2.2.2⟩).elim
        · refine ⟨_, _, e, ?_⟩
          split_ifs with o3
          · exact (o ⟨o3.1, o3.2.1, o3.2.2.1, funext o3.2.2.2.1, o3.2.2.2.2⟩).elim
          · exact .inr ⟨rfl, rfl⟩
      · rw [if_pos t]
        rw [if_neg t] at e
        exact ⟨_, _, e, .inl ⟨rfl, rfl⟩⟩
  · intro c K st j r n L log x m y f h h₁ h₂ got e
    refine ⟨⟨_, model_skip c K m m f h h₁ h₂ got⟩, ?_⟩
    unfold skipOf at e
    split_ifs at e
    cases e; rfl

theorem reads : Reads := by
  have bodies (L : Link) (p : String) (log b : Bytes) : L.seal p log b = b ++ L.tag p (log ++ b) := rfl
  refine ⟨⟨body1_length, body2_length, body3_length, body4_length, rfl, seal_length⟩, fun L p log m => ?_,
    fun L p log m => ?_, fun L p log m => ?_, fun L p log hi m a b => ?_, fun sid sid' msg msg' x x' n n' => header_inj⟩
  · rw [bodies]; exact read1_body1 m _
  · rw [bodies]; exact read2_body2 m _
  · rw [bodies]; exact read3_body3 m _
  · rw [bodies]; exact read4_body4 hi m _ a b

end Refine.Nunatak
