import MoulinCores.Proof.Wire.Locks.Steps

/-! # A message of Release once the keys and blinds of its label are drawn -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-- The state after the message `m` that completes a Release. -/
def closing (S : St R) (j : p.Party) (a : Name) (v : View) (J : Job R) (sχ : R.Secrets × R.Weights) (m : Last R) (T : Tbl R) : St R :=
  let B := noted S.B j (.release a v) J m
  { S with B := if J.True v then { B with toNotes := B.toNotes.unlock C C' J.setting sχ a v (J.verdict C v) } else B, T }
/-- The sum of the honest terms. -/
def ours (J : Job R) (s : R.Secrets) (sχ : R.Secrets × R.Weights) (a : Name) (v : View) : Last R :=
  J.total C C' (s, sχ.2) (.release a v) - theirs C C' J sχ a v

variable {C C'} {S : St R} {K : Cells R} {mode : Mode} {j : p.Party} {a : Name} {v : View} {J : Job R}
theorem closing_jobs (sχ : R.Secrets × R.Weights) (m : Last R) (T : Tbl R) :
    (closing C C' S j a v J sχ m T).B.jobs = update S.B.jobs (.release a v) (some J) := by
  unfold closing; dsimp only; split_ifs <;> rfl
theorem closing_who (sχ : R.Secrets × R.Weights) (m : Last R) (T : Tbl R) :
    (closing C C' S j a v J sχ m T).B.who = update S.B.who (.release a v) (insert j (S.B.who (.release a v))) := by
  unfold closing; dsimp only; split_ifs <;> rfl

/-- The reads of keys and blinds in front of a Release. -/
theorem host_secrets (h : S.B.Allows C (.send j (.release a v) J)) :
    host C C' [.secrets] mode (.send j (.release a v) J) (S, K) = (ro (Cell.law R) (.keys (a, v)) K).bind fun r =>
      (ro (Cell.law R) (.blinds (a, v)) r.2).bind fun r' =>
        (lawWith (ro (Cell.law R)) (release C C' mode S j a v J) r'.2).map fun o => (o.1.1, o.1.2, o.2) := by
  simp only [host, under, mid, List.foldr, touch, if_pos h, core_release h, bind_assoc, pure_bind, lawWith_seq, PMF.map_bind, ← run_cell]

theorem release_open (hc : ¬ (crowd C J).erase j ⊆ S.B.who (.release a v)) :
    lawWith (ro (Cell.law R)) (release C C' mode S j a v J) K = (secP (.release a v) S.T).bind fun r => (unif (Last R)).bind fun u =>
      (covP C' J r.1.1 j a v u r.2).map fun o => ((o.1, { S with B := noted S.B j (.release a v) J u, T := o.2 }), K) := by
  simp only [release, if_neg hc, lawWith_sample_seq, lawWith_pure]; rfl

theorem release_full {k β : Four R} (hm : mode ≠ .last) (hk : K (.keys (a, v)) = some k) (hb : K (.blinds (a, v)) = some β)
    (hc : (crowd C J).erase j ⊆ S.B.who (.release a v)) :
    lawWith (ro (Cell.law R)) (release C C' mode S j a v J) K = (secP (.release a v) S.T).bind fun r => (unif (Last R)).bind fun u =>
      let s := merge (apart (R := R) C' J.setting.crew) r.1.1 k β
      (lawWith (ro (Cell.law R)) (if mode = .early ∧ j ≠ lone C' J then
        (fun ι => hid (ours C C' J s r.1 a v - ∑ i ∈ ((crowd C J).erase j).erase (lone C' J), S.B.sent (.release a v) i) - ι) <$>
          cell (.inner (a, v)) else pure (hid u)) K).bind fun h =>
        let m := put (ours C C' J s r.1 a v - ∑ i ∈ (crowd C J).erase j, S.B.sent (.release a v) i) h.1
        (covP C' J r.1.1 j a v m r.2).map fun o => ((o.1, closing C C' S j a v J (s, r.1.2) m o.2), h.2) := by
  have e (r : R.Secrets × R.Weights) : lawWith (ro (Cell.law R)) (secretsAt C' mode S J r a v) K =
      .pure ((merge (apart (R := R) C' J.setting.crew) r.1 k β, S.shown), K) := by
    have : secretsAt C' mode S J r a v = (do
        let k ← cell (.keys (a, v)); let β ← cell (.blinds (a, v))
        pure (merge (apart (R := R) C' J.setting.crew) r.1 k β, S.shown)) := by
      cases mode with
      | last => exact absurd rfl hm
      | _ => rfl
    rw [this, lawWith_seq, run_cell, ro_some _ hk, PMF.pure_bind, lawWith_seq, run_cell, ro_some _ hb, PMF.pure_bind, lawWith_pure]
  simp only [release, if_pos hc, lawWith_sample_seq]
  refine congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))
  rw [lawWith_seq, e, PMF.pure_bind]
  by_cases c : mode = .early ∧ j ≠ lone C' J
  · simp only [if_pos c]; rw [lawWith_seq]; rfl
  · simp only [if_neg c]; rw [lawWith_seq]; rfl

/-- A read leaves its cell drawn and all other cells as they were. -/
theorem read_cell {c : Cell} {r : c.Val R × Cells R} (hr : r ∈ (ro (Cell.law R) c K).support) :
    r.2 c = some r.1 ∧ (∀ c', c' ≠ c → r.2 c' = K c') ∧ ∀ y, K c = some y → r.1 = y := by
  obtain ⟨e, e'⟩ := mem_ro _ hr
  exact ⟨e ▸ update_self .., fun c' h => e ▸ update_of_ne h .., e'⟩
theorem noted_jobs {B : Board R} {l l' : Label} (h : l' ≠ l) (m : l.Msg R) : (noted B j l J m).jobs l' = B.jobs l' := update_of_ne h ..
theorem noted_who {B : Board R} {l l' : Label} (h : l' ≠ l) (m : l.Msg R) : (noted B j l J m).who l' = B.who l' := update_of_ne h ..

end MoulinCores.Wire.Locks
