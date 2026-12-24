import Ml87.ShortLived.Proof.EnvSteps
import Ml87.ShortLived.Proof.Ahead
-- A copy of `ShortLived.Proof.EnvAhead` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Set values and challenges drawn at the start, in the game of `Env`

As in `ShortLived.Proof.Ahead`. A write fills no slot, reads nothing, and writes only points of 1088 bytes, so no point of
64 bytes is ever in the table. -/
noncomputable section
namespace ShortLived.Env.Steps
open Common Classical Finset Function ShortLived.Steps ShortLived.Plan
open scoped ENNReal
variable {S : Signer} {β : Type}

/-- The second game's host on given set values. -/
def midStepE (a : Rho × Mat) (outs : ℕ → Out) : (x : Env.Move S.X S.Off) → Setting S → Prg (x.Reply × Setting S)
  | .core m, g => midStep a outs m g
  | .program x v, g => pure ((), ⟨g.st, write x v g.table⟩)

theorem set_same_midE (a : Rho × Mat) {α : Type} (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α)
    (fin : α × Setting S → Prg Prop) (g : Setting S) : (p.serve (setStepE S a) g >>= fin).Same
      (sample (each S.cap fun _ => unif Out) >>= fun v => p.serve (midStepE a (spread v)) g >>= fin) := by
  have refl : ∀ {β : Type} (q : Prg (β × Setting S)), Along Eq q q := fun q F F' c => Prog.Same.right q fun r => c r.1 r.2 r.2 rfl
  refine ahead_same (Rel := Eq) (full := fun i g => g.st.sessions i ≠ none) _ ?_ ?_ ?_
    (fun a s t e => e ▸ Prog.Same.refl _) p rfl
  · rintro x g _ rfl
    cases x with
    | program x v => exact .inl ⟨_, fun _ => rfl, refl _⟩
    | core m =>
    cases m with
    | «open» k msg rg o =>
      obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
      rcases t with _ | t
      · exact .inl ⟨_, fun _ => rfl, refl _⟩
      rcases h : ss k with _ | e
      swap
      · exact .inl ⟨pure (none, ⟨⟨s, some t, r, ss⟩, tb⟩), fun _ => by simp only [midStepE, midStep, h],
          by simp only [setStepE, setStep, h]; exact refl _⟩
      by_cases l : k < S.cap
      swap
      · exact .inl ⟨pure (none, ⟨⟨s, some t, r, ss⟩, tb⟩), fun _ => by simp only [midStepE, midStep, h, if_neg l],
          by simp only [setStepE, setStep, h, if_neg l]; exact refl _⟩
      refine .inr ⟨⟨k, l⟩, opening a k msg rg o ⟨⟨s, some t, r, ss⟩, tb⟩ t,
        fun v => by simp only [midStepE, midStep, h, if_pos l, spread_lt v l], fun b => ?_, ?_⟩
      · exact leaves_mono (leaves_opening _ _ _ _ _ _ _ _) fun r ⟨e, he⟩ => by simp [he]
      · refine Along.of_same ?_ (Prog.Same.refl _) (refl _)
        simp only [setStepE, setStep, h, if_pos l]
        exact (Prog.Same.right _ fun y => (Prog.Same.sample_comm _ _ _).symm).trans (Prog.Same.sample_swap _ _ _)
    | _ => exact .inl ⟨_, fun _ => rfl, refl _⟩
  · intro i v b x g full
    cases x with
    | program x v => rfl
    | core m =>
    cases m with
    | «open» k msg rg o =>
      by_cases c : k = i
      · subst c
        obtain ⟨e, h⟩ := Option.ne_none_iff_exists'.1 full
        simp only [midStepE, midStep, h]
        split <;> simp_all
      · simp only [midStepE, midStep, spread_update v i b c]
    | _ => rfl
  · intro i v x g full
    cases x with
    | program x v => exact full
    | core m =>
    cases m with
    | «open» k msg rg o =>
      simp only [midStepE, midStep]
      split
      · split
        · exact leaves_mono (leaves_opening _ _ _ _ _ _ _ _) fun r ⟨e, he⟩ => by rw [he]; exact filled_update full
        · exact full
      · exact full
    | hash y => exact leaves_mono (leaves_setStep a (.hash y) (by simp) g) fun r h => by rw [h.1]; exact full
    | key r o => exact leaves_mono (leaves_setStep a (.key r o) (by simp) g) fun r h => by rw [h.1]; exact full
    | answer k => exact leaves_mono (leaves_setStep a (.answer k) (by simp) g) fun r h => by rw [h.1]; exact full

theorem long_write {table : Bytes → Option Out} (h : Long table) (x : Bytes) (v : Out) :
    Long (ShortLived.Env.Steps.write x v table) := fun z hz => by
  unfold ShortLived.Env.Steps.write at hz
  split at hz
  · rename_i hx
    by_cases c : z = x
    · rw [c]; exact hx
    · rw [update_of_ne c] at hz; exact h z hz
  · exact h z hz
theorem long_aheadStepE (a : Rho × Mat) (outs cs) (x : Env.Move S.X S.Off) (g : Setting S) (h : Long g.table) :
    Leaves (fun r => Long r.2.table) (aheadStepE S a outs cs x g) := by
  cases x with
  | core m => exact long_aheadStep a outs cs m g h
  | program x v => exact long_write h x v
theorem ahead_eq_midE (a : Rho × Mat) {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ} (x : Env.Move S.X S.Off) (g : Setting S)
    (T : Table) (h : Long g.table) (hT : ∀ k < S.cap, ∃ o, T (take 64 (outs k)) = some o ∧ cs k = sampleInBall o) :
    lawWith hash (aheadStepE S a outs cs x g) T = lawWith hash (midStepE a outs x g) T := by
  cases x with
  | core m => exact ahead_eq_mid a m g T h hT
  | program x v => rfl
theorem oddsAt_midE (a : Rho × Mat) {α : Type} (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α)
    (fin : α × Setting S → Prg Prop) (g : Setting S) (h : Long g.table) (v : Fin S.cap → Out) (T : Table) :
    oddsAt (p.serve (midStepE a (spread v)) g >>= fin) T =
      oddsAt ((each S.cap fun k => sampleInBall <$> (call (take 64 (v k)) : Prg Out)) >>= fun cs =>
        p.serve (aheadStepE S a (spread v) (spread cs)) g >>= fin) T := by
  rw [← oddsAt_unread (each S.cap fun k => sampleInBall <$> (call (take 64 (v k)) : Prg Out)), oddsAt_seq, oddsAt_seq]
  refine mean_congr _ fun r hr => ?_
  have hT : ∀ k < S.cap, ∃ o, r.2 (take 64 (spread v k)) = some o ∧ spread r.1 k = sampleInBall o := fun k l => by
    rw [spread_lt v l, spread_lt r.1 l]; exact reads_support _ _ _ r hr ⟨k, l⟩
  rw [oddsAt_seq, oddsAt_seq, lawWith_serve, lawWith_serve]
  congr 2
  refine (lawWith_congr (Inv := fun u : Setting S × Table => Long u.1.table ∧
    ∀ k < S.cap, ∃ o, u.2 (take 64 (spread v k)) = some o ∧ spread r.1 k = sampleInBall o)
    (fun x u hu => by rw [ahead_eq_midE a x u.1 u.2 hu.1 hu.2]) (fun x u hu w hw => ?_) p ⟨h, hT⟩).symm
  obtain ⟨w', hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact ⟨lawWith_leaves (long_aheadStepE a _ _ x u.1 hu.1) _ w' hw', fun k l => by
    obtain ⟨o, ho, hc⟩ := hu.2 k l; exact ⟨o, table_keeps _ ho w' hw', hc⟩⟩

theorem aheadE : Ahead := fun S α fin 𝒜 => by
  rw [pr_eq (setGameE S fin 𝒜), pr_eq (aheadGameE S fin 𝒜)]
  refine congrArg ENNReal.toReal ?_
  unfold setGameE aheadGameE
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  rw [oddsAt_of_same (set_same_midE a (𝒜 a) _ _), oddsAt_sample]
  unfold ahead
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [oddsAt_sample, ← unif_pi]
  exact congrArg _ (funext fun v => oddsAt_midE a (𝒜 a) _ _ (fun _ c => (c rfl).elim) v _)
end ShortLived.Env.Steps
