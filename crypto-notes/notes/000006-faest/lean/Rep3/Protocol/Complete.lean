import Rep3.Protocol.Honest
import Rep3.Protocol.Liveness
import Rep3.Protocol.Stops
import Rep3.Protocol.Check
import Faest.Proof.ProbBasic
/-! The theorems of `Rep3/Spec/Completeness.lean`. -/
namespace Faest.Rep3.Three
namespace Live
variable {h : List Action} {E : Setting} {ident : Bits} {input : Party → Bits} {N : Nat}

theorem fair_joined (f : Fair ident input N h) (i) : identOf h i = ident ∧ inputOf h i = input i := by
  obtain ⟨start, _, rfl, j, _⟩ := f
  simp [identOf, inputOf, Nw.joined_append, j]

/-- The end of a run with the coins `x.1`. -/
theorem outcome (I : Inst) (hc : E.corrupt = none) (f : Fair ident input N h) (hN : ∀ o, (I.C.path I.P.inputs o).length + 2 ≤ N)
    (x : BitVec I.P.coins × BitVec I.B) {o path} (ho : o = I.P.run (fun i => ofBits _ (input i)) x.1) (hp : path = I.C.path I.P.inputs o.opened) :
    (∀ i, (play E (I.real (setCoins path I.c I.known x.1.getLsbD x.2) input) h).status i = .stopped) ∧
      (∃ r ∈ List.range path.length, (honestLine path (I.streams x.2) r).accepts [] = false) ∨
    ∀ i, (play E (I.real (setCoins path I.c I.known x.1.getLsbD x.2) input) h).status i = .output (o.to i) := by
  have e := honestStep checkStep I E h x.2 input x.1 hc
  simp only [← ho, ← hp] at e
  have st := play_ends hc (lock_scripted (honestLine path (I.streams x.2)) (fun _ _ => rfl) path 0) f (hp ▸ hN _)
  rw [e]
  split at st
  · exact .inr fun i => by simp only [withOutput, st]
  · rename_i no
    exact .inl ⟨fun i => by simp only [withOutput, st], by simpa using no⟩

theorem onto {α β : Type} [Enum α] [Enum β] {f : α → β} (r : Reg f) (b) : ∃ a, f a = b := Classical.not_forall_not.1 fun no => by
  have e := r.ind_eq b
  rw [avg_congr fun a => ind_false (no a), avg_zero] at e
  have : Nonempty β := ⟨b⟩
  have := card_pos' (α := β)
  grind

end Live
open Live

theorem finishes : Finishes := fun P choice B ident valid => by
  obtain ⟨N, hN⟩ := bounded_path (choice ident) P.inputs
  refine ⟨N, fun input h f expand fresh => ?_⟩
  let E : Setting := ⟨none, fresh, expand⟩
  let I : Inst := ⟨P, choice ident, B, valid, 0, fun j => expand j (Nw.seed E h j)⟩
  have same (j n) (l : n < B) : I.known j n = I.streams (bvOfFn B (I.known (I.c + 2))) j n := by
    unfold Inst.streams; split
    · subst j; exact ((getLsbD_bvOfFn B _ n).trans (by simp [l])).symm
    · rfl
  have e : (netAfter none (fun i => (protocol P.inputs choice).start expand (fresh i) i) h).view none =
      play E (I.real (bvOfFn B (I.known (I.c + 2))) input) h := by
    refine (Nw.start_like (E := E) (R := fun _ => Eq) (Ch := fun _ _ _ => Eq) (fun _ _ _ _ _ e => e ▸ .refl) (fun _ _ _ _ _ _ => rfl)
      fun _ i _ => .same ?_).eq fun _ _ _ => id
    rw [(fair_joined f _).1, (fair_joined f _).2]
    exact readsStep P (fun _ => choice ident) B (fun _ => valid) i [] (input i) (I.known i) (I.known (i + 1)) _ _ fun n l => ⟨same _ n l, same _ n l⟩
  obtain ⟨x, hx⟩ := onto (coinStep I fun i => ofBits _ (input i)) (bvOfFn B (I.known (I.c + 2)))
  dsimp only
  rw [e, ← hx]
  exact (outcome I (E := E) rfl f hN x rfl rfl).imp And.left (⟨x.1, ·⟩)

theorem rarelyStops : RarelyStops := fun P choice B ident w valid hw => by
  obtain ⟨N, hN⟩ := bounded_path (choice ident) P.inputs
  refine ⟨N, fun input h f E i hc => ?_⟩
  let I : Inst := ⟨P, choice ident, B, valid, 0, streamsAfter E (fun _ => false) h⟩
  have e (σ : BitVec B) : E.real (protocol P.inputs choice) σ.getLsbD h = play E (I.real σ input) h := by
    have s : streamsAfter E σ.getLsbD h = I.streams σ := funext fun j => by
      show _ = if j = 0 + 2 then _ else streamsAfter E _ h j
      rw [← show E.hidden = 0 + 2 by rw [Setting.hidden, hc]; rfl]
      by_cases e : j = E.hidden <;> simp only [streamsAfter, Setting.streams, e, ite_true, ite_false] <;> rfl
    rw [(setupStep E h).real, s]
    simp only [fair_joined f]; rfl
  simp only [Prog.prob_eq, Prog.expect_bind, Prog.expect_bits, Prog.expect_pure, e]
  refine (by grind : ∀ a b c : Rat, a = b → a ≤ c → b ≤ c) _ _ _ (coinStep I (fun i => ofBits _ (input i)) _) ?_
  rw [avg_prod]
  refine avg_le fun coins => Rat.le_trans (Rat.le_trans (avg_mono fun σ => ind_mono fun s => ?_)
    (rare_stop I rfl (Coins.reads I (P.run (fun i => ofBits _ (input i)) coins).opened 2)))
    (div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.natCast_le_natCast.2 (hw _ (Paths.follow_branch ..))))
  rcases outcome I hc f hN (coins, σ) rfl rfl with x | x
  · exact x.2
  · rw [x i] at s; cases s

end Faest.Rep3.Three
