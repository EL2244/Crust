import GyreHelped.Engine.Proof.Carry.Step.Round2
/-! # Round 3 in the planted run, and the step of the rounds

When the test passes, the signer sends its share of the packed mask under a value of `G` and one lock for each signer, plus its
pads. The masks agree as the shares do. In a lock the tags agree as the shares do, the terms of the key as in round 2, and in the
signer's own lock its key in the game is the bare layer's key less the gap between the key that the simulator's helpers hold for it
and its own, which the simulator's offset takes away. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- The locks of the game are the bare layer's plus the simulator's offsets. -/
theorem lock_eq (S : Finset (Fin p.N)) (j : Fin p.N) (sh off : Layer.Share L p.N) (key ks : Layer.KeyShare L p.N)
    (K δ : Fin L.ℓ → L.F) (g : L.F) (c : Fin 256 → ℤ) (t : Vec 6 Fq) (v : Fin L.ℓ → L.F) :
    Layer.lockOf L S j (onSigners S sh + off) (key + ks) (K - δ) g c t v =
      Layer.lockOf L S j sh key K g c t v + fun i => if i ∈ S then
        off.2.2.2.2 i + (∑ k, c k • (Layer.weight S j • ks.2 i k)) -
          (if i = j then Layer.dot L δ (Layer.pubPart L c t - v) else 0) else 0 := by
  funext i
  simp only [Layer.lockOf, Pi.add_apply]
  by_cases hi : i ∈ S
  · simp only [if_pos hi, onSigners, Prod.snd_add, Pi.add_apply, smul_add, sum_add_distrib]
    by_cases hij : i = j
    · simp only [if_pos hij, Layer.dot, Pi.sub_apply, sub_mul, sum_sub_distrib]
      abel
    · simp only [if_neg hij]
      abel
  · simp only [if_neg hi, add_zero]

variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ}
  {π : State p L} {ω₁ : Table p L} {x : Draws p L n} {s : State p L} {w : MidState p L}

/-- **Round 3 in the planted run.** -/
theorem round3_planted (hL : Linked H expandA sl gp n π ω₁ x) {a : Name p} {j : Fin p.N} (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
    (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π) (hb : Beside expandA sl gp x s w)
    (hpl : s.born[gp]? = some a.1.rid.run) :
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y.1 = y'.1 ∧ Beside expandA sl gp x y.2 y'.2)
      (hostReal H expandA sl (shiftOf expandA sl gp π ω₁ x) ω₁ (.round3 a j psi psi') s)
      (midHost H expandA sl gp x (.round3 a j psi psi') w) := by
  have none := twin_nothing (α := Layer.Third L p.N) hb fun s' => Later H expandA sl ω₁ s' π
  obtain rfl := hb.sim
  rw [hostReal_eq, midHost, midAnswer]
  simp only [answerWith, simAnswer, if_pos hpl]
  rcases ht : w.1.s.took a j with _ | named
  · exact none
  rcases hd : a.pub with _ | ⟨_ | _, d⟩
  · exact none
  swap
  · exact none
  rcases h1 : w.1.s.msg1 a j with _ | msg
  · exact none
  rcases h2 : w.1.s.e2 a j with _ | e
  · exact none
  have hπ := born_later hl hpl
  rcases planted_key hL hr hl hπ ⟨_, took_mem ht, rfl⟩ j with ⟨e₁, e₂⟩ | ⟨k₂, e₁, e₂⟩ <;> rw [e₁, e₂]
  · exact none
  dsimp only
  by_cases hc : w.1.s.v3 a j = Option.none
  swap
  · rw [if_neg hc, if_neg hc]; exact none
  rw [if_pos hc, if_pos hc]
  simp only [digest_pure, pure_bind]
  split
  swap
  · exact twin_pure fun _ => ⟨rfl, keep_still hb rfl rfl rfl (fun _ _ _ _ => ⟨rfl, rfl⟩) (v3_grows a j _ _)⟩
  rename_i hpass
  obtain ⟨hK, share, v3, hrec, hv, hsh⟩ := planted_lane hL hr hl hb hpl ht hd
  have h3 : v3 j = Option.none := by
    rcases hv3 : v3 j with _ | v
    · rfl
    · have := hv j (by rw [hv3]; rfl)
      rw [hc] at this
      exact absurd this (by simp)
  obtain ⟨hjc, hrules, -⟩ := (Reached.basic hr).takes _ _ _ (took_mem ht)
  have hkey := hL.keys _ _ j _ hπ hr hl hjc hrules.2.2.2.1 ⟨_, took_mem ht, rfl⟩
  simp only [via_bind, via_pure, via_sample, serve_seq, serve_pure, serve_shareOf, bind_map_left, map_bind,
    bare_round3 H expandA _ _ _ _ _ psi psi' hrec h1 h2 h3 hpass, bind_assoc, pure_bind, map_pure]
  refine twin_bind (TwinD.refl' _) fun g _ eg => ?_
  subst eg
  refine twin_bind (TwinD.refl' _) fun mask _ em => ?_
  subst em
  refine twin_bind (TwinD.refl' _) fun pads _ ep => ?_
  subst ep
  refine twin_bind (twin_shareOf _ a j named) fun u own eu => twin_pure fun _ => ?_
  subst eu
  refine ⟨?_, ?_⟩
  · rw [hsh, hK, hkey, Option.getD_some, show namedK expandA sl x w.1.s a.1.rid.run j = x.2.2.2.1 j from if_neg hjc, lock_eq]
    refine congrArg some (Prod.ext ?_ ?_) <;> simp only [onSigners, Prod.fst_add, Prod.snd_add] <;> abel
  · refine keep_round hb ?_ ?_ ?_ hrec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals rfl
    · intro i hi
      show (update w.1.s.v3 a (update (w.1.s.v3 a) j (some (psi, psi'))) a i).isSome
      rw [update_self]
      by_cases hij : i = j
      · subst hij; rw [update_self]; rfl
      · rw [update_of_ne hij]
        exact hv i (by simpa only [update_of_ne hij] using hi)
    · exact fun b _ => ⟨rfl, rfl⟩
    · exact v3_grows a j _ _
end Rounds

/-- **The step of the rounds.** -/
theorem stepRound : StepRound := by
  intro p L sl H expandA gp n π ω₁ x _ hL mv hmv s w hr hl hb
  cases mv with
  | round1 a j msg =>
    by_cases hpl : s.born[gp]? = some a.1.rid.run
    · exact Rounds.round1_planted hL msg hr hl hb hpl
    · exact Rounds.round_other hL rfl hr hl hb hpl
  | round2 a j e =>
    by_cases hpl : s.born[gp]? = some a.1.rid.run
    · exact Rounds.round2_planted hL e hr hl hb hpl
    · exact Rounds.round_other hL rfl hr hl hb hpl
  | round3 a j psi psi' =>
    by_cases hpl : s.born[gp]? = some a.1.rid.run
    · exact Rounds.round3_planted hL psi psi' hr hl hb hpl
    · exact Rounds.round_other hL rfl hr hl hb hpl
  | _ => exact hmv.elim
end GyreHelped.Engine
