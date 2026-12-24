import GyreHelped.Engine.Proof.Carry.Step.Round1
import Common.Tools.Ring
/-! # Round 2 in the planted run

The signer sends its shares of `ξ` and `x` with its share of the key times the challenge, plus its pad. The game's share of the key
is the simulator's plus the share of the planted secret less the simulator's own, so it is the bare layer's share plus the
simulator's offset of the key, and the replies agree. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ}
  {π : State p L} {ω₁ : Table p L} {x : Draws p L n} {s : State p L} {w : MidState p L}

/-- The keys of an honest holder in the planted run, once a label of it is taken: none on both tables, or the planted public key on both, with the game's share
the bare layer's share plus the simulator's offset of the key. -/
theorem planted_key (hL : Linked H expandA sl gp n π ω₁ x) (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π)
    {r : Run p} (hπ : π.born[gp]? = some r) (ht : ∃ y ∈ s.takes, y.2.1.rid.run = r) (j : Fin p.N) :
    (holderKey expandA sl ω₁ s j r = none ∧ holderKey expandA sl x.1 s j r = none) ∨
    ∃ k₂, holderKey expandA sl ω₁ s j r = some (Bare.keyOf L (expandA x.2.1) x.2.2.1.secret p.Cs' (namedK expandA sl x s r) j +
        keyOff expandA sl x.1 s r j k₂, x.2.1, image (expandA x.2.1) x.2.2.1.secret) ∧
      holderKey expandA sl x.1 s j r = some (k₂, x.2.1, image (expandA x.2.1) x.2.2.1.secret) := by
  obtain ⟨h1, h2⟩ := hL.holders r s j hπ hr hl
  rcases e₁ : holderKey expandA sl ω₁ s j r with _ | ⟨k₁, pub₁⟩ <;> rcases e₂ : holderKey expandA sl x.1 s j r with _ | ⟨k₂, pub₂⟩
  · exact .inl ⟨rfl, rfl⟩
  · rw [e₁, e₂] at h1; simp at h1
  · rw [e₁, e₂] at h1; simp at h1
  · rw [e₁, e₂] at h1
    obtain rfl : pub₁ = pub₂ := Option.some.inj h1
    obtain ⟨rfl, rfl⟩ := h2 ht k₁ k₂ pub₁ pub₁ e₁ e₂
    refine .inr ⟨k₂, ?_, rfl⟩
    congr 2
    have : Bare.keyOf L (expandA x.2.1) x.2.2.1.secret p.Cs' (namedK expandA sl x s r) j =
        Bare.vanishing p.Cs' (Layer.point j) • ((modq x.2.2.1.secret.1, fun i' => Layer.sigma L (expandA x.2.1) x.2.2.1.secret
          (namedK expandA sl x s r i')) : Layer.KeyShare L p.N) := rfl
    rw [this, keyOff, smul_sub]
    abel

/-- **Round 2 in the planted run.** -/
theorem round2_planted (hL : Linked H expandA sl gp n π ω₁ x) {a : Name p} {j : Fin p.N} (e : Fin 308 → Fq)
    (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π) (hb : Beside expandA sl gp x s w)
    (hpl : s.born[gp]? = some a.1.rid.run) :
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y.1 = y'.1 ∧ Beside expandA sl gp x y.2 y'.2)
      (hostReal H expandA sl (shiftOf expandA sl gp π ω₁ x) ω₁ (.round2 a j e) s)
      (midHost H expandA sl gp x (.round2 a j e) w) := by
  have none := twin_nothing (α := Vec 5 Fq × Vec 6 Fq) hb fun s' => Later H expandA sl ω₁ s' π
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
  rcases planted_key hL hr hl (born_later hl hpl) ⟨_, took_mem ht, rfl⟩ j with ⟨e₁, e₂⟩ | ⟨k₂, e₁, e₂⟩ <;> rw [e₁, e₂]
  · exact none
  dsimp only
  by_cases hc : w.1.s.e2 a j = Option.none
  swap
  · rw [if_neg hc, if_neg hc]; exact none
  rw [if_pos hc, if_pos hc]
  obtain ⟨hK, share, v3, hrec, hv, hsh⟩ := planted_lane hL hr hl hb hpl ht hd
  simp only [digest_pure, via_bind, via_pure, serve_seq, serve_pure, serve_shareOf, bind_map_left, map_bind,
    bare_round2 H expandA _ _ _ _ _ e hrec h1 hc, bind_assoc, pure_bind, map_pure]
  refine twin_bind (twin_shareOf _ a j named) fun u own eu => twin_bind (TwinD.refl' _) fun pads _ e' => twin_pure fun _ => ?_
  subst eu e'
  refine ⟨?_, ?_⟩
  · rw [hsh, hK]
    simp only [Option.map_some, Option.getD_some, onSigners, Prod.snd_add, Prod.fst_add, smul_add, scale_add, app_add]
    refine congrArg some (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  · refine keep_round hb ?_ ?_ ?_ hrec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals rfl
    · exact (update_self a _ w.1.s.e2).symm
    · exact hv
    · exact fun b hb => ⟨rfl, update_of_ne hb _ _⟩
    · exact fun _ _ h => h
end GyreHelped.Engine.Rounds
