import GyreHelped.Engine.Proof.Carry.Join
import GyreHelped.Engine.Proof.Carry.Step.Held
import GyreHelped.Engine.Proof.Luck.FactsRun
/-! # The coins of key generation agree in every run

Each coin in an honest helper's view is the coin hash's value at the inputs before it, with the tag of the node there
(`Luck.coinsRead`). The node after a view is of one kind at every helper (`keyAt_skel`), so two helpers that read a coin after
the same inputs read the same value of the hash. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Function Common

variable {p : Setup} {L : Layer.LockField}

/-- Two helpers at a coin after the same inputs read the same tag. -/
theorem keyAt_tag {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {x y : Proc p 1} {a b : Fin p.M}
    (hx : x.party = .inl a) (hy : y.party = .inl b) {W : List (Input 1)} {t t' : Tag} {k k'}
    (h : x.keyAt expandA sl ω W = .coin t k) (h' : y.keyAt expandA sl ω W = .coin t' k') : t = t' := by
  have e := (keyAt_skel expandA sl ω hx W).trans (keyAt_skel expandA sl ω hy W).symm
  rw [h, h'] at e
  simp only [Plan.map, Plan.coin.injEq] at e
  exact e.1

/-- **The coins of key generation agree at the end of every run of the game.** -/
theorem coinsAgreeInRuns : CoinsAgreeInRuns := by
  intro p L sl H expandA 𝒜 ω hp y hy
  rw [Luck.law_real, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hr : Luck.Runs H expandA sl ω z.2 :=
    lawWith_inv (Inv := Luck.Runs H expandA sl ω) (fun mv st hst r hr => hst.tail ⟨mv, r.1, hr⟩) 𝒜
      Relation.ReflTransGen.refl z hz
  obtain ⟨-, hk⟩ := Luck.coinsRead p L sl H expandA ω z.2 hp hr
  intro r a b x x' W c c' ha hb hx hx' hW hW'
  obtain ⟨t, k, e, hc⟩ := hk r a x W c ha hx hW
  obtain ⟨t', k', e', hc'⟩ := hk r b x' W c' hb hx' hW'
  obtain rfl := keyAt_tag (keyProc_mem hx).2.1 (keyProc_mem hx').2.1 e e'
  exact Option.some.inj (hc.symm.trans hc')
end GyreHelped.Engine
