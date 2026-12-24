import Sylvanite.Proof.Math.Final.LazyGames
import Sylvanite.Spec.Final.RedOwn
/-! The claims pass from `scheme` to `lazy`, with reductions that run the adversary
inside `ownSpare`, where it asks no string that is set aside. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Consts Nizk
open Sylvanite.Comp hiding pure

section Own
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {Sp : Q → Prop} [DecidablePred Sp] {G G' α σ Leak : Type} {RG : G → Type} {RG' : G' → Type}

theorem OffA.sim_own {c : (rom Q R).Adv G RG α} (h : OffA Sp c) (L) :
    c.sim (ownH Sp) L = (·, L) <$> c := by
  obtain ⟨n, e, h⟩ : ∃ n, 0 = n ∧
    c.Cost (Sum.elim (Sum.elim (fun _ => 0) (wSet Sp)) fun _ => 0) n := ⟨0, rfl, h⟩
  clear ‹OffA Sp c›
  induction h with
  | pure a => rfl
  | sample p k n _ ih => exact congrArg (Comp.sample p) (funext fun b => ih b e)
  | query q k n _ ih =>
    have : ownH (G := G) (RG := RG) Sp q L = (·, L) <$> ask q := by
      rcases q with (e | b) | q
      · rfl
      · exact if_neg fun hb => by simp [wSet, hb] at e; omega
      · rfl
    rw [sim_query, this]
    exact congrArg (Comp.query q) (funext fun r => ih r (by omega))

theorem own_wrap {k : ∀ q, σ → (rom Q R).Adv G' RG' (RG q × σ)} (hk : ∀ q s, OffA Sp (k q s))
    (A : (rom Q R).Adv G RG α) (s L) : (wrap k A s).sim (ownH Sp) L =
      (fun o => ((o.1.1, o.2), o.1.2)) <$> wrap k (A.sim (ownH Sp) L) s := by
  induction A generalizing s L with
  | pure a => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun b => ih b s L)
  | query q c ih =>
    rw [sim_query, wrap_bind, map_bind, ← ask_bind, wrap_bind, sim_bind]
    simp only [ih]
    rcases q with (e | b) | q
    · exact e.elim
    · have w : (wrap k (ask (.inl (.inr b))) s).sim (ownH Sp) L =
          (fun o => ((o.1, s), o.2)) <$> ownH Sp (.inl (.inr b)) L :=
        by erw [wrap_alone k (ask (.inr b)) s, sim_map, sim_ask]
      by_cases hb : Sp b
      · have e : ∀ {G RG}, ownH (G := G) (RG := RG) Sp (.inl (.inr b)) L = coin (ro (unif R) b L) :=
          if_pos hb
        erw [w, e, e]; rfl
      · have e : ∀ {G RG}, ownH (G := G) (RG := RG) Sp (.inl (.inr b)) L =
            (·, L) <$> alone (hon (ask b)) := if_neg hb
        erw [w, e, e]; rfl
    · erw [wrap_call, (hk q s).sim_own, wrap_map, wrap_call]
      simp only [bind_map_left]

theorem own_omu (S : Scheme Q R Leak) (A : (rom Q R).Adv Srv (Srv.Ans Leak) Forgery) :
    own Sp (S.omu A) = S.omu (own Sp A) := by
  unfold own omu
  rw [sim_bind, own_wrap (k := S.noted) fun q b => (OffA.call q).map _, wrap_map]
  simp only [map_bind, bind_map_left]
  congr 1; funext ⟨⟨f, L⟩, b⟩
  rw [OffA.sim_own, Functor.map_map]
  · exact id_map _
  · dsimp only; split
    · exact .every (List.forall_mem_map.2 fun _ _ => (OffA.call _).map _)
    · exact .pure _
end Own

theorem Within.own {G α} {RG : G → Type} {A : Rom.Adv G RG α} {s c n} (h : Within A s c n) :
    Within (own Aside A) s c n :=
  ⟨h.hash.own, h.key.own, h.upkeep.own, h.eval.own, h.value.own, h.check.own, h.session.own,
    h.close.own, h.load.own, h.start.own, h.finish.own⟩

section Lower
variable {Q₁ Leak : Type} {R₁ : Q₁ → Type}
  {S : Scheme (Bytes ⊕ Q₁) (SumR (Bridge.RB Bytes Block) R₁) Leak} {L : S.Last} {X : S.ClientSim}
  {ι ι' : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (SumR (Bridge.RB Bytes Block) R₁ q)}
  {good : Bytes → Bytes → Comp (Bytes ⊕ Q₁) (SumR (Bridge.RB Bytes Block) R₁) Bool}

variable (S L X ι ι' good) in
/-- `ι` reads the queries of `S` as well as `ι'` does, and avoids the strings set aside. -/
structure Lazier where
  (F F' : (Bytes → Block) → ∀ q, SumR (Bridge.RB Bytes Block) R₁ q)
  hι : ∀ O q, (ι q).eval O = PMF.pure (F O q)
  hι' : ∀ O q, (ι' q).eval O = PMF.pure (F' O q)
  hS : ∀ O, S.Stable (F O) (F' O)
  hX : ∀ O, X.Stable (F O) (F' O)
  hL : ∀ O, L.Stable (F O) (F' O)
  hg : ∀ O pk r, SameLaw (F O) (F' O) (good pk r)
  hd : ∀ H m l, ∃ s ∈ S.seed.support, (S.derive m l).eval H = PMF.pure s
  name : (L.left ι).name = (L.left ι').name
  aS : (S.lower ι).Avoids Aside
  aX : (X.lower ι).Avoids Aside
  aL : (L.left ι).Avoids Aside

namespace Lazier
variable (h : Lazier S L X ι ι' good) {Z : Suite} [Nonempty (Fin Z.P.m)] {red : Reductions Z Leak}
  {k : Numbers} {C : Z.Setup}
include h

theorem play : (S.lower ι).play (fun pk r => (good pk r).subst ι) Rom =
    (S.lower ι').play (fun pk r => (good pk r).subst ι') Rom :=
  play_lower h.hι h.hι' h.hS h.hd h.hg

theorem laws (O) (l : (S.lower ι').Consistent O ∧ (S.lower ι').Verifies O ∧ (X.lower ι').Names O ∧
    (X.lower ι').NamesShort O ∧ ∀ sk t x, (((S.lower ι').evaluate sk t x).eval O).map Prod.snd =
      (((L.left ι').point sk t x).eval O).map (Option.map fun q => (L.left ι').out q (O q))) :
    (S.lower ι).Consistent O ∧ (S.lower ι).Verifies O ∧ (X.lower ι).Names O ∧
    (X.lower ι).NamesShort O ∧ ∀ sk t x, (((S.lower ι).evaluate sk t x).eval O).map Prod.snd =
      (((L.left ι).point sk t x).eval O).map (Option.map fun q => (L.left ι).out q (O q)) := by
  have e := fun {α} {c : Comp _ _ α} (s : SameLaw (h.F O) (h.F' O) c) => s.subst (h.hι O) (h.hι' O)
  have s := h.hS O
  have x := h.hX O
  obtain ⟨l₁, l₂, ⟨l₃, l₄⟩, l₅, l₆⟩ := l
  refine ⟨fun a b c d pk m t y => ?_, fun a b c d => ?_, ⟨fun a b c d => ?_,
    fun a b c d m t y => ?_⟩, fun a b c d sh l' ck m₁ m₂ m₃ t y => ?_, fun a b c => ?_⟩
  · exact (e (s.fn ..)).trans ((l₁ a b c d pk (e (s.keyGen _) ▸ m) t y).trans
      (congrArg _ (e (s.evaluate ..)).symm))
  · exact (congrArg _ (e (s.verify ..))).trans ((l₂ a b c d).trans
      (congrArg _ (e (s.evaluate ..)).symm))
  · exact (l₃ a b c d).imp fun _ => (e (x.fn ..)).trans
  · exact (e (x.fn ..)).trans ((l₄ a b c d (e (s.validate ..) ▸ m) t y).trans (e (s.fn ..)).symm)
  · exact (e (x.fn ..)).trans ((l₅ a b c d sh l' ck (e (s.validate ..) ▸ m₁) (e (s.shorten _) ▸ m₂)
      (e (s.stored ..) ▸ m₃) t y).trans (e (s.fn ..)).symm)
  · refine (congrArg _ (e (s.evaluate ..))).trans ((l₆ a b c).trans (congrArg _ ?_))
    exact (eval_map ..).trans ((congrArg _ (e ((h.hL O).point ..)).symm).trans (eval_map ..).symm)

theorem secure (a : Secure ((S.lower ι').play (fun pk r => (good pk r).subst ι') Rom) (S.lower ι')
      (X.lower ι') (L.left ι') ((S.lower ι').simulator (L.left ι') (X.lower ι')) C red k) :
    Secure ((S.lower ι).play (fun pk r => (good pk r).subst ι) Rom) (S.lower ι) (X.lower ι)
      (L.left ι) ((S.lower ι).simulator (L.left ι) (X.lower ι)) C red.own k := by
  rw [← h.play] at a
  refine ⟨fun O => h.laws O (a.laws O), fun A n T w b c d e f => ?_, fun A n T w b c => ?_,
    fun A n T w b c => ?_, fun g p A n T w b c => ?_, a.popriv1, a.priv,
    fun lim A n T w b => ?_, a.key⟩
  all_goals try simp only [Reductions.own, Reductions.after, ownSpare_eq]
  · exact (a.omu _ n T w.own b c d e f).imp_left (h.aS.omuAdv_own A).symm.trans_le
  · have := a.poprf _ n T w.own b c
    rw [← ideal_lower h.hι h.hι' h.hS h.hX h.hL Pointwise.rom] at this
    erw [h.aS.ideal_own h.aL h.aX] at this
    simpa only [Scheme.play, h.aS.real_own] using this
  · rw [own_omu]
    exact (a.omuAll _ n T w.own b c).imp_left (h.aS.omuAdv_own A).symm.trans_le
  · exact (a.password g p _ n T w.own b c).imp_left (h.aS.pwAdv_own g p A).symm.trans_le
  · rw [simulated_same h.hι h.hι' h.hS h.hX h.hd]; exact a.sim lim A n T w b

/-- The statements about `S.lower ι'` also hold with the reductions `red.own`. Their simulators
still read through `ι'`. -/
theorem secure_own (a : Secure ((S.lower ι').play (fun pk r => (good pk r).subst ι') Rom) (S.lower ι')
      (X.lower ι') (L.left ι') ((S.lower ι').simulator (L.left ι') (X.lower ι')) C red k) :
    Secure ((S.lower ι').play (fun pk r => (good pk r).subst ι') Rom) (S.lower ι')
      (X.lower ι') (L.left ι') ((S.lower ι').simulator (L.left ι') (X.lower ι')) C red.own k := by
  have b := h.secure a
  rw [h.play] at b
  exact { a with
    omu := b.omu, omuAll := b.omuAll, password := b.password
    poprf := fun A => ideal_lower h.hι h.hι' h.hS h.hX h.hL Pointwise.rom A ▸ b.poprf A }

theorem verifiable (a : Verifiable ((S.lower ι').play (fun pk r => (good pk r).subst ι') Rom)
      (S.lower ι') (X.lower ι') k) :
    Verifiable ((S.lower ι).play (fun pk r => (good pk r).subst ι) Rom) (S.lower ι) (X.lower ι) k := by
  rw [← h.play] at a
  exact { a with
    exact := fun r A n T w b => by
      rw [simulated_same h.hι h.hι' h.hS h.hX h.hd]; exact a.exact r A n T w b }

end Lazier
end Lower

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

/-- `lazyRead` can stand for the bridge. -/
noncomputable def lazier (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k) (Good) :
    Lazier (typed (C.wire c k) (attempts (C.wire c k)) Good) (lastT (C.wire c k) Good) (clientSim (C.wire c k) Good)
     
      (lazyRead (bridge h (proofBytes h f))) (bridge h (proofBytes h f)).lower
      (goodKey (C.wire c k) Good) where
  F O := lazyFn O _
  F' := fullFn _
  hι O := eval_lazyRead O _
  hι' := eval_lower _
  hS O := (lazy_agree h f s z O).typed Good (lazy_agree h f s z O).attempts
  hX O := (lazy_agree h f s z O).clientSim Good
  hL O := (lazy_agree h f s z O).lastT Good
  hg O := (lazy_agree h f s z O).goodKey Good
  hd H m l := ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩, by
    simp only [typed, hashStr, eval_map, eval_ask, PMF.pure_map]; rfl⟩
  name := rfl
  aS := lazy_avoids ..
  aX := lazy_clientSim_avoids ..
  aL := lazy_last_avoids ..

end Sylvanite.Final

