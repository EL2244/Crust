import Sylvanite.Proof.Math.Uc.Tie
import Sylvanite.Proof.Math.Uc.Inst
/-! Lowerings that compute the same give one real world. -/
namespace Sylvanite.Final.Uc
open Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec}
  {Leak α : Type} {Y : Parties C N Leak} {Good : P.PkWit → Prop} {X : (typed W Y Good).ClientSim}
  {L : (typed W Y Good).Last} {Ec : (typed W Y Good).Echo X}
  {ι ι' : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}

theorem Coupled.of_eq {β : Type} {r : β → β → Prop} (hr : ∀ a, r a a) {p p' : PMF β} (e : p = p') :
    Coupled r p p' :=
  ⟨p.map fun a => (a, a), by rw [PMF.map_comp]; exact PMF.map_id p,
    by rw [PMF.map_comp, ← e]; exact PMF.map_id p, fun x hx => by
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; exact hr a⟩

theorem both_refl {β : Type} {r : β → β → Prop} (hr : ∀ a, r a a) (x : Leak × Option β) :
    Both r x x := ⟨rfl, by cases x.2; exacts [.none, .some (hr _)]⟩

def Agrees.refines {O H} (h : Agrees L Ec ι O H) (h' : Agrees L Ec ι' O H) :
    ((typed W Y Good).lower ι).Refines ((typed W Y Good).lower ι') O where
  sk := Eq
  ck := Eq
  st := Eq
  consts := ⟨rfl, rfl, rfl, rfl, rfl⟩
  derive m _ l := by
    have e : ((typed W Y Good).derive m l).eval H =
        PMF.pure (encD (Hash.digest (H (.inl (deriveIn C m l))))) := by
      simp [typed, hashStr, PMF.pure_map]
    exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩,
      (h.derive m l).trans e, (h'.derive m l).trans e⟩
  keyGen s _ := Coupled.of_eq (both_refl fun _ => ⟨rfl, rfl⟩) ((h.keyGen s).trans (h'.keyGen s).symm)
  names _ _ e := e ▸ ⟨rfl, rfl⟩
  blindEval _ _ t r e := e ▸ (h.blindEval _ t r).trans (h'.blindEval _ t r).symm
  evaluate _ _ t x e := e ▸ (h.evaluate _ t x).trans (h'.evaluate _ t x).symm
  verify _ _ t x y e := e ▸ (h.verify _ t x y).trans (h'.verify _ t x y).symm
  upkeep _ _ e := e ▸ (h.upkeep _).trans (h'.upkeep _).symm
  validate pk r := Coupled.of_eq (both_refl fun _ => rfl) ((h.validate pk r).trans (h'.validate pk r).symm)
  shorten pk _ _ _ _ := (h.shorten pk).trans (h'.shorten pk).symm
  stored sh r := Coupled.of_eq (both_refl fun _ => rfl) ((h.stored sh r).trans (h'.stored sh r).symm)
  cref _ _ e := e ▸ rfl
  blind _ _ t xs e := e ▸ Coupled.of_eq (both_refl fun _ => ⟨rfl, rfl⟩)
    ((h.blind _ t xs).trans (h'.blind _ t xs).symm)
  finalize _ _ r e := e ▸ Coupled.of_eq (fun _ => ⟨rfl, rfl⟩)
    ((h.finalize _ r).trans (h'.finalize _ r).symm)
  fn pk r t x := (h.fn pk r t x).trans (h'.fn pk r t x).symm

/-- The real world of `scheme` is that of any lowering that agrees with the bridge. -/
theorem real_lowering (T : Final.Setting C N) {Y : Parties C N Leak} {X : (typed T.W Y Good).ClientSim}
    {L : (typed T.W Y Good).Last} {Ec : (typed T.W Y Good).Echo X}
    (h : ∀ O, Agrees L Ec ι O (T.ext O)) {M : Model Bytes (RB Bytes Block)} {ok} (p : M.Pointwise ok)
    {free} (lim) (Z : Env M free Leak α) :
    real (scheme T.W Y Good T.β) lim Z = real ((typed T.W Y Good).lower ι) lim Z :=
  real_pointwise p (fun O _ => ⟨(agrees_lower T L Ec O).refines (h O)⟩) lim Z

end Sylvanite.Final.Uc
