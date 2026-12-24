import Faest.Proof.Suf
import Faest.Proof.Efficiency
/-! Queries of the SUF reductions. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem sufTreeAdv_ro {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (t : Tag) :
    AtMost (S := C.TreeSig) (isTreeRO t) (C.sufTreeAdv A) (C.qhat q qs t) := by
  have hA := guard_bounded hA
  unfold sufTreeAdv
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_keyGen _ 0) fun kp => AtMost.map ?_ _
  have hro : ∀ x : Query, AtMost (S := C.TreeSig) (isTreeRO t) (ask (S := C.TreeSig) (.ro x))
      (if hasTag t x then 1 else 0) := fun x => atMost_ask (S := C.TreeSig) (p := isTreeRO t) (.ro x)
  refine AtMost.mono ?_ (costGame_le q qs t)
  unfold costGame
  exact atMost_simRun (S := C.TreeSig) (ro := fun x => ask (S := C.TreeSig) (.ro x)) (p' := isTreeRO t)
    (P := hasTag t) (pk := kp.2) hro
    (body := fun mu δ ch1 ch2 st => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
      C.run (fun x => ask (S := C.TreeSig) (.ro x)) (C.treeBody kp.1 kp.2 mu δ ch1 ch2 o) st)
    (fun inp => atMost_hash .H20 inp _)
    (fun mu δ c1 c2 st => AtMost.bind0 (atMost_ask (S := C.TreeSig) (p := isTreeRO t) (.tree mu δ))
      fun o => atMost_run hro (atMost_treeBody kp.1 kp.2 mu δ c1 c2 o) st)
    (fun m σ => atMost_verify kp.2 m σ) (p₁ := C.isRO t) (fun _ => rfl) ((hA kp.2).1 t) (hA kp.2).2

theorem sprAdv_ro {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (t : Tag) :
    AtMost (S := C.SprSig) (sprTag t) (C.sprAdv A) (C.qhatS q qs t) := by
  unfold sprAdv
  simp only [bind_eq, pure_eq]
  exact AtMost.bind0 (atMost_keyGen _ 0) fun kp => (atMost_sufRun_tag hA kp.2 t).map _

theorem sufInjAdv_QB {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    C.QB (C.sufInjAdv A) (C.qhatS q qs) := fun t => by
  unfold sufInjAdv
  simp only [bind_eq, pure_eq]
  exact AtMost.bind0 (atMost_keyGen _ 0) fun kp => (suf_count hA kp.2 t).map _

end Ctx
end Faest
