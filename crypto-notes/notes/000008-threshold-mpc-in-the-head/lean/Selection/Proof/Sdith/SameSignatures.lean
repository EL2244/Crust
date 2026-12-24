import Selection.Proof.Sdith.Recover
/-! Both tables give the same signatures. -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure ev_lift det_bind det_ask det_lift lift_det)
variable {P : Params} {α : Type}

theorem grows_value (i : Indices P) (f : Fns P) (salt root) : Grows i f salt (value f salt root) := by
  intro v ⟨c, hc, hd⟩
  have := cover_range i hc
  have := hd.le
  exact ⟨value_left f salt root (by omega), value_right f salt root (by omega)⟩

attribute [local irreducible] sampleChallenge prove expand encode link

theorem encode_compact (f : Fns P) (pk w salt root row) :
    let p := ev (S := O P) f (preFrom pk w salt root)
    let ch := ev (S := O P) f (sampleChallenge row)
    ev (S := O P) f (compactEncode p.1 p.2.1 row ((compact P).phi ch (sketch P (nodesOf f salt [(1, root)])))) =
      ev (S := O P) f (encode p.1 p.2.1 row ((scheme P).phi ch p.2.2)) := by
  intro p ch
  have hs : p.1.salt = salt := by simp only [p, ev_preFrom, prove, ev_bind, ev_pure]
  rw [compactEncode, ev_bind]
  cases h : ev (S := O P) f (sampleChallenge row) with
  | none => simp only [encode, ev_bind, h]
  | some c =>
    obtain ⟨n, i⟩ := c
    simp only [ch, h, ev_bind, hs]
    rw [openedNodes_phi (grows_value i f salt root) fun u hu ⟨c, hc, hd⟩ =>
      nodes_root f salt root (by have := cover_range i hc; have := hd.le; omega) hu, phi_preFrom]

theorem sameSignatures : SameSignatures := by
  intro P F pk w μ g
  generalize hG : (fun | .other q => F (.other q) | .g j _ => j.elim0 | .last ι μ c => F (.last ι μ c) :
    (compact P).Functions) = G
  have others {α : Type} (p : Prog (O P) α) : withFns G ((compact P).others p) = withFns (othersOf F) p := by
    simp only [withFns, Scheme.others, lift_lift, ← hG]; rfl
  have inp (pub a) : (compact P).inp pub a = pure (link pub (vecBits a)) := rfl
  have row (ι) : withFns G ((compact P).row ι μ) = .pure #v[lastOf F ι μ] := by rw [← hG]; rfl
  simp only [Scheme.fin, Scheme.challenge, bind_eq, pure_eq, Ratio.withFns_bind, Ratio.withFns_pure, others, inp, row,
    withFns_others, pre, compactPre, withFns_det (det_preFrom ..), withFns_det (det_expand ..),
    withFns_det (det_prove ..), pure_bind', bind_assoc', withFns_det' F (det_inp _ _), withFns_det' F (det_row _ _),
    ev_inp, ev_row, withFns_det (det_sample _), withFns_det (det_encode ..), withFns_det (det_compactEncode ..),
    expect_bind, expect_pure]
  refine congrArg _ (funext fun salt => congrArg _ (funext fun root => ?_))
  rw [← encode_compact, ev_preFrom, ← leaves_root, ev_expand]

end Selection.Sdith
