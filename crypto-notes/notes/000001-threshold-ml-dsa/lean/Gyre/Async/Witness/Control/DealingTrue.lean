import Gyre.Async.Proof.Model.DealingWit
import Gyre.Async.Proof.Model.OutputOpen

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def blank (σ : St) : Out ℕ Z := (madeOut σ keygenSid).getD ⟨keygenSid, ⟨committee1, none, [], []⟩⟩

def hsOf (σ : St) : Sd := ⟨⟨0, .reshare, committee2, 6, 1, lives⟩, (blank σ).chain⟩

def reshareOn : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.committee committee2), .approve a (.task .reshare 6 (some (blank σ)) committee1 committee2)]) ++
      reading (.opn (hsOf σ)) ++ each fun a => [.loc a (.join (hsOf σ))]] ++
  dealing hsOf ++ giving hsOf 3 ++ deciding hsOf .fix (fun σ => .fix (hsOf σ) (acksOf σ (hsOf σ))) ++
  opening hsOf .coms ++ opening hsOf .rho ++ opening hsOf .pub ++ showing hsOf committee1

def keygenVals (c : Ctx Z Z ℕ) (D : Stmts ℕ Z) (k : ℕ) : Z :=
  if k < keygenSid.chunks' then
    c.newVal keygenSid (c.shape Faults.none keygenSid 1 D)
      [(.pre 0, padded keygenSid.f (c.stepVals Faults.none keygenSid ⟨[D], [], none, []⟩ (.pre 0) (c.truePt keygenSid 0)))]
      (Output.trueWires c Faults.none keygenSid D) k
  else 0

theorem valuesAre_keygen {c : Ctx Z Z ℕ} (hc : c.circ = circ) {σ : St} {ys : ℕ → Z}
    (h : c.ValuesAre Faults.none σ keygenSid ys) : ∃ D, σ.Had (.held (.deal keygenSid 1 D)) ∧ ys = keygenVals c D := by
  obtain ⟨pub, hP, hys⟩ := h
  refine ⟨pub.deal, Output.presc_held hP, funext fun k => ?_⟩
  have hr := Output.presc_reads hP (by simp [Step.needs])
  rw [hc] at hr
  obtain ⟨⟨st, xs⟩, hv, rfl⟩ := List.map_eq_singleton_iff.1 (show pub.vals.map (·.1) = [.pre 0] from hr)
  have ht := hP.2.2.2.1 (.pre 0, xs) (by rw [hv]; exact List.mem_singleton_self _)
  cases ht with
  | @mk _ vals j _ hn hj hsub hxs =>
    obtain ⟨rfl, hm⟩ := Output.needsOn_spec (by simp [Step.needs]) hn
    rw [hc] at hm
    obtain rfl : vals = [] := List.map_eq_nil_iff.1 hm
    rw [hys, Output.presc_shape hP, Output.presc_wires hP, hv, show xs = _ from hxs]
    rfl

theorem bitsOk_of {c : Ctx Z Z ℕ} (hc : c.circ = circ) : c.BitsOk := by
  intro s η x vals _ _ _ j _
  simp [binaryOpenings, Ctx.newShare, Ctx.newChunk, hc, circ, Form.ev]

theorem preFree_of {c : Ctx Z Z ℕ} (hc : c.circ = circ) : PreFree c := fun s η k => hc ▸ preFree s η k

def wrongKeyB (c : Ctx Z Z ℕ) (σ : St) : Bool :=
  someB σ fun y => match y with
    | .holds o => decide (o.sid.src ≠ [] ∧ o.sid.origin = keygenSid) &&
        σ.procs.all fun x => x.mem.all fun z => match z with
          | .held (.deal s b D) => decide (s = keygenSid ∧ b = 1 → o.body.key ≠ some (c.keyOn keygenSid.f' (keygenVals c D)))
          | _ => true
    | _ => false

theorem not_outputsTrue {c : Ctx Z Z ℕ} (hc : c.circ = circ) (σ : St) (h : wrongKeyB c σ = true) :
    ¬ c.OutputsTrue Faults.none σ := by
  intro hO
  obtain ⟨y, hy, h1⟩ := someB_sound h
  split at h1
  · rw [Bool.and_eq_true] at h1
    obtain ⟨hs, ho⟩ := of_decide_eq_true h1.1
    obtain ⟨-, -, ys, hv, hk, -⟩ := hO (bitsOk_of hc) _ hy
    rw [ho] at hv hk
    obtain ⟨D, ⟨x, hx, hD⟩, rfl⟩ := valuesAre_keygen hc hv
    rw [if_neg hs] at hk
    exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h1.2 x hx) _ hD) ⟨rfl, rfl⟩ hk
  · cases h1

def reshareTo (r : Committee ℕ) (σ : St) : Sd :=
  ⟨⟨0, .reshare, r, 6, 1, [some 0, some 1, some 2, some 9]⟩, (blank σ).chain⟩

def shareFour (e : Z) (σ : St) : Share Z := ((ctx.readShare 3 (blank σ) 4).getD []).modify 0 (· + (e, 0))

def reshareHd (c : Ctx Z Z ℕ) (r : Committee ℕ) (e : Z) (σ : St) : Header ℕ Z :=
  c.mkHeader (reshareTo r σ) 4 [] [1] (keys 3) (shareFour e σ)

def reshareDeals (c : Ctx Z Z ℕ) (r : Committee ℕ) (e : Z) (ds : List ℕ) : List (St → List Ac) :=
  keygenDeal ++ keygenKing ++ keygenRest ++
  [fun σ => (each fun a => [.approve a (.committee r), .approve a (.task .reshare 6 (some (blank σ)) committee1 r)]) ++
      reading (.opn (reshareTo r σ)) ++ each fun a => [.loc a (.join (reshareTo r σ))],
    fun σ => each fun a => [dealBy (reshareTo r σ) 1 a, sentBy (reshareTo r σ) 4 a (.deal (reshareHd c r e σ)
      (Ctx.keyOf (keys 3) (a + 1)) (c.mkItem (reshareTo r σ) 4 [] [1] (keys 3) (shareFour e σ) (a + 1)))],
    fun σ => each fun a => testBy σ (reshareTo r σ) 1 a (ds.erase (a + 1))] ++
  deciding (reshareTo r) (.deal 1) fun σ => .deal (reshareTo r σ) 1 (lastOf σ (reshareTo r σ) 1 [1, 2, 3] ++
    [(4, saidBy (reshareTo r σ) 1 4 1 [some ⟨hdOf σ (reshareTo r σ) 1 0, true, false⟩,
      some ⟨hdOf σ (reshareTo r σ) 1 1, true, false⟩, none, some ⟨reshareHd c r e σ, true, false⟩])])

def ctxCom : Ctx Z Z ℕ :=
  { ctx with forms := fun s i prev _ _ _ k =>
      if prev = [] ∧ 0 < s.chunks then
        if k = 2 then ⟨(LinearMap.proj (Val.opn 0) : (Val → Z) →ₗ[Z] Z) + LinearMap.proj (Val.share 0),
          -((Ctx.comOf s i 0).getD 0).2⟩
        else ⟨0, 0⟩
      else dealForms s prev k }

theorem goodCom : ctxCom.Good :=
  { good with
    complete := by
      intro s i prev N roots x h
      by_cases hs : prev = [] ∧ 0 < s.chunks
      · have e := (h hs.1 0 hs.2).2
        simp [ctxCom, hs, Form.ev, e, Ctx.com, ctx]
      · simp [ctxCom, dealForms, hs, Form.ev]
    forms_dealt := by
      intro s i prev N roots ms j x y h
      simp only [ctxCom]
      split
      · next hs =>
        split
        · simp only [LinearMap.add_apply, LinearMap.coe_proj, Function.eval]
          rw [h (.opn 0) (by simp [Ctx.layout, hs.1, hs.2]), h (.share 0) (by simp [Ctx.layout, hs.1, hs.2])]
        · rfl
      · exact good.forms_dealt s i prev N roots ms j x y h }

end BoxD

end Gyre.Async
