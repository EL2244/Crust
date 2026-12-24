import Sylvanite.Spec.Code.FaultDefs
import Sylvanite.Proof.Impl.Api
import Sylvanite.Proof.Math.Fault
/-! The fault check of BlindEvaluate. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api

private theorem of_bind {α β} {x : Result α} {f : α → Result β} {y} (h : Std.bind x f = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, (bind_ok a f).symm.trans h⟩
  | vis e k => exact (vis_not_ok ((bind_vis e k f).symm.trans h)).elim
  | div => exact (div_not_ok ((bind_div f).symm.trans h)).elim

variable {cx : params_ctx.Ctx} {n : Sizes} (L : Lengths cx n) (S : Server cx) (T : Total cx.s.id)

include L S in
open Classical in
private theorem checked {srv : api.Server} (req info) (hc : srv.cx = cx) : srv.blind_evaluate req info =
    if Fits n req then
      if Damaged srv then bad .Fault else via (server.blind_evaluate cx srv.key info req) fun r =>
        if srv.check then Std.bind (api.Server.again srv req info) (srv.conclude r) else good r
    else bad .InvalidRequest := by
  obtain ⟨lo, e1, h1⟩ := WP.spec_imp_exists L.minReq
  obtain ⟨hi, e2, h2⟩ := WP.spec_imp_exists L.maxReq
  rw [S.checked srv req info lo hi hc e1 e2, h1, h2]
  by_cases f : Fits n req
  · rw [if_pos f]; exact if_pos f
  · rw [if_neg f]; exact if_neg f

include S T in
/-- The proof check refuses, or both computations give one response. -/
private theorem honest {srv} (h : IsServer cx srv) (req info) :
    (server.verify_request cx srv.key.key info req = .ok none ∧
      server.blind_evaluate cx srv.key info req = .ok (.Err .InvalidRequest)) ∨
    ∃ p r, server.verify_request cx srv.key.key info req = .ok (some p) ∧
      server.blind_evaluate cx srv.key info req = .ok (.Ok r) ∧ srv.again req info = .ok r := by
  have sv : IsSrv cx.s.id srv := by
    obtain ⟨sk, key, c, e, rfl⟩ := h
    refine ⟨serverOf cx sk key, .inl ⟨sk, by rw [S.load, e, via_ok]⟩, ?_⟩
    cases c
    exacts [.inr (S.skip _), .inl rfl]
  obtain ⟨r, e⟩ := ((T.server _ sv).2.2.2.2.2 req info).1
  rw [S.blindEvaluate _ _ _ h] at e
  obtain ⟨r0, e0, -⟩ := of_bind e
  have e1 := e0
  unfold server.blind_evaluate at e1
  obtain ⟨o, eo, e1⟩ := of_bind e1
  cases o with
  | none => cases ok_injective e1; exact .inl ⟨eo, e0⟩
  | some p =>
    obtain ⟨u, v⟩ := p
    have : ∃ y, r0 = .Ok y := by
      iterate 5 obtain ⟨_, -, e1⟩ := of_bind e1
      exact ⟨_, (ok_injective e1).symm⟩
    obtain ⟨y, rfl⟩ := this
    have := S.again srv req info srv.key.st srv.key.st y h e0
    rw [show ({ srv with key := { srv.key with st := srv.key.st }, second := srv.key.st } : api.Server) = srv by
      obtain ⟨_, _, _, -, rfl⟩ := h; rfl, show ({ srv.key with st := srv.key.st } : server.ServerKey) = srv.key from rfl,
      e0, via_ok] at this
    obtain ⟨o, ea, this⟩ := of_bind this
    cases ok_injective this
    exact .inr ⟨_, _, eo, e0, ea⟩

open Classical in
/-- `faulty` with the check on, as one expression. -/
noncomputable def struck (n : Sizes) (srv : api.Server) (x : Hit) (req info : Str) : Out Buf :=
  if Fits n req then
    Std.bind x.before.damaged fun b => if b then bad .Fault else
      via (server.blind_evaluate srv.cx srv.key info req) fun r =>
        Std.bind (srv.again req info) fun o => x.after.conclude (x.f r) (x.g o)
  else bad .InvalidRequest

include L in
private theorem faulty_eq {srv : api.Server} (hc : srv.cx = cx) (c : srv.check = true) (x req info) :
    faulty srv x req info = struck n srv x req info := by
  subst hc
  obtain ⟨lo, e1, h1⟩ := WP.spec_imp_exists L.minReq
  obtain ⟨hi, e2, h2⟩ := WP.spec_imp_exists L.maxReq
  simp only [faulty, Leak.Of.sylvanite_core.api.Server.blind_evaluate.calling, struck, Fits, e1, e2, bind_tc_ok, c,
    if_true, ← h1, ← h2]
  split
  · rw [if_neg (by scalar_tac)]; rfl
  split
  · rw [if_neg (by scalar_tac)]; rfl
  rw [if_pos (by scalar_tac : lo.val ≤ req.length ∧ req.length ≤ hi.val)]
  refine congrArg (Std.bind _) (funext fun b => ?_)
  split; · rfl
  refine (bind_assoc_eq ..).trans (congrArg (Std.bind _) (funext fun r => ?_))
  cases r with
  | Err e => simp [widen_eq]
  | Ok r =>
    simp only [sylvanite_ct.hide_ref, bind_tc_ok]
    exact (bind_assoc_eq ..).trans (congrArg (Std.bind _) (funext fun o => bind_ok ..))

private theorem faultless (srv : api.Server) : faulty srv ⟨srv, srv, id, id⟩ = srv.blind_evaluate := by
  funext req info
  unfold faulty Leak.Of.sylvanite_core.api.Server.blind_evaluate.calling api.Server.blind_evaluate
  refine congrArg (Std.bind _) (funext fun _ => ?_)
  split; · rfl
  refine congrArg (Std.bind _) (funext fun _ => ?_)
  dsimp only
  split; · rfl
  refine congrArg (Std.bind _) (funext fun _ => ?_)
  split; · rfl
  refine (bind_assoc_eq ..).trans (congrArg (Std.bind _) (funext fun r => ?_))
  cases r with
  | Err e => exact bind_ok ..
  | Ok r =>
    refine (bind_ok ..).trans ?_
    simp only [sylvanite_ct.hide_ref, bind_tc_ok, id]
    split; swap; · rfl
    exact (bind_assoc_eq ..).trans (congrArg (Std.bind _) (funext fun o => bind_ok ..))

include L S T in
theorem tolerant : Tolerant cx n := by
  classical
  have cxOf : ∀ {srv}, IsServer cx srv → srv.cx = cx := by rintro _ ⟨_, _, _, -, rfl⟩; rfl
  have single : ∀ srv (x : Hit) req info, IsServer cx srv → srv.check = true → x.Single →
      faulty srv x req info = srv.blind_evaluate req info ∨ faulty srv x req info = bad .Fault := by
    intro srv x req info h ck hx
    rw [faulty_eq L (cxOf h) ck]
    unfold struck
    split; swap
    · rename_i f; left; rw [checked L S req info (cxOf h), if_neg f]
    rw [damaged_eq, bind_ok, S.blindEvaluate _ _ _ h, cxOf h]
    by_cases b : Damaged x.before
    · right; simp [b]
    rcases honest S T h req info with ⟨-, e⟩ | ⟨p, r, -, e, ea⟩
    · left; simp [b, e]
    simp only [b, decide_false, Bool.false_eq_true, if_false, e, via_ok, ea, bind_ok, S.conclude]
    split; swap; · exact .inr rfl
    rename_i c
    rcases hx with d | d | d | d
    · exact absurd d b
    · exact absurd d c.1
    · left; rw [d]; rfl
    · left; rw [c.2, d]; rfl
  refine ⟨faultless, fun srv req info hc d => ?_, fun srv x w req info h c hw => ?_,
    fun srv f req info r h ck e => ?_, single, fun srv x h ck hx A m => ?_⟩
  · simp [checked L S req info hc, d]
  · cases w with
    | early => simp [faulty_eq L (cxOf h) c, struck, told, damaged_eq, show Damaged x.before from hw]
    | late =>
      obtain ⟨b, a⟩ := hw
      rw [faulty_eq L (cxOf h) c]
      unfold struck told
      split; swap; · rfl
      rw [damaged_eq, bind_ok, cxOf h]
      rcases honest S T h req info with ⟨v, e⟩ | ⟨p, r, v, e, ea⟩ <;> simp [b, a, v, e, *, S.conclude, err]
    | past => rw [show x = _ from hw, faultless]; rfl
  · have fits : Fits n req := by
      by_contra f
      rw [checked L S req info (cxOf h), if_neg f] at e
      cases ok_injective e
    rw [S.blindEvaluate _ _ _ h] at e
    rcases honest S T h req info with ⟨-, e'⟩ | ⟨p, r', -, e', ea⟩ <;> rw [e'] at e
    · rw [via_err] at e; cases ok_injective e
    rw [via_ok] at e
    cases ok_injective e
    simp only [faulty_eq L (cxOf h) ck, struck, fits, if_true, damaged_eq, bind_ok, h.whole, decide_false, Bool.false_eq_true, if_false, cxOf h,
      e', via_ok, ea, S.conclude, not_false_eq_true, true_and, id]
    refine ⟨?_, by simp only [eq_comm]⟩
    split
    · rename_i c; rw [c]
    · rfl
  · exact Fault.oneNumber _ _ _ (fun i q => single srv (x i q) q.1 q.2 h ck (hx i q)) A m

theorem tolerates {s n} (h : Refines s n) (T : Total s.id) : Tolerates s n := by
  obtain ⟨cx, e, rfl, L, -, -, S, -⟩ := h
  exact ⟨cx, e, tolerant L S T⟩

end Sylvanite.Impl.Api
