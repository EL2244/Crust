import Nunatak.Engine.Proof.Delivers.BesideRun
/-! # The bodies of a corrupt signer, one by one

One body as a step of the engine, the bodies up to a given one when the honest signer takes all before it, and a body that
the honest signer refuses. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr Ex.trc turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

namespace Ctx
variable [EarlyRule] {G : Ctx F M} (W : World) {me : Signer} {change : Change F M} {rq : Request} {sd : Sid}
  {pre : List (Run F M)}
/-- The answer and the states after body `k` of the corrupt signer. -/
def afterBody (G : Ctx F M) (me : Signer) (change : Change F M) (rq : Request) (sd : Sid) (i k : ℕ) (z : RState F M)
    (st : Protocol.State M) : Option Bool × RState F M × Protocol.State M :=
  G.afterTake z i (G.runAt o me (change (G.liar me rq sd)) rq sd k) rq sd ((G.exTrue o rq sd).P (1 - me))
    ((G.exTrue o rq sd).bodyc o me (change (G.liar me rq sd)) k) ((G.exTrue o rq sd).resultc o me (change (G.liar me rq sd)) k) st

theorem on_body (hc : G.c.At rq.plan.roles (roleOf me)) {k : ℕ} {z : RState F M}
    (hz : z.runs = pre ++ [G.runAt o me (change (G.liar me rq sd)) rq sd k]) (st : Protocol.State M) :
    On o (fun x => x.1 = ((G.exTrue o rq sd).resultc o me (change (G.liar me rq sd)) k).1 ∧
        (x.1.map (·.2), x.2) = afterBody o G me change rq sd pre.length k z st)
      (G.eng W (.inr (.body pre.length ((G.exTrue o rq sd).bodyc o me (change (G.liar me rq sd)) k))) (z, st)) := by
  have hi : z.runs[pre.length]? = some (G.runAt o me (change (G.liar me rq sd)) rq sd k) := by simp [hz]
  have hrq : (G.runAt o me (change (G.liar me rq sd)) rq sd k).request = some rq := Ex.run_request _ _ _ _ _
  have hc' : G.c.At rq.plan.roles (roleOf (1 - (G.runAt o me (change (G.liar me rq sd)) rq sd k).me)) := by
    rw [show (G.runAt o me (change (G.liar me rq sd)) rq sd k).me = 1 - me from rfl, other_other]; exact hc
  simp only [engine, hi, hrq, if_pos hc']
  have h1 := G.on_takeBody_reply W o (z := z) (i := pre.length) (sd := sd) (P := (G.exTrue o rq sd).P (1 - me))
    ((G.exTrue o rq sd).bodyc o me (change (G.liar me rq sd)) k) st hrq rfl rfl rfl rfl hc'
  have h2 := G.on_takeBody W o (z := z) (i := pre.length) (sd := sd) (P := (G.exTrue o rq sd).P (1 - me))
    ((G.exTrue o rq sd).bodyc o me (change (G.liar me rq sd)) k) st hrq rfl rfl rfl rfl
  rw [show Run.inputs F M G.a.2 (G.runAt o me (change (G.liar me rq sd)) rq sd k) rq sd (G.seeds rq sd) = _ from
    G.inputs_true o rq sd _ _ _ _] at h1 h2
  exact on_and o h1 h2

/-- One body: the network computes it, which changes no note but the forger's keys, and the honest signer takes or refuses it. -/
theorem on_bodies_succ (hc : G.c.At rq.plan.roles (roleOf me)) {k n : ℕ} (hk : who k = me) {z : RState F M}
    (hz : z.runs = pre ++ [G.runAt o me (change (G.liar me rq sd)) rq sd k]) (st : Protocol.State M)
    {Φ : Bool × RState F M × Protocol.State M → Prop}
    (h : ∀ z' : RState F M, z'.runs = z.runs → Keeps z z' → Quiet z z' →
      match ((G.exTrue o rq sd).resultc o me (change (G.liar me rq sd)) k).1 with
      | none => Φ (false, (afterBody o G me change rq sd pre.length k z' st).2)
      | some (_, true) => Φ (true, (afterBody o G me change rq sd pre.length k z' st).2)
      | some (out, false) => out = some ((G.exTrue o rq sd).bodyc o me (change (G.liar me rq sd)) (k + 1)) ∧
        On o Φ ((G.bodiesFrom o W me change rq sd pre.length n (k + 2)).serve (G.eng W)
          (afterBody o G me change rq sd pre.length k z' st).2)) :
    On o Φ ((G.bodiesFrom o W me change rq sd pre.length (n + 1) k).serve (G.eng W) (z, st)) := by
  rw [bodiesFrom, bodies, serve_seq]
  refine on_seq o (on_and o (on_hash_any o W _ z st) (on_hash_plain o W (plain_nextBody _ _ _) z st)) ?_
  rintro ⟨b, z', st'⟩ ⟨⟨rfl, h2, h3⟩, h4, h5⟩
  dsimp only at h2 h3 h4 h5 ⊢
  rw [h4, liar_next, ev_nextBody, ← Ex.bodyc_own o (G.exTrue o rq sd) (ch := change (G.liar me rq sd)) hk,
    serve_seq, Net.ask, serve_call]
  refine on_seq o (on_body o W hc (h2.trans hz) st') ?_
  rintro ⟨x, u⟩ ⟨e1, e2⟩
  have := h z' h2 h3 h5
  dsimp only at e1 e2 ⊢
  rw [← e1, ← e2] at this
  obtain _ | ⟨out, _ | _⟩ := x
  · exact this
  · obtain ⟨rfl, go⟩ := this
    rw [bodiesFrom, Ex.said_step] at go
    exact go
  · exact this

omit [EarlyRule] in
theorem ran_answer {ch : RunState F M → Body F → Body F} (hs : Shapely ch) {k : ℕ} (hk : who k = me)
    (hT : k < (G.exTrue o rq sd).T + 10) (ht : (G.exTrue o rq sd).Takenc o me ch k) :
    ran (G.runAt o me ch rq sd k) ((G.exTrue o rq sd).resultc o me ch k) = G.runAt o me ch rq sd (k + 2) := by
  rw [Ex.resultc_answer hs hk hT.le ht]
  exact congrArg (fun b => (G.exTrue o rq sd).run _ _ b _) (decide_eq_false fun x => Ex.heard_not_delivered hs hT x.1)
/-- The coins that the corrupt signer shows are true. -/
def CoinsTrue (G : Ctx F M) (me : Signer) (ch : RunState F M → Body F → Body F) (rq : Request) (sd : Sid) : Prop :=
  ∀ k, who k = me → G.TrueCoin (G.runAt o me ch rq sd k) rq sd ((G.exTrue o rq sd).bodyc o me ch k)

/-- The bodies up to body `k + 2 m`, when the honest signer takes all before it. -/
theorem on_until (hc : G.c.At rq.plan.roles (roleOf me)) (hs : Shapely (change (G.liar me rq sd))) {st : Protocol.State M}
    {Φ : Bool × RState F M × Protocol.State M → Prop} (m : ℕ) : ∀ (k n : ℕ) (z : RState F M), who k = me →
    k + 2 * m ≤ (G.exTrue o rq sd).T + 11 →
    (∀ k' < k + 2 * m, who k' = me → (G.exTrue o rq sd).Takenc o me (change (G.liar me rq sd)) k') →
    z.runs = pre ++ [G.runAt o me (change (G.liar me rq sd)) rq sd k] →
    (∀ z' : RState F M, z'.runs = pre ++ [G.runAt o me (change (G.liar me rq sd)) rq sd (k + 2 * m)] → Keeps z z' →
      (CoinsTrue o G me (change (G.liar me rq sd)) rq sd → Quiet z z') →
      On o Φ ((G.bodiesFrom o W me change rq sd pre.length n (k + 2 * m)).serve (G.eng W) (z', st))) →
    On o Φ ((G.bodiesFrom o W me change rq sd pre.length (n + m) k).serve (G.eng W) (z, st)) := by
  induction m with
  | zero => exact fun k n z _ _ _ hz go => go z hz (Keeps.refl z) fun _ => Quiet.refl z
  | succ m ih =>
    intro k n z hk hT ht hz go
    have tk := ht k (by omega) hk
    have hlt : k < (G.exTrue o rq sd).T + 10 := by omega
    have nd := Ex.heard_not_delivered (e := G.exTrue o rq sd) (o := o) (j := me) hs hlt
    have res := Ex.resultc_answer hs hk hlt.le tk
    refine on_bodies_succ o W hc hk hz st fun z' h1 h2 h3 => ?_
    have hd : ¬ ((G.exTrue o rq sd).resultc o me (change (G.liar me rq sd)) k).2.delivered := by rw [res]; exact nd
    rw [afterBody, G.after_go _ _ _ _ _ _ _ _ _ (congrArg Prod.fst res) hd, congrArg Prod.fst res, decide_eq_false nd]
    refine ⟨rfl, ih (k + 2) n _ ((who_succ_succ k).trans hk) (by omega) (fun k' h => ht k' (by omega)) ?_
      fun z'' e1 e2 e3 => ?_⟩
    · rw [marked_runs, h1, hz, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, ran_answer o hs hk hlt tk]
    · rw [show k + 2 + 2 * m = k + 2 * (m + 1) by omega] at e1 ⊢
      exact go z'' e1 ((h2.trans (G.marked_keeps ..)).trans e2) fun c => (h3.trans (G.marked_quiet _ _ _ _ _ _ _ _ (c k hk)
        (fun x => hd x.1) fun x => hd x.1)).trans (e3 c)

/-- The honest signer refuses body `k`, after it took all before it. -/
theorem on_refusal (hc : G.c.At rq.plan.roles (roleOf me)) (hs : Shapely (change (G.liar me rq sd))) {st : Protocol.State M}
    {k : ℕ} (hk : who k = me) (hT : k ≤ (G.exTrue o rq sd).T + 11)
    (ht : ∀ k' < k, who k' = me → (G.exTrue o rq sd).Takenc o me (change (G.liar me rq sd)) k')
    (hn : ¬ (G.exTrue o rq sd).Takenc o me (change (G.liar me rq sd)) k) {z₀ z : RState F M}
    (hz : z.runs = z₀.runs ++ [G.runAt o me (change (G.liar me rq sd)) rq sd me.val]) (kz : Keeps z₀ z)
    {took : RunState F M → Prop} (h : took { (G.exTrue o rq sd).heard o me (change (G.liar me rq sd)) k with failed := true }) :
    On o (fun x => RefusedWith took z₀ st (some (rq, sd, x.1), x.2))
      ((G.bodiesFrom o W me change rq sd z₀.runs.length 22 me.val).serve (G.eng W) (z, st)) := by
  have hw : who me.val = me := by rcases signer_cases me with rfl | rfl <;> rfl
  obtain ⟨m, n, rfl, hn'⟩ : ∃ m n, k = me.val + 2 * m ∧ 22 = n + 1 + m := by
    have h1 : k % 2 = me.val := by
      rw [← hk, who_eq]; split
      · assumption
      · show k % 2 = 1; omega
    have h2 := (G.exTrue o rq sd).T_cases
    exact ⟨k / 2, 21 - k / 2, by omega, by omega⟩
  rw [hn']
  refine on_until o W hc hs m _ _ z hw hT ht hz fun z₁ h1 h2 _ => on_bodies_succ o W hc hk h1 st fun z₂ h3 h4 _ => ?_
  have res := Ex.resultc_refused hn
  rw [congrArg Prod.fst res]
  have mk := G.marked_keeps z₂ z₀.runs.length (G.runAt o me (change (G.liar me rq sd)) rq sd (me.val + 2 * m)) rq sd
    ((G.exTrue o rq sd).P (1 - me)) ((G.exTrue o rq sd).bodyc o me (change (G.liar me rq sd)) (me.val + 2 * m))
    ((G.exTrue o rq sd).resultc o me (change (G.liar me rq sd)) (me.val + 2 * m))
  refine ⟨ran (G.runAt o me (change (G.liar me rq sd)) rq sd (me.val + 2 * m))
    ((G.exTrue o rq sd).resultc o me (change (G.liar me rq sd)) (me.val + 2 * m)), ?_, by rw [res]; rfl, by rw [res]; exact h,
    ?_, ?_⟩
  · show (afterBody o G me change rq sd _ _ z₂ st).2.1.runs = _
    rw [afterBody, after_runs, h3, h1, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  · show (afterBody o G me change rq sd _ _ z₂ st).2.1.settled = _
    refine Eq.trans ?_ (((kz.trans h2).trans h4).trans mk).settled
    unfold afterBody afterTake
    rw [congrArg Prod.fst res]
    dsimp only
    split <;> rfl
  · show (afterBody o G me change rq sd _ _ z₂ st).2.2 = _
    unfold afterBody afterTake
    rw [congrArg Prod.fst res]

omit [EarlyRule] in
theorem signer_at (roles : Roles) (j : Signer) : (⟨roles (roleOf j), true⟩ : Corruption).At roles (roleOf j) :=
  ⟨rfl, roles.symm_apply_apply _⟩
omit [EarlyRule] in
theorem signer_alone (roles : Roles) (j : Signer) {r : Role} (h : r ≠ roleOf j) :
    ¬ (⟨roles (roleOf j), true⟩ : Corruption).At roles r := fun e => h (e.2.symm.trans (roles.symm_apply_apply _))
omit [EarlyRule] in
theorem role_ne (j : Signer) : (0 : Role) ≠ roleOf j ∧ roleOf (1 - j) ≠ roleOf j := by revert j; decide

/-- The schedule up to the bodies. -/
theorem on_beside (K : Known) (n : B32) {plan : Plan} {z : RState F M} {st : Protocol.State M}
    (hG : G.c = ⟨plan.roles (roleOf me), true⟩) (h : Runs G.Fpr G.key z st plan (1 - me))
    {Φ : Option (Request × Sid × Bool) × RState F M × Protocol.State M → Prop}
    (go : ∀ (rq : Request) (sd : Sid) (z' : RState F M), rq.plan = plan →
      z'.runs = z.runs ++ [G.runAt o me (change (G.liar me rq sd)) rq sd me.val] → Keeps z z' →
      Notes (∀ r ∈ z.runs, r.own ≠ ![rq.n₁, rq.n₂] (1 - me)) z rq sd z' →
      On o (fun x => Φ (some (rq, sd, x.1), x.2))
        ((G.bodiesFrom o W me change rq sd z.runs.length 22 me.val).serve (G.eng W) (z', st))) :
    On o Φ ((beside me G.a.2 (seedOf F M G.Fpr G.key plan.roles (pieceOf me)) (seedOf F M G.Fpr G.key plan.roles 2)
      (trueRoundings G.Fpr G.key plan) n change plan z.runs.length).serve (G.eng W) (z, st)) := by
  rw [G.serve_open W me _ _ _ _ n change st (hG ▸ signer_alone _ _ (role_ne me).2) (takes_of_runs h)]
  intro m
  refine (on_bind o).2 ((on_call o).2 ?_)
  have hp := requestOf_plan me plan n m
  generalize requestOf me plan n m = rq at hp ⊢
  subst hp
  exact on_afterOpen o W K change (hG ▸ signer_alone _ _ (role_ne me).1) (hG ▸ signer_at _ _) h rfl fun z' => go rq _ z' rfl
end Ctx
end Nunatak.Engine.Delivery
