import Gyre.Async.Proof.Runs.RunStart
import Gyre.Async.Witness.Keys.Calm
import Gyre.Async.Witness.Keys.Reshare
import Gyre.Async.Witness.Keys.SignKey
import Gyre.Async.Witness.Keys.SignVal
open Gyre.Async.Game Common
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async
namespace JoinRun.Kg
open Gyre.Async.Arith Gyre.Async.Game.Wit Gyre.Async.Coupling
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
variable [Pick] {σ : State ℕ U} {s : Sid ℕ U}
attribute [local irreducible] Wit.ctx

omit [Pick] in
def next (σ : State ℕ U) (o : Out ℕ U) (k : Kind) (tg : Committee ℕ) : Sid ℕ U := ⟨⟨0, k, tg, 0, 1, lives4 σ.procs.length⟩, o.chain⟩
theorem opens_on {s0 key sh o k tg} (B : Shown Wit.ctx σ s0 key sh o)
    (hk : k = .reshare ∧ tg = r4 ∨ k = .sign ∧ tg = .empty ∧ key.isSome) : ∃ τ xs, Upto Wit.ctx .none 100 σ τ ∧
      (Wit.ctx.NoLuck σ → Wit.ctx.NoLuck τ) ∧
      Setting Wit.ctx τ (next σ o k tg) (σ.procs.length + ·) xs fun k => sh (k + 1) := by
  have ho : (next σ o k tg).out = some o := rfl
  obtain ⟨h4, hop, hl⟩ := four_of_lives (s := next σ o k tg) B.committee rfl (by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> simp [next, Out.chain])
  obtain ⟨τ, xs, m, S, -⟩ := ready_four' (c := Wit.ctx) (s := next σ o k tg) σ (sh := fun k => sh (k + 1)) (fun q _ => ctx_cor q)
    ctx_committee h4 B.committee (hk.symm.imp (·.1) (·.2)) hop hl (fun o e => by
      rw [ho] at e; cases e; exact ⟨B.shows 0 (by omega), B.shows 1 (by omega)⟩)
    fun k hk' x hp hx => shareFor_shown B ho (hk.imp (fun e => by simp [next, e.1]) (·.2.2)) hk' x hp hx
  exact ⟨τ, xs, m.upto, m.luck, S⟩
omit [Pick] in
theorem chunks_next {o k tg} : (next σ o k tg).chunks = if o.body.key.isSome then 1 else 3 := rfl
/-- A run of at most 100,000 steps from no output through a key generation and two resharings to a signature. -/
theorem calm_counted : ∃ (τ : State ℕ U) (h z : Sid ℕ U) (pub : Pub ℕ U) (y : U), Upto Wit.ctx .none 100000 .init τ ∧ Wit.ctx.NoLuck τ ∧
    Has0 τ (.used h .pub 1 pub) ∧ Has0 τ (.held (.msg z 1 0)) ∧ Has0 τ (.result z 1 y) ∧ z.src.length = 3 ∧ z.committee = r4 ∧
    quiet.keyAt pubAt z = picked ∧
    Wit.ctx.stepVals .none h pub .pub (Wit.ctx.truePt h 0) = lifted (List.ofFn picked.t) ∧
    ∃ D, Sg.On z D ∧ Has0 τ (.used z (.w 0) 1 ⟨[D], [0], none, chainPre Wit.ctx z D 11 ++ chainPre Wit.ctx z D 11⟩) := by
  let g : Sid ℕ U := ⟨⟨0, .keygen, r4, 0, 1, lives4 0⟩, []⟩
  obtain ⟨g4, go, gl⟩ := four_of_lives (s := g) (L := 0) rfl rfl ⟨by simp [g], by simp [g]⟩
  obtain ⟨σ1, xs, m1, S1, -⟩ := ready_four' (c := Wit.ctx) (s := g) .init (sh := fun _ => []) (fun q _ => ctx_cor q)
    ctx_committee g4 rfl (.inr rfl) go gl (fun _ e => nomatch e) fun k _ x _ _ => shareFor_keygen rfl x _
  obtain ⟨σ2, D1, v1, o1, s2, L2, B1, -, F1, -, e1⟩ := shown_full S1 rfl (.inl rfl)
  obtain rfl := e1 rfl
  have k1 : o1.body.key = none := B1.key
  obtain ⟨σ3, x3, s3, L3, S3⟩ := opens_on (k := .reshare) (tg := r4) B1 (.inl ⟨rfl, rfl⟩)
  set h := next σ2 o1 .reshare r4 with hh
  have hfb : h.fromBlank = true := by
    show (decide (Kind.reshare = Kind.reshare) && (some o1).any fun o => o.body.key.isNone) = true
    simp [k1]
  have c3 : h.chunks = 3 := by rw [chunks_next, k1]; rfl
  obtain ⟨σ4, D2, v2, o2, s4, L4, B2, u, -, c2, -⟩ := shown_full S3 rfl (.inr hfb)
  obtain ⟨pub, hu, hd⟩ := u hfb
  have w2 : (fun k => JoinRun.trueW Wit.ctx h D2 (.key k)) = chunks K48 material := funext fun k => by
    by_cases hk : k < h.chunks
    · rw [key_next S3 rfl (c3.trans rfl) c2 hk, keygen_vals F1 rfl]
    · rw [chunk_late material (by omega)]
      exact Values.wire_key_none (Nat.not_lt.1 hk)
  rw [hfb, if_pos rfl, w2] at B2
  obtain ⟨σ5, x5, s5, L5, S5⟩ := opens_on (k := .reshare) (tg := r4) B2 (.inl ⟨rfl, rfl⟩)
  set h' := next σ4 o2 .reshare r4 with hh'
  have k2 : h'.key = some (Wit.ctx.keyOn h.f (chunks K48 material)) := B2.key
  have c5 : h'.chunks = 1 := by rw [chunks_next, B2.key]; rfl
  obtain ⟨σ6, D3, o3, s6, L6, -, c3', B3⟩ := reshare_keyed S5 rfl rfl (by rw [k2]; rfl)
  have w3 : JoinRun.trueW Wit.ctx h' D3 (.key 0) = chunks K48 material 0 := by
    rw [key_next S5 rfl (c5.trans (by simp [Sid.chunks', hh, next])) c3' (by omega), Ctx.newVal, if_neg (by simp [hh, next])]
    exact congrFun w2 0
  rw [k2] at B3
  obtain ⟨σ7, x7, s7, L7, S7⟩ := opens_on (k := .sign) (tg := .empty) B3 (.inr ⟨rfl, rfl, rfl⟩)
  set z := next σ6 o3 .sign .empty with hz
  have k3 : z.key = some (Wit.ctx.keyOn h.f (chunks K48 material)) := B3.key
  have c7 : z.chunks = 1 := by rw [chunks_next, B3.key]; rfl
  have hr : z.committee = r4 := S7.committee
  obtain ⟨D, σ8, s8, hD, hcnt, hposns, haft, -, -, -, -, -, L8⟩ := dealing' ctx_good (hr ▸ ctx_committee) S7 0 rfl
  have hl : D.length = 4 := by simpa using congrArg List.length hposns
  have hF := flat_of S7 (fun e => absurd rfl e) hcnt hl
  have kz : quiet.keyAt pubAt z = picked :=
    keyAt_eq (p := quiet) (u := pubAt) (H := Pick.H) (c := Wit.ctx) material ctx_circ (s := z) (f := h.f) k3
  have hon : Sg.On z D := ⟨hF, rfl, kz, by
    show JoinRun.trueW Wit.ctx z D (.key 0) = _
    refine (key_next S7 rfl (c7.trans (by simp [Sid.chunks', hh', next])) hcnt (by omega)).trans ?_
    rw [Ctx.newVal, if_neg (by simp [hh', next]), w3, chunks, chunk_zero]⟩
  obtain ⟨x, ks, b0, hdt⟩ := between_of_Dealt S7.four hD
  have hlog : ∀ j ∈ positions4, (x j).lg z = [.opn z, .deal z 1 D] := fun j hj => by
    obtain ⟨y, hy, ha, -⟩ := haft (j - 1) (position_facts j hj).1
    have := b0.four.run j hj
    have e : pidAt [σ6.procs.length + 0, σ6.procs.length + 1, σ6.procs.length + 2, σ6.procs.length + 3] j =
        σ6.procs.length + (j - 1) := by
      simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> rfl
    rw [e, hy] at this
    cases this
    exact ha.log
  obtain ⟨τ, y, s9, L9, -, hy, -, hp, hm, hw0, sg, hs⟩ := Long.late_used (Sg.lateSteps hon) (Sg.preSteps hon) b0 (by rw [ctx_N]; decide) hr rfl k3
    hF.counted hl hdt hlog (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) trivial (fun _ _ => trivial)
    fun _ _ => trivial
  have p1 := (hdt 1 (by decide)).party
  rw [Sid.party, hr] at p1
  refine ⟨τ, h, z, pub, sg, ((((((((m1.upto.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).mono,
    L9 (L8 (L7 (L6 (L5 (L4 (L3 (L2 (m1.luck ⟨fun _ _ _ ⟨_, k, _⟩ => (nomatch k), fun _ ⟨_, k, _⟩ => (nomatch k),
      fun _ _ _ _ ⟨_, k, _⟩ => (nomatch k), fun _ _ _ _ _ _ _ ⟨_, k, _⟩ => nomatch k⟩)))))))),
    hu.after ((((s5.trans s6).trans s7).trans s8).trans s9).steps, hm,
    ⟨_, List.mem_of_getElem? (Basic.running_some.1 (hy 1 (by decide))).1, hp.trans (Option.some.inj p1).symm, hs⟩,
    by simp [hz, hh', hh, next, Out.chain, B3.sid, B2.sid, B1.sid, g], hr, hon.keyAt, ?_, D, hon, hw0⟩
  obtain ⟨ds, ms, acks, vals⟩ := pub
  obtain rfl : ds = [D2] := hd
  show Wit.ctx.teeOn _ (fun k => JoinRun.trueW Wit.ctx h D2 (.key k)) = _
  rw [w2, teeOn_eq (p := quiet) (u := pubAt) (H := Pick.H) (c := Wit.ctx) material ctx_circ]
  rfl
theorem calm_signs : ∃ (τ : State ℕ U) (h z : Sid ℕ U) (pub : Pub ℕ U) (y : U), Steps Wit.ctx .none .init τ ∧
    Has0 τ (.used h .pub 1 pub) ∧ Has0 τ (.held (.msg z 1 0)) ∧ Has0 τ (.result z 1 y) ∧ z.src.length = 3 ∧ z.committee = r4 ∧
    quiet.keyAt pubAt z = picked ∧
    Wit.ctx.stepVals .none h pub .pub (Wit.ctx.truePt h 0) = lifted (List.ofFn picked.t) :=
  let ⟨τ, h, z, pub, y, hs, _, hu, hm, hy, hl, hr, hk, ht, _⟩ := calm_counted
  ⟨τ, h, z, pub, y, hs.steps, hu, hm, hy, hl, hr, hk, ht⟩
end JoinRun.Kg
end Gyre.Async
