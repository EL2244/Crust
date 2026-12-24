import Refine.Nunatak.Witness.Batch
import Refine.Nunatak.Witness.Courier
import Refine.Nunatak.Proof.Whole.StartBase
/-! # After an honest batch of one nonce and one attempt, the records hold true values -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Delivery
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Alive Honest)
open Refine.Nunatak.Witness (plan₁ rr Holding)

variable {α β : Type}
/-- No approval is given, and the first attempt that has a name is the first of its batch. -/
def Unasked (B : Books) : Prop := B.notes.approvals = (fun _ => []) ∧ ∀ id ∈ B.notes.names.attempts.head?, id.2 = 0
def Idling (prog : Act α) : Prop := ∀ B : Books, Unasked B → Leaves (fun r => Unasked r.2) (prog.run.run B)
theorem Idling.bind {x : Act α} {f : α → Act β} (h : Idling x) (hf : ∀ a, Idling (f a)) : Idling (x >>= f) := fun B i => by
  rw [ex_bind]
  refine Code.leaves_bind (h B i) fun r j => ?_
  rcases r with ⟨_ | a, B'⟩
  exacts [j, hf a B' j]
theorem Idling.tryCatch {x : Act α} {f : Option nunatak.Abort → Act α} (h : Idling x) (hf : ∀ e, Idling (f e)) :
    Idling (tryCatch x f) := fun B i => by
  show Leaves _ (x.run.run B >>= _)
  refine Code.leaves_bind (h B i) fun r j => ?_
  rcases r with ⟨e | a, B'⟩
  exacts [hf e B' j, j]
theorem idling_asks (x) : Idling (asks x) := fun _ i _ => i
theorem idling_given (o : Option α) : Idling (given o) := by cases o <;> exact fun _ i => i
theorem idling_holdsOld (p plan) : Idling (holdsOld p plan) :=
  Idling.bind (fun _ i => i) fun _ => by split <;> exact fun _ i => i
theorem idling_idle (p) : Idling (Batch.idle p) := Idling.bind (fun _ i => i) fun _ => by split <;> exact fun _ i => i
theorem idling_unseen (p rq) : Idling (unseen p rq) :=
  Idling.bind (fun _ i _ => i) fun _ => Idling.bind (fun _ i => i) fun _ => by split <;> exact fun _ i => i
theorem idling_join (ρ sid plan key) : Idling (modify fun B : Books => { B with notes := { B.notes with
    names := joinNames B.notes.names ρ sid plan, link := update B.notes.link sid key } } : Act Unit) := fun B i => by
  refine ⟨i.1, fun id h => ?_⟩
  have j := i.2
  simp only [joinNames] at h
  cases e : B.notes.names.attempts with
  | cons a l => rw [e] at h j; exact j id h
  | nil =>
    rw [e, List.nil_append] at h
    cases n : plan.attempts.val.length <;> simp [n, List.range_succ_eq_map] at h
    rw [← h]
theorem idling_after (p run plan rq sid out) : Idling (after p run plan rq sid out) := by
  unfold after
  repeat' first
    | exact idling_asks _ | exact idling_given _ | exact fun _ i => i | exact idling_join _ _ _ _
    | refine Idling.bind ?_ fun _ => ?_ | split | dsimp only
theorem idling_calls (tr p) : (∀ plan, Idling (begin p plan)) ∧ (∀ x, Idling (Batch.ask tr p x)) ∧ (∀ ρ x, Idling (deal tr p ρ x)) ∧
    (∀ x, Idling (dealt p x)) ∧ (∀ ρ x, Idling (Batch.join p ρ x)) ∧ ∀ x, Idling (Batch.exchange p x) := by
  unfold begin Batch.ask deal dealt Batch.join Batch.exchange
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;>
  repeat' first
    | exact idling_asks _ | exact idling_given _ | exact idling_holdsOld _ _ | exact idling_idle _ | exact idling_unseen _ _
    | exact idling_after _ _ _ _ _ _ | exact fun _ i => i | refine Idling.bind ?_ fun _ => ?_
    | refine Idling.tryCatch ?_ fun _ => ?_ | split | dsimp only
def Move.signs : Move → Bool | .step _ => true | _ => false
theorem unasked_relay (c mac k) {m : Move} (hm : m.signs = false) {B} (i : Unasked B) :
    Leaves (fun r => Unasked r.2) (relay c mac k m B) := by
  have play' {γ : Type} (p len) {prog : Act γ} (h : Idling prog) : Leaves (fun r => Unasked r.2) (play c k p len B prog) := by
    unfold play; split
    exacts [Code.leaves_map (h B i), i]
  have spare' {γ : Type} (r : γ × Books) (h : Unasked r.2) : Leaves (fun r => Unasked r.2) (spare B r) := by
    unfold spare; split
    exacts [fun _ => h, h]
  have n := idling_calls (trOf k.1 k.2)
  cases m with
  | begin p => exact Code.leaves_bind (Code.leaves_map (play' _ _ ((n p).1 _))) spare'
  | ask p => exact Code.leaves_map (play' _ _ ((n p).2.1 _))
  | deal p => exact Code.leaves_map (play' _ _ ((n p).2.2.1 _ _))
  | dealt p => exact Code.leaves_map (play' _ _ ((n p).2.2.2.1 _))
  | join p => exact Code.leaves_bind (Code.leaves_map (play' _ _ ((n p).2.2.2.2.1 _ _))) spare'
  | exchange p => exact Code.leaves_map (play' _ _ ((n p).2.2.2.2.2 _))
  | step m => cases hm
  | oracle => exact fun _ => i
  | hash => exact fun _ => i
theorem unasked_net (c mac k) {p : Net α} (h : p.Calls Move.signs 0) {B} (i : Unasked B) :
    Leaves (fun r => Unasked r.2) (p.serve (relay c mac k) B) := by
  induction p generalizing B with
  | ret a => exact i
  | draw l f ih => exact fun b => ih b (h b) i
  | ask m f ih =>
    have hm : m.signs = false := by have := h.1; cases e : m.signs; rfl; simp [e] at this
    exact Code.leaves_bind (unasked_relay c mac k hm i) fun r j => ih _ (by simpa [hm] using h.2 r.1) j

/-! ## The records -/

variable {Y : Scene} {rq : Request}
/-- The plan of one nonce and one attempt, in the model's form. -/
def once : Plan := ⟨Equiv.refl _, 1, [], [0]⟩
theorem once_plan : IsPlan plan₁ once := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, .nil⟩
theorem once_ok : once.Ok := by simp [once, Plan.Ok, Plan.nonces, cap]
theorem rounds_last (e : rq.plan = once) : ((Y.ex rq).I 0).gFresh ((Y.ex rq).last Y.T.1 0) (toCap 0) =
      gOf (fun J => (Y.seed rq.plan.roles J (Y.name' rq)).nonce (toCap 0)) ∧
    ((Y.ex rq).I 0).w1Hat ((Y.ex rq).last Y.T.1 0) (toCap 0) =
      highBitsOf Y.K.a.2 (fun J => (Y.seed rq.plan.roles J (Y.name' rq)).nonce (toCap 0))
        (fun J => (Y.seed rq.plan.roles J (Y.name' rq)).attempt (toCap 0)) +
        (Y.seed rq.plan.roles 0 (Y.name' rq)).eta (toCap 0) + (Y.seed rq.plan.roles 1 (Y.name' rq)).eta (toCap 0) := by
  have ok : rq.plan.Ok := e ▸ once_ok
  obtain ⟨h1, h2⟩ := Ex.last_halves known (Y.honest ok) 0
  have e3 : ![Y.seed rq.plan.roles 0, Y.seed rq.plan.roles 1, ((Y.ex rq).I 0).seedC] = Y.seed rq.plan.roles := three_eta _
  have hold (j : Signer) : Facts.HoldsOn ((Y.deal rq).own j) (((Y.ex rq).I 0).secondTables ((Y.ex rq).last Y.T.1 0) j) := by
    rw [Ex.second_full known.causal (fun _ _ => rfl) 0 j h1 h2,
      ← Deal.u_eq Y.T.1 (Y.seed rq.plan.roles 2) (fun _ _ => 0) known (Deal.onPlan_zero _) j]
    exact Ex.holds_own known j
  have := known.rounds gfField etaMac ((Y.ex rq).I 0) ((Y.ex rq).last Y.T.1 0) (Y.seed rq.plan.roles 0) (Y.seed rq.plan.roles 1)
    (Y.deal rq).h ok rfl (fun j a b => by
      change rq.plan.fresh ≤ j at a; change j < rq.plan.nonces at b
      rw [e] at a b; simp [once, Plan.nonces] at a b; omega)
    (Deal.holds_zero (d := Y.deal rq) known rfl) (hold 0) (hold 1)
  rw [e3] at this
  have piece (J) : noncePiece (Y.seed rq.plan.roles J) (Y.name' rq) rq.plan (rq.plan.placeOf (toCap 0).val) =
      (Y.seed rq.plan.roles J (Y.name' rq)).nonce (toCap 0) := by generalize rq.plan.roles = ρ; rw [e]; rfl
  refine ⟨this.1 _ (by change _ < rq.plan.fresh; rw [e]; decide), ?_⟩
  have w := this.2 (toCap 0) (by change _ < rq.plan.attempts.length; rw [e]; decide)
  simp only [← piece]
  exact w
theorem first_part (e : Ex gfField etaMac) (o g k j) : (e.runs o g k j).st.part = some (e.P j) := by
  unfold Ex.runs Ex.run
  exact Ex.stAt_part ..
theorem first_st (e : Ex gfField etaMac) (o g k j) : (e.runs o g k j).st = e.stAt o k j := rfl
/-- The notes and the records from which signing starts. -/
structure Primed (Y : Scene) (rq : Request) (s : Code.State) (B : Books) (u : U) (r : Protocol.AttemptRec etaMac)
    (k : Protocol.NonceRec) : Prop where
  noted : Witness.Noted (b64Bytes (Y.name' rq)) (B.notes.link (b64Bytes (Y.name' rq))) B.notes
    (Witness.note (b64Bytes (Y.name' rq)) false false false none 0) (Witness.note (b64Bytes (Y.name' rq)) false false false none 0) [] []
  holding : Holding r k u.1.2.proto r k
  dealt : Witness.Dealt Y.K r k
  marks : ∀ i, r.message i = none ∧ k.spent i = false ∧ k.live i = none
  values : (k.X = fun J => (Y.seed rq.plan.roles J (Y.name' rq)).nonce (toCap 0)) ∧
    r.P = fun J => (Y.seed rq.plan.roles J (Y.name' rq)).attempt (toCap 0)
  near : ∃ t ∈ s.records.find 0, t.1.P = r.P ∧ t.2.X = k.X ∧ t.2.roles = k.roles
theorem primed {n s B u} (J : Joint Y n s B u) (idle : Y.c.active = false) (alive : Alive Y.K) (e : rq.plan = once)
    (o : Over Y plan₁ rq B u) (un : Unasked B) : ∃ r k, Primed Y rq s B u r k := by
  have hon (p) : Honest Y.c p := fun x => by rw [idle] at x; cases x.1
  have G := J.ground
  have ro : rq.plan.roles = Equiv.refl _ := by rw [e]; rfl
  obtain ⟨r₁, runs, me₁, q₁, s₁, p₁⟩ := o.runs
  have m₀ : (Y.ex rq).runs Y.T.1 (some (Y.gs rq)) ((Y.ex rq).T + 11) 0 ∈ u.1.1.runs := by rw [runs]; exact List.mem_cons_self
  have m₁ : r₁ ∈ u.1.1.runs := by rw [runs]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have sole (r) (h : r ∈ u.1.1.runs) : r.sid = some (Y.name' rq) := by
    rw [runs] at h
    rcases List.mem_pair.1 h with rfl | rfl
    exacts [rfl, s₁]
  obtain ⟨-, sd, hsd, settled⟩ := J.runs.1.done _ m₀ (decide_eq_true ⟨rfl, rfl⟩)
  obtain rfl : Y.name' rq = sd := Option.some.inj hsd
  have all (x) (h : x ∈ s.names.batches) : x = b64Bytes (Y.name' rq) := by
    rw [G.settled] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨rq', nm, -⟩ := G.seeds y hy
    obtain ⟨r, hr, -, x, -⟩ := J.runs.1.served _ nm hy 0 (not_at' idle _ _)
    exact congrArg _ (Option.some.inj (x.symm.trans (sole r hr)))
  obtain ⟨rq', nm, Sd⟩ := G.seeds _ settled
  obtain ⟨rq'', hq, nm'⟩ := J.runs.1.named _ m₀ _ rfl
  obtain rfl : rq = rq'' := Option.some.inj ((Ex.run_request ..).symm.trans hq)
  obtain rfl : rq' = rq := J.runs.1.names.2 _ nm _ nm' rfl
  generalize hS : b64Bytes (Y.name' rq') = S at *
  obtain ⟨-, -, ρ, plan, Bt, pl, hB, rB, -, -, -, -, att⟩ := G.listed.batch S (by rw [G.settled, ← hS]; exact List.mem_map_of_mem settled)
  obtain ⟨y, hy, y₁, y₂⟩ := Sd.plan
  rw [hS] at hy
  obtain rfl : y = (ρ, plan) := Option.some.inj (hy.symm.trans pl)
  rw [e] at y₂
  have f₁ : plan.fresh.val = 1 := y₂.fresh
  obtain ⟨a, ha, a₀⟩ : ∃ a, plan.attempts.val[0]? = some a ∧ a.val = 0 := by
    have := y₂.attempts
    cases h : plan.attempts.val with
    | nil => rw [h] at this; cases this
    | cons a l => rw [h] at this; exact ⟨a, rfl, (List.cons.inj this).1⟩
  obtain ⟨r, hr, rb, rn⟩ := att 0 a ha
  rw [a₀, f₁] at rn
  change r.nonce = s.names.nonce (S, 0) at rn
  have nm₀ := (J.signing.holds 0 (hon 0)).names
  have zero : s.names.attempt (S, 0) = 0 := by
    have lt : s.names.attempt (S, 0) < s.names.attempts.length := G.listed.names.2.2.2.2.2 ▸ (List.getElem?_eq_some_iff.1 hr).1
    have hd := un.2
    rw [nm₀.1] at hd
    have org := G.listed.origin.2
    unfold Names.attempt at lt ⊢
    cases h : s.names.attempts with
    | nil => rw [h] at lt; cases lt
    | cons id l =>
      rw [h] at hd org
      obtain rfl : id = (S, 0) := Prod.ext (all _ (org id List.mem_cons_self).1) (hd id rfl)
      exact List.idxOf_cons_self
  obtain ⟨k, hk, kX⟩ := Sd.nonces 0 (by rw [e]; decide)
  obtain ⟨r', hr', rP, rE⟩ := Sd.attempts 0 (by rw [e]; decide)
  obtain ⟨B', hB', bk⟩ := Sd.batch
  rw [hS] at hk hr' hB'
  obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
  obtain rfl : B' = Bt := Option.some.inj (hB'.symm.trans hB)
  have found : u.1.2.proto.find 0 = some (r', k) := find_iff.2 ⟨zero ▸ hr, rn ▸ hk⟩
  have rr' : r'.batch.roles = Equiv.refl _ := by rw [rb, rB, ← ro]; exact y₁
  have kr : k.roles = Equiv.refl _ := (G.listed.roles 0 _ found).symm.trans rr'
  have side (i : Signer) : B.notes.party (roleOf i) = Witness.note S false false false none 0 ∧ r'.message i = none ∧
      k.spent i = false ∧ k.live i = none := by
    have H := J.signing.holds (roleOf i) (hon _)
    obtain ⟨x, hx⟩ : ∃ x, s.party (roleOf i) = some x := by
      have P := H.party
      split at P
      exacts [absurd alive P.1, ⟨_, ‹_›⟩]
    obtain ⟨-, -, -, -, sid, n', kp, en⟩ := o.full i
    rw [signer, ro] at en
    have kk : Wire.keep sid plan₁ ⟨[], [], [], none, 0, none⟩ = .ok (Witness.note sid false false false none 0) := by
      simp [Wire.keep, plan₁, Witness.note, List.range_succ]; rfl
    have ff : (Witness.note sid false false false none 0).forget = Witness.note sid false false false none 0 := by
      simp [Note.forget, Witness.note]
    rw [← Except.ok.inj (kk.symm.trans kp), ff] at en
    change B.notes.party (roleOf i) = _ at en
    obtain ⟨sd, -, e₁, rn', hr₂, -, e₂, -⟩ := (J.place (hon _) hx).kept (sid, roleOf i)
      (H.kept ▸ H.known.1 (sid, rr) (by rw [en]; exact List.mem_singleton_self _)) rfl
    obtain rfl : sid = S := by rw [← hS, ← Option.some.inj (e₂.symm.trans (sole _ hr₂))]; exact e₁
    have So := (H.tracks hx).2.2
    rw [en, nm₀.1] at So
    obtain ⟨k', hk', j, -, kj, mk⟩ := So.nonces _ (List.mem_singleton_self _)
    obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
    obtain rfl : j = i := by
      rw [kr] at kj
      exact (by decide : ∀ j i : Signer, roleOf j = roleOf i → j = i) _ _ kj
    obtain ⟨-, -, r₂, hr₂, -, -, -, ms⟩ := So.attempts 0 _ rfl
    obtain rfl : r₂ = r' := Option.some.inj (hr₂.symm.trans hr)
    exact ⟨en, ms rfl j (by rw [rr']; rfl), (mk rfl).1, (mk rfl).2 rfl⟩
  have p₀ : ((Y.ex rq').runs Y.T.1 (some (Y.gs rq')) ((Y.ex rq').T + 11) 0).st.part = some ((Y.ex rq').P 0) :=
    first_part ..
  have A₀ := G.agrees _ m₀ rq' (Ex.run_request ..) (Y.name' rq') rfl settled (by rw [p₀]; rfl)
  have A₁ := G.agrees _ m₁ rq' q₁ _ s₁ settled (by rw [p₁]; rfl)
  have tags (i : Signer) : ∃ τ ∈ Part.tags gfField etaMac ((Y.ex rq').P i), B'.keyTag i = τ.1 ∧ r'.tag i = τ.2 (toCap 0) := by
    rcases signer_cases i with rfl | rfl
    · obtain ⟨P, hP, τ, hτ, t₁, t₂⟩ := A₀.tags
      obtain rfl : (Y.ex rq').P 0 = P := Option.some.inj (p₀.symm.trans hP)
      exact ⟨τ, hτ, t₁ _ (hS ▸ hB), t₂ 0 (by rw [e]; decide) _ (hS ▸ hr)⟩
    · obtain ⟨P, hP, τ, hτ, t₁, t₂⟩ := A₁.tags
      obtain rfl : (Y.ex rq').P 1 = P := Option.some.inj (p₁.symm.trans hP)
      exact ⟨τ, hτ, me₁ ▸ t₁ _ (hS ▸ hB), me₁ ▸ t₂ 0 (by rw [e]; decide) _ (hS ▸ hr)⟩
  have made (i : Signer) : Part.tags gfField etaMac ((Y.ex rq').P i) = some
      ((signingTags Y.K.a.2 rq' (Y.name' rq') (Y.seed rq'.plan.roles (pieceOf i)) (Y.seed rq'.plan.roles (verifierPiece i)) (pieceOf i)
          (keyPieceAt Y.K.piece rq'.plan.roles (pieceOf i))).1,
        fun a => if a.val < rq'.plan.attempts.length then
          (signingTags Y.K.a.2 rq' (Y.name' rq') (Y.seed rq'.plan.roles (pieceOf i)) (Y.seed rq'.plan.roles (verifierPiece i)) (pieceOf i)
            (keyPieceAt Y.K.piece rq'.plan.roles (pieceOf i))).2 a else 0) := by
    rcases signer_cases i with rfl | rfl
    · exact Deal.tags_one _ _ _ known
    · exact Deal.tags_two _ _ _ known
  obtain ⟨w₁, w₂⟩ := rounds_last (Y := Y) e
  have g₀ := A₀.rounding 0 (by rw [e]; decide) _ (hS ▸ hk)
  have g₁ := A₀.masked 0 (by rw [e]; decide) _ (hS ▸ hr)
  rw [first_st, Ex.runs, Y.inputs_eq, Ex.stAt_last] at g₀ g₁
  rw [w₁, ← funext kX] at g₀
  rw [w₂, ← funext kX, ← funext rP] at g₁
  obtain ⟨t₁, ht₁, n₁⟩ := (Code.forall₂_get? (J.signing.holds 0 (hon 0)).near.attempts).2 _ (find_iff.1 found).1
  obtain ⟨t₂, ht₂, n₂⟩ := (Code.forall₂_get? (J.signing.holds 0 (hon 0)).near.nonces).2 _ (find_iff.1 found).2
  refine ⟨r', k, hS ▸ ⟨(side 0).1, (side 1).1, congrFun un.1 2, nm₀.1 ▸ zero, rfl, o.calm, nofun⟩, ⟨found, ⟨.refl _, .refl _⟩, kr⟩,
    ⟨g₀, g₁.trans (by rw [(rE 0).1, (rE 1).1]; rfl), fun i => ?_, fun i => ?_⟩, fun i => (side i).2, ⟨funext kX, funext rP⟩,
    (t₁, t₂), find_iff.2 ⟨ht₁, n₁.1 ▸ ht₂⟩, n₁.2.symm, n₂.2.symm, n₂.1.symm⟩
  · obtain ⟨τ, hτ, -, t⟩ := tags i
    rw [t, ← Option.some.inj ((made i).symm.trans hτ)]
    dsimp only
    rw [if_pos (by rw [e]; decide), known.sameTags.2.1 gfField etaMac _ _ _ _ _ i _ _ k.g, rb, bk, (rE i).1, (rE i).2, kX, rP]
    generalize rq'.plan.roles = ρ'
    rw [e]; rfl
  · obtain ⟨τ, hτ, t, -⟩ := tags i
    rw [rb, t, ← Option.some.inj ((made i).symm.trans hτ), bk, kr, ← ro]; rfl

end Refine.Nunatak.Whole
