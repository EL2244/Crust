import Refine.Nunatak.Witness.BatchReady
import Refine.Nunatak.Witness.Reaches
import Refine.Nunatak.Proof.Whole.All
/-!
# Honest parties of the crate sign after a real batch

No party is corrupt, ExpandA ends within its bound, and the key is shared in its pieces. The network of Statement.Completes runs a first batch of one nonce and one attempt through the crate's
engine. Then E₂ approves a message, E₁ starts to sign it, and the network carries the four messages of the attempt. If the true
values of the attempt pass both tests, E₁ gives the signature of these values and the crate mldsa's verifier accepts it, apart
from the chance of a slip, a forged body or a forged MAC. One point shows that this happens with a chance above 0: ρ = 0,
s = 0, pair keys 0 and 1, constant streams and chosen expansions. No claim here bounds the chance of Passing. That the
challenge has its 49 coefficients is a premise on SHAKE256, inside Passing.
-/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Alive Said Step Sim relayStep)
open Refine.Nunatak.Witness (plan₁ rr Shared Passing Reach slice_val)

/-- E₂'s approval, E₁'s first message, and the messages of the attempt in turn. The answer is E₁'s last reply. -/
def signingTurns (ctx msg : Slice U8) : Net (Said (Bool × Bytes)) := do
  let _ ← play' (.step (.approve 2 rr ctx msg))
  let a ← play' (.step (.sign 1 rr ctx msg 1#usize))
  let b ← play' (.step (.cosign 2 0 (Witness.slice (Witness.sent id a))))
  let x ← play' (.step (.signing 1 (Witness.slice (Witness.sent id b))))
  let y ← play' (.step (.cosign 2 0 (Witness.slice (Witness.sent (·.2) x))))
  play' (.step (.signing 1 (Witness.slice (Witness.sent id y)))) >>= pure
/-- The network that runs the batch and then signs. -/
def carrier (named : Party → ModPair) (keys : Party → PairKey) (ctx msg : Slice U8) : Adversary (Said (Bool × Bytes)) where
  σ := Unit
  first _ := pure (named, keys, ())
  rest _ := inTurn plan₁ (Equiv.refl _) >>= fun _ => signingTurns ctx msg
/-- The batch has a first attempt, and if its true values pass and give σ, the reply is σ and the verifier accepts it. -/
def SignsIfPasses (ctx msg : Slice U8) (r : Keys × Said (Bool × Bytes) × Code.State) : Prop :=
  ∃ t ∈ r.2.2.records.find 0, ∀ σ, Passing r.1 t.1 t.2 (formatted (bytes ctx.val) (bytes msg.val)) σ →
    r.2.1 = some (.ok (true, sigBytes σ)) ∧ ∀ pk sig : Slice U8, bytes pk.val = (PK.of r.1.a r.1.t).encode →
      bytes sig.val = sigBytes σ → mldsa.verify.verify .MlDsa65 pk ctx msg sig = ok true
/-- **Honest parties sign after a real batch.** -/
def SignsAfter : Prop := Words64 → ∀ (h : Coded) (C : Outside) (T : Tables) (p : Party) (named : Party → ModPair)
  (keys : Party → PairKey) (ctx msg : Slice U8), ctx.val.length ≤ 255 → msg.val.length < 2 ^ 29 →
  let A := carrier named keys ctx msg
  world.Pr ((fun r => Alive r.1 ∧ Shared r.1 ∧ ¬ SignsIfPasses ctx msg r) <$> run C T ⟨p, false⟩ A) ≤
    world.Pr ((fun r => r.2.1 ∨ r.2.2) <$> tableRun C T ⟨p, false⟩ h A)
/-- **It happens**, on the empty context and message. -/
def ReachesAfter : Prop := Words64 → ∃ (C : Outside) (T : Tables) (p : Party) (named : Party → ModPair) (keys : Party → PairKey),
  0 < world.Pr ((fun r => Witness.Signed r.1 r.2.1) <$> run C T ⟨p, false⟩ (carrier named keys (Witness.slice []) (Witness.slice [])))

variable {α β : Type} {Y : Scene} {rq : Request} {B : Books} {u : U} {s : Code.State}
theorem Goes.signs {m : Step} {f : m.Reply → Net α} {Φ a N st} (short : long m = none)
    (e : (relayStep Y.C.O.mac Y.c Y.K.a.1 m B.notes).serve (model Y.c Y.K) u.1.2.proto = pure ((a, N), st))
    (h : ∀ B' : Books, B'.notes = N → Goes Y (f a) B' (withProto u st) Φ) : Goes Y (play' (.step m) >>= f) B u Φ := by
  refine .move ?_
  show Leaves _ (Prog.serve Y.host ((long m).elim _ _) u)
  rw [short]
  simp only [Option.elim, bind_pure_comp]
  rw [Common.serve_map, serve_signing Y u (calm_step Y.C.O.mac Y.c Y.K.a.1 m B.notes).split.1, e]
  exact h _ rfl
seal sem in
/-- From true records whose values pass, the six calls end in the signature. -/
theorem goes_signing {r k σ} {ctx msg : Slice U8} (idle : Y.c.active = false) (alive : Alive Y.K) (H : Shared Y.K)
    (hc : ctx.val.length ≤ 255) (hm : msg.val.length < 2 ^ 29) (p : Primed Y rq s B u r k)
    (P : Passing Y.K r k (formatted (bytes ctx.val) (bytes msg.val)) σ) : Goes Y (signingTurns ctx msg) B u fun a B' u' =>
      a = some (.ok (true, sigBytes σ)) ∧ B'.notes.forged = false ∧ (Off u' → Off u) := by
  obtain ⟨C, T, ⟨q, _⟩, K, kk, keys, h⟩ := Y
  cases idle
  obtain ⟨n, g, D, z, -, -⟩ := p
  have hS := b64Bytes_length (Scene.name' ⟨C, T, ⟨q, false⟩, K, kk, keys, h⟩ rq)
  generalize b64Bytes _ = S at n hS
  generalize B.notes.link S = key at n
  generalize hM : formatted (bytes ctx.val) (bytes msg.val) = M at P
  let N₁ : Notes := { B.notes with approvals := update B.notes.approvals 2 (B.notes.approvals 2 ++ [((M, rr), false)]) }
  have n₁ : Witness.Noted S key N₁ _ _ [((M, rr), false)] [] :=
    ⟨n.first, n.second, by simp [N₁, n.approvals], n.names, n.link, n.clean, n.sealed⟩
  obtain ⟨N₂, st₂, r₂, k₂, E₂, n₂, g₂, f₁, f₂, f₃, f₄, f₅, f₆, f₇, -⟩ := Witness.call_sign (mac := C.O.mac) (q := q) (act := false) (K := K)
    (ctx := bytes ctx.val) (msg := bytes msg.val) (by simpa using hc) hM.symm n₁ g (z 0).1 (z 0).2.1 (z 0).2.2
  obtain ⟨N₃, st₃, r₃, k₃, E₃, n₃, g₃, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := Witness.call_answer (mac := C.O.mac) (q := q) (act := false)
    hS D n₂ g₂ f₁ f₂ (f₅.trans (z 1).1) (f₆.trans (z 1).2.1) (f₇.trans (z 1).2.2)
  obtain ⟨N₄, st₄, r₄, k₄, E₄, n₄, g₄, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₀⟩ :=
    Witness.call_open (q := q) (act := false) D H P n₃ g₃ a₁ (a₂.trans f₃) (a₃.trans f₄) a₄
  obtain ⟨N₅, st₅, r₅, k₅, _, _, E₅, n₅, g₅, c₁, c₂, c₃, c₄, c₅, c₆⟩ :=
    Witness.call_test (q := q) (act := false) D H P n₄ g₄ (b₇.trans a₅) (b₈.trans a₆) (b₉.trans a₇) (b₀.trans a₈) b₆
  obtain ⟨N₆, st₆, E₆, w⟩ := Witness.call_finish (q := q) (act := false) D H P n₅ g₅ (c₁.trans b₁) (c₂.trans b₂) (c₃.trans b₃)
    (c₄.trans b₄) (c₅.trans b₅) c₆
  have l₁ : (Witness.m₁ C.O.mac S key M r).length < 2 ^ 30 := by simp [Witness.m₁, frame, Witness.x₁, hS]
  have l₂ : (frame 0 [item 3 0 (Witness.x₂ C.O.mac K S key M r k)]).length < 2 ^ 30 := by simp [frame, item, Witness.x₂]
  have l₃ : (frame 0 [item 1 0 (Witness.x₃ C.O.mac K S key M r k)]).length < 2 ^ 30 := by simp [frame, item, Witness.x₃]
  have l₄ : (frame 0 [item 4 0 (Witness.x₄ C.O.mac K S key M r k)]).length < 2 ^ 30 := by simp [frame, item, Witness.x₄]
  generalize Witness.m₁ C.O.mac S key M r = y₁ at E₂ E₃ l₁
  generalize frame 0 [item 3 0 (Witness.x₂ C.O.mac K S key M r k)] = y₂ at E₃ E₄ l₂
  generalize frame 0 [item 1 0 (Witness.x₃ C.O.mac K S key M r k)] = y₃ at E₄ E₅ l₃
  generalize frame 0 [item 4 0 (Witness.x₄ C.O.mac K S key M r k)] = y₄ at E₅ E₆ l₄
  obtain ⟨s₁, t₁⟩ := slice_val l₁
  obtain ⟨s₂, t₂⟩ := slice_val l₂
  obtain ⟨s₃, t₃⟩ := slice_val l₃
  obtain ⟨s₄, t₄⟩ := slice_val l₄
  unfold signingTurns
  refine .signs (a := some (.ok ())) (N := N₁) (st := u.1.2.proto) rfl ?_ fun B₁ e₁ => ?_
  · simp only [relayStep, if_neg (not_le.2 hm), hM]
    exact Witness.play_pure alive (by rw [if_neg (by simp [Valid, rr]; omega)]; exact sem_modify ..)
  refine .signs (a := some (.ok y₁)) (N := N₂) (st := st₂) (if_neg (by omega)) ?_ fun B₂ e₂ => ?_
  · simp only [relayStep, if_neg (not_le.2 hm), e₁]; exact Witness.play_pure alive E₂
  refine .signs (a := some (.ok y₂)) (N := N₃) (st := st₃) (if_neg (by simp only [Witness.sent, id]; omega)) ?_ fun B₃ e₃ => ?_
  · simp only [relayStep, Witness.sent, id, e₂, n₂.approvals, s₁, List.getElem?_cons_zero]
    rw [if_neg (by omega)]; exact Witness.play_pure alive E₃
  refine .signs (a := some (.ok (false, y₃))) (N := N₄) (st := st₄) (if_neg (by simp only [Witness.sent, id]; omega)) ?_ fun B₄ e₄ => ?_
  · simp only [relayStep, Witness.sent, id, e₃, s₂]
    rw [if_neg (by omega)]; exact Witness.play_pure alive E₄
  refine .signs (a := some (.ok y₄)) (N := N₅) (st := st₅) (if_neg (by simp only [Witness.sent]; omega)) ?_ fun B₅ e₅ => ?_
  · simp only [relayStep, Witness.sent, e₄, n₄.approvals, s₃, List.getElem?_cons_zero]
    rw [if_neg (by omega)]; exact Witness.play_pure alive E₅
  refine .signs (a := some (.ok (true, sigBytes σ))) (N := N₆) (st := st₆) (if_neg (by simp only [Witness.sent, id]; omega)) ?_ fun B₆ e₆ => ?_
  · simp only [relayStep, Witness.sent, id, e₅, s₄]
    rw [if_neg (by omega)]; exact Witness.play_pure alive E₆
  exact ⟨rfl, e₆ ▸ w, id⟩

/-! ## The two runs -/

theorem leaves_forall {Q ι : Type} {S : Q → Type} {P : ι → α → Prop} {p : Prog Q S α} (h : ∀ i, Leaves (P i) p) :
    Leaves (fun a => ∀ i, P i a) p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b fun i => h i b
  | ask x k ih => exact fun b => ih b fun i => h i b
theorem sim_with {R : α → β → Prop} {Bad P} {p q} (h : Sim R Bad p q) (l : Leaves P p) : Sim (fun a b => R a b ∧ P a) Bad p q := by
  induction h with
  | ret r => exact .ret ⟨r, l⟩
  | draw x _ ih => exact .draw x fun y => ih y (l y)
  | bad b => exact .bad b
theorem sim_weaken {R R' : α → β → Prop} {Bad} {p q} (h : Sim R Bad p q) (i : ∀ a b, R a b → R' a b) : Sim R' Bad p q := by
  induction h with
  | ret r => exact .ret (i _ _ r)
  | draw x _ ih => exact .draw x ih
  | bad b => exact .bad b
/-- The two runs of a network, with the count of calls. -/
theorem sim_counted (M : ∀ m, Matched Y m) (A : Net β) {n k s B u} (hA : A.Calls Move.calls k) (hk : n + k ≤ 2 ^ 20 - 1)
    (i : Joint Y n s B u) : Sim (fun r r' => r.1 = r'.1.1 ∧ ∃ j ≤ n + k, Joint Y j r.2 r'.1.2 r'.2) (fun r' => Lost r'.1.2 r'.2)
      (A.serve (host Y.C Y.T Y.c Y.K) s) ((A.serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u) := by
  induction A generalizing n k s B u with
  | ret a => exact .ret ⟨rfl, n, by omega, i⟩
  | draw l f ih => exact .draw l fun x => ih x (hA x) hk i
  | ask m f ih =>
    have e : ((Prog.ask m f).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u = Y.above m B u >>= fun r =>
      ((f r.1.1).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) r.1.2).serve Y.host r.2 := Prog.serve_bind _ _ _ _
    have := hA.1
    rw [e]
    refine (M m n s B u ?_ i).bind (fun a b r => r.1 ▸ sim_weaken (ih _ (hA.2 _) (by omega) r.2)
      fun _ _ x => ⟨x.1, x.2.imp fun _ y => ⟨by omega, y.2⟩⟩) fun b x => lost_run Y _ x
    cases w : m.calls
    · exact .inr rfl
    · rw [w] at this; exact .inl (by simp at this; omega)
theorem signing_calls (o : Move → Bool) {w : ℕ} (hw : ∀ m, (o (.step m)).toNat ≤ w) (ctx msg) : (signingTurns ctx msg).Calls o (6 * w) := by
  have c (m) : (play' (.step m)).Calls o w := (Prog.Calls.call _).mono (hw m)
  refine Prog.Calls.mono (a := w + (w + (w + (w + (w + (w + 0)))))) ?_ (by omega)
  unfold signingTurns
  exact .bind (c _) fun _ => .bind (c _) fun _ => .bind (c _) fun _ => .bind (c _) fun _ => .bind (c _) fun _ =>
    .bind (c _) fun _ => trivial
theorem records_stay (C T c K) {p : Net α} (h : p.Calls (!·.signs) 0) (s : Code.State) :
    Leaves (·.2.records = s.records) (p.serve (host C T c K) s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact fun b => ih b (h b) s
  | ask m f ih =>
    obtain ⟨m, rfl⟩ : ∃ x, m = .step x := by have := h.1; cases m <;> first | exact ⟨_, rfl⟩ | simp [Move.signs] at this
    refine Code.leaves_bind (P := (·.2.records = s.records)) ?_ fun r e => e ▸ ih _ (by simpa [Move.signs] using h.2 r.1) _
    show ((long m).elim _ _ : _ × Code.State).2.records = _
    letI := C.sign
    cases long m
    exacts [(Code.steps_fixed m).2.2.1, rfl]
theorem first_calls : (inTurn plan₁ (Equiv.refl _)).Calls Move.signs 0 :=
  inTurn_calls (a := 0) (b := 0) (by simp [Move.signs]) (by simp [Move.signs]) (by simp [Move.signs])
/-- What holds against the byte game's parties once the batch has run. -/
theorem after_first (alive : Alive Y.K) (idle : Y.c.active = false) : Goes Y (inTurn plan₁ (Equiv.refl _)) noBooks firstU
    fun _ B u => (∃ rq, rq.plan = once ∧ Over Y plan₁ rq B u) ∧ Unasked B := by
  have a : Goes Y (inTurn plan₁ (Equiv.refl _)) noBooks firstU _ := goes_inTurn (m := once) alive idle once_plan once_ok rfl
  have b := Code.leaves_serve (unasked_net Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s) first_calls (B := noBooks) ⟨rfl, nofun⟩)
    Y.host firstU
  unfold Goes at a ⊢
  exact Code.leaves_mono (Witness.leaves_and a b) fun _ x => ⟨x.1.2, x.2⟩
theorem first_count : (inTurn plan₁ (Equiv.refl _)).Calls Move.calls 48 :=
  inTurn_calls (a := 1) (b := 1) (by simp [Move.calls]) (by simp [Move.calls]) (by simp [Move.calls])
theorem passing_near {K : Keys} {r r' : Protocol.AttemptRec etaMac} {k k' : Protocol.NonceRec} {M σ}
    (h : r'.P = r.P ∧ k'.X = k.X ∧ k'.roles = k.roles) (P : Passing K r' k' M σ) : Passing K r k M σ := by
  unfold Passing at *; rwa [h.1, h.2.1, h.2.2] at P
theorem sim_carrier (M : ∀ m, Matched Y m) (J : Joint Y 0 Y.first noBooks firstU) (F : Y.Fair) (idle : Y.c.active = false)
    {ctx msg : Slice U8} (hc : ctx.val.length ≤ 255) (hm : msg.val.length < 2 ^ 29) :
    let A : Net _ := inTurn plan₁ (Equiv.refl _) >>= fun _ => signingTurns ctx msg
    Sim (fun r _ => Alive Y.K → Shared Y.K → SignsIfPasses ctx msg (Y.K, r)) (fun r' => Lost r'.1.2 r'.2)
      (A.serve (host Y.C Y.T Y.c Y.K) Y.first)
      ((A.serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) noBooks).serve Y.host firstU) := by
  intro A
  have six := signing_calls Move.calls (w := 1) (fun _ => le_rfl) ctx msg
  by_cases ok : Alive Y.K ∧ Shared Y.K
  swap
  · exact sim_weaken (sim_counted M A (first_count.bind fun _ => six) (by norm_num) J) fun _ _ _ a b => absurd ⟨a, b⟩ ok
  simp only [A, serve_seq]
  refine (sim_and (sim_counted M _ first_count (by norm_num) J) (after_first ok.1 idle)).bind ?_ fun b x => lost_run Y _ x
  rintro ⟨_, s⟩ ⟨⟨_, B⟩, u⟩ ⟨⟨-, j, hj, J⟩, ⟨rq, e, o⟩, un⟩
  obtain ⟨r, k, p⟩ := primed J idle ok.1 e o un
  obtain ⟨t, ht, near⟩ := p.near
  have L := leaves_forall (ι := {σ // Passing Y.K r k (formatted (bytes ctx.val) (bytes msg.val)) σ}) fun σ =>
    goes_signing idle ok.1 ok.2 hc hm p σ.2
  refine sim_weaken (sim_with (sim_and (sim_counted M _ six (by omega) J) L)
    (records_stay _ _ _ _ (signing_calls _ (w := 0) (fun _ => le_rfl) ctx msg) s)) ?_
  rintro a b ⟨⟨⟨e₁, -⟩, l⟩, same⟩ - -
  refine ⟨t, same ▸ ht, fun σ P => ⟨e₁.trans (l ⟨σ, passing_near near P⟩).1, fun pk sig => ?_⟩⟩
  exact Witness.verified_of F.2 ok.1 hc p.dealt ok.2 (passing_near near P)
theorem signsAfter : SignsAfter := by
  intro W h C T p named keys ctx msg hc hm A
  have S : Sim (fun r _ => Alive r.1 → Shared r.1 → SignsIfPasses ctx msg r) (fun r' => Lost r'.2.1.2 r'.2.2)
      (run C T ⟨p, false⟩ A) (onTables C T ⟨p, false⟩ h A) := by
    rw [onTables_eq]
    unfold full
    simp only [via_self]
    refine .draw _ fun k => .draw _ fun rho => .draw _ fun s => ?_
    have F := fair C T ⟨p, false⟩ h k keys rho s named
    exact (sim_carrier (moves W _ F).1 (moves W _ F).2 F rfl hc hm).bind (fun _ _ r => .ret r) fun _ x => by exact x
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (S.odds_le (F := fun _ => False) fun a _ r e => e.2.2 (r e.1 e.2.1))).trans ?_
  have e : tableRun C T ⟨p, false⟩ h A = (fun r : (Keys × (Party → PairKey) × (Party → PairKey)) × (Said (Bool × Bytes) × Books) × U =>
      (r.2.1.1, r.2.1.2.notes.forged = true, Nunatak.Engine.Bad r.2.2.1.1 ∨ r.2.2.2)) <$>
      onTables C T ⟨p, false⟩ h A := by rw [onTables_eq]; exact wireRun_eq C _ h _ _ A
  rw [e, Functor.map_map]
  exact Env.pr_mono_map _ _ fun _ _ x => x.resolve_left id

theorem reach_of_some {P : α → Prop} {p : world.Prog α} (h : Some' P p) : Reach P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact h.imp fun b x => ⟨x.1, ih b x.2⟩
  | ask x => exact x.elim
theorem reach_carrier (M : ∀ m, Matched Y m) (J : Joint Y 0 Y.first noBooks firstU) (idle : Y.c.active = false) (alive : Alive Y.K)
    (H : Shared Y.K) (apart : ∀ n₁ n₂, (keysAt Y ⟨once, n₁, n₂⟩).Nodup) {ctx msg : Slice U8} (hc : ctx.val.length ≤ 255)
    (hm : msg.val.length < 2 ^ 29) {σ} (pass : ∀ sid r k, k.roles = Equiv.refl _ →
      (k.X = fun J => (Y.seed once.roles J sid).nonce (toCap 0)) → (r.P = fun J => (Y.seed once.roles J sid).attempt (toCap 0)) →
      Passing Y.K r k (formatted (bytes ctx.val) (bytes msg.val)) σ) :
    Reach (fun a => a.1 = some (.ok (true, sigBytes σ)) ∧ ∃ r k, Witness.Dealt Y.K r k ∧
        Passing Y.K r k (formatted (bytes ctx.val) (bytes msg.val)) σ)
      ((inTurn plan₁ (Equiv.refl _) >>= fun _ => signingTurns ctx msg).serve (host Y.C Y.T Y.c Y.K) Y.first) := by
  have a := (reach_of_some (some_inTurn (m := once) alive idle once_plan once_ok rfl apart)).and (after_first alive idle)
  rw [serve_seq]
  refine (Reach.transfer (sim_counted M _ first_count (by norm_num) J) (S := fun b => ¬ Off b.2 ∧
    (∃ rq, rq.plan = once ∧ Over Y plan₁ rq b.1.2 b.2) ∧ Unasked b.1.2) (a.mono fun b x => ⟨fun l => l.elim (fun f => ?_) x.1.2,
      x.1.2, x.2⟩)).bind ?_
  · obtain ⟨_, -, o⟩ := x.2.1
    rw [o.calm] at f; cases f
  rintro ⟨_, s⟩ ⟨⟨⟨_, B⟩, u⟩, ⟨-, j, hj, J⟩, calm, ⟨rq, e, o⟩, un⟩
  obtain ⟨r, k, p⟩ := primed J idle alive e o un
  have P := pass _ r k p.holding.roles (e ▸ p.values.1) (e ▸ p.values.2)
  have L := goes_signing idle alive H hc hm p P
  unfold Goes at L
  refine Witness.reach_of_leaves (Code.leaves_mono (Witness.transfer (P := fun b => b.1.1 = some (.ok (true, sigBytes σ)))
    (sim_counted M _ (signing_calls Move.calls (w := 1) (fun _ => le_rfl) ctx msg) (by omega) J)
    (Code.leaves_mono L fun b x => ⟨fun l => l.elim (fun f => ?_) fun f => calm (x.2.2 f), x.1⟩))
    fun _ ⟨_, x, y⟩ => ⟨x.1.trans y, r, k, p.dealt, P⟩)
  rw [x.2.1] at f; cases f
theorem reachesAfter : ReachesAfter := by
  intro W
  let A₀ := Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn (0 : Rho)))
  let K₀ := Code.keysOf ⟨0, false⟩ (fun _ => []) (0, A₀) 0 0
  have H₀ := Witness.shared_zero ⟨0, false⟩ (fun _ => []) (0, A₀)
  obtain ⟨x₀⟩ : Nonempty NoncePiece := inferInstance
  obtain ⟨p₀⟩ : Nonempty AttemptPiece := inferInstance
  obtain ⟨x, p, σ, w, -, pass⟩ := canComplete Refine.Nunatak.H K₀.a K₀.s K₀.piece (Equiv.refl _) 0 (fun _ => x₀) (fun _ => p₀) [0, 0]
    H₀.1 H₀.2.1 H₀.2.2
  obtain ⟨C, e, hC⟩ := flat_outside { realOracles with
    nonce := fun k _ _ => if k = b32Bytes 0 then x else x₀, attempt := fun k _ _ => if k = b32Bytes 0 then p else p₀ }
  refine ⟨C, someTables, 0, 0, 0, Reach.pos ?_⟩
  let k : Party → PairKey := fun q => if q = once.roles (lacking 0) then 0 else 1
  refine ⟨k, Witness.mem_unif _, 0, Witness.mem_unif _, 0, Witness.zero_key, ?_⟩
  have F := fair C someTables ⟨0, false⟩ coded k 0 0 0 0
  generalize hY : scene C someTables ⟨0, false⟩ coded _ = Y at F
  have idle : Y.c.active = false := by rw [← hY]; rfl
  have n := slice_val (x := []) (by simp)
  have m : formatted (bytes (Witness.slice []).val) (bytes (Witness.slice []).val) = [0, 0] := by rw [n.1]; rfl
  have key (J : Piece) : Y.key (once.roles (lacking J)) = if J = 0 then 0 else 1 := by
    rw [Scene.key, if_pos (hidden_all idle _), ← hY]
    fin_cases J <;> rfl
  have one : b32Bytes 1 ≠ b32Bytes 0 := fun y => one_ne_zero (b32Bytes_inj y)
  have fw := (show Y.C.Fw = C.Fw by rw [← hY]; rfl).trans hC
  have alive : Alive Y.K := by rw [← hY]; exact Witness.seed_zero
  have H : Shared Y.K := by rw [← hY]; exact Witness.shared_zero ..
  have R := reach_carrier (moves W Y F).1 (moves W Y F).2 idle alive H (fun n₁ n₂ => apart_of idle fw
    (((if_pos (hidden_all idle _)).symm.trans (key 0)).trans (if_pos rfl))
    (((if_pos (hidden_all idle _)).symm.trans (key 1)).trans (if_neg (by decide)))) (ctx := Witness.slice []) (msg := Witness.slice [])
    (by simp [n.2]) (by simp [n.2]) (σ := σ) fun sid r k' a b d => by
      have eX : k'.X = update (fun _ => x₀) 0 x := by
        rw [b]; funext J
        rw [Scene.seed, key, fw]
        show (if b32Bytes (if J = 0 then 0 else 1) = b32Bytes 0 then x else x₀) = _
        by_cases j : J = 0
        · rw [j, if_pos rfl, if_pos rfl, update_self]
        · rw [if_neg j, if_neg one, update_of_ne j]
      have eP : r.P = update (fun _ => p₀) 0 p := by
        rw [d]; funext J
        rw [Scene.seed, key, fw]
        show (if b32Bytes (if J = 0 then 0 else 1) = b32Bytes 0 then p else p₀) = _
        by_cases j : J = 0
        · rw [j, if_pos rfl, if_pos rfl, update_self]
        · rw [if_neg j, if_neg one, update_of_ne j]
      rw [m, ← hY]
      refine ⟨⟨0, by rw [a, eX, eP]; exact pass⟩, ?_⟩
      have z := Witness.whole_zero A₀
      rw [← w, ← show K₀.t = 0 from image_zero _] at z
      rw [eX, eP]; exact z
  subst hY
  refine R.bind fun a ⟨x, r, k', D, P⟩ => ?_
  have pk := slice_val (x := (PK.of K₀.a K₀.t).encode) (by rw [PK.length_encode]; norm_num)
  have sg := slice_val (x := sigBytes σ) (Witness.sigBytes_short D H P)
  exact ⟨_, _, pk.1, by rw [sg.1]; exact x, Witness.verified_of F.2 alive (by simp [n.2]) D H P pk.1 sg.1⟩

end Refine.Nunatak.Whole
