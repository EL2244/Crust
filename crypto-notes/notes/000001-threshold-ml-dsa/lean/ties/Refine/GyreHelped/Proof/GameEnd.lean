import Refine.GyreHelped.Proof.GameHandoff
import Refine.Mldsa.Proof.Claim
import Common.Tools.Encoding
import Common.Tools.Calls
/-! # The end of a run, on both sides -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- What the translated verifier accepts, the model's verifier accepts once it is decoded. -/
theorem accepts_of {P : Setting} {p} (hp : IsPublic p P) {m sig : Bytes}
    (h : ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) :
    let x := Fips204.sigDecode Fips204.ml65 sig
    accepts W.hash 55 P.pk m (Fips204.toSig x.1 x.2.1 (x.2.2.getD (.replicate _ (.replicate _ false)))) = pure True := by
  obtain ⟨u, v, hu, hv, e⟩ := h
  obtain ⟨A, hA, ct, z, hh, e1, e2⟩ := Mldsa.meets_games _ _ _ e
  rw [deref_val, hp.pk] at hA e2
  rw [hv] at e1
  rw [hu] at e2
  have len : P.pk.encode.length = 1952 := by have := hp.stock.1; rwa [hp.set] at this
  obtain ⟨r1, r2⟩ := PK.encode_inj (Fips204.encode_toPK len A)
  obtain ⟨A', hA', -, eA⟩ := hp.matrix
  rw [← Fips204.rho_toPK len A, r1] at hA
  obtain rfl : A' = A := Option.some.inj (hA'.symm.trans hA)
  have pk : Fips204.toPK P.pk.encode A' = P.pk := by
    show PK.mk (Fips204.toPK P.pk.encode A').rho (Fips204.toMat A') (Fips204.toPK P.pk.encode A').t1 = _
    rw [r1, r2, eA]; rfl
  rw [pk] at e2
  obtain ⟨V, v1, v2⟩ : ∃ V, accepts W.hash 55 P.pk m (Fips204.toSig ct z hh) = pure V ∧
      Common.fixed Fips204.real.out (accepts (call : Bytes → Common.P Out) 55 P.pk m (Fips204.toSig ct z hh)) = PMF.pure V := ⟨_, rfl, rfl⟩
  have : V = True := by
    have := v2.symm.trans e2
    simpa using congrArg PMF.support this
  simp only [e1, Option.getD_some, v1, this]

theorem signed_iff {N : ℕ} {C : Finset (Fin N)} {logs : List (Log N)} {st : Layer.State lock N} (h : List.Forall₂ Match logs st.nonces)
    (m : Bytes) : st.Signed C m → ∃ r ∈ logs, ∀ j ∈ r.S, j ∉ C → r.msg j = some m := by
  rintro ⟨r, hr, e⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  have lt : i < logs.length := h.length_eq ▸ (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨m1, m2, -⟩ := forall₂_at h (List.getElem?_eq_getElem lt) hi
  exact ⟨_, List.getElem_mem lt, fun j hj hc => m2 ▸ e j (mem_sdiff.2 ⟨m1 ▸ List.mem_toFinset.2 hj, hc⟩)⟩

theorem shim_calls (O : Oracles) (P : Setting) (C) (x st) :
    (shim O P C x st).Calls (Sum.elim (fun _ => false) Layer.Ask.isHandoff) (1 * (Sum.elim (fun _ => false) Ask.isHandoff x).toNat) ∧
    (shim O P C x st).Calls (Sum.elim (fun _ => false) Layer.Ask.isOracle) (1 * (Sum.elim (fun _ => false) Ask.isOracle x).toNat) := by
  have relay_calls {τ : Type} {o n j small step} {known : Option τ} {answer : τ → Up P.N Bytes} (h : ∀ k, (answer k).Calls o n) :
      (relay P C st j small step known answer).Calls o n := by
    unfold relay
    split
    · trivial
    split
    · trivial
    · split
      · exact Prog.Calls.bind_le (h _) (fun _ => .pure _ 0) le_rfl
      · trivial
  rcases x with y | _ | _ | _ | _ | _
  · exact y.elim
  · simp only [shim]
    split
    · exact ⟨trivial, trivial⟩
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨relay_calls fun _ => ⟨le_rfl, fun _ => trivial⟩, relay_calls fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨relay_calls fun _ => ⟨le_rfl, fun _ => trivial⟩, relay_calls fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨relay_calls fun _ => ⟨le_rfl, fun _ => trivial⟩, relay_calls fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩

theorem exists_signers [Wide] (P : Setting) (share : Fin P.N → Layer.KeyShare lock P.N) (K : Fin P.N → Fin 284 → F11)
    (pair : Pairs P.N (Fin 32 → Fin 256)) : ∃ f : Fin P.N → sign.Signer, ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧ y.me = j ∧
      y.share = share j ∧ y.K = K j ∧ y.holder = (fun i => ofFn (pair j i)) ∧ sign.Signer.new k = ok (f j) := by
  have all (j : Fin P.N) : ∃ x : sign.Signer, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧ y.me = j ∧ y.share = share j ∧ y.K = K j ∧
      y.holder = (fun i => ofFn (pair j i)) ∧ sign.Signer.new k = ok x := by
    obtain ⟨σ, e⟩ := (columns P 0).2.2 ⟨j, 0, 0, K j, fun i => ofFn (pair j i), fun _ => List.replicate 32 0⟩ (share j)
    obtain ⟨k, hk⟩ := exists_holderKey (P := P) ⟨j, (share j).1, σ, K j, fun i => ofFn (pair j i), fun _ => List.replicate 32 0⟩
      (fun _ => List.length_ofFn) fun _ => List.length_replicate
    exact ⟨_, k, _, hk, rfl, e, rfl, rfl, rfl⟩
  choose f hf using all
  exact ⟨f, hf⟩

theorem Sim.congr_right {α β : Type} {Rel : α → β → Prop} {p : Pg α} {q q' : Pg β} (e : q = q') (h : Sim Rel p q') : Sim Rel p q := e ▸ h
theorem played [Wide] (O : Oracles) {P : Setting} {p} (hp : IsPublic p P) {s : Pair} (ht : P.t = image P.a.2 s) (C K share)
    (pair : Pairs P.N (Fin 32 → Fin 256)) {f : Fin P.N → sign.Signer} (hf : ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧ y.me = j ∧
      y.share = share j ∧ y.K = K j ∧ y.holder = (fun i => ofFn (pair j i)) ∧ sign.Signer.new k = ok (f j))
    (B : Prog (W.Q ⊕ Ask P.N) (Two W.R Ask.Reply) (Bytes × Bytes)) :
    Sim (· → ·) (B.serve (holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K fun j i => ofFn (pair j i))
        ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩ >>= fun r => pure (r.2.failed ∨
          ((∃ u v : Slice U8, bytes u.val = r.1.1 ∧ bytes v.val = r.1.2 ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) ∧
            ¬ ∃ ρ ∈ r.2.logs, ∀ j ∈ ρ.S, j ∉ C → ρ.msg j = some r.1.1)))
      ((B.serve (shim O P C) (fun j => ⟨⟨j, 0, 0, 0, fun i => ofFn (pair j i), fun _ => []⟩, [], [], 0⟩, []) >>= fun r =>
          let x := Fips204.sigDecode Fips204.ml65 r.1.2
          pure (r.1.1, Fips204.toSig x.1 x.2.1 (x.2.2.getD (.replicate _ (.replicate _ false))))).serve (model s C K share)
        Layer.State.empty >>= fun r => (accepts W.hash 55 P.pk r.1.1 r.1.2 : Pg Prop) >>= fun v => pure (v ∧ ¬ r.2.Signed C r.1.1)) := by
  have start : Good O C K (fun j i => ofFn (pair j i)) share
      ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩
      ((fun j => ⟨⟨j, 0, 0, 0, fun i => ofFn (pair j i), fun _ => []⟩, [], [], 0⟩, []), Layer.State.empty) := by
    refine ⟨rfl, rfl, .nil, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun j _ => ?_⟩
    obtain ⟨k, y, h1, h2, h3, h4, h5, h6⟩ := hf j
    have : f j = ⟨k, alloc.vec.Vec.new _, 0#u64, alloc.vec.Vec.new _⟩ := by simpa [sign.Signer.new, eq_comm] using h6
    exact ⟨⟨y, [], [], 0⟩, by show IsSigner O (f j) _; rw [this]; exact ⟨h1, rfl, .nil, rfl⟩, ⟨h2, h3, h4, h5, rfl, rfl⟩, rfl, .nil, le_rfl, fun _ t => by cases t⟩
  have run := Sim.serve (step_all hp ht) B start
  rw [serve_seq, serve_serve_pair, LawfulMonad.bind_assoc, bind_map_left]
  refine Sim.bind run ?_
  rintro ⟨⟨m, sig⟩, st⟩ ⟨_, u⟩ ⟨rfl, good⟩
  by_cases win : ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true
  · simp only [serve_pure, pure_bind]
    refine Sim.congr_right (congrArg (fun x : Pg Prop => x >>= _) (accepts_of hp win)) (Sim.pure ?_)
    rintro (t | ⟨-, t⟩)
    · rw [good.failed] at t; cases t
    · exact ⟨trivial, mt (signed_iff good.logs m) t⟩
  · refine Sim.of_forall _ fun _ => ?_
    rintro (t | ⟨t, -⟩)
    · rw [good.failed] at t; cases t
    · exact absurd t win

end Refine.GyreHelped
