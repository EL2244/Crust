import Witness.Claims.Calls
import Witness.Claims.DsaRun
/-! # The contracts of ML-DSA have valid calls and refuse functions that do nothing, never succeed or never refuse -/
namespace PQ.Dsa.Claims
open Spec Spec.Dsa Math.Dsa NistP.Edge Run
open Spec.Keccak (little)
open PQ.Top (word)

variable {K : Keys} {t f : String} {Q : Program} {X : Outside} {Λ : Leak} {P : Params} {μ : Meaning}

local macro "shape" : tactic => `(tactic| simp [PQ.Ready, PQ.given, PQ.results, keygen, signMuC, signC, verifyMuC, verifyMessage, prepareSk, preparePk,
  keygenPrepared, signPreparedMu, signPrepared, verifyPreparedMu, verifyPrepared, muC, fn, kept, made, Param.input, Param.output, Param.free,
  view_whole, length_cells, length_blank, length_zeros, *] <;>
  and_intros <;> first | exact plain_cells _ | exact plain_blank _ | assumption | exact ⟨_, rfl, rfl⟩ | rfl)

/-- The outcome of a call of a function with a status. -/
theorem outcome {g : Sig} (h : Serves Q X Λ f { μ with sig := g }) (like : Like μ.sig g) (st : g.status = true) {c ins}
    (ok : PQ.Ready g.params c) (hi : PQ.given g.params c = ins.map cells) (pre : μ.pre ins) :
    μ.Valid Q ∧ ∃ c', (Silent Q X Λ f → c' = c) ∧ PQ.Ready g.params c' ∧
      ((∃ outs n, PQ.results g.params c' = outs.map cells ∧ outs.length = (Sig.outSizes { g with status := false }).length ∧
        little (word n) = n ∧ μ.post ins (outs ++ [word n]) ∧ Gives Q X Λ f n) ∨ Gives Q X Λ f 0 ∧ μ.fails ins) := by
  obtain ⟨v, c', gv, s, ok', r⟩ := h.run ok hi pre
  refine ⟨.of Q like ok hi pre, c', s, ok', r.imp ?_ fun ⟨e, b⟩ => ⟨gv 0 e, b⟩⟩
  rintro ⟨w, e, p⟩
  obtain ⟨n, lt, q, k⟩ := (ite_eq_left st).mp p
  exact ⟨w, n, e, by rw [← ok'.count, e, List.length_map], little_word lt, k, gv n q⟩

theorem succeeds (h : Serves Q X Λ f μ) (st : μ.sig.status = true) {n a pub l c ins}
    (e : μ.sig.params = .buffer n a [] [(0, n)] [] pub :: l) (pos : 0 < n) (ok : PQ.Ready μ.sig.params (blank n :: c))
    (hi : PQ.given μ.sig.params (blank n :: c) = ins.map cells) (pre : μ.pre ins) (good : ¬μ.fails ins) :
    μ.Valid Q ∧ ¬Silent Q X Λ f ∧ ∃ outs n, outs.length = (Sig.outSizes { μ.sig with status := false }).length ∧
      little (word n) = n ∧ μ.post ins (outs ++ [word n]) ∧ Gives Q X Λ f n :=
  let ⟨a, b, c⟩ := writes h e pos ok hi pre good; ⟨a, b, c st⟩

/-- A call without outputs returns a status that the contract allows. -/
theorem answers (h : Serves Q X Λ f μ) (st : μ.sig.status = true) {c ins} (e : Sig.outSizes { μ.sig with status := false } = [])
    (ok : PQ.Ready μ.sig.params c) (hi : PQ.given μ.sig.params c = ins.map cells) (pre : μ.pre ins) (good : ¬μ.fails ins) :
    μ.Valid Q ∧ ∃ n, little (word n) = n ∧ μ.post ins [word n] ∧ Gives Q X Λ f n := by
  obtain ⟨v, c', -, -, ⟨w, k, -, len, p⟩ | ⟨-, bad⟩⟩ := outcome h (like_refl _) st ok hi pre
  · rw [e] at len; cases List.eq_nil_of_length_eq_zero len; exact ⟨v, k, p⟩
  · exact (good bad).elim

theorem after {o : List Bytes} {n} (h : o.length = n) (r : List Bytes) (j) : (o ++ r)[n + j]! = r[j]! := by
  simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left]

theorem lengths {o : List Bytes} {n} (h : o.length = n) {r : List Bytes} {j} (l : Lengths r j) : Lengths (o ++ r) (n + j) := by
  simpa only [Lengths, Nat.add_assoc, after h] using l

theorem accepted {v pk σ n} (h : Returns P v pk σ n) (e : v = some true) (a : FullA P (part pk 0 32)) (c : FullC P (part σ 0 (P.lam / 4))) :
    n = 1 := h.elim (·.1) fun h => (h.2.elim (· e) (·.elim (· a) (· c))).elim

theorem rejected {v pk σ n} (h : Returns P v pk σ n) (e : v = some false) : n = 0 := h.elim (fun h => by simp [e] at h) (·.1)

theorem sign_eq {sk} (h : part sk 64 64 = zeros 64) (rnd) : sign P sk [] [] rnd = signMu P sk message rnd := by
  rw [sign, signInternal, skDecode_eq P sk rfl, h]; rfl

/-! ## Prepared keys -/

theorem made_sk (h : Serves Q X Λ f (prepareSk P K)) {sk σ} (s : Signed P sk σ) : (prepareSk P K).Valid Q ∧ Gives Q X Λ f 1 ∧
    ∃ x o, Holds (signerBytes P) (K.signer P) x o ∧ K.Signer P sk o ∧ (Silent Q X Λ f → x = blank (signerBytes P)) := by
  have l := s.1
  obtain ⟨v, c, sl, ok, ⟨o, n, e, -, w, p, g⟩ | ⟨-, bad⟩⟩ :=
    outcome (μ := prepareSk P K) h (like_refl _) rfl (c := [blank (signerBytes P), cells sk]) (ins := [sk]) (by shape) (by shape) trivial
  · obtain ⟨x, y, rfl, k⟩ := held ok e
    simp only [prepareSk, last, w, Keys.Signs, List.take_left' (k.2.2.2.trans (K.count P).1)] at p
    obtain ⟨rfl, -, p⟩ | ⟨-, p | p⟩ := p
    · exact ⟨v, g, x, o, k, p, fun q => (List.cons.inj (sl q)).1⟩
    · exact (p s.2.1).elim
    · exact (p s.2.2.1).elim
  · exact bad.elim

theorem made_pk (h : Serves Q X Λ f (preparePk P K)) {pk} (l : pk.length = pkBytes P) (a : FullA P (part pk 0 32)) :
    (preparePk P K).Valid Q ∧ Gives Q X Λ f 1 ∧
    ∃ x o, Holds (verifierBytes P) (K.verifier P) x o ∧ K.Verifier P pk o ∧ (Silent Q X Λ f → x = blank (verifierBytes P)) := by
  obtain ⟨v, c, sl, ok, ⟨o, n, e, -, w, p, g⟩ | ⟨-, bad⟩⟩ :=
    outcome (μ := preparePk P K) h (like_refl _) rfl (c := [blank (verifierBytes P), cells pk]) (ins := [pk]) (by shape) (by shape) trivial
  · obtain ⟨x, y, rfl, k⟩ := held ok e
    simp only [preparePk, last, w, Keys.Verifies, List.take_left' (k.2.2.2.trans (K.count P).2)] at p
    obtain ⟨rfl, p⟩ | ⟨-, p⟩ := p
    · exact ⟨v, g, x, o, k, p, fun q => (List.cons.inj (sl q)).1⟩
    · exact (p a).elim
  · exact bad.elim

theorem used_mu (h : Serves Q X Λ f (signPreparedMu P K)) {x o sk σ} (k : Holds (signerBytes P) (K.signer P) x o) (e : K.Signer P sk o)
    (s : Signed P sk σ) (pos : 0 < sigBytes P) : (signPreparedMu P K).Valid Q ∧ ¬Silent Q X Λ f ∧ Gives Q X Λ f 1 ∧
      ∀ sk', K.Signer P sk' o → signMu P sk' message (zeros 32) = some σ := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  have n := k4.trans (K.count P).1
  have lm : message.length = 64 := length_H ..
  have a0 : (o ++ [message, zeros 32])[signerCount P]! = message := after n _ 0
  have a1 : (o ++ [message, zeros 32])[signerCount P + 1]! = zeros 32 := after n _ 1
  have sg (sk) : K.Signs P sk (o ++ [message, zeros 32]) ↔ K.Signer P sk o := by rw [Keys.Signs, List.take_left' n]
  obtain ⟨v, ns, w, m, len, e', p, g⟩ := succeeds h rfl (c := [x, cells message, cells (zeros 32)]) (ins := o ++ [message, zeros 32]) rfl pos
    (by clear a0 a1 sg; shape) (by clear a0 a1 sg; shape) ⟨sk, (sg _).2 e⟩ fun q => by
      have := q sk ((sg _).2 e); rw [a0, a1] at this; exact s.2.2.2.2.1 this
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 len
  have p (sk) (h : K.Signer P sk o) : m = 1 ∧ signMu P sk message (zeros 32) = some r := by
    obtain ⟨a, _, b⟩ := p sk ((sg _).2 h); rw [a0, a1] at b; exact ⟨e'.symm.trans a, b⟩
  cases (p sk e).2.symm.trans s.2.2.2.2.2
  exact ⟨v, ns, (p sk e).1 ▸ g, fun sk h => (p sk h).2⟩

theorem used_sk (h : ∀ g, Like (signPrepared P K).sig g → Serves Q X Λ f { signPrepared P K with sig := g }) {x o sk σ}
    (k : Holds (signerBytes P) (K.signer P) x o) (e : K.Signer P sk o) (s : Signed P sk σ) (pos : 0 < sigBytes P) :
    (signPrepared P K).Valid Q ∧ ¬Silent Q X Λ f ∧ Gives Q X Λ f 1 ∧ Gives Q X Λ f 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  have n := k4.trans (K.count P).1
  have sg (sk r) : K.Signs P sk (o ++ r) ↔ K.Signer P sk o := by rw [Keys.Signs, List.take_left' n]
  have len (c : Bytes) (h : c.length < 2 ^ 64) : Lengths (o ++ [[], word 0, c, word c.length, zeros 32]) (signerCount P) :=
    lengths n (j := 0) ⟨rfl, little_word h⟩
  obtain ⟨v, ns, w, m, l, e', p, g⟩ := succeeds (h _ (like_refl _)) rfl
    (c := [x, cells [], cells (word 0), cells [], cells (word 0), cells (zeros 32)]) (ins := o ++ [[], word 0, [], word 0, zeros 32]) rfl pos
    (by clear sg len; shape) (by clear sg len; shape) ⟨⟨sk, (sg ..).2 e⟩, len [] (by decide)⟩ fun q => by
      have := q sk ((sg ..).2 e)
      rw [after n _ 2, after n _ 4, ← Nat.add_zero (signerCount P), after n _ 0, s.2.2.2.1] at this
      exact this.elim nofun s.2.2.2.2.1
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 l
  cases e'.symm.trans (p sk ((sg ..).2 e)).2.1
  let G := fn [.output (sigBytes P), kept (signerBytes P) (K.signer P), .free, .word true, .input 256, .word true, .input 32]
  have like : Like (signPrepared P K).sig G := ⟨rfl, rfl, by
    simp [G, signPrepared, fn, isFree, kept, Param.free, Param.input, Param.output]⟩
  obtain ⟨c, lc⟩ : ∃ c : Bytes, c.length = 256 := ⟨_, length_zeros _⟩
  exact ⟨v, ns, g, refuses (h G like)
    (c := [blank (sigBytes P), x, cells [], cells (word 0), cells c, cells (word c.length), cells (zeros 32)])
    (ins := o ++ [[], word 0, c, word c.length, zeros 32]) (by clear sg len; simp only [G]; shape) (by clear sg len; simp only [G]; shape)
    ⟨⟨sk, (sg ..).2 e⟩, len c (by omega)⟩ fun _ p => by
      have := (p sk ((sg ..).2 e)).1
      rw [show (o ++ _)[signerCount P + 2]! = c from after n _ 2] at this; omega⟩

theorem used_pk_mu (h : Serves Q X Λ f (verifyPreparedMu P K)) {x o pk σ m} (k : Holds (verifierBytes P) (K.verifier P) x o)
    (e : K.Verifier P pk o) (l : σ.length = sigBytes P) (lm : m.length = 64) :
    (verifyPreparedMu P K).Valid Q ∧ ∃ n, Gives Q X Λ f n ∧ Returns P (verifyMu P pk m σ) pk σ n := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  have n := k4.trans (K.count P).2
  have sg : K.Verifies P pk (o ++ [σ, m]) := by rwa [Keys.Verifies, List.take_left' n]
  obtain ⟨v, r, e', p, g⟩ := answers h rfl (c := [x, cells σ, cells m]) (ins := o ++ [σ, m]) rfl (by shape) (by shape) ⟨pk, sg⟩ id
  have := p pk sg
  rw [after n _ 1, ← Nat.add_zero (verifierCount P), after n _ 0] at this
  exact ⟨v, r, g, e' ▸ this⟩

theorem used_pk (h : Serves Q X Λ f (verifyPrepared P K)) {x o pk σ} (k : Holds (verifierBytes P) (K.verifier P) x o)
    (e : K.Verifier P pk o) (l : σ.length = sigBytes P) :
    (verifyPrepared P K).Valid Q ∧ ∃ n, Gives Q X Λ f n ∧ ∀ pk, K.Verifier P pk o → Returns P (verifyMu P pk (digest pk) σ) pk σ n := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  have n := k4.trans (K.count P).2
  have sg (pk) : K.Verifies P pk (o ++ [σ, [], word 0, [], word 0]) ↔ K.Verifier P pk o := by rw [Keys.Verifies, List.take_left' n]
  obtain ⟨v, r, e', p, g⟩ := answers h rfl (c := [x, cells σ, cells [], cells (word 0), cells [], cells (word 0)])
    (ins := o ++ [σ, [], word 0, [], word 0]) rfl (by clear sg; shape) (by clear sg; shape)
    ⟨⟨pk, (sg _).2 e⟩, lengths n ⟨rfl, rfl⟩⟩ id
  refine ⟨v, r, g, fun pk e => ?_⟩
  have := p pk ((sg _).2 e)
  rw [after n _ 1, after n _ 3, ← Nat.add_zero (verifierCount P), after n _ 0] at this
  exact e' ▸ this

/-! ## The functions -/

def checks : List String := ["verify", "verify_mu", "verify_prepared", "verify_prepared_mu"]

/-- A valid call exists and some call returns 1. The functions with results write them; those that must refuse some input return 0. -/
def Real (Q : Program) (X : Outside) (Λ : Leak) (f kind : String) (μ : Meaning) : Prop :=
  μ.Valid Q ∧ Gives Q X Λ f 1 ∧ (kind ∉ checks → ¬Silent Q X Λ f) ∧
    (kind ∈ checks ++ ["mu", "sign", "sign_mu", "prepare_sk", "sign_prepared"] → Gives Q X Λ f 0)

theorem functions_real (v : Valid P) {name : String → String}
    (h : ∀ e ∈ functions P K, ∀ g, Like e.2.sig g → Serves Q X Λ (name e.1) { e.2 with sig := g }) :
    ∀ e ∈ functions P K, Real Q X Λ (name e.1) e.1 e.2 := by
  have sp := h ("sign_prepared", signPrepared P K) (by simp [functions])
  have h : ∀ e ∈ functions P K, Serves Q X Λ (name e.1) e.2 := fun e he => h e he _ (like_refl _)
  simp only [functions, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
  obtain ⟨kg, sg, sm, vf, vm, ps, kp, -, spm, pp, vp, vpm⟩ := h
  obtain ⟨full, sk, sk', σ, σ', s, s', ne⟩ := signing v
  obtain ⟨pk, pk', τ, l1, l2, l3, a, a', c, yes, no⟩ := verifying v
  have pos : 0 < sigBytes P ∧ 0 < pkBytes P := by rcases v with rfl | rfl | rfl <;> decide
  have l4 := s.1
  have lm : message.length = 64 := length_H ..
  have ld : (digest pk).length = 64 := length_H ..
  generalize eb : List.replicate (sigBytes P) (255 : Byte) = bad
  generalize ew : List.replicate (skBytes P) (255 : Byte) = wide
  have l5 : bad.length = sigBytes P := by rw [← eb, List.length_replicate]
  have l6 : wide.length = skBytes P := by rw [← ew, List.length_replicate]
  have mal (pk m) : verifyMu P pk m bad = some false := by rw [← eb]; exact malformed v pk m
  have out : ¬InRange P wide := by rw [← ew]; exact out_of_range v
  clear eb ew
  obtain ⟨x1, x2, x, o, hx, ho, sx⟩ := made_sk ps s
  obtain ⟨y1, y2, y, u, hy, hu, sy⟩ := made_pk pp l1 a
  obtain ⟨b1, b2, b3, b4⟩ := used_mu spm hx ho s pos.1
  obtain ⟨d1, d2, d3, d4⟩ := used_sk sp hx ho s pos.1
  obtain ⟨e1, n1, e2, e3⟩ := used_pk vp hy hu l3
  obtain ⟨-, n0, e4, e5⟩ := used_pk vp hy hu l5
  obtain ⟨f1, m1, f2, f3⟩ := used_pk_mu vpm hy hu l3 ld
  obtain ⟨-, m0, f4, f5⟩ := used_pk_mu vpm hy hu l5 ld
  cases accepted (e3 pk hu) yes a c
  cases rejected (e5 pk hu) (mal ..)
  cases accepted f3 yes a c
  cases rejected f5 (mal ..)
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨x1, x2, fun _ q => ?_, fun _ => ?_⟩, ?_, ⟨d1, d3, fun _ => d2, fun _ => d4⟩,
    ⟨b1, b3, fun _ => b2, fun q => absurd q (by decide)⟩, ⟨y1, y2, fun _ q => ?_, fun q => absurd q (by decide)⟩,
    ⟨e1, e2, fun q => absurd q (by decide), fun _ => e4⟩, f1, f2, fun q => absurd q (by decide), fun _ => f4⟩
  all_goals clear x1 y1 b1 d1 e1 f1 f3 f5 e5
  · obtain ⟨r1, r2, w, n, len, e, p, g⟩ := succeeds kg rfl (c := [blank (skBytes P), cells (zeros 32)]) (ins := [zeros 32]) rfl pos.2
      (by shape) (by shape) trivial id
    match w, len with
    | [_, _], _ => exact ⟨r1, (e.symm.trans (p.resolve_right (full ·.2.1)).1) ▸ g, fun _ => r2, fun q => absurd q (by decide)⟩
  · have call (sk : Bytes) (l : sk.length = skBytes P) : let c := [blank (sigBytes P), cells sk, cells [], cells (word 0), cells [], cells (word 0), cells (zeros 32)]
        PQ.Ready (signC P).sig.params c ∧ PQ.given (signC P).sig.params c = [sk, [], word 0, [], word 0, zeros 32].map cells :=
      ⟨by shape, by shape⟩
    obtain ⟨r1, r2, w, n, len, e, p, g⟩ := succeeds sg rfl rfl pos.1 (call sk l4).1 (call sk l4).2 ⟨rfl, rfl⟩
      (·.elim nofun fun q => s.2.2.2.2.1 (by rw [message, ← s.2.2.2.1]; exact q))
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 len
    exact ⟨r1, (e.symm.trans p.2.1) ▸ g, fun _ => r2,
      fun _ => refuses sg (call wide l6).1 (call wide l6).2 ⟨rfl, rfl⟩ fun _ p => out p.2.2.1⟩
  · have call (sk : Bytes) (l : sk.length = skBytes P) : let c := [blank (sigBytes P), cells sk, cells message, cells (zeros 32)]
        PQ.Ready (signMuC P).sig.params c ∧ PQ.given (signMuC P).sig.params c = [sk, message, zeros 32].map cells := ⟨by shape, by shape⟩
    obtain ⟨r1, r2, w, n, len, e, p, g⟩ := succeeds sm rfl rfl pos.1 (call sk l4).1 (call sk l4).2 trivial s.2.2.2.2.1
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 len
    exact ⟨r1, (e.symm.trans p.1) ▸ g, fun _ => r2,
      fun _ => refuses sm (call wide l6).1 (call wide l6).2 trivial fun _ p => out p.2.1⟩
  · have call (σ : Bytes) (l : σ.length = sigBytes P) := answers vf rfl
      (c := [cells pk, cells σ, cells [], cells (word 0), cells [], cells (word 0)]) (ins := [pk, σ, [], word 0, [], word 0]) rfl
      (by shape) (by shape) ⟨rfl, rfl⟩ id
    obtain ⟨r, n, e, p, g⟩ := call τ l3
    obtain ⟨-, n', e', p', g'⟩ := call bad l5
    exact ⟨r, (e.symm.trans (accepted p yes a c)) ▸ g, fun q => absurd q (by decide), fun _ => (e'.symm.trans (rejected p' (mal ..))) ▸ g'⟩
  · have call (σ : Bytes) (l : σ.length = sigBytes P) := answers vm rfl (c := [cells pk, cells σ, cells (digest pk)])
      (ins := [pk, σ, digest pk]) rfl (by shape) (by shape) trivial id
    obtain ⟨r, n, e, p, g⟩ := call τ l3
    obtain ⟨-, n', e', p', g'⟩ := call bad l5
    exact ⟨r, (e.symm.trans (accepted p yes a c)) ▸ g, fun q => absurd q (by decide), fun _ => (e'.symm.trans (rejected p' (mal ..))) ▸ g'⟩
  · obtain ⟨-, -, x', o', hx', ho', sx'⟩ := made_sk ps s'
    cases (sx q).trans (sx' q).symm
    cases hx.same hx'
    exact ne (Option.some.inj ((b4 _ ho').symm.trans s'.2.2.2.2.2))
  · obtain ⟨-, _, -, -, ⟨w, n, -, -, e, p, g⟩ | ⟨g, -⟩⟩ := outcome (μ := prepareSk P K) ps (like_refl _) rfl (c := [blank (signerBytes P), cells wide])
      (ins := [wide]) (by shape) (by shape) trivial
    · simp only [prepareSk, last, e] at p
      exact (p.resolve_left (out ·.2.1)).1 ▸ g
    · exact g
  · obtain ⟨r1, r2, w, n, len, e, p, g⟩ := succeeds kp rfl (c := [blank (signerBytes P), cells (zeros 32)]) (ins := [zeros 32]) rfl pos.2
      (by shape) (by shape) trivial full
    simp only [keygenPrepared, last, e] at p
    exact ⟨r1, (p.resolve_right (full ·.2)).1 ▸ g, fun _ => r2, fun q => absurd q (by decide)⟩
  · obtain ⟨-, -, y', u', hy', hu', sy'⟩ := made_pk pp l2 a'
    cases (sy q).trans (sy' q).symm
    cases hy.same hy'
    cases rejected (e3 _ hu') no

theorem mu_real (h : Serves Q X Λ f muC) : Real Q X Λ f "mu" muC := by
  have call (n : Nat) : let c := [blank 64, cells (zeros 64), cells (word n), cells [], cells (word 0), cells [], cells (word 0)]
      PQ.Ready muC.sig.params c ∧ PQ.given muC.sig.params c = [zeros 64, word n, [], word 0, [], word 0].map cells := ⟨by shape, by shape⟩
  obtain ⟨r1, r2, w, n, len, e, p, g⟩ := succeeds h rfl rfl (by decide) (call 0).1 (call 0).2 ⟨by decide, rfl, rfl⟩ (·.elim (by decide) (by decide))
  obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 len
  exact ⟨r1, (e.symm.trans p.2.2.1) ▸ g, fun _ => r2,
    fun _ => refuses h (call 2).1 (call 2).2 ⟨by decide, rfl, rfl⟩ fun _ p => absurd p.1 (by decide)⟩

theorem real (h : Served (api K t) Q X Λ) : Real Q X Λ ("fastpq_mldsa_mu_" ++ t) "mu" muC ∧
    ∀ s ∈ [("44", mldsa44), ("65", mldsa65), ("87", mldsa87)], ∀ e ∈ functions s.2 K,
      Real Q X Λ ("fastpq_mldsa" ++ s.1 ++ "_" ++ e.1 ++ "_" ++ t) e.1 e.2 :=
  ⟨mu_real (h _ _ (.inl ⟨rfl, rfl⟩) _ (like_refl _)), fun s hs =>
    functions_real (name := fun e => "fastpq_mldsa" ++ s.1 ++ "_" ++ e ++ "_" ++ t)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; exact hs.imp (congrArg Prod.snd) (·.imp (congrArg Prod.snd) (congrArg Prod.snd)))
      fun e he => h _ _ (.inr ⟨s, hs, e, he, rfl, rfl⟩)⟩

theorem Real.active {kind} (h : Real Q X Λ f kind μ) : Active Q X Λ f :=
  (Decidable.em (kind ∈ checks)).elim (fun c => .inr ⟨h.2.2.2 (List.mem_append_left _ c), h.2.1⟩) fun c => .inl (h.2.2.1 c)

theorem valid (h : Served (api K t) Q X Λ) (a : api K t f μ) : μ.Valid Q := by
  obtain ⟨rfl, rfl⟩ | ⟨s, hs, e, he, rfl, rfl⟩ := a
  · exact (real h).1.1
  · exact ((real h).2 s hs e he).1

theorem demanding (K t) : Demanding (api K t) := fun f μ a => by
  obtain ⟨rfl, rfl⟩ | ⟨s, hs, e, he, rfl, rfl⟩ := a
  · exact ⟨unreserved (by decide +kernel) _, fun _ _ _ h => (real h).1.active⟩
  · exact ⟨by simp only [String.append_assoc]; exact unreserved (by decide +kernel) _, fun _ _ _ h => ((real h).2 s hs e he).active⟩

theorem empty_build (K a64 t) : ¬Build.Proved ⟨a64, [], ⟨[], []⟩⟩ fun _ : Perm => api K t :=
  (demanding K t).build (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, nofun⟩)

theorem empty_port (K t) : ¬Port.Proved ⟨[], []⟩ fun _ : Perm => api K t := (demanding K t).port (.inl ⟨rfl, rfl⟩) (.inr rfl)

end PQ.Dsa.Claims
