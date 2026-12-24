import Refine.GyreHelped.Proof.OracleTools
import Refine.GyreHelped.Witness.Paths
/-! # The game under random oracles is played and can be won -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped MeasureTheory
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

def handsR (N : ℕ) (m sig : Bytes) : RealForger N := ⟨Unit, fun _ => pure ((∅, 0), 0, ()), fun _ _ => pure (m, sig)⟩
/-- A run with no call at all is won exactly when the test passes: the signers have values, and none fails. -/
theorem idle_run [Wide] (P : Setting) (p C K share pair out) (φ : Verdict) (g) : realRun P p C K share pair (pure out) φ g =
    sample (unif (Pairs P.N (Fin 32 → Fin 256))) >>= fun _ => pure (φ out fun _ => False) := by
  refine bind_congr fun hidden => ?_
  obtain ⟨f, e, -⟩ := some?_exists (exists_signers P share K fun j i => if j ∈ C ∨ i ∈ C then pair j i else hidden (min j i) (max j i))
  dsimp only
  erw [e]
  show (pure (false = true ∨ φ out fun m => ∃ r ∈ ([] : List (Log P.N)), ∀ j ∈ r.S, j ∉ C → r.msg j = some m) : Pg Prop) = _
  simp only [Bool.false_eq_true, false_or, List.not_mem_nil, false_and, exists_false]
  rfl
theorem idle_same [Wide] (P₀ : Setting) (m sig : Bytes) (g g' : (z : Point) → z.V P₀.N) :
    realGame P₀ (handsR _ m sig) g = realGame P₀ (handsR _ m sig) g' := by
  unfold realGame
  refine bind_congr fun a => bind_congr fun s => ?_
  simp only [handsR, via_pure, pure_bind]
  split
  · rfl
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  generalize some? _ = o
  rcases o with _ | p
  · rfl
  · have same (P p C K share pair) (φ : Verdict) (g g') :
        realRun P p C K share pair (pure (m, sig)) φ g = realRun P p C K share pair (pure (m, sig)) φ g' := by rw [idle_run, idle_run]
    exact same { P₀ with a := a, t := image a.2 s } _ _ _ _ _ _ g g'
/-- **The game can be won by a signature.** A forger that calls nothing and hands in a published signature wins with positive
chance, and such a run is won only by the test on its output. -/
theorem winnableR [Wide] (P₀ : Setting) : (∃ m sig, (handsR P₀.N m sig).Bounds 0 0 0 0 ∧ 0 < chance (realGame P₀ (handsR _ m sig))) ∧
    ∀ P p C K share pair out (φ : Verdict) g, realRun P p C K share pair (pure out) φ g =
      sample (unif (Pairs P.N (Fin 32 → Fin 256))) >>= fun _ => pure (φ out fun _ => False) := by
  refine ⟨?_, idle_run⟩
  obtain ⟨k, m, sig, hA, n1, n2, v, sm, ss⟩ := published
  refine ⟨m, sig, ⟨fun _ => trivial, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  let g₀ : (z : Point) → z.V P₀.N := fun | .dig _ => 0 | .head _ => 0 | .tail _ => 0
  have e : (fun g => W.env.law (realGame P₀ (handsR _ m sig) g) True) = fun _ => W.env.law (realGame P₀ (handsR _ m sig) g₀) True :=
    funext fun g => by rw [idle_same P₀ m sig g g₀]
  rw [chance, e, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (?_ : Can True _)) (PMF.apply_ne_top _ _)
  have ea : expand k.rho = Fips204.toMat k.A := by rw [expand, hA]; rfl
  refine Can.bind (a := k.a) ?_ (Can.bind (a := k.s) (.sample ?_) (Can.bind (.pure rfl) ?_))
  · exact Can.bind (f := fun rho => pure (rho, expand rho)) (.sample (PMF.mem_support_uniformOfFintype k.rho)) (.pure (by rw [ea]; rfl))
  · simp only [Stock.key, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    rw [Fips204.norm_eq_size, ← Fips204.toVec_eq] at n1 n2
    exact ⟨_, in_box n1, _, in_box n2, rfl⟩
  dsimp only
  rw [if_neg (by have := P₀.signers; rw [card_empty]; omega)]
  refine .some fun K₀ => .some fun c1 => .some fun cσ => ?_
  obtain ⟨p, e', hp⟩ := some?_exists (exists_public { P₀ with a := k.a, t := image k.a.2 k.s } P₀.kid_length ⟨k.A, hA, Eq.refl (Fips204.toMat k.A)⟩)
  erw [e']
  obtain ⟨u, -, u2, -⟩ := slice?_small sm
  obtain ⟨w, -, w2, -⟩ := slice?_small ss
  obtain ⟨r, r1, r2⟩ := WP.spec_imp_exists (Mldsa.verify_internal_spec .MlDsa65 p.pk.deref u w)
  have pk : bytes p.pk.deref.val = k.pk := by
    rw [deref_val, hp.pk, Setting.pk]; show (PK.of k.a (image k.a.2 k.s)).encode = _
    rw [k.image_eq, k.encode_eq]
  rw [pk, u2, w2] at r2
  have won (P p C K share pair) (φ : Verdict) (h : φ (m, sig) fun _ => False) (g) : Can True (realRun P p C K share pair (pure (m, sig)) φ g) := by
    rw [idle_run]; exact .some fun _ => .pure (eq_true h).symm
  exact won { P₀ with a := k.a, t := image k.a.2 k.s } p _ _ _ _ _ ⟨⟨u, w, u2, w2, by rw [r1, r2.2 v]⟩, not_false⟩ g₀

abbrev HostR (P : Setting) (g : (z : Point) → z.V P.N) (p : gyre_helped.key.Public) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11)
    (key : Fin P.N → Fin P.N → Bytes) : (x : Query P.N) → State P.N → Pg (x.Reply × State P.N) := signers P g p C K key

variable {P : Setting} {g : (z : Point) → z.V P.N} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes}
  {p : gyre_helped.key.Public}

/-- Holder j holds the one attempt of name id at the stage t, and no call has failed. -/
def AtR (g : (z : Point) → z.V P.N) (j : Fin P.N) (id : Name) (t : Stage) (st : State P.N) : Prop :=
  st.failed = false ∧ ∃ y a, a.id = id ∧ IsSigner (.of g) (st.signer j) (⟨y, [], [(a, t)], 0⟩ : Signer P)

theorem act_answers {st : State P.N} {j} (hj : j ∉ C) {f} {step : Oracles → Except Abort Bytes × Signer P} (hf : Runs (.of g) f step)
    {w s'} (e : step (.of g) = (.ok w, s')) (note) :
    ∃ x, act P C st j (f (Oracles.of g).ext) note = (.ok w, { st with signer := update st.signer j x, logs := note }) ∧ IsSigner (.of g) x s' := by
  obtain ⟨r, x, h1, h2, h3⟩ := hf (.of g) rfl
  rw [e] at h2 h3
  exact ⟨x, by simp only [act, if_neg hj, h1, Option.map_some, h2], h3⟩

variable [Wide] (hp : IsPublic p P) {j : Fin P.N} (hj : j ∉ C) {id : Name} {st : State P.N}
include hp hj
theorem oneR {msg : Bytes} (hm : Small (request1 (id, msg))) (h : AtR g j id .held st) :
    All (fun r => (∃ w, r.1 = .ok w) ∧ AtR g j id (.first msg) r.2) (HostR P g p C K key (.round1 j msg (request1 (id, msg))) st) := by
  obtain ⟨h0, y, a, rfl, hx⟩ := h
  have e1 : read request1 (request1 (a.id, msg)) = some (a.id, msg) := read_enc fun _ e => Witness.request1_injective e
  have hm' : Small msg := by simp only [Small, request1, List.length_append] at hm ⊢; omega
  obtain ⟨x, e, hx'⟩ := act_answers (st := st) hj (runs_one hp hx hm hm') (round1_ok e1 (by rw [place0]; rfl) _) (noteMsg st.logs j msg (request1 (a.id, msg)))
  simp only [HostR, signers]
  refine .pure ?_
  erw [e]
  refine ⟨⟨_, rfl⟩, h0, y, a, rfl, ?_⟩
  simpa only [update_self, place0, List.set_cons_zero] using hx'
theorem twoR {msg : Bytes} (e : Fin 308 → Fq) (h : AtR g j id (.first msg) st) :
    All (fun r => (∃ w, r.1 = .ok w) ∧ AtR g j id (.second msg e) r.2) (HostR P g p C K key (.round2 j (request2 (id, e))) st) := by
  obtain ⟨h0, y, a, rfl, hx⟩ := h
  have e1 : read request2 (request2 (a.id, e)) = some (a.id, e) := read_enc fun _ e => Witness.request2_injective e
  have hm : Small (request2 (a.id, e)) := by
    simp only [Small, request2, List.length_append, Name.bytes_length, wire_length, List.length_ofFn]; norm_num
  obtain ⟨x, e', hx'⟩ := act_answers (st := st) hj (runs_two hp hx hm) (round2_ok e1 (by rw [place0]; rfl) _) st.logs
  simp only [HostR, signers]
  refine .pure ?_
  erw [e']
  refine ⟨⟨_, rfl⟩, h0, y, a, rfl, ?_⟩
  simpa only [update_self, place0, List.set_cons_zero] using hx'
theorem threeR {msg : Bytes} {e : Fin 308 → Fq} (h : AtR g j id (.second msg e) st) :
    All (fun r => (∃ w, r.1 = .ok w) ∧ r.2.failed = false) (HostR P g p C K key (.round3 j (request3 (id, psi0, psi1))) st) := by
  obtain ⟨h0, y, a, rfl, hx⟩ := h
  have e1 : read request3 (request3 (a.id, psi0, psi1)) = some (a.id, psi0, psi1) := read_enc fun _ e => Witness.request3_injective e
  have hm : Small (request3 (a.id, psi0, psi1)) := by
    simp only [Small, request3, List.length_append, Name.bytes_length, wire_length, List.length_ofFn]; norm_num
  obtain ⟨x, e', hx'⟩ := act_answers (st := st) hj (runs_three hp hx hm)
    ((round3_ok e1 (by rw [place0]; rfl) _).trans (Prod.ext (if_pos (passes _ _ _ _)) rfl)) st.logs
  simp only [HostR, signers]
  refine .pure ?_
  erw [e']
  exact ⟨⟨_, rfl⟩, h0⟩
/-- Under any function, a hand-off and three rounds of holder j are answered, and no call fails. -/
theorem answersR {f : Fin P.N → sign.Signer} (hf : ∀ i, ∃ y : HolderKey P, y.me = i ∧ IsSigner (.of g) (f i) ⟨y, [], [], 0⟩) {S : List (Fin P.N)}
    (hS : S.Nodup ∧ S.length = P.T) (mem : j ∈ S) (d named coord) (msg : Bytes) (hm : Small (request1 (id, msg))) (e : Fin 308 → Fq) :
    All (fun r => r.1 ∧ r.2.failed = false) (Prog.serve (HostR P g p C K key) (do
      let a ← call (R := Query.Reply) (.handoff id d S named coord)
      let b ← call (R := Query.Reply) (.round1 j msg (request1 (id, msg)))
      let c ← call (R := Query.Reply) (.round2 j (request2 (id, e)))
      let z ← call (R := Query.Reply) (.round3 j (request3 (id, psi0, psi1)))
      pure (a = true ∧ (∃ w, b = .ok w) ∧ (∃ w, c = .ok w) ∧ ∃ w, z = .ok w))
      ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩) := by
  simp only [serve_seq, serve_call, serve_pure]
  refine (zero (O := .of g) (p := p) (K := K) (key := key) (id := id) hj hf hS mem d named coord).bind fun a ha =>
    (oneR hp hj hm ⟨ha.2.2.1, ha.2.2.2.1⟩).bind fun b hb => (twoR hp hj e hb.2).bind fun c hc =>
    (threeR hp hj hc.2).bind fun z hz => .pure ⟨⟨ha.1, hb.1, hc.1, hz.1⟩, hz.2⟩
end Refine.GyreHelped.Witness
