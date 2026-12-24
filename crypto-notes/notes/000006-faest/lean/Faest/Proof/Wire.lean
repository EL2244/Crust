import Faest.Spec.Wire
import Faest.Proof.Encode
import Faest.Proof.ProbWP
import Faest.Proof.ProbAtMost
/-! The wire-level games reduce to the structured ones. -/
namespace Faest
open Prog hiding pure bind

theorem ofBits_drop_bitsL {n : Nat} (l : List (BitVec n)) (r : Bits) (i : Nat) (hi : i < l.length) :
    ofBits n ((bitsL l ++ r).drop (i * n)) = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [bitsL_cons, List.append_assoc]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, drop_toBits_append]
      exact ih i (by simpa using hi)

theorem chunks_bitsL {n m : Nat} (v : Vector (BitVec n) m) (r : Bits) :
    chunks n m (bitsL v.toList ++ r) = v := by
  apply Vector.ext; intro i hi
  simp only [chunks, Vector.getElem_ofFn]
  rw [ofBits_drop_bitsL _ _ _ (by simpa using hi)]; simp

theorem chunks_bitsK {n m : Nat} (v : Vector (GF n) m) (r : Bits) :
    (chunks n m (bitsK v.toList ++ r)).map GF.mk = v := by
  rw [bitsK_eq_bitsL, ← Vector.toList_map, chunks_bitsL]
  apply Vector.ext; intro i hi; simp

theorem drop_bitsL {n m : Nat} (v : Vector (BitVec n) m) (r : Bits) :
    (bitsL v.toList ++ r).drop (m * n) = r := List.drop_left' (by simp)
theorem drop_bitsK {n m : Nat} (v : Vector (GF n) m) (r : Bits) :
    (bitsK v.toList ++ r).drop (m * n) = r := List.drop_left' (by simp)

theorem Signature.read_toBits {P : Params} (σ : Signature P) : Signature.read P σ.toBits = σ := by
  unfold Signature.read Signature.toBits
  simp only [List.append_assoc, drop_bitsL, drop_bitsK, drop_toBits_append, chunks_bitsL, chunks_bitsK,
    ofBits_toBits_append, ofBits_toBits]

theorem Signature.parse_toBits {P : Params} (σ : Signature P) : Signature.parse P σ.toBits = some σ := by
  rw [Signature.parse, ite_eq_left (by rw [Signature.toBits_length]; rfl), Signature.read_toBits]

theorem Signature.parse_eq_some {P : Params} {l : Bits} {σ : Signature P} :
    Signature.parse P l = some σ ↔ σ.toBits = l := by
  refine ⟨fun h => ?_, fun h => h ▸ Signature.parse_toBits σ⟩
  have hl : l.length = P.sigLen := by
    unfold Signature.parse at h; split at h
    · assumption
    · cases h
  obtain ⟨s, rfl⟩ := Signature.toBits_surjective (P := P) hl
  rw [Signature.parse_toBits] at h; cases h; rfl

theorem Signature.parse_eq_none {P : Params} {l : Bits} :
    Signature.parse P l = none ↔ l.length ≠ P.sigLen := by
  unfold Signature.parse; split <;> simp [*]

namespace Ctx
variable {C : Ctx}

def encSigned (s : List (Bits × Option (Signature C.P))) : List (Bits × Option Bits) :=
  s.map fun e => (e.1, e.2.map Signature.toBits)

theorem wire_simulate {α : Type} (det k pk) (X : Prog C.WSig α) (s) :
    X.simulate (C.wireOracles det k pk) (encSigned s) =
      ((X.lift (C.adaptQuery det)).simulate (C.realOracles k pk) s).bind fun r =>
        .pure (r.1, encSigned r.2) := by
  induction X generalizing s with
  | pure a => rfl
  | unif n f ih => simp only [simulate_unif, lift_unif, unif_bind, ih]
  | query q f ih =>
    cases q with
    | ro q =>
      simp only [simulate_query, lift_query, simulate_bind, adaptQuery, bind_assoc']
      rw [simulate_ask (S := C.AdvSig)]
      simp only [wireOracles, realOracles, bind_assoc', pure_bind']
      congr 1; funext a; exact ih a _
    | sign m =>
      have key (rho : C.Key) :
          ((C.sign k pk m rho).bind fun σ => (f (σ.map Signature.toBits)).simulate
              (C.wireOracles det k pk) ((m, σ.map Signature.toBits) :: encSigned s)) =
            ((ask (S := C.AdvSig) (.sign m rho)).simulate (C.realOracles k pk) s).bind fun r =>
              (((f (r.1.map Signature.toBits)).lift (C.adaptQuery det)).simulate
                (C.realOracles k pk) r.2).bind fun r => .pure (r.1, encSigned r.2) := by
        rw [simulate_ask (S := C.AdvSig)]
        simp only [realOracles, bind_assoc', pure_bind']
        congr 1; funext σ; exact ih _ ((m, σ) :: s)
      cases det
      · simp only [simulate_query, lift_query, simulate_bind, adaptQuery, wireOracles, signBits,
          pickRho, bind_eq, pure_eq, bind_assoc', pure_bind', Bool.false_eq_true,
          ite_false, simulate_bits]
        congr 1; funext rho; exact key rho
      · simp only [simulate_query, lift_query, simulate_bind, adaptQuery, wireOracles, signBits,
          pickRho, bind_eq, pure_eq, bind_assoc', pure_bind', ite_true]
        exact key 0

theorem wire_le (det : Bool) (A : C.WForger) (W : List (Bits × Option Bits) → Bits → Bits → Bool)
    (W' : List (Bits × Option (Signature C.P)) → Bits → Signature C.P → Bool)
    (h : ∀ s m σ, W (encSigned s) m σ.toBits = true → W' s m σ = true) :
    probROM ((C.keyGen (S := C.O)).bind fun kp =>
      ((A kp.2).simulate (C.wireOracles det kp.1 kp.2) []).bind fun r =>
        (C.verifyBits kp.2 r.1.1 r.1.2).bind fun ok => .pure (ok && W r.2 r.1.1 r.1.2)) ≤
    probROM ((C.keyGen (S := C.O)).bind fun kp =>
      ((C.adapt det A kp.2).simulate (C.realOracles kp.1 kp.2) []).bind fun r =>
        (C.verify kp.2 r.1.1 r.1.2).bind fun ok => .pure (ok && W' r.2 r.1.1 r.1.2)) := by
  simp only [probROM_eq, wp_bind]
  refine wp_mono _ _ fun ⟨⟨k, pk⟩, c⟩ => ?_
  have e := wire_simulate det k pk (A pk) []
  simp only [show encSigned (C := C) [] = [] from rfl] at e
  simp only [e, adapt, simulate_bind, simulate_pure, wp_bind, wp_pure]
  refine wp_mono _ _ fun ⟨⟨⟨m, l⟩, s⟩, c⟩ => ?_
  dsimp only
  cases hp : Signature.parse C.P l with
  | none =>
    simp only [verifyBits, hp, wp_pure]
    rw [ind_false (by simp)]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  | some σ =>
    obtain rfl := Signature.parse_eq_some.1 hp
    simp only [verifyBits, hp, Signature.read_toBits]
    refine wp_mono _ _ fun r => ind_mono fun hr => ?_
    simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨hr.1, h _ _ _ hr.2⟩

theorem advEUFWire_le (det : Bool) (A : C.WForger) :
    C.advEUFWire det A ≤ C.advEUF (C.adapt det A) := by
  have := wire_le det A (fun s m _ => !(s.map (·.1)).contains m)
    (fun s m _ => !(s.map (·.1)).contains m) fun s m σ h => by
      rwa [encSigned, List.map_map] at h
  unfold advEUFWire advEUF eufGame
  simp only [bind_eq, pure_eq]
  exact this

theorem advSUFWire_le (det : Bool) (A : C.WForger) :
    C.advSUFWire det A ≤ C.advSUF (C.adapt det A) :=
  wire_le det A (fun s m l => !s.contains (m, some l)) (fun s m σ => !s.contains (m, some σ))
    fun s m σ h => by
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h ⊢
      exact fun hm => h (List.mem_map.2 ⟨_, hm, rfl⟩)

theorem atMost_adaptQuery (det : Bool) {p : WQ → Bool} {p' : AdvQ C → Bool}
    (h1 : ∀ q, p' (.ro q) = p (.ro q)) (h2 : ∀ m r, p' (.sign m r) = p (.sign m)) (q : WQ) :
    AtMost (S := C.AdvSig) p' (C.adaptQuery det q) (if p q then 1 else 0) := by
  cases q with
  | ro q => rw [← h1]; exact atMost_ask (S := C.AdvSig) (p := p') (.ro q)
  | sign m =>
    have h0 : AtMost (S := C.AdvSig) p' (C.pickRho det) 0 := by
      unfold pickRho; split
      · trivial
      · exact atMost_bits _ _
    have := h0.bind (m := if p (.sign m) then 1 else 0) fun rho =>
      (h2 m rho ▸ atMost_ask (S := C.AdvSig) (p := p') (.sign m rho)).map
        (fun σ => σ.map Signature.toBits)
    rw [Nat.zero_add] at this; exact this

theorem adapt_bounded (det : Bool) {A : C.WForger} {q qs} (hA : C.WBounded A q qs) :
    C.Bounded (C.adapt det A) q qs := fun pk =>
  ⟨fun t => (AtMost.lift (S := C.WSig) (S' := C.AdvSig)
      (atMost_adaptQuery det (fun _ => rfl) (fun _ _ => rfl)) ((hA pk).1 t)).map _,
   (AtMost.lift (S := C.WSig) (S' := C.AdvSig)
      (atMost_adaptQuery det (fun _ => rfl) (fun _ _ => rfl)) (hA pk).2).map _⟩

end Ctx
end Faest
