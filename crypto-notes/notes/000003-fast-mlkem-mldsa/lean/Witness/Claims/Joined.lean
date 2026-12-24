import Witness.Claims.Kem
import Proof.Twin.KemSame
import Proof.Twin.DsaSame
import Witness.Claims.Dsa
import Witness.Claims.Sha3
import Proof.Join.Framed
import TCB.Public
import TCB.Frames
/-! # `Joined` refuses idle and missing functions; the objects under the claims exist, and empty ones prove nothing -/
namespace PQ
open NistP.Edge

variable {B : Build} {api : String → Meaning → Prop} {P : Program} {X : Outside} {Λ : Leak} {f t : String} {μ : Meaning}

theorem Build.Joined.served (h : B.Joined api) : ∃ X Λ, Served api B.text X Λ ∧
    ∀ f, f ≠ "memcmp" → (∀ p ∈ B.asm, p.labels.lookup f = none) → ∀ a m, X f a m = none := by
  classical
  obtain ⟨-, E, κ, ⟨_, runs⟩, -, -, -, calm⟩ := h
  refine ⟨fun f a m => if e : ∃ r, E f a m r then some e.choose else none, fun f a m => [.word (κ f a m)], fun f μ a g l m args ins p q r s t => ?_,
    fun f n no a m => dite_eq_right fun e => ?_⟩
  · obtain ⟨_, c⟩ := calm _ (fun _ _ _ e => ⟨_, e.choose_spec, dite_eq_left e⟩) f μ a g l
    obtain ⟨v, m', l, ev, -, r⟩ := c m args ins p q r s t
    exact ⟨v, m', l, ev, trivial, r⟩
  · obtain ⟨-, p, hp, _, e, -⟩ := runs f a m n e
    cases (no p hp).symm.trans e

/-- A build fails if one function of `api` is idle, or is defined neither in C nor in assembly. -/
theorem Demanding.joined (d : Demanding api) (a : api f μ)
    (h : (∃ F, B.text.funcs.lookup f = some F ∧ Idle F) ∨ B.text.funcs.lookup f = none ∧ ∀ p ∈ B.asm, p.labels.lookup f = none) :
    ¬B.Joined api := fun k => by
  obtain ⟨X, Λ, s, n⟩ := k.served
  obtain ⟨⟨r, -⟩, act⟩ := d f μ a
  rcases h with ⟨F, h, i⟩ | h
  · exact (act _ X Λ s).busy h i
  · exact (act _ X Λ s).defined h.1 (n f (fun e => r (by simp [e, Top.reserved])) h.2)

namespace Objects

/-- Any function of the three interfaces. -/
theorem idle_joined {K K' Is} (ok : Sha3.Proper Is) {F} (e : B.text.funcs.lookup f = some F) (i : Idle F) :
    (Kem.api K t f μ → ¬B.Joined (Kem.api K t)) ∧ (Dsa.api K' t f μ → ¬B.Joined (Dsa.api K' t)) ∧ (Sha3.api Is t f μ → ¬B.Joined (Sha3.api Is t)) :=
  ⟨fun a => (Kem.Claims.demanding K t).joined a (.inl ⟨F, e, i⟩), fun a => (Dsa.Claims.demanding K' t).joined a (.inl ⟨F, e, i⟩),
    fun a => (Sha3.demanding ok t).joined a (.inl ⟨F, e, i⟩)⟩

theorem empty_joined {K K' Is} (ok : Sha3.Proper Is) (a64) : let B : Build := ⟨a64, [], ⟨[], []⟩⟩
    ¬B.Joined (Kem.api K t) ∧ ¬B.Joined (Dsa.api K' t) ∧ ¬B.Joined (Sha3.api Is t) :=
  ⟨(Kem.Claims.demanding K t).joined (Kem.Claims.keygen_mem K t) (.inr ⟨rfl, nofun⟩),
    (Dsa.Claims.demanding K' t).joined (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, nofun⟩), (Sha3.demanding ok t).joined (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, nofun⟩)⟩

/-- The claims in the form of `Challenge.lean` fail for programs whose functions are idle or missing. -/
theorem unclaimed {a64 asm} (h : ∀ f, (∃ F, P.funcs.lookup f = some F ∧ Idle F) ∨ P.funcs.lookup f = none ∧ ∀ p ∈ asm, p.labels.lookup f = none) :
    (¬∃ K, Build.Holds ⟨a64, asm, P⟩ fun _ : Perm => MlKem.api K t) ∧ (¬∃ K, Build.Holds ⟨a64, asm, P⟩ fun _ : Perm => MlDsa.api K t) ∧
    (¬∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨a64, asm, P⟩ fun _ : Perm => Sha3.api Is t) ∧
    (¬∃ K, Port.Proved P fun _ : Perm => MlKem.api K t) ∧ (¬∃ K, Port.Proved P fun _ : Perm => MlDsa.api K t) ∧
    ¬∃ Is, Sha3.Proper Is ∧ Port.Proved P fun _ : Perm => Sha3.api Is t :=
  ⟨fun ⟨K, k⟩ => (Kem.Claims.demanding _ t).joined (Kem.Claims.keygen_mem _ t) (h _) (k.matches (Twin.Kem.lowered K t)).2,
    fun k => let ⟨K, k⟩ := Twin.Dsa.holds_back k; (Dsa.Claims.demanding K t).joined (.inl ⟨rfl, rfl⟩) (h _) k.2,
    fun ⟨_, ok, k⟩ => (Sha3.demanding ok t).joined (.inl ⟨rfl, rfl⟩) (h _) k.2,
    fun ⟨K, k⟩ => (Kem.Claims.demanding _ t).port (Kem.Claims.keygen_mem _ t) ((h _).imp_right (·.1)) (k.matches (Twin.Kem.lowered K t)),
    fun k => let ⟨K, k⟩ := Twin.Dsa.proved_back k; (Dsa.Claims.demanding K t).port (.inl ⟨rfl, rfl⟩) ((h _).imp_right (·.1)) k,
    fun ⟨_, ok, k⟩ => (Sha3.demanding ok t).port (.inl ⟨rfl, rfl⟩) ((h _).imp_right (·.1)) k⟩

/-! ## The relations are not empty -/

theorem kem_keys {K} (h : Served (Kem.api K t) P X Λ) : ∀ Q ∈ Kem.Claims.sets, (∃ ek o, K.Ek Q ek o) ∧ ∃ dk o, K.Dk Q dk o := fun Q hQ => by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ [("512", Spec.Kem.p512), ("768", Spec.Kem.p768), ("1024", Spec.Kem.p1024)], s.2 = Q := List.mem_map.1 hQ
  have of (e) (he : e ∈ Kem.functions s.2 K) := h _ _ ⟨s, hs, e, he, rfl, rfl⟩ _ (like_refl _)
  obtain ⟨_, _, -, a, -⟩ := Kem.Claims.made_ek (of (_, _) (.tail _ (.tail _ (.tail _ (.head _))))) ((Kem.Claims.inputs _ hQ).2.1 [] (.head _)).1
    (Kem.Claims.ek_ends hQ (.head _)) (Kem.Claims.ek_valid hQ (.head _))
  have v := Kem.Claims.dk_valid s.2 (z := List.replicate 32 0) rfl
  obtain ⟨_, _, -, b, -⟩ := Kem.Claims.made_dk (of (_, _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (of_decide_eq_true (Bool.and_eq_true_iff.1 v).1) (Kem.Claims.dk_ends hQ (Kem.Claims.length_H _) rfl) v
  exact ⟨⟨_, _, a⟩, _, _, b⟩

theorem dsa_keys {K} (h : Served (Dsa.api K t) P X Λ) {Q} (v : Math.Dsa.Valid Q) : (∃ sk o, K.Signer Q sk o) ∧ ∃ pk o, K.Verifier Q pk o := by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ [("44", Spec.Dsa.mldsa44), ("65", Spec.Dsa.mldsa65), ("87", Spec.Dsa.mldsa87)], s.2 = Q := by
    rcases v with rfl | rfl | rfl
    exacts [⟨_, .head _, rfl⟩, ⟨_, .tail _ (.head _), rfl⟩, ⟨_, .tail _ (.tail _ (.head _)), rfl⟩]
  have valid (e) (he : e ∈ Dsa.functions s.2 K) := Dsa.Claims.valid h (.inr ⟨s, hs, e, he, rfl, rfl⟩)
  obtain ⟨_, _, _, _, -, -, -, -, -, _, a⟩ := valid ("sign_prepared_mu", Dsa.signPreparedMu s.2 K) (by simp [Dsa.functions])
  obtain ⟨_, _, _, _, -, -, -, -, -, _, b⟩ := valid ("verify_prepared_mu", Dsa.verifyPreparedMu s.2 K) (by simp [Dsa.functions])
  exact ⟨⟨_, _, a⟩, _, _, b⟩

theorem no_objects : ¬Sha3.Proper fun _ _ _ _ => False := fun h => h.1 _ Sha3.first

/-- Every call is counted with its frame and the needs of external functions. -/
theorem depths {outside d} (h : Frames.Fits P outside d) : (∀ e ∈ P.funcs, 16 ≤ d e.1) ∧ ∀ f, outside f ≤ d f :=
  ⟨fun e he => let ⟨_, _, k⟩ := h.2 e he; by omega, h.1⟩

/-! ## The types are inhabited -/

instance : Nonempty MlKem.Keys := ⟨⟨fun _ => [], fun _ => [], fun {_} _ _ _ => True, fun {_} _ _ _ => True, fun _ => nofun⟩⟩

instance : Nonempty MlDsa.Keys :=
  ⟨⟨fun P => .replicate (MlDsa.signerCount P) (32, 32), fun P => .replicate (MlDsa.verifierCount P) (32, 32),
    fun P k _ => k.length = MlDsa.skBytes P, fun P k _ => k.length = MlDsa.pkBytes P,
    fun _ => ⟨List.length_replicate, List.length_replicate⟩, fun _ _ _ => ⟨id, id⟩,
    fun _ s h => (List.mem_append.1 h).elim (fun h => by rw [List.eq_of_mem_replicate h]) fun h => by rw [List.eq_of_mem_replicate h]⟩⟩

instance : Nonempty Api.Below := ⟨⟨⟨[], []⟩, fun _ _ _ => none, fun _ _ _ => [], 0, id⟩⟩
instance : Nonempty Api.Arch := ⟨Api.x86 ⟨[], []⟩⟩

theorem some_object : ∃ Is, Sha3.Proper Is := ⟨_, Sha3.forgetting_proper⟩

/-- On both architectures, a routine can be called with a pointer and a word. -/
theorem some_call (a64 : Bool) : ∃ ρ : Frame, ∃ s, ρ.Calls a64 ⟨[], [], []⟩ #[⟨#[.byte 1, .unset], true, 64, none, 0⟩] 0 [.ptr ⟨0, 0, 2, 0⟩, .int 5] s :=
  Join.framed (B := ⟨a64, [⟨[], [], []⟩], ⟨[], []⟩⟩) rfl _ (.head _) _ _ _ (by cases a64 <;> decide) (by decide) (by simp)

end Objects
end PQ
