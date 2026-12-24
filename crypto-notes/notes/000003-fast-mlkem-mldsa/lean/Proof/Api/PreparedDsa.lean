import Proof.Api.Prepared
import Spec.Sequences
/-! # Prepared keys of ML-DSA stand for the encoded keys -/
namespace PQ.Api
open NistP.Edge PQ.Top PQ.MlDsa Standards.Fips204

variable {P : ParameterSet} {K : Keys} {f : String}

def signMatches : Matches ⟨f, signC P, 1, 0⟩ (signPrepared P K) (signerBytes P) (K.signer P) :=
  ⟨[.output (sigBytes P)], _, _, rfl, rfl, rfl, rfl, by simp [isFree, Param.output],
    fun ⟨_, _, _, _, _⟩ _ h => by cases h; rfl, rfl, by simp only [signerBytes]; omega⟩

def signMuMatches : Matches ⟨f, signMuC P, 1, 0⟩ (signPreparedMu P K) (signerBytes P) (K.signer P) :=
  ⟨[.output (sigBytes P)], _, _, rfl, rfl, rfl, rfl, by simp [isFree, Param.output],
    fun ⟨_, _, _, _, _⟩ _ h => by cases h; rfl, rfl, by simp only [signerBytes]; omega⟩

def verifyMatches : Matches ⟨f, verifyMessage P, 0, 0⟩ (verifyPrepared P K) (verifierBytes P) (K.verifier P) :=
  ⟨[], _, _, rfl, rfl, rfl, rfl, nofun, fun ⟨_, _, _, _, _⟩ _ h => by cases h; rfl, rfl, by simp only [verifierBytes]; omega⟩

def verifyMuMatches : Matches ⟨f, verifyMuC P, 0, 0⟩ (verifyPreparedMu P K) (verifierBytes P) (K.verifier P) :=
  ⟨[], _, _, rfl, rfl, rfl, rfl, nofun, fun ⟨_, _, _, _, _⟩ _ h => by cases h; rfl, rfl, by simp only [verifierBytes]; omega⟩

theorem after {a b : List Bytes} {n : Nat} (h : a.length = n) (t : Nat) : (a ++ b)[n + t]! = b[t]! := by
  subst h; simp [List.getElem?_append_right]

theorem after_zero {a b : List Bytes} {n : Nat} (h : a.length = n) : (a ++ b)[n]! = b[0]! := after h 0

/-- Reads the inputs after the parts of a key as those after the encoded key. -/
macro "shift_inputs " len:term ", " h:term : tactic => `(tactic|
  simpa only [Lengths, signC, signMuC, verifyMessage, verifyMuC, signPrepared, signPreparedMu, verifyPrepared, verifyPreparedMu, fn, ite_true,
    List.take_zero, List.drop_zero, List.nil_append, List.append_nil, List.insertIdx_zero, List.getElem!_cons_zero, List.getElem!_cons_succ,
    Nat.add_assoc, Nat.reduceAdd, after $len, after_zero $len] using $h)

theorem dsa_prepared {A : Arch} (ht : ∀ cpu, Selects A cpu) (h : ∀ K, Exposes A (MlDsa.api K)) :
    ∀ B cpu, cpu < 2 ^ 32 → ∀ K, Offers A B cpu (MlDsa.api K) → MlDsa.Prepared A B cpu := by
  intro B cpu hc K hO s hs
  have hE := h K
  have ht := ht cpu
  have has {e} (he : e ∈ functions s.2 K) : MlDsa.api K (A.target cpu) ("fastpq_mldsa" ++ s.1 ++ "_" ++ e.1 ++ "_" ++ A.target cpu) e.2 :=
    .inr ⟨s, hs, e, he, rfl, rfl⟩
  have sg := has (e := ("sign_prepared", signPrepared s.2 K)) (by simp [functions])
  have sm := has (e := ("sign_prepared_mu", signPreparedMu s.2 K)) (by simp [functions])
  have vf := has (e := ("verify_prepared", verifyPrepared s.2 K)) (by simp [functions])
  have vm := has (e := ("verify_prepared_mu", verifyPreparedMu s.2 K)) (by simp [functions])
  have psk := has (e := ("prepare_sk", prepareSk s.2 K)) (by simp [functions])
  have zero : Spec.Keccak.little (word 0) = 0 := little_word (by decide)
  have signs {sk c parts} {r : List Bytes} (k : K.Signs s.2 sk (parts ++ r)) (lc : c.length = signerBytes s.2) (tag : Tagged A cpu c)
      (ins : Inside (signerBytes s.2) (K.signer s.2)) (car : Carries c (K.signer s.2) parts) :
      StandsFor A B c sk ⟨"fastpq_mldsa" ++ s.1 ++ "_" ++ "sign_prepared", signC s.2, 1, 0⟩ ∧
        StandsFor A B c sk ⟨"fastpq_mldsa" ++ s.1 ++ "_" ++ "sign_prepared_mu", signMuC s.2, 1, 0⟩ := by
    have len := car.length.trans (K.count s.2).1
    have k (x) : K.Signs s.2 sk (parts ++ x) := by simpa only [Keys.Signs, List.take_left' len] using k
    refine ⟨stands_tagged hE hO hc ht signMatches sg lc tag ins car fun x _ pre => ?_,
      stands_tagged hE hO hc ht signMuMatches sm lc tag ins car fun x _ _ => ?_⟩
    · refine ⟨⟨⟨sk, k x⟩, ?_⟩, fun o _ po => ?_, fun f => ?_⟩
      · shift_inputs len, pre
      · shift_inputs len, po sk (k x)
      · shift_inputs len, f sk (k x)
    · refine ⟨⟨sk, k x⟩, fun o _ po => ?_, fun f => ?_⟩
      · shift_inputs len, po sk (k x)
      · shift_inputs len, f sk (k x)
  refine ⟨prepares hE hO hc psk rfl rfl (by simp only [signerBytes]; omega) (by simp only [skBytes]; omega)
      (fun _ => id) (fun _ _ _ => id) (fun sk bad => ?_) fun sk c parts r _ _ po lc tag ins car => ?_,
    prepares hE hO hc (has (e := ("prepare_pk", preparePk s.2 K)) (by simp [functions])) rfl rfl (by simp only [verifierBytes]; omega)
      (by simp only [pkBytes]; omega) (fun _ => id) (fun _ _ _ => id) (fun pk bad => ?_) fun pk c parts r _ _ po lc tag ins car => ?_,
    generates hE hO hc (has (e := ("keygen_prepared", keygenPrepared s.2 K)) (by simp [functions])) rfl (by simp only [signerBytes]; omega)
      (by decide) (fun _ => id) (fun ξ _ bad => ?_) fun m ξ pk parts r ld _ _ _ _ po => ?_⟩
  · obtain ⟨o, po⟩ := bad.resolve_left id
    have no : ∀ μ rnd, MlDsa.Refuses s.2 sk μ rnd := fun _ _ => by
      simp [prepareSk, zero] at po
      exact po.imp_right Or.inl
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨stands_cleared hE hc signMatches sg fun _ _ _ => .inl (.inr (no ..)), stands_cleared hE hc signMuMatches sm fun _ _ _ => .inl (no ..)⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    simp [prepareSk, little_word, *] at po
    rcases po with ⟨-, -, k⟩ | ⟨e, -⟩
    · exact signs k lc tag ins car
    · omega
  · obtain ⟨o, po⟩ := bad.resolve_left id
    have no (v σ) : Returns s.2 v pk σ 0 := by
      simp [preparePk, zero] at po
      exact .inr ⟨rfl, .inr (.inl po)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨stands_cleared hE hc verifyMatches vf fun _ _ _ => .inr ⟨rfl, by simp [verifyMessage, zero, no]⟩,
      stands_cleared hE hc verifyMuMatches vm fun _ _ _ => .inr ⟨rfl, by simp [verifyMuC, zero, no]⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    simp [preparePk, little_word, *] at po
    have len := car.length.trans (K.count s.2).2
    have k (x) : K.Verifies s.2 pk (parts ++ x) := by
      simpa only [Keys.Verifies, List.take_left' len] using (po.resolve_right (by omega)).2
    refine ⟨stands_tagged hE hO hc ht verifyMatches vf lc tag ins car fun x _ pre => ?_,
      stands_tagged hE hO hc ht verifyMuMatches vm lc tag ins car fun x _ _ => ?_⟩
    · refine ⟨⟨⟨pk, k x⟩, ?_⟩, fun o _ po => ?_, nofun⟩
      · shift_inputs len, pre
      · shift_inputs len, po pk (k x)
    · refine ⟨⟨pk, k x⟩, fun o _ po => ?_, nofun⟩
      shift_inputs len, po pk (k x)
  · refine bad.elim id fun ⟨o, po⟩ => ?_
    simpa [keygenPrepared, zero] using po
  · have ins := inside_of (x := .replicate (skBytes s.2) 0)
      (hO _ _ psk _ (like_refl (by simp [prepareSk, fn, MlDsa.made, isFree, Param.input, skBytes]))) rfl ld (by simp) trivial id
    have : (pk :: parts ++ [word r]).getLast! = word r := by generalize pk :: parts = a; simp
    simp only [keygenPrepared, fn, ite_true, this, little_word ‹_›] at po
    obtain ⟨-, sk, pair, k⟩ | ⟨e, -⟩ := po
    case inr => omega
    refine ⟨ins, sk, pair, fun c lc tag car => ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact signs k lc tag ins car

end PQ.Api
