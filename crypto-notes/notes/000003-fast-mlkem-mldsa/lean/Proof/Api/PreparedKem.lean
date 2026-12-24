import Proof.Api.Prepared
import Proof.Kem.Ready
import Proof.Twin.KemSame
import Spec.Sequences
/-! # Prepared keys of ML-KEM stand for the encoded keys -/
namespace PQ.Api
open NistP.Edge PQ.Top PQ.MlKem

attribute [local irreducible] ekValid dkValid KeyGen Encaps Decaps MlKem.Ends

variable {P : Params} {K : Keys} {f : String}

def encapsMatches : Matches ⟨f, encaps P, 2, 0⟩ (encapsPrepared P K) (ekRoom P) (K.ek P) :=
  ⟨[.output (ctSize P), .output 32], [.input 32], _, rfl, rfl, rfl, rfl, by simp [isFree, Param.output],
    fun ⟨_, _, _, _, _⟩ _ h => by cases h; rfl, rfl, by simp [ekRoom]⟩

def decapsMatches : Matches ⟨f, decaps P, 2, 1⟩ (decapsPrepared P K) (dkRoom P) (K.dk P) :=
  ⟨[.output 32, .input (ctSize P) 1 true], [], _, rfl, rfl, rfl, rfl, by simp [isFree, Param.output, Param.input],
    fun ⟨_, _, _, _, _⟩ _ h => by cases h; rfl, rfl, by simp [dkRoom]⟩

theorem kem_prepared {A : Arch} (ht : ∀ cpu, Selects A cpu) (h : ∀ K, Exposes A (MlKem.api K)) :
    ∀ B cpu, cpu < 2 ^ 32 → ∀ K, Offers A B cpu (MlKem.api K) → MlKem.Prepared A B cpu := by
  intro B cpu hc K hO s hs
  have hE := h K
  have ht := ht cpu
  have has {e} (he : e ∈ functions s.2 K) : MlKem.api K (A.target cpu) ("fastpq_mlkem" ++ s.1 ++ "_" ++ e.1 ++ "_" ++ A.target cpu) e.2 :=
    ⟨s, hs, e, he, rfl, rfl⟩
  have enc := has (e := ("encaps_prepared", encapsPrepared s.2 K)) (by simp [functions])
  have dec := has (e := ("decaps_prepared", decapsPrepared s.2 K)) (by simp [functions])
  have pdk := has (e := ("prepare_dk", prepareDk s.2 K)) (by simp [functions])
  have decaps_tagged {dk c parts} (ok : dkValid s.2 dk = true) (k : K.Dk s.2 dk parts) (lc : c.length = dkRoom s.2) (tag : Tagged A cpu c)
      (ins : Inside _ (K.dk s.2)) (car : Carries c (K.dk s.2) parts) : StandsFor A B c dk ⟨_, decaps s.2, 2, 1⟩ :=
    stands_tagged hE hO hc ht decapsMatches dec lc tag ins car fun
      | [ct], _, _ => ⟨⟨dk, by simpa using k⟩, fun
        | [key], _, po => ⟨ok, little_word (by decide), by simpa using po dk (by simpa using k)⟩, nofun⟩
  refine ⟨prepares hE hO hc (has (e := ("prepare_ek", prepareEk s.2 K)) (by simp [functions])) rfl rfl (by simp [ekRoom]) (by simp [ekSize])
      (fun _ => id) (fun _ _ po f => f po.1) (fun ek bad => ?_) fun ek c parts r _ _ po lc tag ins car => ?_,
    prepares hE hO hc pdk rfl rfl (by simp [dkRoom]) (by simp [dkSize])
      (fun _ => id) (fun _ _ po f => f po.1) (fun dk bad => ?_) fun dk c parts r _ _ po lc tag ins car => ?_,
    generates hE hO hc (has (e := ("keygen_prepared", keygenPrepared s.2 K)) (by simp [functions])) rfl (by simp [dkRoom]) (by decide)
      (fun _ => id) nofun fun m ξ ek parts r ld len _ _ _ ⟨dk, pair, k⟩ => ?_⟩
  · refine List.forall_mem_singleton.2 (stands_cleared hE hc encapsMatches enc fun _ _ _ => .inl ?_)
    refine bad.elim id fun ⟨o, po⟩ => ?_
    have := po.2.1
    simp [little_word] at this
  · have k : K.Ek s.2 ek parts := by simpa using po.2.2
    exact List.forall_mem_singleton.2 (stands_tagged hE hO hc ht encapsMatches enc lc tag ins car fun
      | [m], _, _ => ⟨⟨ek, by simpa using k⟩, fun
        | [ct, key], _, po' => ⟨po.1, little_word (by decide), by simpa using po' ek (by simpa using k)⟩, nofun⟩)
  · refine List.forall_mem_singleton.2 (stands_cleared hE hc decapsMatches dec fun | [_], _, _ => .inl ?_)
    refine bad.elim id fun ⟨o, po⟩ => ?_
    have := po.2.1
    simp [little_word] at this
  · exact List.forall_mem_singleton.2 (decaps_tagged po.1 (by simpa using po.2.2) lc tag ins car)
  · have hl := Twin.Kem.halves len
    obtain ⟨M, ex, e⟩ := (Twin.Kem.keyGen (P := s.2) (ek := ek) (dk := dk) hl.1 hl.2).2 pair
    have mk := Kem.made_key (P := Twin.Kem.params s.2) M (ξ.take 32) (ξ.drop 32) hl.2
    rw [← e] at mk
    obtain ⟨e1, -, ok, e2⟩ := mk
    have ok : dkValid s.2 dk = true := (Twin.Kem.dk_iff _).1 ok
    have ld' := Twin.Kem.length_dk pair
    have ins := inside_of (x := dk) (hO _ _ pdk _ (like_refl (by simp [prepareDk, MlKem.sig, fills, isFree, Param.input, dkSize]))) rfl ld
      ld' ((Twin.Kem.ends (Twin.Kem.length_seedOf (Twin.Kem.length_ekOf ld'))).1 ⟨M, by rw [← e2, ← e1] at ex; exact ex⟩) fun f => f ok
    exact ⟨ins, dk, pair, fun c lc tag car => List.forall_mem_singleton.2 (decaps_tagged ok (List.append_nil parts ▸ k) lc tag ins car)⟩

end PQ.Api
