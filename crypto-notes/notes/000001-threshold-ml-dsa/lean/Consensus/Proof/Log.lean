import Consensus.Proof.Run
import Consensus.Proof.Bytes
/-! Facts about logs: earlier states are suffixes, and a signature that passes under an honest key was cast. -/
namespace Consensus
open Common

section
variable {log early : Log}

theorem did_iff {c : Call} : Did log c ↔ ∃ r t, (c, r) :: t <:+ log := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 h
    exact ⟨r, t, List.suffix_append _ _⟩
  · rintro ⟨r, t, h⟩
    exact ⟨r, h.subset (by simp)⟩

theorem Did.mono (h : early <:+ log) {c : Call} (d : Did early c) : Did log c := by
  obtain ⟨r, hr⟩ := d; exact ⟨r, h.subset hr⟩

theorem keys_prefix (h : early <:+ log) : keys early <+: keys log := by
  obtain ⟨l, rfl⟩ := h
  simp only [keys, List.filterMap_append, List.reverse_append]
  exact List.prefix_append _ _

theorem keys_get (h : early <:+ log) {i : ℕ} {pk : Bytes} (hk : (keys early)[i]? = some pk) :
    (keys log)[i]? = some pk := by
  obtain ⟨l, e⟩ := keys_prefix h
  rw [← e, List.getElem?_append_left (by
    by_contra hh; push Not at hh; rw [List.getElem?_eq_none hh] at hk; cases hk)]
  exact hk

theorem Holds.mono (h : early <:+ log) {T : Term} {j i : ℕ} (hh : Holds early T j i) : Holds log T j i := by
  obtain ⟨m, h1, h2⟩ := hh; exact ⟨m, h1, keys_get h h2⟩

theorem sound_suffix {G : Setting} (hS : Sound G log) (h : early <:+ log) : Sound G early :=
  fun c r t ht => hS c r t (ht.trans h)

end

variable {G : Setting} {L : Log}

theorem mem_hashed {c : Call} {r : Option Bytes} (hc : (c, r) ∈ L) {x : Bytes × Bytes} (hx : x ∈ c.inputs) :
    x ∈ hashed L :=
  List.mem_flatMap.2 ⟨(c, r), hc, hx⟩

/-- The seats of a term that fits have fewer than 2^32 places. -/
theorem Term.lt_of_get {S : Suite} {T : Term} (hT : T.Fits S) {j : ℕ} {m : Member} (h : T.seats[j]? = some m) :
    j < 2 ^ 32 := by
  have := (List.getElem?_eq_some_iff.1 h).1
  have := hT.2.2.2.1
  unfold Term.size at *
  omega

/-- Two terms that fit and whose inputs were hashed, with one domain, are one term. -/
theorem Term.eq_of_domain (hA : Apart G L) {T T' : Term} (hT : T.Fits (S G)) (hT' : T'.Fits (S G))
    (h1 : hd T.turn ∈ hashed L) (h2 : cd T.seats ∈ hashed L) (h1' : hd T'.turn ∈ hashed L)
    (h2' : cd T'.seats ∈ hashed L) (e : T.domain (S G) = T'.domain (S G)) : T = T' := by
  have et : T.turn = T'.turn := Header.input_inj (congrArg Prod.snd (hA _ h1 _ h1' e))
  have en : T.seats.digest (S G) = T'.seats.digest (S G) := by rw [← hT.2.1, ← hT'.2.1, et]
  have es : T.seats = T'.seats := Committee.input_inj hT.2.2.2.2.2 hT'.2.2.2.2.2 hT.2.2.2.1 hT'.2.2.2.1
    (congrArg Prod.snd (hA _ h2 _ h2' en))
  cases T; cases T'; simp_all


theorem suffix_of_cons {a : Call × Option Bytes} {t L : Log} (h : a :: t <:+ L) : t <:+ L :=
  (List.suffix_cons a t).trans h

/-- A signature that an honest party checked under an honest key that had not leaked was cast by that key, as a vote
of that member in that term on that subject. -/
theorem cast_of_shown (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) {c : Call} {r : Option Bytes} {t : Log}
    (hc : (c, r) :: t <:+ L) {T : Term} (hT : T.Fits (S G)) (h1 : hd T.turn ∈ c.inputs) (h2 : cd T.seats ∈ c.inputs)
    {j : ℕ} {s : Subject} {sig : Bytes}
    (hsh : KeyCall.shown ((T.seats[j]?.map (·.key)).getD []) (message (S G) T j s) sig ∈ c.shows G)
    (hsig : Signs (S G) T j s sig) {i : ℕ} (hi : Holds L T j i) (hni : ¬ Did t (.corrupt i)) :
    ∃ g, Did t (.vote i T j s g) := by
  obtain ⟨m, hm, hv⟩ := hsig
  obtain ⟨m', hm', hk⟩ := hi
  rw [hm] at hm'; cases hm'
  have hcL : (c, r) ∈ L := hc.subset (by simp)
  have htL : t <:+ L := suffix_of_cons hc
  rcases hC c r t hc _ _ _ (by simpa [hm] using hsh) hv i hk hni with ⟨T', j', s', g, he, hd⟩ | hd
  · obtain ⟨r', t', hv'⟩ := did_iff.1 hd
    have hal := hS _ _ _ (hv'.trans htL)
    obtain ⟨-, hT', ⟨m'', hm'', -⟩, -⟩ := hal
    obtain ⟨hdom, rfl, rfl⟩ := message_inj (S G) (Term.lt_of_get hT hm) (Term.lt_of_get hT' hm'') he
    have hvL : (Call.vote i T' j s g, r') ∈ L := (hv'.trans htL).subset (by simp)
    have := Term.eq_of_domain hA hT hT' (mem_hashed hcL h1) (mem_hashed hcL h2)
      (mem_hashed hvL (by simp [Call.inputs])) (mem_hashed hvL (by simp [Call.inputs])) hdom
    subst this
    exact ⟨g, hd⟩
  · obtain ⟨r', t', hv'⟩ := did_iff.1 hd
    have hal := hS _ _ _ (hv'.trans htL)
    exact absurd (message_shaped (S G) T j s) hal.2

end Consensus
