import Proof.Twin.Kem
import Proof.Twin.KemApi
import Proof.Twin.Transfer
import Spec.KemApi
/-! # The contracts of ML-KEM and those over the forms on lists follow from each other -/
namespace PQ.Twin.Kem
open Standards.Fips203 Spec

theorem toList_fit {n} {b : Bytes} (h : b.length = n) : (fit n b).toList = b :=
  List.ext_getElem (by simp [h]) fun i _ _ => by simp [fit, *]

theorem fit_toList {n} (v : Vector Byte n) : fit n v.toList = v := Vector.toList_inj.1 (toList_fit (by simp))

variable [Perm] {P : ParameterSet}

theorem seed_eq (d) : (Kem.seeds (params P) d).1 = MlKem.seed P d := by rw [Kem.seeds, G_eq, MlKem.seed]

theorem length_seed (d) : (MlKem.seed P d).length = 32 := by simp [MlKem.seed]

theorem ends {ρ : Bytes} (h : ρ.length = 32) : PQ.Kem.Ends (params P) ρ ↔ MlKem.Ends P ρ := by
  have e (i j : Nat) (a) := SampleNTT_iff (fit 34 (ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i])) a
  simp only [toList_fit (show (ρ ++ [_, _]).length = 34 by simp [h]), Option.map_eq_some_iff] at e
  refine ⟨fun ⟨A, x⟩ i hi j hj => let ⟨_, k, _⟩ := (e ..).1 (x i hi j hj); Option.isSome_iff_exists.2 ⟨_, k⟩, fun x => ?_⟩
  refine ⟨fun i j => ((SampleNTT (fit 34 (ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]))).map (·.toList)).getD [], fun i hi j hj => (e ..).2 ?_⟩
  obtain ⟨a, k⟩ := Option.isSome_iff_exists.1 (x i hi j hj)
  exact ⟨a, k, by simp only [k, Option.map_some, Option.getD_some]⟩

theorem keyGen {d z ek dk : Bytes} (hd : d.length = 32) (hz : z.length = 32) : Kem.KeyGen (params P) d z ek dk ↔ MlKem.KeyGen P d z ek dk := by
  simpa only [MlKem.KeyGen, toList_fit hd, toList_fit hz] using KeyGen_iff (fit 32 d) (fit 32 z) ek dk

theorem encaps {ek m K c : Bytes} (he : ek.length = MlKem.ekSize P) (hm : m.length = 32) : Kem.Encaps (params P) ek m K c ↔ MlKem.Encaps P ek m K c := by
  simpa only [MlKem.Encaps, toList_fit (n := 384 * k + 32) he, toList_fit hm] using Encaps_iff (fit _ ek) (fit 32 m) K c

theorem decaps {dk c K : Bytes} (hd : dk.length = MlKem.dkSize P) (hc : c.length = MlKem.ctSize P) : Kem.Decaps (params P) dk c K ↔ MlKem.Decaps P dk c K := by
  simpa only [MlKem.Decaps, toList_fit (n := 768 * k + 96) hd, toList_fit (n := 32 * (du * k + dv)) hc] using Decaps_iff (fit _ dk) (fit _ c) K

theorem length_dk {d z ek dk : Bytes} (h : MlKem.KeyGen P d z ek dk) : dk.length = MlKem.dkSize P := by
  obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 h
  cases e; simp [MlKem.dkSize]

omit [Perm] in
theorem length_seedOf {ek : Bytes} (h : ek.length = MlKem.ekSize P) : (MlKem.seedOf P ek).length = 32 := by
  simp [MlKem.seedOf, MlKem.slice, h, MlKem.ekSize]

omit [Perm] in
theorem length_ekOf {dk : Bytes} (h : dk.length = MlKem.dkSize P) : (MlKem.ekOf P dk).length = MlKem.ekSize P := by
  simp [MlKem.ekOf, MlKem.slice, h, MlKem.ekSize, MlKem.dkSize]; omega

omit [Perm] in
theorem sizes {g g' : Sig} (h : Like g g') (fixed : g.params.all (!isFree ·) = true) : g'.inSizes = g.inSizes := by
  have : g'.params = g.params := List.ext_getElem h.2.1 fun i h1 h2 => by
    have := h.2.2 (g.params[i], g'.params[i]) (List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zip_eq_some, h1, h2]⟩)
    rwa [if_neg (by simpa using List.all_eq_true.1 fixed _ (List.getElem_mem h2))] at this
  rw [Sig.inSizes, this]; rfl

/-- `a` implies `b` if `up`, and `b` implies `a` otherwise. -/
def To {α} (up : Bool) (r : α → α → Prop) (a b : α) : Prop := if up then r a b else r b a

/-- The layouts are the same, and the relations of one side are those of the other on keys of the right length. -/
structure Keyed (up : Bool) (P : ParameterSet) (K : PQ.Kem.Keys) (K' : MlKem.Keys) : Prop where
  ek : K.ek (params P) = K'.ek P
  dk : K.dk (params P) = K'.dk P
  Ek : ∀ x s, To up (fun a b => b ↔ a ∧ x.length = MlKem.ekSize P) (K.Ek (params P) x s) (K'.Ek P x s)
  Dk : ∀ x s, To up (fun a b => b ↔ a ∧ x.length = MlKem.dkSize P) (K.Dk (params P) x s) (K'.Dk P x s)

theorem To.equiv {up} {μ ν : Meaning} (h : μ.Equiv ν) : To up Meaning.Covers μ ν := by
  cases up
  · exact h.symm.covers
  · exact h.covers

theorem seed_ends (d) : PQ.Kem.Ends (params P) (Kem.seeds (params P) d).1 ↔ MlKem.Ends P (MlKem.seed P d) := by
  rw [seed_eq]; exact ends (length_seed _)

theorem ek_iff (x) : Kem.ekValid (params P) x = true ↔ MlKem.ekValid P x = true := by rw [ekValid_eq]; rfl
theorem dk_iff (x) : Kem.dkValid (params P) x = true ↔ MlKem.dkValid P x = true := by rw [dkValid_eq]; rfl

omit [Perm] in
theorem two {i : List Bytes} {a b} (h : i.map (·.length) = [a, b]) : i[0]!.length = a ∧ i[1]!.length = b := by
  match i, h with | [_, _], h => simpa using h

omit [Perm] in
theorem one {i : List Bytes} {a} (h : i.map (·.length) = [a]) : i[0]!.length = a := by
  match i, h with | [_], h => simpa using h

omit [Perm] in
theorem halves {x : Bytes} (h : x.length = 64) : (x.take 32).length = 32 ∧ (x.drop 32).length = 32 := by simp [h]

theorem keygen_same : (PQ.Kem.keygen (params P)).Equiv (MlKem.keygen P) := ⟨rfl, rfl, fun g l i s => by
  have n := halves (one (s.trans (sizes l rfl)))
  exact ⟨seed_ends _, fun _ => ⟨congrArg ([·]) (seed_eq _), .rfl, fun _ _ => keyGen n.1 n.2⟩⟩⟩

theorem encaps_same : (PQ.Kem.encaps (params P)).Equiv (MlKem.encaps P) := ⟨rfl, rfl, fun g l i s => by
  have n := two (s.trans (sizes l (by simp [PQ.Kem.encaps, PQ.Kem.sig, isFree, Param.output, Param.input, PQ.Kem.ekSize])))
  exact ⟨ends (length_seedOf n.1), fun _ => ⟨rfl, not_congr (ek_iff _), fun _ _ => and_congr (ek_iff _) (and_congr_right' (encaps n.1 n.2))⟩⟩⟩

theorem decaps_same : (PQ.Kem.decaps (params P)).Equiv (MlKem.decaps P) := ⟨rfl, rfl, fun g l i s => by
  have n := two (s.trans (sizes l (by simp [PQ.Kem.decaps, PQ.Kem.sig, isFree, Param.output, Param.input, PQ.Kem.dkSize])))
  exact ⟨ends (length_seedOf (length_ekOf n.2)), fun _ => ⟨rfl, not_congr (dk_iff _),
    fun _ _ => and_congr (dk_iff _) (and_congr_right' (decaps n.2 n.1))⟩⟩⟩

variable {up K K'} (h : Keyed up P K K')
include h

theorem prepareEk_to : To up Meaning.Covers (PQ.Kem.prepareEk (params P) K) (MlKem.prepareEk P K') := by
  have sig : (MlKem.prepareEk P K').sig = (PQ.Kem.prepareEk (params P) K).sig := by simp only [PQ.Kem.prepareEk, h.ek]; rfl
  have len {g} {i : List Bytes} (l : Like (MlKem.prepareEk P K').sig g) (s : i.map (·.length) = g.inSizes) : i[0]!.length = MlKem.ekSize P :=
    one (s.trans (sizes l (by simp [MlKem.prepareEk, MlKem.sig, isFree, MlKem.fills, Param.input, MlKem.ekSize])))
  have v := @ekValid_eq _ P
  cases up
  · exact ⟨sig.symm, rfl, fun g l i s p => have n := len l s; ⟨(ends (length_seedOf n)).1 p, rfl, fun f q => f ((v _).symm.trans q),
      fun o _ q => ⟨(v _).trans q.1, q.2.1, (h.Ek ..).2 ⟨q.2.2, n⟩⟩⟩⟩
  · exact ⟨sig, rfl, fun g l i s p => have n := len (sig ▸ l) s; ⟨(ends (length_seedOf n)).2 p, rfl, fun f q => f ((v _).trans q),
      fun o _ q => ⟨(v _).symm.trans q.1, q.2.1, (h.Ek ..).2 ⟨q.2.2, n⟩⟩⟩⟩

theorem prepareDk_to : To up Meaning.Covers (PQ.Kem.prepareDk (params P) K) (MlKem.prepareDk P K') := by
  have sig : (MlKem.prepareDk P K').sig = (PQ.Kem.prepareDk (params P) K).sig := by simp only [PQ.Kem.prepareDk, h.dk]; rfl
  have len {g} {i : List Bytes} (l : Like (MlKem.prepareDk P K').sig g) (s : i.map (·.length) = g.inSizes) : i[0]!.length = MlKem.dkSize P :=
    one (s.trans (sizes l (by simp [MlKem.prepareDk, MlKem.sig, isFree, MlKem.fills, Param.input, MlKem.dkSize])))
  have v := @dkValid_eq _ P
  cases up
  · exact ⟨sig.symm, rfl, fun g l i s p => have n := len l s; ⟨(ends (length_seedOf (length_ekOf n))).1 p, rfl, fun f q => f ((v _).symm.trans q),
      fun o _ q => ⟨(v _).trans q.1, q.2.1, (h.Dk ..).2 ⟨q.2.2, n⟩⟩⟩⟩
  · exact ⟨sig, rfl, fun g l i s p => have n := len (sig ▸ l) s; ⟨(ends (length_seedOf (length_ekOf n))).2 p, rfl, fun f q => f ((v _).trans q),
      fun o _ q => ⟨(v _).symm.trans q.1, q.2.1, (h.Dk ..).2 ⟨q.2.2, n⟩⟩⟩⟩

theorem keygenPrepared_to : To up Meaning.Covers (PQ.Kem.keygenPrepared (params P) K) (MlKem.keygenPrepared P K') := by
  have sig : (MlKem.keygenPrepared P K').sig = (PQ.Kem.keygenPrepared (params P) K).sig := by simp only [PQ.Kem.keygenPrepared, h.dk]; rfl
  have len {g} {i : List Bytes} (l : Like (MlKem.keygenPrepared P K').sig g) (s : i.map (·.length) = g.inSizes) :=
    halves (x := i[0]!) (one (s.trans (sizes l (by simp [MlKem.keygenPrepared, MlKem.sig, isFree, MlKem.fills, Param.input, Param.output]))))
  have e := @seed_ends _ P
  cases up
  · exact ⟨sig.symm, rfl, fun g l i s p => have n := len l s; ⟨(e _).1 p, congrArg ([·]) (seed_eq _).symm, id,
      fun o _ ⟨dk, q, r⟩ => ⟨dk, (keyGen n.1 n.2).2 q, (h.Dk ..).2 ⟨r, length_dk q⟩⟩⟩⟩
  · exact ⟨sig, rfl, fun g l i s p => have n := len (sig ▸ l) s; ⟨(e _).2 p, congrArg ([·]) (seed_eq _), id,
      fun o _ ⟨dk, q, r⟩ => have q := (keyGen n.1 n.2).1 q; ⟨dk, q, (h.Dk ..).2 ⟨r, length_dk q⟩⟩⟩⟩

theorem encapsPrepared_to : To up Meaning.Covers (PQ.Kem.encapsPrepared (params P) K) (MlKem.encapsPrepared P K') := by
  have sig : (MlKem.encapsPrepared P K').sig = (PQ.Kem.encapsPrepared (params P) K).sig := by simp only [PQ.Kem.encapsPrepared, h.ek]; rfl
  have len {g} {i : List Bytes} (l : Like (MlKem.encapsPrepared P K').sig g) (s : i.map (·.length) = g.inSizes) : i.getLast!.length = 32 := by
    rw [sizes l (by simp [MlKem.encapsPrepared, MlKem.sig, isFree, MlKem.reads, Param.input, Param.output, MlKem.ekRoom])] at s
    obtain ⟨x, y, rfl, -, ly⟩ := List.map_eq_append_iff.1 (show i.map (·.length) = (K'.ek P).map (fun s => s.2 - s.1) ++ [32] by
      simpa [MlKem.encapsPrepared, MlKem.sig, Sig.inSizes, MlKem.reads, Param.output, Param.input] using s)
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 (show y.length = 1 by simpa using congrArg List.length ly)
    simpa using ly
  cases up
  · exact ⟨sig.symm, rfl, fun g l i s ⟨x, p⟩ => ⟨⟨x, ((h.Ek ..).1 p).1⟩, rfl, id,
      fun o _ q x p => have p := (h.Ek ..).1 p; (encaps p.2 (len l s)).2 (q x p.1)⟩⟩
  · exact ⟨sig, rfl, fun g l i s ⟨x, p⟩ => ⟨⟨x, ((h.Ek ..).1 p).1⟩, rfl, id,
      fun o _ q x p => have p := (h.Ek ..).1 p; (encaps p.2 (len (sig ▸ l) s)).1 (q x p.1)⟩⟩

theorem decapsPrepared_to : To up Meaning.Covers (PQ.Kem.decapsPrepared (params P) K) (MlKem.decapsPrepared P K') := by
  have sig : (MlKem.decapsPrepared P K').sig = (PQ.Kem.decapsPrepared (params P) K).sig := by simp only [PQ.Kem.decapsPrepared, h.dk]; rfl
  have len {g} {i : List Bytes} (l : Like (MlKem.decapsPrepared P K').sig g) (s : i.map (·.length) = g.inSizes) : i[0]!.length = MlKem.ctSize P := by
    rw [sizes l (by simp [MlKem.decapsPrepared, MlKem.sig, isFree, MlKem.reads, Param.input, Param.output, MlKem.dkRoom])] at s
    obtain ⟨c, x, rfl, lc, -⟩ := List.map_eq_cons_iff.1 (show i.map (·.length) = MlKem.ctSize P :: (K'.dk P).map (fun s => s.2 - s.1) by
      simpa [MlKem.decapsPrepared, MlKem.sig, Sig.inSizes, MlKem.reads, Param.output, Param.input] using s)
    exact lc
  cases up
  · exact ⟨sig.symm, rfl, fun g l i s ⟨x, p⟩ => ⟨⟨x, ((h.Dk ..).1 p).1⟩, rfl, id,
      fun o _ q x p => have p := (h.Dk ..).1 p; (decaps p.2 (len l s)).2 (q x p.1)⟩⟩
  · exact ⟨sig, rfl, fun g l i s ⟨x, p⟩ => ⟨⟨x, ((h.Dk ..).1 p).1⟩, rfl, id,
      fun o _ q x p => have p := (h.Dk ..).1 p; (decaps p.2 (len (sig ▸ l) s)).1 (q x p.1)⟩⟩

theorem functions_to (n : Fin 8) : ((PQ.Kem.functions (params P) K).get n).1 = ((MlKem.functions P K').get n).1 ∧
    To up Meaning.Covers ((PQ.Kem.functions (params P) K).get n).2 ((MlKem.functions P K').get n).2 :=
  match n with
  | 0 => ⟨rfl, .equiv keygen_same⟩ | 1 => ⟨rfl, .equiv encaps_same⟩ | 2 => ⟨rfl, .equiv decaps_same⟩ | 3 => ⟨rfl, prepareEk_to h⟩
  | 4 => ⟨rfl, prepareDk_to h⟩ | 5 => ⟨rfl, keygenPrepared_to h⟩ | 6 => ⟨rfl, encapsPrepared_to h⟩ | 7 => ⟨rfl, decapsPrepared_to h⟩

omit h [Perm]

def raise (K : PQ.Kem.Keys) : MlKem.Keys :=
  ⟨fun P => K.ek (params P), fun P => K.dk (params P), fun P x s => K.Ek (params P) x s ∧ x.length = MlKem.ekSize P,
    fun P x s => K.Dk (params P) x s ∧ x.length = MlKem.dkSize P, fun P => K.free (params P)⟩

@[instance_reducible] def set (P : Kem.Params) : ParameterSet := if P.k = 2 then ML_KEM_512 else if P.k = 3 then ML_KEM_768 else ML_KEM_1024

def lower (K : MlKem.Keys) : PQ.Kem.Keys :=
  ⟨fun P => K.ek (set P), fun P => K.dk (set P), fun P x s => K.Ek (set P) x s ∧ x.length = PQ.Kem.ekSize P,
    fun P x s => K.Dk (set P) x s ∧ x.length = PQ.Kem.dkSize P, fun P => K.free (set P)⟩

/-- What meets the contracts on lists meets the contracts. -/
theorem raised (K t) : Matches (fun _ : Perm => PQ.Kem.api K t) fun _ : Perm => MlKem.api (raise K) t := by
  rintro π _ _ ⟨s, hs, e, he, rfl, rfl⟩
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem he
  obtain ⟨a, b⟩ := functions_to (up := true) (P := s.2) (K := K) (K' := raise K) ⟨rfl, rfl, fun _ _ => .rfl, fun _ _ => .rfl⟩ ⟨n, lt⟩
  refine ⟨_, ⟨(s.1, params s.2), ?_, _, List.getElem_mem _, congrArg ("fastpq_mlkem" ++ s.1 ++ "_" ++ · ++ "_" ++ t) a.symm, rfl⟩, b⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- What meets the contracts meets those on lists, so that the controls on these bear on the claims. -/
theorem lowered (K t) : Matches (fun _ : Perm => MlKem.api K t) fun _ : Perm => PQ.Kem.api (lower K) t := by
  rintro π _ _ ⟨s, hs, e, he, rfl, rfl⟩
  obtain ⟨P, hP, e, k⟩ : ∃ P, (s.1, P) ∈ [("512", ML_KEM_512), ("768", ML_KEM_768), ("1024", ML_KEM_1024)] ∧ s.2 = params P ∧ set (params P) = P := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · exact ⟨_, .inl rfl, rfl, rfl⟩
    · exact ⟨_, .inr (.inl rfl), rfl, rfl⟩
    · exact ⟨_, .inr (.inr rfl), rfl, rfl⟩
  rw [e] at he
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem he
  obtain ⟨a, b⟩ := functions_to (up := false) (P := P) (K := lower K) (K' := K)
    ⟨congrArg K.ek k, congrArg K.dk k, fun _ _ => by simp only [To, lower, k]; rfl, fun _ _ => by simp only [To, lower, k]; rfl⟩ ⟨n, lt⟩
  exact ⟨_, ⟨_, hP, _, List.getElem_mem _, congrArg ("fastpq_mlkem" ++ s.1 ++ "_" ++ · ++ "_" ++ t) a, rfl⟩, b⟩

end PQ.Twin.Kem
