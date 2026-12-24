import Selection.Proof.Ratio.Main
import Selection.Proof.Mqom.Log
/-! The suppositions of the lemma on hidden calls hold for correlated trees. -/
namespace Selection.Mqom
open Faest Faest.Enum
open Ratio (mass_eq)
open Faest.Prog hiding pure bind
variable {P : Params}

abbrev Blocks (P : Params) := Vector K P.tau
abbrev Seen (P : Params) := Session P × Blocks P × Blocks P

def triple (ch : Option (scheme P).Ch) (p : Prog (O P) (scheme P).Presig) : Prog (O P) (scheme P).Triple := do
  let p ← p
  pure (p.1, p.2.1, (scheme P).phi ch p.2.2)

abbrev transcripts (P : Params) : Transcripts (scheme P) 128 128 where
  Coins := Indices P × K × Blocks P
  Seen := Seen P
  Further := Blocks P
  coins ch := do
    let i ← indices ch
    let salt ← block
    pure (i, salt, ← vec block P.tau)
  real pk w ch r := triple ch (preFrom pk w r.2.1 r.2.2)
  seen ch := do
    let i ← indices ch
    let salt ← block
    let z ← vec (vec block P.ell) P.tau
    let c ← vec blockPair P.tau
    let θw ← vec block P.tau
    pure (⟨salt, i, z, c⟩, θw, ← vec block P.tau)
  further _ := vec block P.tau
  hybrid pk w ch v := triple ch (preWith pk w v.1.salt v.1.i v.1.z v.1.c v.2.1 v.2.2)
  hidden _ w v β := hiddenCalls w[0] v.1 v.2.1 v.2.2 β
  roots _ w v _ := (v.1.i, v.1.salt, roots w[0] v.1)

def pick (ch : Option (scheme P).Ch) (j : Indices P) : Indices P := ch.elim j (·.2)

theorem ex_indices {S : Sig} (F : (q : S.Q) → S.R q) (ch : Option (scheme P).Ch) (g) :
    ex F (indices ch) g = avg fun j => g (pick ch j) := by
  cases ch
  · exact ex_vec (ex_bits _) _ _
  · exact (avg_const (α := Indices P) _).symm

/-- Salt, opened nodes, commitments and streams. -/
abbrev Draw (P : Params) := K × Paths P × Vector (K × K) P.tau × Blocks P × Blocks P

def seenOf (i : Indices P) (d : Draw P) : Seen P := (⟨d.1, i, d.2.1, d.2.2.1⟩, d.2.2.2)

theorem expect_seen (ch g) : ((transcripts P).seen ch).expect g =
    avg fun j => avg fun d : Draw P => g (seenOf (pick ch j) d) := by
  rw [expect_eq_ex]
  simp only [ex_bind, ex_indices, ex_block, ex_vec (ex_vec ex_block _),
    ex_vec (ex_blockPair _), ex_vec ex_block, ex_pure, avg_prod (α := K), avg_prod (α := Paths P),
    avg_prod (α := Vector (K × K) P.tau), avg_prod (α := Blocks P), seenOf]

theorem expect_coins (ch g) : ((transcripts P).coins ch).expect g =
    avg fun j => avg fun d : K × Blocks P => g (pick ch j, d) := by
  rw [expect_eq_ex]
  simp only [ex_bind, ex_indices, ex_block, ex_vec ex_block, ex_pure, avg_prod (α := K)]

theorem expect_further (v g) : ((transcripts P).further v).expect g = avg (α := Blocks P) g := by
  rw [expect_eq_ex]; exact ex_vec ex_block _ _

theorem det_triple {ch} {p : Prog (O P) (scheme P).Presig} (h : Deterministic p) : Deterministic (triple ch p) :=
  det_bind h fun _ => trivial

theorem holds_of (H : Hashes P) {E : Cipher 128 128} {l} (h : E.Holds l) : Holds ((cipherIn H).fns E) l :=
  fun t ht => congrArg GF.mk (h t ht)

theorem keyPair_of_mass {f : Fns P} {pk w} (hm : 0 < mass (withFns f gen) (pk, w)) : KeyPair f pk w :=
  Classical.byContradiction fun hn => by
    have : mass (withFns f gen) (pk, w) = 0 := by
      refine (ex_gen f _).trans ((avg_congr fun w' => (avg_congr fun seed => ite_eq_right fun e => hn ?_).trans
        (avg_const 0)).trans (avg_const 0))
      cases e; exact keyPair_gen ..
    exact absurd (this ▸ hm) Rat.lt_irrefl

theorem idealLaw {f : Fns P} {pk w} (hk : KeyPair f pk w) (ch g) :
    ex f (sim pk ch) g = ex f (coinsOnly ((transcripts P).seen ch) >>= (transcripts P).hybrid pk w ch) g := by
  refine (uniformIsSimulated P f pk w ch hk g).symm.trans ?_
  show ex f _ g = ex f _ g
  rw [ex_bind (coinsOnly _), ex_coins, expect_seen]
  simp only [uniformTriple, triple, ex_bind, ex_indices, ex_block, ex_vec (ex_vec ex_block _),
    ex_vec (ex_blockPair _), ex_vec ex_block, avg_prod (α := K), avg_prod (α := Paths P),
    avg_prod (α := Vector (K × K) P.tau), avg_prod (α := Blocks P), seenOf]

theorem mass_seen (ch) (v : Seen P) : mass ((transcripts P).seen ch) v =
    avg (fun j => ind (pick ch j = v.1.i)) * (1 / card (Draw P)) := by
  obtain ⟨⟨salt, i, z, c⟩, θ⟩ := v
  rw [mass_eq, expect_seen, ← avg_mul_right]
  refine avg_congr fun j => ?_
  rw [← avg_ind_eq ((salt, z, c, θ) : Draw P), ← avg_mul_left]
  refine avg_congr fun d => (ind_congr ?_).trans (ind_and ..)
  simp only [seenOf, Prod.ext_iff, Session.mk.injEq]; grind

theorem mass_coins {α : Type} [Enum α] {ch} {p : Prog Sig.empty (Indices P × α)}
    (h : ∀ g, p.expect g = avg fun j => avg fun d => g (pick ch j, d)) (i r) :
    mass p (i, r) = avg (fun j => ind (pick ch j = i)) * (1 / card α) := by
  rw [mass_eq, h, ← avg_mul_right]
  refine avg_congr fun j => ?_
  rw [← avg_ind_eq r, ← avg_mul_left]
  exact avg_congr fun d => (ind_congr Prod.ext_iff).trans (ind_and ..)

theorem triple_congr {f : Fns P} {ch} {p q : Prog (O P) (scheme P).Presig} (hp : Deterministic p) (hq : Deterministic q)
    (h : ev f p = ev f q) (g) : ex f (triple ch p) g = ex f (triple ch q) g := by
  rw [ex_det (det_triple hp), ex_det (det_triple hq)]
  simp only [triple, ev_bind, h]

theorem seen_unique {f : Fns P} {δ} {v v' : Seen P} {β β'} (h : Holds f (hiddenCalls δ v.1 v.2.1 v.2.2 β))
    (h' : Holds f (hiddenCalls δ v'.1 v'.2.1 v'.2.2 β')) (hi : v.1.i = v'.1.i) (hs : v.1.salt = v'.1.salt)
    (hr : roots δ v.1 = roots δ v'.1) : v = v' ∧ β = β' := by
  obtain ⟨⟨salt, i, z, c⟩, θw, θv⟩ := v
  obtain ⟨⟨salt', i', z', c'⟩, θw', θv'⟩ := v'
  cases hi; cases hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hidden_unique h h' hr
  exact ⟨rfl, rfl⟩

theorem fit (H : Hashes P) : (transcripts P).Fit (cipherIn H) sim := by
  intro E pk w ch _ hm
  let f : Fns P := (cipherIn H).fns E
  refine ⟨fun g => ?_, idealLaw (keyPair_of_mass hm) ch, fun v β h g => ?_, fun v β v' β' h h' e => ?_, fun v β _ => ?_⟩
  · show ex f _ g = ex f _ g
    rw [ex_bind, ex_coins, expect_coins]
    simp only [Scheme.realTriple, pre, triple, ex_bind, ex_block, ex_vec ex_block, avg_const, avg_prod (α := K)]
  · exact triple_congr (det_preFrom ..) (det_preWith ..) (preFrom_hidden pk (holds_of H h.2.2)) g
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext_iff.2 (seen_unique (holds_of H h.2.2) (holds_of H h'.2.2) e.1 e.2.1 e.2.2)
  · have h3 : mass ((transcripts P).further v) β = 1 / card (Blocks P) := by
      rw [mass_eq, expect_further]; exact avg_ind_eq (α := Blocks P) β
    have h4 : ((transcripts P).hidden pk w v β).length = P.tau * (P.ell + 4) := by
      simp only [hiddenCalls, List.length_map, length_slots]
    have h5 : (1 / card (Draw P) : Rat) * (1 / card (Blocks P)) * 2 ^ (128 * (P.tau * (P.ell + 4))) =
        1 / card (K × Blocks P) := by
      simp only [card_prod, card_vector, card_gf]
      cases P <;> decide +kernel
    rw [mass_seen, h3, h4, mass_coins (expect_coins ch), ← h5]
    grind

end Selection.Mqom
