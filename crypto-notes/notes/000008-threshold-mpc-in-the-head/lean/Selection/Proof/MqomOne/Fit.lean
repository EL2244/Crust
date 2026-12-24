import Selection.Proof.MqomOne.Hidden
/-! The suppositions of the lemma on hidden calls hold for one tree. -/
namespace Selection.MqomOne
open Faest Faest.Enum Selection.Mqom
open Faest.Prog hiding pure bind
open Ratio (mass_eq)
variable {P : Mqom.Params}

def atIndex (ch : Option (scheme P).Ch) (i : Indices P) : Option (scheme P).Ch := ch.map fun c => (c.1, i)

def triple (ch : Option (scheme P).Ch) (i : Indices P) (p : Prog (O P) (scheme P).Presig) :
    Prog (O P) (scheme P).Triple := do
  let p ← p
  pure (p.1, p.2.1, (scheme P).phi (atIndex ch i) p.2.2)

def pair : Prog Sig.empty (K × K) := do pure (← block, ← block)
def index : Option (scheme P).Ch → Prog Sig.empty (Indices P)
  | some ch => pure ch.2
  | none => vec (bits P.ell) P.tau

abbrev transcripts (P : Mqom.Params) : Transcripts (scheme P) 128 128 where
  Coins := Indices P × K × K
  Seen := Seen P
  Further := Blocks P
  coins ch := do
    let i ← index ch
    pure (i, ← pair)
  real pk w ch r := triple ch r.1 (preFrom pk w r.2.1 r.2.2)
  seen ch := do
    let i ← index ch
    let salt ← block
    let z ← vec block (mask i).cover
    let c ← vec pair P.tau
    let θw ← vec pair P.tau
    pure ⟨i, salt, z, c, θw, ← vec block P.tau⟩
  further _ := vec block P.tau
  hybrid pk w ch v := triple ch v.1
    (preWith pk w v.2.1 v.1 v.2.2.1.toList (.replicate _ 0) v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2)
  hidden _ _ v β := calls v β
  roots _ _ v β := (v.1, v.2.1, root v β)

def pick (ch : Option (scheme P).Ch) (j : Indices P) : Indices P := ch.elim j (·.2)

theorem map_pick (ch : Option (scheme P).Ch) (j) : atIndex ch (pick ch j) = ch := by cases ch <;> rfl

theorem ex_index (ch : Option (scheme P).Ch) (g) : ex noFns (index ch) g = avg fun j => g (pick ch j) := by
  cases ch
  · exact ex_vec (ex_bits _) _ _
  · exact (avg_const (α := Indices P) _).symm
theorem ex_indices (f : Fns P) (ch : Option (scheme P).Ch) (g) : ex f (indices ch) g = avg fun j => g (pick ch j) := by
  cases ch
  · exact ex_vec (ex_bits _) _ _
  · exact (avg_const (α := Indices P) _).symm
theorem ex_pair (g) : ex noFns pair g = avg g := by simp only [pair, ex_bind, ex_block, ex_pure, avg_prod g]

theorem expect_seen (ch g) : ((transcripts P).seen ch).expect g =
    avg fun j => avg fun d : Draw (pick ch j) => g ⟨pick ch j, d⟩ := by
  rw [expect_eq_ex]
  simp only [ex_bind, ex_index, ex_block, ex_vec ex_pair, ex_vec ex_block, ex_pure, avg_prod (α := K),
    avg_prod (α := Vector K _), avg_prod (α := Vector (K × K) P.tau)]

theorem expect_coins (ch g) : ((transcripts P).coins ch).expect g =
    avg fun j => avg fun d : K × K => g (pick ch j, d) := by
  rw [expect_eq_ex]
  simp only [ex_bind, ex_index, ex_pair, ex_pure]

theorem expect_further (v g) : ((transcripts P).further v).expect g = avg (α := Blocks P) g := by
  rw [expect_eq_ex]; exact ex_vec ex_block _ _

theorem det_triple {ch i} {p : Prog (O P) (scheme P).Presig} (h : Deterministic p) : Deterministic (triple ch i p) :=
  det_bind h fun _ => trivial

theorem triple_congr (f : Fns P) {ch i p p' a b t t'} (h : ev f p = (a, b, t)) (h' : ev f p' = (a, b, t'))
    (e : (scheme P).phi (atIndex ch i) t = (scheme P).phi (atIndex ch i) t') :
    ev f (triple ch i p) = ev f (triple ch i p') := by
  simp only [triple, ev_bind, ev_pure, h, h', e]

theorem phi_none (i x) : (scheme P).phi (atIndex none i) x = [] := rfl

theorem phi_some (ch i) (t : Heap K (shape P)) : (scheme P).phi (atIndex (some ch) i) (table t) = (mask i).opened t := by
  rw [show atIndex (some ch) i = some (ch.1, i) from rfl, phi_table]

theorem phi_congr (ch i) {t t' : Heap K (shape P)} (h : (mask i).opened t = (mask i).opened t') :
    (scheme P).phi (atIndex ch i) (table t) = (scheme P).phi (atIndex ch i) (table t') := by
  cases ch
  · rw [phi_none, phi_none]
  · rw [phi_some, phi_some, h]

theorem triple_seeds (f : Fns P) (ch pk w salt i) (z : Vector K (mask i).cover) (β β' c θw θv) :
    ev f (triple ch i (preWith pk w salt i z.toList β c θw θv)) =
      ev f (triple ch i (preWith pk w salt i z.toList β' c θw θv)) :=
  have h (b) := opened_fill f salt i z.toList Vector.length_toList b
  triple_congr f (ev_preWith ..) (ev_preWith ..) (phi_congr ch i ((h β).trans (h β').symm))

theorem inv_pow_mul (a b : Nat) : (1 : Rat) / 2 ^ (a + b) * 2 ^ b = 1 / 2 ^ a := by
  have ha : (0 : Rat) < 2 ^ a := Rat.pow_pos (by decide)
  have hb : (0 : Rat) < 2 ^ b := Rat.pow_pos (by decide)
  have : (2 : Rat) ^ (a + b) = 2 ^ a * 2 ^ b := by exact_mod_cast congrArg (Nat.cast : Nat → Rat) (Nat.pow_add 2 a b)
  rw [this]; grind

theorem fit (H : Hashes P) : (transcripts P).Fit (cipherIn H) sim := by
  intro E pk w ch _ hm
  let f : Fns P := (cipherIn H).fns E
  have hk : KeyPair f pk w := Classical.byContradiction fun hn => by
    have : mass (withFns f gen) (pk, w) = 0 := by
      refine (ex_gen f _).trans ((avg_congr fun w' => (avg_congr fun seed => ite_eq_right fun e => hn ?_).trans
        (avg_const 0)).trans (avg_const 0))
      cases e; exact keyPair_gen ..
    exact absurd (this ▸ hm) Rat.lt_irrefl
  refine ⟨fun g => ?_, fun g => ?_, fun v β h g => ?_, fun v β v' β' h h' e => ?_, fun v β _ => ?_⟩
  · show ex f _ g = ex f _ g
    rw [ex_bind (coinsOnly _), ex_coins, expect_coins]
    simp only [Scheme.realTriple, pre, triple, ex_bind, ex_block, map_pick, avg_const, avg_prod (α := K)]
  · refine (uniformIsSimulated P f pk w ch hk g).symm.trans ?_
    show ex f _ g = ex f _ g
    rw [ex_bind (coinsOnly _), ex_coins, expect_seen]
    simp only [uniformTriple, ex_bind, ex_indices, ex_block, ex_vec (ex_blockPair _), ex_vec ex_block,
      avg_prod (α := K), avg_prod (α := Vector K _), avg_prod (α := Vector (K × K) P.tau),
      ex_det (det_triple (det_preWith ..)), ex_det (det_preWith ..), ex_pure]
    refine avg_congr fun j => avg_congr fun salt => avg_congr fun z => avg_congr fun c => avg_congr fun θw =>
      avg_congr fun θv => (avg_congr fun β => congrArg g ?_).trans (avg_const _)
    rw [triple_seeds f ch pk w salt _ z _ β]
    simp only [triple, ev_bind, ev_pure, map_pick]
  · show ex f (triple _ _ _) g = ex f (triple _ _ _) g
    rw [ex_det (det_triple (det_preFrom ..)), ex_det (det_triple (det_preWith ..)), triple_seeds f _ _ _ _ _ _ _ β]
    simp only [triple, ev_bind, preFrom_hidden (f := f) pk w (holds_of H h.2.2)]
  · obtain ⟨i, d⟩ := v
    obtain ⟨i', d'⟩ := v'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e1, e2⟩ := e
    obtain ⟨rfl, rfl⟩ := hidden_unique e1 (holds_of H h.2.2) (holds_of H h'.2.2) e2
    rfl
  · obtain ⟨i, d⟩ := v
    have h1 : mass ((transcripts P).seen ch) ⟨i, d⟩ = avg (fun j => ind (pick ch j = i)) * (1 / card (Draw i)) := by
      rw [mass_eq, expect_seen, ← avg_mul_right]
      refine avg_congr fun j => ?_
      generalize pick ch j = i'
      by_cases e : i' = i
      · subst e
        rw [ind_true rfl, Rat.one_mul, ← avg_ind_eq d]
        exact avg_congr fun d' => ind_congr (by simp)
      · rw [ind_false e, Rat.zero_mul]
        exact (avg_congr fun d' => ind_false fun h => e (congrArg Sigma.fst h)).trans avg_zero
    have h2 (r : K × K) : mass ((transcripts P).coins ch) (i, r) =
        avg (fun j => ind (pick ch j = i)) * (1 / card (K × K)) := by
      rw [mass_eq, expect_coins, ← avg_mul_right]
      refine avg_congr fun j => ?_
      rw [← avg_ind_eq r, ← avg_mul_left]
      exact avg_congr fun d => (ind_congr Prod.ext_iff).trans (ind_and ..)
    have h3 : mass ((transcripts P).further ⟨i, d⟩) β = 1 / card (Blocks P) := by
      rw [mass_eq, expect_further]; exact avg_ind_eq (α := Blocks P) β
    have h4 : ((transcripts P).hidden pk w ⟨i, d⟩ β).length + 1 ≤ (mask i).cover + P.tau * 6 := by
      have := length_inner (P := P) d.1 (mask i) d.2.1.toList 0
      have := length_positions i
      simp only [calls, slots, List.length_map, List.length_append, length_leafSlots]; omega
    generalize ((transcripts P).hidden pk w ⟨i, d⟩ β).length = m at h4
    have h5 : card (Draw i) * card (Blocks P) = 2 ^ (256 + 128 * ((mask i).cover + P.tau * 6 - 1)) := by
      simp only [card_prod, card_vector, card_gf, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1; omega
    have h6 : (1 / card (Draw i) : Rat) * (1 / card (Blocks P)) * 2 ^ (128 * m) ≤ 1 / card (K × K) := by
      have e : (1 / card (Draw i) : Rat) * (1 / card (Blocks P)) = 1 / (card (Draw i) * card (Blocks P) : Nat) := by
        simp only [Rat.div_def, Rat.one_mul, Rat.natCast_mul, Rat.inv_mul_rev, Rat.mul_comm]
      have e' : (card (K × K) : Rat) = 2 ^ 256 := by simp only [card_prod, card_gf]; decide +kernel
      rw [e, h5, e', ← inv_pow_mul 256 (128 * ((mask i).cover + P.tau * 6 - 1))]
      push_cast
      refine Rat.mul_le_mul_of_nonneg_left ?_ ?_
      · exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      · rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
    have := Rat.mul_le_mul_of_nonneg_left h6 (avg_nonneg fun j => ind_nonneg (pick ch j = i))
    rw [h1, h3, show (transcripts P).roots pk w ⟨i, d⟩ β = (i, d.1, root ⟨i, d⟩ β) from rfl, h2]
    grind

end Selection.MqomOne
