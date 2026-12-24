import Refine.Pingo.Proof.Plays.Tapes
import Refine.Pingo.Proof.Plays.Score
import Refine.Pingo.Proof.Plays.Chunks
/-! # Calls of the oracles and the streams that they read -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ}

theorem readsOracle : ReadsOracle := fun _ W z => by
  constructor
  · rcases z with y | ⟨l, h, v⟩ | ⟨h, x⟩ | u | ((_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> rintro _ ⟨⟩ <;> rfl
  · intro f f' h
    have r := read_same h
    rcases z with y | ⟨l, h, v⟩ | ⟨h, x⟩ | u | (_ | _ | ⟨_, _, _, _, k⟩ | _ | _ | _) <;> simp only [World.span, World.reading, drawF] at r ⊢
    · exact Prod.ext (by rw [r 0 64 le_rfl (by omega)]) (funext fun i => by have := i.2; dsimp only at this ⊢; rw [r _ 32 (by omega) (by omega)])
    · rw [r 0 64 le_rfl (by omega), r 64 32 (by omega) (by omega)]
    · rw [r 0 32 le_rfl le_rfl]
    · exact Prod.ext (by rw [r 0 64 le_rfl (by omega)]) (funext fun i => by have := i.2; dsimp only at this ⊢; rw [r _ 32 (by omega) (by omega)])
    · rw [r 0 64 le_rfl le_rfl]
    · exact funext fun c => by have := c.2; rw [r _ 5 (by omega) (by omega)]
    · rw [r 0 48 le_rfl le_rfl]
    · exact congrArg Seeds.vector (funext fun x => by have := x.2; rw [r _ 10 (by omega) (by omega)])

theorem Fwd.same {β : Type} {p : P β} {a a' x} (h : Fwd p a x) (h' : Fwd p a' x) : a = a' := by
  have := (h []).symm.trans (h' [])
  exact congrArg Prod.fst (Except.ok.inj (Option.some.inj this))
theorem order_inj {x y : Entry → ℤ} (h : order x = order y) : x = y := funext fun e => by rw [← order_get x, h, order_get]
theorem order_fits {x : Entry → ℤ} (h : ∀ e, Relation.Fits 128 (x e)) : ∀ v ∈ order x, Relation.Fits 128 v := fun v hv => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hv; exact h _
theorem chunks_inj {n m : ℕ} {f g : Fin m → Fin n → Fin 256} (h : (ofFn fun p => ofFn (f p)).flatten = (ofFn fun p => ofFn (g p)).flatten) : f = g :=
  funext fun i => List.ofFn_injective (by rw [← chunk_fn f, h, chunk_fn])
theorem named_length (d : Dig) (b : Serial) (i : Party Γ) : (World.named d b i).length = 68 := by rw [World.named, input_length, List.length_ofFn]; rfl
theorem serial_inj {a b : Serial} (h : two a.val = two b.val) : a = b := Fin.ext (Once.two_inj a.2 b.2 h)
theorem cells_inj {x y : Cells} (hx : ∀ k, W.L.size ≤ k → x k = 0) (hy : ∀ k, W.L.size ≤ k → y k = 0)
    (h : putBits (.replicate (W.L.size * 1536) 10) (W.putCells x) = putBits (.replicate (W.L.size * 1536) 10) (W.putCells y)) : x = y := by
  have e : W.putCells x = W.putCells y := Option.some.inj (by rw [← Bk.cells_read x, h, Bk.cells_read])
  funext k
  by_cases c : k < W.L.size
  · exact funext fun i => ZMod.val_injective _ (congrFun (List.ofFn_injective ((Bk.cells_slice x k c).symm.trans ((congrArg (fun l => (l.drop (1536 * k.val)).take 1536) e).trans (Bk.cells_slice y k c)))) i)
  · rw [hx k (not_lt.1 c), hy k (not_lt.1 c)]
theorem coins_inj {x y : Coins} (hx : ∀ b k, ¬ (b < W.L.blocks ∧ k < W.L.size) → x b k = 0) (hy : ∀ b k, ¬ (b < W.L.blocks ∧ k < W.L.size) → y b k = 0)
    (h : (W.putCoins x).flatMap two = (W.putCoins y).flatMap two) : x = y := by
  have small (z : Coins) : ∀ n ∈ W.putCoins z, n < 2 ^ 16 := fun n hn => by
    obtain ⟨_, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hn
    exact (score_lt _).trans (by norm_num)
  have e := Once.flat_inj two 2 (by norm_num) two_length _ (fun _ _ => Once.two_inj) (small x) (small y) h
  have at' (z : Coins) (b k : Serial) (hb : b < W.L.blocks) (hk : k < W.L.size) : (W.putCoins z)[b.val * W.L.size.val + k.val]! = (z b k).val := by
    rw [World.putCoins, flat_bang _ _ (by simp) _ _ _ hb hk, getElem!_pos _ _ (by simpa using hk)]; simp
  funext b k
  by_cases c : b < W.L.blocks ∧ k < W.L.size
  · exact ZMod.val_injective _ (by rw [← at' x b k c.1 c.2, e, at' y b k c.1 c.2])
  · rw [hx b k c, hy b k c]
variable (A : W.Agree)
include A
theorem proof_inj {π π' : MProof} (h : W.Shaped π) (h' : W.Shaped π') (e : World.putProof (Γ := Γ) π = World.putProof (Γ := Γ) π') : π = π' := by
  have := (fwd_proof A h).same (e ▸ fwd_proof A h')
  simp only [Prod.mk.injEq, List.ofFn_injective.eq_iff, (List.map_injective_iff.2 List.ofFn_injective).eq_iff] at this
  obtain ⟨e1, e2, e3, e4⟩ := this
  have e3 := order_inj e3
  have p : π.pairs = π'.pairs := by rw [← (listed_facts π.pairs π.last).2.1, e4, (listed_facts ..).2.1]
  have l : π.last = π'.last := by rw [← (listed_facts π.pairs π.last).2.2, e4, (listed_facts ..).2.2]
  obtain ⟨_, _, _, _, _, _⟩ := π
  obtain ⟨_, _, _, _, _, _⟩ := π'
  simp only [MProof.mk.injEq]
  exact ⟨e1, e2, funext fun x => congrFun e3 (.inl x), funext fun x => congrFun e3 (.inr x), p, l⟩
theorem roots_inj {p : Place Γ} {m m' : MRoots Γ} (h : m.Shaped W.L p) (h' : m'.Shaped W.L p) (e : W.putRoots m = W.putRoots m') : m = m' := by
  have := (fwd_roots A h).same (e ▸ fwd_roots A h')
  simp only [World.readRoots, Prod.mk.injEq, List.map_inj_left, List.mem_range] at this
  have both {α : Type} {a a' : Option α} (s : a.isSome ↔ a'.isSome) (q : ∀ x x', a = some x → a' = some x' → x = x') : a = a' := by
    rcases a with _ | x <;> rcases a' with _ | x' <;> simp_all
  obtain ⟨κ, ρ⟩ := m
  obtain ⟨κ', ρ'⟩ := m'
  simp only [MRoots.mk.injEq]
  refine ⟨funext fun n => both ((h.1 n).1.trans (h'.1 n).1.symm) fun x x' q q' => ?_, funext fun b => both ((h.2 b).trans (h'.2 b).symm) fun x x' q q' => ?_⟩
  · have u := ((h.1 n).1.1 (Option.isSome_iff_exists.2 ⟨x, q⟩)).1
    have t := this.1 n (lt_min u.2 u.1)
    have en : turnOf W.K.j (.ofNat _ n.val) = n := Fin.ext (turnOf_ofNat A _ u.1)
    simp only [World.kappaAt, en, q, q', Option.elim] at t
    exact List.ofFn_injective t
  · have t := this.2 b ((h.2 b).1 (Option.isSome_iff_exists.2 ⟨x, q⟩)).1
    simp only [Fin.ofNat_val_eq_self, q, q', Option.getD_some] at t
    exact List.ofFn_injective t
theorem party_inj {i i' : Party Γ} (h : two i.val = two i'.val) : i = i' := Fin.ext (Once.two_inj (party_small A i) (party_small A i') h)
theorem layout_inj {L L' : Layout Γ} (h : Pingo.request (ofFn fun p => (L.S p).val) L.blocks L.size =
    Pingo.request (ofFn fun p => (L'.S p).val) L'.blocks L'.size) : L = L' := by
  simp only [Pingo.request, List.append_assoc] at h
  obtain ⟨e1, h⟩ := List.append_inj h (by simp [List.length_flatMap, two_length, Function.comp_def])
  obtain ⟨e2, e3⟩ := List.append_inj h (by simp [two_length])
  have small (M : Layout Γ) : ∀ n ∈ ofFn fun p => (M.S p).val, n < 2 ^ 16 := fun n hn => by
    obtain ⟨p, rfl⟩ := (List.mem_ofFn' _ _).1 hn; exact party_small A _
  have e1 := List.ofFn_injective (Once.flat_inj two 2 (by norm_num) two_length _ (fun _ _ => Once.two_inj) (small L) (small L') e1)
  obtain ⟨_, _, _⟩ := L
  obtain ⟨_, _, _⟩ := L'
  simp only [Layout.mk.injEq]
  exact ⟨RelEmbedding.ext fun p => Fin.ext (congrFun e1 p), serial_inj e2, serial_inj e3⟩
omit A

theorem oraclesApart : OraclesApart := fun Γ W z z' h A hz hz' e1 e2 => by
  have e : W.hashed z = W.hashed z' := e1.trans e2.symm
  have putF_inj := oneToOne.2.2.2.1
  rcases z with ⟨⟨pid, b, i, ct, k, pick⟩, o, x, y⟩ | ⟨l, g, v⟩ | ⟨g, x⟩ | ⟨ct, k, pick, o, π⟩ |
    ((⟨L, list⟩ | ⟨pid, b, k, i, salt, v⟩ | ⟨pid, b, i, p, x, y⟩ | ⟨pid, m⟩ | ⟨lst, g, d, a⟩ | ⟨pid, b, i, sd⟩ | ⟨pid, b, x⟩ | ⟨tr, b, mu, cm, sum⟩) |
      _ | ⟨pid, b, i, sd, k⟩ | ⟨ct, p, i, g⟩ | ⟨vw, i, x⟩ | _) <;> (try cases e1) <;>
  rcases z' with ⟨⟨pid', b', i', ct', k', pick'⟩, o', x', y'⟩ | ⟨l', g', v'⟩ | ⟨g', x'⟩ | ⟨ct', k', pick', o', π'⟩ |
    ((⟨L', list'⟩ | ⟨pid', b', k', i', salt', v'⟩ | ⟨pid', b', i', p', x', y'⟩ | ⟨pid', m'⟩ | ⟨lst', g', d', a'⟩ | ⟨pid', b', i', sd'⟩ | ⟨pid', b', x'⟩ |
      ⟨tr', b', mu', cm', sum'⟩) | _ | ⟨pid', b', i', sd', k'⟩ | ⟨ct', p', i', g'⟩ | ⟨vw', i', x'⟩ | _) <;>
    simp only [World.hashed, Option.some.injEq, Prod.mk.injEq, String.reduceEq, false_and, true_and, and_true, List.cons.injEq, reduceCtorEq,
      and_false, List.ofFn_injective.eq_iff, putF_inj.eq_iff] at e
  · obtain ⟨q1, q2, q3⟩ := e
    have s := @oneToOne.2.2.2.2.1 (World.named pid b i, ofFn ct, k.val, ofFn pick) ⟨named_length .., List.length_ofFn, k.2⟩
      (World.named pid' b' i', ofFn ct', k'.val, ofFn pick') ⟨named_length .., List.length_ofFn, k'.2⟩ q1
    simp only [Prod.mk.injEq, List.ofFn_injective.eq_iff, Fin.val_inj] at s
    obtain ⟨s1, rfl, rfl, rfl⟩ := s
    obtain ⟨rfl, rfl, rfl⟩ := named_inj A s1
    obtain rfl : o = o' := ZMod.val_injective _ (Once.two_inj ((score_lt _).trans (by norm_num)) ((score_lt _).trans (by norm_num)) q2)
    have s := order_inj (oneToOne.2.2.1 (order_fits hz) (order_fits hz') q3)
    obtain rfl : x = x' := funext fun e => congrFun s (.inl e)
    obtain rfl : y = y' := funext fun e => congrFun s (.inr e)
    exact .inl rfl
  · have := congrArg Fin.val e.1; have : l' < 9 := hz'; simp at *; omega
  · have := congrArg Fin.val e.1; have : l < 9 := hz; simp at *; omega
  · obtain ⟨q, rfl, q1, q2⟩ := e
    have := congrArg Fin.val q; have a : l < 9 := hz; have c : l' < 9 := hz'
    obtain rfl : l = l' := by simp only [Fin.val_ofNat] at this; omega
    exact .inl (by rw [Prod.ext q1 q2])
  · exact .inl (by rw [e.1, e.2])
  · obtain ⟨rfl, q, s⟩ := e
    simp only [List.append_assoc] at q
    obtain ⟨q1, q⟩ := List.append_inj q (by simp [two_length])
    obtain ⟨q2, q3⟩ := List.append_inj q (by simp)
    obtain rfl := serial_inj q1
    obtain rfl := List.ofFn_injective q2
    obtain rfl : o = o' := funext fun a => ZMod.val_injective _ (congrFun (List.ofFn_injective ((fwd_scores o).same (q3 ▸ fwd_scores o'))) a)
    obtain rfl : π = π' := funext fun a => proof_inj A (hz a) (hz' a) (congrFun s a)
    exact .inl rfl
  · exact .inl (by rw [layout_inj A e.1, chunks_inj e.2])
  · obtain ⟨q1, q2, rfl, q3⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := named_inj A q1
    obtain rfl := serial_inj q2
    have fit {w : Leaf → ℤ} (h : ∀ e, Relation.Fits 128 (w e)) : ∀ a ∈ (order (Sum.elim w 0)).take 258, Relation.Fits 128 a :=
      fun a ha => order_fits (Sum.rec h fun _ => by simp [Relation.Fits]) a (List.mem_of_mem_take ha)
    have s := oneToOne.2.2.1 (fit hz) (fit hz') q3
    have at' (w : Leaf → ℤ) (e : Leaf) : ((order (Sum.elim w 0)).take 258)[e.index]! = w e := by
      have : e.index < 258 := by rcases e with t | _ <;> simp [Leaf.index]; omega
      rw [← show (order (Sum.elim w 0))[e.index]! = w e from order_get _ (.inl e), getElem!_pos _ _ (by simp [order_length]; omega),
        getElem!_pos _ _ (by simp [order_length]; omega), List.getElem_take]
    obtain rfl : v = v' := funext fun e => by rw [← at' v, s, at']
    exact .inl rfl
  · obtain ⟨q1, q2, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := named_inj A q1
    exact .inl (by rw [Once.le_inj (n := 4) hz hz' q2])
  · exact .inl (by rw [e.1, show m = m' from funext fun p => roots_inj A (hz p) (hz' p) (congrFun e.2 p)])
  · obtain ⟨rfl, rfl, q1, q2⟩ := e
    exact .inl (by rw [coins_inj hz hz' q1, List.ofFn_injective (Once.flat_inj putF 32 (by norm_num) putF_length (fun _ => True)
      (fun _ _ _ _ s => putF_inj s) (fun _ _ => trivial) (fun _ _ => trivial) q2)])
  · obtain ⟨rfl, rfl, rfl⟩ := named_inj A e.1; exact .inl (by rw [e.2])
  · exact .inr (.inl (by simp [World.span]))
  · exact .inl (by rw [e.1, serial_inj e.2.1, cells_inj hz hz' e.2.2])
  · exact .inl (by rw [e.1, serial_inj e.2.1, e.2.2.1, chunks_inj e.2.2.2.1, e.2.2.2.2])
  · exact .inr (.inr (by simp [World.span]))
  · obtain ⟨rfl, rfl, rfl⟩ := named_inj A e.1
    by_cases q : k = k'
    · exact .inl (by rw [e.2, q])
    · have : k.val ≠ k'.val := fun s => q (Fin.ext s)
      exact .inr (by simp only [Clear, World.span]; omega)
  · exact .inl (by rw [e.1, party_inj A e.2.1, party_inj A e.2.2.1, e.2.2.2])
  · exact .inl (by rw [e.1, party_inj A e.2.1, e.2.2])
end Pl
theorem apart : Apart := ⟨Pl.readsOracle, Pl.oraclesApart, Pl.readsTape, Pl.cellsApart⟩

end Refine.Pingo
