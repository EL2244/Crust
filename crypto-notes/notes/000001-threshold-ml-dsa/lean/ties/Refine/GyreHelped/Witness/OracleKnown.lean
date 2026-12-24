import Refine.GyreHelped.Proof.FinishParts
import Refine.GyreHelped.Proof.OracleChain
import Refine.GyreHelped.Proof.OracleFixed
import Refine.GyreHelped.Witness.Oracle
/-! # With keys that the forger knows, the step fails -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped MeasureTheory
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

attribute [-simp] List.ofFn_succ
/-- The run of `realRun`, but for hidden keys that are zero. -/
def knownRun (P : Setting) (p : key.Public) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11)
    (share : Fin P.N → Layer.KeyShare lock P.N) (pair : Pairs P.N (Fin 32 → Fin 256)) (B : Prog (Query P.N) Query.Reply (Bytes × Bytes))
    (φ : Verdict) (g : (z : Point) → z.V P.N) : W.Prog Prop :=
  let key := pairKey C pair 0
  match some? fun f : Fin P.N → sign.Signer => ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧
      y.me = j ∧ y.share = share j ∧ y.K = K j ∧ y.holder = key j ∧ sign.Signer.new k = ok (f j) with
  | none => pure True
  | some f => do
    let (out, st) ← B.serve (signers P g p C K key) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩
    pure (st.failed ∨ φ out fun m => ∃ r ∈ st.logs, ∀ j ∈ r.S, j ∉ C → r.msg j = some m)

/-- The first value of a reply of round 1. -/
def leadR (r : Except Abort Bytes) : Fq := ((r.toOption.bind (read fun v : Fin 308 → Fq => wire (ofFn v))).getD 0) 0
theorem lead_ok [Wide] (v : Fin 308 → Fq) : leadR (.ok (wire (ofFn v))) = v 0 := by
  simp only [leadR, Except.toOption, Option.bind_some, read_wire (show 308 < 2 ^ 32 by norm_num) v, Option.getD_some]
def noKey : Bytes := ofFn (0 : Fin 32 → Fin 256)
/-- It reads the pads of two messages under the key zero, asks the two holders for round 1 on one message each, takes the pads
off, and tests that the sum of the first values packs five digits. -/
def unmask : Prog (Query 2) Query.Reply (Bytes × Bytes) := do
  let d ← call (R := Query.Reply) (.hash (.dig (firstInp 0 [])))
  let h ← call (R := Query.Reply) (.hash (.head (padInp noKey (0 : Fin 2) 1 (ofFn d))))
  let d' ← call (R := Query.Reply) (.hash (.dig (firstInp 0 [0])))
  let h' ← call (R := Query.Reply) (.hash (.head (padInp noKey (1 : Fin 2) 0 (ofFn d'))))
  let _ ← call (R := Query.Reply) (.handoff 0 0 [0, 1] 0 0)
  let a ← call (R := Query.Reply) (.round1 0 [] (request1 (0, [])))
  let b ← call (R := Query.Reply) (.round1 1 [0] (request1 (0, [0])))
  pure (if (leadR a - h 0 + h' 0 + leadR b).val < 2 ^ 20 then [1] else [], [])
theorem unmask_calls : unmask.Calls Query.isHash 4 ∧ unmask.Calls Query.isRound 2 :=
  ⟨⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ =>
      ⟨le_refl 0, fun _ => ⟨le_refl 0, fun _ => ⟨le_refl 0, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩,
    ⟨Nat.zero_le 2, fun _ => ⟨Nat.zero_le 2, fun _ => ⟨Nat.zero_le 2, fun _ => ⟨Nat.zero_le 2, fun _ =>
      ⟨Nat.zero_le 2, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
def passed : Verdict := fun out _ => out.1 = [1]

theorem packed_small (d : Vec 6 Fq) (w : Vec 6 (ZMod 16)) : (Layer.packE (digits d w) 0).val < 2 ^ 20 := by
  let n (k : Fin (6 * 256)) : ℕ := (-(((d k).val : ZMod 16)) - w k).val
  have b (k) : n k < 16 := ZMod.val_lt _
  have e : Layer.packE (digits d w) 0 = ((n 0 + 16 * n 1 + 256 * n 2 + 4096 * n 3 + 65536 * n 4 : ℕ) : Fq) := by
    simp only [Layer.packE, Fin.sum_univ_five, digits]
    push_cast
    rw [one_mul]
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4
  rw [e, ZMod.val_natCast_of_lt (by unfold q; omega)]
  omega

theorem all_sample {α : Type} (l : PMF α) : All (· ∈ l.support) (sample l) := fun a h => by rwa [Env.law_sample] at h
theorem all_eq {α : Type} {p : Pg α} {a} (h : p = pure a) : All (· = a) p := h ▸ All.pure rfl

/-! ## Under known keys the test always passes -/
section Known
variable [Wide] {P : Setting} {g : (z : Point) → z.V P.N} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes}
  {p : gyre_helped.key.Public} {S : List (Fin P.N)}
/-- Holder `j` holds its share `x` of the attempt of name zero, under the keys `key`. -/
def Has (g : (z : Point) → z.V P.N) (key : Fin P.N → Fin P.N → Bytes) (S : List (Fin P.N)) (st : State P.N) (j : Fin P.N)
    (x : Share P.N) : Prop :=
  ∃ (y : HolderKey P) (d : Vec 6 Fq), y.me = j ∧ y.holder = key j ∧ IsSigner (.of g) (st.signer j) ⟨y, [], [(⟨0, S, d, x⟩, .held)], 0⟩
theorem handed {f : Fin P.N → sign.Signer} (hf : ∀ i, ∃ y : HolderKey P, y.me = i ∧ y.holder = key i ∧ IsSigner (.of g) (f i) ⟨y, [], [], 0⟩)
    (hS : S.Nodup ∧ S.length = P.T) (ne : S ≠ []) :
    All (fun r => ∃ sh : Fin P.N → Share P.N, ((∑ j ∈ S.toFinset, sh j).2.2.1 0).val < 2 ^ 20 ∧ ∀ j ∈ S, Has g key S r.2 j (sh j))
      (HostR P g p ∅ K key (.handoff 0 0 S 0 0) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩) := by
  have c : Takes P.T ([] : List (Log P.N)) 0 S := ⟨hS.1, hS.2, by simp, by simp [Small]⟩
  simp only [HostR, signers, holders]
  rw [if_neg (not_not.2 c)]
  refine All.then fun xi => All.then fun u => All.then fun e => (all_sample _).bind fun sh h => .pure ⟨sh, ?_, fun j hj => ?_⟩
  · have h := Layer.fill_sum (by simpa using ne) h
    rw [sdiff_empty] at h
    rw [h]
    simpa using packed_small _ _
  · obtain ⟨y, e1, e2, e3⟩ := hf j
    obtain ⟨x', e4, e5⟩ := store_spec (a := ⟨0, S, fun k => (((0 : Vec 6 Fq) k).val % 1024 : ℕ), sh j⟩) e3 (by simp [Small])
      ⟨hS.1, hS.2, fun c => by rw [val_low]; exact Nat.mod_lt _ (by decide)⟩ (by rwa [show _ = j from e1])
    have mj : j ∈ S.toFinset \ ∅ := by simpa using hj
    exact ⟨y, _, e1, e2, by simpa only [if_pos mj, e4, Option.getD_some, List.nil_append] using e5⟩
theorem replied (hp : IsPublic p P) {st j x msg} (hm : Small (request1 (0, msg))) (h : Has g key S st j x) :
    ∃ (y : HolderKey P) (st' : State P.N), y.me = j ∧ y.holder = key j ∧ (∀ i ≠ j, st'.signer i = st.signer i) ∧
      HostR P g p ∅ K key (.round1 j msg (request1 (0, msg))) st =
        pure (.ok (wire (ofFn (send1 x fun c => y.pad (.of g) S (firstLink (.of g) 0 msg) c))), st') := by
  obtain ⟨y, d, e1, e2, hx⟩ := h
  have r1 : read request1 (request1 (0, msg)) = some (0, msg) := read_enc fun _ e => request1_injective e
  have hm' : Small msg := by simp only [Small, request1, List.length_append] at hm ⊢; omega
  obtain ⟨x', e, -⟩ := act_answers (C := ∅) (st := st) (notMem_empty j) (runs_one hp hx hm hm')
    (round1_ok r1 (by rw [place0 (a := ⟨0, S, d, x⟩)]; rfl) _) (noteMsg st.logs j msg (request1 (0, msg)))
  exact ⟨y, _, e1, e2, fun i hi => update_of_ne hi .., congrArg pure e⟩
end Known

theorem small_request (msg : Bytes) (h : msg.length ≤ 1) : Small (request1 (0, msg)) := by
  simp only [Small, request1, List.length_append, Name.bytes_length, le_length]; omega
theorem known_passes [Wide] {a : Rho × Mat} {p} (hp : IsPublic p (least a)) (K share pair g) :
    lawOf (knownRun (least a) p ∅ K share pair unmask passed g) True = 1 := by
  have all : All id (knownRun (least a) p ∅ K share pair unmask passed g) := by
    unfold knownRun
    dsimp only
    generalize e : some? _ = o
    rcases o with _ | f
    · exact .pure trivial
    have hf := some?_spec e
    have key (j i : Fin 2) : pairKey ∅ pair 0 j i = noKey := by simp [pairKey, noKey]
    simp only [unmask, serve_seq, serve_call, serve_pure, LawfulMonad.bind_assoc, pure_bind]
    have hash (z st) : signers (least a) g p ∅ K (pairKey ∅ pair 0) (.hash z) st = pure (g z, st) := rfl
    simp only [hash, pure_bind]
    refine (handed (P := least a) (g := g) (p := p) (key := pairKey ∅ pair 0) (S := [0, 1]) (fun i => ?_) ⟨show ([0, 1] : List (Fin 2)).Nodup by decide, rfl⟩ (by simp)).bind ?_
    · obtain ⟨k, y, h1, h2, -, -, h5, h6⟩ := hf i
      have : f i = ⟨k, alloc.vec.Vec.new _, 0#u64, alloc.vec.Vec.new _⟩ := by simpa [sign.Signer.new, eq_comm] using h6
      exact ⟨y, h2, h5, by rw [this]; exact ⟨h1, rfl, .nil, rfl⟩⟩
    rintro ⟨_, st⟩ ⟨sh, small, has⟩
    obtain ⟨y, st₁, e1, e2, keep, r⟩ := replied (K := K) hp (small_request [] (by simp)) (has 0 (by simp))
    obtain ⟨y', st₂, e1', e2', -, r'⟩ := replied (K := K) (st := st₁) hp (small_request [0] (by simp))
      ((has 1 (by simp)).imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1, keep 1 (show (1 : Fin 2) ≠ 0 by decide) ▸ h.2.2⟩)
    refine (all_eq r).bind ?_
    rintro _ rfl
    refine (all_eq r').bind ?_
    rintro _ rfl
    refine .pure (.inr (if_pos ?_))
    have s0 : (([0, 1] : List (Fin 2)).toFinset.erase 0) = {1} := by decide
    have s1 : (([0, 1] : List (Fin 2)).toFinset.erase 1) = {0} := by decide
    have s2 : ([0, 1] : List (Fin 2)).toFinset = {0, 1} := by decide
    simp only [lead_ok, send1, Pi.add_apply, HolderKey.pad, e1, e2, e1', e2', s0, s1, sum_singleton, key, of_values]
    rw [s2, sum_pair (show (0 : Fin 2) ≠ 1 by decide)] at small
    convert small using 2
    have h0 := fun h t => joinParts_head (N := 2) h t 0
    simp only [Fin.val_zero] at h0 ⊢
    simp only [h0, padInp, firstLink, firstInp, Oracles.of, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    simp
    ring
  rw [← mean_ind_true]
  exact (mean_congr _ fun b hb => ind_pos (all b hb)).trans (mean_const ..)

/-! ## On the model's side it passes about once in eight -/
section Model
variable {P : Setting} {key : Fin P.N → Fin P.N → Bytes} {s : Pair} {K : Fin P.N → Fin 284 → F11}
  {share : Fin P.N → Layer.KeyShare lock P.N} {st : (Fin P.N → Signer P) × List Name × Table P.N} {m : Layer.State lock P.N}
theorem hash_keeps (z) : All (fun r => r.1.2.1 = st.1 ∧ r.1.2.2.1 = st.2.1 ∧ r.2.nonces = m.nonces ∧ r.2.pads1 = m.pads1)
    ((lazyShim P ∅ key (.hash z) st).serve (model s ∅ K share) m) := by
  have plain (z : Point) : All (fun r => r.1.2.1 = st.1 ∧ r.1.2.2.1 = st.2.1 ∧ r.2.nonces = m.nonces ∧ r.2.pads1 = m.pads1)
      ((look z st.2.2 >>= fun r => pure (r.1, st.1, st.2.1, r.2) : Up P.N _).serve (model s ∅ K share) m) := by
    have := serve_look (call (R := Point.V P.N) z) st.2.2 (model s ∅ K share) m
    simp only [serve_call] at this
    simp only [serve_seq, this, bind_map_left, serve_pure]
    exact .then fun _ => .pure ⟨rfl, rfl, rfl, rfl⟩
  rcases z with z | z | z
  · exact plain (.dig z)
  · simp only [lazyShim]
    split
    · simp only [serve_seq, serve_call, serve_pure, model_oracle, LawfulMonad.bind_assoc, pure_bind]
      exact .then fun _ => .pure ⟨rfl, rfl, rfl, rfl⟩
    · exact plain (.head z)
  · exact plain (.tail z)
theorem model_hands {S : List (Fin P.N)} (hS : S.Nodup ∧ S.length = P.T) (h : (∀ j, (st.1 j).held = []) ∧ st.2.1 = [] ∧ m.nonces = []) :
    All (fun r => (∀ j ∈ S, ∃ a : Attempt P, a.id = 0 ∧ (r.1.2.1 j).held = [(a, .held)]) ∧ r.1.2.2.1 = [0] ∧ r.2.pads1 = m.pads1 ∧
        ∃ n, r.2.nonces = [n] ∧ n.S = S.toFinset ∧ ∀ j, n.msg1 j = none)
      ((lazyShim P ∅ key (.handoff 0 0 S 0 0) st).serve (model s ∅ K share) m) := by
  have card : ¬ S.toFinset.card ≠ P.T := by rw [List.toFinset_card_of_nodup hS.1, hS.2]; simp
  simp only [lazyShim, shim]
  rw [if_neg (not_not.2 ⟨hS.1, hS.2, by simp [h.2.1], by simp [h.2.1, Small]⟩)]
  simp only [serve_seq, serve_call, serve_pure, model_handoff card, LawfulMonad.bind_assoc, pure_bind]
  refine .then fun _ => .then fun _ => .then fun _ => .then fun sh => .pure ⟨fun j hj => ?_, by rw [h.2.1]; rfl, rfl, _, by rw [h.2.2]; rfl, rfl,
    fun _ => rfl⟩
  exact ⟨_, rfl, by simp only [if_pos (show j ∈ S.toFinset \ ∅ by simpa using hj), h.1]; rfl⟩
theorem model_round {j msg a n} (hm : Small (request1 (0, msg))) (ha : a.id = 0 ∧ (st.1 j).held = [(a, .held)]) (hi : st.2.1 = [0])
    (hn : m.nonces = [n]) (hj : j ∈ n.S ∧ n.msg1 j = none) (fresh : m.pads1 (0, msg) = none) : ∃ (z : Signer P)
    (tab : (Fin P.N → Fin 308 → Fq) → Layer.D1 → Option (Fin P.N → Fin 308 → Fq)),
    (∀ p k, k ≠ (0, msg) → tab p k = m.pads1 k) ∧
    (lazyShim P ∅ key (.round1 j msg (request1 (0, msg))) st).serve (model s ∅ K share) m =
      (chain 0 msg []).serve look st.2.2 >>= fun r => sample (Layer.fill n.S 0) >>= fun p =>
        pure ((.ok (wire (ofFn (send1 (n.share j) (p j)))), update st.1 j z, [0], r.2),
          { m with nonces := [{ n with msg1 := update n.msg1 j (some msg) }], pads1 := tab p }) := by
  have r1 : read request1 (request1 (0, msg)) = some (0, msg) := read_enc fun _ e => request1_injective e
  have hm' : Small msg := by simp only [Small, request1, List.length_append] at hm ⊢; omega
  have idx : st.2.1.idxOf a.id = 0 := by rw [hi, ha.1, List.idxOf_cons_self]
  have e2 : (st.1 j).held[(st.1 j).place 0]? = some (a, .held) := by simp [Signer.place, ha.2, ha.1, List.findIdx_cons]
  have at1 : (st.1 j).at1 (request1 (0, msg)) = some a := by simp only [Signer.at1, r1, Option.bind_eq_bind, Option.bind_some]; rw [e2]; rfl
  have hr : m.nonces[0]? = some n := by rw [hn]; rfl
  refine ⟨{ st.1 j with held := (st.1 j).held.set ((st.1 j).place 0) (a, .first msg) },
    fun p => @update _ _ (fun a b => propDecidable (a = b)) m.pads1 (0, msg) (some p), fun p k hk => @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ hk _ _, ?_⟩
  simp only [lazyShim, relayWith, if_neg (notMem_empty j), if_neg (not_not.2 (And.intro hm' hm)), round1_ok r1 e2, at1]
  rw [idx]
  simp only [forward, ha.1, hi, serve_seq, serve_look, bind_map_left, serve_call, serve_pure, model_one hr ⟨hj.1, notMem_empty j, hj.2⟩,
    Layer.padAt, fresh, LawfulMonad.bind_assoc, pure_bind, notMem_empty, decide_false, List.filter_false, padFrom, sdiff_empty, hn,
    List.set_cons_zero, Option.getD_some]
  refine bind_congr fun r => bind_congr fun p => ?_
  rw [show (fun c : Fin 308 => (0 : ℕ → Fq) c) = 0 from rfl, add_zero]
end Model

theorem few_small (c : Fq) : mean (unif (Fin 308 → Fq)) (fun v => ind ((c + v 0).val < 2 ^ 20)) ≤ 2 ^ 20 / q := by
  have law : (unif (Fin 308 → Fq)).map (fun v => c + v 0) = unif Fq := by
    rw [← unif_map_add c, ← Layer.map_unif_onto (Pi.evalAddMonoidHom (fun _ : Fin 308 => Fq) 0) fun x => ⟨fun _ => x, rfl⟩, PMF.map_comp]
    rfl
  have := mean_unif_set ((fun n : ℕ => (n : Fq)) '' (range (2 ^ 20) : Finset ℕ)) (2 ^ 20)
    ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, card_range]))
  rw [← law, mean_map, ZMod.card] at this
  refine le_trans (mean_mono _ fun v _ => ind_mono fun h => ?_) (this.trans (by rw [Nat.cast_pow, Nat.cast_ofNat]))
  exact ⟨_, by simpa using h, ZMod.natCast_zmod_val _⟩
theorem bound_bind {α : Type} {Q : α → Prop} {p : Pg α} {f : α → Pg Prop} {c} (h : All Q p)
    (h' : ∀ a, Q a → mean (lawOf (f a)) ind ≤ c) : mean (lawOf (p >>= f)) ind ≤ c := by
  rw [lawOf, law_seq, mean_bind]
  exact mean_le _ fun a ha => h' a (h a ha)
theorem model_rare [Wide] (a : Rho × Mat) (s K share key) : mean (lawOf ((unmask.serve (lazyShim (least a) ∅ key)
    (fun j => ⟨⟨j, 0, 0, 0, fun _ => [], fun _ => []⟩, [], [], 0⟩, [], fun _ => none)).serve (model (P := least a) s ∅ K share) .empty >>= fun r =>
      pure (passed r.1.1 (r.2.Signed ∅)))) ind ≤ 2 ^ 20 / q := by
  simp only [unmask, serve_seq, serve_call, serve_pure, LawfulMonad.bind_assoc, pure_bind]
  refine bound_bind (hash_keeps (P := least a) _) ?_
  rintro ⟨⟨d, _, _, T₁⟩, m₁⟩ ⟨rfl, rfl, n1, p1⟩
  refine bound_bind (hash_keeps (P := least a) _) ?_
  rintro ⟨⟨h, _, _, T₂⟩, m₂⟩ ⟨rfl, rfl, n2, p2⟩
  refine bound_bind (hash_keeps (P := least a) _) ?_
  rintro ⟨⟨d', _, _, T₃⟩, m₃⟩ ⟨rfl, rfl, n3, p3⟩
  refine bound_bind (hash_keeps (P := least a) _) ?_
  rintro ⟨⟨h', _, _, T₄⟩, m₄⟩ ⟨rfl, rfl, n4, p4⟩
  refine bound_bind (model_hands (P := least a) (S := [0, 1]) ⟨show ([0, 1] : List (Fin 2)).Nodup by decide, rfl⟩
    ⟨fun _ => rfl, rfl, n4.trans (n3.trans (n2.trans n1))⟩) ?_
  rintro ⟨⟨_, st⟩, m⟩ ⟨held, ids, pads, n, hn, hS, hm⟩
  have none (k) : m.pads1 k = none := congrFun (pads.trans (p4.trans (p3.trans (p2.trans p1)))) k
  have mem (j : Fin 2) : j ∈ n.S := hS ▸ (by decide : ∀ j : Fin 2, j ∈ ([0, 1] : List (Fin 2)).toFinset) j
  obtain ⟨x, hx⟩ := held 0 (by simp)
  obtain ⟨y, hy⟩ := held 1 (by simp)
  obtain ⟨z, tab, off, e⟩ := model_round (P := least a) (key := key) (s := s) (K := K) (share := share) (small_request [] (by simp)) hx ids hn
    ⟨mem 0, hm 0⟩ (none _)
  dsimp only
  rw [e]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine bound_bind (.any _) fun r _ => bound_bind (.any _) fun p _ => ?_
  obtain ⟨z', tab', -, e'⟩ := model_round (P := least a) (key := key) (s := s) (K := K) (share := share) (j := 1) (a := y)
    (st := (update st.1 0 z, [0], r.2)) (m := { m with nonces := [{ n with msg1 := update n.msg1 0 (some []) }], pads1 := tab p })
    (small_request [0] (by simp)) ⟨hy.1, (congrArg Signer.held (update_of_ne (show (1 : Fin 2) ≠ 0 by decide) z st.1)).trans hy.2⟩ rfl rfl
    ⟨mem 1, (update_of_ne (show (1 : Fin 2) ≠ 0 by decide) (some []) n.msg1).trans (hm 1)⟩ ((off p _ (by simp)).trans (none _))
  rw [e']
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine bound_bind (.any _) fun r' _ => ?_
  have := few_small (leadR (.ok (wire (ofFn (send1 (n.share 0) (p 0))))) - h 0 + h' 0 + (n.share 1).2.2.1 0)
  rw [← Layer.fill_map_apply (mem 1) ⟨0, mem_erase.2 ⟨show (0 : Fin 2) ≠ 1 by decide, mem 0⟩⟩ 0, mean_map] at this
  rw [lawOf, Env.law_sample_seq, mean_bind]
  refine le_trans (mean_mono _ fun v _ => ?_) this
  rw [Env.law_pure, mean_pure]
  refine ind_mono fun t => ?_
  by_contra c
  rw [passed, if_neg (by rwa [lead_ok (send1 _ (v 1)), show send1 (n.share 1) (v 1) 0 = (n.share 1).2.2.1 0 + v 1 0 from rfl, ← add_assoc])] at t
  cases t

/-- **The keys must be hidden.** With keys that are zero, the inequality of `EachKey` is false. -/
theorem known_keys_break [Wide] : ¬ ∀ (P : Setting) p (s : Pair) C K share pair B (φ : Verdict) (Q R : ℕ), IsPublic p P →
    P.t = image P.a.2 s → B.Calls Query.isHash Q → B.Calls Query.isRound R → chance (knownRun P p C K share pair B φ) ≤ W.Pr (do
      let ((out, _), st) ← (B.serve (lazyShim P C fun j i => ofFn (pair j i))
        (fun j => ⟨⟨j, 0, 0, 0, fun _ => [], fun _ => []⟩, [], [], 0⟩, [], fun _ => none)).serve
          (Layer.parties (fun y => call y) H lock P.T P.a.2 s P.pk C K share) .empty
      pure (φ out (st.Signed C))) + liftCost Q R := fun h => by
  obtain ⟨rho, A, hA⟩ := expands
  obtain ⟨p, hp⟩ := exists_public (least (rho, Fips204.toMat A)) rfl ⟨A, hA, rfl⟩
  have := h (least (rho, Fips204.toMat A)) p 0 ∅ 0 0 0 unmask passed 4 2 hp (image_zero _).symm
    unmask_calls.1 unmask_calls.2
  have one : chance (knownRun (least (rho, Fips204.toMat A)) p ∅ 0 0 0 unmask passed) = 1 := by
    have e : (fun g => W.env.law (knownRun (least (rho, Fips204.toMat A)) p ∅ 0 0 0 unmask passed g) True) = fun _ => 1 :=
      funext fun g => known_passes hp 0 0 0 g
    rw [chance, e, lintegral_const, measure_univ, mul_one, ENNReal.toReal_one]
  have low {X : Pg Prop} (rare : mean (lawOf X) ind ≤ 2 ^ 20 / q) : ¬ 1 ≤ W.Pr X + liftCost 4 2 := by
    rw [mean_ind_true] at rare
    have : W.Pr X ≤ 2 ^ 20 / q := (ENNReal.toReal_mono (by simp [q, ENNReal.div_eq_top]) rare).trans (by simp [ENNReal.toReal_div])
    have cost : liftCost 4 2 < 1 / 2 := by
      have : (100 : ℝ) / 2 ^ 512 ≤ 100 / 2 ^ 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_right₀ one_le_two (by norm_num))
      have e : liftCost 4 2 = 4 / 2 ^ 256 + 100 / 2 ^ 512 + 4 / 8380417 ^ 11 := by simp only [liftCost, q]; push_cast; ring
      have : (4 : ℝ) / 2 ^ 256 + 100 / 2 ^ 10 + 4 / 8380417 ^ 11 < 1 / 2 := by norm_num
      linarith
    have : (2 : ℝ) ^ 20 / q < 1 / 2 := by norm_num [q]
    linarith
  rw [one] at this
  exact low (model_rare (rho, Fips204.toMat A) 0 0 0 fun j i => ofFn ((0 : Pairs 2 (Fin 32 → Fin 256)) j i)) this
end Refine.GyreHelped.Witness
