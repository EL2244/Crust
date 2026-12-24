import Refine.Nunatak.Proof.Keygen.ProofsCoins
import Refine.Nunatak.Proof.Check.Congr
/-! # The three proofs: the prover, both verifiers and the swap -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open Proofs
open _root_.Nunatak.Engine.Check (given₁ given₂ given₂_congr offset)

/-- Fq11 meets the laws of the trait, so the proof computes the model's functions. -/
structure Checked [nunatak.Ext] : Prop where
  laws : Check.Laws FQ fqReading
  proves : Check.Proves fqReading FQ
/-- x' is x with a new final and chain of proof p. -/
def Verified (p : Fin 3) (x x' : nunatak.keygen.Keygen) : Prop :=
  { x' with work := { x'.work with finals := x.work.finals, chains := x.work.chains } } = x ∧ ∀ p' : Fin 3, p' ≠ p →
    x'.work.finals.val[p'.val]! = x.work.finals.val[p'.val]! ∧ x'.work.chains.val[p'.val]! = x.work.chains.val[p'.val]!

namespace Proofs
theorem capped (p : Fin 3) : Check.Capped (shape p) := by
  rw [Check.Capped, shape_sum, shape_length]; split <;> norm_num
theorem relations_le (p : Fin 3) : (shape p).length ≤ 704 := by rw [shape_length]; split <;> norm_num
theorem kept [nunatak.Ext] (x : nunatak.keygen.Keygen) (p : Fin 3) (pu : Usize) (hp : pu.val = p) (a z last : nunatak.field.Fq11)
    (chain : alloc.vec.Vec U8) {f : Final field} (ha : Canonical a) (hz : Canonical z) (hl : Canonical last)
    (e : (fq a, fq z) = f.1) (e' : fq last = f.2) : (do
      let a1 ← Array.update x.work.finals pu (Array.make 3#usize [a, z, last] : Std.Array nunatak.field.Fq11 3#usize)
      massert (pu < 3#usize)
      let (v, back) ← Array.index_mut_usize x.work.chains pu
      let a3 ← Array.update (back v) pu chain
      ok ((core.result.Result.Ok () : core.result.Result Unit Abort),
        { x with work := { x.work with finals := a1, chains := a3 } })) ⦃ r x' => r = .Ok () ∧ Verified p x x' ∧
      IsFinal x'.work.finals.val[p.val]! f ∧ x'.work.chains.val[p.val]! = chain ⦄ := by
  have := p.2
  have l₁ : x.work.finals.val.length = 3 := x.work.finals.property
  have l₂ : x.work.chains.val.length = 3 := x.work.chains.property
  step as ⟨a1, h₁⟩
  step
  step as ⟨v, back, hv, hb⟩
  step as ⟨a3, h₃⟩
  subst h₁ h₃ hb
  refine ⟨⟨rfl, fun p' ne => ?_⟩, ?_, ?_⟩
  · have : p.val ≠ p'.val := fun h => ne (Fin.ext h.symm)
    have := p'.2
    simp [hp, List.getElem!_eq_getElem?_getD, List.getElem?_set, *]
  · have : (x.work.finals.set pu (Array.make 3#usize [a, z, last])).val[p.val]! = Array.make 3#usize [a, z, last] := by
      simp [hp, List.getElem!_eq_getElem?_getD, l₁]
    rw [this]
    refine ⟨by simp [Array.make, ha, hz, hl], ?_⟩
    simp [Array.make, ← e, ← e']
    rfl
  · simp [hp, List.getElem!_eq_getElem?_getD, l₂]
theorem parts {a : Std.Array nunatak.field.Fq11 3#usize} {f : Final field} (h : IsFinal a f) : ∃ m₀ m₁ m₂,
    a.val = [m₀, m₁, m₂] ∧ Canonical m₀ ∧ Canonical m₁ ∧ Canonical m₂ ∧ f = ((fq m₀, fq m₁), fq m₂) := by
  obtain ⟨m₀, m₁, m₂, e⟩ := List.length_eq_three.1 (show a.val.length = 3 from a.property)
  obtain ⟨c, v⟩ := h
  rw [e] at c v
  have v₁ := List.cons.inj v
  have v₂ := List.cons.inj v₁.2
  exact ⟨m₀, m₁, m₂, e, c _ (by simp), c _ (by simp), c _ (by simp),
    Prod.ext (Prod.ext v₁.1.symm v₂.1.symm) (List.cons.inj v₂.2).1.symm⟩
/-- The digests of the parts of a message as they came, and whether its first levels read. -/
def cameAt {H : Hashes} (st : State H) (p : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (rest : Bytes) : ℕ → Str64
  | 0 => oracle H (.digest (saltAt st p δ) (.statement st.sid p stmt))
  | k + 1 => read64 (H.digest (str32 (saltAt st p δ)) (str64 st.sid ++ [.ofNat 256 p, .ofNat 256 (k + 1)] ++ levelPart p k rest))
def Good (p : Fin 3) (rest : Bytes) (k : ℕ) : Prop :=
  ∀ j < k, Check.Readable (R := fqReading) (shape p).sum j (levelPart p j rest)
def msgsOf (p : Fin 3) (rest : Bytes) : Fin 5 → ℕ → FqE := fun k => Check.readVals (R := fqReading) (levelPart p k rest)
def secondCoins {H : Hashes} (st : State H) (p : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (rest : Bytes) :
    Check.Coins fqReading :=
  ⟨weightsOf H st.sid (cameAt st p δ stmt rest 0), pointsOf H st.sid (cameAt st p δ stmt rest), 0,
    Check.drawn fqReading (flowAt st (PState.secondPair p) p) 0 0⟩
theorem cameAt_eq {H : Hashes} (st : State H) {p : Fin 3} (δ stmt) {rest lv} (h : readLevels p rest = some lv) {j : ℕ}
    (hj : j ≤ 5) : cameAt st p δ stmt rest j = madeAt st p δ stmt lv j := by
  cases j with
  | zero => rfl
  | succ k =>
    rw [madeAt, dif_pos (show k < 5 by omega), cameAt, ← levelBytes_readLevels h ⟨k, by omega⟩]
    rfl
theorem second_step [nunatak.Ext] (C : Checked) {p : Fin 3} {rest : Bytes} {v l : List U32} {Co : Check.Coins fqReading}
    {f₂ : Flow} (i : ℕ) (hi : i < 5) (W coin) (d : Slice U8) (t)
    (hW : Check.SideAt W.side false (shape p) v l Co (given₂ (shape p).sum (msgsOf p rest)) (if Good p rest i then i else 6))
    (agree : Check.Agrees fqReading FQ Co (shape p).length i coin) (right : ¬ Check.WrongCoin fqReading i coin)
    (plenty : Check.Plenty fqReading f₂ 0 1) (gt : Mldsa.Gives t f₂ 0) (v0 : Co.v0 = Check.drawn fqReading f₂ 0 0)
    (ed : bytes d.val = levelPart p i rest) : nunatak.proof.Second.level FQ W coin d t ⦃ r W' t' =>
      (i + 1 < 5 → Mldsa.Gives t' f₂ 0) ∧ (Good p rest i → (r = .Ok () ↔ Good p rest (i + 1))) ∧ (¬ Good p rest i → r ≠ .Ok ()) ∧
      Check.SideAt W'.side false (shape p) v l Co (given₂ (shape p).sum (msgsOf p rest))
        (if Good p rest (i + 1) then i + 1 else 6) ⦄ := by
  have up : Good p rest (i + 1) ↔ Good p rest i ∧ Check.Readable (R := fqReading) (shape p).sum i (levelPart p i rest) :=
    Nat.forall_lt_succ_right
  by_cases good : Good p rest i
  · rw [if_pos good] at hW
    refine spec_mono (C.proves.second_level W (shape p) v l Co (msgsOf p rest) i coin d t f₂ 0 hW agree
      plenty (by rw [if_neg (by omega)]; exact gt) v0) fun ⟨r, W', t'⟩ h => ?_
    cases r with
    | Ok _ =>
      obtain ⟨_, -, rd, hW', gt'⟩ := h
      rw [ed] at rd hW'
      have gd := up.2 ⟨good, rd⟩
      erw [Function.update_eq_self (⟨i, hi⟩ : Fin 5) (msgsOf p rest)] at hW'
      exact ⟨fun h => by rwa [if_neg (by omega)] at gt', fun _ => by simp [gd], fun h => absurd good h, by rwa [if_pos gd]⟩
    | Err _ =>
      obtain ⟨hW', ht, why⟩ := h
      have bad : ¬ Good p rest (i + 1) := fun gd => by
        rcases why with h | h | h
        exacts [by omega, h.2.1 (ed ▸ (up.1 gd).2), right h.2.2.1]
      exact ⟨fun _ => (show t' = t from ht) ▸ gt, fun _ => by simp [bad], fun h => absurd good h, by rwa [if_neg bad]⟩
  · rw [if_neg good] at hW
    have any : Check.Agrees fqReading FQ Co (shape p).length 6 coin := by
      cases coin <;> first | exact fun h => absurd h (by omega) | exact fun _ h => absurd h (by omega)
    refine spec_mono (C.proves.second_level W (shape p) v l Co (msgsOf p rest) 6 coin d t f₂ 0 hW any
      plenty gt v0) fun ⟨r, W', t'⟩ h => ?_
    have bad : ¬ Good p rest (i + 1) := fun gd => good (up.1 gd).1
    cases r with
    | Ok _ => exact absurd h.1 (by omega)
    | Err _ =>
      exact ⟨fun _ => (show t' = t from h.2.1) ▸ gt, fun h => absurd h good, fun _ => by simp, by rw [if_neg bad]; exact h.1⟩
end Proofs

variable [nunatak.Ext] {H : Hashes} (R : Runs H) (C : Checked) {own : Bytes} {x : nunatak.keygen.Keygen} {st : State H}
  (K : Keyed H x st) {roles : nunatak.Roles} (hr : IsRoles roles st.roles)
  (job : x.job = .Generate roles) {p : Fin 3} {pu : Usize} (hp : pu.val = p)
include R C K hr job hp
theorem prove_spec (role : st.role = p) (u v : Slice U32) (statement : Slice U8) {U V : ℕ → Fq} (L₁ L₂ : ℕ → Fq) {δ : Str64}
    {stmt : Dealt ⊕ ModPair} (hu : Table u.val (16 * (shape p).sum) U) (hv : Table v.val (16 * (shape p).sum) V)
    (hs : bytes statement.val = stmtBytes stmt) (hδ : p ≠ 0 → bytes (x.held.val[st.me.val]!).val = str64 δ) :
    nunatak.keygen.Keygen.prove x roles pu u v statement ⦃ r => ∃ m lv g, r = .Ok m ∧
      run H own (st.prove p U L₁ V L₂ δ stmt) = some (lv, g) ∧ bytes m.digests.val = chainBytes g ∧
      bytes m.levels.val = levelsBytes p lv ⦄ := by
  unfold nunatak.keygen.Keygen.prove
  have me : st.roles p = st.me := by rw [← role]; exact st.roles.apply_symm_apply _
  refine spec_bind (parties_spec hr pu p hp) fun ⟨a, b, c⟩ ⟨ha, hb, hc⟩ => ?_
  refine spec_bind (salt_spec R K hp hr job a c ha hc (me ▸ hδ)) fun salt hsalt => ?_
  refine spec_bind (proof_stream_spec R K hp a b (PState.firstPair p) ha hb (by fin_cases p <;> decide)
    (by fin_cases p <;> decide) (by fin_cases p <;> decide)) fun s₁ h₁ => ?_
  refine spec_bind (proof_stream_spec R K hp a c (PState.secondPair p) ha hc (by fin_cases p <;> decide)
    (by fin_cases p <;> decide) (by fin_cases p <;> decide)) fun s₂ h₂ => ?_
  refine spec_bind (start_chain_spec R salt x.sid pu statement hsalt K.sid hp hs) fun chain hchain => ?_
  refine spec_bind (shape_spec pu p hp) fun sh hsh => ?_
  have e := proved_eq st p U V δ stmt
  have run := run_prove (own := own) st p U V δ stmt L₁ L₂
  generalize proved st p U V δ stmt = lv at e run
  set g := madeAt st p δ stmt lv with hg
  set f₁ := flowAt st (PState.firstPair p) p
  set f₂ := flowAt st (PState.secondPair p) p
  let Co : Check.Coins fqReading := ⟨weightsOf H st.sid (g 0), pointsOf H st.sid g,
    Check.drawn fqReading f₁ 0 (offset (shape p).sum 4), Check.drawn fqReading f₂ 0 0⟩
  refine spec_bind (C.proves.prover_new sh u v Co (hsh ▸ capped p) hu.2.1 hv.2.1) fun r hnew => ?_
  rw [hsh] at hnew
  cases r with
  | Err _ => exact absurd hnew.2 (by simp [hu.1, hv.1])
  | Ok P =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (levels_len_spec pu p hp) fun n _ => ?_
    have key : nunatak.keygen.Keygen.prove_loop ⟨0#usize, nunatak.params.LEVELS⟩ x.sid pu salt s₁ s₂ chain P
        (alloc.vec.Vec.with_capacity U8 n) true ⦃ ch lb ok => ok = true ∧ bytes ch.val = upTo g 6 ∧
          bytes lb.val = (levelsBytes p lv).take (levelPlace p 5) ⦄ := by
      unfold nunatak.keygen.Keygen.prove_loop
      rw [levels_num]
      refine index_loop _ (fun k (y : mldsa.keccak.Stream × mldsa.keccak.Stream × alloc.vec.Vec U8 ×
          nunatak.proof.Prover nunatak.field.Fq11 U32 × alloc.vec.Vec U8 × Bool) =>
        Mldsa.Gives y.1 f₁ (Check.place fqReading f₁ 0 (Check.used (shape p).sum k)) ∧
        Mldsa.Gives y.2.1 f₂ (Check.place fqReading f₂ 0 (if k = 5 then 1 else 0)) ∧ bytes y.2.2.1.val = upTo g (k + 1) ∧
        Check.ProverAt y.2.2.2.1 (shape p) u.val v.val Co k ∧
        bytes y.2.2.2.2.1.val = (levelsBytes p lv).take (levelPlace p k) ∧ y.2.2.2.2.2 = true) _ _ _ _ (by simp)
        ⟨h₁, h₂, hchain.trans (by simp [upTo, hg, madeAt]), hnew.2.2, rfl, rfl⟩ ?_ ?_
      · rintro i it it' ⟨t₁, t₂, ch, Q, lb, ok⟩ hi next ⟨g₁, g₂, hch, hQ, hlb, rfl⟩
        have hi : i.val < 5 := hi
        simp only [nunatak.keygen.Keygen.prove_loop.body, next, bind_tc_ok]
        refine spec_bind (coin_spec (g := g) R C.laws x.sid (alloc.vec.Vec.deref ch) i hi K.sid (by rw [deref_val]; exact hch)
          (relations_le p) Co.u0 Co.v0) fun coin ⟨agree, right⟩ => ?_
        refine spec_bind (C.proves.prover_level Q (shape p) u.val v.val Co i.val coin t₁ t₂ f₁ f₂ 0 0 hQ agree
          (plenty_flow R st _ p) (plenty_flow R st _ p) g₁ g₂ rfl rfl) fun ⟨r, Q', t₁', t₂'⟩ hl => ?_
        cases r with
        | Err _ => exact hl.elim (fun h => absurd h.1 (by omega)) fun h => absurd h.2.1 right
        | Ok m =>
          obtain ⟨_, -, hQ', hm, g₁', g₂'⟩ := hl
          have em : bytes m.val = levelBytes p i.val (lv ⟨i.val, hi⟩) := by
            refine hm.trans ((message_eq p hi _).trans ?_)
            rw [e ⟨i.val, hi⟩, Check.levelVals, hu.2.2, hv.2.2]; rfl
          have lm : m.val.length = 33 * levelCount p i.val := by rw [← bytes_length, em, levelBytes_length]
          have lm' : (alloc.vec.Vec.deref m).val.length = 33 * levelCount p i.val := by rw [deref_val]; exact lm
          have cnt := levelCount_le p hi
          have lch : ch.val.length = 64 * (i.val + 1) := by rw [← bytes_length, hch, upTo_length]
          have pl := levelPlace_mono p (show i.val ≤ 5 by omega)
          have tot : levelPlace p 5 ≤ 2145 := by have := levelsLength_eq p; unfold levelsLength at this; split at this <;> omega
          have llb : lb.val.length = levelPlace p i.val := by
            rw [← bytes_length, hlb, List.length_take, levelsBytes_length]; exact min_eq_left pl
          step as ⟨j, hj⟩
          refine spec_bind (named_digest_spec R salt x.sid pu j (alloc.vec.Vec.deref m)
            (y := .level st.sid p ⟨i.val + 1, by omega⟩ (lv ⟨i.val, hi⟩)) hsalt K.sid (by omega) (by omega)
            (by rw [deref_val]; omega) (by rw [deref_val, em, hp, hj]; rfl)) fun d hd => ?_
          have ld : d.val.length = 64 := d.property
          simp only [Std.lift, bind_tc_ok]
          step as ⟨ch', hch'⟩
          step as ⟨lb', hlb'⟩
          step
          refine ⟨_, rfl, g₁', g₂', ?_, hQ', ?_, rfl⟩
          · show bytes ch'.val = _
            rw [upTo_succ, hch', bytes_append, hch, Array.val_to_slice, hd, hg, madeAt, dif_pos hi]
          · show bytes lb'.val = _
            obtain ⟨rest, hrest⟩ := levelsBytes_drop p lv [] ⟨i.val, hi⟩
            rw [List.append_nil] at hrest
            rw [hlb', bytes_append, hlb, deref_val, em, levelPlace_succ, List.take_add, hrest,
              List.take_left' (levelBytes_length ..)]
      · rintro it it' ⟨t₁, t₂, ch, Q, lb, ok⟩ next ⟨-, -, hch, -, hlb, rfl⟩
        simp only [nunatak.keygen.Keygen.prove_loop.body, next, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, hch, hlb⟩
    refine spec_bind key fun ⟨ch, lb, ok⟩ ⟨yes, hch, hlb⟩ => ?_
    subst yes
    refine (spec_ok _).2 ?_
    exact ⟨_, lv, _, rfl, run, hch.trans (upTo_six g), hlb.trans (List.take_of_length_le (levelsBytes_length p lv).le)⟩
theorem verify_first_spec (role : st.role = if p = 0 then 1 else 0) (u l : Slice U32) (digests : Slice U8) {U L : ℕ → Fq}
    (hu : Table u.val (16 * (shape p).sum) U) (hl : Table l.val (16 * (shape p).length) L) (hd : digests.val.length = 384) :
    nunatak.keygen.Keygen.verify_first x roles pu u l digests ⦃ r x' => r = .Ok () ∧ Verified p x x' ∧
      Is H own (st.final₁ p U L (readChain (bytes digests.val))) (IsFinal x'.work.finals.val[p.val]!) ∧
      bytes (x'.work.chains.val[p.val]!).val = chainBytes (readChain (bytes digests.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.verify_first
  have me : x.party.val = st.roles (if p = 0 then 1 else 0) := by
    rw [← role, K.party]; exact congrArg _ (st.roles.apply_symm_apply _).symm
  refine spec_bind (parties_spec hr pu p hp) fun ⟨a, b, c⟩ ⟨ha, _, _⟩ => ?_
  refine spec_bind (proof_stream_spec R K hp a x.party (PState.firstPair p) ha me (by fin_cases p <;> decide)
    (by fin_cases p <;> decide) (by fin_cases p <;> decide)) fun s₁ h₁ => ?_
  refine spec_bind (shape_spec pu p hp) fun sh hsh => ?_
  let g : ℕ → Str64 := fun i => read64 ((bytes digests.val).drop (64 * i))
  have hg (k : ℕ) (hk : k ≤ 6) : upTo g k = (bytes digests.val).take (64 * k) := by
    rw [← blocks_flatMap, upTo]
    refine List.flatMap_congr fun i hi => str64_read64 ?_
    have := List.mem_range.1 hi
    simp [hd]; omega
  set f₁ := flowAt st (PState.firstPair p) p
  let Co : Check.Coins fqReading := ⟨weightsOf H st.sid (g 0), pointsOf H st.sid g,
    Check.drawn fqReading f₁ 0 (offset (shape p).sum 4), 0⟩
  refine spec_bind (C.proves.first_new sh u l Co (given₁ (shape p).sum (Check.drawn fqReading f₁ 0)) (hsh ▸ capped p) hu.2.1
    hl.2.1) fun r hnew => ?_
  rw [hsh] at hnew
  cases r with
  | Err _ => exact absurd hnew.2 (by simp [hu.1, hl.1])
  | Ok V =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, chain_len, room_new]
    have key : nunatak.keygen.Keygen.verify_first_loop ⟨0#usize, nunatak.params.LEVELS⟩ x.sid digests s₁ V
        (alloc.vec.Vec.new U8) true ⦃ W ch ok => ok = true ∧ bytes ch.val = upTo g 5 ∧
          Check.SideAt W.side true (shape p) u.val l.val Co (given₁ (shape p).sum (Check.drawn fqReading f₁ 0)) 5 ⦄ := by
      unfold nunatak.keygen.Keygen.verify_first_loop
      rw [levels_num]
      refine index_loop _ (fun k (y : mldsa.keccak.Stream × nunatak.proof.First nunatak.field.Fq11 U32 ×
          alloc.vec.Vec U8 × Bool) =>
        Mldsa.Gives y.1 f₁ (Check.place fqReading f₁ 0 (Check.used (shape p).sum k)) ∧
        Check.SideAt y.2.1.side true (shape p) u.val l.val Co (given₁ (shape p).sum (Check.drawn fqReading f₁ 0)) k ∧
        bytes y.2.2.1.val = upTo g k ∧ y.2.2.2 = true) _ _ _ _ (by simp) ⟨h₁, hnew.2, rfl, rfl⟩ ?_ ?_
      · rintro i it it' ⟨t₁, W, ch, ok⟩ hi next ⟨g₁, hW, hch, rfl⟩
        have hi : i.val < 5 := hi
        simp only [nunatak.keygen.Keygen.verify_first_loop.body, next, bind_tc_ok, digest_len]
        have lch : ch.val.length = 64 * i.val := by rw [← bytes_length, hch, upTo_length]
        step as ⟨i₁, e₁⟩
        step as ⟨i₂, e₂⟩
        step as ⟨i₃, e₃⟩
        step as ⟨d, hd', ld⟩
        have ld' : d.val.length = 64 := by simp only [Slice.length] at ld; omega
        step as ⟨ch', hch'⟩
        have e' : bytes ch'.val = upTo g (i.val + 1) := by
          rw [upTo_succ, hch', bytes_append, hch, hd', List.slice, bytes_take, bytes_drop, show i₃.val - i₁.val = 64 by omega,
            show i₁.val = 64 * i.val by omega, str64_read64 (by simp [hd]; omega)]
        refine spec_bind (coin_spec (g := g) R C.laws x.sid (alloc.vec.Vec.deref ch') i hi K.sid (by rw [deref_val]; exact e')
          (relations_le p) Co.u0 Co.v0) fun coin ⟨agree, right⟩ => ?_
        refine spec_bind (C.proves.first_level W (shape p) u.val l.val Co i.val coin t₁ f₁ 0 hW agree
          (plenty_flow R st _ p) g₁ rfl) fun ⟨r, W', t₁'⟩ hl => ?_
        cases r with
        | Err _ => exact hl.2.2.elim (fun h => absurd h.1 (by omega)) fun h => absurd h.2.1 right
        | Ok _ =>
          refine spec_bind (show core.result.Result.is_ok _ ⦃ b => b = true ⦄ from (spec_ok _).2 rfl) fun b hb => ?_
          subst hb
          exact (spec_ok _).2 ⟨_, rfl, hl.2.2.2, hl.2.2.1, e', rfl⟩
      · rintro it it' ⟨t₁, W, ch, ok⟩ next ⟨-, hW, hch, rfl⟩
        simp only [nunatak.keygen.Keygen.verify_first_loop.body, next, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, hch, hW⟩
    step with key as ⟨W, ch, ok, yes, hch, hW⟩
    subst yes
    simp only [if_true, digest_len, levels_num]
    have lch : ch.val.length = 320 := by rw [← bytes_length, hch, upTo_length]
    step as ⟨j, hj⟩
    step as ⟨d, hd', ld⟩
    have ld' : d.val.length = 64 := by simp only [Slice.length] at ld; omega
    step as ⟨ch', hch'⟩
    have e' : bytes ch'.val = upTo g 6 := by
      rw [hg 6 le_rfl, hch', bytes_append, hch, hg 5 (by omega), hd', bytes_drop, show j.val = 64 * 5 by omega,
        List.take_append_drop, List.take_of_length_le (by simp [hd])]
    refine spec_bind (last_coin_spec (g := g) R C.laws x.sid (alloc.vec.Vec.deref ch') K.sid (by rw [deref_val]; exact e'))
      fun ρ ⟨cρ, hρ, nn⟩ => ?_
    refine spec_bind (C.proves.first_finish W (shape p) u.val l.val Co f₁ 0 5 ρ hW cρ hρ rfl) fun r hf => ?_
    cases r with
    | Err _ => exact hf.elim (fun h => absurd rfl h.1) fun h => absurd h.2.2 nn
    | Ok y =>
      obtain ⟨-, -, c₁, c₂, hy⟩ := hf
      rw [hu.2.2, hl.2.2] at hy
      simp only [bind_tc_ok]
      refine spec_mono (kept x p pu hp y.1 y.2 ρ ch' (f := (_, _)) c₁ c₂ cρ hy hρ) fun ⟨r, x'⟩ ⟨a, b, c, d⟩ => ?_
      exact ⟨a, b, ⟨_, run_final₁ st p U L g, c⟩, by rw [d, e', upTo_six]; rfl⟩
omit hr job in
theorem Proofs.second_loop (message : Slice U8) (n : Usize) {δ : Str64} {stmt : Dealt ⊕ ModPair} {rest : Bytes}
    (hm : bytes message.val = stmtBytes stmt ++ rest) (hn : n.val = (stmtBytes stmt).length)
    (hrest : rest.length = levelsLength p) (salt) (hsalt : bytes salt.val = str32 (saltAt st p δ)) (chain : alloc.vec.Vec U8)
    (hchain : bytes chain.val = str64 (oracle H (.digest (saltAt st p δ) (.statement st.sid p stmt)))) (s₂)
    (h₂ : Mldsa.Gives s₂ (flowAt st (PState.secondPair p) p) 0) (W₀) {v l : List U32}
    (hnew : Check.SideAt W₀.side false (shape p) v l (secondCoins st p δ stmt rest) (given₂ (shape p).sum (msgsOf p rest)) 0)
    (sizes : Std.Array Usize 5#usize) (hsizes : ∀ k < 5, (sizes.val[k]!).val = 33 * levelCount p k) :
    nunatak.keygen.Keygen.verify_second_loop ⟨0#usize, nunatak.params.LEVELS⟩ x.sid pu message salt chain s₂ W₀ sizes n true
      ⦃ ch W ok => bytes ch.val = upTo (cameAt st p δ stmt rest) 6 ∧ (ok = true ↔ Good p rest 5) ∧ (Good p rest 5 →
        Check.SideAt W.side false (shape p) v l (secondCoins st p δ stmt rest) (given₂ (shape p).sum (msgsOf p rest)) 5) ⦄ := by
  have tot : levelsLength p ≤ 2145 := by rw [levelsLength_eq]; split <;> omega
  have ls : (stmtBytes stmt).length < 2 ^ 16 := by cases stmt <;> simp [stmtBytes]
  have lm : message.val.length = n.val + levelsLength p := by rw [← bytes_length, hm, List.length_append, hn, hrest]
  let g := cameAt st p δ stmt rest
  let Co := secondCoins st p δ stmt rest
  set f₂ := flowAt st (PState.secondPair p) p
  unfold nunatak.keygen.Keygen.verify_second_loop
  rw [levels_num]
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × mldsa.keccak.Stream × nunatak.proof.Second nunatak.field.Fq11 U32 ×
      Usize × Bool) => bytes y.1.val = upTo g (k + 1) ∧ y.2.2.2.1.val = n.val + levelPlace p k ∧
    (y.2.2.2.2 = true ↔ Good p rest k) ∧
    (k < 5 → Mldsa.Gives y.2.1 f₂ 0) ∧
    Check.SideAt y.2.2.1.side false (shape p) v l Co (given₂ (shape p).sum (msgsOf p rest)) (if Good p rest k then k else 6))
    _ _ _ _ (by simp)
    ⟨hchain.trans (by simp [upTo, g, cameAt]), rfl, by simp [Good], fun _ => h₂, by simpa [Good] using hnew⟩ ?_ ?_
  · rintro i it it' ⟨ch, t, W, pos, ok⟩ hi next ⟨hch, hpos, hok, gt, hW⟩
    have hi : i.val < 5 := hi
    dsimp only at hch hpos hok gt hW
    simp only [nunatak.keygen.Keygen.verify_second_loop.body, next, bind_tc_ok]
    have lch : ch.val.length = 64 * (i.val + 1) := by rw [← bytes_length, hch, upTo_length]
    have pl := levelPlace_mono p (show i.val + 1 ≤ 5 by omega)
    have ps := levelPlace_succ p i.val
    have five : levelPlace p 5 = levelsLength p := rfl
    step as ⟨z, hz⟩
    have ez : z.val = 33 * levelCount p i.val := by rw [← hsizes i.val hi, hz, getElem!_pos]
    step as ⟨e, he⟩
    step as ⟨d, hd', ld⟩
    have ed : bytes d.val = levelPart p i.val rest := by
      rw [hd', List.slice, bytes_take, bytes_drop, hm, hpos, hn, ← List.drop_drop, List.drop_left, levelPart]
      congr 1; omega
    have ld' : d.val.length = 33 * levelCount p i.val := by simp only [Slice.length] at ld; omega
    have cnt := levelCount_le p hi
    refine spec_bind (coin_spec (g := g) R C.laws x.sid (alloc.vec.Vec.deref ch) i hi K.sid (by rw [deref_val]; exact hch)
      (relations_le p) Co.u0 Co.v0) fun coin ⟨agree, right⟩ => ?_
    have level := second_step C i.val hi W coin d t hW agree right (plenty_flow R st _ p) (gt hi) rfl ed
    refine spec_bind level fun ⟨r, W', t'⟩ ⟨gt', yes, no, hW'⟩ => ?_
    have isok : core.result.Result.is_ok r ⦃ b => (b = true ↔ r = .Ok ()) ⦄ := by
      cases r <;> simp [core.result.Result.is_ok]
    refine spec_bind isok fun b hb => ?_
    step as ⟨j, hj⟩
    refine spec_bind (named_bytes_spec R salt x.sid pu j d hsalt K.sid (by omega) (by omega) (by omega)) fun o ho => ?_
    have lo : o.val.length = 64 := o.property
    simp only [Std.lift, bind_tc_ok]
    step as ⟨ch', hch'⟩
    step as ⟨z', hz'⟩
    have ez' : z'.val = 33 * levelCount p i.val := by rw [← hsizes i.val hi, hz', getElem!_pos]
    step as ⟨pos', hpos'⟩
    refine ⟨_, rfl, ?_, by dsimp only; omega, ?_, gt', hW'⟩
    · show bytes ch'.val = _
      rw [upTo_succ, hch', bytes_append, hch, Array.val_to_slice, ho, ed, hp, hj]
      rfl
    · show (ok && b) = true ↔ _
      rw [Bool.and_eq_true, hok, hb]
      exact ⟨fun h => (yes h.1).1 h.2, fun h => ⟨fun j hj => h j (by omega), (yes fun j hj => h j (by omega)).2 h⟩⟩
  · rintro it it' ⟨ch, t, W, pos, ok⟩ next ⟨hch, -, hok, -, hW⟩
    simp only [nunatak.keygen.Keygen.verify_second_loop.body, next, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hch, hok, fun h => (if_pos h : (if Good p rest 5 then 5 else 6) = 5) ▸ hW⟩
theorem verify_second_spec (role : st.role = if p = 2 then 1 else 2) (v l : Slice U32) (message : Slice U8) (n : Usize)
    {V L : ℕ → Fq} {δ : Str64} {stmt : Dealt ⊕ ModPair} {rest : Bytes} (hv : Table v.val (16 * (shape p).sum) V)
    (hl : Table l.val (16 * (shape p).length) L) (hm : bytes message.val = stmtBytes stmt ++ rest)
    (hn : n.val = (stmtBytes stmt).length) (hrest : rest.length = levelsLength p)
    (hδ : p ≠ 0 → bytes (x.held.val[(st.roles p).val]!).val = str64 δ) :
    nunatak.keygen.Keygen.verify_second x roles pu v l message n ⦃ r x' => match readLevels p rest with
      | none => r = .Err .Malformed
      | some lv => r = .Ok () ∧ Verified p x x' ∧ Is H own (st.final₂ p V L δ stmt lv) (IsFinal x'.work.finals.val[p.val]!) ∧
          Is H own (st.digestsOf p δ stmt lv) fun g => bytes (x'.work.chains.val[p.val]!).val = chainBytes g ⦄ := by
  unfold nunatak.keygen.Keygen.verify_second
  have me : x.party.val = st.roles (if p = 2 then 1 else 2) := by
    rw [← role, K.party]; exact congrArg _ (st.roles.apply_symm_apply _).symm
  have lm : message.val.length = n.val + levelsLength p := by rw [← bytes_length, hm, List.length_append, hn, hrest]
  refine spec_bind (parties_spec hr pu p hp) fun ⟨a, b, c⟩ ⟨ha, _, _⟩ => ?_
  refine spec_bind (salt_spec R K hp hr job a x.party ha me hδ) fun salt hsalt => ?_
  step as ⟨s₀, h₀, l₀⟩
  have e₀ : bytes s₀.val = stmtBytes stmt := by
    rw [h₀, List.slice, bytes_take, bytes_drop, hm, List.drop_zero, Nat.sub_zero, List.take_left' hn.symm]
  refine spec_bind (start_chain_spec R salt x.sid pu s₀ hsalt K.sid hp e₀) fun chain hchain => ?_
  refine spec_bind (proof_stream_spec R K hp a x.party (PState.secondPair p) ha me (by fin_cases p <;> decide)
    (by fin_cases p <;> decide) (by fin_cases p <;> decide)) fun s₂ h₂ => ?_
  refine spec_bind (shape_spec pu p hp) fun sh hsh => ?_
  refine spec_bind (C.proves.second_new sh v l (secondCoins st p δ stmt rest) (given₂ (shape p).sum (msgsOf p rest))
    (hsh ▸ capped p) hv.2.1 hl.2.1) fun r hnew => ?_
  rw [hsh] at hnew
  cases r with
  | Err _ => exact absurd hnew.2 (by simp [hv.1, hl.1])
  | Ok W₀ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (level_sizes_spec pu p hp) fun sizes hsizes => ?_
    have key := second_loop R C K hp message n hm hn hrest salt hsalt chain hchain s₂ h₂ W₀ hnew.2 sizes hsizes
    step with key as ⟨ch, W, ok, hch, hok, hW⟩
    have rd := readLevels_isSome (p := p) hrest.ge
    cases hlv : readLevels p rest with
    | none =>
      have : ok = false := by rw [← Bool.not_eq_true, hok]; exact fun h => by simpa [hlv] using rd.2 h
      subst this
      simp only [vec_wiped]
      exact (spec_ok _).2 rfl
    | some lv =>
      have good : Good p rest 5 := rd.1 (by simp [hlv])
      obtain rfl := hok.2 good
      have pts : pointsOf H st.sid (cameAt st p δ stmt rest) = pointsOf H st.sid (madeAt st p δ stmt lv) :=
        funext fun k => congrArg Prod.snd (links_congr H _ _ fun j hj => cameAt_eq st δ stmt hlv (by omega))
      have msgs : msgsOf p rest = fun i => seq (lv i) := funext (readVals_levelPart hlv)
      simp only [if_true]
      refine spec_bind (last_coin_spec R C.laws x.sid (alloc.vec.Vec.deref ch) K.sid ((congrArg bytes (deref_val ch)).trans hch))
        fun ρ ⟨cρ, hρ, nn⟩ => ?_
      refine spec_bind (C.proves.second_finish W (shape p) v.val l.val _ _ 5 ρ (hW good) cρ hρ) fun r hf => ?_
      cases r with
      | Err _ => exact hf.elim (fun h => absurd rfl h.1) fun h => absurd h.2.2 nn
      | Ok y =>
        obtain ⟨-, -, c₁, c₂, hy⟩ := hf
        rw [hv.2.2, hl.2.2, msgs] at hy
        dsimp only [secondCoins] at hy
        rw [pts] at hy hρ
        simp only [bind_tc_ok]
        refine spec_mono (kept x p pu hp y.1 y.2 ρ ch (f := (_, _)) c₁ c₂ cρ hy hρ) fun ⟨r, x'⟩ ⟨a, b, c, d⟩ => ?_
        refine ⟨a, b, ⟨_, run_final₂ st p V L δ stmt lv, c⟩, _, run_digestsOf st p δ stmt lv, ?_⟩
        rw [d, hch, upTo_six]
        exact congrArg chainBytes (funext fun j => cameAt_eq st δ stmt hlv (by omega))
omit R K hr job in
theorem final_bytes_spec {f : Final field} (h : IsFinal x.work.finals.val[p.val]! f) :
    nunatak.keygen.Keygen.final_bytes x pu ⦃ out => bytes out.val = finalBytes f ⦄ := by
  unfold nunatak.keygen.Keygen.final_bytes nunatak.keygen.Keygen.final_bytes_loop
  have := p.2
  have l₁ : x.work.finals.val.length = 3 := x.work.finals.property
  have all := h.1
  obtain ⟨m₀, m₁, m₂, hm, -, -, -, rfl⟩ := parts h
  simp only [final_len, bind_tc_ok]
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × Std.Array U8 33#usize) =>
    bytes y.1.val = ([m₀, m₁, m₂].take k).flatMap fun m => fqBytes (fq m)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' ⟨o, b⟩ hi next ho
    have hi : i.val < 3 := hi
    dsimp only at ho
    simp only [nunatak.keygen.Keygen.final_bytes_loop.body, next, bind_tc_ok, Std.lift, Array.to_slice_mut]
    step as ⟨a, ha⟩
    have ea : a = x.work.finals.val[p.val]! := by rw [ha, ← hp, getElem!_pos]
    rw [← ea] at all hm
    have la : a.val.length = 3 := a.property
    step as ⟨y, hy⟩
    refine spec_bind (C.laws.to_bytes y b.to_slice (all y (hy ▸ List.getElem_mem _)) (by simp [fqReading])) fun s hs => ?_
    have ls : s.val.length = 33 := by rw [← bytes_length, hs]; exact fqBytes_length _
    have vs : (b.from_slice s).val = s.val := by simp [ls]
    have lo : o.val.length ≤ 99 := by
      rw [← bytes_length, ho, flatMap_length _ _ 33 fun _ => fqBytes_length _, List.length_take]
      exact Nat.mul_le_mul_left 33 (min_le_right _ _)
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    show bytes o'.val = _
    rw [List.take_add_one, List.flatMap_append, ← ho, ho', bytes_append, Array.val_to_slice, vs, hs, ← hm, hy]
    simp [fqReading, la, hi]
  · rintro it it' ⟨o, b⟩ next ho
    simp only [nunatak.keygen.Keygen.final_bytes_loop.body, next, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho.trans ((by simp : _ = fqBytes (fq m₀) ++ fqBytes (fq m₁) ++ fqBytes (fq m₂)).trans rfl)⟩
omit R K hr job in
theorem agree_spec {f : Final field} (h : IsFinal x.work.finals.val[p.val]! f) (theirs : Slice U8) :
    nunatak.keygen.Keygen.agree x pu theirs ⦃ r => match readFinal (bytes theirs.val) with
      | none => r = .Err .Malformed
      | some g => r = if Passes f g then .Ok () else .Err .Proof ⦄ := by
  unfold nunatak.keygen.Keygen.agree
  have := p.2
  have l₁ : x.work.finals.val.length = 3 := x.work.finals.property
  simp only [final_len, fq_len, bind_tc_ok]
  split
  · rename_i ne
    cases e : readFinal (bytes theirs.val) with
    | none => exact (spec_ok _).2 rfl
    | some g =>
      have := congrArg List.length (readFinal_some e)
      rw [finalBytes_length, bytes_length] at this
      exact absurd ne (by simp [UScalar.eq_equiv, ← this])
  · rename_i eq
    have len : theirs.val.length = 99 := by simpa [UScalar.eq_equiv] using eq
    step as ⟨s₀, h₀, l₀⟩
    refine spec_bind (C.laws.from_bytes s₀ l₀) fun o₀ ⟨e₀, w₀⟩ => ?_
    step as ⟨i, hi⟩
    step as ⟨s₁, h₁, l₁'⟩
    refine spec_bind (C.laws.from_bytes s₁ (by simp only [Slice.length] at l₁'; show _ = 33; omega)) fun o₁ ⟨e₁, w₁⟩ => ?_
    step as ⟨j, hj⟩
    step as ⟨s₂, h₂, l₂⟩
    refine spec_bind (C.laws.from_bytes s₂ (by simp only [Slice.length] at l₂; show _ = 33; omega)) fun o₂ ⟨e₂, w₂⟩ => ?_
    have read : readFinal (bytes theirs.val) = (do pure ((← o₀.map fq, ← o₁.map fq), ← o₂.map fq)) := by
      have a : o₀.map fq = fqRead ((bytes theirs.val).take 33) := e₀.trans (by rw [h₀]; simp [List.slice, bytes_take, fqReading])
      have b : o₁.map fq = fqRead (((bytes theirs.val).drop 33).take 33) := e₁.trans (by
        rw [h₁, List.slice, bytes_take, bytes_drop, show i.val = 66 by omega]; rfl)
      have c : o₂.map fq = fqRead ((bytes theirs.val).drop 66) := e₂.trans (by rw [h₂, bytes_drop, show j.val = 66 by omega]; rfl)
      rw [a, b, c]; rfl
    rw [read]
    cases o₀ with
    | none => exact (spec_ok _).2 rfl
    | some a =>
    cases o₁ with
    | none => exact (spec_ok _).2 rfl
    | some z =>
    cases o₂ with
    | none => exact (spec_ok _).2 rfl
    | some last =>
      refine spec_mono (P₀ := fun r => r = if Engine.Keygen.Passes f ((fq a, fq z), fq last) then core.result.Result.Ok () else
        .Err Abort.Proof) ?_ fun _ h => h
      obtain ⟨m₀, m₁, m₂, hm, c₀, c₁, c₂, rfl⟩ := parts h
      dsimp only
      step as ⟨mine, em⟩
      replace hm : mine.val = [m₀, m₁, m₂] := by rw [← hm, em, ← hp, getElem!_pos]
      have lm : mine.val.length = 3 := mine.property
      step as ⟨y, ey⟩
      step as ⟨n₂, h2⟩
      step as ⟨y₂, ey₂⟩
      obtain rfl : n₂ = m₂ := by simpa [hm] using h2
      subst ey ey₂
      have ne : core.cmp.PartialEq.ne.trait_default nunatak.field.Fq11.Insts.CoreCmpPartialEqFq11 y y₂ ⦃ b =>
          (b = true ↔ fq y ≠ fq y₂) ⦄ := by
        unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        refine spec_bind (Eleven.fq_eq_spec y y₂ (w₂ _ rfl) c₂) fun b hb => (spec_ok _).2 ?_
        rw [ne_eq, ← hb]
        cases b <;> simp
      refine spec_bind ne fun b hb => ?_
      split
      · rename_i yes
        exact (spec_ok _).2 (if_neg fun h => hb.1 yes h.1.symm).symm
      · rename_i no
        have same : fq y₂ = fq y := by by_contra h; exact no (hb.2 (Ne.symm h))
        step as ⟨n₀, h0⟩
        step as ⟨n₁, h1⟩
        obtain rfl : n₀ = m₀ := by simpa [hm] using h0
        obtain rfl : n₁ = m₁ := by simpa [hm] using h1
        refine spec_mono (C.proves.accept n₀ a n₁ z c₀ (w₀ _ rfl) c₁ (w₁ _ rfl)) fun r ⟨yes, no⟩ => ?_
        split
        · rename_i pass; exact yes.2 pass.2
        · rename_i fail; exact no fun h => fail ⟨same, yes.1 h⟩
omit R C K hr job hp in
theorem passes_comm (a b : Final field) : Passes a b ↔ Passes b a := by
  unfold Engine.Keygen.Passes Nunatak.Engine.Check.test
  rw [mul_comm, add_comm, eq_comm]

end Refine.Nunatak.Keygen
