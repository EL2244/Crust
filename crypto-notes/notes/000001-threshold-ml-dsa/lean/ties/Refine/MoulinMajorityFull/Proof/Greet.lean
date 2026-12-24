import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.QuorumCalls
import Refine.MoulinMajorityFull.Proof.StreamHash
import Rust.MoulinMajorityFull.Funs.KeyKemExchange
open Common MoulinMajority
open _root_.Rust moulin_majority_full.key.kem_exchange moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def madeAt (t : MoulinMajority.Task G) (p q : ℕ) : Bool := match t with
  | .keygen _ => true | .batch .. => false | .reshare .. => decide (t.partyList.length ≤ p ∨ t.partyList.length ≤ q)
def madePlaces (t : MoulinMajority.Task G) (p : ℕ) : List ℕ := (List.range (allParties t).length).filter fun q => q ≠ p && madeAt t p q
def partAt (t : MoulinMajority.Task G) (p : ℕ) : Bytes := ((allParties t)[p]?).elim [] t.part
def cut (w k : ℕ) (row : Bytes) : Bytes := (row.drop (w * k)).take w

def capsOf (keyAt : ℕ → Bytes) (g : MoulinMajority.Stream) (start : ℕ) (qs : List ℕ) : List (Bytes × Coins) :=
  qs.zipIdx.map fun (q, k) => X.K.enc (keyAt q) (fix 32 (g.read (start + 32 * k) 32))

def pairBytes (t : MoulinMajority.Task G) (p q : ℕ) (context mine theirs secret : Bytes) (dec : Coins) : Bytes :=
  let c := if p < q then [mine, theirs] else [theirs, mine]
  xor64 (X.prfOf secret "pair" ([partAt t p, partAt t q, context] ++ c))
    (X.prfOf (List.ofFn dec) "pair" ([partAt t q, partAt t p, context] ++ c))

@[step] theorem greet_host_spec (roster : key_share.Committee) (seat : U8) (hostKey : Bytes)
    (hk : key_share.Committee.key roster seat ⦃ s => bytes s.val = hostKey ⦄) :
    key.kem_exchange.host roster seat ⦃ r => r = if X.valid hostKey then core.result.Result.Ok () else core.result.Result.Err (.Failed .KemInput) ⦄ := by
  unfold key.kem_exchange.host
  refine spec_bind hk fun s hs => ?_
  simp only [host.kem_valid, bind_tc_ok, hs]
  split <;> simp_all [moulin_majority_full.check, holds, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem greet_half_spec (sk : Slice U8) (seats : Slice U8 × Slice U8) (context : Array U8 64#usize)
    (capsules : Slice U8 × Slice U8) :
    half sk seats context capsules ⦃ r => bytes r.val = (X.prfOf (bytes sk.val) "pair"
      [bytes seats.1.val, bytes seats.2.val, bytes context.val, bytes capsules.1.val, bytes capsules.2.val]).read 0 64 ⦄ := by
  obtain ⟨a, b⟩ := seats
  obtain ⟨c, d⟩ := capsules
  unfold half
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (prf_spec _ (spells_toStr "pair" (by decide +kernel)) _) fun st hst => ?_
  refine spec_bind ((Opens.at hst).bytes 64#usize (by norm_num)) fun r hr => ?_
  obtain ⟨x, y⟩ := r
  simp only [secret.Secret.new]
  refine (spec_ok _).2 ?_
  rw [show bytes x.val = _ from hr.1]
  simp [parts, Array.make, Array.to_slice]

omit X in
theorem byte_xor (x y : U8) : byte (x ^^^ y) = byte x ^^^ byte y := by
  apply Fin.ext
  simp only [byte, UScalar.val_xor]
  show _ = (x.val ^^^ y.val) % 256
  rw [Nat.mod_eq_of_lt]
  exact Nat.xor_lt_two_pow (n := 8) (by have := x.hBounds; simpa using this) (by have := y.hBounds; simpa using this)
omit X in
theorem pair_key_loop_spec (k o : Std.Array U8 64#usize) :
    pair_key_loop ⟨0#usize, link.PAIR_KEY⟩ k o ⦃ r => ∀ n < 64, r.val[n]! = k.val[n]! ^^^ o.val[n]! ⦄ := by
  unfold pair_key_loop
  have hP : link.PAIR_KEY.val = 64 := by simp [link.PAIR_KEY]
  refine Turns.span_loop (fun x => pair_key_loop.body o x.1 x.2)
    (fun i s => ∀ n < 64, s.val[n]! = if n < i then k.val[n]! ^^^ o.val[n]! else k.val[n]!) _ _ _ k
    (by simp [hP]) (fun n _ => by simp) ?_ ?_
  · intro j it it' s hi e I
    rw [hP] at hi
    unfold pair_key_loop.body
    simp only [Turns.nextOf] at e
    dsimp only
    rw [e]
    simp only [bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step*
    refine ⟨a2, rfl, fun n hn => ?_⟩
    have hs : (↑s : List U8).length = 64 := by simp
    have ho : (↑o : List U8).length = 64 := by simp
    have hx : i2 = i1 ^^^ i := by
      exact UScalar.eq_of_val_eq i2_post
    subst a2_post hx i1_post i_post
    rw [Array.set_val_eq]
    by_cases hn' : n = j.val
    · subst hn'
      have hI := I j.val hi
      rw [if_neg (lt_irrefl _)] at hI
      rw [if_pos (Nat.lt_succ_self _), List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by rw [hs]; exact hi)]
      simp only [Option.getD_some]
      rw [← hI]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hs]; exact hi),
        List.getElem?_eq_getElem (by rw [ho]; exact hi)]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hn'), ← List.getElem!_eq_getElem?_getD, I n hn]
      split_ifs <;> first | rfl | omega
  · intro it it' s e I
    unfold pair_key_loop.body
    simp only [Turns.nextOf] at e
    dsimp only
    rw [e]
    simp only [bind_tc_ok]
    refine ⟨s, rfl, fun n hn => ?_⟩
    simpa [hP, hn] using I n hn

@[step] theorem greet_pair_key_spec (seats : Slice U8 × Slice U8) (lower : Bool) (context : Array U8 64#usize)
    (sent secrets : Slice U8 × Slice U8) :
    pair_key seats lower context sent secrets ⦃ r =>
      let c := if lower then [bytes sent.1.val, bytes sent.2.val] else [bytes sent.2.val, bytes sent.1.val]
      bytes r.val = xor64 (X.prfOf (bytes secrets.1.val) "pair" ([bytes seats.1.val, bytes seats.2.val, bytes context.val] ++ c))
           (X.prfOf (bytes secrets.2.val) "pair" ([bytes seats.2.val, bytes seats.1.val, bytes context.val] ++ c)) ⦄ := by
  obtain ⟨a, b⟩ := seats
  obtain ⟨c, d⟩ := sent
  obtain ⟨s1, s2⟩ := secrets
  unfold pair_key
  have hl : ∀ (z : Std.Array U8 64#usize), (↑z : List U8).length = 64 := fun z => by simp
  cases lower <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok] <;>
  · refine spec_bind (greet_half_spec _ _ context _) fun k hk => ?_
    refine spec_bind (greet_half_spec _ _ context _) fun o ho => ?_
    refine spec_mono (pair_key_loop_spec k o) fun r hr => ?_
    apply List.ext_getElem (by simp [bytes, xor64])
    intro n h1 h2
    have hn : n < 64 := by simpa [bytes] using h1
    have nk : n < (↑k : List U8).length := by rw [hl k]; exact hn
    have no : n < (↑o : List U8).length := by rw [hl o]; exact hn
    have nr : n < (↑r : List U8).length := by rw [hl r]; exact hn
    have e1 := congrArg (·[n]?) hk
    have e2 := congrArg (·[n]?) ho
    simp only [bytes, List.getElem?_map, List.getElem?_eq_getElem nk, List.getElem?_eq_getElem no, Option.map_some,
      Stream.read, List.getElem?_range hn, zero_add] at e1 e2
    simp only [bytes, List.getElem_map, xor64, List.getElem_range]
    have := hr n hn
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem nr, Option.getD_some,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem nk, Option.getD_some,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem no, Option.getD_some] at this
    rw [this, byte_xor, Option.some.inj e1, Option.some.inj e2]
    rfl

@[step] theorem greet_encapsulate_to_spec (hostKey : Slice U8) (fresh : hash.Stream) (g : MoulinMajority.Stream) (start : ℕ)
    (hr : ReadsAt fresh g start) (hn : start + 32 ≤ 2 ^ 25) (capsules secrets : alloc.vec.Vec U8)
    (hl : capsules.val.length + (X.K.enc (bytes hostKey.val) (fix 32 (g.read start 32))).1.length ≤ Usize.max ∧
      secrets.val.length + 32 ≤ Usize.max) :
    encapsulate_to hostKey fresh capsules secrets ⦃ r =>
      ReadsAt r.2.1 g (start + 32) ∧
      if X.valid (bytes hostKey.val) then
        let y := X.K.enc (bytes hostKey.val) (fix 32 (g.read start 32))
        r.1 = true ∧ bytes r.2.2.1.val = bytes capsules.val ++ y.1 ∧ bytes r.2.2.2.val = bytes secrets.val ++ List.ofFn y.2
      else r.1 = false ∧ r.2.2.1 = capsules ∧ r.2.2.2 = secrets ⦄ := by
  unfold encapsulate_to
  refine spec_bind (hr.bytes 32#usize (by simpa using hn)) fun p hp => ?_
  obtain ⟨a, f1⟩ := p
  obtain ⟨ha, hf⟩ := hp
  have hfix : _root_.Rust.fixed 32 a.val = fix 32 (g.read start 32) := by simpa [_root_.Rust.fixed] using congrArg (fix 32) ha
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, host.encapsulate]
  split
  · rename_i hv
    have hlen : (X.K.enc (bytes hostKey.val) (_root_.Rust.fixed 32 a.val)).1.length ≤ Usize.max := by rw [hfix]; omega
    simp only [bind_assoc_eq, bind_tc_ok]
    refine spec_bind (vec_spec _ hlen) fun v hv' => ?_
    have hvl : v.val.length = (X.K.enc (bytes hostKey.val) (fix 32 (g.read start 32))).1.length := by
      rw [← hfix]; simpa [bytes] using congrArg List.length hv'
    step*
    · simp only [Code.deref_val]; omega
    · rw [hfix] at hv'
      refine ⟨by simpa using hf, ?_, ?_⟩
      · rw [ciphertexts1_post]
        simp only [bytes, List.map_append, Code.deref_val] at hv' ⊢
        rw [hv']
      · rw [secrets1_post, s1_post]
        simp only [bytes, List.map_append, Code.to_slice_val] at ⊢
        congr 1
        have := bytes_arr 32#usize (X.K.enc (bytes hostKey.val) (_root_.Rust.fixed 32 a.val)).2
        simp only [bytes] at this
        rw [this]
        congr 2
        rw [hfix]
  · rename_i hv
    simp only [bind_tc_ok]
    refine (spec_ok _).2 (And.intro (by simpa using hf) ?_)
    simp

end Refine.MoulinMajorityFull
