import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Final.LazyNear
import Sylvanite.Proof.Math.Final.Same
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Proof.Math.Final.AvoidNizk
/-! The function that `lazyRead` computes agrees, for the protocol, with the typed function. -/
namespace Sylvanite
open _root_.Sylvanite.Comp Suite Seeding Bridge Hash Nizk

namespace Final

/-- `O` on the strings in use, zero elsewhere. -/
def mask (O : Bytes → Block) (b : Bytes) : Block := if Used b then O b else 0

variable (O : Bytes → Block)

theorem eval_askUsed (b) : (askUsed b).eval (R := RB Bytes Block) O = PMF.pure (mask O b) := by
  unfold askUsed mask; split <;> rfl

theorem eval_askBlocks (s n) : (askBlocks s n).eval (R := RB Bytes Block) O =
    PMF.pure fun j => if j < n then mask O (s j) else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [askBlocks, Comp.eval_bind, ih, PMF.pure_bind, Comp.eval_map, eval_askUsed, PMF.pure_map]
    congr 1; funext j
    rcases eq_or_ne j n with rfl | e
    · simp
    · simp only [Function.update_of_ne e]; exact if_congr (by omega) rfl rfl

/-- The string of block `j` of the stream of a nonce. -/
abbrev nonceAt (dom : ℕ) (h : Digest) (n j : ℕ) : Bytes :=
  streamIn (tag (dom + 6) 0) h (BitVec.ofNat 64 n) (BitVec.ofNat 64 j)

def nonceFn (B dom g : ℕ) (h : Digest) (n : ℕ) : Raw B := fun _ j =>
  Function.update (if Sampler.low g (mask O (nonceAt dom h n 0) 0) = 0 then
    fun j => if j < num(nonceBlocks) then mask O (nonceAt dom h n j) else 0 else 0) 0 (mask O (nonceAt dom h n 0)) j

theorem eval_askNonce (B dom g h n) : (askNonce B dom g h n).eval (R := RB Bytes Block) O =
    PMF.pure (nonceFn O B dom g h n) := by
  simp only [askNonce, Comp.eval_bind, eval_askUsed, PMF.pure_bind]
  unfold nonceFn
  split
  · rw [Comp.eval_bind, eval_askBlocks, PMF.pure_bind]; rfl
  · rw [Comp.eval_bind]; exact PMF.pure_bind ..

/-- The grinding test and the positions are those of the full stream. -/
theorem nonceFn_near {B dom g logN l h n} (hB : B ≠ 0) (hl : l ≤ num(17 * nonceBlocks / 256)) {x : Raw B}
    (hx : ∀ j : Fin B, x 0 j = O (nonceAt dom h n j) ∧ Used (nonceAt dom h n j)) :
    Raw.grind g (nonceFn O B dom g h n) = x.grind g ∧
      Raw.pos g logN l (nonceFn O B dom g h n) = x.pos g logN l := by
  have m : ∀ j : Fin B, mask O (nonceAt dom h n j) = x 0 j := fun j =>
    (if_pos (hx j).2).trans (hx j).1.symm
  have m0 := m ⟨0, Nat.pos_of_ne_zero hB⟩
  have e0 : (nonceFn O B dom g h n).stream 0 0 = x.stream 0 0 := by
    simp only [Raw.stream, Hash.flat, Sampler.extend, Nat.zero_div, dif_pos (Nat.pos_of_ne_zero hB),
      nonceFn, Function.update_self, m0]
  refine ⟨by rw [Raw.grind, e0]; rfl, ?_⟩
  have x0 : x.stream 0 0 = mask O (nonceAt dom h n 0) 0 := by
    simp only [Raw.stream, Hash.flat, Sampler.extend, Nat.zero_div, dif_pos (Nat.pos_of_ne_zero hB), m0]
    rfl
  by_cases c : Sampler.low g (mask O (nonceAt dom h n 0) 0) = 0
  · refine (Sampler.reads_queries g logN l).run_congr fun i hi => ?_
    have : i / 17 < num(nonceBlocks) := by simp only [Sampler.cap] at hi; omega
    simp only [Raw.stream, Hash.flat, Sampler.extend]
    split
    · rename_i hb
      rw [← m ⟨_, hb⟩, nonceFn, if_pos c]
      rcases eq_or_ne (i / 17) 0 with e | e
      · simp only [e, Function.update_self]
      · simp only [Function.update_of_ne e, if_pos this]
    · rfl
  · simp only [Raw.pos, Sampler.queries, Sampler.run, e0, x0, if_neg c]

/-- The calls of a proof system: digests and challenges from the masked function, nonces from
`nonceFn`. -/
theorem wire_near {St Msg Leaf : Type} [Countable St] [Countable Msg] [Countable Leaf]
    {w : Wire St Msg Leaf} (hw : w.Inj) {B g logN l : ℕ} [NeZero B] (hB : B ≤ 2 ^ 64) (hl : l ≤ num(17 * nonceBlocks / 256))
    (hst : ∀ s, (w.st s).isSome) (hu : ∀ x b, w.str (B := B) x = some b → Used b)
    {H : ∀ q, Ans St Msg Leaf Digest (Raw B) q}
    (h1 : ∀ q, H (.inl q) = (Wire.bridge hw B).typedFn (mask O) (.inl q))
    (h2 : ∀ i h, H (.inr (.chal i h)) = (Wire.bridge hw B).typedFn (mask O) (.inr (.chal i h)))
    (h3 : ∀ h n, H (.inr (.query h n)) = nonceFn O B w.dom g h n) :
    Near (Raw.grind g) (Raw.pos g logN l) (fun i m => (w.msg i m).isSome) (fnOracle H)
      (fnOracle ((Wire.bridge hw B).typedFn O)) := by
  have key : ∀ q, (∀ i, (w.str (B := B) ⟨q, i⟩).isSome) →
      (Wire.bridge hw B).typedFn (mask O) q = (Wire.bridge hw B).typedFn O q := fun q e => by
    unfold typedFn; congr 2; funext i
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (e i)
    refine if_pos ?_
    change Used ((w.str (B := B) ⟨q, i⟩).getD _)
    rw [hb]; exact hu _ _ hb
  have lt : ∀ j : Fin B, j.val < 2 ^ 64 := fun j => j.2.trans_le hB
  refine ⟨fun s => (h1 _).trans (key _ fun _ => ?_), fun a b => (h1 _).trans (key _ fun _ => rfl),
    fun i hi v => (h1 _).trans (key _ fun _ => ?_), fun i hi a b => (h1 _).trans (key _ fun _ => ?_),
    fun i hi h m e => (h1 _).trans (key _ fun _ => ?_), fun i hi h => (h2 ..).trans (key _ fun j => ?_),
    fun h n hn => ?_⟩
  · simpa [Wire.str, Wire.hashStr] using hst s
  · simp only [Wire.str, Wire.hashStr, if_pos hi]; rfl
  · simp only [Wire.str, Wire.hashStr, if_pos hi]; rfl
  · simpa only [Wire.str, Wire.hashStr, if_pos hi, Option.isSome_map] using e
  · simp only [Wire.str, Wire.xofStr]; rw [if_pos ⟨hi, lt _⟩]; rfl
  · rw [show (fnOracle H).xof (.query h n) = _ from h3 h n]
    refine nonceFn_near O (NeZero.ne B) hl fun j => ?_
    have e : w.str (B := B) ⟨.inr (.query h n), (0, j)⟩ = some (nonceAt w.dom h n j) :=
      if_pos ⟨hn, lt _, rfl⟩
    refine ⟨?_, hu _ _ e⟩
    change O ((w.str (B := B) ⟨.inr (.query h n), (0, j)⟩).getD _) = _
    rw [e]; rfl

theorem same_prove {St Wit Coins Msg Part Leaf X : Type} {P : Iop St Wit Coins Msg Part Leaf X} {enc}
    {H H'} (h : Near P.grind P.pos enc (fnOracle H) (fnOracle H')) (hf : P.Fit enc) (st w k) :
    SameLaw H H' (P.prove romOracle st w k) := by
  have r : ∀ H, Oracle.Rel (simEval H) romOracle (fnOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X) H) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  exact ((r H).prove P st w k).trans
    ((congrArg (fun o => PMF.pure (Id.run o)) (h.prove hf st w k)).trans ((r H').prove P st w k).symm)

theorem same_verify {St Wit Coins Msg Part Leaf X : Type} {P : Iop St Wit Coins Msg Part Leaf X} {enc}
    {H H'} (h : Near P.grind P.pos enc (fnOracle H) (fnOracle H')) (hf : P.Fit enc) (st)
    {π : Proof Msg Part Digest} (hl : π.msgs.length = P.n)
    (hm : ∀ i m, π.msgs[i]? = some m → enc i m) (hn : π.nonce < 2 ^ 32) :
    SameLaw H H' (P.verify romOracle st π) := by
  have r : ∀ H, Oracle.Rel (simEval H) romOracle (fnOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X) H) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  exact ((r H).verify P st π).trans ((congrArg (fun o => PMF.pure (Id.run o))
    (h.verify hf st hl hm hn)).trans ((r H').verify P st π).symm)

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
  (β : Bridge Bytes Block (C.seeding (proofs C.hashes c k)).Q (C.seeding (proofs C.hashes c k)).R)

/-- What `lazyRead` returns under `O`. -/
noncomputable def lazyFn : ∀ q : TQ C (proofs C.hashes c k), TR C (proofs C.hashes c k) q
  | .inl b => O b
  | .inr (.inl (.inr (.inl (.inr (.query h n))))) => nonceFn O c.B (domOf C 0x40) c.g h n
  | .inr (.inl (.inr (.inr (.inr (.query h n))))) => nonceFn O k.B (domOf C 0x80) k.g h n
  | .inr q => β.typedFn (mask O) q

theorem eval_lazyRead (q) :
    (lazyRead β q).eval (R := RB Bytes Block) O = PMF.pure (lazyFn O β q) := by
  have r : ∀ q, ((β.read q).subst askUsed).eval (R := RB Bytes Block) O =
      PMF.pure (β.typedFn (mask O) q) := fun q =>
    (eval_subst_of (H := mask O) O _ (eval_askUsed O) _).trans (eval_of_val (β.val_read _ q))
  rcases q with _ | (_ | (_ | _ | _) | (_ | _ | _)) | _
  any_goals exact r _
  · rfl
  all_goals exact eval_askNonce ..

/-- Key proofs that have a short encoding. -/
def ShortPk (C : Consts P) (k : KeyCfg P) (π : (k.sys C.hashes).Proof) : Prop :=
  (C.pkCodec k).Wf k.l π ∧ ((C.pkCodec k).words π).length < 2 ^ 17

open Consts in
open Classical in
theorem lazy_near (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k) :
    (C.seeded c k).Near ((C.clCodec c).Wf c.l) (ShortPk C k)
      (fun q => lazyFn O (bridge h (proofBytes h f)) (.inr q))
      ((bridge h (proofBytes h f)).typedFn O) := by
  have := countable_of_st (fun _ => rfl) (stCl_inj h)
  have := countable_of_st (fun _ => rfl) (stPk_inj h)
  have : NeZero c.B := ⟨f.Bc⟩
  have : NeZero k.B := ⟨f.Bk⟩
  have ncl := wire_near O (clCodec_ok h f).inj (g := c.g) (logN := c.logN) z.cl.1 z.cl.2.1
    (fun _ => rfl) (fun _ _ => used_cl h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have npk := wire_near O (pkCodec_ok h f).inj (g := k.g) (logN := k.logD) z.pk.1 z.pk.2.1
    (fun _ => rfl) (fun _ _ => used_pk h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inr q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have fcl : ∀ key, ((c.tail C.hashes).iop.comap (·, key)).Fit
      fun i m => ((C.clCodec c).msg i m).isSome := fun key =>
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.cl.2.2.1),
      show c.μ + 3 ≤ _ by have := z.cl.2.2.2; omega, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r⟩
  have fpk : ∀ A, ((k.tail C.hashes).iop.comap (·, A)).Fit
      fun i m => ((C.pkCodec k).msg i m).isSome := fun A =>
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.pk.2.2), show 3 ≤ _ by decide, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailB.msg_isSome (k.tail C.hashes) rfl k.bits (st, A) W r⟩
  refine ⟨fun q e => ?_, fun q e => ?_, fun st K π w => ?_, fun st K w m r => same_prove ncl (fcl K) .., 
    fun st K w m => (SameLaw.coin _).bind fun _ => same_prove ncl (fcl K) .., fun st A π w => ?_,
    fun st A w m r => same_prove npk (fpk A) .., fun pk A w m r G π e => ?_⟩
  · have u : ∀ i, (∀ kid t, (⟨q, i⟩ : Σ q, C.HI _ q) ≠ ⟨.ht kid t, none⟩) →
        mask O (C.hEnc _ (proofBytes h f).w ⟨q, i⟩) = O (C.hEnc _ (proofBytes h f).w ⟨q, i⟩) :=
      fun i hi => if_pos (used_hEnc h s _ (fun pk π _ e' => e pk π (congrArg Sigma.fst e')) hi)
    have g := fun e : ∀ i kid t, (⟨q, i⟩ : Σ q, C.HI _ q) ≠ ⟨.ht kid t, none⟩ => congrArg (fun x => ((hBridge _ h (proofBytes h f).hw).split q x).1)
      (funext fun i => u i (e i))
    cases q with
    | ht kid t =>
      funext b j
      exact congrArg (fun x : Block => (blockSplit 12 5 rfl fun _ => x).1) (u (some (b, j)) nofun)
    | kid pk π => exact absurd rfl (e _ _)
    | _ => exact g fun _ => nofun
  · exact congrArg (fun x => ((xBridge _ h (proofBytes h f).hw).split q x).1) (funext fun i =>
      if_pos (used_xEnc h s ⟨q, i⟩ fun π _ e' => (e π (congrArg Sigma.fst e')).2))
  · change SameLaw _ _ (if π.msgs.length = _ then _ else _)
    erw [if_pos w.len]; exact same_verify ncl (fcl K) _ w.len w.msg w.nonce
  · change SameLaw _ _ (if π.msgs.length = _ then _ else _)
    erw [if_pos w.1.len]; exact same_verify npk (fpk A) _ w.1.len w.1.msg w.1.nonce
  · have := pk_prove_short h f s (H := G) (pk := pk) (A := A) (w := w) (m := m) (π := π) 
      ((PMF.mem_support_bind_iff _ _ _).2 ⟨r, PMF.mem_support_uniformOfFintype _, e⟩)
    exact ⟨this.1, by have := this.2; omega⟩

end Final

namespace Suites
open Final Nizk
protected theorem _root_.Sylvanite.SuiteId.setting_lens (s : SuiteId) : s.setting.Lens :=
  ⟨fun _ _ _ _ e => Consts.cut_of_lt (Consts.cut_pk s.fits s.proofFits s.small e).1,
    fun _ _ _ _ _ _ e => Consts.cut_of_lt (Consts.cut_dummy s.fits s.proofFits s.small e).1⟩
end Suites
end Sylvanite
