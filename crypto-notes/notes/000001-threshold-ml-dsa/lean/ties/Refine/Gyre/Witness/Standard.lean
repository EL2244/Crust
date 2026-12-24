import Refine.Gyre.Main
import Refine.Gyre.Witness
import Gyre.Party.Witness.Wide
import Fips204.Witness.Main
import Common.Tools.Rounding
/-! # Witnesses and a control for the bound down to FIPS 204 -/
noncomputable section
namespace Refine.Gyre.Witness.Standard
open Common gyre Classical Finset Refine.Gyre
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Bridge
open Fips204 (real ml65 verifyInternal decodeSig encodeSig pkOf matrixFails expandA)
open Refine.Mldsa (used)
set_option maxRecDepth 100000

/-- ML-DSA-87 identities, and a KEM with one key, one ciphertext and the secret 0. It meets the premises, but no record of several
parties is valid under it. `Witness.Run` has a KEM with a key for each seed. -/
def flat : Fixed := ⟨fun _ => zeros 1568, fun _ => True, fun _ _ => some (zeros 1568, zeros 32), fun _ _ => some (zeros 32),
  fun s => (Fips204.keyGen Fips204.ml87 Fips204.real used s).getD (zeros 2592, zeros 4896),
  fun sk m rnd => if sk.length = Fips204.ml87.skLen then
    (Fips204.signInternal Fips204.ml87 Fips204.real used sk m rnd).getD (zeros 4627) else zeros 4627,
  fun vk m σ => Fips204.verifyInternal Fips204.ml87 Fips204.real used vk m σ = some true⟩
theorem z (n : ℕ) : (zeros n).length = n := List.length_replicate
theorem stock : Stock flat := ⟨fun _ => z _, fun _ _ a h => by cases h; exact ⟨z _, z _⟩, fun _ _ a h => by cases h; exact z _,
  fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩
theorem sizes : Bridge.Sizes flat := by
  let _ : gyre.Ext := Refine.Gyre.Witness.calls (oracles flat fun _ => default)
  refine ⟨fun _ => ⟨z _, trivial⟩, fun _ _ _ _ => ⟨_, rfl, z _, z _⟩, fun _ _ _ _ => ⟨_, rfl, z _⟩, fun _ => (stock.sizes _).1, fun s M rnd _ => ?_⟩
  generalize (flat.keygen (List.ofFn s)).2 = sk
  show (if _ then _ else _ : Bytes).length = 4627
  split; swap
  · exact z _
  rcases e : Fips204.signInternal Fips204.ml87 Fips204.real used sk M rnd with _ | σ
  · exact z _
  rw [Fips204.signInternal, Fips204.signMu] at e
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, h⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨j, e1⟩ := attempts_some _ _ e1
  have : ct.length = 64 := by
    unfold Fips204.attempt at e1
    obtain ⟨c, -, e1⟩ := Option.bind_eq_some_iff.1 e1
    dsimp only at e1
    split_ifs at e1
    · cases e1
    · cases e1
    · rw [← (Prod.mk.inj (Option.some.inj (Option.some.inj e1))).1]; exact List.length_ofFn
  obtain rfl := Option.some.inj e
  simp only [Option.getD_some, Fips204.sigEncode, List.length_append, Fips204.hintBitPack_length, List.length_flatMap,
    Fips204.bitPack_length, List.map_const', List.sum_replicate, Vector.length_toList, this]
  decide
def idle : Attacker := fun _ => .ask (.link 9 []) fun _ => .ask (.deliver 0 [1]) fun _ => .ret ([], [], [])
theorem bounded : Bounded (decoded idle) (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) := fun _ => by
  show (Common.Prog.ask (Party.Move.link 9 []) fun _ => .ask (.deliver 0 [1]) fun _ => .ret ([], [], decodeSig [])).Calls _ _ ∧
    (Common.Prog.ask (Party.Move.link 9 []) fun _ => .ask (.deliver 0 [1]) fun _ => .ret ([], [], decodeSig [])).Calls _ _ ∧
    Frames _ (Common.Prog.ask (Party.Move.link 9 []) fun _ => .ask (.deliver 0 [1]) fun _ => .ret ([], [], decodeSig [])) _ ∧
    Frames _ (Common.Prog.ask (Party.Move.link 9 []) fun _ => .ask (.deliver 0 [1]) fun _ => .ret ([], [], decodeSig [])) _
  simp [Common.Prog.Calls, Frames, parsed]
/-- All premises of ToStandard and of WideToStandard but Words64 hold together, at 17 of 25, with a KEM that hides nothing. -/
theorem joint : (∃ X : Party.Table → Ext, ∀ g, Answers (X := X g) (oracles flat g)) ∧ Stock flat ∧
    (∃ e, Premises Bridge.Witness.large flat e (decoded idle) (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) used.tries) ∧
    ∃ e, WidePremises (Bridge.Witness.wideSetup 25 17 8 (2 ^ 21)) flat e (decoded idle) (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) used.tries := by
  obtain ⟨e, he⟩ := encodes Bridge.Witness.large flat
  obtain ⟨e', he'⟩ := encodes (Bridge.Witness.wideSetup 25 17 8 (2 ^ 21)) flat
  obtain ⟨_, -, -, -, -, -, -, -, a, q, m, -⟩ := Bridge.Witness.met
  exact ⟨⟨_, Refine.Gyre.Witness.answers stock⟩, stock,
    ⟨e, he, ⟨by decide, by decide, by decide, by decide⟩, Bridge.Witness.coded, by decide, by decide, sizes, bounded, a, q, m, by decide⟩,
    ⟨e', he', ⟨by decide, by decide, by decide, by decide⟩, Bridge.Witness.codedFor (by norm_num) (by norm_num), by decide, by decide,
      sizes, bounded, a, q, m, by decide⟩⟩
/-- The key under which the game verifies is the field encoded of a Rust key that meets KeyIs. -/
theorem key_bytes (k : finish.Key) (rho : Rho) (t : Vec 6 Fq) (h : KeyIs k rho t) :
    (pkOf false ((rho, Refine.Gyre.E rho), t)).1 = Rust.bytes k.encoded.val := by
  rw [h.encoded]
  have trip := Fips204.pk_trip (p := ml65) (List.ofFn rho) (Fips204.ofVec fun i => ((high t i).val : ℤ)) List.length_ofFn fun i j => by
    simp only [Fips204.ofVec, Fin.getElem_fin, Vector.getElem_ofFn]
    have := (high t (finProdFinEquiv (i, j))).isLt
    constructor <;> omega
  have enc := Fips204.encode_toPK trip.1 default
  show Fips204.pkEncode ml65 _ _ = _
  rw [← enc]
  generalize e : Fips204.pkEncode ml65 (List.ofFn rho) (Fips204.ofVec fun i => ((high t i).val : ℤ)) = pk at trip
  have hr : (fun i : Fin 32 => pk.getD i 0) = rho := funext fun i => by
    rw [← e, Fips204.pkEncode, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  simp only [Fips204.toPK, PK.of, PK.encode_form, hr, trip.2, Fips204.Derived.toVec_ofVec, Int.toNat_natCast]
  congr 2; funext i; exact Nat.mod_eq_of_lt (high _ i).isLt
/-- The adversary with its signature encoded. -/
def encoded (𝒜 : Party.Adversary) : Attacker := fun ids => (fun r => (r.1, r.2.1, encodeSig r.2.2)) <$> 𝒜 ids
theorem complete (ρ : Rho) (t : Vec 6 Fq) (m : Bytes) (σ : Sig) (hA : Refine.Gyre.Ends ρ)
    (hc : (Fips204.sampleInBall ml65 real used σ.ct).isSome)
    (w : Fips204.Fixed.accepted real (.of (ρ, Refine.Gyre.E ρ) t) m σ) :
    verifyInternal ml65 real used (pkOf false ((ρ, Refine.Gyre.E ρ), t)).1 m (encodeSig σ) = some true := by
  obtain ⟨A, hA'⟩ := Option.isSome_iff_exists.1 hA
  have c : ρ ∉ overrun := fun c => by
    rw [Fips204.Derived.expand_G] at hA'
    exact absurd (hA'.symm.trans c) nofun
  rw [same_matrix Main.expands ρ c] at w ⊢
  have v := Fips204.Fixed.accepted_valid w
  obtain ⟨l, e⟩ := Fips204.Derived.decode_of_valid v
  obtain ⟨len, seed, key⟩ := _root_.Gyre.Standard.pk_facts (X := real) (b := used) ρ t
  rw [Fips204.agrees real used _ m _ A (by decide) len (by rw [seed]; exact hA') (by rw [e]; exact hc), key A hA']
  simp only [Fips204.fixed_accepts, Fips204.pure_eq_true]
  refine ⟨l, _, _, _, e, ?_⟩
  rw [← (Fips204.Derived.encode_decode l e).1, Fips204.Derived.decode_encode v]
  exact w
/-- Where ExpandA ends on each seed and SampleInBall on each string of 48 bytes, a win in Party.game is a win on bytes. -/
theorem back (hA : ∀ ρ, Refine.Gyre.Ends ρ) (hc : ∀ ct : Bytes, ct.length = 48 → (Fips204.sampleInBall ml65 real used ct).isSome)
    (p : Engine.Setup) (κ : Fixed) (M : Party.Table → Machine) (NG N : ℕ) (𝒜 : Party.Adversary) :
    Party.game p κ M Refine.Gyre.H Refine.Gyre.E NG N 𝒜 ≤ onBytes p κ M NG N (encoded 𝒜) := by
  let run : Common.Prog Empty (fun _ => Unit) ((g : Party.Table) × (Bytes × Bytes × Sig) × Party.State (M g)) := do
    let g ← sample (unif Party.Table); let ids ← sample (unif (Fin p.N → Party.Seed)); let links ← sample (unif (Fin p.N → Party.Seed))
    (fun r => ⟨g, r⟩) <$> (𝒜 ((upTo p.N).map fun i => if Honest p i then (Party.identity p κ ids i []).vk else [])).serve
      (answer p κ g (M g) ids links) ⟨[], none, [], [], []⟩
  let win (V : Party.Sharing → Bytes → Sig → Prop) (r : (g : Party.Table) × (Bytes × Bytes × Sig) × Party.State (M g)) : Prop :=
    match r.2.2.disk.find? fun x => ((M r.1).sharing x.2).name = r.2.1.1 with
    | some h => let k := (M r.1).sharing h.2
      V k r.2.1.2.1 r.2.1.2.2 ∧ #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), r.2.1.2.1) ∈ r.2.2.approved} < p.T ∧
        r.2.2.born.length ≤ NG ∧ (r.2.2.opened.map (·.2.2.2)).sum ≤ N
    | none => False
  have e1 : onBytes p κ M NG N (encoded 𝒜) = Env.closed.Pr (win (fun k m s =>
      verifyInternal ml65 real used (pkOf false ((k.rho, Refine.Gyre.E k.rho), k.t)).1 m (encodeSig s) = some true) <$> run) := by
    unfold onBytes
    simp only [run, encoded, serve_map, _root_.map_bind, Functor.map_map, bind_map_left]
    generalize unif Party.Table = d
    refine congrArg Env.closed.Pr (bind_congr fun g => bind_congr fun ids => bind_congr fun links => ?_)
    rw [← bind_pure_comp]
    refine bind_congr fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
    simp only [win]
    cases List.find? _ s.disk <;> rfl
  have e2 : Party.game p κ M Refine.Gyre.H Refine.Gyre.E NG N 𝒜 = Env.closed.Pr (win (fun k m s =>
      Fips204.Fixed.accepted real (.of (k.rho, Refine.Gyre.E k.rho) k.t) m s) <$> run) := by
    unfold Party.game
    simp only [run, _root_.map_bind, Functor.map_map]
    generalize unif Party.Table = d
    refine congrArg Env.closed.Pr (bind_congr fun g => bind_congr fun ids => bind_congr fun links => ?_)
    rw [← bind_pure_comp]
    refine bind_congr fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
    simp only [win]
    cases List.find? _ s.disk <;> rfl
  rw [e1, e2]
  refine Env.pr_mono_map _ _ fun r _ w => ?_
  simp only [win] at w ⊢
  split at w
  · exact ⟨complete _ _ _ _ (hA _) (hc _ (Fips204.Fixed.accepted_valid w.1).1) w.1, w.2⟩
  · exact w
/-- So the code wins on bytes wherever the specification does, so failure of the code does not empty the left side. -/
theorem spec_le_code (hA : ∀ ρ, Refine.Gyre.Ends ρ) (hc : ∀ ct : Bytes, ct.length = 48 → (Fips204.sampleInBall ml65 real used ct).isSome)
    (w : Words64) (p : Engine.Setup) (κ : Fixed) (X : Party.Table → Ext) (wide : Bool) (NG N : ℕ) (𝒜 : Attacker)
    (h1 : p.N ≤ 128) (h2 : Stock κ) (h3 : ∀ g, Answers (X := X g) (oracles κ g)) :
    onBytes p κ (fun g => machine (oracles κ g) Refine.Gyre.H Refine.Gyre.E Refine.Gyre.Ends wide) NG N 𝒜 ≤
      onBytes p κ (fun g => @code (X g) (oracles κ g) wide) NG N (encoded (decoded 𝒜)) :=
  (onBytes_le Main.expands p κ _ NG N 𝒜).trans
    ((Main.played w p κ X wide NG N _ h1 h2 h3).symm.trans_le (back hA hc p κ _ NG N _))
/-- The verifier's test in the rule for winning can hold at the real hashes, by a published vector. -/
theorem verifies : ∃ (rho : Rho) (t : Vec 6 Fq) (m sig : Bytes),
    verifyInternal ml65 real used (pkOf false ((rho, Refine.Gyre.E rho), t)).1 m sig = some true := by
  have h := Fips204.Witness.accepts_published.2.1
  unfold Fips204.Witness.VerifyCase.Gives at h
  generalize Fips204.Witness.verify65.pk = pk at h
  generalize Fips204.Witness.verify65.msg = M at h
  generalize Fips204.Witness.verify65.sig = s at h
  generalize Fips204.Witness.verify65.ctx = ctx at h
  have h := (Fips204.Main.monotone ml65 real pk M s ctx []).2.2.1 .least used (by unfold Fips204.Bound.Le; decide) _ h
  replace h : Fips204.verify ml65 real used pk M s ctx = some (some true) := h
  unfold Fips204.verify at h
  split_ifs at h
  · cases h
  obtain ⟨v, h, e⟩ := Option.map_eq_some_iff.1 h
  obtain rfl := Option.some.inj e
  have len : pk.length = 1952 := by
    by_contra c
    rw [verifyInternal, Fips204.verifyMu_eq, if_pos (Or.inl (show pk.length ≠ ml65.pkLen from c))] at h
    cases h
  let k := Fips204.toPK pk default
  refine ⟨k.rho, scaleUp k.t1, Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ M, s, ?_⟩
  have trip := Fips204.pk_trip (p := ml65) (List.ofFn k.rho) (Fips204.ofVec fun i => ((k.t1 i).val : ℤ)) List.length_ofFn fun i j => by
    simp only [Fips204.ofVec, Fin.getElem_fin, Vector.getElem_ofFn]
    have := (k.t1 (finProdFinEquiv (i, j))).isLt
    constructor <;> omega
  have : (pkOf false ((k.rho, Refine.Gyre.E k.rho), scaleUp k.t1)).1 = pk := by
    show Fips204.pkEncode ml65 _ (Fips204.ofVec fun i => ((high (scaleUp k.t1) i).val : ℤ)) = _
    rw [Common.LowBits.high_scaleUp, ← Fips204.encode_toPK trip.1 default, ← Fips204.encode_toPK len default]
    generalize e : Fips204.pkEncode ml65 (List.ofFn k.rho) (Fips204.ofVec fun i => ((k.t1 i).val : ℤ)) = pk' at trip
    have hr : (fun i : Fin 32 => pk'.getD i 0) = k.rho := funext fun i => by
      rw [← e, Fips204.pkEncode, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
        List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    show (Fips204.toPK pk' default).encode = k.encode
    simp only [Fips204.toPK, PK.encode_form, hr, trip.2, Fips204.Derived.toVec_ofVec, Int.toNat_natCast]
    congr 2; funext i; exact Nat.mod_eq_of_lt (k.t1 i).isLt
  rw [this]; exact h
/-- The bounds of the code lie in the range that the header of Gyre.Standard names. -/
theorem range_ok : Fips204.Bound.least.Le used ∧ used.ball ≤ 256 ∧ used.tries ≤ 13107 := by unfold Fips204.Bound.Le; decide
theorem tell_le {β : Type} (r i : Common.Prog Empty (fun _ => Unit) β) (D) : Common.tell Env.closed r i D ≤ 1 := by
  unfold Common.tell; linarith [Env.pr_le_one Env.closed (r >>= D), Env.pr_nonneg Env.closed (i >>= D)]
/-- Control: with no probes the term for forging alone is at least 1 for up to 8 attempts, so the bound is void there. -/
theorem void (pre S B) (N : ℕ) (h : N ≤ 8) : 1 ≤ _root_.Gyre.Standard.forging real used pre S 0 false B N := by
  have adv (F) : Fips204.Fixed.advantage real used false false F (N + 0) ≤ 3 + N := by
    unfold Fips204.Fixed.advantage
    have s : ∑ j ∈ range (N + 0), prg Env.closed (fun rho'' : Dig => pure (Fips204.Fixed.masks real used (List.ofFn rho'')))
        (Fips204.Fixed.uniformMasks used) (Fips204.Fixed.maskD real used false false F j) ≤ ∑ j ∈ range (N + 0), (1 : ℝ) :=
      sum_le_sum fun _ _ => tell_le _ _ _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at s
    have key {a b c d : ℝ} (i : a ≤ 1) (j : b ≤ 1) (k : c ≤ 1) (l : d ≤ (N + 0 : ℕ)) : a + b + c + d ≤ 3 + N := by
      rw [Nat.add_zero] at l; linarith
    refine key (tell_le _ _ _) (tell_le _ _ _) ?_ s
    unfold prf
    exact (sub_le_self _ (Env.pr_nonneg _ _)).trans (Env.pr_le_one _ _)
  unfold _root_.Gyre.Standard.forging _root_.Gyre.Standard.derived _root_.Gyre.Standard.low
  have c : LowBits.cone 0 = 12 := by simp [LowBits.cone]
  have hN : (N : ℝ) ≤ 8 := by exact_mod_cast h
  have key {a b c d e f g i : ℝ} (p1 : 0 ≤ a) (p2 : b ≤ 3 + N) (p3 : 0 ≤ c) (p4 : 0 ≤ d) (p5 : 0 ≤ e) (p6 : 0 ≤ f) (p7 : g = 12) (p8 : 0 ≤ i) :
      1 ≤ a + (-b + c + d + e) + (f + g + i) := by linarith
  exact key (Env.pr_nonneg _ _) (adv _) (by positivity) ENNReal.toReal_nonneg (Env.pr_nonneg _ _) (Env.pr_nonneg _ _) c (by positivity)
end Refine.Gyre.Witness.Standard
