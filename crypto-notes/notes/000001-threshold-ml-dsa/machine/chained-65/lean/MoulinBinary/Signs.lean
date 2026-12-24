import MoulinBinary.End
import Honest.BSigns
import Processor.Run
/-! The other direction of assembles: where the program returns a signature, both binaries return it. A binary that refuses all fails
the claim Returns. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open Threshold.Lang Threshold.Num Threshold.JCode Threshold.Code Classical
theorem makee_mute (O : Oracle) (inp msg : Vec) : j_makee.Gives O [#[], #[], inp, msg, #[], #[]] (· = [.reply [] []]) := by
  vc_start
  vc_step 1
  · vc
    rfl
  · exact absurd (by decide) hc
end Threshold.JPf
namespace Threshold.Moulin.Hon.Bin
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical Sig.Assemble
open Processor (Binary Caller moulin)
open On (ran_of asm_carried tied_at)

/-- **The binaries return the reply of the program.** -/
theorem asm_same (i : Bool) {inp msg σ : Bytes} (h : marks keccakOracle JCode.j_asm [[], [], inp, msg, [], []] = [.reply σ []]) :
    Ran (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply σ []]) :=
  ran_of (asm_carried i).1 (fun _ => rfl) h (by rw [h]; simp)
/-- The input of Assemble: key, offset, rounded commitment and response. -/
def asmBytes (k : Key) (κ : Nat) (wt : Nat → Nat → Int) (z : Nat → Fq) : Bytes :=
  k.pk ++ le 2 κ ++ (tab 1536 fun n => le 2 (wt (n / 256) (n % 256)).toNat).flatten ++ encQ (tab 1280 z)
/-- If the tests hold, B returns a string that is not empty, and the verifier accepts it or runs out of a stream. -/
def Returns (B : Binary Unit) : Prop := ∀ o, Tied keccakOracle o → ∀ (k : Key) (M : Bytes) (wt : Nat → Nat → Int) (κ : Nat) (z : Nat → Fq),
  (∀ i j, 0 ≤ wt i j ∧ wt i j < 16384) → κ < 8192 → Tests (o.E.xa k.ρ) k wt κ (chalAt o k M wt κ) z →
  ∃ σ, σ ≠ [] ∧ Ran B (fun _ => JCode.j_asm) () [[], [], asmBytes k κ wt z, M, [], []] (· = [.reply σ []]) ∧
    (Gives keccakOracle (Fips.verify k.pk M σ) (some true) ∨ Gives keccakOracle (Fips.verify k.pk M σ) none)
/-- **A response that passes the tests gives a reply on both binaries**, which the verifier accepts unless it runs out of a stream. -/
theorem asm_returns (i : Bool) : Returns (moulin (fun _ : Unit => JCode.j_asm) i) := fun o hO k M wt κ z hw hκ T =>
  let ⟨σ, a, b, _, d⟩ := asm_core hO k M wt hw hκ rfl z
  ⟨σ, b T, asm_same i a, d.resolve_left (b T)⟩
/-- With full rows of ExpandA and a challenge of 49 places, the verifier accepts it. -/
theorem asm_returns_valid (i : Bool) {o : Ops} (hO : Tied keccakOracle o) (k : Key) (M : Bytes) (wt : Nat → Nat → Int)
    (hw : ∀ i j, 0 ≤ wt i j ∧ wt i j < 16384) {κ : Nat} (hκ : κ < 8192) {c : Sig.NP Int} (hc : chalAt o k M wt κ = c) (z : Nat → Fq)
    (hA : ∀ a ∈ Orc.rowsOf keccakOracle (rhoBytes k.ρ), 256 ≤ a.length) (hτ : Sig.IsChallenge 49 c) (T : Tests (o.E.xa k.ρ) k wt κ c z) :
    ∃ σ, σ ≠ [] ∧ Ran (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) () [[], [], asmBytes k κ wt z, M, [], []] (· = [.reply σ []]) ∧
      Gives keccakOracle (Fips.verify k.pk M σ) (some true) :=
  let ⟨σ, a, b, d⟩ := asm_true hO k M wt hw hκ hc z hA hτ
  ⟨σ, b T, asm_same i a, d (b T)⟩

/-- As SignsC, under Keccak, with the binary B in the place of Assemble. -/
def SignsOn (B : Binary Unit) : Prop := ∀ W h o J k x d a wh un old (l : List (List Nat × Bytes)) (I : List Nat) (M : Bytes) L g, let O := keccakOracle; Set O W h o J →
  let U := setup W h; let R := U.par J.C.hd; let rs := (J.run O W o U 20).2; let t := l.length; let P := J.C.after o U l
  (∀ r ∈ l, Shape r.1 ∧ IsBytes r.2) → Ready o U J.C.hd k x d a rs wh un old t P → t < 255 → Shape I → (∀ c ∈ I, c ∈ un) →
  M.head? ≠ some 255 → IsBytes M →
  let s := phaseC O o R rs t I M (J.after O W o U l); let ψ := psiOf o R rs I M s.m1; let A := o.E.xa k.ρ
  evalH o.H (picksOf o.E A R rs.cs wh (evalH o.H (muProg k M)) ψ I) = some L →
  selected x d (withKits I (R.kits rs.cs I) L) = some g → ¬ Stray o R I d P s.m3 (some g) →
  let c := L.getD g 0; let e := (nonces I).getD (g / 2) 0; let wt := wtAt o R k rs wh I ψ g; let κ := offsetOf o k M wt c
  let zz := zOf (polyQ (response o R rs I ψ s.m3 g) 0) (fun _ => 0) κ
  (∀ B, Gives O (Fips.expandA (rhoBytes k.ρ)) B → ∀ r ∈ B, 256 ≤ r.length) → ShortZ zz →
  Sig.Encode.weight (hOf A (high1 k) (toq c) zz (w1Of A wt κ)) ≤ 55 →
  (∀ i, i < 6 → ∀ j, j < 256 → (Sig.cmod (coef (toq c * low0 k i -
    (polyQ (fun n => a.q (2816 * e + n) + ypub R rs.cs rs.h e n) 0 (5 + i) + toq c * polysQ x (5 + i))) j) 8380417).natAbs ≤ 261120) →
  chalIxOf o R I s.m3 = some g ∧ ∃ σ, σ ≠ [] ∧ Ran B (fun _ => JCode.j_asm) () [[], [], asmIn o R k rs wh I M ψ s.m3 g c, M, [], []] (· = [.reply σ []]) ∧
    Gives O (Fips.verify k.pk M σ) (some true)
theorem accepted_ne {O : Oracle} {pk M σ : Bytes} (h : Gives O (Fips.verify pk M σ) (some true)) : σ ≠ [] := by
  rintro rfl
  rw [Orc.verify_eq, if_pos (by simp)] at h
  cases h
attribute [local irreducible] session Job.run phase phaseC Job.after Crew.after in
/-- **After an honest phase both binaries return the signature.** -/
theorem asm_signs (i : Bool) : SignsOn (moulin (fun _ : Unit => JCode.j_asm) i) := by
  intro W h o J k x d a wh un old l I M L g O S
  have Q := honest_signs O W h o J k x d a wh un old l I M L g S
  dsimp only at Q ⊢
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨a, σ, b, c⟩ := Q h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨a, σ, accepted_ne c, asm_same i b, c⟩

/-- For t = 0: the response that cancels the offset 0, and the commitment that cancels its columns of A. -/
noncomputable def zeroResp (n : Nat) : Fq := (-(offset 0 (n / 256))).coeff (n % 256)
noncomputable def zeroComm (A : Mat) (i j : Nat) : Int :=
  (-(Sig.Pack.rd (coef (Sig.NP.X ^ (0 % 512) * A i 0) j) + Sig.Pack.rd (coef (Sig.NP.X ^ (0 / 512) * A i 1) j))) % 16384
theorem none_set : ∀ n, Sig.Encode.weightTo (fun _ _ => false) n = 0
  | 0 => rfl
  | n + 1 => by rw [Sig.Encode.weightTo, none_set n]; simp [Sig.Encode.ones]
/-- **The tests can be met**, for each matrix and each challenge. -/
theorem tests_met (A : Mat) (ρ : Rho) (c : Sig.NP Int) : Tests A ⟨ρ, []⟩ (zeroComm A) 0 c zeroResp := by
  have c0 := coef_zero
  have o0 : ofInts (fun _ => 0) = 0 := by
    have := ofInts_cmod 0
    simp only [c0] at this
    exact this
  have z : zOf (polyQ zeroResp 0) (fun _ => 0) 0 = fun _ _ => 0 := by
    funext l j
    have e : polyQ zeroResp 0 l = -(offset 0 l) := Sig.NP.ext_coeff fun j hj => by
      rw [polyQ, Sig.NP.coeff_ofCoeffs _ hj, zeroResp, show (0 + 256 * l + j) / 256 = l by omega, show (0 + 256 * l + j) % 256 = j by omega]
    rw [zOf, e, show -(offset 0 l) + offset 0 l + 0 = (0 : Rq) by grind, c0]; rfl
  have t : (fun i => ofInts fun j => (Key.t1 ⟨ρ, []⟩ i j : Int)) = fun _ => 0 := funext fun i => by
    rw [← o0]; exact congrArg ofInts (funext fun j => by unfold Key.t1; rw [List.getD_nil]; decide +kernel)
  have w : w1Of A (zeroComm A) 0 = fun _ _ => 0 := by
    funext i j
    have : pk A (zeroComm A) 0 i j = 0 := by unfold pk zeroComm; omega
    rw [w1Of, this]; rfl
  have a : ∀ i, approx A (fun _ => 0) (toq c) (fun _ _ => 0) i = 0 := fun i => by
    unfold approx
    simp only [o0, matVec, Sig.sumTo_succ, Sig.sumTo_zero]; grind
  have g : hOf A (fun _ => 0) (toq c) (fun _ _ => 0) (fun _ _ => 0) = fun _ _ => false := by
    funext i j; rw [hOf, a, c0]; decide +kernel
  unfold Tests
  dsimp only
  rw [z, t, w, g]
  refine ⟨fun _ _ _ _ => by dsimp only; decide +kernel, by rw [Sig.Encode.weight_eq, none_set]; decide, fun i _ j _ => ?_⟩
  rw [useHints, a, c0]; dsimp only; decide +kernel
theorem asmBytes_ok (k : Key) (κ : Nat) (wt : Nat → Nat → Int) (z : Nat → Fq) : (asmBytes k κ wt z).length ≤ 2 ^ 32 ∧ IsBytes (asmBytes k κ wt z) := by
  have eW : (tab 1536 fun n => le 2 (wt (n / 256) (n % 256)).toNat).flatten =
      (List.range 1536).flatMap fun n => le 2 (wt (n / 256) (n % 256)).toNat := by rw [List.flatMap_def]; rfl
  have eZ : encQ (tab 1280 z) = (List.range 1280).flatMap fun n => le 3 (z n).val := by rw [encQ, tab, List.flatMap_map]
  have lW := (asm_blk (fun n => le 2 (wt (n / 256) (n % 256)).toNat) (fun _ => length_le ..) Nat.two_pos 1536).1
  have lZ := (asm_blk (i := 0) (fun n => le 3 (z n).val) (fun _ => length_le ..) (by decide) 1280).1
  have lp : k.pk.length = 1952 := by rw [asm_pk, List.length_append, length_rho, Pm.length_pack (by decide)]
  refine ⟨by rw [asmBytes, eW, eZ, List.length_append, List.length_append, List.length_append, lp, length_le, lW, lZ]; decide, fun x hx => ?_⟩
  rw [asmBytes, eW] at hx
  simp only [List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · rw [asm_pk] at h; exact (List.mem_append.1 h).elim (Pm.rho_bytes _ x) (Pm.pack_bytes x)
  · exact le_lt _ _ _ h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h; exact le_lt _ _ _ h
  · exact encQ_lt _ x h
attribute [local irreducible] asmBytes
/-- A binary with Returns, under a calling program that keeps its rules, has for each message a call that is set up and replies with bytes. -/
theorem some_of {B : Binary Unit} (h : Returns B) (hH : ∃ H, Caller.Ok B (fun _ => JCode.j_asm) H) (ρ : Rho) (M : Bytes) (l : M.length ≤ 2 ^ 32) (b : IsBytes M) :
    ∃ inp σ P junk s, σ ≠ [] ∧ (B.call (fun _ => JCode.j_asm) () P [[], [], inp, M, [], []] junk false).Ready s [[], [], inp, M, [], []] ∧
      (∀ O, noLeak (B.kept (fun _ => JCode.j_asm) () P [[], [], inp, M, [], []] junk false O s) = [.reply σ []]) ∧
      (Gives keccakOracle (Fips.verify (Key.pk ⟨ρ, []⟩) M σ) (some true) ∨ Gives keccakOracle (Fips.verify (Key.pk ⟨ρ, []⟩) M σ) none) := by
  obtain ⟨H, hH⟩ := hH
  obtain ⟨σ, n, r, v⟩ := h _ (tied_at _) ⟨ρ, []⟩ M (zeroComm _) 0 zeroResp (fun i j => by unfold zeroComm; omega) (by decide) (tests_met ..)
  generalize e : asmBytes _ _ _ _ = inp at r
  have k : inp.length ≤ 2 ^ 32 ∧ IsBytes inp := e ▸ asmBytes_ok ..
  have y := hH () [[], [], inp, M, [], []] (by
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp, k, ⟨l, b⟩, by simp, by simp, nofun⟩) (JPf.asm_fits ..)
  unfold Caller.call at y
  exact ⟨inp, σ, _, H.junk () [[], [], inp, M, [], []], _, n, { y with }, fun O => (r _ _ _ O { y with }).1, v⟩
/-- **For each message, each binary has a call that is set up as the model asks and replies with bytes**, under a key with t = 0. The verifier
accepts them unless it runs out of a stream. -/
theorem asm_returns_some (i : Bool) (ρ : Rho) (M : Bytes) (l : M.length ≤ 2 ^ 32) (b : IsBytes M) : let B := moulin (fun _ : Unit => JCode.j_asm) i
    ∃ inp σ P junk s, σ ≠ [] ∧ (B.call (fun _ => JCode.j_asm) () P [[], [], inp, M, [], []] junk false).Ready s [[], [], inp, M, [], []] ∧
      (∀ O, noLeak (B.kept (fun _ => JCode.j_asm) () P [[], [], inp, M, [], []] junk false O s) = [.reply σ []]) ∧
      (Gives keccakOracle (Fips.verify (Key.pk ⟨ρ, []⟩) M σ) (some true) ∨ Gives keccakOracle (Fips.verify (Key.pk ⟨ρ, []⟩) M σ) none) :=
  some_of (asm_returns i) (asm_carried i).2.2.1 ρ M l b
theorem fails_of {B : Binary Unit} (hH : ∃ H, Caller.Ok B (fun _ => JCode.j_asm) H) (h : ∀ inp σ P junk s, σ ≠ [] →
    (B.call (fun _ => JCode.j_asm) () P [[], [], inp, [0], [], []] junk false).Ready s [[], [], inp, [0], [], []] →
    noLeak (B.kept (fun _ => JCode.j_asm) () P [[], [], inp, [0], [], []] junk false keccakOracle s) ≠ [.reply σ []]) : ¬ Returns B := fun r =>
  let ⟨inp, σ, P, junk, s, n, y, e, _⟩ := some_of r hH ⟨0, by decide⟩ [0] (by decide) (fun x m => by rw [List.mem_singleton.1 m]; decide)
  h inp σ P junk s n y (e _)
/-- The claim of assembles, for a binary B. -/
def Assembled (B : Binary Unit) : Prop := ∀ inp msg, IsBytes inp →
  ∃ σ, Ran B (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply σ []]) ∧ (σ = [] ∨
    Gives keccakOracle (Fips.verify (inp.take 1952) msg σ) (some true) ∨ Gives keccakOracle (Fips.verify (inp.take 1952) msg σ) none)
/-- Both binaries meet both claims. -/
theorem asm_both (i : Bool) : Assembled (moulin (fun _ : Unit => JCode.j_asm) i) ∧ Returns (moulin (fun _ : Unit => JCode.j_asm) i) :=
  ⟨On.assembles i, asm_returns i⟩
/-- **A binary that gives the empty reply to all calls meets the claim of assembles and fails Returns.** -/
theorem asm_mute_fails {B : Binary Unit} (hH : ∃ H, Caller.Ok B (fun _ => JCode.j_asm) H)
    (h : ∀ inp msg, Ran B (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply [] []])) : Assembled B ∧ ¬ Returns B :=
  ⟨fun inp msg _ => ⟨[], h inp msg, .inl rfl⟩, fails_of hH fun inp σ P junk s n y e =>
    n (Ev.reply.inj (List.cons.inj (e.symm.trans (h inp [0] P junk s keccakOracle y).1)).1).1⟩
/-- A run reads only the parameters of the head. -/
theorem run_head (T I P e w l j x) (a b : Lang.Head) (h : a.params = b.params) (O : Oracle) (s) :
    Processor.Call.events ⟨T, I, P, e, w, a, l, j, x⟩ O s = Processor.Call.events ⟨T, I, P, e, w, b, l, j, x⟩ O s := by
  obtain ⟨_, _, _, p, _⟩ := a; obtain ⟨_, _, _, p', _⟩ := b
  obtain rfl : p = p' := h
  exact Processor.Call.result_congr rfl rfl
theorem ready_head {T I P e w l j x s ins} {a : Lang.Head} (b : Lang.Head) (h : a.params = b.params)
    (r : Processor.Call.Ready ⟨T, I, P, e, w, a, l, j, x⟩ s ins) : Processor.Call.Ready ⟨T, I, P, e, w, b, l, j, x⟩ s ins := by
  obtain ⟨_, _, _, p, _⟩ := a; obtain ⟨_, _, _, p', _⟩ := b
  obtain rfl : p = p' := h
  exact { r with }
theorem heads_eq : JCode.j_makee.head.params = JCode.j_asm.head.params := rfl
set_option maxRecDepth 8000 in
theorem make_mute (O : Oracle) (inp msg : Bytes) : marks O JCode.j_makee [[], [], inp, msg, [], []] = [.reply [] []] :=
  Proc.Gives.marks (ins := [[], [], inp, msg, [], []]) (P := (· = [.reply [] []])) (JPf.entry_fits .make ..) (JPf.makee_mute O inp.toArray msg.toArray)
/-- The same bytes, entered at the place of make, which refuses a call without coins. -/
def muteAsm (i : Bool) : Binary Unit := moulin (fun _ => JCode.j_makee) i
/-- **Such a binary exists on each processor.** -/
theorem asm_mute_exists (i : Bool) : (∃ H, Caller.Ok (muteAsm i) (fun _ => JCode.j_asm) H) ∧
    (∀ inp msg, Ran (muteAsm i) (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply [] []])) ∧ ¬ Returns (muteAsm i) := by
  have k := On.held_of (code := fun _ : Unit => JCode.j_makee) (bare := fun _ => True) (fun _ => On.entry_mem .make) (fun _ => On.entry_store .make)
    (fun _ _ => trivial) (fun _ => JPf.entry_checked .make) i
  have a : ∃ H, Caller.Ok (muteAsm i) (fun _ => JCode.j_asm) H := k.2.2.1.imp fun H h e ins x y =>
    ready_head _ heads_eq (h e ins x (by unfold Lang.Head.fits at y ⊢; rw [heads_eq]; exact y))
  have b : ∀ inp msg, Ran (muteAsm i) (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply [] []]) := fun inp msg P junk s O r => by
    have m := make_mute keccakOracle inp msg
    have z := ran_of (Q := (· = [.reply [] []])) k.1 (fun _ => rfl) m (by rw [m]; simp) P junk s O (ready_head _ heads_eq.symm r)
    unfold Processor.Binary.kept Processor.Binary.call at z ⊢
    rw [run_head _ _ _ _ _ _ _ _ _ _ heads_eq] at z
    exact z
  exact ⟨a, b, (asm_mute_fails a b).2⟩
end Threshold.Moulin.Hon.Bin

/-- info: 'Threshold.Moulin.Hon.Bin.asm_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_same
/-- info: 'Threshold.Moulin.Hon.Bin.asm_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_returns
/-- info: 'Threshold.Moulin.Hon.Bin.asm_returns_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_returns_valid
/-- info: 'Threshold.Moulin.Hon.Bin.asm_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_signs
/-- info: 'Threshold.Moulin.Hon.Bin.tests_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.tests_met
/-- info: 'Threshold.Moulin.Hon.Bin.asm_returns_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_returns_some
/-- info: 'Threshold.Moulin.Hon.Bin.asm_mute_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_mute_fails
/-- info: 'Threshold.Moulin.Hon.Bin.asm_mute_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_mute_exists
/-- info: 'Threshold.Moulin.Hon.Bin.asm_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.Bin.asm_both
