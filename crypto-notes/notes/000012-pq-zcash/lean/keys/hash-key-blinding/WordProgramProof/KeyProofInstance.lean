import WordProgramProof.KeyProofProgram
import WordProgramProof.ReleasedAccepted
import WordProgramProof.RowUnlinkability
import WordProgramProof.RareStops
/-! The key proof's own constraints and shape pass the mechanical check in the kernel, so the theorems on the key proof hold for them with no such hypothesis. Unforgeability is stated for the plain verifier. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open FamilyFormats CosetLeafHiding PT
open LedgerRules.ChainCircuits (W4 encW decW tagCv)
open LedgerRules.Safe (tkOf rowRel)
attribute [local irreducible] instFintypeQ
theorem chain_prog : chainProg.ok = true := by decide +kernel
theorem chain_shape : chainShape.ok chainProg = true := by decide +kernel
theorem chain_hz : chainShape.hz chainProg = true := by decide +kernel
theorem chain_text : ReferenceVerifier.GeneratorTree.Ok ((chainShape.evs chainProg).drop (chainShape.ncap + 1)) 16 = true := by decide +kernel
theorem chain_check : chainProg.check 336 (tagCv 1 chainId Ttk) = true := by decide +kernel
theorem chain_full : chainProg.full 336 (tagCv 1 chainId Ttk) = true := by decide +kernel
/-- network 1 and the chain identifier of the test ledger; the inputs start at word 336 -/
theorem chain_ok : okZ chainShape chainProg 1 chainId 336 = true := by
  simp only [okZ, chain_prog, chain_shape, chain_hz, chain_text, chain_check, chain_full, Bool.and_self, Bool.true_and]; decide
/-- planted faults fail the check: another network, another chain, a dropped term, a changed rotation, a threshold or a grinding one too low -/
theorem chain_faults : chainProg.check 336 (tagCv 2 chainId Ttk) = false ∧ chainProg.check 336 (tagCv 1 .z Ttk) = false ∧
    ({ chainProg with rows := chainProg.rows.modify 343 (·.drop 1) } : Prog).check 336 (tagCv 1 chainId Ttk) = false ∧
    ({ chainProg with kinds := chainProg.kinds.modify 3 (·.map fun p => { p with r := (p.r + 1) % 64 }) } : Prog).check 336 (tagCv 1 chainId Ttk) = false ∧
    ({ chainShape with As := 88 } : Sh).ok chainProg = false ∧ ({ chainShape with gq := 8 } : Sh).ok chainProg = false := by decide +kernel
section
variable {R : Rx} {Key Tk Rq Rl Sd ι α : Type} {IM J : Rq → Type} [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
  {F : Key → Tk} {lab : Rq → Rows.D} (key : (ℕ → TowerField.K) → Key) {n : ℕ} {nm opn pt} {p ε : ℝ} {l q Q : ℕ}
attribute [local irreducible] KFm.Brk Ideal.log Sgn.game Ideal.Pr pr Rx.dec OP.run Sig.Col
theorem Sgn.unfOn {C c} {S : Sgn ⟨false, 63, C, c⟩ Key Rq Rl IM J Sd} {A : _ → GmN _ ι _ Rq Rl α} (o : S.OK F lab nm opn pt p l) (p0 : 0 ≤ p) (k : R.Keyed ∧ R.Head) (h : S.Cap F A n q Q)
    (f0) : pr (fun z : (ι → Key × (Fin n → Sd)) × (ro _).Ω => let D := (ro _).log (mix f0 z.2) (S.play F A z.1) ∅; ∃ y, (S.play F A z.1).run ((ro _).ans (mix f0 z.2)) = some y ∧
      ¬ (sig R.κ).Col (· ∈ D) ∧ ∃ u, (∃ t, R.On y.2.2.2 u t) ∧ ¬ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) (R.dec y.2.2.2 D u)) ≤
    Fintype.card ι * (n * (2 * q + n * l) * p + Fintype.card Tk * Q / Fintype.card Key) := by
  refine (pr_mono fun z ⟨y, a, c, u, b, d⟩ => ?_).trans (Sgn.many (gs := fun D0 D => (D0.toList.take Q).map fun e => key (R.dec D0 D (hdz e.1))) o p0 (fun _ _ => by simp) (fun i e z => (h z).1 i e) f0)
  simp only [Unf, not_forall, not_not] at d
  obtain ⟨j, m, s, d⟩ := d
  have v := (Sgn.game_sub _ _ _ _ _ ∅ a).2 Subset.rfl
  have x : R.On y.2.2.2 u (epsilon (R.On y.2.2.2 u)) := epsilon_spec b
  obtain ⟨e, w, rfl⟩ := x.head k.2
  refine ⟨j, y, a, m, fun D' t => List.mem_map.2 ⟨e, ?_, Rx.dec_cut x k.1 c t.1 (fun e m => (t.2 e m).imp_right (.imp_right (.imp_right fun ⟨r, a, b⟩ => b ▸ s r a))) ▸ d⟩⟩
  rw [List.take_of_length_le ((length_toList _).trans_le ((card_le_card v).trans ((Ideal.log_card ..).trans ((zero_add _).trans_le ((h z.1).2 _)))))]; exact mem_toList.2 w
/-- Sgn.euf with the verifier's own tree in place of a program that implements it -/
theorem Sgn.eufOn {S : Sgn R.κ Key Rq Rl IM J Sd} {A : _ → GmN _ ι _ Rq Rl α} (o : S.OK F lab nm opn pt p l) (p0 : 0 ≤ p) (k : R.Keyed ∧ R.Head) (h : S.Cap F A n q Q) (e0 : 0 ≤ ε) (s : R.tree.Safe ε R.Φ []) (q0 : Q ≤ 2 ^ 130) : pr (fun z : (ι → Key × (Fin n → Sd)) × (ro R.κ).Ω => ∃ y, (S.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧ ∃ u, (∃ t, R.On y.2.2.2 u t) ∧
      let w := R.dec y.2.2.2 ((ro R.κ).log z.2 (S.play F A z.1) ∅) u; ¬ (R.Rel w (fun j => (u.take 12).getD (4 + j) 0) ∧ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) w)) ≤
    Q * ε + 3 / 4 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * q + n * l) * p + Fintype.card Tk * Q / Fintype.card Key) := by
  refine (pr_or (p := fun z => R.N.Brk (fun _ => R.tree) (fun _ => R.Φ) ε ((ro R.κ).log z.2 (S.play F A z.1) ∅)) (q := fun z => let D := (ro R.κ).log z.2 (S.play F A z.1) ∅; ∃ y, (S.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧
      ¬ (sig R.κ).Col (· ∈ D) ∧ ∃ u, (∃ t, R.On y.2.2.2 u t) ∧ ¬ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) (R.dec y.2.2.2 D u)) fun z ⟨y, a, u, b, d⟩ => or_iff_not_imp_left.2 fun c => ⟨y, a, (KFm.read c).1, u, b, fun x => d ⟨?_, x⟩⟩).trans
    (add_le_add (pr_prod (by positivity) fun z => (Pr_eq (ro R.κ) _).trans_le (R.N.rbF (show 63 + 1 ≤ _ by norm_num) (fun _ => R.tree) (fun _ => R.Φ) e0 q0 _ (h z).2)) ((pr_mix _).trans_le ((av_le (Sgn.unfOn key o p0 k h)).trans (av_const _).le)))
  exact Rx.dec_rel (epsilon_spec b) s c ((Sgn.game_sub _ _ _ _ _ ∅ a).2 Subset.rfl)
end
variable (cid : Rows.D)
/-- the format, under any constant cid -/
noncomputable abbrev keyR : Rx := rxOf chainShape chainProg cid
/-- knowledge soundness round by round, and what the constraints mean -/
theorem key_safe : (keyR cid).Safe ∧ ∀ x c c', (keyR cid).Rel x (pubR c c') → decW c' = step (decW c) (lane x 32 336) (tkOf 1 chainId (lane x 0 336, lane x 0 344)) :=
  ⟨row_safe rfl chain_prog chain_shape chain_text, fun _ _ _ h => rowRel.1 (Prog.check_sound chain_check h)⟩
open ReferenceVerifier GeneratorTree in
/-- hiding, for any words y that meet the constraints: the right side does not read y -/
theorem key_hide {π : FamilyFormats.Par} (x : ℕ → W) {y : ℕ → W} (r : chainProg.Holds y fun n => x (4 + n)) (St v q) {x0} (hx : ∀ j, (C0 π chainShape x).ps q j ≠ x0) (Z : (Fin 6 → Q) → Prop) :
    let F := F0 π chainShape chainProg x; let C := C0 π chainShape x
    pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask (sym y) ω))) [] = some (v, q) ∧ Z fun i => (cmb XP 76 (F.tb (F.mask (sym y) ω) i)).eval (om cbQ x0)) =
      pr (fun τ : F.Tp C => play St (F.gp (F.sim τ)) [] = some (v, q)) * pr Z := row_hide chain_prog chain_shape chain_hz x r St v q hx Z
/-- the sizes and facts that completeness and hiding read hold for the key proof, on any public words -/
theorem key_ho (π : FamilyFormats.Par) (u : ℕ → W) : (F0 π chainShape chainProg u).HO (C0 π chainShape u) := ho chain_prog chain_shape chain_hz u
/-- on uniform challenges, whatever the messages a, b, the prover's test fails with probability at most 64 / 2^128 -/
theorem key_stops {π : FamilyFormats.Par} (u : ℕ → W) (ta : List Q) (ab : (Fin 9 → Q) × (Fin 6 → Q) → Q × Q) : let F := F0 π chainShape chainProg u
    (pr fun x : ((((((Fin 9 → Q) × (Fin 6 → Q)) × Q) × (Fin 7 → Q)) × (Fin 7 → Q)) × (Fin 3 → Q)) × Q =>
      let c : Co Q := ⟨ta, .ofFn x.1.1.1.1.1.1, .ofFn x.1.1.1.1.1.2, .ofFn x.1.1.1.2, .ofFn x.1.1.2, .ofFn x.1.2, (ab x.1.1.1.1.1).1, (ab x.1.1.1.1.1).2, x.1.1.1.1.2, x.2⟩; ¬ (F.T1 c ∧ F.T2 c)) ≤ (55 + 3 * (3 : ℕ)) / Fintype.card Q :=
  Fr.stops (ho chain_prog chain_shape chain_hz u) (show 41 < 7 + 61 by decide) ta ab
/-- the signer: the prover's own masks and calls -/
noncomputable abbrev keyG := sgnE 1 chainId fun _ : Unit => signerE (keyR cid).κ chainShape chainProg 336 cid
/-- the signer meets OK with 1231 private calls a run, and the format is keyed, headed and safe: the premises of stepT on the device's side -/
theorem keyG_ok : ∃ nm opn pt, (keyG cid).OK (tkD 1 chainId) (wD ·.2.s) nm opn pt (1 / 2 ^ 512) 1231 ∧ ((keyR cid).Keyed ∧ (keyR cid).Head) ∧ (keyR cid).Safe :=
  have ⟨_, _, _, o⟩ := sgnE_ok (κ := fun _ : Unit => signerE (keyR cid).κ chainShape chainProg 336 cid) rfl fun _ => signerE_ok chain_ok rfl
  ⟨_, _, _, (show chainShape.priv = 1231 by decide) ▸ o, rx_head le_rfl cid, (key_safe cid).1⟩
/-- the verifier accepts what the signer releases -/
theorem key_released (ω a r k) : let R := keyR cid; let κ := signerE R.κ chainShape chainProg 336 cid; let p := (devE 1 chainId 336 κ.dec κ.co).sgn.run a r k
    (p.run ((ro R.κ).ans ω)).1 ≠ none → ∃ z, R.On ((ro R.κ).log ω p ∅) (pubE (tkD 1 chainId a) r) z := released chain_ok ⟨rfl, by decide⟩ ω a r k
attribute [local irreducible] pr Rx.dec Sgn.play Sh.evs Sh.cks Unf Sh.body exR Prog.ok Sh.ok Prog.check Prog.full ReferenceVerifier.GeneratorTree.Ok in
/-- The secrets of the devices ι, the mask keys and the function are uniform; A sees every public key, calls, asks for key proofs, leaks devices.
    Each (s, c, c', label) that the verifier accepts on A's calls decodes to (a', al') with c' = step(c; al', F a'), and a' is the secret of no intact device that never signed s. -/
theorem key_euf {ι α} [Fintype ι] {m q Q : ℕ} {A : _ → GmN _ ι _ _ _ α} (q0 : Q ≤ 2 ^ 130) :
    let R := keyR cid; let G := keyG cid; let F := tkD 1 chainId; G.Cap F A m q Q →
    pr (fun z : (ι → (Rows.D × Rows.D) × (Fin m → Rows.D × Rows.D)) × (ro R.κ).Ω => ∃ y, (G.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧ ∃ σ c c' ρ : Leaf.Dg, let u := σ.l ++ c.l ++ c'.l ++ ρ.l; (∃ t, R.On y.2.2.2 u t) ∧
      let w := R.dec y.2.2.2 ((ro R.κ).log z.2 (G.play F A z.1) ∅) u
      ¬ (decW c' = step (decW c) (lane w 32 336) (tkOf 1 chainId (lane w 0 336, lane w 0 344)) ∧ Unf (wD ·.2.s) (keyE 336) (fun j => (z.1 j).1) y.2.1 y.2.2.1 (wD (decW σ)) w)) ≤
    Q * (1 / 2 ^ 132) + 3 / 4 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (m * (2 * q + m * 1231) * (1 / 2 ^ 512) + Q / 2 ^ 256) := by
  intro R G F h
  obtain ⟨_, _, _, o⟩ := sgnE_ok (κ := fun _ : Unit => signerE R.κ chainShape chainProg 336 cid) rfl fun _ => signerE_ok chain_ok rfl
  exact (pr_mono fun z => .imp fun y => .imp_right fun ⟨σ, c, c', ρ, a, b⟩ => ⟨_, a, mt (.imp_left fun x => rowRel.1 (Prog.check_sound chain_check (pub12 σ c c' ρ ▸ x))) b⟩).trans
    ((Sgn.eufOn (R := R) (keyE 336) o (by positivity) (rx_head le_rfl cid) h (by positivity) (key_safe cid).1 q0).trans_eq (by rw [cardE, show chainShape.priv = 1231 by decide]; norm_num))
/-- a device for unlinkability: w gives the secret and the request; u = the public words s, c, c', label -/
noncomputable def keyU {Rq : Type} (w : Rq → (Rows.D × Rows.D) × Req W4) : Dev (keyR cid).κ chainShape chainProg Unit Unit Rq 142 := let u := fun r => pubE (tkD 1 chainId (w r).1) (w r).2
  ⟨id, fun r => lab4 (u r), fun _ => chainProg, fun _ r i => ((u r).take 12).getD i 0, fun _ r => chainProg.trace 336 (tagCv 1 chainId Ttk) (dW (w r).1.1) (dW (w r).1.2) (w r).2.al (w r).2.c, fun r => (w r).2.nu,
    decE _ chainShape chainProg 142, fun _ r => coR chainShape cid (u r)⟩
attribute [local irreducible] Prog.trace Prog.Holds decE coR in
theorem keyU_ok {Rq} (w : Rq → _) : (keyU cid w).OK := by
  refine ⟨fun _ _ i l => by interval_cases i <;> rfl, fun _ r => ?_, decE_unif (by decide) chain_hz (by decide), fun _ _ _ => co_calls (s := chainShape) rfl (by decide) _ _ _, rfl, by norm_num, by decide, by decide⟩
  have h := Prog.trace_holds chain_full (dW (w r).1.1) (dW (w r).1.2) (w r).2.al (w r).2.c
  rw [show step _ _ _ = _ from (rowRel (a := (dW (w r).1.1, dW (w r).1.2))).1 rfl, ← pub12 (encW (w r).2.s) _ _ (encW (w r).2.x)] at h
  exact h
/-- the simulator: it is given the public words u of each request and nothing else -/
noncomputable def keySim {Rq : Type} (u : Rq → List W) := Dev.simU (π := (keyR cid).κ) (s := chainShape) chainProg 142 (fun _ => chainProg) (fun r i => ((u r).take 12).getD i 0) (fun r => lab4 (u r)) fun r => coR chainShape cid (u r)
/-- The mask calls read the key, the fresh word v and the words o, d of the request, as those of keyG do on the lanes v, o, d. -/
theorem keyU_mask {Rq} (w : Rq → _) (k r) (v o d : Rows.D) (i) (h : (w r).2.nu = o.l ++ d.l) : let z := ((keyU cid w).sgU k).mp r v i
    ((List.range 20).map fun n => z (.ofNat 25 n)) = (k r v).1.l ++ (k r v).2.l ++ v.l ++ o.l ++ d.l ∧ z = (keyG cid).mp ⟨(), { (w r).2 with nu := v.l ++ o.l ++ d.l }⟩ (k r v) i := by
  have e : ((keyU cid w).sgU k).mp r v i = pnt ((k r v).1.l ++ (k r v).2.l ++ v.l ++ o.l ++ d.l) 5 i := by
    show pnt (_ ++ (w r).2.nu) 5 i = _; rw [h, ← List.append_assoc]
  exact ⟨e ▸ pnt_rd rfl 5 i, e.trans (by simp only [List.append_assoc]; rfl)⟩
/-- For any secrets, blinding words and lanes nu of the mask calls, all given by w, and any derivation k of the mask key from the request and the fresh hidden word: q calls and n key proofs do not tell the signer from the simulator. -/
theorem key_unl {Rq} (w : Rq → _) (k f0) {A : Gm _ Rq _ Bool} {q n} (b : A.Bd q n) :
    |pr (fun x : (ro (keyR cid).κ).Ω × (Fin n → Rows.D) => ∃ y, ((keyU cid w).sgU k).res (mix f0 x.1) () A (List.ofFn x.2) [] ∅ = some y ∧ y.1 = true) -
      av (keySim cid (fun r => pubE (tkD 1 chainId (w r).1) (w r).2) f0 A)| ≤ n * (2 * q + n * 1231) * (1 / 2 ^ 256) :=
  (Dev.row_unl chain_shape (fun _ => ⟨chain_prog, chain_shape, chain_hz⟩) (keyU_ok cid w) k f0 b).trans_eq (by norm_num [chainShape])
#print axioms key_unl
#print axioms keyU_mask
#print axioms chain_faults
#print axioms chain_ok
#print axioms key_safe
#print axioms key_hide
#print axioms key_released
#print axioms key_euf
#print axioms key_ho
#print axioms keyG_ok
end TowerProofs.SlotPrograms
