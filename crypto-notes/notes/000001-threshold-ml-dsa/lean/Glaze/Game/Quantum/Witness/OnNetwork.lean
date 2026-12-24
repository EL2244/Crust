import Glaze.Game.Quantum.Proof.OnNetwork.Lifted
import Glaze.Game.Quantum.Witness.Joined
import Glaze.Game.Witness.WireSigns
/-! # The premises of the claims on the engine's network are met with a query in superposition, and the game can be won -/
noncomputable section
namespace Glaze.Game.Quantum.Witness.OnNetwork
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest _root_.Quantum OnEngine
open Joined (regs two_calls)
open All.Control (zeroSigner win_eq w0 one_le NoAsk noAsk_via)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {C : Finset (Party Γ.ρ)} {R : ℕ}
/-- A forger that has party `i` approve a message, looks at the runs of the engine, queries the stream of the deal at two seeds in equal superposition, and outputs a fixed
signature on another message. -/
def querying (C : Finset (Party Γ.ρ)) (R : ℕ) (i : Party Γ.ρ) : Netted C R (All.model D oneKey k n Qr) Nothing :=
  ⟨regs, fun z => if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0, fun x =>
    .ask (.inl (.base (.inl (.step i 0 (.inl (.sign ⟨holding x.1.1.1, Finset.univ, [0], default⟩)))))) fun _ => .ask (.inl .look) fun _ =>
    .layer {0} (fun b => .ask (.inl (.base (.inl (.oracle (.inr (.stream fun _ => b.castLE (by decide))))))) fun y => .ret (y.elim 0 (·.2.1)))
      (.ret ⟨holding x.1.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- Both seeds have a nonzero amplitude. The forger makes one query and two moves. The program that it plays does not meet the count of one call that the classical claims ask for. -/
def Queries : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k n Qr C R i,
  let 𝒜 : Netted C R (All.model D oneKey k n Qr) Nothing := querying C R i
  (∀ x, (querying (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) C R i).start (x, 0, ()) ≠ 0) ∧ 𝒜.Counts 1 1 0 2 ∧
    ¬ OnEngine.Counted (𝒜.plays fun _ => .pure ()) 1 2
/-- The premises of `NetSecure` and `NetInFigures` hold together at the caps, for the written setting of each row and each list of signer sets, with `T - 1` corrupt parties. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∀ L, let Γ := ρ.written L
  ∃ (P : Routine Γ.ρ Γ.R) (n : Numbers) (U : PieceSet Γ.ρ) (i : Party Γ.ρ),
  i ∉ U.1 ∧ P.Meets (2⁻¹ ^ 44) ∧ n.Qa = 2 ^ 72 ∧ n.R ≤ 1.55 ∧ n.spill = 2⁻¹ ^ 272 ∧ NetSized Γ n (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 96) (2 ^ 72) ∧
  ∀ oneKey R, (querying U.1 R i : Netted U.1 R (All.model P.draws oneKey 256 n (2 ^ 64)) Nothing).Counts (2 ^ 96) (2 ^ 64) (2 ^ 96) (2 * 2 ^ 72)
/-- A control. With no deal, an adversary with three classical calls forges for certain. -/
def Won : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey R n Qr r, Γ.ρ ∈ rows →
  ∃ 𝒜 : Netted ∅ R (All.model D oneKey 0 n Qr) Nothing, 𝒜.Counts 0 0 3 0 ∧ OnEngine.forgery r (𝒜.plays fun _ => .pure ()) = 1
open OnEngine.Witness (task) in
/-- An honest run signs with a positive chance, with exact draws in place of the samplers of `NetSecure`, with the deal from one key and no corrupt party. The network relays the session of a pool on the
engine and then plays the honest network. No rate is shown. The claim names no key, so its event also holds the branch in which no deal passes and the key is zero.
`Witness/SignsInside` names the key. -/
def Signs : Prop := ∀ (Γ : Setting) R (n : Numbers) Qr r (J : Job Γ) last k, Γ.ρ ∈ rows → Γ.R = .spec → Γ.Δ.Sound n.R → J.Fits n.Qa n.Qs → Γ.ρ.T ≤ Qr →
  (Row.request Γ.ρ (J.B * Γ.ρ.K)).Accepted → 0 < R → Γ.ρ.N ≤ r → 0 < k →
  let K := OnWire.Witness.signing (All.model (.exact Γ.ρ Γ.R) true k n Qr) ∅ R J; let t := task J.S J.B
  0 < ((K.after layout).real (rules r)).chance fun x =>
    ofCoins (MoulinUnaided.Engine.Witness.relays (F := K.face) t (layout t) (max (Γ.ρ.chain - 1) 6 + 7) J.id) >>= fun _ =>
    ((J.network₃ last (x.1.1, fun _ => none)).via AllPath.lift).via fun y => (·.getD (AllPath.spare y)) <$> call (Moulin.Engine.Move.base (F := K.face) (.inl y))

theorem queries : Queries := by
  intro Γ D oneKey k n Qr C R i 𝒜
  refine ⟨fun x => ?_, ⟨⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩⟩,
    fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun h => ?_⟩
  · have r : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by simp
    simp only [querying]
    exact fun e => r ((if_pos (Eq.refl _)).symm.trans e)
  · show ∑ z : regs.Basis, ‖if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1
    have (x : Fin 1 → Fin 2) : ∑ y : (Fin 1 → B32) × Unit, ‖if (x, y).2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1 / 2 := by
      rw [Finset.sum_eq_single (0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => this x]; simp
  · have one := ((h (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).1.2 none).2 []
    replace one : Law.Calls OnEngine.isOracle (Prod.fst <$> (_root_.Quantum.every (S := regs) _ >>= fun _ => pure _).serve (Common.keeps _) _) 1 := one
    simp only [_root_.Quantum.every, bind_map_left] at one
    refine two_calls _ (Fintype.card_fin 2) (fun _ => ⟨_, _, ?_, ?_, rfl⟩) _ _ one
    exacts [none, rfl]
theorem allMet : AllMet := fun ρ h L => by
  obtain ⟨P, n, U, i, Φ, hi, meets, a, b, c, z, -⟩ := Joined.allMet ρ h L
  refine ⟨P, n, U, i, hi, meets, a, b, c, ⟨⟨z.specified.1, z.specified.2.1, rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _⟩,
    fun oneKey R => ?_⟩
  obtain ⟨-, c, -⟩ := queries (ρ.written L) P.draws oneKey 256 n (2 ^ 64) U.1 R i
  exact ⟨⟨c.1.1, fun y => (c.1.2 y).mono (fun _ u => u) (by norm_num) (by norm_num) (by norm_num)⟩, fun y => Law.calls_mono (c.2 y) (by norm_num)⟩

section
variable {P : Above Γ} (M : Model P.scheme)
/-- A program on the oracles, as moves on the network. -/
def carried {α : Type} (p : Prog P.O P.RO α) : Prog (Moulin.Engine.Move (rest C R M).face) Moulin.Engine.Move.Reply α :=
  p.via fun z => .ask (Moulin.Engine.Move.base (F := (rest C R M).face) (.inl (.oracle z))) fun r : Option (P.RO z) => .ret (r.getD (P.ν z).support_nonempty.some)
theorem fixed_free {Q α : Type} {RQ : Q → Type} {p : Prog Q RQ α} (hp : NoAsk p) (g) {f : α → Prog Q RQ Prop} (hf : ∀ b, fixed g (f b) = .pure True) :
    fixed g (p >>= f) = .pure True := by
  induction p with
  | ret a => exact hf a
  | draw l c ih => exact (congrArg l.bind (funext fun b => ih b (hp b))).trans (PMF.bind_const ..)
  | ask => exact hp.elim
theorem passes {α : Type} (p : Prog P.O P.RO α) (r s) :
    (carried (C := C) (R := R) M p).serve (unveiled (((rest C R M).after layout).real (rules r))).host s = (·, s) <$> p := by
  have one (z : P.O) : (unveiled (((rest C R M).after layout).real (rules r))).host (.base (.inl (.oracle z))) s = .ask z fun v : P.RO z => .ret (some v, s) := by
    simp only [unveiled, Moulin.Engine.After.real, Moulin.Engine.After.under]; erw [Joining.answer_oracle]; rfl
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask z k ih =>
    show ((unveiled (((rest C R M).after layout).real (rules r))).host (.base (.inl (.oracle z))) s).bind _ = _
    rw [one]
    exact congrArg (Prog.ask z) (funext fun v => ih v)
attribute [local irreducible] Moulin.Engine.crs in
/-- A forger that calls oracles alone wins for certain, if it does so on each table. -/
theorem sure (r : ℕ) (p : (rest C R M).I → Prog P.O P.RO (Forgery (types Γ)))
    (h : ∀ g, ∃ i c f, fixed g (rest C R M).init = .pure (i, c) ∧ fixed g (p i) = .pure f ∧ fixed g ((rest C R M).last f c) = .pure true) :
    OnEngine.forgery r (fun x => carried M (p x.1)) = 1 := by
  rw [Netting.forgery_eq]
  unfold Env.Pr
  rw [ENNReal.toReal_eq_one_iff]
  refine le_antisymm (PMF.coe_le_one _ _) (one_le _ _ fun g => ?_)
  obtain ⟨i, c, f, h1, h2, h3⟩ := h g
  rw [netGame, show (plain (unveiled (((rest C R M).after layout).real (rules r)))).run _ = _ from JointTest.Quantum.Proof.plain_run _ _]
  have free : NoAsk (Moulin.Engine.draws (Q' := P.O) (R' := P.RO) (Moulin.Engine.crs (G := setup Γ C R))) := by
    unfold Moulin.Engine.draws
    generalize ofCoins (Moulin.Engine.crs (G := setup Γ C R)) = u
    exact noAsk_via _ _ fun | .hash _ => trivial | .gauss .. => fun _ => trivial | .pick _ => fun _ => trivial
  have first : (unveiled (((rest C R M).after layout).real (rules r))).first () = Moulin.Engine.draws Moulin.Engine.crs >>= fun s =>
      (fun y => ((y.1, s), (s, Moulin.Engine.real (rules r) s), ⟨[], [], [], []⟩, y.2, [])) <$> (rest C R M).init :=
    (Hop.raise_lower _).trans (congrArg _ (funext fun s => bind_map_left ..))
  have last (a s) : (unveiled (((rest C R M).after layout).real (rules r))).last a s =
      (· = true) <$> (· && @decide True (propDecidable _)) <$> (rest C R M).last a s.2.2.1 := by
    simp only [unveiled, Moulin.Engine.After.real, Moulin.Engine.After.under, Hop.raise_lower]; rfl
  unfold _root_.Quantum.Code.run
  rw [first]
  erw [LawfulMonad.bind_assoc]
  refine fixed_free free g fun s => ?_
  erw [Hop.fixed_bind, Common.Channels.Witness.fixed_map g h1, PMF.pure_bind, passes, Hop.fixed_bind, Common.Channels.Witness.fixed_map g h2, PMF.pure_bind, last]
  exact (Common.Channels.Witness.fixed_map g (Common.Channels.Witness.fixed_map g h3 _) _).trans (congrArg PMF.pure (by simp))
end
set_option maxRecDepth 8000 in
theorem wins (row : Γ.ρ ∈ rows) (r : ℕ) :
    OnEngine.forgery r (fun x => carried (All.model D oneKey 0 n Qr) (zeroSigner (R := R) (D := D) (oneKey := oneKey) (n := n) (Qr := Qr) x.1)) = 1 := by
  have T0 : 0 < Γ.ρ.T := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row
  refine sure _ r _ fun g => ⟨_, _, _, rfl, rfl, ?_⟩
  refine (Common.Channels.Witness.fixed_map g (win_eq ..) _).trans (congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_))
  have z (A : Mat) : image A (Deal.secret (ρ := Γ.ρ) ⟨0, 0⟩) = 0 := by
    funext i
    simp [Deal.secret, image, Mat.app, modq, ringMul]
  dsimp only
  rw [z]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, .inl rfl, fun h rr => ?_⟩, fun h _ ⟨_, _, _, _, _, _, _, _, _, st⟩ => ?_⟩
  · show size (centred (0 : Common.Vec 5 Fq)) < _
    have : centred (0 : Common.Vec 5 Fq) = 0 := by funext i; simp [centred]
    rw [this]; simp [size]
  · exact congrArg (fun w => take 48 (g (.inl (.inl (_ ++ w1Encode w))))) (w0 (_, _) _).symm
  · show Common.weight (fun _ => false) ≤ 55
    simp [Common.weight]
  · cases rr with
    | first =>
      have e : ∀ (w : Log (All.protocol D oneKey 0).scheme) (h : Holding (types Γ)), w.events = [] →
          Finset.filter (fun c => ¬ (All.model D oneKey 0 n Qr).Honest w h c) h.com.parties = ∅ := by
        intro w h e
        ext i
        simp [Model.Honest, Log.Party, Log.Corrupt, e]
      unfold Model.Fit
      rw [e _ _ (by simp only [Finset.toList_empty]; rfl)]
      exact ⟨T0, Nat.zero_le _⟩
    | next _ a => obtain ⟨_, _, _, _, _, _, _, _, st⟩ := a; rw [Finset.toList_empty] at st; exact nomatch st
  · rw [Finset.toList_empty] at st; exact nomatch st
theorem won : Won := fun Γ D oneKey R n Qr r row => by
  obtain ⟨𝒜, e, u⟩ := Netting.covers Γ _ ∅ R (All.model D oneKey 0 n Qr) (fun x => carried _ (zeroSigner (R := R) (n := n) (Qr := Qr) x.1)) 3 0 fun _ =>
    ⟨⟨by show 1 ≤ 3; omega, fun _ => ⟨by show 1 ≤ 2; omega, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  exact ⟨𝒜, u, e ▸ wins row r⟩
open OnEngine.Witness in
theorem signs : Signs := by
  intro Γ R n Qr r J last k row spec sound fits cap ok h0 hr hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro K t
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later (R := R) (d := d) row spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) last
  obtain ⟨s, hs, o, l, w, he, sums, path⟩ := pool_at (r := r) K g row h0 hr ((by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row)
    (Finset.disjoint_empty_right _) fits.1 ok hx
  obtain ⟨a, ha, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) sums
  refine chance_pos K (rules r) s g _ sup hs hy (r := (a.1, w, a.2, l)) ?_ ((congrArg (· ∈ _) (by simp)).mp (mem_map win))
  rw [serve_seq]
  refine mem_then _ (path J.id y.2 () _ trivial ((PMF.mem_support_pure_iff ..).2 rfl)) ?_
  erw [serve_base]
  exact mem_map (by rw [← show o.t = task J.S J.B from he] at ha; exact ha)
end Glaze.Game.Quantum.Witness.OnNetwork
