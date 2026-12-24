import Rime.Estimates.Repair.Proof.Bound.SmallIdle
import Rime.Estimates.Repair.Proof.Closed.Join
import Rime.Estimates.Repair.Witness.Idle.Spec
open Rime.Estimates.Bound Rime.Estimates.Repair.Reductions
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Closed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Reductions
open Rime.Model.Closed (expo expo_mem eps)
open Rime.Estimates.Bound.Idle (Only Any None only_sample only_each only_call only_side run_quiet euf_zero)
open Rime.Estimates.Repair.Bound.Idle (Hosts host_zero kem_zero prf_zero' msis_zero' last_zero slip_none box_zero junk)
section Calm
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem only_right {S : Q → Prop} {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Only (Idle.Below S) P p) :
    Only (Idle.Below S) P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
structure Calm (L : Layer I R α I' R' α') (S : Q' → Prop) (K : L.σ → Prop) (P : α → Prop) (P' : α' → Prop) : Prop where
  first : ∀ i, Only (Idle.Below S) (K ·.2) (L.first i)
  last : ∀ a s, P a → K s → Only (Idle.Below S) P' (L.last a s)
theorem Calm.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {S K P P' S' K' P''} (h : Calm L S K P P')
    (h' : Calm L' S' K' P' P'') (host : ∀ x s, S x → K' s → Only (Idle.Below S') (K' ·.2) (L'.host x s)) :
    Calm (L.comp L') S' (fun s => K s.1 ∧ K' s.2) P P'' := by
  have inner : ∀ x s, Idle.Below S x → K' s → Only (Idle.Below S') (K' ·.2) (L'.inner L.V x s) := by
    rintro (x | z) s hx k
    exacts [only_right (host x s hx k), ⟨trivial, fun _ => k⟩]
  exact ⟨fun i => (only_right (h'.first i)).bind fun y k => ((h.first y.1).serve inner k).map fun _ e => e,
    fun a s pa k => ((h.last a s.1 pa k.1).serve inner k.2).bind fun r e => only_right (h'.last r.1 r.2 e.1 e.2)⟩
theorem streamed_only (c : Wide.Homes V) (rho) (z : Q ⊕ Z) (h : Idle.Below None z) :
    Only (Idle.Below None) Any (Wide.streamed (R := R) c rho z) := by
  rcases z with y | z
  · exact h.elim
  · simp only [Wide.streamed]
    cases (c z).filter (·.1 ≠ rho)
    · exact ⟨trivial, fun _ => trivial⟩
    · exact Only.map (P := Any) (only_each fun _ => only_each fun _ => ⟨trivial, fun _ => trivial⟩) fun _ _ => trivial
end Calm
variable [M : Caps]
section Layers
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ)
theorem dealt_calm : ∃ K, Calm (Keygen.solvers.toDealt T C' ld r) None K Any (· = ([], [], [], [])) := by
  have a : Calm (Moves.toStill T) None Any Any Any := ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩
  have b : Calm (Still.Keygen.upper C' ld T r) Hosts (fun s : Still.Keygen.Up T => s.params = none) Any (· = none) := by
    refine ⟨fun i => Only.via (S := Hosts) ((only_each fun j => ?_).bind fun _ _ => rfl) fun _ h => only_call h, fun a s _ k => ?_⟩
    · split_ifs
      · exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
      · trivial
    · show Only _ _ (Still.Keygen.alone (OptionT.run (OptionT.mk (pure s.params) >>= _)))
      rw [k]; exact rfl
  have c : Calm (Still.Keygen.bottom T C' ld) None Any (· = none) (· = ([], [], [], [])) :=
    ⟨fun _ => (only_sample _).map fun _ _ => trivial, fun a s e _ => by subst e; exact rfl⟩
  refine ⟨_, a.comp (b.comp c ?_) fun _ _ h => h.elim⟩
  rintro _ s ⟨j, rfl⟩ -
  exact (only_side _).map fun _ _ => trivial
theorem planted_only (f : Forgery G) (i) : Only None (· = ([], [], [], [])) ((Wide.planted Wide.tested T C' ld r).run (fun _ => .ret f) i) := by
  obtain ⟨K, k⟩ := dealt_calm (T := T) C' ld r
  refine run_quiet (P := Any) (Wide.planted Wide.tested T C' ld r) (K ·.1) i ?_ (fun _ => trivial) fun a s _ e => ?_
  · refine Only.bind (P := Any) (only_each fun _ => only_each fun _ => ⟨trivial, fun _ => trivial⟩) fun _ _ => ?_
    exact ((k.first i).via (streamed_only _ _)).map fun _ e => e
  · exact (k.last a s.1 trivial e).via (streamed_only _ _)
omit M in
theorem open_zero {B : Still.Attacker T} (b : ∀ j, Only None Any (B j)) (i) :
    euf G.W.identity ((toSigner G.W.identity i).run ((Whole.toEufOpen T).run B)) = 0 := by
  refine euf_zero fun vk => run_quiet (P := (· = none)) (toSigner G.W.identity i) Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_quiet (Whole.toEufOpen T) (fun s : Still.Keygen.Shell.Now T => s.1.description = none ∧ s.2.forged = none) j ⟨rfl, rfl⟩ b
    fun a s _ k => ?_
  show Only _ _ (Still.Keygen.Shell.low (Still.Keygen.Shell.found a s))
  unfold Still.Keygen.Shell.found; rw [k.1, k.2]; exact rfl
theorem heads_zero {A : Attacker T} (a : ∀ j, Only None Any (A j)) (i) :
    euf G.W.identity ((toSigner G.W.identity i).run ((Whole.toEufOpen T).run ((Moves.moves 0 T).run ((Whole.toRec T).run A)))) = 0 :=
  have b (j) : Only None Any ((Whole.toRec T).run A j) := run_quiet (Whole.toRec T) Any j trivial a fun _ _ _ _ => trivial
  open_zero (fun j => run_quiet (Moves.moves 0 T) Any j trivial b fun _ _ _ _ => trivial) i
end Layers
variable {ρ : Row} {W : World ρ.n}
omit M in
theorem zero_pow : (0 : ℝ) ^ expo = 0 := Real.zero_rpow (by linarith only [expo_mem.2.2])
theorem covers_nothing (hK : ∀ x m, W.kem.dec (W.kem.gen x).2 (W.kem.enc (W.kem.gen x).1 m).1 = (W.kem.enc (W.kem.gen x).1 m).2)
    (C' : PieceSet (setting ρ W)) (ld c) (f : Forgery (setting ρ W)) (ε : ℝ) : Covers C' ld c (fun _ => .ret f) ε nothing := by
  have k : Reductions.keyStage (ρ := ρ) (W := W) (fun _ => .ret f) = fun _ => .ret f := rfl
  have s (r i) : Only None (· = ([], [], [], [])) (signStage C' ld r (fun _ => .ret f) i) := planted_only (T := signer ρ W) C' ld r f i
  have b (r weak) := Bound.Idle.box_zero C' (s r) weak
  refine ⟨?_, ?_, fun r => ?_, fun r => ?_, fun r => (b r _).1, fun r => .inl ?_, fun r => (msis_zero' C' (s r)).le⟩
  · simp only [Reductions.identityForger, Reductions.identityForgerHeads, k]
    exact ((congrArg₂ (· + ·) (sum_eq_zero fun i _ => host_zero f i) (sum_eq_zero fun i _ => heads_zero (A := fun _ => .ret f) (fun _ => trivial) i)).trans (add_zero _)).le
  · simp only [repairDistinguisher, repairLister, k]
    exact (sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
      (congrArg₂ (· + ·) (last_zero (T := signer ρ W) f c i j) (slip_none (T := signer ρ W) f hK c i j)).trans (add_zero _)).le
  · simp only [Reductions.kemDistinguisher, Reductions.runStage, k, Tool.Hyb.cca_late]
    exact (sum_eq_zero fun j _ => sum_eq_zero fun i _ => kem_zero (T := signer ρ W) C' ld r f c j i).le
  · simp only [Reductions.prfDistinguisher, Reductions.runStage, k]
    exact (sum_eq_zero fun i _ => prf_zero' (T := signer ρ W) C' ld r f c i).le
  · have e : selfTarget (Reductions.selfTargetSolver 512 C' ld r fun _ => .ret f) = 0 := le_antisymm (b r true).2 ENNReal.toReal_nonneg
    rw [e, zero_pow]; exact le_rfl
theorem side_nothing (c) (ε : ℝ) : side ρ W c ε nothing = (59 + W.qRun / 2 ^ 15 + 2001 / 1000 * M.devices + 1001 / 1000 * M.messages +
    W.qG * (1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16)) * ε := by
  simp only [side, nothing, Pi.zero_apply, zero_pow, mul_zero, add_zero, ite_self, sum_const, card_range, nsmul_eq_mul]
  ring
omit M
abbrev world (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (g r : ℕ) : World ρ.n :=
  ⟨C, h, Rime.Live.toyScheme, Rime.Live.toyKem, fun _ _ _ _ => 0, g, r, 2 ^ 94, 2 ^ 68, 2 ^ 64⟩
theorem idleAt (hρ : ρ ∈ rows) {g r m k : ℕ} (cap : r ≤ 2 ^ 64) (cap' : m ≤ 2 ^ 64) (x u : ℝ) (hu : eps (size ρ (2 ^ 128) (2 ^ 93)) ≤ u)
    (hx : 59 + (r : ℝ) / 2 ^ 15 + 2001 / 1000 * m + 1001 / 1000 * m + g * (1001 / 1000 * r + 16) ≤ x) (hk : x * u ≤ 1 / 2 ^ k) :
    IdleAt ρ g r m k := by
  intro M hN hG hT
  obtain ⟨t2, -, tn⟩ := (entry ρ hρ).1.t
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := setting ρ (world C h g r)) (one_le_two.trans t2) tn.le ⟨C, c⟩
  have inj (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) :=
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  have len (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by
    rw [List.length_append, List.length_replicate, B.bytes, List.length_ofFn]
  let w : Encoding.Wire (setting ρ (world C h g r)) :=
    ⟨7, "rime/flags-65/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
  have ct : #C + 1 = ρ.t := by omega
  have e0 : 0 ≤ eps (size ρ (2 ^ 128) (2 ^ 93)) := by unfold eps; positivity
  have n : (M.devices : ℝ) ≤ m := Nat.cast_le.2 hN
  have n' : (M.messages : ℝ) ≤ m := Nat.cast_le.2 hG
  refine ⟨world C h g r, ⟨C, c⟩, ld, w, fun _ => .ret (junk _ (0, [], [])), ⟨ct, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hh, subset_rfl, e, cap.trans (by norm_num), fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩,
    ⟨⟨cap, le_rfl, le_rfl, le_rfl⟩, hN.trans cap', hG.trans cap', hT⟩,
    ⟨⟨inj _, fun _ _ _ => rfl, inj _, len 2560, fun _ => List.length_replicate⟩, len 1536, rfl⟩, fun _ => trivial, fun _ => trivial,
    fun c => ⟨covers_nothing (fun _ _ => rfl) _ _ _ _ _, ?_⟩⟩
  rw [side_nothing, show hiddenSeeds ρ (world C h g r) = 1 from if_pos ct]
  refine (mul_le_mul (le_trans ?_ hx) hu e0 (le_trans (by positivity) hx)).trans hk
  rw [Nat.cast_one, mul_one]; dsimp only; linarith only [n, n']
theorem idle : Idle := fun ρ hρ => by
  have k : (ρ.n ≤ 5 ∧ ρ.t ≤ 4) ∨ (ρ.n = 7 ∧ ρ.t ≤ 5) ∨ (ρ.n = 9 ∧ ρ.t ≤ 6) ∨ (ρ.n = 10 ∧ ρ.t ≤ 7) := by revert ρ; decide
  have go (n t e a b : ℕ) (u : ℝ) (hn : ρ.n ≤ n) (n10 : n ≤ 10) (ht : ρ.t ≤ t) (he : honestCalls ρ = e) (hp : printed ρ = (a, b))
      (hu : ((t + 1) * 2 ^ 128 + 2 ^ e * (2 ^ 93 + 4) + 2 ^ 87 : ℝ) / 2 ^ 256 ≤ u)
      (ha : (12304 / 100 + 1001 / 1000 * n) * u ≤ 1 / 2 ^ a) (hb : 10011 / 10000 * 2 ^ 48 * u ≤ 1 / 2 ^ b) :
      IdleAt ρ 1 ρ.n 16 (printed ρ).1 ∧ IdleAt ρ (2 ^ 24) (2 ^ 24) (2 ^ 24) (printed ρ).2 := by
    have t' : (ρ.t : ℝ) ≤ t := Nat.cast_le.2 ht
    have n' : (ρ.n : ℝ) ≤ n := Nat.cast_le.2 hn
    have n'' : (n : ℝ) ≤ 10 := by exact_mod_cast n10
    have v : eps (size ρ (2 ^ 128) (2 ^ 93)) ≤ u := by
      refine le_trans ?_ hu
      unfold eps size; rw [he]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; gcongr
    rw [hp]
    exact ⟨idleAt hρ (by omega) (by norm_num) _ u v (by push_cast; linarith only [n', n'']) ha,
      idleAt hρ (by norm_num) (by norm_num) _ u v (by norm_num) hb⟩
  rcases k with ⟨n, t⟩ | ⟨n, t⟩ | ⟨n, t⟩ | ⟨n, t⟩
  · exact go 5 4 37 117 76 (9001 / 1000 / 2 ^ 128) n (by norm_num) t (if_pos n) (if_pos n) (by norm_num) (by norm_num) (by norm_num)
  · exact go 7 5 40 115 74 (38001 / 1000 / 2 ^ 128) n.le (by norm_num) t (by simp [honestCalls, n]) (by simp [printed, n])
      (by norm_num) (by norm_num) (by norm_num)
  · exact go 9 6 46 109 68 (2055001 / 1000 / 2 ^ 128) n.le (by norm_num) t (by simp [honestCalls, n]) (by simp [printed, n])
      (by norm_num) (by norm_num) (by norm_num)
  · exact go 10 7 49 106 65 (16392001 / 1000 / 2 ^ 128) n.le (by norm_num) t (by simp [honestCalls, n]) (by simp [printed, n])
      (by norm_num) (by norm_num) (by norm_num)
theorem reaches : Reaches := by
  intro M ρ _ W C' ld c B N a hR hi ε K
  have e' (Q : ℕ) (h : 2 ^ 128 ≤ Q) : 1 / 2 ^ 128 ≤ eps Q := by
    have : (2 : ℝ) ^ 128 ≤ Q := by exact_mod_cast h
    unfold eps; linarith only [this]
  have e : 1 / 2 ^ 128 ≤ ε :=
    e' _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos ρ.t)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  clear_value ε
  have e0 : 0 ≤ ε := le_trans (by positivity) e
  obtain ⟨id0, rp0, pos⟩ := K.pos e0
  have κ : (1 : ℝ) ≤ hiddenSeeds ρ W := by unfold hiddenSeeds; split_ifs <;> simp
  have j : 2 ^ 64 * ε ≤ (1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * ε := by
    rw [hi]; push_cast; exact mul_le_mul_of_nonneg_right (by linarith only [κ]) e0
  have s := card_nsmul_le_sum (range W.qG) (fun r => (1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * ε + a.kem r + a.prf r +
      mlweFactor ρ * a.mlwe r ^ expo + endFactor ρ c * a.last r + if c = .strong then a.msis r else 0) (2 ^ 64 * ε)
    fun r _ => by obtain ⟨k, p, m, l, s⟩ := pos r; linarith only [j, k, p, m, l, s]
  rw [card_range, nsmul_eq_mul, show (W.qG : ℝ) = 2 ^ 64 by rw [hR]; norm_num] at s
  have z : 0 ≤ (59 + W.qRun / 2 ^ 15 + 2001 / 1000 * M.devices + 1001 / 1000 * M.messages) * ε := by positivity
  unfold side; linarith only [s, z, id0, rp0, e]
end Rime.Estimates.Repair.Closed
