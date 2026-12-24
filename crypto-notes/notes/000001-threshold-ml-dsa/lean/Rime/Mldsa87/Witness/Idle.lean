import Rime.Mldsa87.Proof.Closed.Join
import Rime.Mldsa87.Proof.End.Faces.Small
import Rime.Mldsa87.Statement.Numbers
/-! # Rime at ML-DSA-87: the right sides of the bound with numbers can be small, the premises are met, and the limits of
scale -/
open Rime.Mldsa87.Identity Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Closed
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Numbers
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
open Rime.Mldsa87.MaskedForm.Bound.Idle
namespace Quietly
section Problems
variable {I Q Q' I' Z Z₀ α α' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem env_zero (E : Common.Env Q R) {p : Prog Q R Prop} (h : Only Any (¬ ·) p) : E.Pr p = 0 := by
  have z (s : E.σ) : (lawWith E.answer p s).map Prod.fst True = 0 := by
    induction p generalizing s with
    | ret a => rw [lawWith, PMF.pure_map]; exact (PMF.pure_apply _ _).trans (if_neg fun e : True = a => h (e ▸ trivial))
    | draw q k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
    | ask x k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih _ (h.2 _), mul_zero, tsum_zero]
  simp only [Common.Env.Pr, Common.Env.law, PMF.bind_apply, z, mul_zero, tsum_zero, ENNReal.toReal_zero]
theorem hedged_zero {L : Scheme} (d : L.Sig) {B : Forger L} (h : ∀ vk, Only None (· = none) (B vk)) :
    Identity.hedged L ((Identity.strip L d).run B) = 0 := by
  have e vk : Only Any (·.1 = []) ((Identity.strip L d).run B vk) :=
    run_quiet (Identity.strip L d) Any vk trivial h fun a s e _ => by subst e; exact rfl
  refine env_zero _ ((only_all _).bind fun k _ => ((e k.1).serve (K := Any) (fun _ _ _ _ => only_all _) trivial).bind fun y u v => ?_)
  obtain ⟨z, m, -⟩ := v.1
  rw [u.1] at m; cases m
structure Quiet (A : I → Prog Q R α) : Prop where
  out : ∀ i, Only None Any (A i)
theorem Quiet.run {A : I → Prog Q R α} (q : Quiet A) (L : Layer I R α I' R' α') (first : ∀ i, Only (Idle.Below None) Any (L.first i))
    (last : ∀ a s, Only (Idle.Below None) Any (L.last a s)) : Quiet (L.run A) :=
  ⟨fun i => run_quiet L Any i (first i) q.out fun a s _ _ => last a s⟩
theorem only_right {S : Q → Prop} {P : α → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Only (Idle.Below S) P p) :
    Only (Idle.Below S) P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Problems

section Layers
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ)
theorem upper_first (i) : Only (Idle.Below Hosts) (fun y : _ × Up T => y.2.params = none) ((upper C' ld T r).first i) := by
  refine Only.via (S := Hosts) ((only_each fun j => ?_).bind fun _ _ => rfl) fun _ h => only_call h
  split_ifs
  · exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
  · trivial
theorem upper_last {S} (a) {s : Up T} (k : s.params = none) : Only S (· = none) ((upper C' ld T r).last a s) := by
  show Only _ _ (alone (OptionT.run (OptionT.mk (pure s.params) >>= _)))
  rw [k]; exact rfl
theorem streamed_only (rho z) (h : Idle.Below None z) : Only (Idle.Below None) Any (Wide.streamed (T := T) rho z) := by
  rcases z with y | e | (x | x | x | x) | c
  · exact h.elim
  · exact e.elim
  all_goals first
    | exact ⟨trivial, fun _ => trivial⟩
    | (simp only [Wide.streamed]
       split_ifs
       · exact ⟨trivial, fun _ => trivial⟩
       · exact only_each fun _ => only_each fun _ => ⟨trivial, fun _ => trivial⟩)
theorem planted_quiet {B : Wide.Attacker T} (q : Quiet B) : Quiet ((Wide.planted T C' ld r).run B) := by
  refine ⟨fun i => run_quiet (Wide.planted T C' ld r) (·.1.1.params = none) i ?_ q.out fun a s _ k => ?_⟩
  · refine (only_side _).bind fun _ _ => Only.map (P := (·.2.1.params = none))
      (Only.via (S := Idle.Below None) ?_ (streamed_only _)) fun _ e => e
    refine (only_right ((only_sample _).map (P' := Any) fun _ _ => trivial)).bind fun y _ =>
      ((upper_first C' ld r y.1).serve (K := Any) ?_ trivial).map fun _ e => e.1
    rintro (_ | e) s h -
    · obtain ⟨j, rfl⟩ := h
      exact only_right ((only_side _).map fun _ _ => trivial)
    · exact e.elim
  · refine Only.via (S := Idle.Below None) (((upper_last C' ld r (S := None) a k).serve (K := Any) (fun _ _ h => h.elim) trivial).bind
      fun _ _ => trivial) (streamed_only _)
variable {A : Attacker T} (q : Quiet A)
include q
theorem upper_quiet (i) : Only Hosts (· = none) ((upper C' ld T r).run A i) :=
  run_quiet (upper C' ld T r) (fun s : Up T => s.params = none) i (upper_first C' ld r i) q.out fun a _ _ k => upper_last C' ld r a k
theorem forger_zero (i d) : Identity.hedged G.W.identity (forger T i d A) = 0 := by
  refine hedged_zero d fun vk => run_quiet (P := (· = none)) _ Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_quiet (toRedraw T) (fun s : Shell.Now T => s.1.description = none ∧ s.2.forged = none) j ⟨rfl, rfl⟩ q.out
    fun a s _ k => ?_
  show Only _ _ (Shell.low (Shell.found a s))
  unfold Shell.found; rw [k.1, k.2]; exact rfl
theorem kem_late_zero (c j i) : cca G.W.kem ((Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j (i : Fin G.W.qRun)).run
    ((toKem T c C' ld).run ((upper C' ld T r).run A))) = 0 := by
  refine cca_zero fun y => run_quiet (P := Any) (Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j i) (·.2.2.2 = false) y rfl (fun u => ?_)
    fun a s _ k => by show (a && s.2.2.2) = false; rw [k, Bool.and_false]
  refine run_only _ Any u (only_side _) (upper_quiet C' ld r q) ?_ fun _ _ _ _ => only_side _
  rintro _ s ⟨j, rfl⟩ -
  exact Only.via (S := Idle.Below None) (only_side _) fun
    | .inl _, h => h.elim
    | .inr _, _ => only_call trivial
theorem keyed_zero (c i) : prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) = 0 := by
  refine prf_zero (run_quiet (P := (· = false)) _ Any () ((only_sample _).map fun _ _ => trivial) (fun u => ?_) fun a s e _ => e)
  refine run_only (toPrf T c C' ld) (fun s : Box' T => s.won = false) u (Only.side (S₀ := Any) ((only_sample _).bind fun _ _ => rfl))
    (upper_quiet C' ld r q) ?_ fun a s e k => ?_
  · rintro _ s ⟨j, rfl⟩ k
    show Only _ _ ((refuse C' ld 10 s (.own j .host)).via toRandom)
    unfold refuse
    split_ifs
    · exact k
    · exact ⟨trivial, fun _ => k⟩
  · subst e
    refine Only.side (S₀ := Any) ?_
    unfold boxLast
    rw [if_neg (by simp [k])]
    split_ifs <;> exact rfl
end Layers

section Box
variable (F : Core.Frame) {E : Core.Caller F.t} (q : Quiet E)
include q
theorem key_zero (χ w) : mlweAt χ ((Core.toKey F w).run E) = 0 := by
  refine mlwe_zero fun x => run_quiet (Core.toKey F w) (fun s : Core.State => s.dealt = none) x
    ((only_sample _).bind fun _ _ => rfl) q.out fun a s _ k => ?_
  show Only _ _ (Hop.lower (Core.ending _ a s))
  unfold Core.ending; rw [k]; exact rfl
theorem target_zero : selfTarget ((Core.toSis F).run E) = 0 := le_antisymm (hardBox F true q.out).2 ENNReal.toReal_nonneg
theorem renamed_zero : nma (rename ((Core.toMu F).run E)) = 0 ∧ stockMlwe (rename ((Core.toMu F).run E)) = 0 := by
  have a : nma (rename ((Core.toMu F).run E)) + stockMlwe (rename ((Core.toMu F).run E)) ≤ 0 := (endBox .shown F true q.out).2
  have b : 0 ≤ nma (rename ((Core.toMu F).run E)) := ENNReal.toReal_nonneg
  have c : 0 ≤ stockMlwe (rename ((Core.toMu F).run E)) := abs_nonneg _
  exact ⟨by linarith only [a, b, c], by linarith only [a, b, c]⟩
end Box

section Terms
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) {B : Inner ρ W} (q : Quiet B)
include q
theorem key_quiet : Quiet (keyStage B) := q.run _ (fun _ => trivial) fun _ _ => trivial
theorem box_quiet (r) : Quiet (boxStage C' ld r B) :=
  ((planted_quiet C' ld r q).run (Share.toSums C') (fun _ => (only_sample _).map fun _ _ => trivial) fun _ _ => trivial).run
    (Core.Many.toIdeal C') (fun _ => (only_sample _).bind fun _ _ => trivial) fun _ _ => trivial
theorem lattice_zero (χ weak r) : mlweAt χ (mlweDistinguisher 480 weak C' ld r B) = 0 :=
  key_zero (frame ρ W 480) (box_quiet C' ld q r) χ _
theorem end_zero (r) : selfTarget (selfTargetSolver 480 C' ld r B) = 0 ∧ nma (keyOnlyForger 480 C' ld r B) = 0 ∧
    stockMlwe (keyOnlyForger 480 C' ld r B) = 0 :=
  ⟨target_zero (frame ρ W 480) (box_quiet C' ld q r), renamed_zero (frame ρ W 480) (box_quiet C' ld q r)⟩
theorem party_eq (pass : ρ.dist = .uniform ∨ ρ.t < ρ.n) (weak d N) {ε : ℝ} (pos : 0 ≤ ε) :
    partyTerms weak C' ld B ε (identityTerms 0 d B ε N) = (75 + 2 * ρ.n + W.qRun / 2 ^ 15 + 2 * ρ.n * (1 + W.qRun / 2 ^ 22) +
      W.qG * (1001 / 1000 * W.qRun + (3 * ρ.n + 7) / 2)) * ε := by
  have p : Core.passRate (setting ρ W) = 1 := Closed.figures.2 ρ W pass
  have z : (0 : ℝ) ^ expo ρ = 0 := Real.zero_rpow (by linarith only [(expo_mem ρ).2.2])
  have a l : Identity.hedged W.identity (Identity.hedgedForger l d B) = 0 := forger_zero (key_quiet q) l d
  have b l : Identity.hedged W.identity (Identity.hedgedForgerHeads l d B) = 0 :=
    forger_zero ((key_quiet q).run (Whole.toRec _) (fun _ => trivial) fun _ _ => trivial) l d
  have c r j l : cca W.kem (kemDistinguisherLate weak C' ld r j l B) = 0 := kem_late_zero C' ld r (key_quiet q) _ j l
  have e r κ : prf W.prf (prfDistinguisher weak C' ld r κ B) = 0 := keyed_zero C' ld r (key_quiet q) _ κ
  have f r := end_zero C' ld q r
  simp only [partyTerms, identityTerms, runTerms, endTerm, a, b, c, e, (f _).1, (f _).2.1, (f _).2.2, lattice_zero C' ld q, p, z,
    add_zero, zero_add, min_eq_left pos, sum_const, card_range, nsmul_eq_mul, smul_zero, mul_zero]
  ring
end Terms

variable {ρ : Row}
theorem direct_quiet {W : World ρ.n} {w whole} {A : Player (both (code (W := W) w) whole) (Output ρ W)} (q : Quiet A) :
    Quiet (direct A) := by
  have a := q.run (Model.down ρ W (both (code w) whole).Rep) (fun _ => trivial) fun _ _ => trivial
  have b := a.run (toBoth (code w) whole) (fun _ => trivial) fun _ _ => trivial
  unfold direct
  exact b.run (Wide.toWide (code w) whole) (fun _ => trivial) fun _ _ => trivial
theorem inner_quiet {W : World ρ.n} {w whole} {A : Player (both (code (W := W) w) whole) (Output ρ W)} (q : Quiet A) (h) :
    Quiet (inner h A) :=
  direct_quiet (A := Model.moved h A) ⟨fun vk => ((q.out vk).via fun _ e => e.elim).map fun _ _ => trivial⟩
abbrev world (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (g r : ℕ) : World ρ.n :=
  ⟨C, h, Rime.Live.toyScheme, Rime.Live.toyKem, fun _ _ _ _ => 0, g, r, 2 ^ 94, 2 ^ 68, 2 ^ 64⟩
theorem idleAt {whole : Bool} {m g r a b : ℕ} (cap : r ≤ 2 ^ 64) (x u : ℝ)
    (hu : ∀ (ρ : Row) (W : World ρ.n), Closed.Capped W → ρ.t ≤ m → ρ.n ≤ m → eps (Closed.size ρ W whole (2 ^ 128) (2 ^ 93)) ≤ u)
    (hx : 75 + 2 * (m : ℝ) + (r : ℝ) / 2 ^ 15 + 2 * m * (1 + r / 2 ^ 22) + g * (1001 / 1000 * r + (3 * m + 7) / 2) ≤ x)
    (ha : m * (x * u) ≤ 1 / 2 ^ a) (hb : x * u ≤ 1 / 2 ^ b) : IdleAt whole m g r a b := by
  intro ρ hρ nm pass C h few hh
  obtain ⟨⟨t2, tn⟩, -⟩ := (entry ρ hρ).1
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by simp; omega)
  obtain ⟨i, lead⟩ := Live.lead_some (G := setting ρ (world C h g r)) (one_le_two.trans t2) tn ⟨D, d⟩
  have inj (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) :=
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  have len (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by
    rw [List.length_append, List.length_replicate, B.bytes, List.length_ofFn]
  let w : Encoding.Wire (setting ρ (world C h g r)) :=
    ⟨3, "rime/masked-87/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
  let A : Player (both (code w) whole) (Output ρ (world C h g r)) :=
    fun _ => pure ⟨(junk (setting ρ (world C h g r)) (0, [], [])).recoveryData, [], [], []⟩
  have q : Quiet A := ⟨fun _ => trivial⟩
  have e0 : 0 ≤ eps (Closed.size ρ (world C h g r) whole (2 ^ 128) (2 ^ 93)) := by unfold eps; positivity
  have e1 := hu ρ (world C h g r) ⟨cap, le_rfl, le_rfl, le_rfl⟩ (tn.trans nm) nm
  have n : (ρ.n : ℝ) ≤ m := by exact_mod_cast nm
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have one : (75 + 2 * ρ.n + (r : ℝ) / 2 ^ 15 + 2 * ρ.n * (1 + r / 2 ^ 22) + g * (1001 / 1000 * r + (3 * ρ.n + 7) / 2)) *
      eps (Closed.size ρ (world C h g r) whole (2 ^ 128) (2 ^ 93)) ≤ x * u := mul_le_mul (le_trans (by gcongr) hx) e1 e0 x0
  refine ⟨world C h g r, ⟨D, d⟩, i, w, ⟨2 ^ 128, r, g, 2 ^ 93 - 1, 2 ^ 68, 2 ^ 64⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, by unfold overhead; dsimp only; omega⟩,
    ⟨hh, s, lead, cap.trans (by norm_num), fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩,
    ⟨le_rfl, le_rfl, by norm_num, le_rfl, le_rfl⟩,
    ⟨⟨inj _, fun _ _ _ => rfl, inj _, len 2560, fun _ => List.length_replicate⟩, len 1536, .inl rfl⟩,
    ⟨cap, le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, fun _ _ _ _ => by simp [Rime.Live.toyScheme]⟩,
    A, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun d weak => ⟨?_, ?_⟩, end_zero _ i (direct_quiet q)⟩
  · refine (sum_le_card_nsmul _ _ _ fun h' _ => (party_eq (W := counting (world C h g r) h') _ i (inner_quiet q h') pass weak d _ e0).trans_le
      one).trans (le_trans ?_ ha)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg x0 (e0.trans e1))
    exact_mod_cast (card_le_univ _).trans ((Fintype.card_fin _).trans_le nm)
  · exact ((party_eq _ i (direct_quiet q) pass weak d _ e0).trans_le one).trans hb
theorem unit_five (ρ : Row) (W : World ρ.n) (c : Closed.Capped W) (t : ρ.t ≤ 5) (n : ρ.n ≤ 5) : eps (Closed.size ρ W false (2 ^ 128) (2 ^ 93)) ≤ 70001 / 10000 / 2 ^ 128 := by
  have : (ρ.t : ℝ) ≤ 5 := by exact_mod_cast t
  have : (overhead W : ℝ) ≤ 2 ^ 86 := by exact_mod_cast overhead_le c
  unfold eps Closed.size moves Wide.weight; rw [if_pos n, if_neg Bool.false_ne_true]; push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith
theorem unit_eight (ρ : Row) (W : World ρ.n) (c : Closed.Capped W) (t : ρ.t ≤ 8) (_ : ρ.n ≤ 8) : eps (Closed.size ρ W true (2 ^ 128) (2 ^ 93)) ≤ 1380001 / 10000 / 2 ^ 128 := by
  have : (ρ.t : ℝ) ≤ 8 := by exact_mod_cast t
  have : (overhead W : ℝ) ≤ 2 ^ 86 := by exact_mod_cast overhead_le c
  unfold eps Closed.size moves Wide.weight; rw [if_pos rfl]
  split_ifs <;> (push_cast; rw [div_le_iff₀ (by norm_num)]; linarith)
theorem unit_five_whole (ρ : Row) (W : World ρ.n) (c : Closed.Capped W) (t : ρ.t ≤ 5) (n : ρ.n ≤ 5) : eps (Closed.size ρ W true (2 ^ 128) (2 ^ 93)) ≤ 80001 / 10000 / 2 ^ 128 := by
  have : (ρ.t : ℝ) ≤ 5 := by exact_mod_cast t
  have : (overhead W : ℝ) ≤ 2 ^ 86 := by exact_mod_cast overhead_le c
  unfold eps Closed.size moves Wide.weight; rw [if_pos n, if_pos rfl]; push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith
theorem premised : Premised := by
  intro ρ hρ C h few hh
  obtain ⟨⟨t2, tn⟩, n8, -⟩ := (entry ρ hρ).1
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by simp; omega)
  obtain ⟨i, lead⟩ := Live.lead_some (G := setting ρ (world C h 1 8)) (one_le_two.trans t2) tn ⟨D, d⟩
  have inj (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) :=
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  have len (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by
    rw [List.length_append, List.length_replicate, B.bytes, List.length_ofFn]
  exact ⟨world C h 1 8, ⟨D, d⟩, i,
    ⟨3, "rime/masked-87/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩,
    ⟨4, "rime/flags-87/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩,
    ⟨2 ^ 128, 8, 1, 2 ^ 93 - 1, 2 ^ 68, 2 ^ 64⟩, ⟨false, true⟩, ⟨rfl, rfl⟩,
    ⟨hh, s, lead, (by norm_num : 8 ≤ 2 ^ 256), fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩,
    ⟨le_rfl, le_rfl, by norm_num, le_rfl, le_rfl⟩,
    ⟨⟨inj _, fun _ _ _ => rfl, inj _, len 2560, fun _ => List.length_replicate⟩, len 1536, .inl rfl⟩,
    ⟨⟨inj _, fun _ _ _ => rfl, inj _, len 2560, fun _ => List.length_replicate⟩, len 1536, rfl, rfl⟩,
    ⟨(by norm_num : 8 ≤ 2 ^ 64), le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, fun _ _ _ _ => by simp [Rime.Live.toyScheme]⟩, rfl, .inl rfl,
    n8, le_rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
section Scale
variable {W : World ρ.n}
theorem run_lo (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (r : ℕ) (B : Inner ρ W) {ε : ℝ} (h : 0 ≤ ε) :
    (1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * ε + ε / Core.passRate (setting ρ W) ≤ runTerms weak C' ld r B ε := by
  have P0 : 0 ≤ Core.passRate (setting ρ W) := by unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
  have f0 : 0 ≤ mlweFactor ρ := by unfold mlweFactor; split_ifs <;> norm_num
  have l0 : 0 ≤ endFactor ρ weak := by unfold endFactor; split_ifs <;> first | exact f0 | norm_num
  have k0 : 0 ≤ ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, cca W.kem (kemDistinguisherLate weak C' ld r j l B) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have p0 : 0 ≤ ∑ κ, prf W.prf (prfDistinguisher weak C' ld r κ B) := sum_nonneg fun _ _ => abs_nonneg _
  have m0 : 0 ≤ mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ^ expo ρ := Real.rpow_nonneg (abs_nonneg _) _
  have e0 : 0 ≤ endTerm C' ld r B ε := le_min (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (add_nonneg (add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) h)
  have : ε / Core.passRate (setting ρ W) ≤ (mlweFactor ρ * mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ^ expo ρ
        + endFactor ρ weak * endTerm C' ld r B ε + ε) / Core.passRate (setting ρ W) :=
    div_le_div_of_nonneg_right (by have := mul_nonneg f0 m0; have := mul_nonneg l0 e0; linarith) P0
  unfold runTerms; linarith
theorem party_lo (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) {ε : ℝ} (h : 0 ≤ ε) (id : ℝ) :
    (75 + 2 * ρ.n + W.qRun / 2 ^ 15) * ε + id + W.qG * ((1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * ε + ε / Core.passRate (setting ρ W))
      ≤ partyTerms weak C' ld B ε id := by
  unfold partyTerms
  have := card_nsmul_le_sum (range W.qG) (fun r => runTerms weak C' ld r B ε) _ (fun r _ => run_lo weak C' ld r B h)
  rw [card_range, nsmul_eq_mul] at this
  linarith
theorem floor (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) {id : ℝ} (b : 0 ≤ id) (whole q N) (hn : 2 ≤ ρ.n) :
    1 / 2 ^ 215 < partyTerms weak C' ld B (eps (Closed.size ρ W whole q N)) id := by
  have e : (1 : ℝ) / 2 ^ 221 ≤ eps (Closed.size ρ W whole q N) := by
    have : (2 : ℝ) ^ 35 ≤ Closed.size ρ W whole q N := by exact_mod_cast size_ge W whole q N
    unfold eps; linarith
  have h : 0 ≤ eps (Closed.size ρ W whole q N) := by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 221 by positivity]
  have P0 : 0 ≤ Core.passRate (setting ρ W) := by unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
  have a := party_lo weak C' ld B h id
  have n : (2 : ℝ) ≤ ρ.n := by exact_mod_cast hn
  have c : 0 ≤ W.qG * ((1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * eps (Closed.size ρ W whole q N) + eps (Closed.size ρ W whole q N) / Core.passRate (setting ρ W)) := by positivity
  have d : 79 * eps (Closed.size ρ W whole q N) ≤ (75 + 2 * ρ.n + W.qRun / 2 ^ 15) * eps (Closed.size ρ W whole q N) :=
    mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ W.qRun / 2 ^ 15 := by positivity
                                   linarith) h
  linarith
theorem over_one (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) {id : ℝ} (b : 0 ≤ id) (whole : Bool) (N q : ℕ) (ht : 2 ≤ ρ.t)
    (hq : (2 : ℝ) ^ 128 ≤ q) (hR : W.qG = 2 ^ 64) (hN : W.qRun = 2 ^ 64) :
    1 ≤ partyTerms weak C' ld B (eps (Closed.size ρ W whole q N)) id := by
  have s : 3 * q ≤ Closed.size ρ W whole q N := by
    have a : 3 ≤ Wide.weight whole (ρ.t + 1) := by unfold Wide.weight; split_ifs <;> omega
    exact (Nat.mul_le_mul_right q a).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have e : (3 : ℝ) / 2 ^ 128 ≤ eps (Closed.size ρ W whole q N) := by
    have : (3 : ℝ) * q ≤ Closed.size ρ W whole q N := by exact_mod_cast s
    unfold eps; rw [le_div_iff₀ (by positivity)]; norm_num at hq ⊢; linarith
  generalize eps (Closed.size ρ W whole q N) = ε at *
  have h : 0 ≤ ε := by linarith [show (0 : ℝ) ≤ 3 / 2 ^ 128 by positivity]
  have P0 : 0 ≤ Core.passRate (setting ρ W) := by unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
  have a := party_lo weak C' ld B h id
  rw [hR, hN] at a
  have c : 0 ≤ ε / Core.passRate (setting ρ W) := by positivity
  have d : 0 ≤ (ρ.n : ℝ) * ε := by positivity
  push_cast at a
  norm_num at e
  linarith
theorem moves_only (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) {id : ℝ} (b : 0 ≤ id) (whole)
    (hR : W.qG = 2 ^ 64) (hN : W.qRun = 2 ^ 64) :
    (if ρ.n ≤ 5 then 1 / 2 ^ 29 else 1 / 2 ^ 22) ≤ partyTerms weak C' ld B (eps (Closed.size ρ W whole 0 (2 ^ 64))) id := by
  have e : (if ρ.n ≤ 5 then (1 : ℝ) / 2 ^ 157 else 1 / 2 ^ 150) ≤ eps (Closed.size ρ W whole 0 (2 ^ 64)) := by
    have : (0 : ℝ) ≤ overhead W := Nat.cast_nonneg _
    unfold eps Closed.size moves; split_ifs <;> (push_cast; linarith)
  generalize eps (Closed.size ρ W whole 0 (2 ^ 64)) = ε at *
  have h : 0 ≤ ε := le_trans (by split_ifs <;> positivity) e
  have P0 : 0 ≤ Core.passRate (setting ρ W) := by unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
  have a := party_lo weak C' ld B h id
  rw [hR, hN] at a
  have c : 0 ≤ ε / Core.passRate (setting ρ W) := by positivity
  have d : 0 ≤ (ρ.n : ℝ) * ε := by positivity
  push_cast at a
  split_ifs at e ⊢ <;> nlinarith
end Scale
theorem scale : Scale := fun ρ hρ W weak C' ld B whole id b =>
  have z := (entry ρ hρ).1
  ⟨fun q N => floor weak C' ld B b whole q N (z.t.1.trans z.t.2), fun hR hN =>
    ⟨fun q N hq => over_one weak C' ld B b whole N q z.t.1 (by exact_mod_cast hq) hR hN, moves_only weak C' ld B b whole hR hN⟩⟩
end Quietly
theorem idle : Idle :=
  ⟨⟨Quietly.idleAt (by norm_num) 112 _ Quietly.unit_five (by norm_num) (by norm_num) (by norm_num),
    Quietly.idleAt (by norm_num) (10011 / 10000 * 2 ^ 48) _ Quietly.unit_five (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨Quietly.idleAt (by norm_num) 112 _ Quietly.unit_five_whole (by norm_num) (by norm_num) (by norm_num),
    Quietly.idleAt (by norm_num) (10011 / 10000 * 2 ^ 48) _ Quietly.unit_five_whole (by norm_num) (by norm_num) (by norm_num)⟩,
    Quietly.idleAt (by norm_num) 131 _ Quietly.unit_eight (by norm_num) (by norm_num) (by norm_num)⟩
theorem linear : Linear := fun ρ W whole q N a b c => by
  have : overhead W ≤ 2 ^ 22 * (N + 1) := by unfold overhead; omega
  unfold Closed.size; rw [add_mul]; omega
theorem witnesses : Witnesses := ⟨idle, Quietly.premised, Quietly.scale, linear⟩
end Rime.Mldsa87.MaskedForm.Numbers
