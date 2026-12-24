import Refine.GyreHelped.Proof.OracleRun
import Refine.GyreHelped.Proof.OracleCode
import Refine.GyreHelped.Proof.OracleKeys
import Refine.GyreHelped.Proof.OracleCount
import Refine.GyreHelped.Proof.Game
import Common.OracleGames.Proof.WholeTop
/-! # The game under random oracles -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

open MeasureTheory
instance {N : ℕ} (z : Point) : DiscreteMeasurableSpace (z.V N) := ⟨fun _ => trivial⟩
instance {N : ℕ} (z : Point) : Countable (z.V N) := by cases z <;> infer_instance

theorem Sim.law_eq {p p' : Pg Prop} (c : Sim Eq p p') : lawOf p True = lawOf p' True := by
  have a := c ind ind ind_le_one fun _ _ e => e ▸ le_rfl
  have b := c (fun a => ind (¬ a)) (fun a => ind (¬ a)) (fun _ => ind_le_one _) fun _ _ e => e ▸ le_rfl
  rw [one_mul, add_zero] at a b
  rw [← mean_ind_true, ← mean_ind_true]
  refine a.antisymm (ENNReal.le_of_add_le_add_right (mean_ind_ne_top (lawOf p') fun a => ¬ a) ?_)
  exact (mean_ind_add_not (lawOf p') id).le.trans ((mean_ind_add_not (lawOf p) id).ge.trans (add_le_add le_rfl b))
/-- A run under each function that a program on the function gives: its chance is that of the program under a table. -/
theorem chance_eq {N : ℕ} {run : ((z : Point) → z.V N) → W.Prog Prop} {G : Reading N Prop}
    (h : ∀ g, Sim Eq (run g) (G.via fun z => pure (g z))) : Measurable (fun g => W.env.law (run g) True) ∧
      chance run = (mean (lawOf (G.serve look fun _ => none)) fun r => ind r.1).toReal := by
  have e : (fun g => W.env.law (run g) True) = fun g => mean (Common.fixed g G) ind :=
    funext fun g => (h g).law_eq.trans (by rw [lawOf_via, mean_ind_true])
  refine ⟨e ▸ measurable_fixed G ind, congrArg ENNReal.toReal ?_⟩
  rw [e, look_eq, lawOf_serve_peek, ← mean_map (f := Prod.fst)]
  exact (drawn _ _ _ (Point.law N) G ind).symm.trans (congrArg (mean · ind) (lazy_eq_lawWith _ G _))

theorem Sim.mean_le {p p' : Pg Prop} (c : Sim (· → ·) p p') : mean (lawOf p) ind ≤ mean (lawOf p') ind := by
  simpa using c ind ind ind_le_one fun _ _ => ind_mono
/-- The first program wins at most `φ` more often. -/
def Near {σ : Type} (φ : ℝ≥0∞) (p : Pg (Prop × σ)) (p' : Pg Prop) : Prop := mean (lawOf p) (fun r => ind r.1) ≤ mean (lawOf p') ind + φ
theorem Pays.near {α β σ : Type} {Rel : α → β → Prop} {φ Φ p p'} {f : α → Pg (Prop × σ)} {f' : β → Pg Prop} (c : Pays Rel φ p p' Φ)
    (h : ∀ a b, Rel a b → Near (Φ a) (f a) (f' b)) : Near φ (p >>= f) (p' >>= f') := by
  simp only [Near, lawOf, law_seq, mean_bind]
  exact c _ _ (fun _ => mean_ind_le_one _ _) h
theorem Near.same {α σ : Type} {φ} (l : PMF α) {f : α → Pg (Prop × σ)} {f' : α → Pg Prop} (h : ∀ a, Near φ (f a) (f' a)) :
    Near φ (sample l >>= f) (sample l >>= f') := (Pays.of_sim (Sim.refl _)).near fun a _ e => e ▸ h a
theorem Near.lost {σ : Type} {φ} (s : σ) (p' : Pg Prop) : Near φ (pure (False, s)) p' := by
  rw [Near, lawOf, Env.law_pure, mean_pure, ind_neg not_false]; exact bot_le

section Run
variable (P : Setting) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (share : Fin P.N → Layer.KeyShare lock P.N)
  (pair : Pairs P.N (Fin 32 → Fin 256)) (B : Prog (Query P.N) Query.Reply (Bytes × Bytes)) (φ : Verdict)
/-- The run as a program on the function. -/
def runOn : Reading P.N Prop := sample (unif (Pairs P.N (Fin 32 → Fin 256))) >>= fun hidden =>
  Wins P C φ <$> (B.serve (mid P C K share fun j i => ofFn (pair j i)) (Mid.start P)).via (ren (pairKey C pair hidden))
variable {P} [Wide]
theorem run_sim {p} (hp : IsPublic p P) (g) : Sim Eq (realRun P p C K share pair B φ g) ((runOn P C K share pair B φ).via fun z => pure (g z)) := by
  simp only [realRun, runOn, via_bind, via_sample, via_map]
  refine Sim.same _ fun hidden => ?_
  obtain ⟨f, e, hf⟩ := some?_exists (exists_signers P share K fun j i => if j ∈ C ∨ i ∈ C then pair j i else hidden (min j i) (max j i))
  erw [e]
  exact code_eq hp g C K share pair hidden hf B φ
theorem pend_emb (T : Table P.N) : pend (emb C T) ≤ Tab.size T :=
  Set.encard_le_encard_of_injOn (f := fun y => Point.head (lockInp y.1 y.2.1.1 y.2.2)) (fun _ h => h.1) fun x _ y _ e => by
    obtain ⟨a, b, c⟩ := lockInp_inj P.signers.2.2 (Point.head.inj e)
    exact Prod.ext a (Prod.ext (Subtype.ext b) c)
omit [Wide] in
theorem digs_le {N : ℕ} (T : Table N) : digs T ≤ Tab.size T :=
  Set.encard_le_encard_of_injOn (f := Point.dig) (fun _ h => h) fun _ _ _ _ => Point.dig.inj
theorem run_near {sk : Pair} (ht : P.t = image P.a.2 sk) {Q₀ Q R : ℕ} (hQ : B.Calls Query.isHash Q) (hR : B.Calls Query.isRound R)
    {T : Table P.N} (nc : NoClash T) (hT : Tab.size T ≤ Q₀) :
    Near ((Q₀ + Q : ℕ) * (2 ^ 256)⁻¹ + ((Q₀ + Q : ℕ) * εq + (Q + 3 * R : ℕ) * δd (Q₀ + Q + 3 * R))) ((runOn P C K share pair B φ).serve look T)
      ((B.serve (lazyShim P C fun j i => ofFn (pair j i)) ((Mid.start P).1, [], T)).serve (model sk C K share) .empty >>= fun r =>
        pure (φ r.1.1 (r.2.Signed C))) := by
  have a := keys_le P.signers.2.2 C pair _ (mid_calls P C K share (fun j i => ofFn (pair j i)) B hQ (Mid.start P)) T hT
    (F := fun r => ind (Wins P C φ r)) fun _ => ind_le_one _
  have b := run_pays (C := C) (K := K) (share := share) (key := fun j i => ofFn (pair j i)) (D := Q₀ + Q + 3 * R) ht B hQ hR nc
    (by grw [digs_le, hT]; push_cast; rw [add_assoc]) (fun r => ind (Wins P C φ r.1)) (fun r => ind (φ r.1.1 (r.2.Signed C)))
    (fun _ => ind_le_one _) fun r r' ⟨e, k⟩ => by
      rw [add_zero, Wins, e, ← k]; rfl
  rw [lawOf_serve_peek] at b
  have c : pot (Q₀ + Q + 3 * R) (Q + 3 * R) Q (emb C T) ≤ (Q₀ + Q : ℕ) * εq + (Q + 3 * R : ℕ) * δd (Q₀ + Q + 3 * R) := by
    unfold pot
    grw [pend_emb, hT]
    simp only [ENat.toENNReal_coe, Nat.cast_add, add_mul, le_rfl]
  simp only [Near, runOn, look_eq, lawOf_serve_peek, mean_lawWith_sample_seq, mean_lawWith_map, bind_pure_comp, lawOf, Env.law_map, mean_map]
  refine a.trans ?_
  grw [b, c]
  exact le_of_eq (by ring)
end Run

theorem first_pays {N : ℕ} {α : Type} (p : Reading N α) {Q₀ D : ℕ} (hp : p.Calls (fun _ => true) Q₀) (hD : Q₀ ≤ D) (c : ℝ≥0∞) :
    Pays (fun r r' => r = r' ∧ NoClash r.2 ∧ Tab.size r.2 ≤ Q₀) (Q₀ * δd D + c) (p.serve look fun _ => none) (p.serve look fun _ => none)
      fun _ => c := by
  refine (Pays.serve (Inv := fun a _ (T T' : Table N) => T = T' ∧ NoClash T ∧ Tab.size T + a ≤ Q₀) (Ψ := fun a _ _ => a * δd D + c)
    (E := fun _ => c) ?_ (fun _ _ _ => le_add_self) p hp hp ⟨rfl, fun _ _ _ h => by simp at h, by simp [Tab.size, Tab.dom]⟩).imp
      fun r r' ⟨e, _, _, k, n, s⟩ => ⟨⟨Prod.ext e k, n, le_self_add.trans s⟩, le_rfl⟩
  rintro z T _ a b ha - ⟨rfl, n, s⟩
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, (Nat.sub_add_cancel ha).symm⟩
  have less : (a : ℝ≥0∞) * δd D + c ≤ (a + 1 : ℕ) * δd D + c := by gcongr; omega
  have room (v) : Tab.size (update T z (some v)) + a ≤ Q₀ := by
    refine le_trans ?_ s
    grw [Tab.size_update_le, Nat.cast_add, add_assoc, add_comm 1, Nat.cast_one]
  simp only [Bool.toNat_true, Nat.add_sub_cancel, look_eq]
  rcases k : T z with _ | v
  swap
  · rw [peek_some _ k]
    exact .pure ⟨rfl, rfl, n, le_trans (by gcongr; omega) s⟩ less
  rw [peek_none _ k]
  rcases z with z | z | z
  · refine (Pays.draw (Φ := fun _ => a * δd D + c) (unif Dig) (fun v => ∀ y, T (.dig y) ≠ some v) ?_).bind ?_
    · rw [mean_add_const]
      grw [clash_le (D := D) ((digs_le T).trans (le_self_add.trans (s.trans (by exact_mod_cast hD))))]
      exact le_of_eq (by push_cast; ring)
    · rintro v _ ⟨rfl, ok⟩
      exact .pure ⟨rfl, rfl, noClash_put n ok, room v⟩ le_rfl
  all_goals
    refine (Pays.of_sim (Sim.refl _)).bind ?_
    rintro v _ rfl
    exact .pure ⟨rfl, rfl, noClash_other n rfl _, room v⟩ less

theorem cost_le {a b : ℝ≥0∞} (hb : b ≠ ⊤) (Q R : ℕ) (h : a ≤ b + (Q * (2 ^ 256)⁻¹ + (Q * εq + (Q + 3 * R : ℕ) * δd (Q + 3 * R)))) :
    a.toReal ≤ b.toReal + liftCost Q R := by
  have h1 : (Q : ℝ≥0∞) * (2 ^ 256)⁻¹ ≠ ⊤ := by finiteness
  have h2 : (Q : ℝ≥0∞) * εq ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp [εq, q])
  have h3 : ((Q + 3 * R : ℕ) : ℝ≥0∞) * δd (Q + 3 * R) ≠ ⊤ := by unfold δd; finiteness
  refine (toReal_le_add hb (by simp only [ne_eq, ENNReal.add_eq_top, h1, h2, h3, or_self, not_false_eq_true]) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add h1 (ENNReal.add_ne_top.2 ⟨h2, h3⟩), ENNReal.toReal_add h2 h3]
  simp only [liftCost, εq, δd, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  push_cast
  ring

theorem eachKey [Wide] : EachKey := by
  intro P p s C K share pair B φ Q R hp ht hQ hR
  obtain ⟨m, e⟩ := chance_eq (run_sim C K share pair B φ hp)
  refine ⟨m, e ▸ cost_le (PMF.apply_ne_top _ _) Q R ?_⟩
  have := run_near C K share pair B φ ht (Q₀ := 0) hQ hR (T := fun _ => none) (fun _ _ _ h => nomatch h) (by simp [Tab.size, Tab.dom])
  rwa [Near, mean_ind_true, zero_add] at this

/-- The game as a program on the function. -/
def gameOn (P₀ : Setting) (B : RealForger P₀.N) : Reading P₀.N Prop := do
  let rho ← sample (unif Rho); let s ← sample Stock.key
  let P : Setting := { P₀ with a := (rho, expand rho), t := image (expand rho) s }
  let ((C, named), pair, x) ← B.first ((rho, expand rho), P.t)
  if P.T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin P.N → Fin 284 → F11))
    let K : Fin P.N → Fin 284 → F11 := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (P.T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin P.N → Fin (P.T - 1) → Fin 256 → F11))
    let share : Fin P.N → Layer.KeyShare lock P.N := fun j =>
      (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock (expand rho) s (K i)) (cσ i) j)
    match some? (IsPublic · P) with
    | none => pure False
    | some p => runOn P C K share pair (B.rest x fun j => if j ∈ C then some (share j) else none) fun out signed =>
        (∃ u v : Slice U8, bytes u.val = out.1 ∧ bytes v.val = out.2 ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) ∧
          ¬ signed out.1
theorem matrix_seq {α : Type} (f : Rho × Mat → Pg α) : (W.matrix >>= f : Pg α) = sample (unif Rho) >>= fun rho => f (rho, expand rho) := rfl
theorem game_sim [Wide] (P₀ : Setting) (B : RealForger P₀.N) (g) : Sim Eq (realGame P₀ B g) ((gameOn P₀ B).via fun z => pure (g z)) := by
  unfold realGame gameOn
  erw [matrix_seq]
  simp only [via_bind, via_sample]
  refine Sim.same _ fun rho => Sim.same _ fun s => Sim.same _ ?_
  rintro ⟨⟨C, named⟩, pair, x⟩
  dsimp only
  split_ifs
  · exact .pure rfl
  simp only [via_bind, via_sample]
  refine Sim.same _ fun K₀ => Sim.same _ fun c1 => Sim.same _ fun cσ => ?_
  generalize hp : some? _ = o
  rcases o with _ | p
  · exact .pure rfl
  · exact run_sim (P := { P₀ with a := (rho, expand rho), t := image (expand rho) s }) C _ _ pair _ _ (by have := some?_spec hp; exact this) g

theorem lifts [Wide] : Lifts := by
  intro P₀ B n Q₀ Q R hB
  obtain ⟨m, e⟩ := chance_eq (game_sim P₀ B)
  refine ⟨m, e ▸ cost_le (PMF.apply_ne_top _ _) _ R ?_, lifts_counts P₀ B n Q₀ Q R hB⟩
  rw [← mean_ind_true]
  let c : ℝ≥0∞ := (Q₀ + Q : ℕ) * (2 ^ 256)⁻¹ + ((Q₀ + Q : ℕ) * εq + (Q + 3 * R : ℕ) * δd (Q₀ + Q + 3 * R))
  refine le_trans (show Near (Q₀ * δd (Q₀ + Q + 3 * R) + c) _ (Layer.game H expand P₀.T (fromReal P₀ B)) from ?_)
    (le_of_eq (congrArg _ (by simp only [c]; push_cast; ring)))
  unfold gameOn Layer.game
  erw [matrix_seq]
  simp only [serve_seq, serve_sample, bind_map_left, fromReal, LawfulMonad.bind_assoc]
  refine Near.same _ fun rho => Near.same _ fun s => (first_pays _ (hB.1 _) (by omega) c).near ?_
  rintro ⟨⟨⟨C, named⟩, pair, x⟩, T⟩ _ ⟨rfl, nc, hT⟩
  simp only [pure_bind]
  split_ifs
  · exact .lost _ _
  simp only [serve_seq, serve_sample, bind_map_left]
  refine Near.same _ fun K₀ => Near.same _ fun c1 => Near.same _ fun cσ => ?_
  generalize hp : some? _ = o
  rcases o with _ | p
  · exact .lost _ _
  have hp := some?_spec hp
  refine (run_near (P := { P₀ with a := (rho, expand rho), t := image (expand rho) s }) C _ _ pair _ _ (sk := s) rfl (hB.2 x _).2.1
    (hB.2 x _).2.2 nc hT).trans (add_le_add ?_ le_rfl)
  refine Sim.mean_le (Sim.same _ fun r => ?_)
  by_cases win : ∃ u v : Slice U8, bytes u.val = r.1.1.1 ∧ bytes v.val = r.1.1.2 ∧
      mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true
  · exact Sim.congr_right (congrArg (fun x : Pg Prop => x >>= _) (accepts_of hp win)) (Sim.pure fun t => ⟨trivial, t.2⟩)
  · exact Sim.of_forall _ fun _ t => absurd t.1 win

theorem unforgeableRO [Wide] : UnforgeableRO := by
  intro P₀ B n Q₀ Q R L hB hL
  obtain ⟨-, h1, h2⟩ := lifts P₀ B n Q₀ Q R hB
  have := layerUnforgeable65' H expand lock P₀.N P₀.T n Q L (fromReal P₀ B) h2 (by have := P₀.signers; unfold q; omega) hL
  have c : ((@Fintype.card lock.F lock.fin : ℕ) : ℝ) = (q : ℝ) ^ 11 := (congrArg Nat.cast card_F11).trans (Nat.cast_pow _ _)
  rw [c] at this
  exact h1.trans (add_le_add this le_rfl)
end Refine.GyreHelped
