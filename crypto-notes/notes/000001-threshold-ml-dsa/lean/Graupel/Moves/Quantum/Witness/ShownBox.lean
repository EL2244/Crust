import Graupel.Moves.Quantum.Witness.ShownSpec
import Graupel.Moves.Witness.LimitCca
import Quantum.Proof.BaseServe
/-! # A classical player of the box that makes one call with a string -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold Quantum Quantum.Puncture Adaptive.Tables
open Graupel.Reshare.Moves.Control.Paths
open Graupel.Adaptive.Control (top)
open scoped ENNReal
variable {K G α β : Type} {RG : G → Type} {M : Box K}

theorem serve_after' {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} {T : Regs} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (fin : α → σ → Prog Q' R' β) (p : Prog Q R γ) (k : γ → Tree T Q R α) (s : σ) :
    (after p k).serve h fin s = after (p.serve h s) fun r => (k r.1).serve h fin r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih => exact (congrArg _ (funext fun r => ih _ _)).trans (after_bind ..).symm
theorem lazy_leaves {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {a : α} {p : Prog Z V α} (h : Leaves (· = a) p) (T) :
    lazy ν p T = .pure a := by
  induction p generalizing T with
  | ret b => exact congrArg _ h
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b) T)).trans (PMF.bind_const ..)
  | ask x k ih =>
    unfold lazy
    split
    exacts [ih _ (h _) T, (congrArg (PMF.bind _) (funext fun b => ih b (h b) _)).trans (PMF.bind_const ..)]
variable (RG) in
/-- Calls to the environment, and calls of the oracle with the string c on inputs that meet ok. The state says whether such a
call was made. -/
def spying (c : K) (ok : M.X → Prop) : Rule (Box.Call.Reply M RG) Bool :=
  ⟨fun x _ => (∃ y, x = .other y) ∨ ∃ y, x = .hash (fun _ => .str c) y ∧ ok y, fun | .other _ => fun b _ b' => b' = b | _ => fun _ _ b' => b' = true⟩
section
variable {G' Z : Type} {R' : G' → Type} {pt : M.State → (Fin M.ν → M.Place) → M.X → Z} {dc up} {T : Regs} {c : K} {ok : M.X → Prop}
  {s : M.State} {e : M.E} {ψ : T.Basis → ℂ} {fin : α → M.State → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) β} {p : Prog (M.Call G) (Box.Call.Reply M RG) α}
theorem host_other (y : G) : Leaves (·.2 = s) (Box.host (RG := RG) (R' := R') pt dc up (.other y) s) := Leaves.map _ (.of_forall (fun _ => rfl) _)
theorem watch_found (holds : ∀ y, ok y → s.Holds (G := G) e (.hash (fun _ => .str c) y)) (h : Walk (spying RG c ok) p false fun y => y.2 = true) :
    Leaves (∃ b, · = .found b) ((watch (Box.host pt dc up) fin (·.Holds e) (·.Ends e) (after (S := T) p .ret) s).shadow ψ) := by
  induction p with
  | ret a => cases h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rw [after_ask, watch]
    rcases h.1 with ⟨y, rfl⟩ | ⟨y, rfl, o⟩
    · rw [if_neg (by exact id), if_neg (by simp [Box.State.Ends, Box.State.Holds]), shadow_after]
      exact (host_other y).bind fun r e => e ▸ ih r.1 (h.2 r.1 false rfl)
    · rw [if_pos (holds y o)]; exact ⟨_, rfl⟩
theorem watch_missed (misses : ∀ y, ok y → ¬ s.Holds (G := G) e (.hash (fun _ => .str c) y)) {b P} (h : Walk (spying RG c ok) p b P) :
    Leaves (¬ ∃ b, · = .found b) ((watch (Box.host pt dc up) fin (·.Holds e) (·.Ends e) (after (S := T) p .ret) s).shadow ψ) := by
  induction p generalizing b with
  | ret a => rw [after_ret, watch, shadow_after]; exact (top _).bind fun _ _ => nofun
  | draw q k ih => exact fun a => ih a (h a)
  | ask x k ih =>
    rw [after_ask, watch]
    rcases h.1 with ⟨y, rfl⟩ | ⟨y, rfl, o⟩
    · rw [if_neg (by exact id), if_neg (by simp [Box.State.Ends, Box.State.Holds]), shadow_after]
      exact (host_other y).bind fun r e => e ▸ ih r.1 (h.2 r.1 b rfl)
    · rw [if_neg (misses y o)]
      split_ifs
      · exact nofun
      rw [shadow_after]
      refine Leaves.bind (P := (·.2 = s)) ?_ fun r e => e ▸ ih r.1 (h.2 r.1 true rfl)
      unfold Box.host
      dsimp only
      split_ifs
      exacts [fun _ => rfl, rfl]
end

theorem plant_key (e : M.E) (i z) : (Box.plant e i z).key e = i.2.2 := by simp [Box.plant]
theorem plant_pub (e : M.E) (i z) : (Box.plant e i z).pub.2 e = i.2.1 := by simp [Box.plant]
theorem plant_other {e e' : M.E} (n : e' ≠ e) (i z) : ∃ ek, (Box.plant e i z).key e' = (M.enc ek (z.2 e')).2 := ⟨_, update_of_ne n ..⟩
variable [Fintype K] [Nonempty K] (ν : (z : G) → PMF (RG z))
theorem cca_ge {n : ℕ} (sure : Prop) [Decidable sure] {D : M.EK × M.CT × K → Prog (G ⊕ M.CT) (Two RG fun _ => Option K) Prop}
    (real : sure → ∀ ek u, Leaves id (D (ek, M.enc ek u))) (bad : M.CT → M.Coins → Set K) (few : ∀ c z, (bad c z).encard ≤ n)
    (ideal : ∀ ek c u, ∃ k, D (ek, c, u) = .draw (unif M.Coins) k ∧ ∀ z, u ∉ bad c z → Leaves Not (k z)) :
    (if sure then 1 else 0) - n / Fintype.card K ≤ (M.kem G RG).cca (.random ν) D := by
  unfold Common.Kem.cca Env.Pr
  simp only [Graupel.Out.law_random]
  refine sub_le_sub ?_ ((ENNReal.toReal_mono (b := n / Fintype.card K) (ENNReal.div_ne_top (by simp) (by simp)) ?_).trans_eq (by simp))
  · split_ifs with h
    swap; · exact ENNReal.toReal_nonneg
    rw [lazy_leaves (a := True) ν]; · simp
    exact fun _ u _ => Adaptive.After.leaves_via' _ ((real h _ u).mono fun _ => eq_true)
  refine (mean_bind_apply ..).trans_le (mean_le _ fun sd _ => (mean_bind_apply ..).trans_le (mean_le _ fun v _ => (mean_bind_apply ..).trans_le
    ((mean_mono (g' := fun u => mean (unif M.Coins) fun z => ind (u ∈ bad (M.enc (M.gen sd).1 v).1 z)) _ fun u _ => ?_).trans
      ((mean_comm ..).trans_le (mean_le _ fun z _ => mean_unif_set _ n (few _ z))))))
  obtain ⟨k, e, h⟩ := ideal (M.gen sd).1 (M.enc (M.gen sd).1 v).1 u
  show lazy ν ((D ((M.gen sd).1, (M.enc (M.gen sd).1 v).1, u)).via _) _ True ≤ _
  rw [e]
  refine (mean_bind_apply ..).trans_le (mean_mono _ fun z _ => ?_)
  by_cases m : u ∈ bad (M.enc (M.gen sd).1 v).1 z
  · rw [ind_pos m]; exact PMF.coe_le_one ..
  · exact (DFunLike.congr_fun (lazy_leaves (a := False) ν (Adaptive.After.leaves_via' _ ((h z m).mono fun _ => eq_false)) _) True).trans_le (by simp)
/-- The advantage for the encapsulation e, if the player makes its call on each path. -/
theorem advantage_ge {A : M.Player RG α} {p : M.Public → Prog (M.Call G) (Box.Call.Reply M RG) α} (tree : ∀ pub, A.tree pub = after (p pub) .ret)
    {c : M.Public → K} {ok : M.Public → M.X → Prop} (walk : ∀ pub, Walk (spying RG (c pub) (ok pub)) (p pub) false fun y => y.2 = true)
    (e : M.E) {n : ℕ} (sure : Prop) [Decidable sure] (bad : M.CT → M.Coins → Set K) (few : ∀ c z, (bad c z).encard ≤ n)
    (real : sure → ∀ ek u z, let s := Box.plant e (ek, M.enc ek u) z; ((¬ ∃ e' ≠ e, s.key e' = s.key e) → Box.Distinct s.pub) ∧
      ∀ y, ok s.pub y → s.Holds (G := G) e (.hash (fun _ => .str (c s.pub)) y))
    (ideal : ∀ ek x u z, u ∉ bad x z → let s := Box.plant e (ek, x, u) z; (¬ ∃ e' ≠ e, s.key e' = s.key e) ∧
      ∀ y, ok s.pub y → ¬ s.Holds (G := G) e (.hash (fun _ => .str (c s.pub)) y)) :
    (if sure then 1 else 0) - n / Fintype.card K ≤ Box.advantage (.random ν) A e := by
  refine cca_ge ν sure (fun h ek u => Leaves.map _ (Leaves.map _ (Key.leaves_served (P := (∃ b, · = Verdict.found b)) _ (fun z => ?_) _))) bad few
    fun ek x u => ⟨_, rfl, fun z m => Leaves.map _ (Leaves.map _ (Key.leaves_served (P := (¬ ∃ b, · = Verdict.found b)) _ ?_ _))⟩
  · dsimp only
    split_ifs with a b
    · exact ⟨_, rfl⟩
    · rw [tree]; exact watch_found (real h ek u z).2 (walk _)
    · exact (b ((real h ek u z).1 a)).elim
  · dsimp only
    rw [if_neg (ideal ek x u z m).1]
    split_ifs
    · rw [tree]; exact watch_missed (ideal ek x u z m).2 (walk _)
    · exact nofun

/-! ## The two slots -/
abbrev toyBox (σ : Seeded showing) := box singles σ fun _ => 1
def slotOf (c : Fin 2) : Slot singles fun _ => 1 := ⟨(c, 0), 0, by simp⟩
theorem slots_onto : Surjective slotOf := by
  rintro ⟨⟨c, i⟩, j, lt⟩
  have i0 : i = 0 := by
    by_contra n
    rw [if_neg (by simpa using n)] at lt; cases lt
  subst i0
  obtain rfl : j = 0 := by simpa using lt
  exact ⟨c, rfl⟩
theorem sum_ge {σ : Seeded showing} {A : (toyBox σ).Player RG α} (h : ∀ pub, ∃ p, A.tree pub = after p .ret ∧ Walk (spying RG (pub.2 (slotOf 0))
      fun y : Twin showing => sentIn y.input = some (pub.2 (slotOf 0))) p false fun y => y.2 = true) :
    1 - 6 / 2 ^ 256 ≤ ∑ e, Box.advantage (.random ν) A e := by
  choose p tree walk using h
  have one (e) : (if e = slotOf 0 then 1 else 0) - (3 : ℕ) / Fintype.card Key ≤ Box.advantage (.random ν) A e := by
    refine advantage_ge (n := 3) ν tree walk e _ (fun x z => {x, z.2 (slotOf 0), z.2 (slotOf 1)}) (fun _ _ => (Set.encard_insert_le ..).trans
      ((add_le_add_left ((Set.encard_insert_le ..).trans_eq (by rw [Set.encard_singleton])) 1).trans_eq (by norm_num))) ?_ ?_
    · rintro rfl ek u z s
      refine ⟨fun a x y e => by_contra fun n => a ?_, fun y o => ⟨id, 0, rfl, o⟩⟩
      obtain ⟨x, rfl⟩ := slots_onto x; obtain ⟨y, rfl⟩ := slots_onto y
      fin_cases x <;> fin_cases y
      exacts [(n rfl).elim, ⟨_, Ne.symm n, e.symm⟩, ⟨_, n, e⟩, (n rfl).elim]
    · intro ek x u z m s
      have key : s.key e = u := plant_key ..
      refine ⟨fun ⟨e', n, a⟩ => m ?_, fun y o ⟨_, j, a, b⟩ => m (.inl ?_)⟩
      · obtain ⟨c, rfl⟩ := slots_onto e'
        have : u = z.2 (slotOf c) := (key.symm.trans a.symm).trans (plant_other n ..).choose_spec
        fin_cases c
        exacts [.inr (.inl this), .inr (.inr this)]
      · exact key.symm.trans ((Box.Place.str.inj a).symm.trans ((Option.some.inj (o.symm.trans b)).trans (plant_pub (M := toyBox σ) ..)))
  have few : (Fintype.card (Slot singles fun _ => 1) : ℝ) ≤ 2 := by exact_mod_cast Fintype.card_le_of_surjective _ slots_onto
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  refine le_trans ?_ (sum_le_sum fun e _ => one e)
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ, nsmul_eq_mul, card]
  have := mul_le_mul_of_nonneg_right few (show (0 : ℝ) ≤ (3 : ℕ) / 2 ^ 256 by positivity)
  push_cast at this ⊢; linarith
end Graupel.Reshare.Moves.Steady.Control
