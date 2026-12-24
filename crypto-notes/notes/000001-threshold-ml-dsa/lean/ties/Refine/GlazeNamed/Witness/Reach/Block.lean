import Refine.GlazeNamed.Witness.Reach.Pool
import Refine.GlazeNamed.Proof.Carried.Prove
import Refine.GlazeNamed.Proof.Carried.Early
import Glaze.Centred.Game.Proof.Figures.Tables
import Refine.Glaze.Proof.Honest.Reply
import Glaze.Centred.Game.Proof.Argument.Lifts
/-! # The block up to its scores -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
namespace Reach
theorem row_b : row.b = 59343 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have m : row.m₀ = 6 := rfl
  rw [Row.b, Row.scale, m, Int.floor_eq_iff, div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  norm_num
  constructor <;> linarith
theorem row_half : 1700000000 ≤ row.half ∧ row.half ≤ 1900000000 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have m : row.m₀ = 6 := rfl
  have p : 0 < Real.log 2 := by linarith
  have e : row.B ^ 2 / 2 / Glaze.unit = (59343 * 6 / (9 ^ 6 * 6)) ^ 2 / 2 * (3 * 2 ^ 37) * Real.log 2 := by
    rw [Row.B, row_b, Row.scale, m, Glaze.unit]; push_cast; field_simp
  have := abs_le.1 (abs_sub_round (row.B ^ 2 / 2 / Glaze.unit))
  rw [Row.half, Glaze.Game.units]
  rw [e] at this ⊢
  generalize round (_ : ℝ) = v at this ⊢
  norm_num at this
  constructor
  · have : (1700000000 : ℝ) ≤ v := by linarith [this.2]
    exact_mod_cast this
  · have : (v : ℝ) ≤ 1900000000 := by linarith [this.1]
    exact_mod_cast this
def rho₀ : ℤ := roundedUp (Normal.invert glaze.tables.RADIUS_LOW (2 ^ 114)) 48
def units₀ : ℤ := roundedUp (Score.inUnits (-rounded (rounded (59343 ^ 2 * 2 ^ 32 * inverseScale row) 79 * inverseScale row) 126) 0) 56
theorem units_near : -1900000000 ≤ units₀ ∧ units₀ ≤ -1700000000 := by decide +kernel
theorem rho_near : (nats glaze.tables.LOW.val)[0]! ≤ (rho₀ + 2 ^ 53) / 2 ^ 54 ∧ (rho₀ + 2 ^ 53) / 2 ^ 54 ≤ (nats glaze.tables.LOW.val)[0]! + 1 ∧
    (nats glaze.tables.LOW.val)[0]! + 1 ≤ (nats glaze.tables.HIGH.val)[0]! ∧ (nats glaze.tables.HIGH.val)[0]! ≤ (nats glaze.tables.LOW.val)[0]! + 6000 ∧
    (nats glaze.tables.HIGH.val)[0]! < 2 ^ 20 := by decide +kernel
theorem ends_zero : (((nats glaze.tables.LOW.val)[0]! : ℕ) : ℤ) = lowEnd 0 ∧ (((nats glaze.tables.HIGH.val)[0]! : ℕ) : ℤ) = highEnd 0 := by
  have t := Glaze.Game.Qty.tables 0 (by norm_num)
  rw [t.1, t.2]
  decide +kernel
theorem apply_zero (r : Rot) (n : ℕ) : (Rotation.apply r zeros)[n]! = 0 := by
  have e : (List.range 257).foldr (fun t => Rotation.reflect 40 r.vectors[t]! t) (fun i => zeros[i]! * -r.signs[i]!) = fun _ => 0 := by
    simp only [zeros_at, zero_mul]
    generalize List.range 257 = l
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.foldr_cons, ih]
      funext i
      simp [Rotation.reflect, show roundedUp 0 40 = 0 by decide]
  rw [Rotation.apply, e, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases (List.range 257)[n]? <;> rfl
theorem fold_head {α : Type} [Inhabited α] {F : List α × ℕ → ℕ → Run (List α × ℕ)} (hF : ∀ d k y, (F d k).Gives y → ∃ v, y.1 = d.1 ++ [v])
    {a : ℕ} : ∀ {n x j}, ((List.range (n + 1)).foldlM F ([], a)).Gives (x, j) → x ≠ [] ∧ ∃ j', (F ([], a) 0).Gives ([x[0]!], j')
  | 0, x, j, h => by
    simp only [Nat.zero_add, List.range_one, List.foldlM_cons, List.foldlM_nil, run_bind, run_pure] at h
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨v, e⟩ := hF _ _ _ h
    cases e; exact ⟨nofun, _, h⟩
  | n + 1, x, j, h => by
    rw [List.range_succ, List.foldlM_append] at h
    simp only [List.foldlM_cons, List.foldlM_nil, run_bind, run_pure] at h
    obtain ⟨⟨x', j'⟩, h, _, h', rfl⟩ := h
    obtain ⟨v, e⟩ := hF _ _ _ h'
    cases e
    obtain ⟨ne, k⟩ := fold_head hF h
    cases x' with
    | nil => exact (ne rfl).elim
    | cons u x' => exact ⟨nofun, k⟩
theorem fold_lift {σ : Type} {F : σ → ℕ → Option σ} : ∀ {l : List ℕ} {a y}, l.foldlM F a = some y →
    (l.foldlM (fun d k => (liftM (F d k) : Run σ)) a).Gives y
  | [], _, _, h => by cases h; exact run_pure.2 rfl
  | k :: l, a, y, h => by
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact run_bind.2 ⟨b, run_option.2 h1, fold_lift h2⟩

theorem commit_first {O Γ κ} {p p' : Pool} {t seed out n} (idl : p.id.length = 32) (b0 : 0 < p.blocks) (fr : p.state[0]! = .fresh)
    (ht : p.toss = some t) (hn : Γ.perBlock = n + 1) (k : (p.commit O Γ κ (p.id ++ two 0) seed).Gives (out, p')) :
    let F := stream O.H "glaze/commit" [seed, p.id, two κ.id, two 0]
    ∃ drawn j, p' = p.put 0 (.committed drawn (read F 0 32) (padCommit O.H p.id κ.id 0 (read F 0 32))) ∧
      p.attempt O κ t.seed F 0 32 = some (drawn[0]!, j) := by
  have hd := Honest.head_app (f := fun id b => pure (id, b)) (s := []) (b := 0) idl (by norm_num) rfl
  rw [List.append_nil] at hd
  unfold Pool.commit at k
  rw [hd] at k
  simp only [Honest.lift_bind, Pool.names, Honest.need_true (⟨trivial, b0⟩ : True ∧ 0 < p.blocks), fr, ht, orElse,
    Option.elim, run_bind, run_option, run_pure, hn] at k
  obtain ⟨⟨drawn, j⟩, hd, e⟩ := k
  obtain ⟨-, j', k⟩ := fold_head (fun d k y h => by
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 (run_option.1 h); exact ⟨_, rfl⟩) (fold_lift hd)
  obtain ⟨⟨x, j''⟩, k, e'⟩ := Option.map_eq_some_iff.1 (run_option.1 k)
  exact ⟨drawn, j'', (Prod.mk.inj e).2.symm, by rw [← (List.cons.inj (Prod.mk.inj e').1).1]; simpa using k⟩
theorem latent_still {F : Flow} (h : ∀ n < 48, F n = 0) (r : Rot) :
    (Sample.latent still (0, 0) r F 32).1.rho = rho₀ ∧ ∀ n : ℕ, (Sample.latent still (0, 0) r F 32).1.g[n]! = 0 := by
  refine ⟨?_, fun n => ?_⟩
  · have : read F 32 16 = .replicate 16 0 := List.ext_getElem (by simp [Mldsa.read]) fun n h1 _ => by
      simp only [Mldsa.read, List.getElem_ofFn, List.getElem_replicate]
      rw [Honest.read_length] at h1
      exact h (32 + n) (by omega)
    have e : Normal.level 0 + (Normal.wide (.replicate 16 0) * (Normal.level (0 + 1) - Normal.level 0) + (2 ^ 128 - 1)) / 2 ^ 128 = 2 ^ 114 := by
      decide +kernel
    show Normal.radius 0 F 32 = _
    rw [Normal.radius, this, e, if_pos (by norm_num), rho₀]
  · have := apply_zero r n
    simp only [Sample.latent, still]
    rw [List.getElem!_eq_getElem?_getD] at this
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases e : (Rotation.apply r zeros)[n]? with
    | none => rfl
    | some v => rw [e] at this; cases (show v = 0 from this); simp [rounded]
theorem commit_still {Y : Setup} {g : Y.Tables} {X φ B} (hX : ReadsAll X g φ B) {d i S f} {p p' : Pool} {t : Toss} {seed : B32} {sd : Dig} {out n}
    (hL : 48 ≤ Y.L) (tape : ∀ seed b, g (.inl (.inr (.commit seed b))) = (0 : Fin Y.L → Fin 256))
    (hw : ∀ x : Twist .spec, x = g (.inl (.inl (.inr (.inl (.inr (.tossOut sd i 0)))))) → x.shift = 0 ∧ x.shift' = 0)
    (id : p.id = str (0 : B32)) (b0 : 0 < p.blocks) (fr : p.state[0]! = .fresh) (ht : p.toss = some t) (hs : t.seed = str sd)
    (fx : p.fixed[0]! = still) (hn : B.K = n + 1)
    (k : (p.commit (programsFor X d i S B f) (Y.numbers X d.1 B) (keyFor X d i S B) (p.id ++ two 0) (str seed)).Gives (out, p')) :
    ∃ drawn, ∃ x : B32, p' = p.put 0 (.committed drawn (str x) (str (g (.inl (.inl (.inr (.inl (.inl (.padCommit 0 i 0 x))))))))) ∧
      drawn[0]!.1.rho = rho₀ ∧ ∀ n : ℕ, drawn[0]!.1.g[n]! = 0 := by
  obtain ⟨drawn, j, e, k'⟩ := commit_first (by rw [id, str_length]) b0 fr ht hn k
  clear k
  subst e
  have k := k'
  clear k'
  generalize hF : stream _ "glaze/commit" _ = F at k ⊢
  have F0 (n) (hn : n < 48) : F n = 0 := by
    have := congrFun ((tape seed (0, i, 0)).symm.trans (hX.gives (.inr (.commit seed (0, i, 0))) (by norm_num))) ⟨n, hn.trans_le hL⟩
    rw [← hF, id]
    exact (if_neg fun c => absurd c.2 (by omega)).trans ((congrArg _ (Nat.zero_add n).symm).trans this.symm)
  obtain ⟨ps, hps⟩ := exists_str (n := 32) (Honest.read_length F 0 32)
  refine ⟨drawn, ps, ?_, ?_⟩
  · rw [← hps, padCommit, prog_digest _ _ _ _ _ _ (by decide), id]
    exact congrArg (fun c => p.put 0 (.committed drawn _ c)) (hX.gives (.inl (.inr (.inl (.inl (.padCommit 0 i 0 ps))))) (by norm_num)).symm
  obtain ⟨w1, -⟩ := hX.gives (.inl (.inr (.inl (.inr (.tossOut sd i 0))))) (by norm_num)
  have sh : shifts (programsFor X d i S B f).H t.seed i 0 = (0, 0) := by
    rw [shifts, stream_other _ _ _ _ _ _ (by decide), hs]
    exact w1.symm.trans (by rw [(hw _ rfl).1, (hw _ rfl).2]; rfl)
  unfold Pool.attempt at k
  obtain ⟨rot, -, k⟩ := Option.bind_eq_some_iff.1 k
  obtain ⟨_, e1, k⟩ := Option.bind_eq_some_iff.1 k
  obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
  rw [fx, show (keyFor X d i S B).id = i from rfl, sh] at e1
  cases e1
  rw [← (Prod.mk.inj (Option.some.inj k)).1]
  exact latent_still F0 rot
theorem padded_zero (b i : ℤ) (kc : R) {x : Latent} (h : ∀ n : ℕ, x.g[n]! = 0) :
    Score.padded i b kc x = -rounded (rounded (b ^ 2 * 2 ^ 32 * i) 79 * i) 126 := by
  simp only [Score.padded, h, mul_zero, Finset.sum_const_zero, show rounded 0 80 = 0 by decide, zero_add]
theorem score_first {O Γ κ} {p : Pool} {picks drawn f n scores j pick} (h0 : picks[0]! = some pick)
    (k : (History.scoreFold O Γ κ p picks drawn f 0 (n + 1)).Gives (scores, j)) :
    ∃ u j', O.dithered (O.padded (Mldsa.intProduct κ.kappa pick.c) drawn[0]!.1) f 0 = some (u, j') ∧ scores[0]! = p.coins[0]!.e + (u : F) := by
  obtain ⟨-, j', k⟩ := fold_head (fun d k y h => by
    dsimp only at h
    split at h
    · exact ⟨_, by rw [← run_pure.1 h]⟩
    · obtain ⟨_, -, h⟩ := run_bind.1 h; exact ⟨_, by rw [← run_pure.1 h]⟩) k
  simp only [h0, Pool.sentScore, run_bind, run_pure, run_option, zero_mul, Nat.add_zero] at k
  obtain ⟨_, ⟨_, -, ⟨u, a⟩, h, rfl⟩, e⟩ := k
  exact ⟨u, a, h, (List.cons.inj (Prod.mk.inj e).1).1.symm⟩
end Reach

end Refine.Glaze.Play
