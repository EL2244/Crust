import Ml87.Glaze.SmallPool.Proof.Gives
import Ml87.Glaze.Joined.Proof.Engine.HonestMain
import Ml87.Glaze.SmallPool.Statement.Secure
-- At the constants of ML-DSA-87.
/-! # The program on true values, and the tasks that are served -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Heard Results Task Var Cell)
open MoulinUnaided.Engine.Witness (All truly InRun Halts)
variable {G : Setup} {r : Request} {x : Shape} {t : Task G}

theorem Pool.rounds_all {A} (q : Pool A) {P : Form → Prop} (cells) (link : ∀ u lam, ∀ f ∈ q.links cells u lam, P f) (N : ℕ) (h : ∀ u, u.length < N → ∀ f ∈ q.opens cells u, P f) :
    ∀ m u, u.length + m ≤ N → All (G := G) P (q.rounds cells m u)
  | 0, u, _ => ⟨nofun, fun _ => ⟨nofun, fun h => ⟨link u h.v, fun _ => trivial⟩⟩⟩
  | m + 1, u, l => ⟨h u (by omega), fun _ => q.rounds_all cells link N h m _ (by rw [List.length_append, List.length_singleton]; omega)⟩
theorem Pool.rounds_runs {A} (q : Pool A) (cells) : ∀ m u, MoulinUnaided.Engine.Witness.Runs (G := G) (q.rounds cells m u) (m + 3)
  | 0, _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ => rfl⟩⟩⟩
  | m + 1, _ => ⟨Nat.succ_pos _, fun _ => q.rounds_runs cells m _⟩
theorem Pool.rounds_live {A} (q : Pool A) (cells σ g y) : ∀ m u (h : Heard G), (truly σ g y (q.rounds cells m u) h).1 ≠ none
  | 0, _, _ => nofun
  | m + 1, _, _ => q.rounds_live cells σ g y m _ _
theorem Pool.run_cases {A} (q : Pool A) (ok G cells g) : (q.layout ok G).run cells g = .done none ∨ (q.layout ok G).run cells g = q.rounds cells q.R [] := by
  unfold Pool.layout; dsimp only; split_ifs
  exacts [.inr rfl, .inl rfl]
/-- The cells that members hold in shares. -/
def InShares (L : Moulin.Engine.Layout G) (t : Task G) (v : Var) : Prop := InRun L v ∧ ∀ p c, v = .inr (p, c) → ¬ L.Shown t p c
theorem in_shares (ok : x.Accepted r) : ∀ k < r.A, (∀ v, Before r x k (masks r.n r.w x) v → InShares ((onSquares r x).layout True G) t v) ∧
    InShares ((onSquares r x).layout True G) t (.inl (x.spot r k plain)) := fun k hk => by
  have run {v} (h : Inside r x v) : InRun ((onSquares r x).layout True G) v := by simp only [InRun, Pool.layout, if_true, List.length_map]; exact h
  exact ⟨fun v h => ⟨run (h.inside ok hk le_rfl), fun p c e q => (before_apart ok hk h).1 _ q.2 e⟩, run (spot_inside ok hk trivial), nofun⟩
theorem squares_plain (ok : x.Accepted r) (ht : t.to = none) : MoulinUnaided.Engine.Witness.Plain t ((onSquares r x).layout True G) (depth r.n x + 3) := by
  have clear {f : Form} (h : f ∈ reads (InShares ((onSquares r x).layout True G) t)) (p c) (s : ((onSquares r x).layout True G).Shown t p c) : f.1 (.inr (p, c)) = 0 := h _ fun e => e.2 p c rfl s
  refine ⟨fun cells g => ?_, ⟨by have := depth_le (x := x) ok.2.2.1; omega, fun cells g => ?_⟩, fun h => absurd (by simp [Task.new, ht]) h⟩
  · obtain ⟨a, -, b⟩ := opens_read ok (in_shares (G := G) (t := t) ok) cells
    rcases Pool.run_cases (onSquares r x) True G cells g with e | e <;> rw [e]
    exacts [trivial, Pool.rounds_all _ cells (fun u lam f hf => clear (b u lam f hf)) _ (fun u hu f hf => clear (a u hu f hf)) _ _ (zero_add _).le]
  · rcases Pool.run_cases (onSquares r x) True G cells g with e | e <;> rw [e]
    exacts [nofun, Pool.rounds_runs ..]
/-- Fresh values with squares 1, and the given bits and masks. -/
theorem exists_values (ok : x.Accepted r) (f : ℕ → Free r.n r.w) (μ : ℕ → Fp) : ∃ z : Spot → Fp, ∀ k < r.A,
    (∀ i < sources r.n r.w, z (x.spot r k (source i)) * z (x.spot r k (source i)) = root 1 ^ 2) ∧ freeOf r (bits r x 1 z k) = f k ∧ z (x.spot r k plain) = μ k := by
  let pl (p : {p : Fin r.A × Value // Has r.n r.w x p.2}) := x.spot r p.1.1 p.1.2
  have inj : Injective pl := fun p p' e => have := spot_inj ok p.1.1.2 p'.1.1.2 p.2 p'.2 e
    Subtype.ext (Prod.ext (Fin.ext this.1) this.2)
  let g (p : {p : Fin r.A × Value // Has r.n r.w x p.2}) : Fp := match p.1.2 with | source i => if bitOf r (f p.1.1) i then root 1 else -root 1 | mask _ => 0 | plain => μ p.1.1
  refine ⟨extend pl g 0, fun k hk => ?_⟩
  have (i) (hi : i < sources r.n r.w) := (sign_iff root_one _).1 (inj.extend_apply g 0 ⟨(⟨k, hk⟩, source i), hi⟩)
  exact ⟨fun i hi => (this i hi).1, freeOf_iff.2 fun i hi => (this i hi).2, inj.extend_apply g 0 ⟨(⟨k, hk⟩, plain), trivial⟩⟩
/-- **Each list of quartets is reached** by true values on which the program runs. -/
def Reached {Γ : Setting} (t : Task G) (L : Moulin.Engine.Layout G) (B : Order Γ) (y : Fin B.quartets → Quartet) : Prop :=
  ∃ z, ∀ (D : Moulin.Engine.Scene G) u, D.t = t → D.L = L → MoulinUnaided.Engine.Witness.fresh D u = z → ¬ Halts D 0 u ∧
    ∀ out ∈ (MoulinUnaided.Engine.Witness.ran D 0 u).1, ∀ σ : Moulin.Engine.Party G → Var → Fp, (∀ v, InShares L t v → ∑ j ∈ t.old, σ j v = D.L.exact z v) →
      ∀ g, ∑ j ∈ t.old, quartetAt (out.held.map (portion t j (σ j))) g = padWith 0 y g
theorem squares_reach {Γ : Setting} {B : Order Γ} (ok : x.Accepted (request B)) (hS : t.old.Nonempty) {y} (hx : y ∈ (each B.quartets fun _ => B.line.quartet).support) :
    Reached t ((onSquares (request B) x).layout True G) B y := by
  choose f hf using fun g => quartet_bits (mem_each hx g)
  obtain ⟨z, hz⟩ := exists_values ok (fun k => if h : k / 4 < B.quartets then f ⟨_, h⟩ (.ofNat _ k) else (0, 0)) fun k => -up ((padWith 0 y (k / 4)).2 (.ofNat _ k))
  refine ⟨z, fun D u hD hL hy => ?_⟩
  obtain ⟨s, t', L, V, c1, c2, lane⟩ := D
  obtain rfl : t = t' := hD.symm
  obtain rfl : (onSquares (request B) x).layout True G = L := hL.symm
  set r := request B
  generalize hc : (fun p c => if ((onSquares r x).layout True G).Shown t p c then ((onSquares r x).layout True G).exact z (.inr (p, c)) else 0) = cells
  have sq (k) (hk : k < r.A) (i) (hi : i < sources r.n r.w) : rt r x cells k i = root 1 := by
    subst hc
    exact congrArg root ((if_pos ⟨trivial, k, hk, i, hi, rfl⟩).trans ((((product_exact ok G hk (a := source i) (.inl ⟨hi, rfl⟩)).2 z).trans ((hz k hk).1 i hi)).trans (root_sq root_one)))
  obtain ⟨y', ran⟩ : ∃ y', MoulinUnaided.Engine.Witness.ran ⟨s, t, (onSquares r x).layout True G, V, c1, c2, lane⟩ 0 u =
      truly (((onSquares r x).layout True G).exact z) 0 y' (((onSquares r x).layout True G).run cells 0) ⟨0, 0, []⟩ := by
    simp only [MoulinUnaided.Engine.Witness.ran, hy, ite_self, Moulin.Engine.program, hc]
    exact ⟨_, rfl⟩
  have live : (truly (((onSquares r x).layout True G).exact z) 0 y' (((onSquares r x).layout True G).run cells 0) (⟨0, 0, []⟩ : Heard G)).1 ≠ none := by
    rw [show ((onSquares r x).layout True G).run cells 0 = (onSquares r x).rounds cells _ [] from if_pos ⟨trivial, fun _ ⟨k, hk, i, hi, e⟩ => e ▸ (sq k hk i hi).trans_ne root_one⟩]
    exact Pool.rounds_live _ _ _ _ _ _ _ _
  refine ⟨fun h => live (by unfold Halts at h; rwa [ran] at h), fun out ho σ sums g => ?_⟩
  have run := MoulinUnaided.Engine.Witness.Calm.truly_ran (((onSquares r x).layout True G).exact z) 0 y' (((onSquares r x).layout True G).run cells 0) (⟨0, 0, []⟩ : Heard G)
  have true := MoulinUnaided.Engine.Witness.Calm.truly_true (((onSquares r x).layout True G).exact z) 0 y' (((onSquares r x).layout True G).run cells 0) (⟨0, 0, []⟩ : Heard G)
  rw [ran] at ho
  rw [show _ = some out from ho] at run
  obtain ⟨roots, w, lam, vals, seen₀, -, rfl, split, opened⟩ := running run
  have tr : Right r x cells G w [] ((List.range r.A).map fun k => val r x G z (linked r x cells w [] k) - z (x.spot r k plain)) z :=
    ⟨fun k hk i hi => by rw [sq k hk i hi]; exact (hz k hk).1 i hi, (opened z).1 fun p hp => true p (split ▸ List.mem_append_left _ hp),
      fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]⟩
  by_cases hg : g < B.quartets
  swap
  · rw [padWith, dif_neg hg]
    exact sum_eq_zero fun _ _ => quartetAt_past (by rw [List.length_map, Pool.length_held]; exact Nat.mul_le_mul_left 8 (not_lt.1 hg))
  have lt (p : Fin 4) : 4 * g + p < 4 * r.G := by simp only [r, request]; omega
  have dv (p : Fin 4) : (4 * g + p.val) / 4 = g := by omega
  have md (p : Fin 4) : Fin.ofNat 4 (4 * g + p.val) = p := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  refine ((map_sum (quartetOn ((onSquares r x).held cells w) g) (fun j => portion t j (σ j)) t.old).symm.trans ?_)
  have value {f : Form} (h : f ∈ reads (InShares ((onSquares r x).layout True G) t)) : (∑ j ∈ t.old, portion t j (σ j)) f = val r x G z f := by
    rw [Finset.sum_apply, sum_portion hS]; exact ev_congr h fun v hv => (Finset.sum_apply ..).trans (sums v hv)
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · show down (List.getD _ (2 * (4 * g + p)) 0) = _
    rw [(Pool.held_getD _ cells w _ (lt p)).1, value ((opens_read ok (in_shares ok) cells).2.1 w _ (lt p)), down_eq]
    refine (coin_true (far := B.line.far) rfl G ok roots tr (lt p)).trans ?_
    rw [show freeOf r (bits r x cells z (4 * g + p)) = freeOf r (bits r x 1 z (4 * g + p)) from
      freeOf_iff.2 fun i hi => (by rw [bits, sq _ (lt p) i hi]; rfl : _ = bits r x 1 z _ i).trans (freeOf_iff.1 rfl i hi), (hz _ (lt p)).2.1, padWith, dif_pos hg]
    erw [dif_pos ((dv p).trans_lt hg)]
    exact (congrArg _ (congrArg₂ f (Fin.ext (dv p)) (md p))).trans (hf ⟨g, hg⟩ p)
  · show down (List.getD _ (2 * (4 * g + p) + 1) 0) = _
    rw [(Pool.held_getD _ cells w _ (lt p)).2, value (f := -(onSquares r x).plain _) ((reads _).neg_mem (one_reads (in_shares ok _ (lt p)).2)), map_neg]
    erw [ev_one]
    show down (-z _) = _
    rw [(hz _ (lt p)).2.2, neg_neg, down_up, dv, md]

/-! ## Tasks -/
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {φ : ℕ} {T : Finset (Party Γ.ρ)} {B : Order Γ}
omit [Cap] in
theorem coded_lt (row : B.row < 256) (blocks : B.blocks < 2 ^ 16) : OnEngine.coded B < 2 ^ 24 * 256 ^ 64 := by
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := List.ofFn fun i => (B.name i).val) (by norm_num) fun l hl => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl; exact (B.name j).2
  rw [List.length_ofFn] at this
  unfold OnEngine.coded; omega
theorem order_number : order (task (C := C) φ T B) = order (OnEngine.task (C := C) T B) := by
  simp only [order, task, number, OnEngine.task]
  generalize OnEngine.coded B = N
  refine congr (congr (congr (congrArg Order.mk (by omega)) (by omega)) (funext fun i => Fin.ext ?_)) rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt i.2
  rw [Fin.val_ofNat, Fin.val_ofNat, mul_assoc, Nat.add_mul_div_left _ _ (by norm_num), show 256 ^ 64 * φ = 256 ^ i.val * (256 * (256 ^ k * φ)) by
    rw [show 256 ^ 64 = 256 ^ (i.val + k + 1) from congrArg _ hk]; ring, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
theorem byte_number (row : B.row < 256) (blocks : B.blocks < 2 ^ 16) (i) : byte (task (C := C) φ T B) i = φ / 256 ^ i % 256 := by
  simp only [byte, task, number]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul _ (2 ^ 24), Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (coded_lt row blocks), zero_add]
theorem order_task' (row : B.row < 256) (blocks : B.blocks < 2 ^ 16) (file : B.file = []) : order (task (C := C) φ T B) = B := order_number.trans (order_task row blocks file)
omit [Cap] in
theorem digit {l : List ℕ} (h : ∀ d ∈ l, d < 256) (i) : Nat.ofDigits 256 l / 256 ^ i % 256 = l.getD i 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by norm_num) _ h, List.getD_eq_getElem?_getD, ← List.head?_drop]
  rcases e : l.drop i with _ | ⟨d, m⟩
  · rfl
  · have := h d (List.mem_of_mem_drop (e ▸ List.mem_cons_self ..))
    rw [Nat.ofDigits_cons, List.head?_cons, Option.getD_some]; omega
omit [Cap] in
theorem named_tasks : Named := @fun _ Γ C T B row blocks file size => by
  refine ⟨fun x ok => ?_, fun ok => ?_⟩
  · have ord := order_task' (C := C) (φ := x.number) (T := T) row blocks file
    have g := groups_le (x := x) (r := request B); have c := ok.2.2.2.2.1
    have b (i) := byte_number (C := C) (φ := x.number) (T := T) row blocks i
    have bit (y : Bool) : y.toNat ≤ 1 := Bool.toNat_le y
    have := bit x.c; have := bit x.l; have := bit x.h; have := bit x.t
    have e : byte (task (C := C) x.number T B) 0 = 1 ∧ byte (task (C := C) x.number T B) 1 = x.c.toNat ∧ byte (task (C := C) x.number T B) 2 = x.l.toNat ∧ byte (task (C := C) x.number T B) 3 = x.h.toNat ∧
        byte (task (C := C) x.number T B) 4 = x.t.toNat ∧ byte (task (C := C) x.number T B) 5 = x.g₄ ∧ byte (task (C := C) x.number T B) 6 = x.g₃ ∧ byte (task (C := C) x.number T B) 7 = x.g₂ := by
      simp only [b]
      simp only [Shape.number, digit (l := [1, x.c.toNat, x.l.toNat, x.h.toNat, x.t.toNat, x.g₄, x.g₃, x.g₂]) (by simp; omega)]; simp
    have back (y : Bool) : decide (y.toNat = 1) = y := by cases y <;> rfl
    have sh : shapeOf (task (C := C) x.number T B) = x := by simp only [shapeOf, e, back]
    have sv : Served (task (C := C) x.number T B) := ⟨by rw [ord]; exact size, (if_neg (by omega)).mpr ⟨fun i hi => by
      rw [mem_Icc] at hi; obtain rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      all_goals omega, by rw [sh, ord]; exact ok⟩⟩
    exact ⟨sv, (layout_squares (by omega) sv).2.trans (by rw [sh, ord])⟩
  · have ord := order_task' (C := C) (φ := 0) (T := T) row blocks file
    have b : byte (task (C := C) 0 T B) 0 = 0 := byte_number row blocks 0
    have sv : OnEngine.Served (task (C := C) 0 T B) := ⟨by rw [ord]; exact size, by rw [ord]; exact ok⟩
    exact ⟨⟨sv.1, (if_pos b).mpr sv.2⟩, (layout_kinds b).trans (by rw [OnEngine.layout, eq_true sv, ord])⟩
/-- What an honest run asks of a served task. -/
theorem served_plays (onl : Γ.OnLines) {t : Task (setup Γ C)} (sv : Served t) (ord : order t = B) (hS : t.old.Nonempty) {y} (hx : y ∈ (each B.quartets fun _ => B.line.quartet).support) :
    MoulinUnaided.Engine.Witness.Plain t (layout t) ((pool t).R + 3) ∧ Reached t (layout t) B y := by
  subst ord
  by_cases h : byte t 0 = 0
  · have acc : (request (order t)).Accepted := (if_pos h).mp sv.2
    have hR : (request (order t)).R ≤ 18 := by
      have : ∀ L ∈ lines, L.chain ≤ 14 := by decide
      have := this _ (onl.2 (order t).row); have : (request (order t)).w.toNat ≤ 1 := Bool.toNat_le _
      unfold Request.R; rw [show (request (order t)).n = (Γ.line (order t).row).chain from rfl]; omega
    rw [layout_kinds h, show pool t = byKinds (request (order t)) from if_pos h, OnEngine.layout, eq_true (show OnEngine.Served t from ⟨sv.1, acc⟩)]
    exact ⟨OnEngine.plain acc hR sv.batch, pool_values acc hS hx⟩
  · obtain ⟨ok, e⟩ := layout_squares h sv
    rw [e, show pool t = onSquares (request (order t)) (shapeOf t) from if_neg h]
    exact ⟨squares_plain ok sv.batch, squares_reach ok hS hx⟩

end Glaze.Game.Joined.OnEngine.Squares
