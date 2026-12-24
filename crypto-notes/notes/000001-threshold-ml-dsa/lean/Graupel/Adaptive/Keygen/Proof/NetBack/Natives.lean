import Graupel.Adaptive.Keygen.Proof.NetBack.Beside
import Graupel.Adaptive.Keygen.Proof.NetBack.Early
import Graupel.Adaptive.Keygen.Proof.Net.Splits
/-! # Part (b) on the lattice engine: the engine's simulator gives way to the parties' own code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins inIdeal distM)
open Moulin.Engine.End (Has stringP plantP lawM_string)
open Graupel.Keygen.Whole (Names Padded Halves Public)
open Graupel.Keygen.Program (rules)
open Net (Seat Base World Opens Far string root rivals)
open Net.Exact (far state Dead)
open Back.Gather (Low low)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {s : Crs (Far N h)} {π : Trapdoor (Far N h)}

/-! ## A lost cell stays lost -/
theorem dead_settle {w : World N} (e : Dead h w) {j} (q : j ≠ h) (i y p) : ∀ r ∈ (settle w j i y p).support, Dead h r.2 := fun r m => by
  obtain ⟨⟨(_ | k) | ⟨m, k⟩, l⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m <;>
    refine ⟨e.1, ?_, ?_, fun d u => e.2.2.2 d ?_⟩ <;> simp only [Net.World.put, update_of_ne q.symm] at * <;>
    first | exact e.2.1 | exact e.2.2.1 | simpa [q, q.symm] using u
theorem dead_engine {Q σ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {w : World N} (e : Dead h w) (C toss s y t)
    (u : Seat N → ℕ → World N → Prog Q R _) (u' : Seat N → ℕ → Net.Heard N → Moulin.Engine.Got (Base N) → Net.Run N → World N → Prog Q R _) :
    ∀ r ∈ (lawWith g (Net.engine N 1 C toss (fun j i w => if j ≠ h then sample ((begin N s j i w).map (·.2)) else u j i w)
      (fun j i r x a w => if j ≠ h then sample (goes N j i r x a w) else u' j i r x a w) y w) t).support, Dead h r.1.2 := fun r m => by
  rcases y with j | ⟨j, i, x, held⟩ <;> simp only [Net.engine] at m
  · split_ifs at m with l q
    · rw [begin_eq] at m
      exact dead_settle (w := w.fresh j) ⟨e.1, by simpa only [Net.World.fresh, update_of_ne q.symm] using e.2.1,
        by simpa only [Net.World.fresh, update_of_ne q.symm] using e.2.2.1, e.2.2.2⟩ q _ _ _ _ (mem_lawWith_sample.1 m).1
    · obtain rfl := not_not.1 q; exact absurd l.2 (not_lt.2 e.2.1)
    · rw [mem_lawWith_pure.1 m]; exact e
  rcases run : (w.runs j)[i]?.filter fun _ => j.party ∉ C with _ | a <;> rw [run] at m
  · rw [mem_lawWith_pure.1 m]; exact e
  rw [Option.elim_some] at m
  rcases wait : a.wait with _ | v <;> rw [wait] at m
  · rw [mem_lawWith_pure.1 m]; exact e
  have q : j ≠ h := by
    rintro rfl
    cases wait.symm.trans (e.2.2.1 a (List.mem_of_getElem? (Option.mem_filter_iff.1 run).1))
  rw [Option.elim_some] at m
  simp only [if_pos q] at m
  split_ifs at m
  · obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
    exact dead_settle e q _ _ _ _ (mem_lawWith_sample.1 m).1
  · rw [mem_lawWith_pure.1 m]
    exact ⟨e.1, by simpa only [Net.World.put, update_of_ne q.symm] using e.2.1, by simpa only [Net.World.put, update_of_ne q.symm] using e.2.2.1, e.2.2.2⟩
theorem far_long (x) (t : Net.Exact.Stat h (Back.Lone × Low U)) (e : Long t.1.2) : ∀ r ∈ (far c 1 h (lo h U P d b o) x t).support, Long r.2.1.2 := by
  intro r m
  rw [Net.Exact.far_any] at m
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact long_stays x e y hy
theorem stays (x : Net.Move T N F) (u : Left D h U) (e : Lost u) : ∀ r ∈ (left loads c U P d b o s x u).support, Lost r.2 := fun r m => by
  obtain ⟨⟨lost, w, k, p⟩, t⟩ := u
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases e with e | ⟨e, safe⟩ | e
  rotate_right
  · exact .inr (.inr (lawWith_inv (Inv := fun t : Net.Exact.Stat h _ => Long t.1.2) far_long _ e y hy))
  · refine .inl ?_
    rcases x with x | j | ⟨j, i, r, held⟩ | ⟨x, v⟩ | v | j <;> simp only [serving] at hy <;> (try split_ifs at hy) <;>
      first | (obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; first | exact e | exact .inl e) | (rw [mem_lawWith_pure.1 hy]; exact e)
  refine .inr (.inl ?_)
  dsimp only at e safe
  rcases x with x | j | ⟨j, i, r, held⟩ | ⟨x, v⟩ | v | j <;> simp only [serving] at hy
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨y₂, h₂, rfl⟩ := mem_lawWith_map.1 h₁
    refine ⟨e, playing_safe (Net.onward T N F c h) (fun t r m => ?_) x safe t y₂ h₂⟩
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m
    erw [Net.static, lawWith_call] at hz
    obtain ⟨v, hv, q⟩ := Net.Exact.base_any (c := c) (n := 1) (.move (.corrupt h.party)) t z hz
    dsimp only
    rw [q, refuses _ v hv]; rfl
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨dead_engine e _ _ _ _ _ _ _ y₁ h₁, safe⟩
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨dead_engine e _ _ _ _ _ _ _ y₁ h₁, safe⟩
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy
    simp only [Net.serving] at h₁
    split_ifs at h₁
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 h₁; exact ⟨e, safe⟩
    · rw [mem_lawWith_pure.1 h₁]; exact ⟨e, safe⟩
  · rw [if_neg fun q => e.2.2.2 v (q.2 h safe)] at hy
    rw [mem_lawWith_pure.1 hy]; exact ⟨e, safe⟩
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy
    rw [show y₁ = _ from mem_lawWith_pure.1 h₁]; exact ⟨e, safe⟩

/-! ## One string -/
theorem long_le (tails : Tails) {α : Type} (X : Prog (Net.Move T N F) (Net.Move.Ans T N D F) α) (u z) :
    mean (lawWith (left loads c U P d b o s) X (u, state s π ⟨[], [], [], []⟩ z)) (fun r => ind (Long r.2.2.1.2)) ≤ .ofReal (2 ^ (-200 : ℝ)) := by
  have one (x) (t : Net.Exact.Stat h (Back.Lone × Low U)) : mean (far c 1 h (lo h U P d b o) x t) (fun r => risk 1 r.2.1.2) ≤ risk 1 t.1.2 := by
    rw [Net.Exact.far_any, mean_map]; exact risk_step (ρ := rules N N (rivals N h) 0 1) tails x
  have two (x) (u : Left D h U) : mean (left loads c U P d b o s x u) (fun r => risk 1 r.2.2.1.2) ≤ risk 1 u.2.1.2 := by
    rw [left, under, mean_map]; exact mean_risk _ (fun t : Net.Exact.Stat h (Back.Lone × Low U) => risk 1 t.1.2) one _ _
  have three := mean_risk (left loads c U P d b o s) (fun u : Left D h U => risk 1 u.2.1.2) two X (u, state s π ⟨[], [], [], []⟩ z)
  refine le_trans (mean_mono _ fun r _ => by rw [risk]; exact le_self_add) (three.trans ?_)
  simp [risk, state, marks, Long, ind_neg]
theorem string_le (tails : Tails) (hN : N ≤ 128) (X : Prog (Net.Move T N F) (Net.Move.Ans T N D F) (Forgery types)) {k : Desk D}
    (none : k.fallen = ∅) (z) (l : Low U) :
    (mean (lawWith (left loads c U P d b o s) X ((False, empty N, k, fun _ => .none), state s π ⟨[], [], [], []⟩ ((false, z, ∅), l))) fun r =>
      U.wins (ending N D h r.1 r.2.1) r.2.2.2.2.2.2.2) ≤
    (mean (lawWith (mid U) (X.serve (guessed T N loads D F 1 h P d b o (string s) π) (empty N, fun _ => [], (False, k), false, z, ∅))
      (fun _ => .none, l)) fun r => let u := r.1.2.2.2.1
        U.wins (if u.1 then { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1.1) r.2.2.2) +
      .ofReal (2 ^ (-200 : ℝ)) := by
  have more := mean_more (g := low U) (ν := unif (Coins (Base N))) (guessed T N loads D F 1 h P d b o (string s) π)
    (fun u => (u.1.tags.head?.filter fun x => x.1 = h ∧ Opens x.2.1).map fun x => (x.2.1, root x.2.2)) X
    (empty N, fun _ => [], (False, k), false, z, ∅) (fun _ => .none, l) fun r v => let u := r.2.2.2.1
      U.wins (if u.1 then { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1) v.2
  simp only [Option.elim_map] at more
  refine le_trans ?_ (add_le_add (more.trans (mean_lawWith_serve ..)).ge (long_le (loads := loads) (c := c) (P := P) (d := d) (b := b) (o := o) (s := s)
    (π := π) tails X (False, empty N, k, fun _ => .none) ((false, z, ∅), l)))
  have run := Keygen.Whole.Mirror.run (stays (loads := loads) (c := c) (P := P) (d := d) (b := b) (o := o) (s := s)) (step (π := π) hN) X
    (s := ((False, empty N, k, fun _ => .none), state s π ⟨[], [], [], []⟩ ((false, z, ∅), l)))
    (t := ((empty N, fun _ => [], (False, k), false, z, ∅), fun _ => .none, l))
    ⟨_, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ q => absurd rfl q, fun _ => rfl, fun _ _ => rfl, nofun⟩,
      ⟨Nat.zero_le _, nofun⟩, ⟨rfl, nofun⟩, rfl, rfl, fun m => notMem_empty _ (none ▸ m :), fun _ => rfl⟩
  refine le_trans (mean_mono _ fun r _ => ?_) ((mean_add ..).trans_le (add_le_add_left ((run (fun r => ind (¬ Long r.2.2.1.2) *
    U.wins (ending N D h r.1 r.2.1) r.2.2.2.2.2.2.2) _ (fun _ => mul_le_one' (ind_le_one _) (U.le_one ..)) ?_).trans_eq
      ((add_zero _).trans (one_mul _))) _))
  · by_cases q : Long r.2.2.1.2
    · exact le_add_left ((U.le_one ..).trans_eq (ind_pos q).symm)
    · rw [ind_pos q, one_mul]; exact le_self_add
  rintro ⟨f, ⟨lost, w', k, p⟩, t⟩ ⟨f', ⟨w, g, ⟨lost', k'⟩, z⟩, τ, l⟩ ((e | ⟨e, -⟩ | e) | ⟨e, W, e₀, net, -, -, e₁, e₂, -⟩)
  · exact (congrArg (_ * U.wins · _) (if_pos (.inl e))).trans_le ((congrArg _ (U.spoilt ..)).trans_le (by simp))
  · exact (congrArg (_ * U.wins · _) (if_pos (.inr (by rw [e.1]; nofun)))).trans_le ((congrArg _ (U.spoilt ..)).trans_le (by simp))
  · exact (mul_eq_zero_of_left (ind_neg (not_not.2 e)) _).le.trans zero_le
  · dsimp only at e e₀ e₁ e₂ ⊢
    subst e e₀ lost' k'
    refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
    unfold ending
    by_cases q : lost ∨ ¬ w'.passed
    · rw [if_pos q, U.spoilt]; exact zero_le
    · rw [if_neg q, if_neg fun u => q (.inl u)]; rfl

/-! ## The first draws of the simulator -/
theorem ideal_ev {G : Moulin.Engine.Setup} {X : Moulin.Engine.Face G} {τ α : Type} (g : (z : X.Q ⊕ Empty) → τ → PMF (Two X.R Nothing z × τ))
    (p : Moulin.Engine.Mid X α) (t) : lawWith g (inIdeal p) t = Moulin.Engine.End.ev (fun x t => lawWith g (inIdeal (Coin.call x)) t) p t := by
  induction p generalizing t with
  | ret a => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext fun i => ih i t)
  | ask x k ih => exact (congrArg (lawWith g · t) (ideal_bind (Coin.call x) k)).trans ((lawWith_seq ..).trans (congrArg _ (funext fun r => ih ..)))
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Moulin.Engine.End.familyP Moulin.Engine.End.eltP Moulin.Engine.crs stringP in
theorem first_law {G : Moulin.Engine.Setup} {X : Moulin.Engine.Face G} {τ α : Type} (g : (z : X.Q ⊕ Empty) → τ → PMF (Two X.R Nothing z × τ))
    (f : Crs G → Trapdoor G → α) (t) : lawWith g (inIdeal do let s ← Moulin.Engine.crs; let π ← Moulin.Engine.trapdoor; pure (f s π)) t =
      ((stringP G).bind fun s => (plantP G (Common.gauss 3.2 0)).bind fun π => .pure (f s π)).map (·, t) := by
  rw [ideal_ev]
  have one : Has (fun x t => lawWith g (inIdeal (Coin.call x)) t) (Coin.call (Moulin.Engine.Top.draw (F := X) true (.around 3.2 0))) (Common.gauss 3.2 0) :=
    .call fun _ => rfl
  exact (Has.string.bind fun s => (Has.family fun _ => .family fun _ => (Has.family fun _ => one.elt 16).bind fun _ =>
    (Has.family fun _ => one.elt 16).bind fun _ => .pure _).bind fun π => .pure _) t
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Moulin.Engine.End.familyP Moulin.Engine.End.eltP in
theorem trapdoors_law : distM 0 (trapdoors N) = plantP (Far N h) (Common.gauss 3.2 0) :=
  Has.lawM (Has.family fun _ => .family fun _ => (Has.family fun _ => (Has.gauss 3.2 0).elt 16).bind fun _ =>
    (Has.family fun _ => (Has.gauss 3.2 0).elt 16).bind fun _ => .pure _)
theorem string_planted (hN : N ≤ 128) (s : Crs (Far N h)) (π) : string (s.withTrapdoor π) = planted (string s) π fun i _ => i ≠ h := by
  refine congrArg (fun W => ({ string s with W := W } : Crs (Base N))) (funext fun i => funext fun g => funext fun e => @if_congr _ _ _ _ (propDecidable _) _ _ _ _ ?_ rfl rfl)
  have := Finset.ext_iff.1 (Net.only (h := h) hN) i
  simp only [mem_sdiff, mem_univ, true_and, mem_singleton] at this
  have lt : 32 * i.val + g.val < 32 * N := by have : i.val < N := i.2; have := g.2; omega
  exact ⟨fun u q => this.2 q u.1, fun q => ⟨not_not.1 (q ∘ this.1), lt⟩⟩
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.trapdoor stringP plantP in
theorem natives_of (tails : Tails) : Natives := fun T N loads D E F c n h U P d b o l _ most _ _ _ once X k z none _ _ _ _ => by
  subst once
  refine ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans
    ((mean_lawWith_serve ..).trans (mean_lawWith_seq ..)))))).trans_le ?_
  refine (congrArg (mean · _) (first_law (X := Net.Exact.face c h) (Net.Exact.below c h (lo h U P d b o)) (fun s π => (((), s.withTrapdoor π),
    (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : Moulin.Engine.World _))) (fun _ => .none, [], (false, z, ∅), l))).trans_le ?_
  rw [strings, lawM_string, ← Net.string_law (rivals N h) ∅, trapdoors_law (h := h)]
  refine ((mean_map ..).trans ((mean_bind ..).trans (congrArg _ (funext fun s => (mean_bind ..).trans
    (congrArg _ (funext fun π => mean_pure ..)))))).trans_le ?_
  simp only [mean_map, mean_bind, ← mean_add_const, Nat.cast_one, one_mul]
  refine mean_mono _ fun s _ => mean_mono _ fun π _ => ?_
  rw [← string_planted most, mean_add_const]
  refine le_trans (le_of_eq ?_) (string_le (c := c) (s := s.withTrapdoor π) (π := π) tails most (X (string (s.withTrapdoor π))) none z l)
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ?_)))
  exact congrArg _ (funext fun r => (mean_pure ..).trans (mean_pure ..))
end Graupel.Adaptive.Keygen.NetBack
