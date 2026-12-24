import Flurry.Proof.ClockQuiet
import Common.Dist
import Common.Tools.Mean
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.MLDSA
import Common.Hardness
import Common.Laws
/-! # Open and Reveal, with the simulator's own piece on one side and the leak machine on the other -/
noncomputable section
open Common
namespace Flurry.Clock
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q W α β : Type} {R : Q → Type}

/-- A comparison of two values that means keep. -/
def Mix (le : ℝ≥0∞ → ℝ≥0∞ → Prop) : Prop :=
  ∀ (α : Type) (l : PMF α) (u v : α → ℝ≥0∞), (∀ x ∈ l.support, le (u x) (v x)) → le (mean l u) (mean l v)
theorem mix_le : Mix (· ≤ ·) := fun _ l _ _ h => mean_mono l h
theorem mix_ge : Mix (· ≥ ·) := fun _ l _ _ h => mean_mono l h
theorem mix_zero : Mix fun _ v => v = 0 := fun _ _ _ _ h => mean_zero h
section
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (h : Kernel R W)
def valL (p : Act (Kept G) (Plain G) α) (K : Kept G) (F : Option α × Kept G → ℝ≥0∞) : ℝ≥0∞ :=
  mean (Common.fixed g (p.run K)) F
def valR (p : Act (Kept G) (Three G R) α) (K : Kept G) (w : W) (F : (Option α × Kept G) × W → ℝ≥0∞) : ℝ≥0∞ :=
  mean (run (under g h) (p.run K) w) F
variable {τ₀ : ℕ} {g h} {le : ℝ≥0∞ → ℝ≥0∞ → Prop} (hle : Mix le) {K : Kept G} {w : W}
include hle
theorem whole {p : Act (Kept G) (Plain G) α} {p' F F'} (a : At τ₀ g h K p p')
    (b : ∀ r ∈ (Common.fixed g (p.run K)).support, Fix K r.2 → le (F r) (F' ((r.1, wipe τ₀ r.2), w))) :
    le (valL g p K F) (valR g h p' (wipe τ₀ K) w F') := by
  rw [valL, valR, a.law, mean_map]; exact hle _ _ _ _ fun r hr => b r hr (a.fix r hr)
theorem front {p : Act (Kept G) (Plain G) α} {p'} {f : α → Act (Kept G) (Plain G) β}
    {f' : α → Act (Kept G) (Three G R) β} {F F'} (a : At τ₀ g h K p p')
    (hs : ∀ x K1, (some x, K1) ∈ (Common.fixed g (p.run K)).support → Fix K K1 →
      le (valL g (f x) K1 F) (valR g h (f' x) (wipe τ₀ K1) w F'))
    (hn : ∀ K1, Fix K K1 → le (F (none, K1)) (F' ((none, wipe τ₀ K1), w))) :
    le (valL g (p >>= f) K F) (valR g h (p' >>= f') (wipe τ₀ K) w F') := by
  rw [valL, valR, act_run_bind, act_run_bind, run_bind, a.law, PMF.bind_map, fx_bind, mean_bind, mean_bind]
  refine hle _ _ _ _ ?_
  rintro ⟨_ | x, K1⟩ hr
  · simpa using hn K1 (a.fix _ hr)
  · exact hs x K1 hr (a.fix _ hr)
omit hle in
theorem valL_back (p : Act (Kept G) (Plain G) α) (e : α → β) (F) :
    valL g (p >>= fun a => pure (e a)) K F = valL g p K fun r => F (r.1.map e, r.2) := by
  rw [← map_eq_pure_bind, valL, act_run_map, fx_map, mean_map]; rfl
omit hle in
theorem valR_back (p : Act (Kept G) (Three G R) α) (e : α → β) (F) :
    valR g h (p >>= fun a => pure (e a)) K w F = valR g h p K w fun r => F ((r.1.1.map e, r.1.2), r.2) := by
  rw [← map_eq_pure_bind, valR, act_run_map, run_map, mean_map]; rfl
omit hle in
theorem valL_get (f : Kept G → Act (Kept G) (Plain G) α) (F) : valL g (get >>= f) K F = valL g (f K) K F := by
  rw [valL, act_run_bind, get_run, pure_bind]; rfl
omit hle in
theorem valR_get (f : Kept G → Act (Kept G) (Three G R) α) (F) : valR g h (get >>= f) K w F = valR g h (f K) K w F := by
  rw [valR, act_run_bind, get_run, pure_bind]; rfl
omit hle in
theorem valL_act (u : Kept G → Prog _ (Plain G) (α × Kept G)) (f : α → Act (Kept G) (Plain G) β) (F) :
    valL g (act u >>= f) K F = mean (Common.fixed g (u K)) fun r => valL g (f r.1) r.2 F := by
  rw [valL, act_run_bind, act_act_run, fx_bind, mean_bind, fx_map, mean_map]; rfl
omit hle in
theorem valR_act (u : Kept G → Prog _ (Three G R) (α × Kept G)) (f : α → Act (Kept G) (Three G R) β) (F) :
    valR g h (act u >>= f) K w F = mean (run (under g h) (u K) w) fun r => valR g h (f r.1.1) r.1.2 r.2 F := by
  rw [valR, act_run_bind, act_act_run, run_bind, mean_bind, run_map, mean_map]; rfl
omit hle in
theorem valR_ret {p' : Act (Kept G) (Three G R) α} {F' r} (e : p'.run K = pure r) : valR g h p' K w F' = F' (r, w) := by
  rw [valR, e, run_pure, mean_pure]
omit hle in
theorem ret_le {p : Act (Kept G) (Plain G) α} {p' : Act (Kept G) (Three G R) α} {F F' K' a K2} (e : p.run K = pure (a, K2))
    (e' : p'.run K' = pure (a, wipe τ₀ K2)) (b : le (F (a, K2)) (F' ((a, wipe τ₀ K2), w))) :
    le (valL g p K F) (valR g h p' K' w F') := by
  rw [valR_ret e', valL, e, fx_pure, mean_pure]; exact b
end

/-- The changes of the fields that the tally reads: at a last Open, at an earlier Reveal and at a last one. -/
structure Planted (K K2 : Kept G) (kid : Dig) (s : Pair) : Prop where
  (count : K2.count = K.count + 1) (secret : K2.secret = update K.secret K.count s)
  (plant : ∃ t, K2.plant = update K.plant kid (some (K.count, t))) (off : K2.off = K.off) (chal : K2.chal = K.chal)
  (dead : K.dead → K2.dead)
structure Moved (K K2 : Kept G) (i : Slot G) (n : ℕ) (c : Option (Fin 256 → ℤ)) : Prop where
  (count : K2.count = K.count) (secret : K2.secret = K.secret) (plant : K2.plant = K.plant) (off : K2.off = update K.off i n)
  (chal : K2.chal = update K.chal i.1 c) (dead : K.dead → K2.dead)
/-- The simulator with its own pieces, in which the piece with the number `τ₀` is `s` and shows `t`. -/
def given (A : Mat) (τ₀ : ℕ) (s : Pair) (t : Vec 6 Fq) : Core G fun _ : Bytes => Out := { solo (trueKey A) with
  key := fun rest K => if K.count = τ₀ then pure (t, { K with secret := update K.secret K.count s })
    else ownKey (trueKey A) rest K }
variable {g : (z : Bytes ⊕ Own G) → Plain G z} {A : Mat} {τ₀ : ℕ} {s : Pair} {t : Vec 6 Fq} {M : Machine}
  {le : ℝ≥0∞ → ℝ≥0∞ → Prop} (hle : Mix le) {K : Kept G} {w : Precision} {F : Option Seed × Kept G → ℝ≥0∞}
  {F' : (Option Seed × Kept G) × Precision → ℝ≥0∞}
abbrev Leak : Ask → Type := fun _ => Option Pair
/-- The machine's hints, with the state `rf b` after a refusal. -/
def hintOr (M : Machine) (rf : Precision → Precision) (s : Pair) (x : Ask) (b : Precision) : PMF (Option Pair × Precision) :=
  if M.Takes x b then (fun r => (some (scale₂ x.c s + r), M.less x b)) <$> (M.row x.T).wide x.k else pure (none, rf b)
variable {rf : Precision → Precision}
abbrev own' (A : Mat) (τ₀ : ℕ) (s : Pair) (t : Vec 6 Fq) : Code G (Kept G) (Plain G) := guard (sim A (given A τ₀ s t))
abbrev held (A : Mat) (τ₀ : ℕ) (t : Vec 6 Fq) : Code G (Kept G) (Three G Leak) := guard (sim A (leaking A τ₀ t))
theorem same_f (h : Kernel Leak W) (y : Bytes) : Same g h ((given (G := G) A τ₀ s t).h y) ((leaking (G := G) A τ₀ t).h y) :=
  .hash y
theorem piecePads {h : Kernel R W} (k : Key G) (v : Party G → Cover) :
    Quiet τ₀ g h (each G.N fun j => if j ∈ k.D ∩ G.C then up (own (.pad (.piece k.grp j) (k.ds j))) else pure (v j))
      (each G.N fun j => if j ∈ k.D ∩ G.C then up (own (.pad (.piece k.grp j) (k.ds j))) else pure (v j)) :=
  .rowOf _ (fun _ => .up (.own _)) fun _ => .pure _
include hle
theorem key_le {Φ : Vec 6 Fq × Kept G → ℝ≥0∞} {Φ'} (rest)
    (b : ∀ s' v, (K.count = τ₀ → s' = s) → let K2 := { K with secret := update K.secret K.count s' }
      le (Φ (v, K2)) (Φ' ((v, wipe τ₀ K2), w))) :
    le (mean (Common.fixed g ((given A τ₀ s t).key rest K)) Φ)
      (mean (run (under g (hintOr M rf s)) ((leaking A τ₀ t).key rest (wipe τ₀ K)) w) Φ') := by
  have e : (wipe τ₀ K).count = K.count := rfl
  simp only [given, leaking, e]
  split_ifs with c
  · have := b s t fun _ => rfl
    simp only [wipe, c, update_idem] at this
    rw [fx_pure, run_pure, mean_pure, mean_pure]; simpa only [wipe, c] using this
  · simp only [ownKey, trueKey, fx_bind, fx_sample, fx_pure, mean_bind, mean_pure, mean_pure', run_bind, run_sample, mean_map,
      run_pure]
    refine hle _ _ _ _ fun s' _ => ?_
    have := b s' (image A s') fun x => (c x).elim
    simp only [wipe, update_comm c] at this
    exact this
theorem early_le {Φ : Vec 6 Fq × Kept G → ℝ≥0∞} {Φ'} (i : Slot G)
    (b : ∀ v, le (Φ (v, { K with off := update K.off i (K.off i + 1) }))
      (Φ' ((v, wipe τ₀ { K with off := update K.off i (K.off i + 1) }), w))) :
    le (mean (Common.fixed g ((given A τ₀ s t).early i K)) Φ)
      (mean (run (under g (hintOr M rf s)) ((leaking A τ₀ t).early i (wipe τ₀ K)) w) Φ') := by
  simp only [given, solo, leaking, putOff, fx_map, fx_sample, run_map, run_sample, mean_map]
  exact hle _ _ _ _ fun v _ => b v
theorem last_le (hM : M.row = G.row) {Φ : Option Pair × Kept G → ℝ≥0∞} {Φ'} (n : ℕ) (i : Slot G) (c : Fin 256 → ℤ)
    (yes : (n = τ₀ → M.Takes ⟨i.2, K.off i + 1, c⟩ w) → (n = τ₀ → K.secret n = s) ∧ ∀ x : Pair,
      let K2 := { K with off := update K.off i 0 }
      le (Φ (some x, K2)) (Φ' ((some x, wipe τ₀ K2), if n = τ₀ then M.less ⟨i.2, K.off i + 1, c⟩ w else w)))
    (no : n = τ₀ → ¬ M.Takes ⟨i.2, K.off i + 1, c⟩ w → ∀ u, le u (Φ' ((none, wipe τ₀ { K with off := update K.off i 0 }), rf w))) :
    le (mean (Common.fixed g ((given A τ₀ s t).last n i c K)) Φ)
      (mean (run (under g (hintOr M rf s)) ((leaking A τ₀ t).last n i c (wipe τ₀ K)) w) Φ') := by
  have e : (wipe τ₀ K).off = K.off := rfl
  simp only [given, solo, leaking, e]
  split_ifs with hn
  · simp only [run_map, run_call, under_game, mean_map, hintOr]
    split_ifs with ok
    · obtain ⟨hs, yes⟩ := yes fun _ => ok
      simp only [ownHint, fx_map, fx_sample, mean_map, mean_map', hs hn, hM]
      refine hle _ _ _ _ fun r _ => ?_
      have := yes (scale₂ c s + r)
      rw [if_pos hn] at this; exact this
    · rw [mean_pure']; exact no hn ok _
  · have e' : (wipe τ₀ K).secret n = K.secret n := update_of_ne hn ..
    simp only [ownHint, fx_map, fx_sample, run_map, run_sample, mean_map, e, e']
    refine hle _ _ _ _ fun r _ => ?_
    have := (yes fun x => (hn x).elim).2 (scale₂ c (K.secret n) + r)
    rw [if_neg hn] at this; exact this
theorem open_le (m : Mem G) (o : ℕ) (k : Key G) (hq : ∀ a K1, Fix K K1 → le (F (a, K1)) (F' ((a, wipe τ₀ K1), w)))
    (hk : ∀ sp s' K2, (K.count = τ₀ → s' = s) → Planted K K2 k.kid s' → le (F (some sp, K2)) (F' ((some sp, wipe τ₀ K2), w))) :
    le (valL g ((own' A τ₀ s t).open m o k) K F) (valR g (hintOr M rf s) ((held A τ₀ t).open m o k) (wipe τ₀ K) w F') := by
  have hn {K1} (f : Fix K K1) (K2) (f2 : Fix K1 K2) := hq none K2 (f.trans f2)
  dsimp only [own', held, guard, sim]
  refine front hle ((Quiet.test _).all K) (fun _ K1 _ f1 => ?_) (hq none)
  refine front hle ((Quiet.sample _).all K1) (fun sp K2 _ f2 => ?_) (hn f1)
  have f2 := f1.trans f2
  split_ifs
  · refine front hle ((Quiet.turnsOf k).all K2) (fun r K3 _ f3 => ?_) (hn f2)
    have f3 := f2.trans f3
    rw [valL_get, valR_get]
    refine front hle ((piecePads k (K3.opens k.kid)).all K3) (fun pad K4 _ f4 => ?_) (hn f3)
    have f4 := f3.trans f4
    rw [valL_act, valR_act]
    refine key_le hle _ fun s' v c => ret_le rfl rfl (hk sp s' _ (f4.1 ▸ c) ⟨?_, ?_, ⟨v, ?_⟩, f4.off, f4.chal, fun d => ?_⟩)
    · exact congrArg (· + 1) f4.1
    · show update K4.secret K4.count s' = _; rw [f4.secret, f4.1]
    · show update K4.plant _ (some (K4.count, _)) = _; rw [f4.plant, f4.1]
    · exact Or.inl (f4.dead d)
  · refine front hle ((Quiet.sample _).all K2) (fun s K3 _ f3 => ?_) (hn f2)
    have f3 := f2.trans f3
    exact ret_le rfl rfl (hq _ _ ⟨f3.1, f3.2, f3.3, f3.4, f3.5, fun d => Or.inl (f3.dead d)⟩)
theorem reveal_le (hM : M.row = G.row) (m : Mem G) (τ : ℕ) (k : Key G) (a : Token G) (ct : Request G)
    (hn : ∀ K1, Fix K K1 → le (F (none, K1)) (F' ((none, wipe τ₀ K1), w)))
    (he : ¬ m.Bound ct k.i → ¬ Final ct.S k.i (m.Bound ct) → ∀ sd K2,
      Moved K K2 (ct, #k.D) (K.off (ct, #k.D) + 1) (K.chal ct) → le (F (some sd, K2)) (F' ((some sd, wipe τ₀ K2), w)))
    (hl : ¬ m.Bound ct k.i → Final ct.S k.i (m.Bound ct) → (∀ j, (j, ct) ∉ m.answered) → ∀ p, K.plant k.kid = some p → ∀ o,
      let x : Ask := ⟨#k.D, K.off (ct, #k.D) + 1, G.clip (sampleInBall o)⟩
      ((p.1 = τ₀ → M.Takes x w) → (p.1 = τ₀ → K.secret p.1 = s) ∧ ∀ sd K2, Moved K K2 (ct, #k.D) 0 (some x.c) →
        le (F (some sd, K2)) (F' ((some sd, wipe τ₀ K2), if p.1 = τ₀ then M.less x w else w))) ∧
      (p.1 = τ₀ → ¬ M.Takes x w → ∀ u K2, K2.dead → le u (F' ((none, wipe τ₀ K2), rf w)))) :
    le (valL g ((own' A τ₀ s t).reveal m τ k a ct) K F)
      (valR g (hintOr M rf s) ((held A τ₀ t).reveal m τ k a ct) (wipe τ₀ K) w F') := by
  have hn' {K1} (f : Fix K K1) (K2) (f2 : Fix K1 K2) := hn K2 (f.trans f2)
  dsimp only [own', held, guard, sim]
  refine front hle ((Quiet.test _).all K) (fun _ K1 h1 f1 => ?_) hn
  have nb : ¬ m.Bound ct k.i := fun b => by simp [b] at h1
  refine front hle ((Quiet.sample _).all K1) (fun sd K2 _ f2 => ?_) (hn' f1)
  have f2 := f1.trans f2
  refine front hle ((Quiet.spinsOf ct).all K2) (fun r K3 _ f3 => ?_) (hn' f2)
  have f3 := f2.trans f3
  split_ifs with fin
  · refine front hle ((Quiet.test _).all K3) (fun _ K3' h3 f3' => ?_) (hn' f3)
    have na : ∀ j, (j, ct) ∉ m.answered := by by_contra b; simp [b] at h3
    have f3 := f3.trans f3'
    rw [valL_get, valR_get]
    refine front hle ((Quiet.need _).all K3') (fun p K4 h4 f4 => ?_) (hn' f3)
    have hp : K.plant k.kid = some p := by rw [← f3.plant]; simp at h4; exact h4.1.symm
    have f4 := f3.trans f4
    refine front hle ((Quiet.padsOf k ct).all K4) (fun pads K5 _ f5 => ?_) (hn' f4)
    have f5 := f4.trans f5
    refine front hle ((Quiet.sample _).all K5) (fun out K6 _ f6 => ?_) (hn' f5)
    have f6 := f5.trans f6
    rw [valL_get, valR_get]
    refine front hle ((Quiet.up (.rdH τ₀ (same_f _) _ K6)).all K6) (fun o K7 _ f7 => ?_) (hn' f6)
    have f7 := f6.trans f7
    obtain ⟨yes, no⟩ := hl nb fin na p hp o
    have e : K7.off = K.off := f7.off
    rw [valL_act, valR_act]
    refine last_le hle hM _ _ _ (fun ok => ?_) fun hτ ok u => ?_ <;> rw [e] at ok
    · obtain ⟨hs, yes⟩ := yes ok
      refine ⟨fun x => by rw [f7.secret]; exact hs x, fun x => ?_⟩
      rw [e]
      exact ret_le rfl rfl (yes sd _ ⟨f7.1, f7.2, f7.3, rfl, congrArg (update · _ _) f7.chal,
        fun d => Or.inl (Or.inl (f7.dead d))⟩)
    · rw [valR_ret (r := (none, wipe τ₀ { K7 with
        off := update K7.off (ct, #k.D) 0, dead := K7.dead ∨ (none : Option Pair) = none })) rfl]
      exact no hτ ok _ _ (Or.inr rfl)
  · rw [valL_act, valR_act]
    refine early_le hle _ fun v => ret_le rfl rfl (he nb fin sd _ ⟨f3.1, f3.2, f3.3, ?_, ?_, fun d => Or.inl (f3.dead d)⟩)
    · show update K3.off _ (K3.off _ + 1) = _; rw [f3.off]
    · exact f3.chal.trans (update_eq_self ..).symm
end Flurry.Clock
