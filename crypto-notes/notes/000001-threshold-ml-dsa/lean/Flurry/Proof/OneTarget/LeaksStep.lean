import Flurry.Proof.ClockStep
import Flurry.Statement.OneTarget
/-! # One step of the adversary among uniform and real keys, with the simulator's own piece on one side and the leak machine on the other -/
noncomputable section
open Common
namespace Flurry.OneTarget.Turn
open Classical Finset Function
open Clock (Mix valL valR whole front valL_back valR_back valL_get valR_get valL_act valR_act valR_ret ret_le Planted Moved Leak
  piecePads wipe Fix Same Quiet Calm Asked quiet_inner not_either still_refused still_inner quiet_H quiet_mu quiet_pads quiet_fips
  quiet_answer answer_chal need_some test_some tail last hintOr)
open scoped ENNReal
variable {G : Setting} {W : Type}

/-- The simulator with its own pieces, in which the piece with the number `τ₀` is `s` and shows `t`. -/
def known (A : Mat) (τ₀ : ℕ) (s : Pair) (t : Vec 6 Fq) : Core G fun _ : Bytes => Out := { solo (trueKey A) with
  key := fun rest K => if K.count = τ₀ then pure (t, { K with secret := update K.secret K.count s })
    else ownKey (mixed A τ₀) rest K }
/-- The hint is given: it reads no piece, or the machine takes the call. -/
def Serves (M : Machine) (n : ℕ) (x : Ask) (b : Precision) : Prop := x.c = 0 ∨ M.Takes x b ∧ x.k ≤ n
theorem scale₂_zero (s : Pair) : scale₂ 0 s = 0 := by
  refine Prod.ext ?_ ?_ <;> funext i <;> simp [scale₂, scale, ringMul]
/-- A hint on the challenge 0 takes no precision. -/
theorem less_zero (M : Machine) (T k : ℕ) (b : Precision) : M.less ⟨T, k, 0⟩ b = b := by
  have e (n : ℕ) : times n 0 = 0 := by ext i j; simp [times, scale, ringMul]
  simp [Machine.less, times₂, e]
variable {g : (z : Bytes ⊕ Own G) → Plain G z} {A : Mat} {τ₀ : ℕ} {s : Pair} {t : Vec 6 Fq} {M : Machine}
  {le : ℝ≥0∞ → ℝ≥0∞ → Prop} {rf : Precision → Precision}
abbrev knows (A : Mat) (τ₀ : ℕ) (s : Pair) (t : Vec 6 Fq) : Code G (Kept G) (Plain G) := guard (sim A (known A τ₀ s t))
abbrev asks (A : Mat) (τ₀ : ℕ) (t : Vec 6 Fq) : Code G (Kept G) (Three G Leak) := guard (sim A (leaking A τ₀ t))
theorem same_f (h : Kernel Leak W) (y : Bytes) : Same g h ((known (G := G) A τ₀ s t).h y) ((leaking (G := G) A τ₀ t).h y) :=
  .hash y
section
variable (hle : Mix le) {K : Kept G} {w : Precision} {F : Option Seed × Kept G → ℝ≥0∞}
  {F' : (Option Seed × Kept G) × Precision → ℝ≥0∞}
include hle
theorem key_le {Φ : Vec 6 Fq × Kept G → ℝ≥0∞} {Φ'} (rest)
    (b : ∀ s' v, (K.count = τ₀ → s' = s) → let K2 := { K with secret := update K.secret K.count s' }
      le (Φ (v, K2)) (Φ' ((v, wipe τ₀ K2), w))) :
    le (mean (Common.fixed g ((known A τ₀ s t).key rest K)) Φ)
      (mean (run (under g (hintOr M rf s)) ((leaking A τ₀ t).key rest (wipe τ₀ K)) w) Φ') := by
  have e : (wipe τ₀ K).count = K.count := rfl
  simp only [known, leaking, e]
  split_ifs with c
  · have := b s t fun _ => rfl
    simp only [wipe, c, update_idem] at this
    rw [fx_pure, run_pure, mean_pure, mean_pure]; simpa only [wipe, c] using this
  · simp only [ownKey, fx_bind, fx_sample, fx_pure, mean_bind, mean_pure, mean_pure', run_bind, run_sample, mean_map,
      run_pure, e]
    refine hle _ _ _ _ fun s' _ => hle _ _ _ _ fun v _ => ?_
    have := b s' v fun x => (c x).elim
    simp only [wipe, update_comm c] at this
    exact this
theorem early_le {Φ : Vec 6 Fq × Kept G → ℝ≥0∞} {Φ'} (i : Slot G)
    (b : ∀ v, le (Φ (v, { K with off := update K.off i (K.off i + 1) }))
      (Φ' ((v, wipe τ₀ { K with off := update K.off i (K.off i + 1) }), w))) :
    le (mean (Common.fixed g ((known A τ₀ s t).early i K)) Φ)
      (mean (run (under g (hintOr M rf s)) ((leaking A τ₀ t).early i (wipe τ₀ K)) w) Φ') := by
  simp only [known, solo, leaking, putOff, fx_map, fx_sample, run_map, run_sample, mean_map]
  exact hle _ _ _ _ fun v _ => b v
theorem last_le (hM : M.row = G.row) {Φ : Option Pair × Kept G → ℝ≥0∞} {Φ'} (n : ℕ) (i : Slot G) (c : Fin 256 → ℤ)
    (yes : (n = τ₀ → Serves M G.N ⟨i.2, K.off i + 1, c⟩ w) → (n = τ₀ → K.secret n = s) ∧ ∀ x : Pair,
      let K2 := { K with off := update K.off i 0 }
      le (Φ (some x, K2)) (Φ' ((some x, wipe τ₀ K2), if n = τ₀ then M.less ⟨i.2, K.off i + 1, c⟩ w else w)))
    (no : n = τ₀ → ¬ Serves M G.N ⟨i.2, K.off i + 1, c⟩ w → ∀ u w',
      le u (Φ' ((none, wipe τ₀ { K with off := update K.off i 0 }), w'))) :
    le (mean (Common.fixed g ((known A τ₀ s t).last n i c K)) Φ)
      (mean (run (under g (hintOr M rf s)) ((leaking A τ₀ t).last n i c (wipe τ₀ K)) w) Φ') := by
  have e : (wipe τ₀ K).off = K.off := rfl
  simp only [known, solo, leaking, e]
  by_cases hc : n = τ₀ ∧ c ≠ 0
  · obtain ⟨hn, hc⟩ := hc
    rw [if_pos ⟨hn, hc⟩]
    by_cases hk : K.off i < G.N
    · simp only [if_pos hk, run_map, run_call, under_game, mean_map, hintOr]
      split_ifs with ok
      · obtain ⟨hs, yes⟩ := yes fun _ => .inr ⟨ok, hk⟩
        simp only [ownHint, fx_map, fx_sample, mean_map, mean_map', hs hn, hM]
        refine hle _ _ _ _ fun r _ => ?_
        have := yes (scale₂ c s + r)
        rw [if_pos hn] at this; exact this
      · rw [mean_pure']; exact no hn (fun h => h.elim hc fun h => ok h.1) _ _
    · simp only [if_neg hk, run_map, run_pure, mean_map, mean_pure]
      exact no hn (fun h => h.elim hc fun h => hk h.2) _ _
  · rw [if_neg hc]
    simp only [ownHint, fx_map, fx_sample, run_map, run_sample, mean_map, e]
    refine hle _ _ _ _ fun r _ => ?_
    by_cases hn : n = τ₀
    · obtain rfl : c = 0 := by_contra fun h => hc ⟨hn, h⟩
      have := (yes fun _ => .inl rfl).2 (0 + r)
      rw [if_pos hn, less_zero] at this
      rw [scale₂_zero, scale₂_zero]; exact this
    · have e' : (wipe τ₀ K).secret n = K.secret n := update_of_ne hn ..
      have := (yes fun x => (hn x).elim).2 (scale₂ c (K.secret n) + r)
      rw [if_neg hn] at this
      rw [e']; exact this
theorem open_le (m : Mem G) (o : ℕ) (k : Key G) (hq : ∀ a K1, Fix K K1 → le (F (a, K1)) (F' ((a, wipe τ₀ K1), w)))
    (hk : ∀ sp s' K2, (K.count = τ₀ → s' = s) → Planted K K2 k.kid s' → le (F (some sp, K2)) (F' ((some sp, wipe τ₀ K2), w))) :
    le (valL g ((knows A τ₀ s t).open m o k) K F) (valR g (hintOr M rf s) ((asks A τ₀ t).open m o k) (wipe τ₀ K) w F') := by
  have hn {K1} (f : Fix K K1) (K2) (f2 : Fix K1 K2) := hq none K2 (f.trans f2)
  dsimp only [knows, asks, guard, sim]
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
      ((p.1 = τ₀ → Serves M G.N x w) → (p.1 = τ₀ → K.secret p.1 = s) ∧ ∀ sd K2, Moved K K2 (ct, #k.D) 0 (some x.c) →
        le (F (some sd, K2)) (F' ((some sd, wipe τ₀ K2), if p.1 = τ₀ then M.less x w else w))) ∧
      (p.1 = τ₀ → ¬ Serves M G.N x w → ∀ u w' K2, K2.dead → le u (F' ((none, wipe τ₀ K2), w')))) :
    le (valL g ((knows A τ₀ s t).reveal m τ k a ct) K F)
      (valR g (hintOr M rf s) ((asks A τ₀ t).reveal m τ k a ct) (wipe τ₀ K) w F') := by
  have hn' {K1} (f : Fix K K1) (K2) (f2 : Fix K1 K2) := hn K2 (f.trans f2)
  dsimp only [knows, asks, guard, sim]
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
    refine last_le hle hM _ _ _ (fun ok => ?_) fun hτ ok u w' => ?_ <;> rw [e] at ok
    · obtain ⟨hs, yes⟩ := yes ok
      refine ⟨fun x => by rw [f7.secret]; exact hs x, fun x => ?_⟩
      rw [e]
      exact ret_le rfl rfl (yes sd _ ⟨f7.1, f7.2, f7.3, rfl, congrArg (update · _ _) f7.chal,
        fun d => Or.inl (Or.inl (f7.dead d))⟩)
    · rw [valR_ret (r := (none, wipe τ₀ { K7 with
        off := update K7.off (ct, #k.D) 0, dead := K7.dead ∨ (none : Option Pair) = none })) rfl]
      exact no hτ ok _ _ _ (Or.inr rfl)
  · rw [valL_act, valR_act]
    refine early_le hle _ fun v => ret_le rfl rfl (he nb fin sd _ ⟨f3.1, f3.2, f3.3, ?_, ?_, fun d => Or.inl (f3.dead d)⟩)
    · show update K3.off _ (K3.off _ + 1) = _; rw [f3.off]
    · exact f3.chal.trans (update_eq_self ..).symm
end
theorem step_le (hle : Mix le) (hM : M.row = G.row) (rho : Rho) (x : Call G) (m : Mem G) (K : Kept G) (w : Precision)
    (Φ : x.Reply × Mem G × Kept G → ℝ≥0∞) (Φ' : x.Reply × (Mem G × Kept G) × Precision → ℝ≥0∞)
    (hq : ∀ r m1 K1, Calm K m m1 → Fix K K1 → le (Φ (r, m1, K1)) (Φ' (r, (m1, wipe τ₀ K1), w)))
    (ho : ∀ r o k, (∀ K1, Fix K K1 → le (Φ (r, m.afterOpen o k, K1)) (Φ' (r, (m.afterOpen o k, wipe τ₀ K1), w))) ∧
      ∀ s' K2, (K.count = τ₀ → s' = s) → Planted K K2 k.kid s' →
        le (Φ (r, m.afterOpen o k, K2)) (Φ' (r, (m.afterOpen o k, wipe τ₀ K2), w)))
    (hr : ∀ κ τ k d a msg ct, Asked m κ τ k d a ct → let m1 := m.afterReveal κ τ k d.1 a msg ct
      let j := K.off (ct, #k.D) + 1
      (¬ Final ct.S k.i (m.Bound ct) → ∀ r K2, Moved K K2 (ct, #k.D) j (K.chal ct) →
        le (Φ (r, m1, K2)) (Φ' (r, (m1, wipe τ₀ K2), w))) ∧
      (Final ct.S k.i (m.Bound ct) → (∀ j, (j, ct) ∉ m.answered) → ∀ p, K.plant k.kid = some p → ∀ o,
        let y : Ask := ⟨#k.D, j, G.clip (sampleInBall o)⟩
        ((p.1 = τ₀ → Serves M G.N y w) → (p.1 = τ₀ → K.secret p.1 = s) ∧ ∀ r K2, Moved K K2 (ct, #k.D) 0 (some y.c) →
          le (Φ (r, m1, K2)) (Φ' (r, (m1, wipe τ₀ K2), if p.1 = τ₀ then M.less y w else w))) ∧
        (p.1 = τ₀ → ¬ Serves M G.N y w → ∀ u w' r K2, K2.dead → le u (Φ' (r, (m, wipe τ₀ K2), w'))))) :
    le (mean (atFixed g (knows A τ₀ s t) rho A x (m, K)) Φ)
      (mean (atUnder g (hintOr M rf s) (asks A τ₀ t) rho A x ((m, wipe τ₀ K), w)) Φ') := by
  have e : ∀ y, _ := same_f (g := g) (A := A) (τ₀ := τ₀) (s := s) (t := t) (hintOr M rf s)
  rw [atFixed, atUnder, served, step_run, step_run, fx_map, run_map, mean_map, mean_map, mean_map]
  show le (valL g _ K _) (valR g _ _ (wipe τ₀ K) w _)
  by_cases hx : (fun y : Call G => y matches .open .. | .reveal .. | .answer ..) x
  swap
  · refine whole hle ((quiet_inner e rho m x (not_either hx)).all K) ?_
    rintro ⟨_ | v, K1⟩ h1 f
    · exact hq _ _ _ ((still_refused m x).calm K) f
    · exact hq _ _ _ ((fx_leaves g (still_inner _ rho A m x hx K trivial) _ h1 v rfl).calm K) f
  have hn {K1} (f : Fix K K1) (r K2) (f2 : Fix K1 K2) := hq r _ K2 ((still_refused m x).calm K) (f.trans f2)
  cases x with
  | «open» o e' sum =>
    refine front hle ((Quiet.need _).all K) (fun a K1 _ f1 => ?_) (hn (.refl K) _)
    refine front hle ((Quiet.test _).all K1) (fun _ K2 h2 f2 => ?_) (hn f1 _)
    have f2 := f1.trans f2
    refine front hle ((quiet_H _).all K2) (fun kid K3 _ f3 => ?_) (hn f2 _)
    have f3 := f2.trans f3
    rw [valL_back, valR_back]
    refine open_le hle m o _ ?_ fun sp s' K4 c p => (ho _ o _).2 s' K4 (f3.1 ▸ c) (p.front f3)
    rintro (_ | sp) K4 f4
    · exact hn f3 _ K4 f4
    · exact (ho _ o _).1 K4 (f3.trans f4)
  | reveal κ τ salt S L sum msg =>
    refine front hle ((Quiet.need _).all K) (fun k K1 h1 f1 => ?_) (hn (.refl K) _)
    refine front hle ((Quiet.need _).all K1) (fun d K2 h2 f2 => ?_) (hn f1 _)
    have f2 := f1.trans f2
    refine front hle ((Quiet.need _).all K2) (fun a K3 h3 f3 => ?_) (hn f2 _)
    have f3 := f2.trans f3
    refine front hle ((Quiet.test _).all K3) (fun _ K4 h4 f4 => ?_) (hn f3 _)
    have f4 := f3.trans f4
    refine front hle ((quiet_mu e _ _).all K4) (fun mu K5 h5 f5 => ?_) (hn f4 _)
    have f5 := f4.trans f5
    have hmu : ∃ o, mu = take 64 o := by
      rw [lift_muOf] at h5
      exact fx_leaves g (tail (P := fun v => ∃ o, v = take 64 o) _ (fun _ => tail _ fun o => last ⟨o, rfl⟩) K4 trivial) _ h5 mu rfl
    have ask (nb) : Asked m κ τ k d a ⟨k.kid, mu, salt, S, L, sum⟩ :=
      ⟨need_some h1, need_some h2, need_some h3, test_some h4, rfl, hmu, nb⟩
    rw [valL_back, valR_back]
    have eo : K5.off = K.off := f5.off
    refine reveal_le hle hM m τ k a _ (hn f5 _) (fun nb fin sd K6 mv => ?_) fun nb fin na p hp o => ?_
    · exact (hr κ τ k d a msg _ (ask nb)).1 fin _ K6 (eo ▸ f5.chal ▸ mv.front f5)
    · obtain ⟨yes, no⟩ := (hr κ τ k d a msg _ (ask nb)).2 fin na p (f5.plant ▸ hp) o
      rw [eo, f5.secret]
      exact ⟨fun ok => ⟨(yes ok).1, fun sd K6 mv => (yes ok).2 _ K6 (mv.front f5)⟩, fun c ok u w' K6 dd => no c ok u w' _ K6 dd⟩
  | answer τ sd =>
    refine front hle ((Quiet.need _).all K) (fun a K1 h1 f1 => ?_) (hn (.refl K) _)
    refine front hle ((Quiet.need _).all K1) (fun ct K2 h2 f2 => ?_) (hn f1 _)
    have f2 := f1.trans f2
    refine front hle ((Quiet.need _).all K2) (fun k K3 h3 f3 => ?_) (hn f2 _)
    have f3 := f2.trans f3
    refine front hle ((quiet_pads ..).all K3) (fun pad K4 _ f4 => ?_) (hn f3 _)
    have f4 := f3.trans f4
    refine front hle (((quiet_H _).map _).all K4) (fun r K5 _ f5 => ?_) (hn f4 _)
    have f5 := f4.trans f5
    refine front hle ((quiet_fips e _).all K5) (fun out K6 _ f6 => ?_) (hn f5 _)
    have f6 := f5.trans f6
    refine front hle ((quiet_fips e _).all K6) (fun o K7 _ f7 => ?_) (hn f6 _)
    have f7 := f6.trans f7
    refine front hle ((quiet_H _).all K7) (fun β K8 _ f8 => ?_) (hn f7 _)
    have f8 := f7.trans f8
    refine front hle ((quiet_answer (A := A) (c := known A τ₀ s t) (c' := leaking A τ₀ t) m τ k a ct r _ β).all K8)
      (fun z K9 h9 f9 => ret_le rfl rfl (hq _ _ _ ⟨rfl, rfl, fun y hy => ?_⟩ (f8.trans f9))) (hn f8 _)
    rcases List.mem_cons.1 hy with rfl | hy
    · have := answer_chal (A := A) (c := known A τ₀ s t) m τ k a ct r _ β K8 _ h9 (Option.some_ne_none z)
      rw [f8.chal] at this; right; dsimp only; exact this
    · exact .inl hy
  | _ => simp at hx
end Flurry.OneTarget.Turn
