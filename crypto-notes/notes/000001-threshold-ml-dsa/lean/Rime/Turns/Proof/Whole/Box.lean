import Rime.Proof.Box.Top
/-! # The box of honest signers, for the win that reads complete sessions alone

A content counts against the forger once its picks are made, that is once all its honest signers are bound. The steps are
those of Rime/Proof/Box/Many.lean, with this test at the end. -/
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Turns.Whole
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core Rime.Core.Many
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
def picked (c : Sums.Content ρ W) (x : Bytes) : Prop := c.picks.isSome → x.take 64 ≠ c.mu.bytes
def planned (c : Many.Content ρ W) (x : Bytes) : Prop := c.plan.isSome → x.take 64 ≠ c.mu.bytes
def ends (o : Bytes × Bytes) (s : Sums.State ρ W) : P Bool := s.img.elim (pure false) fun img =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, ∀ c ∈ s.contents, picked c x)) <$> pointOf call ⟨s.rho, s.A, high (∑ C, img C)⟩ o.1 o.2
abbrev Box (ρ : Row) (W : World ρ.n) := Game (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes)
def tries : Box ρ W := .on (fun _ : Bytes => unif Out)
  (sample (unif (Key × Mat)) >>= fun i => pure (i, ⟨i.1, i.2, none, none, fun _ => none, false, []⟩)) (Sums.answer C') ends
def stage (φ : Figures) (st : Stage) (guard : Bool) : Box ρ W :=
  .on (fun _ : Bytes => unif Out) (first φ (st ≠ .early) guard) (Many.held C' st) (Many.ending picked)
def images (φ : Figures) (l : Law) : Box ρ W := .on (fun _ : Bytes => unif Out) (first φ true true) (staged C' l) (Many.ending planned)
variable {φ : Figures} {y top : ℝ} (B : Many.Caller ρ W)

section Early
open Rime.Core.Mix
theorem last (g : Table) (O : Bytes → Out) (rho : Key) (A : Mat) (o s c p) (rel : Mixed (W := W) g rho A s c p) :
    fixed (Mix.laid g O) (ends o s) true ≤ mix c p fun t => fixed O (Many.ending picked o t) true := by
  have no (s : Sums.State ρ W) (h : s.img = none) (c : ℝ≥0∞) : fixed (Mix.laid g O) (ends o s) true ≤ c := by
    rw [ends, h]; exact (PMF.pure_apply_of_ne false true nofun).trans_le zero_le
  cases rel with
  | before => exact no _ rfl _
  | dead s p h =>
    rcases h with h | h
    · cases k : s.img with
      | none => exact no _ k _
      | some t => simp [ends, k, h, PMF.map_apply]
    · exact no _ h.2 _
  | live r E img shares cs h h' =>
    cases img with
    | none => exact no _ rfl _
    | some t =>
      simp only [mix_pure, ends, Many.ending, Option.elim, fixed_map, map_true, fixed_pointOf]
      exact avg_mono _ fun y => ind_le id
theorem early (T : Tools) (t : 1 ≤ ρ.t) (sub : W.C ⊆ C'.1) (H : φ.HoldsMasked ρ y top) :
    (tries C').chance B ≤ 1 / passRate (Masked.setting ρ W) * (stage C' φ .early false).chance B := by
  have few : W.C.card < ρ.t := (Finset.card_le_card sub).trans_lt (C'.2.trans_lt (Nat.sub_lt t Nat.one_pos))
  have e : stage C' φ .early false = Game.on (fun _ : Bytes => unif Out)
    (sample (startLaw (Masked.setting ρ W) false) >>= fun k =>
      pure ((k.rho, k.A), ⟨k, false, none, fun _ => none, false, [], fun _ => none⟩)) (Many.held C' .early) (Many.ending picked) := rfl
  rw [tries, e]
  exact early_le T _ _ _ _ _ _ _ B fun O g i =>
    val_le_mix (Mixed g i.1 i.2) (last g O i.1 i.2) (Many.step C' g O i.1 i.2 few H.cut) (B i) _ _ _ .before
theorem guards (H : φ.HoldsMasked ρ y top) :
    (stage C' φ .early false).chance B ≤ (stage C' φ .early true).chance B + φ.dA + φ.dE := by
  rw [add_assoc]
  exact on_differ _ _ (fun k : Start => (k.rho, k.A)) _ _ _ _ B _ _ (fun k h => by simp only [h, decide_false, Bool.and_false])
    (rare_start _ H.common _) (add_nonneg H.common.signs.1 H.common.signs.2.1)
end Early

theorem samples (T : Tools) (H : φ.HoldsMasked ρ y top) : (stage C' φ .early true).chance B ≤
    Real.exp (lamS ρ W φ) * (stage C' φ .exact true).chance B ^ (1 - 1 / 16384 : ℝ) := by
  obtain ⟨-, -, -, n0, p0, -⟩ := H.common.signs
  have h0 := H.common.piece; have h1 := H.common.nonce _ rfl
  rw [fig_moment] at h0 h1
  set c := ρ.K * (16383 * φ.nonce) with hc
  have c0 : 0 ≤ c := by positivity
  have pays {s t : WithNonces ρ W} {n : ℕ} (h : Grows s t n) : xp (binds s * c - binds t * c) ≤ xp (-(n * c)) :=
    xp_mono (by have : ((binds s + n : ℕ) : ℝ) ≤ binds t := Nat.cast_le.2 h.2
                push_cast at this; nlinarith)
  have still (x s) : Mom hashLaw 16384 (Many.held C' .exact x s) (Many.held C' .exact x s) (fun r => xp (binds s * c - binds r.2 * c)) 1 :=
    .same order_one ((held_after .exact x s).mono fun r h => (pays h).trans (by simp [xp_zero]))
  refine (renyi_on T order_one _ (fun s => binds s * c) (·.contents.length ≤ W.qS) (16383 * φ.piece) (W.qS * most ρ W * c)
    (.bind order_one (u := 1) (.sample order_one (start_moment order_one _ _ _ (by rw [if_neg (by simp), if_pos (by simp)]; exact h0)))
      fun _ => .same order_one (.all _ fun _ => le_rfl))
    (.bind (.all (P := fun _ => True) _ fun _ => trivial) fun k _ => .pure ⟨Nat.zero_le _, by positivity⟩)
    (fun x s i => (held_after .exact x s).mono fun _ h => h.1 i) (fun x s i => ?_)
    (fun t i => mul_le_mul_of_nonneg_right (by exact_mod_cast (binds_le t).trans (Nat.mul_le_mul_right _ i)) c0) B).trans
    (mul_le_mul_of_nonneg_right (exp_order (le_of_eq (by unfold lamS; rw [hc]; ring)) (by unfold lamS; positivity))
      (Real.rpow_nonneg (Core.chance_nonneg _ _) _))
  cases x with
  | bind m j off =>
    simp only [Many.held, reduceCtorEq, if_false, if_true]
    split
    · rename_i img d _ hd
      by_cases a : ¬ s.lost ∧ j ∈ d.honest ∧ d.x j = none
      · simp only [if_pos a]
        refine .bind order_one (u := fun _ => xp (-c)) (.sample order_one (moment_xp (moment_each_xp order_one fun _ => h1) (by linarith)))
          fun x => .same order_one ?_
        have e {t : WithNonces ρ W} {d'} (ht : t.contents = s.contents.set m d') (hS : d'.S = d.S) (hx : d'.x = update d.x j (some x)) :
            xp (binds s * c - binds t * c) ≤ xp (-c) := by simpa using pays (grows_put hd ht (binders_put a.2.1 a.2.2 hS hx))
        split_ifs
        · exact .bind (.all (P := fun _ => True) _ fun _ => trivial) fun o _ => .pure (e rfl rfl rfl)
        · exact .pure (e rfl rfl rfl)
      · simp only [if_neg a]; exact .same order_one (.pure (by simp [xp_zero]))
    · exact .same order_one (.pure (by simp [xp_zero]))
  | _ => exact still _ s

section Fresh
open Rime.Core.Anew
theorem freshens (T : Tools) (H : φ.HoldsMasked ρ y top) (v : Gains) (bounds : v.Bounds Sums.Call.isOra B) : let m := W.qS * ρ.K
    Near ((stage C' φ .exact true).chance B) ((stage C' φ .fresh true).chance B)
      (v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) (v.freshE 1 (8 * m + 8) m (φ.e * φ.cell)) := by
  have pos : 0 ≤ φ.e * φ.cell := mul_nonneg (zero_le_one.trans H.common.e.1) H.common.signs.2.2.1
  have := near (W.qS * ρ.K) _ false (Many.begin ρ W φ) (Many.code C') (Many.close picked) T Sums.Call.isOra
    (fun s => (s.contents.length - full s.contents + (W.qS - s.contents.length)) * ρ.K * 8 + 8) (8 * (W.qS * ρ.K) + 8) pos ?_
    (fun y hy => ?_) ?_ ?_ B v bounds
  · rwa [world_stage C' H, world_stage C' H] at this
  · intro x s h; cases x <;> first | exact ora_rd .. | cases h
  · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    simp only [List.length_nil, Nat.zero_sub, Nat.sub_zero, zero_add]; omega
  · intro x s h
    obtain ⟨j, a, -, b, c⟩ := code_counts C' x s
    have e : j * ρ.K ≤ (s.contents.length - full s.contents + (W.qS - s.contents.length)) * ρ.K := Nat.mul_le_mul_right _ (by omega)
    refine ⟨_, a h, by omega, bind_pure (Many.code C' x s) ▸ leaves_bind (f := pure) c fun y u => ?_⟩
    have : (y.2.contents.length - full y.2.contents + (W.qS - y.2.contents.length) + j) * ρ.K ≤
      (s.contents.length - full s.contents + (W.qS - s.contents.length)) * ρ.K :=
      Nat.mul_le_mul_right _ (by have := u.1; have := u.2.1; have := full_le y.2.contents; omega)
    rw [add_mul] at this; show _ ≤ _; omega
  · intro a s; unfold Many.close; cases s.img with
    | none => trivial
    | some t => exact cost_map _ (cost_mono (cost_pointOf ..) (by omega))
end Fresh

section Late
open Rime.Core.Late
theorem stages : (stage C' φ .fresh true).chance B ≤ (images C' φ .real).chance B := by
  refine (chance_on ..).trans_le (le_of_le_of_eq (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_on ..).symm)
  refine lazy_mono fun G => ?_
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, show decide (Stage.fresh ≠ .early) = true from rfl]
  simp only [fixed_run]
  simp only [Many.first, fixed_bind, Late.fixed_sample, fixed_pure, avg_eq_mean, mean_bind, mean_pure]
  refine mean_mono _ fun k _ => ?_
  have := val_two (l := fun x s => fixed G (Many.held C' .fresh x s)) (r := fun x s => fixed G (Many.staged C' .real x s))
    (fun s : Mid ρ W => (lefts s).map (Late.fill s · s.set)) (fun s => (rights s).map (Late.fill s · s.set)) Late.Inv
    (f := fun a s => fixed G (Many.ending picked a s) true) (f' := fun a s => fixed G (Many.ending planned a s) true)
    (fun a s ok => ?_) (fun x s F F' ok H => by rw [mean_map, mean_map]; exact step_le x H ok) (B (k.rho, k.A))
    ⟨k, false, none, fun _ => none, true && decide (¬ (φ.Good k.A ∧ φ.Even k.g)), [], fun _ => none⟩ ⟨by simp, by simp⟩
  · simp only [lefts, rights, List.map_nil, prodL, mean_map, mean_pure] at this; exact this
  rw [mean_map, mean_map]
  refine mean_le _ fun v hv => (mean_const (rights s) _).ge.trans (mean_mono _ fun v' hv' => ending_le a fun x h b hb => ?_)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨c, hc, e⟩ := from_at hv' hn
  obtain ⟨U, rfl⟩ := Late.mem_right e
  have lt : n < v.length := by rw [length_of hv]; exact (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨c', hc', e'⟩ := from_at hv (List.getElem?_eq_getElem lt)
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  obtain ⟨X, e'⟩ := Late.mem_left e'
  have := h _ (List.getElem_mem lt)
  rw [e'] at this
  exact fun p => this (by simpa [Late.view, Late.again] using p)
end Late

theorem compare {l l' : Law} {a cw cf cp : ℝ} (H : Charges ρ W φ l l' a cw cf cp) : (images C' φ l).chance B ≤
    Real.exp (W.qS * (ρ.K * (most ρ W * cw + cp)) / a) * (images C' φ l').chance B ^ (1 - 1 / a) := by
  refine Many.renyi_on H.order _ _ _ _ _ (Held.total cw cf cp) (Held.Ok φ) _ (fun k => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl⟩)
    (fun x _ => Many.keeps C' l' x) (fun x _ T => step_moment C' H x T) (fun _ => total_le H) B
  · by_cases g : φ.Good k.A ∧ φ.Even k.g
    exacts [.inl g, .inr ⟨by simpa using not_and_or.1 g, nofun⟩]
  exacts [nofun, Nat.zero_le _, fun h => (h rfl).elim, nofun]
theorem rejects (H : φ.HoldsMasked ρ y top) : (images C' φ .real).chance B ≤
    Real.exp (lam ρ W φ y top / φ.a) * (images C' φ .ideal).chance B ^ (1 - 1 / φ.a) := by
  refine (compare C' B (charges_real H)).trans (le_of_eq ?_)
  congr 3; unfold lam Many.release; ring
theorem peels (H : φ.HoldsMasked ρ y top) :
    (images C' φ .ideal).chance B ≤ φ.e ^ (most ρ W * (W.qS * ρ.K)) * (images C' φ .peeled).chance B := by
  refine le_of_orders fun b hb => (compare C' B (charges_peel H hb)).trans (le_of_eq ?_)
  have he : 0 < φ.e := one_pos.trans_le H.common.e.1
  congr 1
  rw [← Real.exp_log (pow_pos he _), Real.log_pow]
  congr 1; push_cast; field_simp; ring

section Join
open Rime.Core.Join Finset
theorem wins {C' : PieceSet (Masked.setting ρ W)} {s : Many.State ρ W (Many.Content ρ W)} {u : Relay ρ W × Core.State} (h : Many.Rel C' s u)
    {x : Bytes} (w : ∀ c ∈ s.contents, planned c x) : Core.Wins (.claim true) u.2 x := fun a ha => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨m, c', n, k, e, hp, rfl⟩ := h.cover j hj
  obtain ⟨c, e', same, f⟩ := h.back e
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 (same.plan ▸ hp)
  obtain ⟨a, g, g'⟩ := f p hp' k
  rw [List.getElem?_eq_getElem hj] at g
  rw [Option.some.inj g, g'.mu]
  exact w c (List.mem_of_getElem? e') (same.plan ▸ hp)
theorem joins (T : Tools) (ht : 1 ≤ ρ.t) (hC : W.C ⊆ C'.1) (H : φ.HoldsMasked ρ y top) (tries : ℕ) : (images C' φ .peeled).chance B ≤
    (ideal (frame ρ W tries) φ true true .plain (.claim true)).chance ((toIdeal C').run B) := by
  refine through (lf := (toIdeal C').first) (lh := (toIdeal C').host) T (Many.Rel C') (·.lost = true) (fun g a s d => ?_)
    (fun g => Many.stays g) (fun g a s u h => ?_) (fun g x s u F F' h a b => (keeps_all (tries := tries) g ht hC H x s u.1 u.2 F F' h a b).trans_eq
      (mean_map ..).symm) (fun g F F' dead le => ?_) B
  · unfold Many.ending; rcases s.img with _ | t
    · exact PMF.pure_apply_of_ne _ _ nofun
    · rw [Option.elim_some, Join.fixed_map]; exact map_none _ fun r => by simp [d]
  · have hd : u.2.dealt = _ := h.dealt
    simp only [Many.ending, Core.ending, hd, h.g, h.set, h.rho, h.A]
    rcases s.img with _ | t
    · exact le_rfl
    · simp only [Option.elim_some, Option.map_some, Join.fixed_map]
      refine map_le _ fun r => ?_
      simp only [decide_eq_true_eq, h.lost]
      exact fun ⟨_, x, a, b⟩ => ⟨nofun, x, a, wins h b⟩
  · simp only [first, startLaw, toIdeal, Join.fixed_bind, Join.fixed_sample, Join.fixed_pure, mean_bind, mean_bind', mean_pure', Join.lawWith_bind,
      lawWith_sample, lawWith_pure, mean_map, if_true]
    refine mean_mono _ fun a _ => (mean_comm ..).trans_le (mean_mono _ fun s _ => mean_mono _ fun r _ => ?_)
    cases e : true && decide ¬(φ.Good a.2.1 ∧ φ.Even a.2.2)
    · exact le _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun z => (z rfl).elim, rfl, rfl,
        Nat.zero_le _, rfl, by simp, by simp, by simp, by simp⟩
    · exact (dead _ _ rfl).trans_le zero_le
end Join

theorem tries_le (T : Tools) (ht : 1 ≤ ρ.t) (hC : W.C ⊆ C'.1) (H : φ.HoldsMasked ρ y top) (n : ℕ) (v : Gains) (hn : 1 ≤ n)
    (hv : v.Bounds Sums.Call.isOra B) : (tries C').chance B ≤ Many.bound C' φ y top n v B true := by
  have e := H.common.e
  exact shape (passRate_nonneg _) H.common.order (Core.chance_nonneg _ _) (Core.chance_nonneg _ _) (early C' B T ht hC H) (guards C' B H)
    (samples C' B T H) (freshens C' B T H v hv) ((stages C' B).trans (rejects C' B H))
    ((peels C' B H).trans (mul_le_mul_of_nonneg_left ((joins C' B T ht hC H n).trans (Core.ends T (Many.frame ρ W n) φ _
      ⟨H.common, H.above.1, hn⟩ v true ((Many.joins T ρ W C' φ y top B true ht hC H).2 v hv))) (pow_nonneg (by linarith) _)))
end Rime.Turns.Whole
