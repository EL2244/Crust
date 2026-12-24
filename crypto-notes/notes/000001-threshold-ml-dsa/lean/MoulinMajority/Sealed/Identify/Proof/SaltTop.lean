import MoulinMajority.Sealed.Identify.Proof.SaltBase
import MoulinMajority.Sealed.Identify.Proof.OpensTop
import MoulinMajority.Live.Proof.Potential
/-! # Salts from a table: the law, the counts and guessed salts -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Salt
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
open MoulinMajority.Sealed.Identify.Split (Code Walk Trace)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal BigOperators
variable {G : Setup} {V α β τ : Type} {D : Form G V} {n : ℕ}

theorem Walk.unbind {fair : Split.Fair D} {f : α → Code D β} {Q : β → Trace G → Prop} : ∀ (p : Code D α) L, Walk fair (p.bind f) L Q → Walk fair p L fun a L => Walk fair (f a) L Q
  | .ret _, _, u => u
  | .draw _ k, L, u => fun b m => Walk.unbind (k b) L (u b m)
  | .ask (.inl _) k, L, u => fun r e => Walk.unbind (k r) L (u r e)
  | .ask (.inr _) k, _, u => fun v => Walk.unbind (k v) _ (u v)
theorem spread_code (dec : Reader G) (z : Start D) : Walk (Row.all D) (code dec n z) [] fun _ => Spread n := by
  refine Split.Keeps.then (m := {}) (L := []) (Q := fun _ _ L => Spread n L) (Split.Keeps.hear rfl) fun a m₁ _ s₁ e₁ => .bind ?_
  have := Split.lifetime_rule (fair := Row.all D) (dec := dec) z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} m₁ [] nofun
    ⟨s₁, rfl, by rw [e₁]; exact nofun, by rw [e₁]; exact .nil, by rw [e₁]; exact nofun⟩
  rw [Sure.lifetime_eq] at this
  refine Split.Walk.mono (fun y L u => ?_) _ _ (Walk.unbind _ _ this)
  obtain ⟨⟨logs, le⟩, -⟩ := u
  refine ⟨by rw [logs.nos]; exact List.nodup_reverse.2 List.nodup_range, fun x hx => ?_⟩
  have := List.mem_map_of_mem (f := (·.1.h.no)) hx
  rw [logs.nos, List.mem_reverse, List.mem_range] at this
  exact this.trans_le (by simpa using le)
section
variable {I Q Z σ : Type} {R : Q → Type} {W : Z → Type}
abbrev drawnHost (ν : (z : Z) → PMF (W z)) (h : (x : Q) → σ → Prog Z W (R x × σ)) (x : Q) (s : σ × Tab W) : PMF (R x × σ × Tab W) :=
  (lazyT ν (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem chance_val (ν : (z : Z) → PMF (W z)) (f : Prog Z W (I × σ)) (h : (x : Q) → σ → Prog Z W (R x × σ)) (l : α → σ → Prog Z W Bool) (A : I → Prog Q R α) :
    ENNReal.ofReal ((Game.on ν f h l).chance A) = avg (lazyT ν f fun _ => none) fun y =>
      Hop.val (drawnHost ν h) (fun a s => lazy ν (l a s.1) s.2 true) (A y.1.1) (y.1.2, y.2) := by
  rw [chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), play, lazy_bind, bind_true]
  exact congrArg _ (funext fun y => lazy_run ν h l ..)
theorem val_map (H : (x : Q) → τ → PMF (R x × τ)) (fin : β → τ → ℝ≥0∞) (g : α → β) (p : Prog Q R α) (t : τ) :
    Hop.val H fin (g <$> p) t = Hop.val H (fun a => fin (g a)) p t := by
  unfold Hop.val; rw [lawWith_map, Key.avg_map]
theorem calls_then {o : Q → Bool} {γ : Type} {f : α → Prog Q R β} {f' : α → Prog Q R γ} (u : ∀ a q, Law.Calls o (f a) q → Law.Calls o (f' a) q) (p : Prog Q R α) :
    ∀ q, Law.Calls o (p.bind f) q → Law.Calls o (p.bind f') q := by
  induction p with
  | ret a => exact u a
  | draw d k ih => exact fun q h b m => ih b q (h b m)
  | ask x k ih => exact fun q h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
end
theorem mean_real {S : Type} {i : Fintype S} [Nonempty S] {g : S → ℝ} (h : ∀ b, 0 ≤ g b) : avg (@unif S i _) (fun b => .ofReal (g b)) = .ofReal (𝔼 b, g b) := by
  rw [avg, tsum_fintype, Finset.expect_eq_sum_div_card, Finset.card_univ, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_sum_of_nonneg fun b _ => h b, ENNReal.ofReal_natCast, div_eq_mul_inv, Finset.sum_mul]
  exact sum_congr rfl fun b _ => by rw [unif, PMF.uniformOfFintype_apply, mul_comm]
theorem fromTable : FromTable := fun G V D dec B n W => by
  have pos (s : Salts n) : 0 ≤ advOf (fun y => W y.1) (B.salted dec n s) := by rw [advOf, adv_eq']; exact chance_nonneg ..
  rw [← ENNReal.ofReal_le_ofReal_iff (expect_nonneg fun s _ => pos s), ← mean_real pos]
  simp only [advOf, adv_eq', chance_val, kept_code, salted_code, val_map]
  rw [Key.avg_comm]
  refine Key.avg_mono _ fun y => le_of_eq ?_
  have := fresh_table (H := drawnHost (Oracle.law G) (model D).answer) B
    (fun a s => lazy (Oracle.law G) ((fun b => decide b) <$> W (out a) s.1) s.2 true) _ [] (B.first y.1.1) [] (y.1.2, y.2) 0 (spread_code (n := n) dec y.1.1) nofun
  simpa only [mix_nil] using this
theorem calls_tab (B : Cheaters D) (s : Salts n) (o) (p : Code D α) : ∀ u Q q, Law.Calls o (p.serve (Sure.cheat B) u) q → Law.Calls o (p.serve (tab B s) (u, Q)) q := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | draw d k ih => exact fun u Q q h b m => ih b u Q q (h b m)
  | ask x k ih =>
    intro u Q q h
    rcases x with x | ⟨held, v⟩
    · exact ⟨h.1, fun r => ih r u Q _ (h.2 r)⟩
    change Law.Calls o (Prog.bind (Prog.bind _ _) _) q at h ⊢
    rw [Law.bind_assoc] at h ⊢
    refine calls_then (fun y q' h' => ?_) _ q h
    cases e : v.salt with
    | none => simp only [e] at h' ⊢; exact ih _ _ _ _ h'
    | some c => simp only [e] at h' ⊢; exact ih _ _ _ _ (h' (s.at c.h.no c.h.rid) (PMF.mem_support_uniformOfFintype _))
theorem saltedCalls : SaltedCalls := fun G V D dec B n s z o q h => by
  rw [kept_code, Law.calls_map] at h
  rw [salted_code, Law.calls_map]
  exact calls_tab B s o _ _ _ _ h

/-! ## Guessed salts -/
set_option exponentiation.threshold 600
theorem sane_step (hG : G.Ok) (g : Oracles) (x : Move G) (z : GameState G) (h : z.1.Sane Task.plan) : ∀ r ∈ (fixed g (Sessions.core x z)).support, r.2.1.Sane Task.plan := by
  intro r hr
  obtain ⟨-, k₁, k₂⟩ := keeps G _ hG (planned G hG)
  have m : (r.1, r.2.1, r.2.2, false) ∈ (step Task.plan (Correct.loose G g) x (z.1, z.2, false)).support := by
    rw [Correct.loose_step]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  exact k₁ x z.1 _ h (k₂ _ _ x _ _ m)
theorem sane_serve (hG : G.Ok) (g : (z : Cell G ⊕ Ora) → Below G z) (p : Under' G β) : ∀ z : GameState G, z.1.Sane Task.plan →
    ∀ r ∈ (fixed g (p.serve (floor G) z)).support, r.2.1.Sane Task.plan := by
  induction p with
  | ret a => intro z h r m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro z h r m; obtain ⟨b, -, v⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b z h r v
  | ask x k ih =>
    intro z h r m
    rw [show (Prog.ask x k : Under' G β).serve (floor G) z = floor G x z >>= fun y => (k y.1).serve (floor G) y.2 from rfl, Hop.fixed_bind] at m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine ih y.1 y.2 ?_ r m
    rcases x with x | c
    · rw [show floor G (.inl x) z = second (Sessions.core x z) from rfl, fixed_second'] at my
      exact sane_step hG _ x z h y my
    · rw [(PMF.mem_support_pure_iff ..).1 my]; exact h
def pairsOf (w : World G) : List (Dig × Dig) := w.runs.map fun a => ((a.transcript.reply 1).sid, (a.transcript.reply 2).sid)
theorem stray_right {s : Salts n} {Q : Asked} {w : World G} : Stray s Q w ↔ Right s Q (pairsOf w) := by
  simp only [Stray, Right, pairsOf, List.mem_map, exists_exists_and_eq_and]
theorem straysRare : Strays := fun G V D dec B n hG => by
  have pos (s : Salts n) : 0 ≤ strays dec B n s := chance_nonneg ..
  have card : (Fintype.card Dig : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  have e : (G.maxRuns * n * (Fintype.card Dig : ℝ≥0∞)⁻¹) = .ofReal (n * G.maxRuns / 2 ^ 512) := by
    rw [← card, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm (n : ℝ≥0∞), div_eq_mul_inv]
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _)), ← mean_real pos, ← e]
  simp only [strays, gameOn, comp_on, chance_val, salted_code, val_map]
  rw [Key.avg_comm]
  refine (avg_le_avg fun y hy => ?_).trans (avg_const ..).le
  have sup {γ : Type} {p : Prog (Cell G ⊕ Ora) (Below G) γ} {T r} (m : r ∈ (lazyT (belowLaw G) p T).support) : ∃ g, r.1 ∈ (fixed g p).support :=
    (lazyT_support _ p T r m).imp fun _ u => u.2
  have := guess_rare (H := drawnHost (belowLaw G) (Law.nest (unlayerBy D (keysAsked D)).host (floor G))) B (N := G.maxRuns) (fun t => pairsOf t.1.2.1)
    (fun t => t.1.2.1.Sane Task.plan) (fun t h => by rw [pairsOf, List.length_map]; exact h.count.1) (fun x t h r hr => ?_) (code dec n y.1.1)
    (B.first y.1.1) [] (y.1.2, y.2) (0 : Salts n) ?_
  · simp only [mix_nil] at this
    refine le_of_eq_of_le (congrArg _ (funext fun s => congrArg (Hop.val _ · _ _) (funext fun a => funext fun t => ?_))) this
    show lazy _ (pure (decide (Stray s a.2.2 t.1.2.1))) t.2 true = _
    rw [lazy_pure, PMF.pure_apply, stray_right]
    by_cases h : Right s a.2.2 (pairsOf t.1.2.1) <;> simp [h, indB]
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨g, hg⟩ := sup hu
    unfold Law.nest at hg
    rw [Hop.fixed_map] at hg
    obtain ⟨v, hv, e⟩ := (PMF.mem_support_map_iff ..).1 hg
    rw [← e]
    exact sane_serve hG g _ _ h v hv
  · obtain ⟨g, hg⟩ := sup hy
    change y.1 ∈ (fixed g (_ <$> Prog.serve (floor G) _ GameState.init)).support at hg
    rw [Hop.fixed_map] at hg
    obtain ⟨v, hv, e⟩ := (PMF.mem_support_map_iff ..).1 hg
    rw [← e]
    exact sane_serve hG g _ _ (keeps G _ hG (planned G hG)).1 v hv
end MoulinMajority.Sealed.Identify.Salt
