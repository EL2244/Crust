import Rime.Mldsa87.Masked.Proof.Recorded.Dry
import Rime.Mldsa87.Masked.Proof.Recorded.Last
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Recorded
open Classical Finset Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {G : Setting} {T : Signer G} {Q α β : Type} {R : Q → Type} {c : Q → Bool} {hash : Bytes → Prog Q R Out}

theorem step_le {p : Prog Q R α} {f : α → Prog Q R β} {n k : ℕ} (h : Law.Calls c p n) (l : n ≤ k) (h' : ∀ a, Law.Calls c (f a) (k - n)) :
    Law.Calls c (p >>= f) k := calls_le h h' (by omega)
theorem calls_digest (h : ∀ y, Law.Calls c (hash y) 1) (k msg) : Law.Calls c (digest hash k msg) 2 :=
  calls_add (h _) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _
theorem calls_recompute (h : ∀ y, Law.Calls c (hash y) 1) (k msg s) : Law.Calls c (recompute hash k msg s) 3 :=
  calls_add (calls_digest h ..) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _
theorem calls_pointOf (h : ∀ y, Law.Calls c (hash y) 1) (k msg y) : Law.Calls c (pointOf hash k msg y) 7 := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => exact calls_pure _
  | some s =>
    have v : Law.Calls c (verify hash k msg s) 4 :=
      calls_add (calls_recompute h ..) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _
    exact calls_add v fun _ => calls_add (m := 0) (calls_recompute h ..) fun _ => calls_pure _
theorem calls_steer (h : ∀ y, Law.Calls c (hash y) 1) (A t hidden mu w) : Law.Calls c (steer hash A t hidden mu w) 16 :=
  calls_add (n := 8 * 1) (calls_each fun _ => Law.calls_map.2 (h _)) fun _ =>
    calls_add (n := 8 * 1) (m := 0) (calls_each fun _ => Law.calls_map.2 (h _)) fun _ => calls_pure _
def askF {P : Type} : Ask G P → Bool | .f _ => true | _ => false
section Signer
variable {ρ : Row} {W : World ρ.n}
theorem no_H (x : Masked.Point ρ W) : Law.Calls askF (Masked.H x) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem no_own (u : Use) : Law.Calls askF (Masked.own (ρ := ρ) (W := W) u) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem one_f (y : Bytes) : Law.Calls askF (Masked.fips (ρ := ρ) (W := W) y) 1 := calls_one _
theorem no_then {p : Prog Q R α} {f : α → Prog Q R β} {k : ℕ} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) k) :
    Law.Calls c (p >>= f) k := calls_le h h' (by omega)
theorem no_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (each n f) 0 := calls_each (n := 0) h
theorem no_offer : Law.Calls askF (Masked.offer (ρ := ρ) (W := W)) 0 := no_then (calls_sample _) fun _ => no_H _
theorem no_values (g a u salt) : Law.Calls askF (Masked.values (ρ := ρ) (W := W) g a u salt) 0 :=
  no_then (no_H _) fun _ => no_then (no_each fun _ => no_then (no_H _) fun _ => Law.calls_map.2 (no_own _)) fun _ =>
    no_then (no_own _) fun _ => no_then (no_H _) fun _ => calls_pure _
theorem no_share (a S v X k ch) : Law.Calls askF (Masked.share (ρ := ρ) (W := W) a S v X k ch) 0 := by
  unfold Masked.share
  refine no_then (no_H _) fun _ => no_then (no_own _) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact calls_pure _
  refine no_then (no_H _) fun _ => no_then ?_ fun _ => calls_pure _
  exact no_then (no_each fun _ => calls_ite (Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩) (calls_pure _)) fun _ => calls_pure _
theorem calls_masked (g a room x l) : Law.Calls askF (Masked.step (ρ := ρ) (W := W) g a room x l) (16 * ρ.K + 12) := by
  cases x with
  | offer => rw [Masked.step]; exact calls_ite (no_then no_offer fun _ => calls_pure _) (calls_pure _)
  | commit u salt =>
    rw [Masked.step]
    exact calls_ite (no_then (no_values ..) fun _ => calls_ite (no_then no_offer fun _ => calls_pure _) (calls_pure _)) (calls_pure _)
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]
    split
    · exact calls_ite (no_then (no_values ..) fun _ => calls_ite (step_le (calls_digest one_f ..) (by omega) fun _ =>
        no_then (no_H _) fun _ => calls_pure _) (calls_pure _)) (calls_pure _)
    · exact calls_pure _
  | sign u sd =>
    rw [Masked.step]
    split
    · refine calls_ite (no_then (no_each fun _ => calls_ite (no_H _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)) (calls_pure _)
      refine step_le (calls_each fun _ => calls_steer one_f ..) (by omega) fun p => calls_ite ?_ (calls_pure _)
      refine no_then (no_H _) fun _ => no_then (no_values ..) fun _ => no_then (no_each fun m => ?_) fun _ => calls_pure _
      cases p m
      exacts [calls_pure _, no_share ..]
    · exact calls_pure _
end Signer
theorem calls_answer {w : ℕ} (h : ∀ g a room x l, Law.Calls askF (T.step g a room x l) w) (x : Call T) (s : State T)
    (hx : ¬ x.isOra) : Law.Calls isF (answer x s) w := by
  have dry {β γ : Type} {p : Y T β} (d : Dry p) (f : Option β → γ) : Law.Calls isF (f <$> p.run) w :=
    Law.calls_map.2 (Law.calls_mono d (Nat.zero_le _))
  have both {β γ δ : Type} {p : Y T β} {p' : Y T γ} (d : Dry p) (d' : Dry p') (e : β → Option γ) (f : Option β → Option γ → δ) :
      Law.Calls isF (p.run >>= fun o => f o <$> o.elim p'.run fun x => pure (e x)) w :=
    Law.calls_mono (calls_add (n := 0) (m := 0) d fun o => Law.calls_map.2 (by cases o; exacts [d', calls_pure _])) (Nat.zero_le _)
  cases x with
  | ora z => exact absurd rfl hx
  | name p => rw [answer]; exact calls_pure _
  | start i => rw [answer]; split; exacts [calls_ite (dry (dry_start ..) _) (calls_pure _), calls_pure _]
  | step m r => rw [answer]; split; exacts [both (dry_step ..) (dry_spill ..) _ _, calls_pure _]
  | recover i r => rw [answer]; split; exacts [calls_ite (both (dry_recover ..) (dry_unboxed ..) _ _) (calls_pure _), calls_pure _]
  | away i x => rw [answer]; exact calls_ite (dry (dry_away ..) _) (calls_pure _)
  | request n l x =>
    rw [answer]
    split
    · refine Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (h ..) fun y => ?_) (one_mul w).le)
      cases y <;> first | exact calls_pure _ | exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_pure _
theorem calls_lower {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (onSide c) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun z => calls_call _ (by simp)) (one_mul n).le

def naught (T : Signer G) (g : Group G) (_ : Log G) (f : Forgery G) : X T Bool := do
  (← pointOf fips g.pk (format f.ctx f.msg) f.first).elim (pure false) fun x => (fun o => decide (take 64 o = zero)) <$> fips x
theorem n_naught (g l f) : NoDraw (naught T g l f) :=
  noDraw_bind (noDraw_pointOf fips_noDraw ..) fun | none => noDraw_pure _ | some _ => noDraw_map _ (fips_noDraw _)
theorem eval_naught (τ : (z : Ora T) → z.Ans) {g l f} : Hop.eval τ (naught T g l f) = true ↔
    ∃ x ∈ Hop.eval τ (pointOf fips g.pk (format f.ctx f.msg) f.first), take 64 (τ (.f x)) = zero := by
  rw [naught, eval_bind]
  cases Hop.eval τ (pointOf fips g.pk (format f.ctx f.msg) f.first)
  · simp
  · simp only [fips, Option.elim, eval_map, eval_call, Option.mem_def, Option.some.injEq, exists_eq_left']; exact decide_eq_true_iff
def rare : (z : Ora T) → Set z.Ans | .f _ => {o | take 64 o = zero} | _ => ∅
theorem rare_le (z : Ora T) (h : isF z) : z.law.toOuterMeasure (rare z) ≤ .ofReal (1 / 2 ^ 512) := by
  cases z <;> try cases h
  have := mean_take_set 64 (by norm_num) {zero} 1 (by simp)
  rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_trans (le_of_eq (tsum_congr fun o => ?_)) (this.trans (by simp))
  by_cases e : take 64 o = zero <;> simp [Set.indicator, rare, e, Ora.law]
theorem asked_ending (τ : (z : Ora T) → z.Ans) {f s} (e : Hop.eval τ (ending (naught T) f s) = true) :
    ∃ x, .f x ∈ asked τ (ending (naught T) f s) ∧ take 64 (τ (.f x)) = zero := by
  obtain ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e
  obtain ⟨x, hx, e⟩ := (eval_naught τ).1 e
  refine ⟨x, ?_, e⟩
  rw [ending, Option.mem_def.1 hp, Option.elim, asked_bind, Option.mem_def.1 hg, Option.elim, naught, asked_bind, Option.mem_def.1 hx]
  simp [fips]
theorem naught_le [∀ x, Countable (T.A x)] {w : ℕ} (h : ∀ g a room x l, Law.Calls askF (T.step g a room x l) w) (hw : 8 ≤ w)
    (A : Attacker T) (v : Gains) (N : ℕ) (b : v.Bounds Call.isOra A) (m : Sends Call.isOra A N) :
    (by' (naught T)).chance A ≤ max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 512)) := by
  have C := tools.collides _ _ _ _ (by' (naught T)) Call.isOra isF A
  have own : (by' (naught T)).Own Call.isOra (onSide isF) A (w * (N + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ _ _ _ A N m).1 (fun _ => True) w
      ⟨fun _ => spends_of (calls_lower (no_then (calls_sample _) fun _ => no_then (no_each fun _ => calls_ite (dry_H _) (calls_pure _))
        fun _ => calls_pure _)) (leaves_true _), fun x s hx _ => spends_of (calls_lower (calls_answer h x s hx)) (leaves_true _),
      fun f s _ => calls_lower (by
        unfold ending
        cases s.description with
        | none => exact calls_pure _
        | some p => exact no_then (dry_check ..) fun
          | none => calls_pure _
          | some _ => step_le (calls_pointOf (fun _ => calls_one _) ..) (by omega) fun
            | none => calls_pure _
            | some _ => Law.calls_map.2 (Law.calls_mono (calls_one _) (by omega)))⟩
  have fit : (by' (naught T)).Profile Call.isOra (fun _ => false) fun _ => 1 := by
    intro x s hx
    cases x <;> try cases hx
    exact ⟨lower (call _), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine C.1.symm.trans_le (le_trans ?_ ((C.2 v 1 _ fit b).2 rare _ (by positivity) rare_le own))
  have n (f) (s : State T × Seen (Ora.Ans (T := T))) : NoDraw ((raise (lower (ending (naught T) f s.1))).serve (logger isF) s.2) :=
    noDraw_serve (by rw [raise_lower]; exact noDraw_ending n_naught ..) (fun z l => show NoDraw (logger isF z l) from fun _ => trivial) _
  refine last_le₂ _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun f s => noDraw_map _ (n f s))
    (fun f s => noDraw_map _ (n f s)) (fun τ f s _ e => ?_) A
  have key (φ : Bool × Seen (Ora.Ans (T := T)) → Bool) (s : State T × Seen Ora.Ans) (τ : (z : Ora T) → z.Ans) :
      Hop.eval τ (φ <$> (raise (lower (ending (naught T) f s.1))).serve (logger isF) s.2) = φ (Hop.eval τ (ending (naught T) f s.1),
        ((asked τ (ending (naught T) f s.1)).filter isF).map (fun z => ⟨z, τ z⟩) ++ s.2) := by
    rw [eval_map, raise_lower, eval_logger]
  obtain ⟨x, hx, z⟩ := asked_ending τ (@of_decide_eq_true _ (propDecidable _) ((key _ s τ).symm.trans e))
  exact (key _ s τ).trans (@decide_eq_true _ (propDecidable _)
    ⟨⟨.f x, τ (.f x)⟩, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hx, rfl⟩, rfl⟩), z⟩)
theorem masked : Masked := fun ρ W A v N b m => by
  have k (x) : Countable ((Masked.signer ρ W).A x) := by cases x <;> infer_instance
  have (z : Ora (Masked.signer ρ W)) : Countable z.Ans := countable_ora k z
  refine le_trans ?_ (add_le_add le_rfl (naught_le calls_masked (by omega) A v N b m))
  rw [old_eq, new_eq]
  refine last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun τ f s _ =>
    true_le (noDraw_ending (n_new _) ..) (noDraw_ending (n_old _) ..) (noDraw_ending n_naught ..) fun e => ?_) A
  obtain ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e
  obtain ⟨c, v, w⟩ := (eval_new τ).1 e
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 v
  by_cases z : f.first.take 64 = zero
  · exact .inr ((eval_ending τ).2 ⟨p, hp, g, hg, (eval_naught τ).2 ⟨x, hx, (head_point τ hx).symm.trans z⟩⟩)
  · refine .inl ((eval_ending τ).2 ⟨p, hp, g, hg, (eval_old τ).2 ⟨c, x, hx, fun ⟨S, ct, k, b, all⟩ => w ⟨z, S, ct, k, b, fun j hj o => ?_⟩⟩⟩)
    obtain ⟨pts, hg', hk⟩ := all j hj o
    exact ⟨pts, x, hg', hk, (mem_heads τ).2 ⟨mem_points hg' hk, head_point τ hx⟩⟩
theorem claims : Claims := ⟨masked, order⟩
end Rime.Mldsa87.MaskedForm.Recorded
