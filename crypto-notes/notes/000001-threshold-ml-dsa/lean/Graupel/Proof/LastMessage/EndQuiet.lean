import Graupel.Proof.LastMessage.EndUnseen
open Common.Hop Graupel.Proof.Sign
/-! # Graupel: a quiet caller wins at an unwritten point with a fixed share of its chance -/
noncomputable section
namespace Graupel.LastMessage.End
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add muOf highOf length_muOf)
open Common (length_take64 length_take48)
open scoped ENNReal
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable (C : Caps) {E : Engine} (G : (z : Proof.Sign.Inner) → z.Ans) (k : Proof.Sign.Plain)

/-! ## Inputs that no attempt wrote -/
/-- The true hash. -/
def truth (y : Bytes) : Out := G (.inl (.h y))
section
variable {s : Tries E.Block × Cover} (h : Solving E s) (pk : PK)
theorem free {T : Cover} {y} (e : T y = none) : seen G T y = truth G y := by rw [seen, e]; rfl
include h
theorem off {y : Bytes} (l : y.length ≠ 832) : seen G s.2 y = truth G y := free G (by_contra fun c => by
  obtain ⟨m, -, a, w, rfl⟩ := h _ c
  exact l (by rw [List.length_append, a, Key.length_w1Encode]))
theorem off_key : seen G s.2 pk.encode = truth G pk.encode := off G h (by rw [Key.length_encode]; decide)
theorem apart {mu y : Bytes} (l : mu.length = 64) (n : mu ∉ s.1.mus) : seen G s.2 (mu ++ y) = truth G (mu ++ y) :=
  free G (by_contra fun c => n (by
    obtain ⟨m, u, a, w, e⟩ := h _ c
    exact (List.append_inj e (l.trans a.symm)).1 ▸ u))
theorem mu_free (n : take 64 (truth G pk.encode) ∉ s.1.mus) (m) : muOf (seen G s.2) pk m = muOf (truth G) pk m := by
  unfold muOf
  rw [off_key G h]
  exact congrArg _ (apart G h (length_take64 _) n)
/-- A valid signature whose point was not written is valid under the true hash. -/
theorem valid_true {f} (w : Valid (seen G s.2) pk f) (n : take 64 (seen G s.2 pk.encode) ∉ s.1.mus)
    (e : s.2 (point (seen G s.2) pk f) = none) : Valid (truth G) pk f := by
  obtain ⟨a, b⟩ := w
  have short : seen G s.2 f.2.ct = truth G f.2.ct := off G h (by rw [b, length_take48]; decide)
  rw [off_key G h] at n
  unfold point at e
  rw [free G e, mu_free G h pk n,
    show highOf (seen G s.2) pk f.2 = highOf (truth G) pk f.2 by unfold highOf; rw [short]] at b
  exact ⟨a, b⟩
end
theorem solving_put {t t' : Tries E.Block} {T T' : Cover} (h : Solving E (t, T)) {x : Open} {A mu w} (l : mu.length = 64)
    (m : t'.mus = mu :: t.mus) (e : ∀ z, T' z ≠ none → T z ≠ none ∨ ∃ j, x.cells A mu w j = z) : Solving E (t', T') := fun z hz => by
  show ∃ mu ∈ t'.mus, _
  rw [m]
  rcases e z hz with c | ⟨j, rfl⟩
  · obtain ⟨n, a, b⟩ := h z c; exact ⟨n, List.mem_cons_of_mem _ a, b⟩
  · exact ⟨mu, List.mem_cons_self, l, _, rfl⟩

/-! ## The invariant -/
structure Kept (s : Full E) : Prop where
  cells : Solving E (s.1.1, vis s.1.2)
  owned : ∀ z, s.2.1 z = none → s.1.2.1 z = none
  named : ∀ z τ, s.2.1 z = some τ → ∃ m mu w, (τ, m) ∈ s.2.2.opened ∧ z = mu ++ w1Encode w ∧ mu.length = 64 ∧
    (take 64 (truth G k.pk.encode) ∉ s.1.1.mus → mu = muOf (truth G) k.pk m)
theorem opened_note {e} {s : Record} (x : Call Proof.Sign.Inner (Fin 8)) (h : e ∈ s.opened) : e ∈ (s.note x).opened := by
  rcases x with _ | _ | _ | _
  exacts [h, h, List.mem_append_right _ h, h]
variable (E)
theorem kept_step (x s) (h : Kept G k s) : ∀ r ∈ (watched C E G k x s).support, Kept G k r.2 ∧ s.1.1.mus ⊆ r.2.1.1.mus := by
  intro r hr
  obtain ⟨n, -, ⟨a, b, c⟩ | ⟨y, m, w, o, d, b, rfl, e, -, a, c, c'⟩⟩ := watched_moves C E G k x s r hr
  · refine ⟨⟨fun z u => ?_, b ▸ c ▸ h.owned, fun z τ u => ?_⟩, a ▸ List.Subset.refl _⟩
    · show ∃ mu ∈ r.2.1.1.mus, _
      rw [a]; exact h.cells z (b ▸ u)
    · obtain ⟨m, mu, w, p, q⟩ := h.named z τ (c ▸ u)
      exact ⟨m, mu, w, n ▸ opened_note x p, a ▸ q⟩
  · refine ⟨⟨solving_put h.cells (length_muOf ..) a fun z u => Proof.Sign.put_ne (by rwa [c, vis_moved] at u), fun z u => ?_, fun z τ u => ?_⟩,
      a ▸ List.subset_cons_self ..⟩ <;> rw [c'] at u <;> unfold Owners.put at u <;> split_ifs at u with v
    · rw [c]; exact moved_off v (h.owned z u)
    · obtain ⟨j, rfl⟩ := v
      cases u
      refine ⟨m, _, _, n ▸ List.mem_append_left _ (by simp only [e, Option.toList, List.map, List.mem_singleton]), rfl,
        length_muOf .., fun v => mu_free G h.cells _ (fun v' => v (a ▸ List.mem_cons_of_mem _ v')) m⟩
    · obtain ⟨m, mu, w, p, q, l, f⟩ := h.named z τ u
      exact ⟨m, mu, w, n ▸ opened_note _ p, q, l, fun v => f fun v' => v (a ▸ List.mem_cons_of_mem _ v')⟩
def anywhere := event E G k fun _ _ => True
def unwrittenAt := event E G k fun s z => s.1.2.1 z = none
theorem last_split (o s) (h : Kept G k s) (q : take 64 (truth G k.pk.encode) ∈ s.1.1.mus ∨ Spared (truth G) k.pk o s.2.2) :
    anywhere E G k o s ≤ ∑' τ, hit E G k τ true o s + unwrittenAt E G k o s := by
  rw [anywhere, event]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨f, rfl, valid, n, -⟩ := w
  by_cases e : s.1.2.1 (point (seen G (vis s.1.2)) k.pk f) = none
  · exact le_add_left (if_pos ⟨f, rfl, valid, n, e⟩).ge
  obtain ⟨τ, own⟩ := Option.ne_none_iff_exists'.1 (mt (h.owned _) e)
  refine le_add_right (le_trans ?_ (ENNReal.le_tsum τ))
  refine (if_pos ⟨f, rfl, valid, n, own, fun l => ?_, Option.isSome_iff_ne_none.2 e⟩).ge
  have n' := (off_key G h.cells k.pk ▸ n :)
  obtain ⟨m, mu, w, p, u, len, v⟩ := h.named _ τ own
  refine (q.resolve_left n') f rfl _ p l ?_
  rw [← v n', ← mu_free G h.cells _ n']
  exact (List.append_inj u ((length_muOf ..).trans len.symm)).1
theorem exact_reply (x s) (h : Kept G k s) (n : take 64 (truth G k.pk.encode) ∉ s.1.1.mus) :
    ∀ r ∈ (watched C E G k x s).support, exactInner (truth G) k.pk x r.1 := by
  intro r hr
  rcases x with ((y | _) | _) | _ | _ <;> try trivial
  rw [watched, answers, serve_ora, show (twin C E true k).ora s.1.2 (.inl (.h y)) = Proof.Sign.read call (vis s.1.2) y from rfl,
    ((yields_vis G _ y).map _).fixed, PMF.pure_map] at hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  rintro (rfl | ⟨m, rfl⟩)
  exacts [off_key G h.cells _, apart G h.cells (length_take64 _) n]
theorem quiet_le (p : Prog (Call Proof.Sign.Inner (Fin 8)) InReply Output) : ∀ s, Kept G k s → take 64 (truth G k.pk.encode) ∈ s.1.1.mus ∨
      Keeps (exactInner (truth G) k.pk) Record.note (Spared (truth G) k.pk) p s.2.2 →
    val (watched C E G k) (anywhere E G k) p s ≤
      val (watched C E G k) (fun o s => ∑' τ, hit E G k τ true o s + unwrittenAt E G k o s) p s := by
  induction p with
  | ret o => intro s h q; rw [val_ret, val_ret]; exact last_split E G k o s h q
  | draw p f ih => intro s h q; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s h (q.imp_right fun q => q b)
  | ask x f ih =>
    intro s h q
    rw [val_ask, val_ask]
    refine avg_le_avg fun r hr => ih r.1 r.2 (kept_step C E G k x s h r hr).1 ?_
    by_cases n : take 64 (truth G k.pk.encode) ∈ s.1.1.mus
    · exact .inl ((kept_step C E G k x s h r hr).2 n)
    · exact .inr ((watched_moves C E G k x s r hr).1 ▸ q.resolve_left n r.1 (exact_reply C E G k x s h n r hr))
theorem hits_le (o s) : ∑' τ, hit E G k τ false o s ≤ unwrittenAt E G k o s := by
  by_cases w : ∃ τ, hit E G k τ false o s ≠ 0
  swap; · simp only [not_not.1 fun n => w ⟨_, n⟩, tsum_zero, zero_le]
  obtain ⟨τ, w⟩ := w
  obtain ⟨f, rfl, valid, n, own, l, e⟩ : Won _ _ _ _ o := by_contra fun c => w (if_neg c)
  have one (τ') (ne : τ' ≠ τ) : hit E G k τ' false (some f) s = 0 :=
    if_neg fun ⟨_, e', u⟩ => by cases e'; exact ne (Option.some.inj (u.2.2.1.symm.trans own))
  rw [tsum_eq_single τ one]
  rw [unwrittenAt, event, if_pos ⟨f, rfl, valid, n, Option.not_isSome_iff_eq_none.1 (by simp [e])⟩, hit, event]
  split_ifs; exacts [le_rfl, zero_le]
theorem avg_tsum {α ι : Type} (p : PMF α) (F : ι → α → ℝ≥0∞) : avg p (fun a => ∑' i, F i a) = ∑' i, avg p (F i) := by
  simp only [avg, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
def outset : Full E := ((.start, fun _ => none, fun _ => none), fun _ => none, ⟨[], []⟩)
theorem watched_le (smooth : Smooth k.pk.A) (p : Prog (Call Proof.Sign.Inner (Fin 8)) InReply Output)
    (q : Keeps (exactInner (truth G) k.pk) Record.note (Spared (truth G) k.pk) p ⟨[], []⟩) :
    val (watched C E G k) (anywhere E G k) p (outset E) ≤
      .ofReal unseen * val (watched C E G k) (unwrittenAt E G k) p (outset E) := by
  have a := most_pos; have a' := most_lt; have ph := phi_nonneg
  refine (quiet_le C E G k p _ ⟨fun _ h => (h rfl).elim, fun _ _ => rfl, fun _ _ e => by cases e⟩ (.inr q)).trans ?_
  rw [unseen, ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (by linarith)), ENNReal.ofReal_one, add_mul, one_mul,
    add_comm, val, avg_add, avg_tsum]
  refine add_le_add ((ENNReal.tsum_le_tsum fun τ => hit_le C E G k τ smooth p _ fun _ e => by cases e).trans ?_) le_rfl
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right ((avg_tsum ..).symm.trans_le (avg_le_avg fun r _ => hits_le E G k _ _)) _
end Graupel.LastMessage.End
