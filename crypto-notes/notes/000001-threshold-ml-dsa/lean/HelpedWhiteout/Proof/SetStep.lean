import HelpedWhiteout.Proof.SetLayer
import HelpedWhiteout.Proof.LogInv
/-! # Each step of the layer on the box has the distribution of the step that finds the challenge ahead -/
noncomputable section
namespace HelpedWhiteout.Sessions.Points
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {α β : Type}

abbrev Both (G : Setting) := Two (Pt.Ans (G := G)) fun _ : Bytes => Out
abbrev Table (G : Setting) := (z : Pt G) → z.Ans
abbrev Written := Bytes → Option Out
/-- The table with the written values in place of those of `H`. -/
def laid (H : Table G) (T : Written) : Table G
  | .inl (.inl y) => (T y).getD (H (.inl (.inl y)))
  | .inl (.inr x) => H (.inl (.inr x))
  | .inr x => H (.inr x)
/-- Where a point lies among the oracles of the layer and of the box. -/
def place : Pt G → Pt G ⊕ Bytes | .inl (.inl y) => .inr y | .inl (.inr x) => .inl (.inl (.inr x)) | .inr x => .inl (.inr x)
def value : (z : Pt G) → Both G (place z) → z.Ans | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
def pull (g : (z : Pt G ⊕ Bytes) → Both G z) : Table G := fun z => value z (g (place z))
/-- The host of the box. -/
def host (new : Bool) (m : ℕ) (ε : ℝ) : (x : Box) → ℕ × Written → Prog Bytes (fun _ => Out) (Redraw.Call.Reply Out x × ℕ × Written)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Out)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq (new m ε) : Redraw.game Out new m ε =
    .on (fun _ => unif Out) (pure ((), 0, fun _ => none)) (host new m ε) fun b _ => pure b := by
  unfold Redraw.game Hop.box
  congr 1 <;> funext b s
  · cases b <;> rfl
  · simp
variable (g : (z : Pt G ⊕ Bytes) → Both G z) (new : Bool) (m : ℕ)
/-- The distribution of the layer's code on the box, at a fixed table. -/
def run (p : Lay G α) (t : ℕ × Written) : PMF (α × ℕ × Written) := fixed g (p.serve (under Pt.Ans (host new m (1 / 2 ^ 487))) t)
theorem run_bind (p : Lay G α) (f : α → Lay G β) (t) : run g new m (p >>= f) t = (run g new m p t).bind fun r => run g new m (f r.1) r.2 := by
  rw [run, serve_seq, fixed_bind]; rfl
theorem run_map (f : α → β) (p : Lay G α) (t) : run g new m (f <$> p) t = (run g new m p t).map fun r => (f r.1, r.2) := by
  rw [run, serve_map, fixed_map]; rfl
theorem run_pure (a : α) (t) : run g new m (pure a) t = .pure (a, t) := rfl
theorem run_sample (p : PMF α) (t) : run g new m (sample p) t = p.map (·, t) := rfl
theorem run_point (z : Pt G) (t) : run g new m (route z) t = .pure (laid (pull g) t.2 z, t) := by
  rcases z with (y | x) | x
  · show fixed g (second ((·, t) <$> (t.2 y).elim (call y) pure) >>= _) = .pure ((t.2 y).getD _, t)
    cases t.2 y <;> rfl
  all_goals rfl
def hash (y : Bytes) : Out := g (.inr y)
theorem run_ask (y : Bytes) (t) : run g new m (ask y) t = .pure ((t.2 y).getD (hash g y), t) := run_point g new m (.inl (.inl y)) t
theorem run_route (p : On G α) (t) : run g new m (p.via route) t = (fixed (laid (pull g) t.2) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (run_bind g new m (route z) _ t).trans (by rw [run_point, PMF.pure_bind]; exact ih _)
theorem run_set (p : PMF (List Bytes × Pair)) (t : ℕ × Written) (h : t.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 487)) :
    run g new m (call (R := Low G) (Sum.inl (.set p))) t = p.bind fun z => (unif (Fin z.1.length → Out)).bind fun y =>
      .pure (some z, t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2) := by
  rw [run, serve_call]
  show fixed g (second (if _ then _ else _)) = _
  rw [if_pos h]; rfl

/-! ## The tie between the two codes -/
/-- What the box has written. -/
def wrote (new : Bool) (K : Held G) : Written := if new then K.1.set else fun _ => none
/-- No point of 48 bytes is set. -/
def Long (K : Held G) : Prop := ∀ y, y.length = 48 → K.1.set y = none
def Tie (t : ℕ × Written) (p : Lay G α) (p' : On G α) (φ : α → ℕ × Written) : Prop :=
  run g new m p t = (fixed (pull g) p').map fun r => (r, φ r)
variable {g new m} {t : ℕ × Written}
theorem Tie.pure {a : α} {φ} (h : φ a = t) : Tie g new m t (pure a) (pure a) φ := by
  rw [Tie, run_pure, fixed_pure, PMF.pure_map, h]
theorem Tie.map {p : Lay G α} {p'} (f : α → β) {φ} (h : Tie g new m t p p' fun r => φ (f r)) : Tie g new m t (f <$> p) (f <$> p') φ := by
  rw [Tie, run_map, h, fixed_map, PMF.map_comp, PMF.map_comp]; rfl
theorem leaves_fixed {P : α → Prop} {p : On G α} (l : Leaves P p) (H : Table G) : ∀ r ∈ (fixed H p).support, P r := by
  induction p with
  | ret a => exact fun r h => ((PMF.mem_support_pure_iff ..).1 h) ▸ l
  | draw q k ih => exact fun r h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff ..).1 h; ih b (l b) r h
  | ask z k ih => exact ih _ (l _)
theorem Tie.route {p p' : On G α} {φ} (e : fixed (laid (pull g) t.2) p = fixed (pull g) p') (l : Leaves (φ · = t) p') :
    Tie g new m t (p.via route) p' φ := by
  rw [Tie, run_route, e]
  exact ext_mean fun F => by
    rw [mean_map, mean_map]; exact mean_congr _ fun r h => by rw [leaves_fixed l _ r h]

/-! ## Reads -/
variable (H : Table G) (K : Held G)
theorem eval_h (y : Bytes) : eval (laid H (wrote new K)) (onH y) = eval H (aheadH new y K.1) := by
  show (wrote new K y).getD _ = _
  unfold wrote aheadH
  cases new
  · rfl
  · simp only [if_true]; cases K.1.set y <;> rfl
theorem noDraw_h (y : Bytes) : NoDraw (aheadH new y K.1) := by
  unfold aheadH
  split_ifs
  · cases K.1.set y
    exacts [noDraw_call _, trivial]
  · exact noDraw_call _
theorem noDraw_com (cells) (x : Label G) (sd) : NoDraw (onCom cells x sd) := by
  unfold onCom
  cases cells (x, sd)
  exacts [fun _ _ => trivial, trivial]
theorem eval_com (T cells) (x : Label G) (sd) : eval (laid H T) (onCom cells x sd) = eval H (onCom cells x sd) := by
  unfold onCom
  cases cells (x, sd) <;> rfl
theorem noDraw_pads (K : Kept G) (β rq) : NoDraw (pads K β rq) :=
  noDraw_row _ fun _ => by split_ifs; exacts [noDraw_call _, trivial]
theorem eval_pads (T) (K : Kept G) (β rq) : eval (laid H T) (pads K β rq) = eval H (pads K β rq) := by
  simp only [pads, eval_row]; funext j; split_ifs <;> rfl
theorem fixed_verified (pk) (f : Output w) :
    fixed (laid H (wrote new K)) (verified onH pk f) = fixed H (verified (aheadH new · K.1) pk f) := by
  rw [fixed_eval _ (noDraw_verified (fun _ => noDraw_call _) ..), fixed_eval _ (noDraw_verified (noDraw_h K) ..), eval_verified, eval_verified]
  simp only [eval_h]
variable (i₀ : Given G) (s : Pair)
theorem fixed_answer (i β rq sd) : fixed (laid H (wrote new K)) (((ahead false i₀ s).answer i β rq sd).run K) =
    fixed H (((ahead new i₀ s).answer i β rq sd).run K) := by
  refine (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm)
  rw [fixed_eval _ (noDraw_challenged _ (noDraw_h K) (noDraw_com _) ..), fixed_eval _ (noDraw_challenged _ (noDraw_h K) (noDraw_com _) ..),
    eval_challenged, eval_challenged, PMF.pure_bind, PMF.pure_bind]
  simp only [eval_com, ← eval_h H K]
  change fixed _ (match challengeAt _ (fun y => eval _ (onH y)) _ _ _ _ with | some (ct, c) => _ | _ => _) = _
  generalize challengeAt _ _ _ _ _ _ = o
  rcases o with _ | ⟨ct, c⟩
  · rfl
  dsimp only; split_ifs <;> rfl
theorem leaves_answer (i β rq sd) : Leaves (fun r => r.2.1.set = K.1.set) (((ahead new i₀ s).answer i β rq sd).run K) := by
  refine leaves_bind (leaves_true _) ?_
  rintro (_ | ⟨ct, c⟩) -
  · rfl
  dsimp only; split_ifs
  exacts [rfl, fun _ => rfl, rfl]

/-! ## The last binding -/
variable {K}
theorem tie_last (hb : 7 ≤ G.b) (good : Good G i₀.a.2) (long : Long K) {k : ℕ} (room : k < m) {L i β rq} (h : Last L i β rq) (hi : i ∈ β.S)
    (sent) : Tie g new m (k, wrote new K) (boxed i₀ s i β rq sent K) (((ahead new i₀ s).bind L i β rq sent).run K)
      fun r => (k + 1, wrote new r.2) := by
  have fits (pad) : k < m ∧ ∀ x, (((Setting.gauss G).map fun y => ([spot i₀.a.2 β.S rq pad i sent.2 y], y)).map fun z => x ∈ z.1) True ≤
      .ofReal (1 / 2 ^ 487) := ⟨room, fun x => by
    rw [← mean_ind_true, mean_map, mean_map]
    simpa only [List.mem_singleton] using spot_mass hb good hi rq pad sent.2 x⟩
  rw [Tie, bind_last new i₀ s h]
  refine ext_mean fun F => ?_
  simp only [boxed, run_bind, run_sample, run_route, fixed_bind, fixed_eval _ (noDraw_pads ..), eval_pads, mean_bind, mean_map, mean_pure,
    run_set g new m _ (k, wrote new K) (fits _), show ∀ (α : Type) (p : PMF α), fixed (pull g) (sample p) = p from fun _ => PMF.bind_pure,
    Option.elim, run_ask, run_pure, fixed_pure]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun y => ?_))
  have len := spot_long i₀.a.2 β.S rq (eval (pull g) (pads K.1 β rq)) i sent.2 y
  generalize spot i₀.a.2 β.S rq (eval (pull g) (pads K.1 β rq)) i sent.2 y = pt at len ⊢
  have read (y) : fixed (pull g) (onH y) = .pure (hash g y) := rfl
  cases new
  · simp only [wrote, Bool.false_eq_true, if_false, mean_const, Option.getD_none, read, mean_pure]
  · have one (a : Fin 1 → Out) : Redraw.write K.1.set [pt] a = update K.1.set pt (some (a 0)) := by
      unfold Redraw.write Redraw.write; congr; exact Subsingleton.elim ..
    simp only [wrote, if_true, read, mean_pure, show fixed (pull g) (sample (unif Out)) = unif Out from PMF.bind_pure _]
    rw [← mean_unif_congr (Equiv.funUnique (Fin 1) Out)]
    refine congrArg _ (funext fun a => ?_)
    have ne : take 48 (a 0) ≠ pt := fun e => by have := length_take48 (a 0); rw [e] at this; omega
    rw [one, update_self, Option.getD_some, update_of_ne ne, long _ (length_take48 _), Option.getD_none, Equiv.funUnique_apply]
    rfl
theorem long_after (long : Long K) {i rq sent sd y pt out o} (h : 768 ≤ pt.length) : Long (after i₀ s i rq sent K sd y pt out o) :=
  fun x e => (update_of_ne (fun c => by rw [c] at e; omega) ..).trans (long x e)

/-! ## A whole step -/
theorem tie_step (hb : 7 ≤ G.b) (good : Good G i₀.a.2) (long : Long K) {L : Log G} (inv : L.Inv) (x : Call G) {k : ℕ}
    (room : k + (!x.isAsk).toNat ≤ m) : ∃ k' ≤ k + (!x.isAsk).toNat,
    Tie g new m (k, wrote new K) (step (code i₀ s) x (L, K)) (step (ahead new i₀ s) x (L, K)) (fun r => (k', wrote new r.2.2)) ∧
    Leaves (fun r => Long r.2.2) (step (ahead new i₀ s) x (L, K)) := by
  have same {K' : Held G} (e : K'.1.set = K.1.set) : (k, wrote new K') = (k, wrote new K) := by rw [wrote, e, wrote]
  have still {γ : Type} {p : On G (γ × Held G)} (l : Leaves (fun r => r.2.1.set = K.1.set) p) :
      Leaves (fun r => (k, wrote new r.2) = (k, wrote new K)) p ∧ Leaves (fun r => Long r.2) p := by
    rw [← bind_pure p]
    exact ⟨leaves_bind l fun _ e => same e, leaves_bind l fun _ e y c => (congrFun e y).trans (long y c)⟩
  have up {γ δ : Type} {p : On G (γ × Held G)} {f : γ × Held G → δ × Log G × Held G} (e : ∀ r, (f r).2.2 = r.2)
      (l : Leaves (fun r => Long r.2) p) : Leaves (fun r => Long r.2.2) (f <$> p) := leaves_bind l fun r c => show Long (f r).2.2 from (e r).symm ▸ c
  have idle {γ : Type} (a : γ) (n : ℕ) : ∃ k' ≤ k + n, Tie g new m (k, wrote new K) (pure (a, L, K)) (pure (a, L, K))
      (fun r => (k', wrote new r.2.2)) ∧ Leaves (fun r => Long r.2.2) (pure (a, L, K) : On G _) := ⟨k, Nat.le_add_right .., .pure rfl, long⟩
  cases x with
  | h y =>
    refine ⟨k, le_rfl, .map _ (.route ?_ (leaves_true _ |> fun l => by simpa using l)), leaves_map _ fun _ => long⟩
    exact (fixed_eval _ (noDraw_call _)).trans ((congrArg _ (eval_h ..)).trans (fixed_eval _ (noDraw_h K y)).symm)
  | com x sd =>
    refine ⟨k, le_rfl, .map _ (.route ?_ (leaves_true _ |> fun l => by simpa using l)), leaves_map _ fun _ => long⟩
    exact (fixed_eval _ (noDraw_com ..)).trans ((congrArg _ (eval_com ..)).trans (fixed_eval _ (noDraw_com ..)).symm)
  | lend j β n =>
    simp only [step]; split_ifs
    swap; · exact idle ..
    obtain ⟨a, b⟩ := still (p := ((ahead new i₀ s).lend j β n).run K) fun _ _ => rfl
    exact ⟨k, Nat.le_add_right .., .map _ (.route rfl a), up (fun _ => rfl) b⟩
  | commit i β n =>
    simp only [step]; split_ifs
    swap; · exact idle ..
    obtain ⟨a, b⟩ := still (p := ((ahead new i₀ s).commit (β.rid, n, i)).run K) fun _ => rfl
    exact ⟨k, Nat.le_add_right .., .map _ (.route rfl a), up (fun _ => rfl) b⟩
  | bind i β rq =>
    simp only [step]
    rcases e₀ : L.token (rq.rid, rq.k, i) with _ | u
    · exact idle ..
    simp only [Option.elim]; split_ifs with c
    swap; · exact idle ..
    by_cases h : Last L i β rq
    · obtain ⟨b₀, c1, c2, c3, -⟩ := inv.token _ u e₀
      obtain rfl : b₀ = β := c.1.2.2.2 b₀ c1 (c2.trans c.2.1.symm)
      refine ⟨k + 1, le_rfl, .map _ ?_, up (fun _ => rfl) ?_⟩
      · rw [show ((code i₀ s).bind L i b₀ rq u.sent).run K = _ from if_pos h]
        exact tie_last i₀ s hb good long room h (mem_sdiff.1 c3).1 u.sent
      · rw [bind_last new i₀ s h]
        refine leaves_bind (leaves_true _) fun sd _ => leaves_bind (leaves_true _) fun pad _ => leaves_bind (leaves_true _) fun y _ => ?_
        exact leaves_bind (leaves_true _) fun out _ => leaves_bind (leaves_true _) fun o _ => long_after i₀ s long (spot_long ..)
    · obtain ⟨f, f1, f2⟩ := bind_early i₀ s h u.sent K
      obtain ⟨a, b⟩ := still (p := ((ahead new i₀ s).bind L i β rq u.sent).run K) (by rw [f2]; exact f1)
      refine ⟨k, Nat.le_add_right .., .map _ ?_, up (fun _ => rfl) b⟩
      rw [show ((code i₀ s).bind L i β rq u.sent).run K = _ from if_neg h]
      exact .route (by rw [f2, f2]; rfl) a
  | answer i β n sd =>
    simp only [step]
    rcases L.token (β.rid, n, i) with _ | ⟨sent, _ | rq, spent⟩
    iterate 2 exact idle ..
    simp only [Option.elim]; split_ifs
    swap; · exact idle ..
    obtain ⟨a, b⟩ := still (leaves_answer (new := new) K i₀ s i β rq sd)
    exact ⟨k, Nat.le_add_right .., .map _ (.route (fixed_answer ..) a), up (fun _ => rfl) b⟩
end HelpedWhiteout.Sessions.Points
