import Ogive.Proof.Pairs.MatchSmall
/-! # The verdict, and the join of the moves -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β : Type} {a : Rho × Mat} {s : Pair} {c : Cells slots Γ}
/-- No move brings a key back. -/
theorem lost_stays (x) (σ : All slots Γ) (h : Lost σ.1) : Leaves (fun r => Lost r.2.1) (reply true a s x σ) := by
  rcases σ with ⟨σ, t⟩
  rcases x with z | m
  · exact Post.onto (L := .prog) fun _ => h
  refine Post.prog.map ((?_ : (Post.prog.state _).T (answer true a s m σ) (fun r => Lost r.2)) t)
  have e {α} (i) (step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)) : (Post.prog.state _).T (σ.at i step) fun r => Lost r.2 := Post.onto fun _ => h
  cases m with
  | deal r => exact (Post.prog.state _).pure (by rw [if_pos h.1]; exact h)
  | toss i S J => simp only [answer]; split_ifs; exacts [Post.onto fun _ => h, (Post.prog.state _).pure h]
  | keep n r => exact Post.elim ((Post.prog.state _).pure h) fun _ _ => Post.onto fun _ => h
  | «open» =>
    exact Post.ite (fun _ => (Post.prog.state _).map ((Post.prog.state _).mono (e _ _) fun r m => by dsimp only; split_ifs <;> exact m))
      fun _ => (Post.prog.state _).pure h
  | list i r => exact Post.orElse h (Post.need fun _ o => nomatch h.2.symm.trans o)
  | flags => exact Post.elim ((Post.prog.state _).pure h) fun _ _ => e _ _
  | call => exact Post.elim ((Post.prog.state _).pure h) fun _ _ => e _ _
  | _ => simp only [answer]; exact e _ _
theorem val_leaves {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {P : α → Prop} {p : Prog Q R α} (m : Leaves P p) {F : α → σ → ℝ≥0∞}
    (z : ∀ b u, P b → F b u = 0) (u : σ) : val h F p u = 0 := by
  induction p generalizing u with
  | ret b => exact (val_ret ..).trans (z b u m)
  | draw q k ih => exact (val_draw ..).trans (le_antisymm ((avg_le_avg fun b _ => (ih b (m b) u).le).trans (avg_const ..).le) zero_le)
  | ask x k ih => exact (val_ask ..).trans (le_antisymm ((avg_le_avg fun r _ => (ih _ (m _) _).le).trans (avg_const ..).le) zero_le)
/-- The gain at the end of the left run. -/
def won (b : Bool) (l : Trace slots Γ × Written slots Γ) : ℝ≥0∞ := if b ∧ Sound l.1 then 1 else 0
variable (a s c)
def lastL (r : Forgery × All slots Γ) (l : Trace slots Γ × Written slots Γ) : ℝ≥0∞ := val (hostL a.2 s c) won (Prod.fst <$> verdict a s r.1 r.2.1 r.2.2) l
def lastR (o : Forgery) (u : Named.All slots Γ × Named.Deep slots Γ) : ℝ≥0∞ := fixed c (Named.verdict a s o u.2) true
def stepR (x : Ora slots Γ ⊕ Move slots Γ) (u : Named.All slots Γ × Named.Deep slots Γ) :=
  fixed c ((fun r => (r.1.1, r.1.2, r.2)) <$> (Named.reply a x u.1).serve (Named.host a.2 s) u.2)
theorem fixed_low (q : Named.Below slots Γ β) (κ) : fixed c (q.serve (Named.host a.2 s) κ) = lawWith (hostR a.2 s c) q κ := by
  induction q generalizing κ with
  | ret b => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b κ)
  | ask x k ih => exact (fixed_bind c (Named.host a.2 s x κ) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem won_zero (b l) (n : ¬ Sound l.1) : won (slots := slots) (Γ := Γ) b l = 0 := if_neg fun e => n e.2
theorem lastL_lost {o σ l} (h : Lost σ.1) : lastL a s c (o, σ) l = 0 := by
  rw [lastL, verdict, h.2]; exact (val_ret ..).trans (if_neg fun e => nomatch e.1)
theorem via_digest {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {G : (z : Z) → V z} {G' : (z : Z') → V' z} {f : Bytes → Prog Z V Out} {f' : Bytes → Prog Z' V' Out}
    (e : ∀ y, eval G (f y) = eval G' (f' y)) (pk msg sig) :
    eval G (digest f pk msg) = eval G' (digest f' pk msg) ∧ eval G (accepts f 55 pk msg sig) = eval G' (accepts f' 55 pk msg sig) := by
  simp only [accepts, verify, recompute, digest, eval_bind, eval_pure, e, and_self]
theorem last_le {o σ l φ κ} (h : Rel a.2 s c σ l φ κ) : lastL a s c (o, σ) l ≤ lastR a s c o (φ, κ) := by
  obtain ⟨σ, t⟩ := σ; obtain ⟨ℓ, T⟩ := l; obtain ⟨u, h⟩ := h
  rcases k : σ.key with _ | r
  · have : lastL a s c (o, σ, t) (ℓ, T) = 0 := by rw [lastL, verdict, k]; exact (val_ret ..).trans (if_neg fun e => nomatch e.1)
    exact this.trans_le zero_le
  have g := h.tabs.agrees (s := s) a.2
  have q : Hush (verdict a s o σ) := by
    rw [verdict, k]
    exact (Hush.run (noDraw_wins _ _ _ _)).bind fun _ => .ite ((Hush.run (noDraw_digest noDraw_fips _ _)).bind fun _ => (Hush.mark _).bind fun _ => .pure _) (.pure _)
  have q' : Quiet (Prod.fst <$> verdict a s o σ t) := (q t).bind fun _ => trivial
  refine (val_left a.2 s c q' won_zero ℓ T).trans ?_
  unfold won; split_ifs with w
  swap; · exact zero_le
  have n : NoDraw (Named.verdict a s o κ) := noDraw_elim trivial fun _ =>
    noDraw_bind (noDraw_accepts (fun _ => noDraw_cell _) ..) fun _ => noDraw_bind (noDraw_digest (fun _ => noDraw_cell _) ..) fun _ => trivial
  rw [lastR, fixed_eval c n]
  have kk : κ.1.key = some r := u.core.trans k
  obtain ⟨e₁, e₂⟩ := via_digest (G := c) (G' := shown c T) (f := fun y => cell (.base (.inl y))) (f' := fips)
    (fun y => (h.tabs.shown_eq c (z := .inl y) id).symm) (.of a (sumOf a s r)) o.1 o.2
  obtain ⟨w₁, w₂⟩ := w
  erw [eval_map] at w₁; erw [asked_map] at w₂
  simp only [verdict, k, Option.elim_some, eval_codeBind, asked_codeBind, eval_run _ g.pub, eval_codeIte, asked_codeIte, eval_wins] at w₁ w₂
  split_ifs at w₁ w₂ with y
  · have f := (w₂.suffix (ℓ := .mark (.fresh _) :: _) (by simp only [asked_codePure, asked_mark, List.nil_append, List.append_assoc]; exact List.suffix_rfl)).1
    have : eval c (Named.verdict a s o κ) = true := by
      rw [Named.verdict, kk]
      refine (eval_bind c _ _).trans ((eval_bind c _ _).trans (decide_eq_true ⟨e₂.mpr (of_decide_eq_true y).1, fun m => ?_, (u.keyed r k).2.2, h.nodup⟩))
      obtain ⟨pid, j, w, e, b, m⟩ := h.placed _ m
      exact f pid j w e b (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (e₁ ▸ m :))))
    rw [this]; simp
  · cases w₁
theorem run_le (all : Holds fun _ => True) (B : Foe slots Γ) : ∀ σ l φ κ, Lost σ.1 ∨ Rel a.2 s c σ l φ κ →
    val (hostL a.2 s c) (lastL a s c) (B.serve (reply true a s) σ) l ≤ val (stepR a s c) (lastR a s c) B (φ, κ) := by
  have zero (B : Foe slots Γ) : ∀ σ l, Lost σ.1 → val (hostL a.2 s c) (lastL a s c) (B.serve (reply true a s) σ) l = 0 := by
    induction B with
    | ret o => exact fun σ l h => (val_ret ..).trans (lastL_lost a s c h)
    | draw q k ih => exact fun σ l h => (val_draw ..).trans (le_antisymm ((avg_le_avg fun b _ => (ih b σ l h).le).trans (avg_const ..).le) zero_le)
    | ask x k ih => exact fun σ l h => (val_seq _ (reply true a s x σ) _ _ l).trans (val_leaves _ (lost_stays x σ h) (fun r l m => ih _ _ l m) l)
  intro σ l φ κ h
  rcases h with h | h
  · exact (zero B σ l h).trans_le zero_le
  induction B generalizing σ l φ κ with
  | ret o => exact (val_ret ..).trans_le ((last_le a s c h).trans (Eq.ge (val_ret ..)))
  | draw q k ih => exact (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b σ l φ κ h).trans (val_draw ..).ge)
  | ask x k ih =>
    refine (val_seq _ (reply true a s x σ) _ _ l).trans_le ?_
    rw [val_ask, stepR, fixed_map, avg_map, fixed_low]
    refine all slots Γ a s c x σ l φ κ trivial h _ (fun r κ => val (stepR a s c) (lastR a s c) (k r.1) (r.2, κ))
      (fun r l n => val_zero a.2 s c (fun _ _ => val_zero a.2 s c won_zero _ _) _ l n) fun r l r' κ _ ⟨e, m⟩ => ?_
    rw [← e]
    exact m.elim (fun m => (zero _ _ l m).trans_le zero_le) (ih _ _ _ _ _)
theorem rel_start : Rel a.2 s c (.start, .start) ([], fun _ => none) (⟨.start, 0, fun _ => none⟩, .start) (⟨none, [], []⟩, []) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, fun _ => ⟨nofun, rfl, fun _ _ => rfl⟩, fun _ => ⟨nofun, nofun⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, ⟨nofun, fun _ _ => rfl, fun _ _ => rfl⟩, nofun, rfl, nofun, nofun, nofun, .nil, nofun⟩⟩
theorem lazy_of_fixed {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p q : Prog Z V Bool} (h : ∀ g, fixed g p true ≤ fixed g q true) :
    lazy ν p (fun _ => none) true ≤ lazy ν q (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p q (pure false) 1 0 fun g => by simpa only [one_mul, add_zero] using (h g).trans le_self_add
theorem match_of (small : HoldsSmall) (commit : HoldsCommit) (opens : HoldsOpen) (list : HoldsList) (flags : HoldsFlags) (calls : HoldsCall) : Match := by
  have all : Holds fun _ => True := fun slots Γ a s c x σ l φ κ _ h => by
    rcases x with z | m
    · exact small _ _ _ _ _ _ _ _ _ _ trivial h
    cases m with
    | commit i => by_cases b : InB i; exacts [commit _ _ _ _ _ _ _ _ _ _ b h, small _ _ _ _ _ _ _ _ _ _ b h]
    | «open» i => by_cases b : InB i; exacts [opens _ _ _ _ _ _ _ _ _ _ b h, small _ _ _ _ _ _ _ _ _ _ b h]
    | list => exact list _ _ _ _ _ _ _ _ _ _ trivial h
    | flags i => by_cases b : InB i; exacts [flags _ _ _ _ _ _ _ _ _ _ b h, small _ _ _ _ _ _ _ _ _ _ b h]
    | call i => by_cases b : InB i; exacts [calls _ _ _ _ _ _ _ _ _ _ b h, small _ _ _ _ _ _ _ _ _ _ b h]
    | _ => exact small _ _ _ _ _ _ _ _ _ _ trivial h
  intro slots Γ a s B
  rw [cells, Hop.box, chance_logged, Named.game, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_of_fixed _ fun c => ?_
  simp only [play, pure_bind]
  refine (fixed_run c _ (fun (b : Bool) (u : Trace slots Γ × _) => pure (decide (b = true ∧ Sound u.1) && @decide True (propDecidable True))) _ _).trans_le
    (le_trans ?_ (fixed_run c _ (fun o (u : Named.All slots Γ × _) => Named.verdict a s o u.2) _ _).ge)
  refine le_trans (le_of_eq ?_) (run_le a s c all B _ _ _ _ (.inr (rel_start a s c)))
  refine Eq.trans ?_ (val_seq (hostL a.2 s c) (B.serve (reply true a s) (.start, .start))
    (fun r : Forgery × All slots Γ => Prod.fst <$> verdict a s r.1 r.2.1 r.2.2) won ([], fun _ => none))
  refine congrArg (fun F => val (hostL a.2 s c) F (whole true a s B) ([], fun _ => none)) (funext fun b => funext fun l => ?_)
  unfold won; split_ifs with w <;> simp [w, fixed_pure]
end Ogive.Pairs.Sym.Fit
