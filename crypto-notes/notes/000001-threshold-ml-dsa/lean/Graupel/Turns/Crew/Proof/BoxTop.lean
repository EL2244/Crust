import Common.OracleGames.Proof.HideTop
import Common.Tools.Calls
import Graupel.Turns.Crew.Proof.BoxSwap
/-! # The box as a host of the game Hide, and its bound -/
noncomputable section
namespace Graupel.Turns.Crew.Sealed
open Classical Function Common Common.Hop
open scoped ENNReal
variable {S : Setting} {α : Type} {μ : ℝ}

abbrev Told (S : Setting) : Option (Call S) → Type | none => S.Ω | some c => c.Reply S
abbrev Point (S : Setting) := S.K × S.X ⊕ S.K × S.X
abbrev Point.Ans : Point S → Type := Two (fun _ => S.Y) fun _ => Bool
abbrev Player (S : Setting) := Hide.Player (Told S) (Point.Ans (S := S))
def tested (ω : S.Ω) (k : S.K) (x : S.X) : Code S Bool := (fun k' => decide (k' = some k)) <$> look S ω x
def reads (guard b : Bool) (ω : S.Ω) (s : List S.C) : (p : Point S) → Code S p.Ans
  | .inl (k, x) => if b ∨ Shown S ω s x then look S ω x >>= fun k' => rd (if k' = some k then none else some k) x else rd (some k) x
  | .inr (k, x) => if (¬ b ∨ guard) ∧ ¬ Shown S ω s x then pure false else tested ω k x
def hits (ω : S.Ω) (s : List S.C) : Point S → Code S Bool
  | .inl (k, x) | .inr (k, x) => if Shown S ω s x then pure false else tested ω k x
variable (S) in
def keeper (guard : Bool) : Hide.Host (Told S) (Point.Ans (S := S)) (Cell.Ans S) where
  σ := S.Ω × List S.C
  ν := Cell.dist S
  start := (·, []) <$> S.start.via fun z => call (R := Cell.Ans S) (Cell.other z)
  send
    | none, s => pure (s.1, s)
    | some c, s => (fun y => (y.1, s.1, y.2)) <$> host S true true s.1 c s.2
  read b s := reads guard b s.1 s.2
  hit s := hits s.1 s.2
theorem noDraw_tested (ω : S.Ω) (k x) : NoDraw (tested ω k x) := noDraw_bind (noDraw_look ..) fun _ => trivial
theorem fixed_tested (fit : S.Fits μ) (g) (ω : S.Ω) (k x) :
    fixed g (tested ω k x) = .pure (decide (S.key ω x (fun c => g (.piece c)) = some k)) := fixed_look fit g ω x _
theorem keeper_ok (fit : S.Fits μ) (guard) : (keeper S guard).Ok := by
  refine ⟨fun b s p => ?_, fun s p => ?_, fun g s p e => ?_⟩
  · rcases p with ⟨k, x⟩ | ⟨k, x⟩ <;> simp only [keeper, reads] <;> split_ifs
    exacts [noDraw_bind (noDraw_look ..) fun _ => noDraw_rd .., noDraw_rd .., trivial, noDraw_tested ..]
  · rcases p with ⟨k, x⟩ | ⟨k, x⟩ <;> simp only [keeper, hits] <;> split_ifs <;> first | trivial | exact noDraw_tested ..
  · have miss {k x} (no : ¬ Shown S s.1 s.2 x) (e : fixed g (if Shown S s.1 s.2 x then pure false else tested s.1 k x) = .pure false) :
        S.key s.1 x (fun c => g (.piece c)) ≠ some k := fun u => by
      rw [if_neg no, fixed_tested fit, decide_eq_true u] at e
      simpa using congrArg (· true) e
    rcases p with ⟨k, x⟩ | ⟨k, x⟩ <;> by_cases sh : Shown S s.1 s.2 x
    · simp only [keeper, reads, sh, or_true]
    · simp only [keeper, reads, sh, or_false, if_true, Bool.false_eq_true, if_false]
      rw [fixed_look fit, if_neg (miss sh e)]
    · simp only [keeper, reads, sh, not_true, and_false]
    · simp only [keeper, reads, sh, not_false_iff, and_true, Bool.false_eq_true, true_or, if_true]
      split_ifs
      · rfl
      · rw [fixed_tested fit, decide_eq_false (miss sh e)]; rfl

/-! ## Pieces that were not shown are not read -/
/-- The program reads only pieces of the list. -/
def Within (s : List S.C) : Code S α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Within s (k b)
  | .ask z k => (∀ c, z = .piece c → c ∈ s) ∧ ∀ v, Within s (k v)
theorem Within.bind {β : Type} {s} {p : Code S α} {f : α → Code S β} (h : Within s p) (h' : ∀ a, Within s (f a)) : Within s (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
def Clean (s : List S.C) (T : Table S) : Prop := ∀ c, c ∉ s → T (.piece c) = none
theorem Within.clean {s} {p : Code S α} (h : Within s p) {T : Table S} (u : Clean s T) :
    ∀ r ∈ (lazyT (Cell.dist S) p T).support, Clean s r.2 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; exact u
  | draw q k ih =>
    intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b (h b) u r hb
  | ask z k ih =>
    intro r hr
    cases e : T z with
    | some v => rw [lazyT_ask_some k e] at hr; exact ih v (h.2 v) u r hr
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr
      refine ih v (h.2 v) (fun c no => ?_) r hv
      rw [update_of_ne fun e' => no (h.1 c e'.symm), u c no]
theorem within_pieces {s} (l : List S.C) (h : ∀ c ∈ l, c ∈ s) : Within s (pieces l) := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    rw [pieces_cons]
    exact ⟨fun d e => by cases e; exact h c List.mem_cons_self,
      fun _ => Within.bind (p := pieces l) (ih fun d m => h d (List.mem_cons_of_mem _ m)) fun _ => trivial⟩
theorem within_look {ω : S.Ω} {s x} (h : Shown S ω s x) : Within s (look S ω x) := (within_pieces _ h).bind fun _ => trivial
theorem within_rd (s) (o : Option S.K) (x) : Within s (rd o x) := by cases o <;> exact ⟨nofun, fun _ => trivial⟩
theorem within_reads (guard) (ω : S.Ω) (s p) : Within s (reads guard false ω s p) := by
  rcases p with ⟨k, x⟩ | ⟨k, x⟩ <;> simp only [reads, Bool.false_eq_true, false_or, not_false_iff, true_or, true_and] <;> split_ifs with sh
  exacts [(within_look sh).bind fun _ => within_rd .., within_rd .., (within_look sh).bind fun _ => trivial, trivial]
theorem host_reads (ω : S.Ω) (s k x) : host S true true ω (.ask k x) s = (·, s) <$> reads true false ω s (.inl (k, x)) ∧
    host S true true ω (.test k x) s = (·, s) <$> reads true false ω s (.inr (k, x)) := by
  refine ⟨?_, by simp only [host, reads, tested, or_true]⟩
  simp only [host, reads, true_and, Bool.false_eq_true, false_or]
  split_ifs
  · refine congrArg _ (congrArg _ (funext fun k' => ?_)); split_ifs <;> rfl
  · rfl
theorem clean_host (ω : S.Ω) (c : Call S) {s} {T : Table S} (u : Clean s T) :
    ∀ r ∈ (lazyT (Cell.dist S) (host S true true ω c s) T).support, Clean r.1.2 r.2 := by
  have keep {β : Type} {p : Code S β} {s' : List S.C} (h : Within s' p) (u : Clean s' T) :
      ∀ r ∈ (lazyT (Cell.dist S) ((·, s') <$> p) T).support, Clean r.1.2 r.2 := fun r hr => by
    rw [lazyT_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr; exact h.clean u y hy
  rcases c with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
  · exact keep ⟨nofun, fun _ => trivial⟩ u
  · exact keep ⟨fun d e => by cases e; exact List.mem_cons_self, fun _ => trivial⟩ fun d no => u d fun m => no (List.mem_cons_of_mem _ m)
  · exact keep ⟨nofun, fun _ => trivial⟩ u
  · rw [(host_reads ..).1]; exact keep (within_reads ..) u
  · rw [(host_reads ..).2]; exact keep (within_reads ..) u
theorem meanOf_le {β : Type} {p : PMF β} {f : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b ∈ p.support, f b ≤ c) : meanOf p f ≤ c :=
  (meanOf_mono h).trans_eq (avg_const ..)
theorem hidden (fit : S.Fits μ) (pos : 0 ≤ μ) (guard) : Hide.Hidden (keeper S guard) μ := fun P => by
  have run (P : Player S (Option (Point S))) : ∀ (s : S.Ω × List S.C) (T : Table S), Clean s.2 T →
      Hide.val (keeper S guard) false P (Hide.named _) s T ≤ .ofReal μ := by
    induction P with
    | ret o =>
      intro s T u
      have one (k x) : lazy (Cell.dist S) (if Shown S s.1 s.2 x then pure false else tested s.1 k x) T true ≤ .ofReal μ := by
        split_ifs with sh
        · simp [lazy_pure]
        · simp only [Shown, not_forall] at sh
          obtain ⟨c, m, no⟩ := sh
          exact look_rare fit _ _ _ m T (u c no)
      rcases o with _ | ⟨k, x⟩ | ⟨k, x⟩
      exacts [le_of_eq_of_le (PMF.pure_apply_of_ne _ _ nofun) zero_le, one k x, one k x]
    | draw q k ih => exact fun s T u => (Hide.val_draw ..).trans_le (meanOf_le fun b _ => ih b s T u)
    | ask x k ih =>
      intro s T u
      have point (p : Point S) (k : p.Ans → Player S (Option (Point S)))
          (ih : ∀ y T, Clean s.2 T → Hide.val (keeper S guard) false (k y) (Hide.named _) s T ≤ .ofReal μ) :
          lazy (Cell.dist S) (reads guard false s.1 s.2 p >>= fun y => (k y).serve ((keeper S guard).answer false) s >>= fun r =>
            Hide.named _ r.1 r.2) T true ≤ .ofReal μ :=
        (lazy_avg ..).trans_le (meanOf_le fun r hr => ih r.1 r.2 ((within_reads ..).clean u r hr))
      rcases x with (_ | c) | p | p
      · refine (Hide.val_send (C := keeper S guard) ..).trans_le (meanOf_le fun r hr => ?_)
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        exact ih _ s T u
      · refine (Hide.val_send (C := keeper S guard) ..).trans_le (meanOf_le fun r hr => ?_)
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((lazyT_map ..) ▸ hr)
        exact ih _ _ _ (clean_host s.1 c u y hy)
      · exact (Hide.val_point ..).1.trans_le (point p k fun y T => ih y s T)
      · exact (Hide.val_point ..).2.trans_le (point p k fun y T => ih y s T)
  have first : Within ([] : List S.C) (S.start.via fun z => call (R := Cell.Ans S) (Cell.other z)) := by
    generalize S.Ω = β, S.start = p
    induction p with
    | ret a => trivial
    | draw q k ih => exact ih
    | ask z k ih => exact ⟨nofun, ih⟩
  rw [Hide.names, Hide.chance_eq]
  refine ENNReal.toReal_le_of_le_ofReal pos (meanOf_le fun r hr => ?_)
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((lazyT_map ..) ▸ hr)
  exact run P _ _ (first.clean (fun _ _ => rfl) y hy)

/-! ## The worlds -/
def pass : (c : Call S) → Player S (c.Reply S)
  | .ask k x => call (Hide.Call.ask (Sum.inl (k, x)))
  | .test k x => call (Hide.Call.ask (Sum.inr (k, x)))
  | c => call (Hide.Call.send (some c))
def player (D : Caller S) : Player S Bool := .ask (.send none) fun ω => (D ω).via pass
def world (guard b : Bool) (ω : S.Ω) : (c : Call S) → List S.C → Code S (c.Reply S × List S.C)
  | .ask k x, s => (·, s) <$> reads guard b ω s (.inl (k, x))
  | .test k x, s => (·, s) <$> reads guard b ω s (.inr (k, x))
  | c, s => host S true true ω c s
theorem chance_world (guard b : Bool) (D : Caller S) :
    Hide.chance (keeper S guard) b (player D) (fun a _ => pure a) = (gameWith (world guard b)).chance D := by
  have serve (p : Prog (Call S) (Call.Reply S) Bool) (s : S.Ω × List S.C) : (p.via pass).serve ((keeper S guard).answer b) s =
      p.serve (fun x s => (fun y => (y.1, s.1, y.2)) <$> world guard b s.1 x s.2) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun v => ih v s)
    | ask x k ih =>
      refine (Law.serve_bind ..).trans (congrArg₂ Prog.bind ?_ (funext fun r => ih r.1 r.2))
      rcases x with z | c | x | ⟨k, x⟩ | ⟨k, x⟩ <;> refine (bind_ret _).trans ?_
      iterate 3 rfl
      all_goals exact (Functor.map_map (f := Code S) (fun y => (y, s.2)) (fun y => (y.1, s.1, y.2)) (reads guard b s.1 s.2 _)).symm
  rw [gameWith, chance_on, Hide.chance, play]
  refine congrArg (fun p => (lazy (Cell.dist S) p (fun _ => none) true).toReal) ?_
  refine (Law.map_bind ..).trans ((congrArg _ (funext fun ω => ?_)).trans (Law.map_bind ..).symm)
  exact congrArg (Prog.bind · _) (serve (D ω) (ω, []))
theorem player_calls {D : Caller S} {n : ℕ} {o : Hide.Call (Option (Call S)) (Point S) → Bool} (send : ∀ x, o (.send x) = false)
    (ask : ∀ p, o (.ask p) = true) (h : ∀ ω, Law.Calls Call.counts (D ω) n) : Law.Calls o (player D) n := by
  refine ⟨by rw [send]; exact Nat.zero_le _, fun ω => ?_⟩
  rw [send]
  have := h ω
  clear h
  show Law.Calls _ ((D ω).via pass) n
  generalize D ω = p at this
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (this b hb)
  | ask x k ih => 
    rcases x with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
    iterate 3 exact ⟨by rw [send]; exact this.1, fun r => by rw [send]; exact ih r (this.2 r)⟩
    all_goals exact ⟨by rw [ask]; exact this.1, fun r => by rw [ask]; exact ih r (this.2 r)⟩
theorem gameWith_le (fit : S.Fits μ) {h h' : S.Ω → (x : Call S) → List S.C → Code S (x.Reply S × List S.C)}
    (e : ∀ g ω x s, fixed g (h ω x s) = fixed g (h' ω x s)) (D : Caller S) : (gameWith h).chance D ≤ (gameWith h').chance D := by
  have := countable fit
  unfold gameWith
  refine on_le (V := Cell.Ans S) (Cell.dist S) (fun _ (s t : S.Ω × List S.C) => s = t) (fun _ F F' le => ?_)
    (fun g x s t F F' r le => ?_) (fun g a _ _ _ => le_refl (fixed g (pure a) true)) D
  · exact Key.avg_mono _ fun y => le y.1 y.2 y.2 rfl
  · subst r; rw [fixed_map, fixed_map, e]; exact Key.avg_mono _ fun y => le y.1 y.2 y.2 rfl
theorem early_both (fit : S.Fits μ) (guard g) (ω : S.Ω) (x s) : fixed g (host S false guard ω x s) = fixed g (both false guard ω x s) := by
  rcases x with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
  iterate 2 rfl
  · simp only [host, both, fixed_map, Bool.false_eq_true, if_false, fixed_look fit]
    cases S.key ω x fun c => g (.piece c) <;> rfl
  · simp only [host, both, fixed_map, Bool.false_eq_true, false_and, if_false, fixed_look fit]; rfl
  · rfl
theorem both_world (fit : S.Fits μ) (guard g) (ω : S.Ω) (x s) : fixed g (both true guard ω x s) = fixed g (world guard true ω x s) := by
  rcases x with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
  iterate 2 rfl
  · simp only [host, both, world, fixed_map, if_true, fixed_look fit]; rfl
  · simp only [both, world, reads, true_and, true_or, if_true]
  · simp only [both, world, host, reads, tested, not_true, false_or]
theorem world_late (guard) (ω : S.Ω) (x s) : world guard false ω x s = host S true true ω x s := by
  rcases x with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
  iterate 3 rfl
  · exact (host_reads ..).1.symm
  · rw [(host_reads ..).2]; simp only [world, reads, Bool.false_eq_true, not_false_iff, true_or]
theorem near : Near := fun S μ D n pos fit calls => by
  have gap (guard : Bool) := abs_sub_le_iff.1 (Hide.countedHidden _ _ _ _ _ _ _ (keeper S guard) (player D) (fun a _ => pure a) n μ
    (keeper_ok fit guard) (hidden fit pos guard) (player_calls (fun _ => rfl) (fun _ => rfl) calls))
  have late (guard : Bool) : gameWith (world guard false) = game S true true := by
    rw [show world guard false = host S true true from funext fun ω => funext fun x => funext (world_late guard ω x)]; rfl
  simp only [chance_world, late] at gap
  have a : (game S false false).chance D ≤ _ := gameWith_le fit (early_both fit false) D
  have b := swap_le fit false false D
  have c := gameWith_le fit (both_world fit false) D
  have c' := gameWith_le fit (fun g ω x s => (both_world fit true g ω x s).symm) D
  have b' := swap_le fit true true D
  have a' : _ ≤ (game S false true).chance D := gameWith_le fit (fun g ω x s => (early_both fit true g ω x s).symm) D
  simp only [Bool.not_false, Bool.not_true] at b b'
  exact ⟨by linarith [(gap false).1], by linarith [(gap false).1, (gap true).2]⟩
end Graupel.Turns.Crew.Sealed
