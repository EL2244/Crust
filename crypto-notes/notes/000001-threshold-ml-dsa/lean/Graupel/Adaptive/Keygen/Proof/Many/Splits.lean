import Graupel.Adaptive.Keygen.Proof.Many.Step
/-! # Many key generations: a win is a win in one of T n static games -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs draws)
open Moulin.Engine.End (stringP lawM_string)
open Graupel.Keygen.Whole (lead)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Program (rules)
open Net (Seat Base World Far Tables far stat state tables later string rivals afterwards party_val)
open Plays (Real Lone Tied)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}

/-! ## The game -/
variable (loads c) in
def final (f : ℕ × Forgery types) (u : Stand T N D F) : Net.Code N Prop :=
  u.2.2[f.1]?.elim (pure False) fun v => later N ((host T N loads D F c).last f.2 v.2)
variable (h m) in
/-- h is the least party that has not fallen, and session k is that of its run m. -/
def Leads (k : ℕ) (u : Stand T N D F) : Prop :=
  (#u.2.1.toFinset < T ∧ lead N u.2.1.toFinset = h.party) ∧ ∃ v, u.2.2[k]? = some v ∧ Target N h m v.1
variable (loads c) in
def verdict (f : ℕ × Forgery types) (u : Stand T N D F) (X : Tables N) : ℝ≥0∞ :=
  mean (lawWith (ro (tables N)) (final loads c f u) X) fun r => ind r.1
def start : Stand T N D F := (.empty N, [], [])
variable (A : Adversary T N D F)
theorem forge_eq : .ofReal (forge T N loads D F c n A) = mean (stringP (Base N)) fun s =>
    mean (lawWith (under (ro (tables N)) (plainly loads c n s)) (A s) (start, fun _ => none)) fun r => verdict loads c r.1 r.2.1 r.2.2 := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((Net.mean_draws ..).trans ?_)
  rw [lawM_string]
  exact congrArg _ (funext fun s => (mean_lawWith_seq (ro (tables N)) _ ((A s).serve (plainly loads c n s) start)
    (fun r => final loads c r.1 r.2) _).trans (mean_lawWith_serve ..))
omit A in
variable (n) in
/-- Fewer than T parties have fallen, and all others have tagged each session. -/
def Good (u : Stand T N D F) : Prop := Sound n u.1 ∧ u.2.1.length < T ∧ ∀ d ∈ u.2.2.map (·.1), u.1.Tagged u.2.1.toFinset .final d
omit A in
theorem Good.moved {u u' : Stand T N D F} (g : Good n u) (e : Moved n u u') : Good n u' := by
  obtain ⟨sub, sound⟩ := e.1 g.1
  have more {d} (q : u.1.Tagged u.2.1.toFinset .final d) : u'.1.Tagged u'.2.1.toFinset .final d := fun j p => sub (q j fun p' => p (by
    rcases e.2.1 with e | ⟨i, -, e⟩ <;> rw [e]
    exacts [p', List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 p'))]))
  refine ⟨sound, ?_, fun d q => ?_⟩
  · rcases e.2.1 with e | ⟨i, f, e⟩ <;> rw [e]
    exacts [g.2.1, by simpa using f.2.2]
  · rcases e.2.2 with e | ⟨d', t, e⟩ <;> rw [e] at q
    · exact more (g.2.2 d q)
    · exact more ((List.mem_append.1 q).elim (g.2.2 d) fun q => List.mem_singleton.1 q ▸ t)
omit A in
theorem sound_empty : Sound n (World.empty N) := ⟨nofun, fun _ => Nat.zero_le _, nofun⟩
omit A in
theorem le_cells (room : T ≤ N) (most : N ≤ 128) {u : Stand T N D F} (g : Good n u) (f X) :
    verdict loads c f u X ≤ ∑ h : Seat N with h.val < T, ∑ m ∈ range n, ind (Leads h m f.1 u) * verdict loads c f u X := by
  rcases e : u.2.2[f.1]? with _ | v
  · refine le_of_eq_of_le ?_ zero_le
    rw [verdict, final, e]
    exact (mean_pure ..).trans ind_false
  have few : #u.2.1.toFinset < T := (List.toFinset_card_le _).trans_lt g.2.1
  obtain ⟨mem, lt⟩ := Plays.lead_mem room most few
  let h : Seat N := ⟨_, lt.trans_le room⟩
  have party : lead N u.2.1.toFinset = h.party := Fin.ext (party_val most h).symm
  obtain ⟨i, low, t⟩ := g.1.tags h _ _ (g.2.2 v.1 (List.mem_map_of_mem (List.mem_of_getElem? e)) h (party ▸ (Plays.mem_honest.1 mem).2))
  refine le_trans ?_ (single_le_sum (f := fun h : Seat N => ∑ m ∈ range n, ind (Leads h m f.1 u) * verdict loads c f u X)
    (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ h, lt⟩))
  exact le_trans (by rw [ind_pos ⟨⟨few, party⟩, v, e, t⟩, one_mul]) (single_le_sum
    (f := fun m => ind (Leads h m f.1 u) * verdict loads c f u X) (fun _ _ => zero_le) (mem_range.2 low))
variable (loads c n h m) in
/-- The chance of a win in the cell, where the session of run m starts from a and tosses are drawn at the tags of this run. -/
def share (s : Crs (Base N)) (a : Real T N D F) : ℝ≥0∞ :=
  mean (lawWith (under (ro (tables N)) (eager loads c n h m s a)) (A s) (start, fun _ => none)) fun r =>
    ind (Leads h m r.1.1 r.2.1) * verdict loads c r.1 r.2.1 r.2.2
omit A in
theorem used_moved {u u' : Stand T N D F} (e : Moved n u u') (q : Used h m u.2.2) : Used h m u'.2.2 := by
  obtain ⟨v, p, g⟩ := q
  have : v.1 ∈ u'.2.2.map (·.1) := by
    rcases e.2.2 with e | ⟨_, -, e⟩ <;> rw [e]
    exacts [List.mem_map_of_mem p, List.mem_append_left _ (List.mem_map_of_mem p)]
  obtain ⟨v', p', f⟩ := List.mem_map.1 this
  exact ⟨v', p', f ▸ g⟩
theorem share_eq (s) : (mean (lawWith (under (ro (tables N)) (plainly loads c n s)) (A s) (start, fun _ => none)) fun r =>
    ind (Leads h m r.1.1 r.2.1) * verdict loads c r.1 r.2.1 r.2.2) = mean (Real.law T N D F) (share loads c n h m A s) := by
  have same (a x) (u : Stand T N D F) (q : ∀ d, x = .pass d → ¬ ((d ∉ u.2.2.map (·.1) ∧ u.1.Tagged u.2.1.toFinset .final d) ∧
      Target N h m d ∧ ¬ Used h m u.2.2)) : planted loads c n h m s a x u = plainly loads c n s x u := by
    cases x <;> first | rfl | exact if_neg (q _ rfl)
  rw [early (Real.law T N D F) _ (fun a => under (ro (tables N)) (planted loads c n h m s a)) (fun u => Used h m u.1.2.2) ?_ ?_]
  · refine congrArg _ (funext fun a => ?_)
    have := Net.mean_touch (tables N) (planted loads c n h m s a) (fun _ _ u => touch h m u.1) (A s)
      (fun r => (Leads h m r.1.1 r.2 ∧ ·) <$> final loads c r.1 r.2) start (fun _ => none) ind
    simp only [mean_lawWith_seq _ _ (Prog.serve ..), mean_lawWith_map, ind_and, mean_mul, mean_lawWith_serve] at this
    exact this
  · refine fun x u q => ⟨fun a => congrArg (fun p => PMF.map _ (lawWith _ p _)) (same a x _ fun _ _ e => e.2.2 q), fun r hr => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact used_moved (plainly_moves hy) q
  · rintro x ⟨⟨w, L, S⟩, X⟩
    by_cases q : ∃ d, x = .pass d ∧ (d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d) ∧ Target N h m d ∧ ¬ Used h m S
    swap
    · exact .inl fun a => congrArg (fun p => PMF.map _ (lawWith _ p _)) (same a x _ fun d e f => q ⟨d, e, f⟩)
    obtain ⟨d, rfl, q⟩ := q
    have e (a) : under (ro (tables N)) (planted loads c n h m s a) (.pass d) ((w, L, S), X) =
        .pure (some (replay L a).1, (w, L, S ++ [(d, entered (w.rows s d) (replay L a).2)]), X) := by
      simp only [under, planted, if_pos q]; exact PMF.pure_map ..
    refine .inr ⟨?_, fun a r hr => ?_⟩
    · simp only [e]
      rw [under, plainly_pass, if_pos q.1, Net.split X]
      refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) ((Net.law_later ..).trans
        (congrArg (PMF.map _) (law_opening ..)))))).trans ?_
      exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
    · rw [e, PMF.mem_support_pure_iff] at hr
      exact hr ▸ ⟨_, List.mem_append_right _ (List.mem_singleton_self _), q.2.1⟩
theorem forge_le (room : T ≤ N) (most : N ≤ 128) (pos : 1 ≤ T) : .ofReal (forge T N loads D F c n A) ≤
    ∑ h : Seat N with h.val < T, ∑ m ∈ range n, mean (stringP (Base N)) fun s => mean (Real.law T N D F) (share loads c n h m A s) := by
  simp only [forge_eq, ← share_eq, ← mean_sum]
  refine mean_mono _ fun s _ => mean_mono _ fun r hr => le_cells room most ?_ _ _
  refine lawWith_inv (Inv := fun u : Stand T N D F × Tables N => Good n u.1) (fun x u g r hr => ?_) _ (s := (start, fun _ => none))
    ⟨sound_empty, pos, nofun⟩ r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact g.moved (plainly_moves hy)

/-! ## The static game -/
variable (h) in
def output (f : ℕ × Forgery types) (v : Layer T N D F) : Forgery types :=
  if ∃ d, v.1.2.2[f.1]? = some (d, none) then kept N h.party v.2.1.fallen f.2 else { f.2 with sig := ⟨[], 0, fun _ => false⟩ }
variable (loads c n h m) in
def remote (s : Crs (Far N h)) (u : Desk D × Lone T N F) : ℝ≥0∞ :=
  mean (lawWith (under (farther T N F c h) (served loads c n m (string s))) (A (string s))
    (((.empty N, [], []), u.1, []), fun _ => none, state 1 s ⟨[], [], [], []⟩ false u.2 fun _ => none)) fun r =>
      mean (lawWith (ro dist) ((solo T N h.party F c).last (output h r.1 r.2.1) r.2.2.2.1.2.2.1.2 : Keygen.Code Prop) r.2.2.2.2) fun y => ind y.1
omit A in
theorem mean_layered {Q Q' Q'' Z α β γ δ σ υ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
    (ν : (z : Z) → PMF (V z)) (g : (x : Q'') → τ → PMF (R'' x × τ)) (k : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ))
    (k' : (x : Q') → υ → Prog Q'' R'' (R' x × υ)) (μ : PMF γ) (p : Prog Q R α) (s : γ → σ) (f : α × σ → β) (l : β × υ → Prog Q'' R'' δ)
    (u : υ) (t : τ) (ψ) :
    mean (lawWith g ((sample μ >>= fun a => aside ν (p.serve k (s a)) >>= fun r => pure (f r)).serve k' u >>= l) t) ψ = mean μ fun a =>
      mean (lawWith (under (under (under g k') (keeps ν)) k) p (s a, fun _ => none, u, t)) fun r =>
        mean (lawWith g (l (f (r.1, r.2.1), r.2.2.2.1)) r.2.2.2.2) ψ := by
  simp only [aside, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, mean_lawWith_sample_seq, serve_pure, pure_bind]
  simp only [mean_lawWith_seq, mean_lawWith_serve]
attribute [local irreducible] Moulin.Engine.crs in
theorem chance_eq : .ofReal (((afterwards T N F c h).real (rules N N (rivals N h) 0 1)).chance (cell T N loads D F c n h m A)) =
    mean (stringP (Far N h)) fun s => mean ((Desk.law h.party D).bind fun k => (Lone.law T N F).map (k, ·)) (remote loads c n h m A s) := by
  have e : ((afterwards T N F c h).real (rules N N (rivals N h) 0 1)).play (cell T N loads D F c n h m A) =
      (draws Moulin.Engine.crs >>= fun s => (solo T N h.party F c).init >>= fun y => (cell T N loads D F c n h m A ((), s)).serve
        (stat T N F c 1 h) (state 1 s ⟨[], [], [], []⟩ false y.2 fun _ => none).1 >>= fun r =>
          (decide ·) <$> (solo T N h.party F c).last r.1 r.2.2.2.1.2 : Keygen.Code Bool) := by
    simp only [Game.play, Moulin.Engine.After.real, Moulin.Engine.After.under, Hop.raise_lower, Hop.play]
    refine (LawfulMonad.bind_assoc ..).trans (congrArg (draws Moulin.Engine.crs >>= ·) (funext fun s => ?_))
    refine (LawfulMonad.bind_assoc ..).trans ((bind_map_left ..).trans ((bind_map_left ..).trans ?_))
    refine congrArg (_ >>= ·) (funext fun y => ?_)
    exact congrArg ((cell T N loads D F c n h m A ((), s)).serve (stat T N F c 1 h)
      (state 1 s ⟨[], [], [], []⟩ false y.2 fun _ => none).1 >>= ·) (funext fun r => (Functor.map_map (fun x : Prop => decide x) _
        ((solo T N h.party F c).last r.1 r.2.2.2.1.2 : Keygen.Code Prop)).trans (congrArg (· <$> _) (funext fun x => by simp)))
  rw [Hop.chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lazy_eq_lawWith, ← mean_ind_eq, mean_map, e]
  refine (Net.mean_draws (ro dist) ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_bind]
  simp only [mean_map]
  refine Eq.trans ?_ (mean_comm ..)
  simp only [Lone.law, mean_bind', mean_pure']
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i f x K
  refine (mean_layered _ (ro dist) (served loads c n m (string s)) (stat T N F c 1 h) (Desk.law h.party D) (A (string s))
    (fun k => ((.empty N, [], []), k, [])) (fun r => output h r.1 r.2) (fun r => (decide ·) <$>
      (solo T N h.party F c).last r.1 r.2.2.2.1.2) (state 1 s ⟨[], [], [], []⟩ false (Plays.lonely T N F f x K) fun _ => none).1 _ _).trans ?_
  refine congrArg _ (funext fun k => congrArg _ (funext fun r => (mean_lawWith_map ..).trans (congrArg _ (funext fun y => ?_))))
  simp
theorem share_le (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) {a} {u : Desk D × Lone T N F} (first : fallen T N F a.2.2.1 = ∅)
    (tied : Tied T N h.party D F a u.1 u.2) (waits : ∀ j, a.2.1.round j = 21) :
    share loads c n h m A (string s) a ≤ remote loads c n h m A s u := by
  have blank : proj h m false (World.empty N) = .empty N := by simp [proj, World.empty]
  have run := Keygen.Whole.Mirror.run (eager_stays (loads := loads) (c := c) (n := n) (m := m) (string s) a) (joined_step fit s a)
    (A (string s)) (s := (start, fun _ => none))
    (t := (((.empty N, [], []), u.1, []), fun _ => none, state 1 s ⟨[], [], [], []⟩ false u.2 fun _ => none))
    ⟨_, fun _ => none, _, _, _, a, false, merge_none.symm, rfl, ⟨by
      rw [show (start : Stand T N D F).1 = .empty N from rfl, blank]
      exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ q => absurd (ite_self _) q, fun _ => rfl,
        fun _ _ => rfl, nofun⟩,
      rfl, fun _ _ _ => rfl, fun _ => rfl, nofun, fun _ _ => rfl⟩, sound_empty, rfl, tied,
      first, ⟨nofun, fun ⟨_, q, _⟩ => nomatch q⟩, nofun, nofun, fun _ => ⟨rfl, rfl, waits⟩⟩
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, ⟨w, L, S⟩, X⟩ ⟨f', ⟨⟨w', L', S'⟩, k, l⟩, Y⟩ e
  by_cases q : Leads h m f.1 (w, L, S)
  swap
  · exact (mul_eq_zero_of_left (ind_neg q) _).le.trans zero_le
  obtain e | ⟨e, t, τ, τ', W, z, a, b, e₁, e₂, -, -, ⟨⟩, tied, held⟩ := e
  · exact absurd (List.mem_toFinset.2 e) (Plays.mem_honest.1 (q.1.2 ▸ (Plays.lead_mem fit.1 fit.2.1 q.1.1).1)).2
  dsimp only at e e₁ e₂ tied ⊢
  subst e e₁ e₂
  obtain ⟨lead, v, run, g⟩ := q
  have out : output h f ((w', L, S.map (masked h m)), k, l) = kept N h.party k.fallen f.2 :=
    if_pos ⟨v.1, by simp only [List.getElem?_map, show S[f.1]? = some v from run, Option.map_some, masked, g, if_true]⟩
  have := Plays.cell_le (loads := loads) (c := c) fit (.inr tied) f.2 t
  rw [held.fallen, ind_pos lead, one_mul, ← Net.verdicts_merge f.2 a t τ] at this
  rw [out, ind_pos ⟨lead, v, run, g⟩, one_mul]
  refine le_of_eq_of_le ?_ this
  show mean (lawWith _ (S[f.1]?.elim _ _) _) _ = _
  rw [show S[f.1]? = some v from run, Option.elim_some, (held.state v (List.mem_of_getElem? run) g).1]
  rfl
omit A in
theorem splits : Splits := fun T N loads D E F c n A pos room most => by
  have nonneg (h : Seat N) (m) : 0 ≤ ((afterwards T N F c h).real (rules N N (rivals N h) 0 1)).chance (cell T N loads D F c n h m A) :=
    ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun h _ => sum_nonneg fun m _ => nonneg h m),
    ENNReal.ofReal_sum_of_nonneg fun h _ => sum_nonneg fun m _ => nonneg h m]
  refine (forge_le A room most pos).trans (sum_le_sum fun h hh => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ => nonneg h m]
  refine sum_le_sum fun m _ => ?_
  have fit : Plays.Fit T N h.party := ⟨room, most, (party_val most h).trans_lt (mem_filter.1 hh).2⟩
  rw [chance_eq, ← Net.string_law (rivals N h) ∅, mean_map]
  exact mean_mono _ fun s _ => (Keygen.Whole.Mirror.with_left (Plays.tied_start (h := h.party)) (fun a => Plays.fallen_start)
    (share loads c n h m A (string s)) (remote loads c n h m A s)
    (fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _))
    fun a u e => share_le A fit s e.1 e.2.1 e.2.2).trans_eq (by rw [one_mul, add_zero])
end Graupel.Adaptive.Keygen.Many
