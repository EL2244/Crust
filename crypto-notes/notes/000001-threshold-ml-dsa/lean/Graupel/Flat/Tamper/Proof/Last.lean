import Graupel.Flat.Proof.Last.All
import Graupel.Flat.Tamper.Proof.Keyed
/-! # Flat Graupel after a change: the last lock secret -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map)
open Graupel.Tamper (Named any erase lastL mm bm mb)
open Graupel.Tamper.Phase (phases)
open Graupel.IdealKeygen (hostD)
open Graupel.Flat.Signer hiding late drawn Named Rows Blocks Last Keyed Fresh Locks Unlock False Early Rejects Ending Few
open Graupel.Flat.Signer.Fifth hiding Values Late kept Sound first direct
open scoped ENNReal
namespace Final
variable {Q' σ σ' ω : Type} {R : Q' → Type} (C : Caps) (k : Holder) (G : Fifth.Values)
abbrev Run := Prog (Signer.Call Inner (Fin 8) ⊕ Turn) (Named InReply Turn) Signer.Output

/-! ## A whole run as a program on the three acts -/
def before : (x : Signer.Call Inner (Fin 8)) → Prog Act Act.Reply (InReply x)
  | .ora (.inl (.last id p r)) => call (Act.last (id, p, r))
  | .ora z => pure (G z)
  | x => pure (any x)
abbrev turned (d : Turn) (Γ : Gamma) : Holder := { k with Γ := Γ + d.gamma, wMatrix := d.wMatrix }
def acting : Run → Prog Act Act.Reply ℝ≥0∞ := phases (before G) (fun d q => sample (gammas d.coset k.s) >>= fun Γ =>
  (fun r => Fifth.verdict (turned k d Γ) G r.1 r.2) <$> q.serve (outline C (turned k d Γ) G) .start) 0
def ahead (a : Host σ) (p : Run) (s : σ) : ℝ≥0∞ := val a (fun v _ => v) (acting C k G p) s
variable (a : Host σ) (s : σ)
theorem ahead_ask (x f) : ahead C k G a (.ask (.inl x) f) s =
    mean (lawWith a (before G x) s) fun r => ahead C k G a (f r.1) r.2 := val_bind ..
theorem ahead_change (d f) : ahead C k G a (.ask (.inr d) f) s =
    mean (gammas d.coset k.s) fun Γ => worth C (turned k d Γ) G a (erase (f ())) .start s :=
  (val_draw ..).trans (congrArg _ (funext fun Γ => (val_map ..).trans (worth_acts C (turned k d Γ) G a ..).symm))
theorem outline_ora (z t) : outline C k G (.ora z) t = (·, t) <$> before G (.ora z) := by rcases z with (_ | _) | _ <;> rfl

/-! ## A code in a world -/
/-- The host h with the change. -/
abbrev turning {X : Type} {S : X → Type} (h : (x : X) → Holder × σ → Prog Q' R (S x × Holder × σ)) (o : X → Bool) (no : (x : X) → S x) :=
  hostD h o no (fun (d : Turn) s => d.move s.1) fun _ b s => (b, s.2)
theorem serve_live {X α : Type} {S : X → Type} (h : (x : X) → Holder × σ → Prog Q' R (S x × Holder × σ)) (o no)
    (p : Prog (X ⊕ Turn) (Named S Turn) α) (u) : p.serve (turning h o no) (some true, u) =
      (fun r => (r.1, some true, r.2)) <$> (erase p).serve h u := by
  induction p generalizing u with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun c => ih c u)
  | ask y f ih =>
    rcases y with x | d
    · exact (bm ..).trans (Eq.trans (bind_congr fun r => ih _ _) (mb ..).symm)
    · exact ih () u
variable {G} {up : (z : Inner) → Prog Q' R z.Ans} {world : (y : Q') → ω → PMF (R y × ω)} (note : σ → List Signer.Named → σ)
  {ora : Holder → (z : Inner) → σ → Prog Q' R (z.Ans × σ)} (lock : Holder → (x : Close) → Try → σ → Held → Prog Q' R (x.Symbols × σ))
theorem run_eq (h : ∀ k, Still up (ora k) G world) (same : ∀ (k : Holder) Γ W, let k' := { k with Γ := Γ, wMatrix := W }
      acts world (ora k') note (lock k') = acts world (ora k) note (lock k)) (p : Run) (w : ω) :
    let code k := shaped C k up (ora k) (noting C note) (lock k)
    mean (lawWith world (p.serve (turning (Signer.hosting C code (·.pk)) Signer.Call.isOra any) (none, k, .start, s) >>= fun r =>
      lastL (fun o s => (code s.1).forges s.1.pk o s.2) r.1 r.2) w) (fun r => indB r.1) =
      ahead C k G (acts world (ora k) note (lock k)) p (s, w) := by
  intro code
  induction p generalizing s w with
  | ret o => exact (mean_lawWith_pure ..).trans (val_ret (acts world (ora k) note (lock k)) (fun v _ => v) 0 (s, w)).symm
  | draw q f ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b s w)).trans (val_draw ..).symm)
  | ask y f ih =>
    refine (congrArg (fun u => mean (lawWith world u w) _) (Law.bind_assoc ..)).trans ((mean_lawWith_seq ..).trans ?_)
    rcases y with (z | x | x) | d
    · rw [ahead_ask]
      refine (mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans ?_)
      rw [step_eq C k (lock k) note (h k), outline_ora, mean_map, mean_lawWith_map]
      exact congrArg _ (funext fun r => ih r.1 r.2.1 r.2.2)
    · exact (mean_lawWith_pure ..).trans ((ih _ s w).trans ((ahead_ask ..).trans (mean_lawWith_pure ..)).symm)
    · exact (mean_lawWith_pure ..).trans ((ih _ s w).trans ((ahead_ask ..).trans (mean_lawWith_pure ..)).symm)
    have main := play_eq C note lock h (d.move k) s w fun _ => erase (f ())
    dsimp only at main
    rw [Hop.play, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample] at main
    rw [ahead_change]
    refine (mean_lawWith_map ..).trans ((mean_lawWith_sample ..).trans (Eq.trans (congrArg _ (funext fun k' => ?_))
      (main.trans ((mean_map ..).trans (congrArg _ (funext fun Γ => congrArg (worth C _ G · _ _ _) (same ..)))))))
    refine congrArg (fun u => mean (lawWith world u w) _) ((congrArg (· >>= _) (serve_live ..)).trans ((bm ..).trans ?_))
    exact bind_congr fun r => id_map' _

/-! ## The games and the solver -/
variable (G) (B : Below)
theorem tried_on {β : Type} (code : Holder → InCode β σ) (s : σ) : (tried C code s).chance B = (lazy Inner.dist (Hop.play
    ((fun y => (y.1, none, y.2)) <$> (fun k => (k.toGiven, k, Tries.start, s)) <$> sample Signer.holders)
    (turning (Signer.hosting C code (·.pk)) Signer.Call.isOra any) (lastL fun o s => (code s.1).forges s.1.pk o s.2) B)
    (fun _ => none) true).toReal := by
  have e : tried C code s = IdealKeygen.sampled (Game.on Inner.dist ((fun k => (k.toGiven, k, Tries.start, s)) <$> sample Signer.holders)
    (Signer.hosting C code (·.pk)) fun o s => (code s.1).forges s.1.pk o s.2) Signer.Call.isOra any false
    (fun (d : Turn) s => d.move s.1) fun _ b s => (b, s.2) := rfl
  rw [e]
  refine Eq.trans (IdealKeygen.late_on (σ := Holder × Tries β Try × σ) (μ := fun (d : Turn) s => d.move s.1)
    (put := fun _ b s => (b, s.2))) ?_
  rw [IdealKeygen.drawOn, chance_on]
theorem probe_eq (b : Bool) : ∃ p : Prog Inner Inner.Ans Bool,
    (tried C (probe C b) ()).chance B = (lazy Inner.dist p (fun _ => none) true).toReal ∧ ∀ G, fixed G p true =
      mean Signer.holders fun k => ahead C k G (Fifth.kept C k G b (k.g 4)) (B k.toGiven) fun _ => none := by
  have e : (fun _ => none) = laid (fun _ => none) fun _ => none := by
    funext z; rcases z with (_ | _) | _ <;> rfl
  refine ⟨_, (tried_on C B _ _).trans (congrArg (fun q : PMF Bool => (q true).toReal) ((congrArg _ e).trans (lazy_keep ..))), fun G => ?_⟩
  rw [fixed_map, Lock.fixed_serve, fst_true, Hop.play, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_map, mean_lawWith_sample]
  refine congrArg _ (funext fun k => (run_eq C k () (fun s _ => s) (probeLock C b) (fun _ => kept_still G) (fun _ _ _ => rfl) _ _).trans ?_)
  exact Lock.val_proj (fun S => ((), S)) (fun _ _ => rfl) (kept_acts C G b k) _ _
theorem solver_run (b : Bool) : ∃ p : Prog Inner Inner.Ans Bool,
    (Lock.problem (2 ^ C.bits) b).chance (fun _ => (toLast C).run B ()) = (lazy Inner.dist p (fun _ => none) true).toReal ∧
    ∀ G, fixed G p true = mean lockSecret fun D => mean Signer.holders fun k =>
      ahead C k G (solver C k G b) (B k.toGiven) (⟨fun _ => none, fun _ => none⟩, D) := by
  let h (_ : Unit) (D : LockSecret) := (gridSample (2 ^ C.bits) b D).map (·, D)
  let q : Solving C Bool := play ((toLast C).first ()) (toLast C).host (toLast C).last B
  refine ⟨sample lockSecret >>= fun D => Prod.fst <$> q.serve (inline h) D, ?_, fun G => ?_⟩
  · rw [Lock.problem, chance_on, lazy_closed, Lock.fixed_play, fixed_map, Fifth.fixed_sample, avg_map]
    refine congrArg ENNReal.toReal (Eq.trans (congrArg _ (funext fun D => ?_)) (bind_true ..).symm)
    refine Eq.trans ?_ (congrArg (· true) (lazy_map Prod.fst (q.serve (inline h) D) _)).symm
    rw [lazy_inline, PMF.map_comp, map_true]
    simp only [Hop.val, comp_def, fixed_map, Fifth.fixed_sample, fixed_pure, Lock.pure_true]
    exact (congrArg (avg · _) (lawWith_map Prod.fst (q.serve (keeps Inner.dist) fun _ => none) D)).trans (avg_map ..)
  · rw [fixed_bind, Fifth.fixed_sample, bind_true]
    refine congrArg _ (funext fun D => ?_)
    have e : (fun x s => fixed G (inline h x s)) = solverWorld C G b := by
      funext x s
      cases x with
      | inl x => exact Fifth.fixed_sample ..
      | inr z => rfl
    rw [fixed_map, Lock.fixed_serve, fst_true, e]
    refine (mean_lawWith_seq ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_sample ..).trans
      (congrArg _ (funext fun k => Eq.trans ?_ (run_eq C k _ (solverNote C) (solverLock C) (solver_still C G b) (fun _ _ _ => rfl) _ _))))))
    exact congrArg (fun u => mean (lawWith _ (Prog.serve u _ _ >>= _) D) _) (IdealKeygen.host_late (Signer.toLast C) false
      (fun (d : Turn) s => d.move s.1) fun _ b s => (b, s.2))
theorem acting_swapped (D : LockSecret) : acting C (swapped k D) G = acting C k G := by
  refine congrArg (phases _ · _) (funext₂ fun d q => bind_congr fun Γ => ?_)
  have o : outline C (turned (swapped k D) d Γ) G = outline C (turned k d Γ) G := by
    funext x t
    rcases x with (((y | ⟨id, p, r⟩) | c) | nb | (x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x)) <;> rfl
  rw [o]; rfl
theorem games_eq (b : Bool) : (mean Signer.holders fun k => ahead C k G (Fifth.kept C k G b (k.g 4)) (B k.toGiven) fun _ => none) =
    mean lockSecret fun D => mean Signer.holders fun k => ahead C k G (Fifth.kept C k G b D) (B k.toGiven) fun _ => none := by
  refine (mean_holders _).trans (congrArg _ (funext fun D => congrArg _ (funext fun k => ?_)))
  have e : Fifth.kept C (swapped k D) G b ((swapped k D).g 4) = Fifth.kept C k G b D := by
    funext x S
    have : (swapped k D).g 4 = D := by simp only [swapped, update_self]
    cases x <;> simp only [Fifth.kept, firstTerms_swapped, this]
  rw [e, ahead, acting_swapped]; rfl
variable (D : LockSecret) (p : Run)
theorem solver_eq (b : Bool) : ahead C k G (solver C k G b) p (⟨fun _ => none, fun _ => none⟩, D) =
    ahead C k G (deferred C k G b D) p ⟨fun _ => none, fun _ => none⟩ :=
  val_delay (rests C b) (fun t g => (dress C b D t g, D)) Fifth.Waits id (delays C k G b D) _ ⟨fun _ => none, fun _ => none⟩ []
    (fun _ => (rests C b).support_nonempty.some) fun _ ⟨_, _, e⟩ => by cases e
theorem late_false (grid : 11 ≤ C.bits) (s : Fifth.Late) :
    ahead C k G (Fifth.kept C k G false D) p s.streams = ahead C k G (deferred C k G false D) p s := by
  refine Lock.val_proj Fifth.Late.streams (fun _ _ => rfl) (fun x s => ?_) _ _
  rcases x with z | l | ⟨x, d, h⟩
  · simp only [Fifth.kept, deferred, peek_look, PMF.map_comp, comp_def]
  · simp only [Fifth.kept, deferred, PMF.pure_map]; rfl
  · exact lock_false C k G D grid s x d h
theorem rest_true {n m : ℕ} {q} (few : Law.Calls Signer.Call.isOra q m) {s : Fifth.Late} (inv : Fifth.Sound n m (.start, s)) :
    worth C k G (Fifth.kept C k G true D) q .start s.streams ≤
      worth C k G (deferred C k G true D) q .start s + C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384) := by
  refine val_le_proj (fin := fun o s => Fifth.verdict k G o s.1) Signer.Call.isOra (fun s : Trials × Fifth.Late => (s.1, s.2.streams))
    (Fifth.Sound n) (fun s => (C.blocks - s.1.blocks.length : ℕ) * ((n + C.blocks : ℕ) / 2 ^ 384)) (fun _ _ => PMF.coe_le_one ..)
    (fun _ _ => rfl)
    (fun x m s inv => step_streams C k G D true s.1 s.2 x fun x μ d h e => lock_proj C k G D true s.2 x d h fun c y hy => ?_)
    (fun x m s inv room => ?_) q m (.start, s) few inv
  · obtain ⟨read, -, good, -⟩ := mem_look (t := s.1) hy
    obtain ⟨a, ea, fit⟩ := (good inv.1).ready e read
    rw [ea]
    exact use_true D x d h _ a _ fit c (inv.1.told _ μ d e)
  · by_cases calm : ∀ nb, x ≠ .more nb
    · refine mean_le _ fun r hr => ?_
      obtain ⟨a, b⟩ := sound_step C k G D inv x calm room r hr
      rw [ind_neg (not_not.2 a), zero_add, b]
    · obtain ⟨nb, rfl⟩ : ∃ nb, x = .more nb := by simpa using calm
      exact sound_more C k G D inv nb rfl
theorem calls_erase {p : Run} {m} (h : Law.Calls (onBelow Signer.Call.isOra) p m) : Law.Calls Signer.Call.isOra (erase p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih => rcases y with x | d; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ih () (h.2 ())]
theorem late_true {n m : ℕ} (few : Law.Calls (onBelow Signer.Call.isOra) p m) {s : Fifth.Late} (inv : Fifth.Sound n m (.start, s)) :
    ahead C k G (Fifth.kept C k G true D) p s.streams ≤
      ahead C k G (deferred C k G true D) p s + C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384) := by
  induction p generalizing m s with
  | ret o => exact (val_ret ..).trans_le zero_le
  | draw q f ih =>
    refine (val_draw ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (val_draw ..)).symm)
    exact (mean_mono _ fun b hb => ih b (few b hb) inv).trans_eq (mean_add_const ..)
  | ask y f ih =>
    have less {j : ℕ} : Fifth.Sound n (m - j) (.start, s) := ⟨inv.1, inv.2.imp fun _ u => ⟨u.1, by have := u.2; omega⟩⟩
    rcases y with x | d
    swap
    · rw [ahead_change, ahead_change, ← mean_add_const]
      exact mean_mono _ fun Γ _ => rest_true C (turned k d Γ) G D (calls_erase (few.2 ())) less
    rw [ahead_ask, ahead_ask]
    rcases x with ((y | ⟨id, p, r⟩) | c) | x | x
    · simp only [before, mean_lawWith_pure]; exact ih _ (few.2 _) less
    rotate_left
    iterate 3 (simp only [before, mean_lawWith_pure]; exact ih _ (few.2 _) less)
    have e := sound_step C k G D inv (.ora (.inl (.last id p r))) nofun few.1
    rw [step_last] at e
    simp only [before, lawWith_call, Fifth.kept, deferred, peek_look, mean_map] at e ⊢
    rw [← mean_add_const]
    exact mean_mono _ fun y hy => ih _ (few.2 _) (e _ ((PMF.mem_support_map_iff ..).2
      ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, rfl⟩)).1

/-! ## The hop -/
theorem real_le {n : ℕ} (sized : Sized C) (few : Calls B n) : (tried C (probe C true) ()).chance B ≤
    (Lock.problem (2 ^ C.bits) true).chance (fun _ => (toLast C).run B ()) + (n + 2 ^ 67) / 2 ^ 320 := by
  obtain ⟨p, e, hp⟩ := probe_eq C B true
  obtain ⟨p', e', hp'⟩ := solver_run C B true
  rw [e, e']
  refine lazy_add p p' _ (by positivity) fun G => ?_
  rw [hp, hp', games_eq, ← mean_add_const]
  refine mean_mono _ fun D _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun k _ => (late_true C k G D _ (n := n) (few _) (s := ⟨fun _ => none, fun _ => none⟩)
    ⟨⟨fun _ h => (nomatch h), List.nodup_nil, fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h),
      fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩, ∅, ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩, by simp⟩).trans ?_
  rw [solver_eq]
  refine add_le_add le_rfl ?_
  have b : (C.blocks : ℝ) ≤ 2 ^ 64 := by exact_mod_cast sized.blocks
  have e : (C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384) : ℝ≥0∞) = .ofReal (C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384) : ℝ) ≤ 2 ^ 64 * ((n + 2 ^ 67) / 2 ^ 384) := by
        push_cast; gcongr; exact b.trans (by norm_num)
    _ = (n + 2 ^ 67) / 2 ^ 320 := by rw [show (2 : ℝ) ^ 384 = 2 ^ 64 * 2 ^ 320 by rw [← pow_add]]; field_simp
theorem uniform_le (sized : Sized C) : (Lock.problem (2 ^ C.bits) false).chance (fun _ => (toLast C).run B ()) ≤
    (tried C (probe C false) ()).chance B := by
  obtain ⟨p, e, hp⟩ := probe_eq C B false
  obtain ⟨p', e', hp'⟩ := solver_run C B false
  rw [e, e']
  refine (lazy_add p' p 0 le_rfl fun G => ?_).trans_eq (add_zero _)
  rw [hp, hp', games_eq, ENNReal.ofReal_zero, add_zero]
  refine le_of_eq (congrArg _ (funext fun D => congrArg _ (funext fun k => ?_)))
  rw [solver_eq, ← late_false C k G D _ (by rw [sized.bits]; norm_num)]
  rfl
theorem locks_le {lock lock' : Holder → (x : Close) → Try → Unit → Held → Prog Inner Inner.Ans (x.Symbols × Unit)}
    (e : ∀ g k x d s h, fixed g (lock k x d s h) = fixed g (lock' k x d s h)) :
    (tried C (fun k => shaped C k call Fifth.direct (fresh C named) (lock k)) ()).chance B ≤
      (tried C (fun k => shaped C k call Fifth.direct (fresh C named) (lock' k)) ()).chance B := by
  refine Each.tried_le C (fun _ _ => rfl) (fun _ _ => rfl) (fun g k q => le_of_eq ?_) B
  refine congrArg (val · _ q _) (funext₂ fun x ⟨t, s⟩ => ?_)
  rcases x with z | nb | (x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x)
  any_goals rfl
  cases hs : t.stage x.τ with
  | told μ d =>
    rw [serve_told C k _ _ _ _ hs, serve_told C k _ _ _ _ hs]
    simp only [closing]
    cases d.held with
    | none => rfl
    | some a =>
      by_cases ag : x.agreed
      · simp only [Option.elim, if_pos ag, fixed_map, fixed_bind, e]
      · simp only [Option.elim, if_neg ag]
  | _ => simp only [Signer.Code.serve, hs]
theorem whole_le : (tried C (whole C) ()).chance B ≤ (tried C (probe C true) ()).chance B := by
  unfold probe
  rw [noting_unit]
  refine locks_le C B (lock := fun k x d s h => (·, s) <$> fullLock C k call x d h d.uk) fun g k x d s h => ?_
  simp only [fullLock, matrices, probeLock, fixed_map, fixed_bind, fixed_cells, PMF.pure_bind, fixed_pure, Fifth.fixed_sample]
  split_ifs with c
  · simp only [fixed_bind, fixed_map, Fifth.fixed_sample, call, fixed, PMF.pure_bind, led, if_true]
  · simp only [fixed_map, Fifth.fixed_sample, call, fixed, PMF.pure_bind, lastTerm_open _ x d h _ c, add_zero]
theorem le_lastless : (tried C (probe C false) ()).chance B ≤ (tried C (lastless C) ()).chance B := by
  unfold probe
  rw [noting_unit]
  refine locks_le C B (lock' := fun k x d s h => (·, s) <$> digitsLock C k x d h d.uk) fun g k x d s h => ?_
  simp only [digitsLock, probeLock, fixed_map, fixed_bind, fixed_cells, PMF.pure_bind]
  split_ifs with c
  · simp only [fixed_bind, fixed_map, Fifth.fixed_sample, call, fixed, PMF.pure_bind, led, Bool.false_eq_true, if_false]
  · simp only [fixed_map, fixed_bind, fixed_cells, Fifth.fixed_sample, PMF.pure_bind]
end Final
theorem last_holds : Last := fun C B n sized few => by
  have a := Final.whole_le C B
  have b := Final.real_le C B sized few
  have c := Final.uniform_le C B sized
  have d := Final.le_lastless C B
  have e := le_abs_self ((Lock.problem (2 ^ C.bits) true).chance (fun _ => (toLast C).run B ()) -
    (Lock.problem (2 ^ C.bits) false).chance fun _ => (toLast C).run B ())
  unfold Lock.advantage
  generalize ((n : ℝ) + 2 ^ 67) / 2 ^ 320 = ε at b ⊢
  linarith
end Graupel.Flat.Tamper
