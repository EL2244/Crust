import Graupel.Flat.Proof.Ending.Route
/-! # Flat Graupel: the forger's code over the box, at a fixed table -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Common.Hop.Redraw (write)
open Graupel.Proof.Sign (Caps Cover Held values Yields Valid ballsOf short yields_balls yields_digest put_ne)
open Graupel.Proof.Sign.Table (via_digest)
open Graupel.Proof.Signer.W.Chain.Dither (writes_at writes_off sorted_injective)
open Graupel.Proof.Hops.Core (muOf length_muOf support_fixed avg_bind' avg_mul)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Graupel.Rejection (Outcome Answer idealBlock valueDistribution acceptRate)
open Graupel.LastMessage (most erase)
open Graupel.LastMessage.End (Won tested vis yields_tested)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {α β δ σ : Type} (C : Caps)

/-! ## The forger's code at a fixed table -/
abbrev forger (k : Plain) : InCode PlainBlock Cover := sparing C k.1 call k.2
/-- An attempt that was rejected ahead and waits for its opening. -/
def pending (τ : Name) : Try := { τ := τ, gk := 0, written := false }
/-- What an attempt that was rejected ahead keeps. -/
def rejecting (p : Option Pick) : PMF (Option Held) :=
  p.elim (.pure none) fun c => valueDistribution.map fun l => some (c.1, ⟨0, l, fun _ => false⟩, 0)
section
variable (G : Answers) (k : Plain)
theorem seen_look (s T : Cover) : seen (look G T) s = seen G (vis (s, T)) := funext fun y => by
  unfold seen vis; dsimp only; cases s y <;> rfl
theorem look_look (s T : Cover) : look (look G T) s = look G (vis (s, T)) := funext fun z => by
  rcases z with (y | _) | _
  exacts [congrFun (seen_look G s T) y, rfl, rfl]
theorem look_none : look G (fun _ => none) = G := funext fun z => by rcases z with (y | _) | _ <;> rfl
theorem forger_fixes (x b set) : fixed G ((forger C k).fixes x b set) = (Rejection.coin most).bind fun d =>
    if d then fixed G ((shooting C (outcome k.2 true) k.1).fixes x b set) else (unif _).map (·, pending x.τ) :=
  congrArg (PMF.bind _) (funext fun d => by cases d <;> rfl)
theorem fixed_unmarked (d μ W set gk) : fixed G (unmarked k call d μ W set gk) =
    let y := points k.1 μ W gk; let o j := truth G (y j)
    (rejecting (pickOf (seen G set) o)).map fun h =>
      (gk, { d with gk := gk, values := o, μ := μ, W := W, held := h }, erase set y) := by
  refine (Yields.each (α := Out) (fun j => Yields.call G (.inl (.H (points k.1 μ W gk j)))) _).trans
    ((yields_first (yields_seen G set) _ _).trans ((fixed_map ..).trans (congrArg _ ?_)))
  show fixed G (Option.elim (pickOf (seen G set) fun j => truth G (points k.1 μ W gk j)) _ _) = _
  unfold rejecting
  generalize pickOf _ _ = c
  cases c <;> rfl
theorem unmarked_erases {Q : Type} {R : Q → Type} (up : (z : Inner) → Prog Q R z.Ans) (d μ W set gk) (P : Cover → Prop)
    (h : P (erase set (points k.1 μ W gk))) : Leaves (fun r => P r.2.2) (unmarked k up d μ W set gk) := by
  unfold unmarked
  refine leaves_bind (p := each 16 _) (leaves_true _) fun o _ => leaves_bind (p := firstPick _ o) (leaves_true _) fun c _ => ?_
  cases c
  exacts [h, fun _ => h]
theorem forger_opens (d μ W s) : (forger C k).opens d μ W s = if d.written then
    pure (d.gk, { d with μ := μ, W := W }, s.put (points k.1 μ W d.gk) d.values)
    else sample gateKeys >>= unmarked k call d μ W s := rfl
attribute [local irreducible] unmarked in
theorem opens_shaped {s : Cover} (h : Shaped s) (d) {μ : Bytes} (l : μ.length = 64) (W) :
    Leaves (fun r => Shaped r.2.2) ((forger C k).opens d μ W s) := by
  rw [forger_opens]; split_ifs
  · exact (h.put k.1 l W d.gk d.values :)
  · exact leaves_bind (leaves_true _) fun gk _ => unmarked_erases k _ d μ W s gk Shaped (h.erase _)
theorem forger_shaped (x) (t : Tries PlainBlock Try) (s : Cover) (h : Shaped s) :
    ∀ r ∈ (answers C G k (forger C k) x (t, s)).support, Shaped r.2.2 := by
  unfold answers
  cases view C t x with
  | ora z => exact support_fixed G (leaves_fmap (leaves_map _ fun _ => h))
  | more nb =>
    rw [serve_more]
    refine support_fixed G (leaves_fmap ?_)
    show Leaves _ (fresh C (fun _ => idealBlock) nb _ s)
    unfold fresh; split_ifs
    exacts [fun _ => leaves_map _ fun _ => h, h]
  | fix x b e => rw [serve_fix _ _ _ _ e]; exact support_fixed G (leaves_map _ fun _ => h)
  | opens τ msg W d e =>
    rw [serve_opens _ _ _ _ e, yields_digest (hash := (forger C k).hash s) (yields_seen G s)]
    exact support_fixed G (leaves_fmap (opens_shaped C k h d (length_muOf ..) W))
  | tell τ y μ d e f => rw [serve_tell _ _ _ _ e f]; exact support_fixed G (leaves_map _ fun _ => h)
  | close x μ d e =>
    rw [serve_close _ _ _ _ e]
    have c (p : Held → PMF x.Symbols) (m) : Leaves (fun r => Shaped r.2)
        (closing C x d (fun h => (·, s) <$> sample (p h)) m s : Prog Inner Inner.Ans _) := by
      unfold closing; cases d.held
      · exact h
      · simp only [Option.elim]; split_ifs
        exacts [fun _ _ => h, fun _ => h]
    refine support_fixed G (leaves_fmap ?_)
    show Leaves _ (unlocked C _ _ x d s)
    unfold unlocked; split_ifs
    exacts [fun uk => c (fun _ => _) _, c (fun _ => _) _]
  | refused u e => rw [serve_refused _ _ _ _ e]; exact support_fixed G (p := pure _) h
end
/-- The count of attempts that wait for their opening grows no faster than the count of used positions. -/
theorem serve_room {Q Z γ ρ : Type} {R : Q → Type} {V : Z → Type} (c : Code R V β γ ρ Try σ) (pk x) (t : Tries β Try) (s : σ) :
    Leaves (fun r => load isFixed r.2.1 + t.used.length ≤ load isFixed t + r.2.1.used.length ∧
      (t.used.length ≤ C.tries → r.2.1.used.length ≤ C.tries)) (c.serve C pk x (t, s)) := by
  have put (τ a) (h : isFixed a = 0) : load isFixed (t.put τ a) + t.used.length ≤ load isFixed t + t.used.length := by
    have := load_put isFixed t τ a; omega
  cases view C t x with
  | ora z => exact leaves_map _ fun _ => ⟨le_rfl, id⟩
  | more nb => rw [serve_more]; exact leaves_map _ fun r => by cases r <;> exact ⟨le_rfl, id⟩
  | fix x b e =>
    rw [serve_fix _ _ _ _ e]
    refine leaves_map _ fun r => ⟨?_, fun _ => e.2.2.2⟩
    have := load_put isFixed t x.τ (.fixed r.2)
    show load isFixed (t.put x.τ (.fixed r.2)) + _ ≤ _ + (t.used.length + 1)
    simp only [isFixed] at this ⊢; omega
  | opens τ msg W d e =>
    rw [serve_opens _ _ _ _ e]; exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨put _ _ rfl, id⟩
  | tell τ y μ d e f => rw [serve_tell _ _ _ _ e f]; exact leaves_map _ fun r => ⟨put _ _ (by cases r <;> rfl), id⟩
  | close x μ d e => rw [serve_close _ _ _ _ e]; exact leaves_map _ fun _ => ⟨put _ _ rfl, id⟩
  | refused u e => rw [serve_refused _ _ _ _ e]; exact ⟨le_rfl, id⟩

/-! ## Over the box -/
variable (g : Tables) (new : Bool)
theorem yields_ask (t z) : Yields (down (α := δ) C g new t) (asking z) (look (merged g) t.2 z) := fun k => by
  rcases z with (y | _) | _ <;> exact PMF.pure_bind ..
theorem down_of {t} {p : Prog Below Below.Ans α} {a} (h : Yields (down (α := α) C g new t) p a) :
    down C g new t p = .pure (a, t) := (congrArg _ (bind_pure p).symm).trans (h pure)
theorem down_via (t) (p : Prog Inner Inner.Ans α) :
    down C g new t (p.via asking) = (fixed (look (merged g) t.2) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (yields_ask C g new t z _).trans (ih _)
theorem yields_boxed (t : ℕ × Cover) (s y) :
    Yields (down (α := δ) C g new t) (read asking s y) (seen (merged g) (vis (s, t.2)) y) :=
  seen_look (merged g) s t.2 ▸ yields_read (yields_ask C g new t) s y
theorem down_listed (spread : Spread) {P : Given} (part : Parting P.wMatrix) (μ W) {n : ℕ} (h : n < C.tries) (T : Cover) :
    down C g new (n, T) (drawn (listed P μ W)) = gateKeys.bind fun gk => values.map fun o =>
      (gk, n + 1, if new then T.put (points P μ W gk) o else T) := by
  refine (with_map ..).trans ((congrArg _ ((with_call ..).trans (if_pos ⟨h, room spread part μ W⟩))).trans ?_)
  simp only [PMF.map_bind, listed, PMF.bind_map, comp_def, PMF.map_comp]
  exact congrArg _ (funext fun gk => Proof.Sign.SetAt.unif_put T _ fun T' => (gk, n + 1, if new then T' else T))
variable (k : Plain)
/-- The call opens no attempt that was rejected ahead. -/
def Calm (t : Tries PlainBlock Try) (x : Call Inner (Fin 8)) : Prop :=
  ∀ τ msg W d, x = .use (.opens τ msg W) → t.stage τ = .fixed d → d.written = true
theorem calm_or (t : Tries PlainBlock Try) (x) : Calm t x ∨
    ∃ τ msg W d, x = .use (.opens τ msg W) ∧ t.stage τ = .fixed d ∧ d.written = false := by
  refine or_iff_not_imp_left.2 fun h => ?_
  simpa only [Calm, not_forall, Bool.not_eq_true, exists_prop] using h
theorem boxing_calm {t x} (h : Calm t x) (s) :
    (boxing C k).serve C k.1.pk x (t, s) = ((forger C k).serve C k.1.pk x (t, s)).via asking := by
  rw [via_code, routed_sparing, call_via]
  cases view C t x with
  | ora z => rfl
  | more nb => rfl
  | fix x b e => rw [serve_fix _ _ _ _ e, serve_fix _ _ _ _ e]; rfl
  | opens τ msg W d e =>
    rw [serve_opens _ _ _ _ e, serve_opens _ _ _ _ e]
    exact congrArg _ (funext fun μ => congrArg _ ((if_pos (h τ msg W d rfl e)).trans (if_pos (h τ msg W d rfl e)).symm))
  | tell τ y μ d e f => rw [serve_tell _ _ _ _ e f, serve_tell _ _ _ _ e f]; rfl
  | close x μ d e => rw [serve_close _ _ _ _ e, serve_close _ _ _ _ e]; rfl
  | refused u e => rw [serve_refused _ _ _ _ e, serve_refused _ _ _ _ e]
theorem late_calm {t x} (h : Calm t x) (s u) : late C g new k x ((t, s), u) =
    (answers C (look (merged g) u.2) k (forger C k) x (t, s)).map fun r => (r.1, r.2, u) := by
  rw [late, boxing_calm C k h, down_via, PMF.map_comp]; rfl
theorem late_opens (spread : Spread) (part : Parting k.1.wMatrix) {t : Tries PlainBlock Try} {τ d} (e : t.stage τ = .fixed d)
    (w : d.written = false) (msg W s) {n : ℕ} (h : n < C.tries) (T : Cover) :
    late C g new k (.use (.opens τ msg W)) ((t, s), n, T) = let μ := muOf (seen (merged g) (vis (s, T))) k.1.pk msg
      gateKeys.bind fun gk => values.bind fun o => let T' := if new then T.put (points k.1 μ W gk) o else T
        (fixed (look (merged g) T') (unmarked k call d μ W s gk)).map fun r =>
          (some r.1, (t.put τ (.opened μ r.2.1), r.2.2), n + 1, T') := by
  have u (μ gk) := via_unmarked call asking k d μ W s gk
  rw [call_via] at u
  have o (μ) : (boxing C k).opens d μ W s = drawn (listed k.1 μ W) >>= unmarked k asking d μ W s := if_neg (by simp [w])
  rw [late, serve_opens _ _ _ _ e]
  refine (congrArg _ (yields_digest (hash := (boxing C k).hash s) (yields_boxed C g new (n, T) s) _ _ _)).trans ?_
  dsimp only
  rw [o]
  refine (congrArg _ ((with_map ..).trans (congrArg _ ((with_bind ..).trans
    (congrArg (PMF.bind · _) (down_listed C g new spread part _ W h T)))))).trans ?_
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def, ← u]
  refine congrArg _ (funext fun gk => congrArg _ (funext fun o => ?_))
  rw [show lawWith (low C g new) _ _ = _ from down_via C g new _ _, PMF.map_comp, PMF.map_comp]; rfl
theorem Room.lt {t : Tries PlainBlock Try} {s n T τ d} (h : Room C ((t, s), n, T)) (e : t.stage τ = .fixed d) :
    n < C.tries ∧ ∀ a s' T', isFixed a = 0 → Room C ((t.put τ a, s'), n + 1, T') := by
  have := load_put isFixed t τ .over
  have a := h.1; have b := h.2
  rw [e] at this; simp only [isFixed] at this a b
  refine ⟨by omega, fun x s' T' z => ⟨?_, b⟩⟩
  have := load_put isFixed t τ x
  rw [e, z] at this; simp only [isFixed] at this
  show n + 1 + load isFixed (t.put τ x) ≤ t.used.length
  omega
/-- What each state of a run over the box meets. -/
def Tidy (s : Late) : Prop := Room C s ∧ Shaped s.1.2 ∧ Shaped s.2.2
theorem tidy_onset : Tidy C onset :=
  ⟨⟨(Nat.zero_add _).trans_le (load_start _ rfl).le, Nat.zero_le _⟩, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
theorem Shaped.vis {s T : Cover} (h : Shaped s) (h' : Shaped T) : Shaped (vis (s, T)) := fun y u => by
  by_cases e : s y = none
  · exact h' y fun e' => u (by simp only [LastMessage.End.vis, e, e', Option.or_none])
  · exact h y e
theorem shaped_look {G : Answers} {T : Cover} (y) : truth (look G T) y = seen G T y := rfl
theorem late_tidy (spread : Spread) (part : Parting k.1.wMatrix) (x s) (h : Tidy C s) :
    ∀ r ∈ (late C g new k x s).support, Tidy C r.2 := by
  obtain ⟨⟨t, s⟩, n, T⟩ := s
  intro r hr
  rcases calm_or t x with c | ⟨τ, msg, W, d, rfl, e, w⟩
  · rw [late_calm C g new k c] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, b⟩ := support_fixed _ (serve_room C (forger C k) k.1.pk x t s) y hy
    have c := h.1.1
    exact ⟨⟨by dsimp only at a c ⊢; omega, b h.1.2⟩, forger_shaped C _ k x t s h.2.1 y hy, h.2.2⟩
  · rw [late_opens C g new k spread part e w msg W s (h.1.lt C e).1] at hr
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, fixed_unmarked] at hr
    obtain ⟨gk, -, o, -, _, ⟨y, -, rfl⟩, rfl⟩ := hr
    refine ⟨(h.1.lt C e).2 _ _ _ rfl, h.2.1.erase _, ?_⟩
    dsimp only; split_ifs
    exacts [h.2.2.put k.1 (length_muOf ..) _ _ _, h.2.2]
end Graupel.Flat.Signer.End
