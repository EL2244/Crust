import Graupel.Proof.LastMessage.EndSplit
import Graupel.Statement.LastMessage.Base
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Proof.Signer Graupel.Rejection
/-! # Graupel: the advance coin of an attempt stays unseen until its lock is called

A forgery at a point that an attempt wrote last, with no call of that attempt's lock, is about as likely for each value
of the attempt's advance coin as the coin itself. -/
noncomputable section
namespace Graupel.LastMessage.End
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add muOf)
open scoped ENNReal
attribute [local irreducible] least offsetPoint firstGood
variable (C : Caps) (E : Engine) (G : (z : Sign.Inner) → z.Ans) (k : Sign.Plain)

/-! ## The game with the last writer of each point and the record of calls -/
abbrev Owners := Bytes → Option Name
def Owners.put (w : Owners) (y : Fin 16 → Bytes) (τ : Name) : Owners := fun z => if ∃ j, y j = z then some τ else w z
def owning (s : Board E) (w : Owners) : (x : Sign.Call Sign.Inner (Fin 8)) → InReply x → Owners
  | .use (.moment y), some v => y.m.elim w fun m => w.put (y.cells k.pk.A (muOf (seen G (vis s.2)) k.pk m) v.1) y.τ
  | _, _ => w
abbrev Full := Board E × Owners × Record
def watched (x : Sign.Call Sign.Inner (Fin 8)) (s : Full E) : PMF (InReply x × Full E) :=
  (answers C E G k true x s.1).map fun r => (r.1, r.2, owning E G k s.1 s.2.1 x r.1, s.2.2.note x)
theorem watched_moves (x s) : ∀ r ∈ (watched C E G k x s).support, r.2.2.2 = s.2.2.note x ∧
    (∀ τ, s.1.1.stage τ ≠ .new → r.2.1.1.stage τ ≠ .new) ∧
    ((r.2.1.1.mus = s.1.1.mus ∧ r.2.1.2 = s.1.2 ∧ r.2.2.1 = s.2.1) ∨ ∃ y m w o d b, x = .use (.moment y) ∧ y.m = some m ∧
      Ready C y s.1.1 b ∧ let mu := muOf (seen G (vis s.1.2)) k.pk m; let c := y.cells k.pk.A mu w
      r.2.1.1.mus = mu :: s.1.1.mus ∧ r.2.1.2 = moved d s.1.2 c o ∧ r.2.2.1 = s.2.1.put c y.τ) := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
  obtain ⟨old, ⟨a, b, c⟩ | ⟨y, m, w, l, o, rfl, e, h, ⟨b, ready⟩, a, c⟩⟩ := answers_moves C E G k true x s.1 r hr
  · refine ⟨rfl, old, .inl ⟨a, b, ?_⟩⟩
    rcases x with _ | _ | y | _ <;> try rfl
    obtain ⟨_ | v, _⟩ := r
    · rfl
    · rcases c y rfl with e | e
      · simp only [owning, e, Option.elim]
      · cases e
  · have h := eq_of_heq h
    have o' : owning E G k s.1 s.2.1 (.use (.moment y)) r.1 =
        s.2.1.put (y.cells k.pk.A (muOf (seen G (vis s.1.2)) k.pk m) w) y.τ := by simp only [h, owning, e, Option.elim]
    rcases c with c | c
    exacts [⟨rfl, old, .inr ⟨y, m, w, o, true, b, rfl, e, ready, a, c, o'⟩⟩, ⟨rfl, old, .inr ⟨y, m, w, o, false, b, rfl, e, ready, a, c, o'⟩⟩]
theorem avg_opened {x : Open} {b m} (s : Full E) (h : Ready C x s.1.1 b) (e : x.m = some m) (F) :
    avg (watched C E G k (.use (.moment x)) s) F = let v := seen G (vis s.1.2); let mu := muOf v k.pk m
      avg (Figures.coin most) fun d => avg values fun o => avg (after k.pk.A k.T o (ballsOf v o) (outcome E k x b d)) fun r =>
        F (some (r.1, r.2.map (·.2.1.v)), (s.1.1.opened x mu r.2, moved d s.1.2 (x.cells k.pk.A mu r.1) o),
          s.2.1.put (x.cells k.pk.A mu r.1) x.τ, s.2.2.note (.use (.moment x) : Sign.Call Sign.Inner (Fin 8))) := by
  obtain ⟨⟨t, s⟩, w⟩ := s
  rw [watched, answers, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E true k).hash s) (yields_vis _ _), fixed_bind,
    fixed_twin]
  simp only [Core.avg_map, avg_bind', opening, fixed_pure, avg_pure, owning, e, Option.elim]
theorem moved_off {d s y o z} (h : ¬ ∃ j, y j = z) (e : s.1 z = none) : (moved d s y o).1 z = none := by
  cases d
  · exact (if_neg h).trans e
  · exact (W.Chain.Dither.writes_off (y := y) o _ (fun j _ e => h ⟨j, e⟩) s.1).trans e
theorem locked_note {τ} {s : Record} (x : Sign.Call Sign.Inner (Fin 8)) (h : τ ∈ s.locked) : τ ∈ (s.note x).locked := by
  rcases x with _ | _ | _ | _
  exacts [h, h, h, List.mem_cons_of_mem _ h]

/-! ## Events -/
def event (P : Full E → Bytes → Prop) (o : Output) (s : Full E) : ℝ≥0∞ :=
  if Won (seen G (vis s.1.2)) k.pk s.1.1.mus (P s) o then 1 else 0
/-- The try τ wrote the point last, with the advance coin d, and its lock was not called. -/
def hit (τ : Name) (d : Bool) := event E G k fun s z => s.2.1 z = some τ ∧ τ ∉ s.2.2.locked ∧ (s.1.2.1 z).isSome = d
variable {E G k}
theorem event_zero {P o s} (h : ∀ z, ¬ P s z) : event E G k P o s = 0 := if_neg fun ⟨_, _, u⟩ => h _ u.2.2
variable (E G k) (τ : Name)
theorem hit_locked (d p s) (h : τ ∈ s.2.2.locked) : val (watched C E G k) (hit E G k τ d) p s = 0 :=
  SetAt.val_dead (fun s : Full E => τ ∉ s.2.2.locked) (fun x s h r hr => not_not.2 ((watched_moves C E G k x s r hr).1 ▸
    locked_note x (not_not.1 h))) (fun _ _ h => event_zero fun _ u => h u.2.1) p s (not_not.2 h)
theorem hit_blank (p s) (old : s.1.1.stage τ ≠ .new) (h : ∀ z, s.2.1 z = some τ → s.1.2.1 z = none) :
    val (watched C E G k) (hit E G k τ true) p s = 0 := by
  refine SetAt.val_dead (fun s : Full E => ¬ (s.1.1.stage τ ≠ .new ∧ ∀ z, s.2.1 z = some τ → s.1.2.1 z = none))
    (fun x s h r hr => not_not.2 ?_) (fun _ _ h => event_zero fun z u => ?_) p s (not_not.2 ⟨old, h⟩)
  · obtain ⟨old, h⟩ := not_not.1 h
    obtain ⟨-, a, ⟨-, b, c⟩ | ⟨y, m, w, o, d, b, rfl, -, ready, -, e, e'⟩⟩ := watched_moves C E G k x s r hr
    · exact ⟨a τ old, b ▸ c ▸ h⟩
    · refine ⟨a τ old, fun z u => ?_⟩
      rw [e'] at u; rw [e]; unfold Owners.put at u
      split_ifs at u with c
      · cases u; exact (old ready.2.1).elim
      · exact moved_off c (h z u)
  · have := u.2.2; rw [(not_not.1 h).2 z u.1] at this; cases this

/-! ## Two states that differ in the coin of τ alone -/
variable {E} in
structure Twin (s s' : Full E) : Prop where
  (blocks : s.1.1.blocks = s'.1.1.blocks) (used : s.1.1.used = s'.1.1.used) (mus : s.1.1.mus = s'.1.1.mus)
  (stage : ∀ τ', τ' ≠ τ → s.1.1.stage τ' = s'.1.1.stage τ') (old : s.1.1.stage τ ≠ .new) (old' : s'.1.1.stage τ ≠ .new)
  (seen : vis s.1.2 = vis s'.1.2) (ghost : s.2 = s'.2) (flag : ∀ z, s.2.1 z = some τ → s'.1.2.1 z = none)
theorem twin_step (x) (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ) (s s' : Full E) (F F') (h : Twin τ s s')
    (u : ∀ r t t', Twin τ t t' → F (r, t) ≤ F' (r, t')) : avg (watched C E G k x s) F ≤ avg (watched C E G k x s') F' := by
  obtain ⟨⟨t, s⟩, w⟩ := s; obtain ⟨⟨t', s'⟩, _⟩ := s'
  obtain ⟨hb, hu, hm, hs, old, old', hv, rfl, flag⟩ := h
  dsimp only at hb hu hm hs old old' hv flag
  have same (q) : Twin τ ((t, s), w.1, q) ((t', s'), w.1, q) := ⟨hb, hu, hm, hs, old, old', hv, rfl, flag⟩
  have put {τ'} (a) (τ'') (n : τ'' ≠ τ) : update t.stage τ' a τ'' = update t'.stage τ' a τ'' := by
    by_cases e : τ'' = τ'
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, hs _ n]
  rcases x with z | nb | x | x
  · simp only [watched, answers, serve_ora, fixed_map, Core.avg_map, twin, hv]
    exact avg_le_avg fun r _ => u _ _ _ (same _)
  · simp only [watched, answers, serve_more, fixed_map, Core.avg_map, twin, ← hb]
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.avg_map]
      exact avg_le_avg fun r _ => u _ _ _ ⟨congrArg (· ++ _) hb, hu, hm, hs, old, old', hv, rfl, flag⟩
    · simp only [fixed_pure, avg_pure]; exact u _ _ _ (same _)
  · by_cases ready : ∃ b, Ready C x t b
    · obtain ⟨b, r⟩ := ready
      have n : x.τ ≠ τ := fun e => old (e ▸ r.2.1)
      have r' : Ready C x t' b := ⟨hb ▸ r.1, hs _ n ▸ r.2.1, hu ▸ r.2.2⟩
      cases m : x.m with
      | none =>
        simp only [watched, answers, serve_split _ _ _ _ r m, serve_split _ _ _ _ r' m, fixed_map, Core.avg_map, twin,
          owning, m, Option.elim]
        exact avg_le_avg fun _ _ => u _ _ _ ⟨hb, congrArg (_ :: ·) hu, hm, put _, update_ne nofun old, update_ne nofun old', hv,
          rfl, flag⟩
      | some m' =>
        rw [avg_opened C E G k ((t, s), w) r m, avg_opened C E G k ((t', s'), w) r' m]
        simp only [← hv]
        refine avg_le_avg fun d _ => avg_le_avg fun o _ => avg_le_avg fun y _ => u _ _ _ ⟨hb, congrArg (_ :: ·) hu,
          congrArg (_ :: ·) hm, put _, update_ne (staged_ne _) old, update_ne (staged_ne _) old', ?_, rfl, fun z e => ?_⟩
        · rw [vis_moved, vis_moved, hv]
        · unfold Owners.put at e; dsimp only at e
          split_ifs at e with c
          · cases e; exact (n rfl).elim
          · exact moved_off c (flag z e)
    · have no : ∀ b, ¬ Ready C x t' b := fun b r => ready ⟨b, hb ▸ r.1, hs _ (fun e => old' (e ▸ r.2.1)) ▸ r.2.1, hu ▸ r.2.2⟩
      simp only [watched, answers, serve_refused _ _ _ _ (not_exists.1 ready), serve_refused _ _ _ _ no, fixed_pure,
        Core.avg_map, avg_pure]
      exact u _ _ _ (same _)
  · have e := hs _ (hx x rfl)
    by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, r⟩ := r
      simp only [watched, answers, serve_lock _ _ _ _ r, serve_lock _ _ _ _ (e ▸ r), fixed_map, Core.avg_map]
      exact avg_le_avg fun _ _ => u _ _ _ ⟨hb, hu, hm, put _, update_ne nofun old, update_ne nofun old', hv, rfl, flag⟩
    · have r' (n a z) : t.stage x.τ ≠ .ready n a z := fun c => r ⟨n, a, z, c⟩
      simp only [watched, answers, serve_locked _ _ _ _ r', serve_locked (t := t') _ _ _ _ (e ▸ r'), fixed_pure,
        Core.avg_map, avg_pure]
      exact u _ _ _ (same _)
theorem twin_le (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Output) : ∀ s s', Twin τ s s' →
    val (watched C E G k) (hit E G k τ true) p s ≤ val (watched C E G k) (hit E G k τ false) p s' := by
  induction p with
  | ret o =>
    intro s s' h
    rw [val_ret, val_ret, hit, hit, event, event, ← h.seen, ← h.mus, ← h.ghost]
    split_ifs with a b
    exacts [le_rfl, (b (a.imp fun f u => ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, by rw [h.flag _ u.2.2.2.1]; rfl⟩)).elim,
      zero_le, le_rfl]
  | draw q f ih => intro s s' h; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s s' h
  | ask x f ih =>
    intro s s' h
    rw [val_ask, val_ask]
    by_cases hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ
    · exact twin_step C E G k τ x hx s s' _ _ h fun r t t' => ih r t t'
    · obtain ⟨y, rfl, e⟩ : ∃ y, x = .use (.lock y) ∧ y.τ = τ := by simpa using hx
      refine ((avg_le_avg fun r hr => (hit_locked C E G k τ _ _ _ ?_).le).trans (avg_const ..).le).trans zero_le
      rw [(watched_moves C E G k _ s r hr).1, ← e]; exact List.mem_cons_self

/-! ## One try -/
theorem after_le (smooth : Smooth k.pk.A) (x : Open) (b o c) {F F' : Vec 6 Fq × Option Held → ℝ≥0∞}
    (h : ∀ w a a', a.map (·.2.1.v) = a'.map (·.2.1.v) → F (w, a) ≤ F' (w, a')) :
    avg (after k.pk.A k.T o c (outcome E k x b true)) F ≤
      .ofReal phi * .ofReal phi * avg (after k.pk.A k.T o c (outcome E k x b false)) F' := by
  have one : 1 ≤ ENNReal.ofReal phi * .ofReal phi :=
    one_le_mul_of_one_le_of_one_le (ENNReal.one_le_ofReal.2 one_le_phi) (ENNReal.one_le_ofReal.2 one_le_phi)
  unfold after
  cases firstGood c with
  | none =>
    simp only [Option.elim, Core.avg_map]
    exact (avg_le_avg fun w _ => h w none none rfl).trans (le_mul_of_one_le_left' one)
  | some j =>
    simp only [Option.elim, outcome, if_true, Bool.false_eq_true, if_false, kept, avg_bind', Core.avg_map, shownW]
    rw [← avg_mul]
    refine avg_le_avg fun l _ => (avg_le_avg fun acc _ => ?_).trans (avg_const ..).le
    cases acc
    · simp only [Rejection.outcome, Bool.false_eq_true, if_false, law_pure, avg_pure]
      exact (avg_le_avg fun w _ => h w _ _ rfl).trans (le_mul_of_one_le_left' one)
    · simp only [Rejection.outcome, if_true, Core.avg_map, law_pure, avg_pure]
      exact (avg_le_avg fun Z _ => h _ (some (Sign.kept o j (l, some Z))) (some (Sign.kept o j (l, none))) rfl).trans
        (avg_accepted smooth x.wide _ _ fun w => F' (w, some (Sign.kept o j (l, none))))
def odds : ℝ≥0∞ := .ofReal (phi ^ 2 * most / (1 - most))
theorem weigh {x y z w : ℝ≥0∞} (h : x ≤ .ofReal phi * .ofReal phi * w) (h' : y ≤ 0) :
    .ofReal most * x + .ofReal (1 - most) * y ≤ odds * (.ofReal most * z + .ofReal (1 - most) * w) := by
  have a := most_pos; have a' := most_lt; have ph := phi_nonneg
  rw [le_antisymm h' zero_le, mul_zero, add_zero, mul_add]
  refine le_add_left ((mul_le_mul_right h _).trans_eq ?_)
  rw [← mul_assoc, ← mul_assoc odds, odds, ← ENNReal.ofReal_mul ph, ← ENNReal.ofReal_mul a.le,
    ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by linarith)), div_mul_cancel₀ _ (by linarith), sq, mul_comm most]
theorem hit_le (smooth : Smooth k.pk.A) (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Output) : ∀ s, (∀ z, s.2.1 z ≠ some τ) →
    val (watched C E G k) (hit E G k τ true) p s ≤ odds * val (watched C E G k) (hit E G k τ false) p s := by
  induction p with
  | ret o => intro s h; rw [val_ret, hit, event_zero fun z u => h z u.1]; exact zero_le
  | draw q f ih => intro s h; rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s h
  | ask x f ih =>
    intro s h
    rw [val_ask, val_ask]
    by_cases hx : ∃ y b m, x = .use (.moment y) ∧ y.τ = τ ∧ Ready C y s.1.1 b ∧ y.m = some m
    swap
    · rw [← avg_mul]
      refine avg_le_avg fun r hr => ih r.1 r.2 fun z => ?_
      obtain ⟨-, -, ⟨-, -, c⟩ | ⟨y, m, w, o, d, b, rfl, e, ready, -, -, c⟩⟩ := watched_moves C E G k x s r hr
      · exact c ▸ h z
      · rw [c]; unfold Owners.put; split_ifs
        exacts [fun u => hx ⟨y, b, m, rfl, Option.some.inj u, ready, e⟩, h z]
    obtain ⟨y, b, m, rfl, rfl, ready, e⟩ := hx
    have a := most_pos; have a' := most_lt
    have blank {c o z} (u : s.2.1.put c y.τ z = some y.τ) : (moved false s.1.2 c o).1 z = none :=
      if_pos (by_contra fun n => h z ((if_neg n).symm.trans u))
    rw [avg_opened C E G k s ready e, avg_opened C E G k s ready e]
    dsimp only
    rw [avg_coin a.le a'.le, avg_coin a.le a'.le]
    refine weigh ?_ ((avg_le_avg fun o _ => (avg_le_avg fun r _ => (hit_blank C E G k y.τ _ _ ?_ fun z => blank).le).trans
        (avg_const ..).le).trans (avg_const ..).le)
    swap; · exact (update_self ..).trans_ne (staged_ne _)
    rw [← avg_mul]
    refine avg_le_avg fun o _ => after_le E k smooth y b o _ fun w q q' l => ?_
    dsimp only
    rw [l]
    refine twin_le C E G k y.τ _ _ _ ⟨rfl, rfl, rfl, fun τ' n => ?_, ?_, ?_, ?_, rfl, fun z => blank⟩
    · exact (update_of_ne n ..).trans (update_of_ne n ..).symm
    · exact (update_self ..).trans_ne (staged_ne _)
    · exact (update_self ..).trans_ne (staged_ne _)
    · rw [vis_moved, vis_moved]
end Graupel.LastMessage.End
