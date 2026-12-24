import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Move
import Common.Hops.Main
import Common.Tools.Law
import Rime.Proof.Sessions.CountShape
import Rime.Proof.Sessions.Eval
import Rime.Proof.Sessions.HideLaw
import Rime.Turns.Proof.Plan
/-! # Rime in turns: Rime's step at fixed tables, and runs in which one table stays lazy -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
open Rime.Share (Le peek muIn)
section General
variable {Q Q' Z Z' J X Y α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {VJ : J → Type}
theorem fixed_via_eval (t : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed t (p.via r) = fixed (fun z => eval t (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind t (r z) _).trans (by rw [fixed_eval t (hr z), PMF.pure_bind]; exact ih _)
theorem leaves_support (t : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed t p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
/-- Tables that agree at the points that a program calls give one law. -/
theorem fixed_congr {t t' : (z : Z) → V z} {c : Z → Bool} (e : ∀ z, ¬ c z → t z = t' z) {p : Prog Z V α} (h : Law.Calls c p 0) :
    fixed t p = fixed t' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact bind_congr_support _ fun b hb => ih b (h b hb)
  | ask z k ih =>
    have o : ¬ c z := by simpa using h.1
    show fixed t (k (t z)) = fixed t' (k (t' z))
    rw [← e z o]; exact ih _ (by simpa using h.2 _)
theorem law_still {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {t : (z : Z) → V z} {r : (z : Z) → Prog Q R (V z)}
    (e : ∀ z, lawWith h (r z) s = .pure (t z, s)) (p : Prog Z V α) : lawWith h (p.via r) s = (fixed t p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (lawWith_bind (r z) _ s).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem law_then {h : (x : Q) → σ → PMF (R x × σ)} {s s' : σ} {p : Prog Q R α} {a : α} (e : lawWith h p s = .pure (a, s'))
    (f : α → Prog Q R β) : lawWith h (p >>= f) s = lawWith h (f a) s' := by rw [lawWith_seq, e, PMF.pure_bind]
theorem law_then_map {h : (x : Q) → σ → PMF (R x × σ)} {s s' : σ} {p : Prog Q R α} {a : α} (e : lawWith h p s = .pure (a, s'))
    (f : α → β) : lawWith h (f <$> p) s = .pure (f a, s') := by rw [lawWith_map, e, PMF.pure_map]
theorem law_each {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α}
    (e : ∀ j, lawWith h (f j) s = .pure (v j, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun u => PMF.pure (u, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, ih fun j => e j.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (u, s)) (Fin.cons_self_tail v)
theorem law_digest {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {hash : Bytes → Prog Q R Out} {f : Bytes → Out}
    (e : ∀ y, lawWith h (hash y) s = .pure (f y, s)) (k : PK) (msg : Bytes) :
    lawWith h (digest hash k msg) s = .pure (take 64 (f (muIn f k msg)), s) := by
  simp only [digest, lawWith_seq, e, PMF.pure_bind, lawWith_pure, muIn]
variable [Fintype Y] [Nonempty Y]
/-- The tables of the first family are fixed, and the second family is read lazily. -/
def half (t : (j : J) → VJ j) : (c : J ⊕ X) → (X → Option Y) → PMF (Two VJ (fun _ => Y) c × (X → Option Y))
  | .inl j, T => .pure (t j, T)
  | .inr x, T => peek (unif Y) (T x) T fun v => update T x (some v)
theorem fixed_keeps (t : (j : J) → VJ j) (p : Prog (J ⊕ X) (Two VJ fun _ => Y) α) (T : X → Option Y) :
    fixed t (p.serve (keeps fun _ => unif Y) T) = lawWith (half t) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask c k ih =>
    rcases c with j | x
    · exact (ih _ T).trans (PMF.pure_bind (_, T) fun r => lawWith _ (k r.1) r.2).symm
    · show fixed t ((keeps _ (.inr x) T).bind fun r => (k r.1).serve _ r.2) = (half t (.inr x) T).bind _
      simp only [keeps, half, peek]
      cases T x with
      | some v => exact (ih v T).trans (PMF.pure_bind (v, T) fun r => lawWith _ (k r.1) r.2).symm
      | none => rw [Option.elim, PMF.bind_map]; exact congrArg (unif Y).bind (funext fun v => (ih v _).trans (by congr!))
theorem half_le [∀ j, Countable (VJ j)] (ν : (j : J) → PMF (VJ j)) {p p' : Prog (J ⊕ X) (Two VJ fun _ => Y) Bool}
    (h : ∀ t, avg (lawWith (half t) p fun _ => none) (fun r => indB r.1) ≤ avg (lawWith (half t) p' fun _ => none) fun r => indB r.1) :
    lazy (laws ν fun _ => unif Y) p (fun _ => none) true ≤ lazy (laws ν fun _ => unif Y) p' (fun _ => none) true := by
  have e (p : Prog (J ⊕ X) (Two VJ fun _ => Y) Bool) : lazy (laws ν fun _ => unif Y) p (fun _ => none) =
      lazy ν (aside (fun _ => unif Y) p) fun _ => none := by
    refine Eq.trans ?_ (moved _ _ _ _ _ ν _ _ _ _).symm
    congr 1
    · funext z; cases z <;> rfl
    · funext z; cases z <;> rfl
  rw [e, e, ← avg_true, ← avg_true]
  refine averaged _ _ _ _ ν _ _ indB indB fun t => ?_
  have := h t
  rw [← fixed_keeps, ← fixed_keeps] at this
  rw [aside, aside, fixed_map, fixed_map]
  exact (avg_map ..).trans_le (this.trans (Eq.ge (avg_map ..)))
omit [Fintype Y] [Nonempty Y] in
theorem avg_play {I : Type} (H : (z : Z) → τ → PMF (V z × τ)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) (T : τ) : avg (lawWith H (play f h l A) T) (fun r => indB r.1) =
      avg (lawWith H f T) fun y => val (Common.under H h) (fun a s => avg (lawWith H (l a s.1) s.2) fun r => indB r.1) (A y.1.1) (y.1.2, y.2) := by
  rw [play, lawWith_seq, Share.avg_bind']
  refine congrArg _ (funext fun y => ?_)
  rw [lawWith_seq, Share.avg_bind', lawWith_serve, avg_map]; rfl
omit [Fintype Y] [Nonempty Y] in
/-- A simulation in which the left run may die, or the right run may win for sure. -/
theorem val_le_won {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (Dead : σ → Prop) (Won : τ → Prop) (one : ∀ a s, fin a s ≤ 1) (dead : ∀ a s, Dead s → fin a s = 0)
    (keep : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (won : ∀ a t, Won t → 1 ≤ fin' a t)
    (stay : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → ¬ Dead s →
      (∀ r s' r' t', Dead s' ∨ Won t' ∨ (r' = r ∧ Rel s' t') → F (r, s') ≤ F' (r', t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have top (p : Prog Q R α) (s) : val h fin p s ≤ 1 := Share.avg_le fun r => one _ _
  have sure (p : Prog Q R α) : ∀ t, Won t → 1 ≤ val h' fin' p t := by
    induction p with
    | ret a => intro t w; rw [val_ret]; exact won a t w
    | draw q k ih => intro t w; rw [val_draw]; exact (avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b t w)
    | ask x k ih => intro t w; rw [val_ask]; exact (avg_const _ 1).ge.trans (avg_le_avg fun r hr => ih r.1 r.2 (stay x t w r hr))
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r
    by_cases d : Dead s
    · rw [Share.val_dead Dead dead keep _ s d]; exact zero_le
    rw [val_ask, val_ask]
    refine step x s t _ _ r d fun y s' y' t' j => ?_
    rcases j with j | j | ⟨rfl, j⟩
    · exact (Share.val_dead Dead dead keep _ s' j).le.trans zero_le
    · exact (top _ _).trans (sure _ _ j)
    · exact ih _ s' t' j
end General

variable {ρ : Row} {W : World ρ.n} {T : ℕ} {α : Type}
abbrev Lo (ρ : Row) (W : World ρ.n) := (z : Low ρ W) → z.Ans
abbrev Si (ρ : Row) (W : World ρ.n) (T : ℕ) := (z : Side ρ W T) → z.Ans
abbrev Sh (ρ : Row) (W : World ρ.n) (T : ℕ) := Gate ρ W T → Option Seed
abbrev Out3 (x : Masked.Req ρ W) := Option x.Rep × Masked.Link ρ W × List (Note (setting ρ W))
variable (t : Lo ρ W) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (k : Fin ρ.n → Key) (room : Room)
def Lo.f (y : Bytes) : Out := t (.f y)
def asks (i : Fin ρ.n) : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans :=
  fun x => eval t (Dealt.serves (T := Masked.signer ρ W) i k x)
theorem noDraw_serves {Tn : Signer (setting ρ W)} (i : Fin ρ.n) (x) : NoDraw (Dealt.serves (T := Tn) i k x) := by
  cases x with
  | pair j u => rw [Dealt.serves]; split_ifs; exacts [noDraw_call _, trivial]
  | _ => exact noDraw_call _
/-- The law of Rime's step. -/
def rimeAt (x : Masked.Req ρ W) (l : Masked.Link ρ W) : PMF (Out3 x) := fixed (asks t k a.i) (Masked.step g a room x l)
theorem fixed_rime (x l) : fixed t ((Masked.step g a room x l).via (Dealt.serves (T := Masked.signer ρ W) a.i k)) =
    rimeAt t g a k room x l := fixed_via_eval t (noDraw_serves k a.i) _
def valAt (u : Dig) (salt : Key) : Values ρ := eval (asks t k a.i) (Masked.values g a u salt)
def muAt (msg : Bytes) : Bytes := take 64 (t.f (muIn t.f g.pk msg))
theorem noDraw_values (u salt) : NoDraw (Masked.values g a u salt) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (noDraw_call _) fun _ =>
    noDraw_map _ (noDraw_call _)) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem fixed_values (u salt) : fixed (asks t k a.i) (Masked.values g a u salt) = .pure (valAt t g a k u salt) :=
  fixed_eval _ (noDraw_values g a u salt)
theorem val_commit (u salt) : (valAt t g a k u salt).commit = (t (.s (.commit g.gid a.i (valAt t g a k u salt).sd))).1 := by
  have e (P : Values ρ → Prop) (h : ∀ tau x sd, P ⟨tau, x, sd, (t (.s (.commit g.gid a.i sd))).1, (t (.s (.commit g.gid a.i sd))).2⟩) :
      P (valAt t g a k u salt) := by
    simp only [valAt, Masked.values, eval_bind, eval_pure]; exact h _ _ _
  exact e (fun v => v.commit = (t (.s (.commit g.gid a.i v.sd))).1) fun _ _ _ => rfl
theorem fixed_digest (i msg) : fixed (asks t k i) (digest Masked.fips g.pk msg) = .pure (muAt t g msg) :=
  (fixed_eval _ (Share.noDraw_digest (fun _ => noDraw_call _) ..)).trans (congrArg _ (Share.eval_digest ..))
theorem rime_offer (l) : rimeAt t g a k room .offer l = if room.offer then
    (unif Seed).map fun r => (some (t (.s (.handle r))), { l with offer := some (t (.s (.handle r))) }, [.offer]) else .pure (none, l, []) := by
  unfold rimeAt; rw [Masked.step]; split_ifs <;> rfl
theorem rime_room {room' : Room} (e : room'.offer = room.offer) (e' : room'.commit = room.commit) (u salt l) :
    rimeAt t g a k room' (.commit u salt) l = rimeAt t g a k room (.commit u salt) l := by
  unfold rimeAt; rw [Masked.step, Masked.step, e, e']
theorem rime_sign_room (room' : Room) (u sd l) : rimeAt t g a k room' (.sign u sd) l = rimeAt t g a k room (.sign u sd) l := by
  unfold rimeAt; rw [Masked.step, Masked.step]
theorem rime_commit (u salt l) : ∀ r ∈ (rimeAt t g a k room (.commit u salt) l).support, (r = (none, l, [])) ∨
    (r = (none, { l with offer := none }, [.commit])) ∨ ∃ y, r = (some y, ⟨some y.2.2, some ((u, salt), none)⟩, [.offer, .commit]) ∧
      y.1 = (valAt t g a k u salt).commit := by
  intro r hr
  unfold rimeAt at hr; rw [Masked.step] at hr
  split_ifs at hr
  · rw [fixed_bind, fixed_values, PMF.pure_bind] at hr
    split_ifs at hr
    · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨u', -, hr⟩ := hr
      exact .inr (.inr ⟨_, (PMF.mem_support_pure_iff _ _).1 hr, rfl⟩)
    · exact .inr (.inl ((PMF.mem_support_pure_iff _ _).1 hr))
  · exact .inl ((PMF.mem_support_pure_iff _ _).1 hr)
theorem rime_reveal {u u' salt} {l : Masked.Link ρ W} (e : l.other = some ((u', salt), none)) (S cms sum ctx M) :
    rimeAt t g a k room (.reveal u S cms sum ctx M) l = .pure (if u' = u ∧ a.i ∈ S.1 ∧ ctx.length < 256 then
      let mu := muAt t g (format ctx M); let ct : Dig := t (.s (.session g.gid mu S (cms ·) sum))
      if cms a.i = (valAt t g a k u salt).commit ∧ room.bind ct then
        (some (valAt t g a k u salt).sd, { l with other := some ((u', salt), some ⟨S, mu, ct, cms, sum⟩) }, [.bind S ct (format ctx M)])
      else (none, { l with other := none }, []) else (none, l, [])) := by
  unfold rimeAt; rw [Masked.step, e]
  dsimp only
  split_ifs with h h' <;> try rfl
  all_goals rw [fixed_bind, fixed_values, PMF.pure_bind]
  · rw [if_pos h'.1, fixed_bind, fixed_digest, PMF.pure_bind]
    exact congrArg PMF.pure (if_pos h'.2)
  · split_ifs with c
    · rw [fixed_bind, fixed_digest, PMF.pure_bind]
      exact congrArg PMF.pure (if_neg fun b => h' ⟨c, b⟩)
    · rfl
theorem rime_reveal_none {l : Masked.Link ρ W} (e : ∀ y, l.other ≠ some (y, none)) (u S cms sum ctx M) :
    rimeAt t g a k room (.reveal u S cms sum ctx M) l = .pure (none, l, []) := by
  unfold rimeAt; rw [Masked.step]
  split
  · next y h => exact (e y h).elim
  · rfl
theorem rime_sign_none {l : Masked.Link ρ W} {u} (e : ∀ salt c, l.other ≠ some ((u, salt), some c)) (sd) :
    rimeAt t g a k room (.sign u sd) l = .pure (none, l, []) := by
  unfold rimeAt; rw [Masked.step]
  split
  · next y c h => rw [if_neg fun q => e y.2 c (by rw [h, ← q])]; rfl
  · rfl
theorem rime_sign {l : Masked.Link ρ W} {u salt c} (e : l.other = some ((u, salt), some c)) (sd) :
    ∀ r ∈ (rimeAt t g a k room (.sign u sd) l).support, r.2.1 = { l with other := none } ∧
      (r.2.2 = [] ∨ ∃ pts, r.2.2 = [.answer c.ssid pts] ∧ ∀ y ∈ pts, y.1 < ρ.K) := by
  unfold rimeAt; rw [Masked.step, e]
  dsimp only
  rw [if_pos rfl]
  refine leaves_support _ (P := fun r : Out3 (.sign u sd) => r.2.1 = { l with other := none } ∧
    (r.2.2 = [] ∨ ∃ pts, r.2.2 = [.answer c.ssid pts] ∧ ∀ y ∈ pts, y.1 < ρ.K)) ?_
  refine Share.leaves_any _ fun _ => Share.leaves_ite (fun _ => Share.leaves_any _ fun p => Share.leaves_ite (fun _ =>
    Share.leaves_any _ fun _ => Share.leaves_any _ fun _ => Share.leaves_any _ fun z => ⟨rfl, .inr ⟨_, rfl, fun y hy => ?_⟩⟩)
    fun _ => ⟨rfl, .inl rfl⟩) fun _ => ⟨rfl, .inl rfl⟩
  simp only [List.mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
  obtain ⟨m, -, -, -, -, -, rfl⟩ := hy
  exact m.2
theorem rime_sign_wrong {l : Masked.Link ρ W} {u salt c} (e : l.other = some ((u, salt), some c)) {sd} (hi : a.i ∈ c.S.1)
    (h : (t (.s (.commit g.gid a.i (sd a.i)))).1 ≠ c.commits a.i) :
    rimeAt t g a k room (.sign u sd) l = .pure (none, { l with other := none }, []) := by
  unfold rimeAt; rw [Masked.step, e]
  dsimp only
  rw [if_pos rfl, fixed_bind, fixed_eval _ (noDraw_each fun j => by split_ifs; exacts [noDraw_call _, trivial]), PMF.pure_bind, if_neg]
  · rfl
  · intro q; have := q a.i
    rw [eval_each] at this; beta_reduce at this; rw [if_pos hi] at this; exact h this
end Rime.Turns
