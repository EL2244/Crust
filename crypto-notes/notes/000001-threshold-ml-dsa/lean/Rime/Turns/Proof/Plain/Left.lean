import Rime.Proof.Bound.Fit
import Rime.Turns.Proof.Late.Join
/-! # Rime in turns: the step of turns at fixed tables -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
open Rime.Bound (none_bind none_each none_map none_call none_elim none_steer none_digest)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {q : Bool} {α : Type}
def isTag : Ask (setting ρ W) (Masked.Point ρ W) → Bool | .pair _ (.tag ..) => true | _ => false
section
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem tag_offer : Law.Calls isTag (Masked.offer (ρ := ρ) (W := W)) 0 := none_bind (calls_sample _) fun _ => none_call rfl
theorem tag_values (u s) : Law.Calls isTag (Masked.values g a u s) 0 :=
  none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_bind (none_call rfl) fun _ => none_map (none_call rfl)) fun _ =>
    none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial
theorem tag_share (S v X k ch) : Law.Calls isTag (Masked.share a S v X k ch) 0 := by
  unfold Masked.share
  refine none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · trivial
  · exact none_bind (none_call rfl) fun _ => none_bind (none_bind (none_each fun _ =>
      calls_ite (none_map (none_call rfl)) trivial) fun _ => trivial) fun _ => trivial
theorem tag_step (room x l) : Law.Calls isTag (Masked.step g a room x l) 0 := by
  cases x with
  | offer => rw [Masked.step]; exact calls_ite (none_bind tag_offer fun _ => trivial) trivial
  | commit u salt =>
    rw [Masked.step]
    exact calls_ite (none_bind (tag_values g a _ _) fun _ => calls_ite (none_bind tag_offer fun _ => trivial) trivial) trivial
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]; split
    · exact calls_ite (none_bind (tag_values g a _ _) fun _ => calls_ite (none_bind (none_digest (fun _ => none_call rfl) _ _) fun _ =>
        none_bind (none_call rfl) fun _ => trivial) trivial) trivial
    · trivial
  | sign u sd =>
    rw [Masked.step]; split
    · exact calls_ite (none_bind (none_each fun _ => calls_ite (none_call rfl) trivial) fun _ => calls_ite
        (none_bind (none_each fun _ => none_steer (fun _ => none_call rfl) _ _ _ _ _) fun _ => calls_ite
          (none_bind (none_call rfl) fun _ => none_bind (tag_values g a _ _) fun _ => none_bind
            (none_each fun _ => none_elim trivial fun _ => tag_share a _ _ _ _ _) fun _ => trivial) trivial) trivial) trivial
    · trivial
end
abbrev Tl (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) (q : Bool) := (z : Dealt.Ora (Tq ρ W T form q)) → z.Ans
/-- The tables of turns hold those of Rime and those of the layers. -/
structure Pulled (tl : Tl ρ W T form q) (t : Lo ρ W) (ts : Si ρ W T) : Prop where
  s : ∀ x, tl (.s (.base x)) = t (.s x)
  f : ∀ y, tl (.f y) = t (.f y)
  own : ∀ i u, tl (.own i u) = t (.own i u)
  pair : ∀ i j u, ¬ isTag (W := W) (.pair j u) → tl (.pair i j u) = t (.pair i j u)
  ap : ∀ gid mu, tl (.s (.approval gid mu)) = ts (.ap gid mu)
  gate : ∀ x, tl (.s (.gate x)) = ts (.gate x)
  key : ∀ p i ap, B.take 32 (tl (.pair (min p i) (max p i) (.tag (4 + number (G := setting ρ W) p) ap)) : B 80) = ts (.key p i ap)
variable {tl : Tl ρ W T form q} {t : Lo ρ W} {ts : Si ρ W T} (P : Pulled tl t ts) (g : Group (setting ρ W)) (a : Share (setting ρ W))
  (k : Fin ρ.n → Key) (room : Room)
def asksL (tl : Tl ρ W T form q) (i : Fin ρ.n) : (x : Ask (setting ρ W) (Point ρ W T)) → x.Reply Point.Ans :=
  fun x => eval tl (Dealt.serves (T := Tq ρ W T form q) i k x)
include P
theorem left_rime (x l) : fixed (asksL k tl a.i) (rime g a room x l) =
    (rimeAt t g a k room x l.base).map fun r => (r.1, { l with base := r.2.1 }, r.2.2) := by
  rw [rime, fixed_map, fixed_via_eval _ (fun x => by cases x <;> exact noDraw_call _)]
  refine congrArg _ (fixed_congr (fun z hz => ?_) (tag_step ..))
  cases z with
  | h x => exact P.s x
  | f y => exact P.f y
  | own u => exact P.own _ u
  | pair j u =>
    show eval tl (Dealt.serves (T := Tq ρ W T form q) a.i k (.pair j u)) = eval t (Dealt.serves (T := Masked.signer ρ W) a.i k (.pair j u))
    rw [Dealt.serves, Dealt.serves]
    split_ifs
    · exact P.pair _ _ u (by cases u <;> exact hz)
    · rfl
theorem left_digest (i msg) : fixed (asksL k tl i) (digest fips g.pk msg) = .pure (muAt t g msg) := by
  refine (fixed_eval _ (Share.noDraw_digest (fun _ => noDraw_call _) ..)).trans (congrArg _ ((Share.eval_digest ..).trans ?_))
  have e : (fun y => eval (asksL k tl i) (fips y)) = t.f := funext P.f
  rw [e, congrFun e, muAt]
omit P in
theorem left_key {i j p : Fin ρ.n} (ap) (ne : j ≠ i) : eval (asksL k tl i) (key j p ap) = if j ∈ W.C then known W k j p ap else
    B.take 32 (tl (.pair (min i j) (max i j) (.tag (4 + number (G := setting ρ W) p) ap)) : B 80) := by
  rw [key, eval_map, eval_call, asksL, Dealt.serves]
  by_cases c : j ∈ W.C
  · rw [if_neg fun h => h.2.2 c, if_pos c]; rfl
  · rw [if_pos ⟨rfl, ne, c⟩, if_neg c]; rfl
omit P in
theorem noDraw_keys {i : Fin ρ.n → Prop} [DecidablePred i] {f : Fin ρ.n → Fin ρ.n × Fin ρ.n} (ap) :
    NoDraw (each ρ.n fun j => if i j then key (W := W) (T := T) (f j).1 (f j).2 ap else pure 0) :=
  noDraw_each fun j => by split_ifs; exacts [noDraw_map _ (noDraw_call _), trivial]
theorem left_derived {b : Held ρ W T} {salt} (h : a.i ∉ W.C) (G : Good t ts g a.i k b salt) :
    fixed (asksL k tl a.i) (derived g a b.x.S b.session) = .pure (fullAt ts b) := by
  obtain ⟨e₁, e₂, -, -, e₅, e₆⟩ := G.note
  have ap : asksL k tl a.i (.h (.approval g.gid b.x.mu)) = b.ap := (P.ap ..).trans e₅.symm
  refine (fixed_bind ..).trans ((PMF.pure_bind ..).trans ((fixed_bind ..).trans ?_))
  rw [fixed_eval _ (noDraw_keys (f := fun p => (p, p)) _), PMF.pure_bind, fixed_pure, eval_each]
  refine congrArg _ ?_
  have mem := G.mem
  obtain ⟨u, cms, sum, ctx, M, ap', gid, mu, ssid, j, S, Wk, keys⟩ := b
  dsimp only at e₁ e₂ e₆ ap mem
  subst e₁ e₂
  simp only [fullAt, Gate.fill, Held.session, Gate.mk.injEq, heq_eq_eq, true_and]
  funext p
  have ne : p.1 ≠ a.i := fun c => (mem_sdiff.1 p.2).2 (c ▸ mem)
  erw [ap]
  refine (congrArg (Hop.eval _) (if_pos (by exact mem_erase.2 ⟨ne, p.2⟩))).trans ((left_key k _ ne).trans ?_)
  rw [e₆]
  by_cases c : p.1 ∈ W.C
  · simp [Gate.needs, h, c]
  · have n : p.1 ∈ Gate.needs ⟨g.gid, mu, ssid, a.i, S, Wk, keys⟩ := by
      simp only [Gate.needs, if_neg h]; exact mem_sdiff.2 ⟨mem_erase.2 ⟨ne, p.2⟩, c⟩
    rw [if_neg c, if_pos n, if_pos n, min_comm, max_comm, P.key]
theorem left_approve (Wk : Workers ρ W) (ap) (h : a.i ∉ Wk.1) :
    fixed (asksL k tl a.i) (each ρ.n fun i => if i ∈ Wk.1 then key i a.i ap else pure 0) = .pure (keysAt ts a.i k Wk ap) := by
  rw [fixed_eval _ (noDraw_keys (f := fun p => (p, a.i)) _), eval_each]
  refine congrArg _ (funext fun j => ?_)
  unfold keysAt
  by_cases c : j ∈ Wk.1
  · rw [if_pos c, if_pos c, left_key k _ (fun e : j = a.i => h (e ▸ c)), P.key]
  · rw [if_neg c, if_neg c]; rfl
end Rime.Turns
