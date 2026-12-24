import Common.Hops.Main
import Graupel.Proof.SignBase
import Graupel.Proof.SignLockTool
import Graupel.Turns.Whole.Proof.TokenDecode
import Graupel.Turns.Whole.Proof.TokenMasks
/-! # Graupel with tokens: the layer toTokens, step by step -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common Common.Hop
open Graupel.Turns (Token lockLength)
open scoped ENNReal
variable {E : Two.Sign.Engine}

theorem through : Through := fun E r B v M gains sends => by
  have one (x s) : Law.Calls (onBelow Sign.Call.isOra) ((toTokens E r).host x s) 1 := by
    obtain ⟨e, up⟩ := s
    rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, x⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun | none => trivial | some _ => fun _ _ => trivial⟩
    · simp only [toTokens]
      split
      · split
        exacts [⟨Nat.zero_le _, fun _ => True.intro⟩, True.intro]
      · exact True.intro
    · simp only [toTokens]
      split
      · next o _ =>
          refine calls_ite True.intro (calls_ite True.intro ?_)
          cases o.y; exacts [True.intro, ⟨le_rfl, fun _ => True.intro⟩]
      · exact True.intro
  have steps : (toTokens E r).Steps Call.isOra (onBelow Sign.Call.isOra) (fun _ => True) 1 :=
    ⟨fun _ => trivial, fun x s _ _ => spends_of (one x s) (leaves_true _), fun _ _ _ => trivial⟩
  refine (passes _ _ _ _ _ _ _ _ (toTokens E r) _ _ id fun x s hx => ?_).1 ⟨(fun _ => none, false)⟩ B v _
    (by simpa using (owns _ _ _ _ _ _ _ _ (toTokens E r) _ _ B M sends).1 _ 1 steps) gains
  rcases x with z | _ | _ | _ | _ <;> try cases hx
  exact ⟨call (Sum.inl (Sign.Call.ora z)), rfl, fun _ => weigh_below rfl le_rfl⟩

abbrev Cells := Name → Option (Entry Spare)
/-- The entry with another value. -/
def Entry.put {Y Y' : Type} (o : Entry Y) (y : Y') : Entry Y' := ⟨o.A, o.j, o.tk, o.tested, y⟩
/-- The entry after its test. -/
def Entry.done {Y : Type} (o : Entry Y) : Entry Y := { o with tested := true }
/-- What the layer returns. -/
def out (r o : Output) (up : Bool) : Output := if up then r else if o = flag then none else o
variable {T : Type} (h : (x : Sign.Call Top Batch) → T → PMF (Reply E x × T))
def beneath : (y : Sign.Call Top Batch ⊕ Empty) → T → PMF (Two (Reply E) Nothing y × T)
  | .inl x, t => h x t
  | .inr e, _ => e.elim
/-- The layer over a host that draws. -/
def above (x : Call) (u : (Cells × Bool) × T) : PMF (x.Reply E × (Cells × Bool) × T) :=
  (lawWith (beneath h) ((toTokens E none).host x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
section
variable {Z : Type} {V : Z → Type} (f : Prog Z V (Public E × T)) (H : (x : Sign.Call Top Batch) → T → Prog Z V (Reply E x × T))
  (l : Output → T → Prog Z V Bool) (r : Output) (B : Caller E)
/-- The run of the layer over a game, as code on the game's oracles. -/
def layered : Prog Z V Bool := play ((fun y => (y.1, (fun _ => none, false), y.2)) <$> f)
  (fun x (u : (Cells × Bool) × T) => (fun r => (r.1.1, r.1.2, r.2)) <$> ((toTokens E none).host x u.1).serve (Boxed.down H) u.2)
  (fun o u => l (out r o u.1.2) u.2) B
theorem chance_layered (ν : (z : Z) → PMF (V z)) :
    (Game.on ν f H l).chance ((toTokens E r).run B) = (lazy ν (layered f H l r B) (fun _ => none) true).toReal :=
  (Boxed.bare_on _ (toTokens E r).first (toTokens E r).host (toTokens E r).last f H l B).trans (chance_on ..)
theorem fixed_layered (g : (z : Z) → V z) : fixed g (layered f H l r B) true = mean (fixed g f) fun y =>
    val (above fun x t => fixed g (H x t)) (fun o u => fixed g (l (out r o u.1.2) u.2) true) (B y.1) ((fun _ => none, false), y.2) := by
  have e : (fun y t => fixed g (Boxed.down H y t)) = beneath fun x t => fixed g (H x t) := by
    funext y t; rcases y with x | e; exacts [rfl, e.elim]
  rw [layered, play, fixed_bind, bind_true, fixed_map, avg_map]
  refine congrArg _ (funext fun y => (fixed_run g _ (fun o (u : (Cells × Bool) × T) => l (out r o u.1.2) u.2) ..).trans ?_)
  exact congrArg (val · _ _ _) (funext₂ fun x u => (fixed_map ..).trans (congrArg _ ((Tool.fixed_serve ..).trans (by rw [e]))))
end
variable (e : Cells) (up : Bool) (t : T)
theorem above_ora (z F) : mean (above h (.ora z) ((e, up), t)) F = mean (h (.ora z) t) fun r => F (r.1, (e, up), r.2) := by
  simp only [above, toTokens, lawWith, mean_map, mean_bind, mean_pure]; rfl
theorem above_more (x F) : mean (above h (.more x) ((e, up), t)) F = mean (h (.more x) t) fun r => F (r.1, (e, up), r.2) := by
  simp only [above, toTokens, lawWith, mean_map, mean_bind, mean_pure]; rfl
theorem above_moment (x A j F) : mean (above h (.moment x A j) ((e, up), t)) F = mean (h (.use (.moment x)) t) fun r =>
    r.1.elim (F (none, (e, up), r.2)) fun w => mean (unif (Token #A)) fun tk =>
      F (some w, (update e x.τ (some ⟨A, j, tk, false, none⟩), up), r.2) := by
  simp only [above, toTokens, lawWith, mean_map, mean_bind]
  refine congrArg _ (funext fun ⟨r, t'⟩ => ?_)
  cases r with
  | none => exact mean_pure ..
  | some w => exact (mean_bind ..).trans (congrArg _ (funext fun _ => mean_pure ..))
variable {e} {o : Entry Spare} {x : Shut} {τ : Name} {w : ℕ → ZMod 128}
theorem above_unlocked (c : ∀ o ∈ e x.τ, ¬ lockLength #o.A ≤ 10380) (F) :
    mean (above h (.lock x) ((e, up), t)) F = F (none, (e, up), t) := by
  simp only [above, toTokens, mean_map]
  split
  · next o a => rw [dif_neg (c o a)]; exact mean_pure ..
  · exact mean_pure ..
theorem above_lock (a : e x.τ = some o) (c : lockLength #o.A ≤ 10380) (F) :
    mean (above h (.lock x) ((e, up), t)) F = mean (h (.use (.lock (o.close x c))) t) fun r =>
      r.1.elim (F (none, (e, up), r.2)) fun y => F (some (shown (lockLength #o.A) y.1),
        (update e x.τ (some (o.put (some (further (lockLength #o.A) y.1, y.2)))), up), r.2) := by
  simp only [above, toTokens, mean_map, a, dif_pos c, lawWith, mean_bind, mean_pure]
  refine congrArg _ (funext fun ⟨r, t'⟩ => ?_)
  cases r <;> rfl
theorem above_untested (c : ∀ o ∈ e τ, o.tested) (F) : mean (above h (.test τ w) ((e, up), t)) F = F (none, (e, up), t) := by
  simp only [above, toTokens, mean_map]
  split
  · next o a => rw [if_pos (c o a)]; exact mean_pure ..
  · exact mean_pure ..
variable (a : e τ = some o) (c : ¬ o.tested)
include a c
theorem above_fails (p : ¬ o.Passes w) (F) :
    mean (above h (.test τ w) ((e, up), t)) F = F (some none, (update e τ (some o.done), up), t) := by
  simp only [above, toTokens, mean_map, a, if_neg c, if_pos p]; exact mean_pure ..
theorem above_bare (p : o.Passes w) (y : o.y = none) (F) :
    mean (above h (.test τ w) ((e, up), t)) F = F (some (some 0), (update e τ (some o.done), true), t) := by
  simp only [above, toTokens, mean_map, a, if_neg c, if_neg (not_not.2 p)]
  conv_lhs => enter [1, 2, 1]; rw [y]
  exact mean_pure ..
theorem above_spare (p : o.Passes w) {y} (s : o.y = some y) (F) :
    mean (above h (.test τ w) ((e, up), t)) F = mean (h (.ora (hidden τ o.j (decode y.1))) t) fun r =>
      if Even8 (y.2 - r.1) then F (some (some fun i => (((y.2 - r.1) i).val / 2 ^ 8 : ℕ)), (update e τ (some o.done), up), r.2)
      else F (some (some 0), (update e τ (some o.done), true), r.2) := by
  simp only [above, toTokens, mean_map, a, if_neg c, if_neg (not_not.2 p)]
  conv_lhs => enter [1, 2, 1]; rw [s]
  refine (mean_bind ..).trans (congrArg _ (funext fun r => (mean_pure ..).trans ?_))
  by_cases k : Even8 (y.2 - r.1)
  · rw [if_pos k, if_pos (show ∀ i, _ from k)]; rfl
  · rw [if_neg k, if_neg (show ¬ ∀ i, _ from k)]; rfl
omit a c
/-- The flag stays up. -/
theorem above_up (x : Call) (u : (Cells × Bool) × T) (c : u.1.2 = true) : ∀ r ∈ (above h x u).support, r.2.1.2 = true := by
  have keep {α : Type} {P : α → Prop} {p : Prog _ (Two (Reply E) Nothing) α} (l : Leaves P p) :
      ∀ t, ∀ r ∈ (lawWith (beneath h) p t).support, P r.1 := by
    induction p with
    | ret a => exact fun t r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ l
    | draw q k ih => exact fun t r hr => have ⟨b, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; ih b (l b) t r hr
    | ask z k ih => exact fun t r hr => have ⟨b, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; ih _ (l _) _ r hr
  obtain ⟨⟨e, up⟩, t⟩ := u
  obtain rfl : up = true := c
  intro r hr
  obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine keep (P := fun r => r.2.2 = true) ?_ t r hr'
  rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, x⟩
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun | none => rfl | some _ => fun _ => rfl
  · simp only [toTokens]
    split
    · split
      exacts [fun | none => rfl | some _ => rfl, rfl]
    · exact rfl
  · simp only [toTokens]
    split
    swap; · exact rfl
    next o _ =>
      split_ifs
      · exact rfl
      · cases o.y
        · exact rfl
        · intro m; show Prod.snd (Prod.snd (ite ..)) = true; split_ifs <;> rfl
      · exact rfl
section Serve
variable {Q Z β γ ρ σ : Type} {R : Q → Type} {V : Z → Type} (c : Code R V β γ ρ σ) (C : Caps) (pk : PK) (t : Tries β) (s : σ)
theorem more_keeps (x : γ) :
    Leaves (fun r => r.2.1.stage = t.stage ∧ r.2.1.used = t.used) (c.serve C pk (.more x) (t, s)) := by
  rw [serve_more]; exact leaves_map _ fun r => by cases r <;> exact ⟨rfl, rfl⟩
/-- An opening is refused and changes nothing, or it uses a position and changes the stage of its attempt alone. -/
theorem moment_keeps (x : Open) : Leaves (fun r => (r.1 = none ∧ r.2 = (t, s)) ∨ r.1 ≠ none ∧ t.used.length < C.tries ∧
    r.2.1.used.length = t.used.length + 1 ∧ ∀ a, a ≠ x.τ → r.2.1.stage a = t.stage a) (c.serve C pk (.use (.moment x)) (t, s)) := by
  by_cases h : ∃ b, Ready C x t b
  swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; exact .inl ⟨rfl, rfl⟩
  obtain ⟨b, h⟩ := h
  cases m : x.m with
  | none =>
    rw [serve_split _ _ _ _ h m]
    exact leaves_map _ fun _ => .inr ⟨nofun, h.2.2.2, rfl, fun a e => update_of_ne e ..⟩
  | some m' =>
    rw [serve_opens _ _ _ _ h m]
    exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      .inr ⟨nofun, h.2.2.2, rfl, fun a e => update_of_ne e ..⟩
end Serve
end Graupel.Proof.Sign.Tokens
