import Rime.Estimates.Proof.HashBytes.StrayAt
import Rime.Estimates.Proof.HashBytes.StrayBase
import Rime.Estimates.Repair.Proof.HashBytes.Table
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Encoding
open scoped ENNReal
variable {G : Setting} {T : Signer G} {τ : Type} (C : Coding T) (whole : Bool) (g : (z : Bytes ⊕ Ora T) → Both C z)
abbrev Table (T : Signer G) := (z : Ora T) → z.Ans
export Rime.Estimates.Whole (Vk)
def cells : Table T := fun z => g (.inr z)
def reply : (z : Hash) → z.Ans C.L
  | .o y => C.fill (C.sort y) (cells C g (C.sort y)) (if whole then g (.inl y) else 0)
  | .a rho => cells C g (.a rho)
def hostAt (δ : Table T) (h : (x : Call T) → τ → X T (x.Reply × τ)) : (x : Ask C) → τ → PMF (x.Reply × τ)
  | .hash z, t => .pure (reply C whole g z, t)
  | .send x _, t => fixed δ (h x t)
def worth (δ : Table T) (f : X T (Vk G × τ)) (h : (x : Call T) → τ → X T (x.Reply × τ)) (l : Forgery G → τ → X T Bool)
    (A : Attacker C) : ℝ≥0∞ :=
  avg (fixed δ f) fun y => val (hostAt C whole g δ h) (fun a t => fixed δ (l a t) true) (A y.1) y.2
omit [Caps] in
theorem fixed_second {α : Type} (p : X T α) : fixed g (second (V₀ := fun _ : Bytes => B C.L) p) = fixed (cells C g) p :=
  fixed_route g _ _ (fun _ => rfl) p
theorem nest_at (h : (x : Call T) → τ → X T (x.Reply × τ)) (ora : ∀ z t, h (.ora z) t = .ask z fun r => .ret (r, t))
    (x : Ask C) (t : τ) : fixed g (Law.nest (toTyped C whole).host (Hop.under (toTyped C whole).V h) x ((), t)) =
      (hostAt C whole g (cells C g) h x t).map fun r => (r.1, (), r.2) := by
  rcases x with (y | rho) | ⟨x, ok⟩
  · show fixed g (_ <$> (second (h (.ora _) t)).bind _) = _
    rw [ora]; refine Eq.trans ?_ (PMF.pure_map (fun r : B C.L × τ => (r.1, (), r.2)) (reply C whole g (.o y), t)).symm
    cases whole
    · simp only [Bool.false_eq_true, if_false, reply]; rfl
    · simp only [if_true, reply]; rfl
  · show fixed g (_ <$> (second (h (.ora _) t)).bind _) = _
    rw [ora]; exact Eq.trans rfl (PMF.pure_map (fun r : Mat × τ => (r.1, (), r.2)) (reply C whole g (.a rho), t)).symm
  · refine (fixed_map ..).trans ?_
    show PMF.map _ (fixed g (second (h x t) >>= fun r => .ret ((r.1, ()), r.2))) = _
    refine (congrArg _ ((fixed_map g (fun r : x.Reply × τ => ((r.1, ()), r.2)) _).trans (congrArg _ (fixed_second C g _)))).trans ?_
    exact PMF.map_comp ..
theorem comp_at (f : X T (Vk G × τ)) (h : (x : Call T) → τ → X T (x.Reply × τ)) (l : Forgery G → τ → X T Bool)
    (ora : ∀ z t, h (.ora z) t = .ask z fun r => .ret (r, t)) (A : Attacker C) : let L := toTyped C whole
    fixed g (play (second f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (Hop.under L.V h) y.2)
      (Law.nest L.host (Hop.under L.V h)) (fun a s => (L.last a s.1).serve (Hop.under L.V h) s.2 >>= fun r => second (l r.1 r.2)) A) true =
      worth C whole g (cells C g) f h l A := by
  intro L
  have key (p : Prog (Ask C) Ask.Reply (Forgery G)) : ∀ t, val (fun x s => fixed g (Law.nest L.host (Hop.under L.V h) x s))
      (fun a s => fixed g ((L.last a s.1).serve (Hop.under L.V h) s.2 >>= fun r => second (l r.1 r.2)) true) p ((), t) =
      val (hostAt C whole g (cells C g) h) (fun a t => fixed (cells C g) (l a t) true) p t := by
    induction p with
    | ret a => intro t; rw [val_ret, val_ret]; exact congrArg (· true) (fixed_second C g (l a t))
    | draw q k ih => intro t; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b t)
    | ask x k ih =>
      intro t; rw [val_ask, val_ask]
      exact (congrArg (avg · _) (nest_at C whole g h ora x t)).trans ((avg_map ..).trans (congrArg _ (funext fun r => ih r.1 r.2)))
  rw [(fixes _ _ _ _ _ _ _ (laws (fun _ => unif _) Ora.law) _ _ _ A).1 g]
  refine (congrArg (avg · _) ((fixed_map g (fun y : Vk G × τ => (y.1, (), y.2)) (second f)).trans
    (congrArg _ (fixed_second C g f)))).trans ((avg_map ..).trans ?_)
  exact congrArg _ (funext fun y => key _ _)
def read : Table T
  | .a rho => cells C g (.a rho)
  | z => C.reading (stream (C.fill (C.sort (C.code z)) (cells C g _) (g (.inl (C.code z))))) z
omit [Caps] in
theorem read_good (S : C.Sound) (z : Ora T) (h : Good C z) : read C g z = cells C g z := by
  have e (z : Ora T) (n : ∀ rho, z ≠ .a rho) (z' : Ora T) (h : z' = z) (r) :
      C.reading (stream (C.fill z' (cells C g z') r)) z = cells C g z := by subst h; exact S.fill _ _ _ n
  rcases h with ⟨rho, rfl⟩ | h
  · rfl
  · cases z
    case a => rfl
    all_goals exact e _ (fun _ n => by cases n) _ h _
omit [Caps] in
theorem fixed_text {α : Type} (p : X T α) : fixed g ((p.via C.text).via (joined C)) = fixed (read C g) p := by
  rw [via_twice]; exact fixed_route g _ _ (fun z => by cases z <;> rfl) p
theorem mid_at (S : C.Sound) (f : X T (Vk G × State T)) (l : Forgery G → State T → X T Bool) (A : Attacker C) :
    fixed g (play ((f.via C.text).via (joined C)) (fun x s => (answer C whole x s).via (joined C))
      (fun a s => ((l a s).via C.text).via (joined C)) A) true = worth C whole g (read C g) f Repair.answer l A := by
  have e : (fun x s => fixed g ((answer C whole x s).via (joined C))) = hostAt C whole g (read C g) Repair.answer := by
    funext x s
    rcases x with (y | rho) | ⟨x, ok⟩
    · show PMF.pure (shown C whole y (C.fill (C.sort y) (cells C g _) (g (.inl y))), s) = PMF.pure (reply C whole g (.o y), s)
      cases whole
      · simp only [shown, reply, S.fill _ _ _ (sort_ne C y), Bool.false_eq_true, if_false]
      · rfl
    · rfl
    · exact fixed_text C g _
  rw [(fixes _ _ _ _ _ _ _ (laws (fun _ => unif _) Ora.law) _ _ _ A).1 g, e]
  simp only [fixed_text]; rfl
end Rime.Estimates.Repair.Whole
