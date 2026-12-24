import Refine.MoulinMajorityFull.Proof.ClaimStopsGame
import Refine.MoulinMajorityFull.Proof.ClaimTransfer
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ σ : Type}

abbrev Looks := List ((x : Point) × x.Ans)
def gS (d : Drawn) : (c : Empty ⊕ Point) → Search.Both Nothing Point.Ans c
  | .inl e => e.elim
  | .inr x => d x
def hostS (d : Drawn) : (c : Search.Call Empty Point) → Looks → PMF (Search.Call.Reply Nothing Point.Ans c × Looks)
  | .other e, _ => e.elim
  | .ask x, l => PMF.pure (d x, l)
  | .look x, l => PMF.pure (d x, ⟨x, d x⟩ :: l)
theorem fixed_answer (d : Drawn) (c : Search.Call Empty Point) (l : Looks) :
    fixed (gS d) (Search.answer (V := Nothing) (Y := Point.Ans) c l) = hostS d c l := by
  rcases c with e | x | x
  · exact e.elim
  all_goals rfl

theorem distWith_bind {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p.bind f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => show lawWith h (f a) s = (PMF.pure (a, s)).bind _; rw [PMF.pure_bind]
  | draw q k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
theorem distWith_map {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) := by
  rw [Law.map_eq, distWith_bind, ← PMF.bind_pure_comp]; rfl

theorem traced_ask (d : Drawn) (q : Prog Point Point.Ans β) (T : Side Nothing) (l : Looks) :
    lawWith (hostS d) (Common.down (fun e => e.elim) (readAs false q) T) l = (tracedAt d q).map fun r => ((r.1, T), l) := by
  induction q with
  | ret b => simp only [readAs, Common.down, lawWith, tracedAt, PMF.pure_map]
  | draw p f ih => simp only [readAs, Common.down, lawWith, tracedAt, ih, PMF.map_bind]
  | ask z f ih =>
    simp only [readAs, Common.down, lawWith, tracedAt, hostS, PMF.pure_bind, ih, PMF.map_comp]
    rfl
theorem traced_look (d : Drawn) (q : Prog Point Point.Ans β) (T : Side Nothing) (l : Looks) :
    lawWith (hostS d) (Common.down (fun e => e.elim) (readAs true q) T) l =
      (tracedAt d q).map fun r => ((r.1, T), (r.2.map fun z => (⟨z, d z⟩ : (x : Point) × x.Ans)).reverse ++ l) := by
  induction q generalizing l with
  | ret b => simp only [readAs, Common.down, lawWith, tracedAt, PMF.pure_map, List.map_nil, List.reverse_nil, List.nil_append]
  | draw p f ih => simp only [readAs, Common.down, lawWith, tracedAt, ih, PMF.map_bind]
  | ask z f ih =>
    simp only [readAs, Common.down, lawWith, tracedAt, hostS, PMF.pure_bind, ih, PMF.map_comp]
    congr 1
    funext r
    simp

theorem dist_go {Q Gc τ : Type} {R : Q → Type} {RG : Gc → Type} (W : Common.Relay R RG) (h : (c : Gc) → τ → PMF (RG c × τ)) :
    ∀ (p : Prog Q R α) (st : W.σ) (T : Side W.V) (l : τ),
      lawWith h (W.go p st T) l = (lawWith (fun x (s : W.σ × Side W.V × τ) =>
        (lawWith h (Common.down W.ν (W.answer x s.1) s.2.1) s.2.2).map fun r => (r.1.1.1, (r.1.1.2, r.1.2, r.2))) p (st, T, l)).map
          fun r => (r.1, r.2.2.2) := by
  intro p
  induction p with
  | ret a => intro st T l; simp only [Relay.go, lawWith, PMF.pure_map]
  | draw q k ih => intro st T l; simp only [Relay.go, lawWith, ih, PMF.map_bind]
  | ask x k ih =>
    intro st T l
    simp only [Relay.go, distWith_bind, lawWith, ih, PMF.map_bind, map_bind']
    rfl

theorem down_map {Gc Z : Type} {RG : Gc → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : β → γ)
    (q : Prog (Gc ⊕ Z) (Two RG V) β) (T : Side V) : Common.down ν (f <$> q) T = (fun r => (f r.1, r.2)) <$> Common.down ν q T := by
  rw [Law.map_eq, down_bind, Law.map_eq]; rfl

def anyRare (R : (x : Point) → Set x.Ans) (l : Looks) : Bool := l.any fun y => decide (y.2 ∈ R y.1)
theorem fixed_anyM {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : β → Prog Z V Bool) (b : β → Bool)
    (hf : ∀ y, f y = .ret (b y)) (l : List β) : fixed g (l.anyM f) = PMF.pure (l.any b) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.anyM, hf, List.any_cons]
    cases hb : b y
    · simp only [Bool.false_or]; exact ih
    · simp only [Bool.true_or]; rfl
theorem fixed_test (d : Drawn) (R : (x : Point) → Set x.Ans) (w : Party G → Dig) (l : Looks) :
    fixed (gS d) (l.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> Search.others ((searchOn (G := G) R).rare w y.1)) =
      PMF.pure (anyRare R l) :=
  fixed_anyM _ _ _ (fun _ => rfl) l
end Refine.MoulinMajorityFull
