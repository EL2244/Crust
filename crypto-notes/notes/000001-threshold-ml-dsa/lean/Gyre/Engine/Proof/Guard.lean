import Gyre.Engine.Proof.Steps
/-! # Where echoes, locks and sums stand in a program -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical
variable {p : Setup} {S α : Type}

/-- After the lock: no sum, challenge or lock, and a show, tell or store only where `b` says that an echo came last. -/
def Post : Plan S → Bool → Prop
  | .echo k, _ => Post k true
  | .show _ _ k, b => b = true ∧ ∀ o, Post (k o) true
  | .tell _ k, b => b = true ∧ Post k true
  | .ask k, _ => ∀ m, Post (k m) false
  | .store .., b => b = true
  | .stop, _ => True
  | _, _ => False
/-- What follows the ends: the end of the program, or the lock. -/
def AfterEnds : Plan S → Prop
  | .stop => True
  | .lock k => Post k false
  | _ => False
/-- Before the lock: sums and challenges, one echo, and one show. -/
def Pre : Plan S → Bool → Prop
  | .sum _ k, b => b = false ∧ ∀ o, Pre (k o) false
  | .coin k, b => b = false ∧ ∀ r, Pre (k r) false
  | .echo k, b => b = false ∧ Pre k true
  | .show _ _ k, b => b = true ∧ ∀ o, AfterEnds (k o)
  | .stop, _ => True
  | _, _ => False

theorem Post.mono {c : Plan S} (h : Post c false) (b : Bool) : Post c b := by
  cases c <;> simp_all [Post]

theorem post_byShows (k : α → Plan S) (hk : ∀ a, Post (k a) true) (c : Circ S α) (n : Note) :
    Post (byShows k c n) true := by
  induction c generalizing n with
  | ret a => simpa [byShows] using hk a
  | ask r c ih => simp only [byShows, Post]; exact ⟨trivial, fun o => ih o _⟩

theorem pre_bySums [CommRing S] [Algebra Fq S] (k : α → List (Claim S) → Plan S) (hk : ∀ a cs, Pre (k a cs) false)
    (c : Circ S α) (cs : List (Claim S)) : Pre (bySums k c cs) false := by
  induction c generalizing cs with
  | ret a => simpa [bySums] using hk a cs
  | ask r c ih => simp only [bySums, Pre]; exact ⟨trivial, fun o => ih o _⟩

theorem ends_ite (c : Prop) [Decidable c] (k : Plan S) (hk : Post k false) : AfterEnds (if c then .lock k else .stop) := by
  split
  · exact hk
  · exact True.intro
theorem pre_echo (v : List S) (n : Note) (k : List Fq → Plan S) (hk : ∀ o, AfterEnds (k o)) : Pre (.echo (.show v n k)) false :=
  ⟨rfl, rfl, hk⟩
theorem pre_ite (c : Prop) [Decidable c] (k : Plan S) (hk : Pre k false) : Pre (if c then .stop else k) false := by
  split
  · exact True.intro
  · exact hk

variable [CommRing S] [Algebra Fq S]
theorem pre_fold (n m : ℕ) (w : ℕ → Ext Fq) (l X Y : ℕ → Ext S) (Z : Ext S) (k) (hk : ∀ r X Y Z, Pre (k r X Y Z) false) :
    Pre (fold n m w l X Y Z k) false := by
  simp only [fold, Pre]; exact ⟨trivial, fun o => ⟨trivial, fun r => hk _ _ _ _⟩⟩

theorem pre_folds (τ : ℕ → S) (k : Plan S) (hk : Post k false) (i m : ℕ) (w X Y Z) : Pre (folds τ k i m w X Y Z) false := by
  have last : ∀ (X Y : ℕ → Ext S) (Z : Ext S), Pre (fold 2 1 0 (fun u => Ext.read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop) false := by
    intro X Y Z
    refine pre_fold _ _ _ _ _ _ _ _ fun r F G E => ?_
    refine @pre_ite _ _ (_) _ (pre_echo _ _ _ fun o => ?_)
    beta_reduce
    with_reducible exact @ends_ite _ _ (_) _ hk
  induction i generalizing m w X Y Z with
  | zero => rw [folds]; exact last X Y Z; intro _ _ h; cases h
  | succ i ih =>
    match m with
    | m + 2 => rw [folds]; exact pre_fold _ _ _ _ _ _ _ _ fun r X Y Z => ih _ _ _ _ _
    | 0 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
    | 1 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h

theorem pre_check (τ : ℕ → S) (cs : List (Claim S)) (k : Plan S) (hk : Post k false) : Pre (check τ cs k) false := by
  unfold check
  split
  · trivial
  · simp only [Pre]; exact ⟨trivial, fun γ => pre_folds τ k hk _ _ _ _ _ _⟩

theorem post_spend (Γ : Suite) (H pk t) (s1 : Vec 5 S) (w n : ℕ) (m : Option Bytes) (rs : List (Γ.Ready S)) :
    Post (spend Γ H pk t s1 w n m rs) m.isSome := by
  induction n generalizing m rs with
  | zero => rw [spend]; trivial; all_goals simp
  | succ n ih =>
    match m, rs with
    | m, [] => rw [spend]; trivial; all_goals simp
    | none, r :: rs => rw [spend]; simp only [Post]; exact fun m => ih (some m) _
    | some m, r :: rs =>
      rw [spend]
      refine post_byShows _ (fun left => ?_) _ _
      split
      · simp only [Post]; exact ⟨trivial, Post.mono (ih none _) _⟩
      · exact ih (some m) _

theorem pre_programIn (Γ : Suite) (H E) (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (task : Task p) :
    Pre (programIn Γ H E n s1 τ task) false := by
  cases task with
  | keygen =>
    simp only [programIn]; split
    · refine pre_bySums _ (fun k cs => pre_check _ _ _ ?_) _ _
      cases k with
      | none => trivial
      | some k => simp only [Option.elim, Post]; exact post_byShows _ (fun x => by simp [Post]) _ _
    · trivial
  | sign name w B =>
    simp only [programIn]; split
    · exact pre_bySums _ (fun k cs => pre_check _ _ _ (post_spend _ _ _ _ _ _ _ none _)) _ _
    · trivial
end Gyre.Engine
