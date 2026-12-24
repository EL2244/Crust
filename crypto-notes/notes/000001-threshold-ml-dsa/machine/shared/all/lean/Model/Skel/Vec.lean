import Model.Skel.Par
namespace Skel
open Dist Prog

variable {Q Q₁ Q₂ A α σ : Type}

theorem StateMap.post [DecidableEq A] {S' S : Sys Q A} {φ} (H : StateMap S' S φ) (h : Hist Q A)
    (G : S.σ → Rat) : (post S h).E G = (post S' h).E (fun s => G (φ s)) := by
  induction h generalizing G with
  | nil => exact H.init G
  | cons x h ih =>
    obtain ⟨q, a⟩ := x
    rw [E_post_cons, E_post_cons, ih]
    exact E_congr _ (fun s => by rw [H.step])

theorem StateMap.beh [DecidableEq A] {S' S : Sys Q A} {φ} (H : StateMap S' S φ) :
    Skel.beh S = Skel.beh S' := funext (fun h => H.post h (fun _ => 1))

/-- A step on the addressed entry of a list of states; an address out of range aborts. -/
def vecStep (st : Step σ Q A) : Step (List σ) (Nat × Q) A := fun l q =>
  match l[q.1]? with
  | none => Dist.zero
  | some s => (st s q.2).map (fun r => (r.1, l.set q.1 r.2))

/-- n independent copies of a system. -/
@[reducible] def vec (S : Sys Q A) (n : Nat) : Sys (Nat × Q) A where
  σ := List S.σ
  init := iid S.init n
  step := vecStep S.step

def split : Nat × Q → Q ⊕ (Nat × Q)
  | (0, q) => .inl q
  | (i + 1, q) => .inr (i, q)

theorem vec_zero_map (S : Sys Q A) : StateMap (abortSys (Nat × Q) A) (vec S 0) (fun _ => []) :=
  ⟨fun G => by simp [iid], fun _ q G => by simp [vecStep]⟩

theorem vec_succ_map (S : Sys Q A) (n : Nat) :
    StateMap (relabel split (par S (vec S n))) (vec S (n+1)) (fun s => s.1 :: s.2) := by
  refine ⟨fun G => by simp [iid], fun s q G => ?_⟩
  obtain ⟨i, q⟩ := q
  cases i with
  | zero => simp [vecStep, split]
  | succ i =>
    simp only [vecStep, split, List.getElem?_cons_succ, E_map]
    cases s.2[i]? <;> simp

theorem Pot.vec [DecidableEq A] {b : Nat} {uA : List A} {P S : Sys Q A} {R : Rat} {V}
    (H : Pot b uA (beh P) (beh S) R V) (n : Nat) :
    ∃ W, Pot b uA (beh (Skel.vec P n)) (beh (Skel.vec S n)) (R ^ n) W := by
  induction n with
  | zero =>
    rw [(vec_zero_map P).beh, (vec_zero_map S).beh, Rat.pow_zero]; exact ⟨_, Pot.abort b uA⟩
  | succ n ih =>
    obtain ⟨W, hW⟩ := ih
    rw [(vec_succ_map P n).beh, (vec_succ_map S n).beh, Rat.pow_succ, Rat.mul_comm]
    exact ⟨_, (H.par hW).relabel _⟩

/-- Key generation's system beside n interleaved copies of a block. -/
theorem par_vec_renyi [DecidableEq A] {b : Nat} {uQ₁ : List Q₁} {uQ : List Q} {uA : List A}
    (hQ₁ : ∀ q, q ∈ uQ₁) (hQ : ∀ q, q ∈ uQ) (hn : uA.Nodup) (hA : ∀ a, a ∈ uA)
    {P₁ S₁ : Sys Q₁ A} {R₁ : Rat} (H₁ : HistRenyi b P₁ S₁ R₁)
    {P S : Sys Q A} {R : Rat} (H : HistRenyi b P S R) (n : Nat) :
    SysRenyi b (par P₁ (vec P n)) (par S₁ (vec S n)) (R₁ * R ^ n) := by
  obtain ⟨V, hV⟩ := (pot_of_histRenyi hQ hn hA H).vec n
  exact sysRenyi_of_pot hn hA ((pot_of_histRenyi hQ₁ hn hA H₁).par hV)

def SysDom (F : Rat) (P S : Sys Q A) : Prop :=
  ∀ (α : Type) (T : Prog Q A α), Dom F (T.out P) (T.out S)

def Prog.mapQ (e : Q₁ → Q₂) : Prog Q₁ A α → Prog Q₂ A α
  | .ret x => .ret x
  | .ask q k => .ask (e q) (fun a => (k a).mapQ e)
  | .coin d k => .coin d (fun b => (k b).mapQ e)

theorem out_relabel (e : Q₁ → Q₂) (S : Sys Q₂ A) (T : Prog Q₁ A α) :
    Eqv (T.out (relabel e S)) ((T.mapQ e).out S) := by
  have : ∀ (T : Prog Q₁ A α) s, T.run (relabel e S).step s = (T.mapQ e).run S.step s := by
    intro T
    induction T with
    | ret x => intro s; rfl
    | ask q k ih => intro s; simp only [Prog.run, Prog.mapQ, ih]
    | coin d k ih => intro s; simp only [Prog.run, Prog.mapQ, ih]
  intro g; simp only [Prog.out, this]

def absorbR (X : Sys Q₂ A) : Prog (Q₁ ⊕ Q₂) A α → X.σ → Prog Q₁ A α
  | .ret x, _ => .ret x
  | .ask (.inl q) k, t => .ask q (fun a => absorbR X (k a) t)
  | .ask (.inr q) k, t => .coin (X.step t q) (fun r => absorbR X (k r.1) r.2)
  | .coin d k, t => .coin d (fun b => absorbR X (k b) t)

def absorbL (X : Sys Q₁ A) : Prog (Q₁ ⊕ Q₂) A α → X.σ → Prog Q₂ A α
  | .ret x, _ => .ret x
  | .ask (.inl q) k, t => .coin (X.step t q) (fun r => absorbL X (k r.1) r.2)
  | .ask (.inr q) k, t => .ask q (fun a => absorbL X (k a) t)
  | .coin d k, t => .coin d (fun b => absorbL X (k b) t)

theorem out_absorbR (S : Sys Q₁ A) (X : Sys Q₂ A) (T : Prog (Q₁ ⊕ Q₂) A α) :
    Eqv (T.out (par S X)) ((Prog.coin X.init (absorbR X T)).out S) := by
  have : ∀ (T : Prog (Q₁ ⊕ Q₂) A α) s t (g : α → Rat),
      (T.run (par S X).step (s, t)).E (fun r => g r.1)
        = ((absorbR X T t).run S.step s).E (fun r => g r.1) := by
    intro T
    induction T with
    | ret x => intro s t g; simp [Prog.run, absorbR]
    | ask q k ih =>
      intro s t g
      cases q <;> simp only [Prog.run, absorbR, E_bind, E_map] <;>
        exact E_congr _ (fun r => ih r.1 _ _ g)
    | coin d k ih => intro s t g; simp only [Prog.run, absorbR, E_bind]; exact E_congr _ (fun b => ih b s t g)
  intro g
  simp only [Prog.out, E_map, E_bind, Prog.run]
  exact E_congr _ (fun s => E_congr _ (fun t => this T s t g))

theorem out_absorbL (X : Sys Q₁ A) (S : Sys Q₂ A) (T : Prog (Q₁ ⊕ Q₂) A α) :
    Eqv (T.out (par X S)) ((Prog.coin X.init (absorbL X T)).out S) := by
  have : ∀ (T : Prog (Q₁ ⊕ Q₂) A α) s t (g : α → Rat),
      (T.run (par X S).step (t, s)).E (fun r => g r.1)
        = ((absorbL X T t).run S.step s).E (fun r => g r.1) := by
    intro T
    induction T with
    | ret x => intro s t g; simp [Prog.run, absorbL]
    | ask q k ih =>
      intro s t g
      cases q <;> simp only [Prog.run, absorbL, E_bind, E_map] <;>
        exact E_congr _ (fun r => ih r.1 _ _ g)
    | coin d k ih => intro s t g; simp only [Prog.run, absorbL, E_bind]; exact E_congr _ (fun b => ih b s t g)
  intro g
  simp only [Prog.out, E_map, E_bind, Prog.run]
  rw [E_comm]
  exact E_congr _ (fun s => E_congr _ (fun t => this T s t g))

theorem SysClose.par {δ₁ δ₂ : Rat} {P₁ S₁ : Sys Q₁ A} {P₂ S₂ : Sys Q₂ A}
    (H₁ : SysClose δ₁ P₁ S₁) (H₂ : SysClose δ₂ P₂ S₂) :
    SysClose (δ₁ + δ₂) (Skel.par P₁ P₂) (Skel.par S₁ S₂) := fun α T =>
  ((H₁ α _).congr (out_absorbR P₁ P₂ T).symm (out_absorbR S₁ P₂ T).symm).trans
    ((H₂ α _).congr (out_absorbL S₁ P₂ T).symm (out_absorbL S₁ S₂ T).symm)

theorem SysClose.vec {δ : Rat} {P S : Sys Q A} (H : SysClose δ P S) (n : Nat) :
    SysClose (n * δ) (Skel.vec P n) (Skel.vec S n) := by
  induction n with
  | zero =>
    intro α T
    have := (Close.refl (T.out (abortSys (Nat × Q) A))).congr
      ((vec_zero_map P).out T).symm ((vec_zero_map S).out T).symm
    exact this.mono (by simp)
  | succ n ih =>
    intro α T
    have h1 := (H.par ih) α (T.mapQ split)
    have h2 := (h1.congr (out_relabel split _ T).symm (out_relabel split _ T).symm).congr
      ((vec_succ_map P n).out T).symm ((vec_succ_map S n).out T).symm
    exact h2.mono (by rw [Rat.natCast_add]; grind)

end Skel
