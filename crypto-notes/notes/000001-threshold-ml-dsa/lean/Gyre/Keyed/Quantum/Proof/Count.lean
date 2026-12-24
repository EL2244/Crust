import Gyre.Keyed.Quantum.Proof.Defs
import Common.Tools.Calls
import Common.Tools.Prog
/-! # Honest code calls the oracle a bounded number of times in one move -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
variable {p : Setup} {π : Primitives} {α β γ : Type}

/-- At most `n` calls of the oracle. -/
abbrev Busy (c : Code p π α) (n : ℕ) : Prop := c.Calls Sum.isRight n
namespace Busy
theorem closed' {Q : Type} {R : Q → Type} {o : Q → Bool} (c : Prog Empty Nil α) (n : ℕ) : (closed c : Prog Q R α).Calls o n := by
  induction c with
  | ret => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem ask (x : In p π) : Busy (ask x) 1 := .call_one _
theorem hash (x : Node p π) : Busy (hash x) 1 := .call_one _
theorem use (x : Service p.N π) : Busy (use x) 0 := .call_zero rfl _
theorem elim {Q : Type} {R : Q → Type} {o : Q → Bool} (x : Option γ) {v : α} {f : γ → Prog Q R α} {n} (hf : ∀ a, (f a).Calls o n) :
    (x.elim (pure v) f).Calls o n := by cases x; exacts [trivial, hf _]
theorem mapM {Q : Type} {R : Q → Type} {o : Q → Bool} {f : γ → Prog Q R α} {n} (h : ∀ i, (f i).Calls o n) (l : List γ) :
    (l.mapM f).Calls o (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind_le (fun _ => ih.bind fun _ => .pure _ 0) (by simp [Nat.succ_mul]; omega)
theorem foldlM {Q : Type} {R : Q → Type} {o : Q → Bool} {f : α → γ → Prog Q R α} {n} (h : ∀ a i, (f a i).Calls o n) (l : List γ) (a) :
    (l.foldlM f a).Calls o (l.length * n) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b).bind_le ih (by simp [Nat.succ_mul]; omega)
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signOn (i u) (x : Node p π) : Busy (signOn enc i u x) 1 := (hash x).bind_le (b := 0) (fun _ => by exact use _) le_rfl
theorem checked (i u d s) : Busy (checked (p := p) (π := π) enc i u d s) 0 := elim _ fun _ => use _
theorem signedBy (i u s) (x : Node p π) : Busy (signedBy enc i u x s) 1 := (hash x).bind fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Busy (tagsOn x sid y) (p.N * 2) :=
  Calls.each fun _ => elim _ fun _ => (ask _).bind fun _ => (ask _).map
theorem valid (x : Proc p π) (b y τ) : Busy (valid enc x b y τ) (p.N * 2) := Calls.map <| Calls.each fun i => by
  split; exacts [(ask _).bind fun _ => (ask _).map, (checked ..).mono (by omega), trivial]
theorem card_le (G : Finset (Party p)) : #G ≤ p.N := (card_le_univ _).trans (by simp)
theorem part (x : Proc p π) (sid d G b a) : Busy (part x sid d G b a) (p.N * 3) :=
  (foldlM (n := 3) (fun _ _ => (ask _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => .pure _ 0) _ _).mono
    (Nat.mul_le_mul_right _ (by rw [length_toList]; exact card_le _))
theorem masked (s c sid i l κ k) : Busy (masked (p := p) (π := π) s c sid i l κ k) 1 := (ask _).map
theorem gamma (sid i d) : Busy (gamma (p := p) (π := π) sid i d) 2 := (hash _).bind_le (b := 1) (fun _ => by exact ask _) le_rfl
theorem vetted (c : Record p π) (task M a o) : Busy (vetted enc c task M a o) (p.N * 1 + p.N * (p.N * 1)) :=
  (Calls.each fun _ => elim _ fun _ => signedBy ..).bind fun _ =>
    (Calls.each fun _ => Calls.each fun _ => elim _ fun _ => (signedBy ..).map).bind fun _ => .pure _ 0
theorem roll (M : Members p) : (roll M).length * 1 ≤ p.N := by
  simpa [Typed.roll] using List.length_filter_le _ (List.finRange p.N)
theorem deal (c : Record p π) (x M a o) : Busy (deal enc c x M a o) (p.N * p.N + 5 * p.N + 4) := by
  refine (vetted ..).bind_le (b := 4 * p.N + 4) (fun _ => .ite trivial ((hash _).bind_le (b := 4 * p.N + 3) (fun _ _ =>
    (Calls.each (a := 0) fun l => ?_).bind_le (b := 4 * p.N + 3) (fun _ => .ite trivial ?_) (by omega)) (by omega))) (by ring_nf; omega)
  · split; exacts [trivial, use _]
  · refine Calls.bind_le (a := p.N * 1) (b := 3 * p.N + 3) (Calls.each fun _ => ask _) (fun _ => ?_) (by omega)
    refine Calls.bind_le (a := p.N * 1) (b := 2 * p.N + 3) (Calls.each fun _ => (ask _).map) (fun _ => ?_) (by omega)
    refine Calls.bind_le (a := p.N * 1) (b := p.N + 3) (Calls.each fun _ => elim _ fun _ => (masked ..).map) (fun _ => ?_) (by omega)
    exact ((mapM (fun _ => hash _) _).mono (roll _)).bind fun _ => (gamma ..).bind fun _ => (signOn ..).bind fun _ => .pure _ 0
theorem unmask (x : Proc p π) (b i w a) : Busy (unmask x b i w a) 2 := by
  unfold Typed.unmask; dsimp only
  split <;> first | exact (ask _).bind fun _ => (ask _).bind fun _ => .pure _ 0 | exact (use _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => .pure _ 0
theorem test (c : Record p π) (x b D h w s a) : Busy (test enc mat c x b D h w s a) (7 * p.N + 2) := by
  refine (Calls.map (Calls.each fun _ => elim _ fun _ => signedBy ..)).bind_le (b := 6 * p.N + 2) (fun _ => .ite trivial
    (Calls.bind_le (a := 3 * p.N) (b := 3 * p.N + 2) ((Calls.each fun _ => hash _).bind_le (fun _ =>
      (Calls.each fun _ => elim _ fun _ => gamma ..).bind fun _ => .pure _ 0) (by omega)) (fun _ => .ite trivial
      ((Calls.each fun _ => elim _ fun _ => unmask ..).bind_le (b := p.N + 2) (fun _ => .ite ?_ ?_) (by omega))) (by omega))) (by omega)
  · exact (Calls.each (a := 1) fun _ => .ite (signOn ..) (.pure _ _)).bind_le (fun _ => .pure _ 0) (by omega)
  · refine (Calls.each (a := 1) fun _ => ?_).bind_le (b := 2) (fun _ => .ite ?_ trivial) (by omega)
    · split; exacts [(ask _).map, trivial]
    · split; exacts [(hash _).map.mono (by omega), (hash _).map.bind fun _ => (hash _).map]
theorem vouching (l sid V) : Busy (vouching (p := p) (π := π) l sid V) 1 := hash _
theorem sharing (l k sid V v) : Busy (sharing (p := p) (π := π) l k sid V v) 2 := (hash _).bind fun _ => hash _
theorem allowed (a k m) (σ : Option (Sigs p π)) : Busy (allowed enc a k m σ) 1 := by
  cases σ; exacts [(hash _).map, (hash _).bind_le (fun _ => (Calls.each fun _ => checked ..).map) (by omega)]
theorem step (c n x) (b : Batch p π) (mv s) : Busy (step enc mat Γ H E c n x b mv s) (3 * (p.N * p.N) + 7 * p.N + 3) := by
  unfold Typed.step; dsimp only
  split
  · split; exacts [(signedBy ..).bind_le (fun _ => .ite trivial ((masked ..).bind fun _ => .pure _ 0)) (by omega), trivial]
  · exact .ite ((use _).map.mono (by omega)) trivial
  · exact (hash _).bind_le (fun _ => .ite trivial (tagsOn ..).map) (by omega)
  · exact (hash _).bind_le (fun _ => (valid ..).bind fun _ => .pure _ 0) (by omega)
  · exact .ite trivial ((test ..).map.mono (by omega))
  · split
    swap; · trivial
    rename_i V _ _
    have hD := card_le V.D
    split
    · refine (mapM (n := 1) (fun _ => elim _ fun _ => hash _) _).bind_le (b := 3 * (p.N * p.N)) (fun _ => ?_) (by simp; omega)
      split
      swap; · trivial
      refine .ite trivial ((mapM (n := p.N * 3) (fun _ => ?_) _).bind_le (fun _ => .pure _ 0) (by simp; nlinarith))
      split; exacts [.ite (part ..) trivial, trivial]
    · split; exacts [.ite ((hash _).map.map.mono (by omega)) trivial, trivial]
    · split; exacts [(ask _).bind_le (fun _ => (hash _).map.map) (by omega), trivial]
    · refine (vouching ..).bind_le (b := p.N * 2) (fun _ => ?_) (by omega)
      split; exacts [(tagsOn ..).map, trivial]
    · refine (vouching ..).bind_le (b := p.N * 2 + 1) (fun _ => ?_) (by omega)
      split; exacts [(valid ..).bind fun _ => .ite (hash _).map.map trivial, trivial]
    · refine (allowed ..).bind_le (b := 1) (fun _ => ?_) (by omega)
      split; exacts [.ite (hash _).map.map trivial, trivial]
    · refine (sharing ..).bind_le (b := p.N * 2 + 1) (fun _ => ?_) (by omega)
      split; exacts [(tagsOn ..).bind_le (fun _ => .pure _ 0) (by omega), (hash _).map.bind_le (fun _ => .pure _ 0) (by omega), trivial]
    · refine (Calls.each fun _ => sharing ..).bind_le (b := p.N * 2 + 3) (fun _ => ?_) (by omega)
      split
      swap; · trivial
      refine (valid ..).bind fun _ => .ite trivial ((hash _).map.bind (b := 2) fun _ => ?_)
      split; exacts [(hash _).bind fun _ => (hash _).bind fun _ => .pure _ 0, trivial]
    · trivial
theorem drive (keys : Public p.N π) (mv s) : Busy (drive enc mat Γ H E keys mv s) (3 * (p.N * p.N) + 7 * p.N + 4) := by
  unfold Typed.drive
  split
  · exact .ite ((signOn ..).map.mono (by omega)) trivial
  · refine .ite (Calls.mono (a := p.N * 0) (.map (Calls.each fun _ => ?_)) (by omega)) trivial; exact use _
  · exact (use _).map.mono (by omega)
  · exact elim _ fun _ => (hash _).bind_le (fun _ => (signOn ..).bind fun _ => .pure _ 0) (by omega)
  · refine (Calls.each fun _ => signedBy ..).bind_le (b := 4) (fun _ => ?_) (by omega)
    dsimp only
    split
    swap; · trivial
    refine .ite trivial (Calls.bind (a := 2) ?_ fun _ => (closed' _ 0).bind fun _ => (ask _).bind fun _ => (signOn ..).bind fun _ => .pure _ 0)
    unfold naming; split; exacts [(hash _).map.mono (by omega), (hash _).bind fun _ => (hash _).map]
  · trivial
  · split; exacts [(hash _).map.mono (by omega), trivial]
  · exact (deal ..).map.mono (by omega)
  · exact elim _ fun _ => (step ..).mono (by omega)
  · trivial
theorem sieve (m : Mem p π) (mv) : Busy (sieve Γ H E m mv) (p.N * 2 + 1) := by
  unfold Lifted.sieve
  split
  swap; · trivial
  split
  swap; · trivial
  refine .ite trivial ?_
  split
  exacts [(vouching ..).map.mono (by omega), (Calls.each fun _ => sharing ..).map.mono (by omega), (hash _).map.mono (by omega), trivial]
theorem checkList (c : Record p π) (x M a o) : Busy (checkList enc c x M a o) (p.N * p.N + p.N + 1) :=
  (vetted ..).bind_le (b := 1) (fun _ => .ite trivial ((hash _).bind_le (b := p.N * 0 + 0) (fun _ => (Calls.each fun l => use (.link x.party l)).bind fun _ => .pure _ 0) (by omega)))
    (by ring_nf; omega)
theorem parcels (x : Proc p π) (sid M o k u) : Busy (parcels x sid M o k u) (3 * p.N) := by
  refine (Calls.each (a := 2) fun _ => elim _ fun _ => Calls.bind_le (a := 0) (b := 2) (.ite (.pure _ _) (use _)) (fun _ => ?_) le_rfl).bind_le
    (fun _ => ((mapM (fun _ => hash _) _).mono (roll _)).map) (by omega)
  split; exacts [(ask _).bind fun _ => (masked ..).bind fun _ => .pure _ 0, trivial]
end Busy
theorem busy_drive (enc mat Γ H E) (keys : Public p.N π) (mv s) : Busy (drive enc mat Γ H E keys mv s) (busy p) :=
  (Busy.drive ..).mono (by unfold busy; nlinarith)
end Gyre.Keyed.Typed.Lifted
