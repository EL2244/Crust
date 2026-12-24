import Gyre.Records.Quantum.Proof.Defs
import Common.Tools.Calls
import Common.Tools.Prog
/-! # Honest code calls the oracle a bounded number of times in one move -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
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
theorem use (x : Service p.N π) (n : ℕ := 0) : Busy (use x) n := .call_zero rfl _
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
theorem none {Q : Type} {R : Q → Type} {o : Q → Bool} {n} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := .each h
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signOn (i u) (x : Node p π) : Busy (signOn enc i u x) 1 := .bind (b := 0) (hash _) fun _ => use _
theorem checked (c : Record p π) (i u d s) (n : ℕ := 0) : Busy (checked enc c i u d s) n := elim _ fun _ => .ite trivial (use _ n)
theorem signedBy (c i u s) (x : Node p π) : Busy (signedBy enc c i u x s) 1 := .bind (b := 0) (hash _) fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Busy (tagsOn x sid y) (p.N * 2) :=
  .each fun _ => elim _ fun _ => .bind (b := 1) (ask _) fun _ => .map (ask _)
theorem valid (x : Proc p π) (b y τ) : Busy (valid enc x b y τ) (p.N * 2) := .map <| .each fun i => .ite trivial <| by
  split
  exacts [.bind (b := 1) (ask _) fun _ => .map (ask _), checked (n := 2) .., trivial]
theorem card_le (G : Finset (Party p)) : #G ≤ p.N := (card_le_univ _).trans (by simp)
theorem part (x : Proc p π) (sid d G b a) : Busy (part x sid d G b a) (p.N * 3) := by
  unfold Typed.part
  refine (foldlM (n := 3) (fun _ _ => ?_) _ _).mono (Nat.mul_le_mul_right _ (by rw [length_toList]; exact card_le _))
  exact .bind (b := 2) (ask _) fun _ => .bind (b := 1) (ask _) fun _ => .bind (b := 0) (ask _) fun _ => trivial
theorem masked (s c sid i l κ k) : Busy (masked (p := p) (π := π) s c sid i l κ k) 1 := (ask _).map
theorem gamma (sid i d) : Busy (gamma (p := p) (π := π) sid i d) 2 := .bind (b := 1) (hash _) fun _ => ask _
theorem linkTo (σ : Drawn p π) (a i u c ek) : Busy (linkTo σ a i u c ek) 0 := by
  unfold Typed.linkTo; split
  exacts [elim _ fun _ => use _, elim _ fun _ => use _, use _]
theorem named (c : Record p π) : Busy (named c) 2 := .bind (b := 1) (hash _) fun _ => .map (hash _)
theorem sound (u) (c : Record p π) (s) : Busy (sound enc u c s) (p.N * 1) := .map (.each fun _ => .ite (signedBy ..) trivial)
theorem vetted (c : Record p π) (task M a o) : Busy (vetted enc c task M a o) (p.N * 1 + p.N * (p.N * 1)) :=
  (Calls.each fun _ => elim _ fun _ => signedBy ..).bind fun _ =>
    (Calls.each fun _ => Calls.each fun _ => elim _ fun _ => (signedBy ..).map).bind fun _ => .pure _ 0
theorem roll (c : Committee p) (M : Members p) : (roll c M).length * 1 ≤ p.N := by
  rw [Typed.roll, List.length_mergeSort, mul_one]; exact (List.length_filter_le ..).trans_eq List.length_finRange
theorem deal (σ) (x : Proc p π) (M a o) : Busy (deal enc σ x M a o) (p.N * p.N + 5 * p.N + 4) := by
  refine .bind_le (b := 4 * p.N + 4) (vetted ..) (fun _ => .ite trivial ?_) (by simp; omega)
  refine .bind_le (b := 4 * p.N + 3) (hash _) (fun _ => .sample_bind fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * p.N + 3) (none fun l => by split; exacts [trivial, linkTo .., trivial]) (fun _ => .ite trivial ?_) (by omega)
  exact .mono (.bind (.each fun _ => .ite (ask _) trivial) fun _ => .bind (.each fun _ => .ite (.map (ask _)) trivial) fun _ =>
    .bind (.each fun _ => elim _ fun _ => .map (masked ..)) fun _ => .bind ((mapM (fun _ => hash _) _).mono (roll ..)) fun _ =>
    .bind (gamma ..) fun _ => .bind (signOn ..) fun _ => .pure _ 0) (by omega)
theorem unmask (x : Proc p π) (b i w a) : Busy (unmask x b i w a) 2 := by
  unfold Typed.unmask
  dsimp only
  split <;> exact .bind (a := 0) (b := 2) (by first | exact use _ | trivial) fun _ => .bind (b := 1) (ask _) fun _ =>
    .bind (b := 0) (ask _) fun _ => trivial
theorem test (x : Proc p π) (b D h w s a) : Busy (test enc mat x b D h w s a) (7 * p.N + 2) := by
  refine .bind_le (b := 6 * p.N + 2) (.map (.each fun _ => elim _ fun _ => signedBy ..)) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (a := p.N * 1 + (p.N * 2 + 0)) (b := 3 * p.N + 2) (.bind (.each fun _ => hash _) fun _ =>
    .bind (.each fun _ => .ite (elim _ fun _ => gamma ..) trivial) fun _ => .pure _ 0) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (b := p.N + 2) (.each (a := 2) fun _ => elim _ fun _ => unmask ..) (fun _ => .ite ?_ ?_) (by omega)
  · exact .bind_le (b := 0) (.each (a := 1) fun _ => .ite (signOn ..) trivial) (fun _ => trivial) (by omega)
  · refine .bind_le (b := 2) (.each (a := 1) fun _ => by split; exacts [.map (ask _), trivial]) (fun _ => .ite ?_ trivial) (by omega)
    split
    exacts [.mono (.map (hash _)) one_le_two, .bind (b := 1) (.map (hash _)) fun _ => .map (hash _)]
theorem vouching (l sid V) : Busy (vouching (p := p) (π := π) l sid V) 1 := hash _
theorem sharing (l k sid V v) : Busy (sharing (p := p) (π := π) l k sid V v) 2 := .bind (b := 1) (hash _) fun _ => hash _
theorem allowed (c : Record p π) (a k m) (σ : Option (Sigs p π)) : Busy (allowed enc c a k m σ) 1 := by
  cases σ
  exacts [.map (hash _), .bind (b := 0) (hash _) fun _ => .map (none fun _ => checked ..)]
theorem reach (σ : Drawn p π) (x) : Busy (reach σ x) 0 := .map (none fun _ => .ite (linkTo ..) trivial)
theorem signGifts (i) (d : Duty p π) (sid V a) : Busy (signGifts enc i d sid V a) (p.N + 1) :=
  .bind ((mapM (fun _ => elim _ fun _ => hash _) _).mono (roll ..)) fun _ => .bind (b := 0) (signOn ..) fun _ => trivial
theorem step (n) (x : Proc p π) (b mv s) : Busy (step enc mat Γ H E n x b mv s) (3 * (p.N * p.N) + 7 * p.N + 4) := by
  unfold Typed.step
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · split
    · exact .bind_le (b := 1) (signedBy ..) (fun _ => .ite trivial (.bind (b := 0) (masked ..) fun _ => trivial)) (by omega)
    · trivial
  · exact .ite (.map (use _ _)) trivial
  · exact .bind_le (hash _) (fun _ => .ite trivial (.map (tagsOn ..))) (by omega)
  · exact .bind_le (b := p.N * 2 + 0) (hash _) (fun _ => .bind (valid ..) fun _ => trivial) (by omega)
  · exact .ite trivial (.map (.mono (test ..) (by omega)))
  split
  swap; · trivial
  rename_i V _ _
  have hD := card_le V.D
  split
  · refine (mapM (n := 1) (fun _ => elim _ fun _ => hash _) _).bind_le (b := 3 * (p.N * p.N)) (fun _ => ?_) (by simp; omega)
    split
    swap; · trivial
    refine .ite trivial ((mapM (n := p.N * 3) (fun _ => ?_) _).bind_le (fun _ => .pure _ 0) (by simp; nlinarith))
    split; exacts [.ite (part ..) trivial, trivial]
  · split
    exacts [.ite (.mono (.map (.map (hash _))) (by omega)) trivial, trivial]
  · split
    exacts [.bind_le (ask _) (fun _ => .map (.map (hash _))) (by omega), trivial]
  · refine .bind_le (b := p.N * 2) (hash _) (fun _ => ?_) (by omega)
    split
    exacts [.map (tagsOn ..), trivial]
  · refine .bind_le (b := p.N * 2 + 1) (hash _) (fun _ => ?_) (by omega)
    split
    exacts [.bind (valid ..) fun _ => .ite (.map (.map (hash _))) trivial, trivial]
  · refine .bind_le (b := 1) (allowed ..) (fun _ => ?_) (by omega)
    split
    exacts [.ite (.map (.map (hash _))) trivial, trivial]
  · refine .bind_le (b := p.N * 2 + 2) (sharing ..) (fun _ => ?_) (by omega)
    split
    · exact .bind (tagsOn ..) fun _ => trivial
    · refine .bind_le (b := p.N * 2 + 2) (reach ..) (fun _ => ?_) (by omega)
      split
      swap; · trivial
      exact .mono (.bind (.each fun _ => elim _ fun _ => .map (ask _)) fun _ => .bind (.map (hash _)) fun _ =>
        .bind (signGifts ..) fun _ => .pure _ 0) (by omega)
    · exact .bind_le (b := 0) (.map (hash _)) (fun _ => trivial) (by omega)
    · trivial
  · refine .bind_le (b := p.N * 2 + 3) (.each fun _ => sharing ..) (fun _ => ?_) (by omega)
    split
    swap; · trivial
    refine .bind (valid ..) fun _ => .ite trivial (.bind (b := 2) (.map (hash _)) fun _ => ?_)
    split
    exacts [.bind (b := 1) (hash _) fun _ => .bind (b := 0) (hash _) fun _ => trivial, trivial]
  · trivial
theorem purposeOf (label origin) (old : Option (Digest × List π.kem.EK)) (f T ids) : Busy (purposeOf (p := p) label origin old f T ids) 2 :=
  .bind (a := 1) (b := 1) (elim _ fun _ => hash _) fun _ => hash _
theorem enlist (σ : Drawn p π) (disk i job c s) : Busy (enlist enc σ disk i job c s) (p.N + 4) := by
  have held (o : Option (Held p π)) (f : Held p π → Node p π) (g : Held p π → Digest → Node p π) (k : Held p π → Digest → Digest → Option (Duty p π)) :
      Busy (o.elim (pure Option.none) fun a => Typed.hash (f a) >>= fun d => Typed.hash (g a d) >>= fun t => pure (k a d t)) 2 :=
    elim _ fun _ => .bind (b := 1) (hash _) fun _ => .bind (b := 0) (hash _) fun _ => trivial
  unfold Typed.enlist
  dsimp only
  split
  · exact .bind_le (b := 0) (held ..) (fun _ => trivial) (by omega)
  · exact .bind_le (b := p.N * 1 + (1 + 0)) (named _) (fun _ => .bind (sound ..) fun _ =>
      .ite (.bind (.map (hash _)) fun _ => trivial) trivial) (by omega)
  · exact .bind_le (b := p.N * 1 + (2 + 0)) (named _) (fun _ => .bind (sound ..) fun _ =>
      .ite (.bind (held ..) fun _ => trivial) trivial) (by omega)
theorem welcome (σ : Drawn p π) (disk j who key c s sid V g n) : Busy (welcome enc σ disk j who key c s sid V g n) (3 * p.N + 7) := by
  refine .bind_le (b := 3 * p.N + 5) (named _) (fun _ => .bind_le (b := 3 * p.N + 3) (named _) (fun _ => ?_) (by omega)) (by omega)
  dsimp only
  split
  swap; · trivial
  exact .bind_le (b := 1 + (1 + (p.N * 2 + (1 + 0)))) (sound ..) (fun _ => .ite trivial <| .bind (hash _) fun _ => .bind (hash _) fun _ =>
    .bind (.each fun _ => elim _ fun _ => .bind (b := 1) (hash _) fun _ => .bind (b := 0) (signedBy ..) fun _ => trivial) fun _ =>
    .bind (hash _) fun _ => trivial) (by omega)
theorem receipt (k : Held p π) : Busy (receipt enc k) 1 := .map (signOn ..)
theorem sieve (m : Mem p π) (mv) : Busy (sieve Γ H E m mv) (p.N * 2 + 1) := by
  unfold Lifted.sieve
  split
  swap; · trivial
  split
  swap; · trivial
  refine .ite trivial ?_
  split
  exacts [(vouching ..).map.mono (by omega), (Calls.each fun _ => sharing ..).map.mono (by omega), (hash _).map.mono (by omega), trivial]
theorem checkList (σ) (x : Proc p π) (M a o) : Busy (checkList enc σ x M a o) (p.N * p.N + p.N + 1) :=
  (vetted ..).bind_le (b := 1) (fun _ => .ite trivial ((hash _).bind_le (b := 0 + 0)
    (fun _ => .bind (none fun l => .ite (linkTo ..) trivial) fun _ => .pure _ 0) (by omega))) (by ring_nf; omega)
theorem parcels (x : Proc p π) (sid M o links k u) : Busy (parcels x sid M o links k u) (3 * p.N) := by
  refine (Calls.each (a := 2) fun _ => elim _ fun _ => ?_).bind_le
    (fun _ => ((mapM (fun _ => hash _) _).mono (roll ..)).map) (by omega)
  split; exacts [(ask _).bind fun _ => (masked ..).bind fun _ => .pure _ 0, trivial]
theorem wrapped (x : Proc p π) (sid V links share) : Busy (wrapped x sid V links share) (p.N * 1) :=
  .each fun _ => elim _ fun _ => .map (ask _)
variable [Inhabited π.kem.EK]
theorem drive (keys : Public p.N π) (mv s) : Busy (drive enc mat Γ H E keys mv s) (3 * (p.N * p.N) + 7 * p.N + 8) := by
  unfold Typed.drive
  split
  · refine .bind_le (b := 1) (purposeOf ..) (fun _ => ?_) (by omega)
    split
    swap; · trivial
    refine .bind (a := 0) (b := 1) (use _) fun _ => ?_
    exact .bind (b := 0) (signOn ..) fun _ => trivial
  · exact .map (use _ _)
  · exact .ite trivial (.bind_le (b := 1 + 0) (hash _) (fun _ => .bind (signOn ..) fun _ => trivial) (by omega))
  · refine .bind_le (b := 2) (enlist ..) (fun _ => ?_) (by omega)
    split
    swap; · trivial
    refine .ite trivial (.bind (a := 0) (b := 2) (closed' _ _) fun _ => ?_)
    exact .bind (b := 1) (ask _) fun _ => .bind (b := 0) (signOn ..) fun _ => trivial
  · refine .bind_le (b := p.N * 1 + 1) (welcome ..) (fun _ => ?_) (by omega)
    split
    swap; · trivial
    refine .bind (.each fun _ => elim _ fun _ => .bind (a := 0) (b := 1) (use _) fun _ => ?_) fun _ => ?_
    · exact .bind (b := 0) (ask _) fun _ => trivial
    split
    exacts [.map (receipt ..), trivial]
  · trivial
  · split
    exacts [.mono (.map (hash _)) (by omega), trivial]
  · exact .mono (.map (deal ..)) (by omega)
  · exact elim _ fun _ => (step ..).mono (by omega)
  · trivial
end Busy
theorem busy_drive [Inhabited π.kem.EK] (enc mat Γ H E) (keys : Public p.N π) (mv s) : Busy (drive enc mat Γ H E keys mv s) (busy p) :=
  (Busy.drive ..).mono (by unfold busy; nlinarith)
end Gyre.Records.Typed.Lifted
