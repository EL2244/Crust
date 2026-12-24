import Gyre.Async.Quantum.Statement.Counts
import Quantum.Proof.BaseLaw
noncomputable section
namespace Quantum
open Classical Common
variable {I Q α β : Type} {R : Q → Type} {S : Regs} {o m : Q → Bool}

def Attacker.at (A : Attacker I Q R α) (i : I) : Attacker Unit Q R α := ⟨A.S, A.start, fun _ => A.tree i⟩
theorem Attacker.Meets.at {A : Attacker I Q R α} {ok q d h} (a : A.Meets o ok q d h) (i : I) : (A.at i).Meets o ok q d h :=
  ⟨a.1, fun _ => a.2 i⟩
theorem toNat_le (hm : ∀ x, m x → o x) (x : Q) : (m x).toNat ≤ (o x).toNat := by
  cases e : m x
  · exact Nat.zero_le _
  · rw [hm x e]
theorem Tree.Caps.marks {t : Tree S Q R α} {ok q d n} (ht : t.Caps o ok q d n) (hm : ∀ x, m x → o x) :
    t.Caps m ok q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨(toNat_le hm x).trans ht.1, fun r =>
      (ih r (ht.2 r)).mono (fun _ => id) le_rfl le_rfl (Nat.sub_le_sub_left (toNat_le hm x) _)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
theorem Attacker.Meets.mono {A : Attacker I Q R α} {ok ok' q d h q' d' h'} (a : A.Meets o ok q d h) (hm : ∀ x, m x → o x)
    (hok : ∀ f, ok f → ok' f) (hq : q ≤ q') (hd : d ≤ d') (hh : h ≤ h') : A.Meets m ok' q' d' h' :=
  ⟨a.1, fun i => ((a.2 i).marks hm).mono hok hq hd hh⟩
theorem Attacker.Meets.weaken {A : Attacker I Q R α} {ok ok' q d h} (a : A.Meets o ok q d h) (hok : ∀ f, ok f → ok' f) :
    A.Meets o ok' q d h := a.mono (fun _ => id) hok le_rfl le_rfl le_rfl
theorem plain_noDraw {f : Prog Q R β} {j : ℕ} (u : Law.Plain o f j) : NoDraw f := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k _ => exact u.elim
  | ask x k ih => exact fun r => ih r (u.2.2 r)
theorem plain_apart {f : Prog Q R β} {j : ℕ} (u : Law.Plain o f j) (hm : ∀ x, o x → m x = false) : Law.Calls m f 0 := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k _ => exact u.elim
  | ask x k ih => exact ⟨by rw [hm x u.1]; rfl, fun r => by rw [Nat.zero_sub]; exact ih r (u.2.2 r)⟩
theorem calls_marks {f : Prog Q R β} {j : ℕ} (u : Law.Calls o f j) (hm : ∀ x, m x → o x) : Law.Calls m f j := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨(toNat_le hm x).trans u.1, fun r =>
      Law.calls_mono (ih r (u.2 r)) (Nat.sub_le_sub_left (toNat_le hm x) _)⟩
theorem plain_stems {stem : Q → Q} {f : Prog Q R β} {j : ℕ} (u : Law.Plain o f j) (l : List Q) : Stems o stem f l j := by
  induction f generalizing j l with
  | ret a => trivial
  | draw p k _ => exact u.elim
  | ask x k ih =>
    refine ⟨u.1, ?_⟩
    split
    · exact fun r => ih r ((u.2.2 r).mono (Nat.sub_le _ _)) l
    · exact ⟨u.2.1, fun r => ih r (u.2.2 r) _⟩

theorem Attacker.Plays.counts {A : Attacker I Q R α} {c ok q d h a j} (hc : A.Plays c) (n : A.Counts o ok q d h a)
    (hok : ∀ f, ok f → Law.Plain o f j) (i : I) :
    (c i).Calls o (d * (Fintype.card A.S.X * j) + h) ∧ (c i).Calls (!o ·) a :=
  ⟨hc.calls (calls_shadow (n.1.2 i) (fun f u => (hok f u).calls) _), hc.calls (by
    have := calls_shadow (j := 0) (n.2.2 i) (fun f u => plain_apart (hok f u) fun x hx => by simp [hx]) A.start
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at this; exact this)⟩

theorem noDraw_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (hf : ∀ x, NoDraw (f x)) : NoDraw (p.bind f) := by
  induction p with
  | ret x => exact hf x
  | draw q k _ => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp r)
theorem noDraw_each {n : ℕ} {F : Fin n → Prog Q R β} (hF : ∀ i, NoDraw (F i)) : NoDraw (each n F) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (hF 0) fun _ => noDraw_bind (ih fun i => hF i.succ) fun _ => trivial
theorem noDraw_every {f : S.X → Prog Q R S.V} (hf : ∀ x, NoDraw (f x)) : NoDraw (every f) :=
  noDraw_bind (noDraw_each fun _ => hf _) fun _ => trivial
end Quantum
