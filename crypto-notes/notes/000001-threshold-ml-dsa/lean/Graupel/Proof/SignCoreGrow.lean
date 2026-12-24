import Graupel.LockHides.Proof.Lead
import Graupel.Proof.Gauss.Key.NameTool
import Graupel.Proof.SignBase
import Graupel.Proof.SignSpec
import Graupel.Proof.SignTableVia
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Graupel.Proof.Sign.Table (routed)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Q' Z β γ ρ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem put_ne {s : Cover} {y : Fin 16 → Bytes} {o : Fin 16 → Out} {x : Bytes} (h : s.put y o x ≠ none) :
    s x ≠ none ∨ ∃ j, y j = x := by
  have all (l : List (Fin 16)) (s : Cover) (h : l.foldl (fun T j => update T (y j) (some (o j))) s x ≠ none) :
      s x ≠ none ∨ ∃ j, y j = x := by
    induction l generalizing s with
    | nil => exact .inl h
    | cons a l ih =>
      refine (ih _ h).elim (fun e => ?_) .inr
      by_cases c : x = y a
      exacts [.inr ⟨a, c.symm⟩, .inl (fun z => e ((update_of_ne c ..).trans z))]
  exact all _ s h
theorem put_few (s : Cover) (y o) : {x | s.put y o x ≠ none}.encard ≤ {x | s x ≠ none}.encard + 16 := by
  refine (Set.encard_le_encard (t := {x | s x ≠ none} ∪ Set.range y) fun x hx => put_ne hx).trans
    ((Set.encard_union_le ..).trans (add_le_add le_rfl ?_))
  rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
structure Writes (c : Code R V β γ ρ Cover) (A : Mat) : Prop where
  more : ∀ x n s, Leaves (fun r => ∀ y ∈ r, y.2.2 = s) (c.more x n s)
  opens : ∀ x mu b s, Leaves (fun r => ∃ w o, r.2.2 = s.put (x.cells A mu w) o) (c.opens x mu b s)
def Grows (C : Caps) (A : Mat) (s s' : Tries β × Cover) : Prop :=
  s.1.used.length ≤ s'.1.used.length ∧ (s.1.used.length ≤ C.tries → s'.1.used.length ≤ C.tries) ∧
  (s'.2 = s.2 ∧ s'.1.mus = s.1.mus ∨ s'.1.used.length = s.1.used.length + 1 ∧ ∃ mu x w o, mu.length = 64 ∧
    s'.1.mus = mu :: s.1.mus ∧ s'.2 = s.2.put (Open.cells x A mu w) o)
theorem serve_grows {c : Code R V β γ ρ Cover} {A} (W : Writes c A) (C pk x s) :
    Leaves (fun r => Grows C A s r.2) (c.serve C pk x s) := by
  obtain ⟨t, s⟩ := s
  have same : Grows C A (t, s) (t, s) := ⟨le_rfl, id, .inl ⟨rfl, rfl⟩⟩
  rcases x with z | x | x | x
  · exact leaves_map _ fun _ => same
  · rw [serve_more]
    refine leaves_fmap (leaves_mono (W.more ..) fun r h => ?_)
    cases r with
    | none => exact same
    | some r => exact ⟨le_rfl, id, .inl ⟨h r rfl, rfl⟩⟩
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; exact same
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none => rw [serve_split _ _ _ _ h m]; exact leaves_map _ fun _ => ⟨Nat.le_succ _, fun _ => h.2.2.2, .inl ⟨rfl, rfl⟩⟩
    | some m' =>
      rw [serve_opens _ _ _ _ h m]
      refine leaves_bind (P := fun mu : Bytes => mu.length = 64) (leaves_bind (leaves_true _) fun _ _ =>
        leaves_bind (leaves_true _) fun _ _ => length_take64 _) fun mu l => leaves_bind (W.opens ..) ?_
      rintro r ⟨w, o, e⟩
      exact ⟨Nat.le_succ _, fun _ => h.2.2.2, .inr ⟨rfl, mu, x, w, o, l, rfl, e⟩⟩
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h; rw [serve_lock _ _ _ _ h]; exact leaves_map _ fun _ => same
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]; exact same
theorem Grows.small {C A} {κ : Type} {k : κ} {s s' : Tries β × Cover} (g : Grows C A s s') (h : Small C (k, s)) :
    Small C (k, s') := by
  refine ⟨?_, g.2.1 h.2⟩
  rcases g.2.2 with ⟨e, -⟩ | ⟨l, mu, x, w, o, -, -, e⟩ <;> dsimp only <;> rw [e]
  · exact h.1.trans (by exact_mod_cast Nat.mul_le_mul_left 16 g.1)
  · exact (put_few ..).trans ((add_le_add_left h.1 _).trans (by rw [l]; push_cast; rw [mul_add, mul_one]))
variable (C : Caps) (E : Engine) (up : (z : Inner) → Prog Q R z.Ans)
theorem fresh_keeps (nb n) (s : Cover) : Leaves (fun r => ∀ y ∈ r, y.2.2 = s) (fresh C E nb n s : Prog Q R _) := by
  unfold fresh; split
  exacts [leaves_map _ fun _ _ e => by cases e; rfl, fun _ e => by cases e]
theorem simulated_writes (k : Plain) : Writes (simulated C E up k) k.pk.A :=
  ⟨fresh_keeps C E, fun _ _ _ _ o => leaves_bind (p := balls _ o) (leaves_true _) fun _ _ =>
    leaves_bind (leaves_true _) fun r _ => ⟨r.1, o, rfl⟩⟩
theorem locking_writes (k : Holder) : Writes (locking C E k) k.pk.A :=
  ⟨fresh_keeps C E, fun _ _ _ _ _ _ => leaves_map _ fun _ => ⟨_, _, rfl⟩⟩
theorem routed_simulated (r : (x : Q) → Prog Q' R' (R x)) (k : Plain) :
    routed r (simulated C E up k) = simulated C E (fun z => (up z).via r) k := by
  have rd (set y) : (read up set y).via r = read (fun z => (up z).via r) set y := by unfold read; cases set y <;> rfl
  simp only [routed, simulated, soon]
  congr 1
  · funext set z
    rcases z with (y | _) | z
    exacts [rd set y, rfl, rfl]
  · funext set y; exact rd set y
  · funext nb n s; unfold fresh; split <;> rfl
  · funext x mu b set
    simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, balls, Table.via_each, Hop.via_map, rd]
    refine congrArg _ (funext fun o => congrArg _ (funext fun c => congrArg (· >>= _) ?_))
    cases firstGood c <;> rfl
  · funext x h
    simp only [unlocked, Hop.via_bind, Hop.via_map, Table.via_sample]
    refine congrArg _ (funext fun sd => congrArg _ (funext fun y => congrArg _ ?_))
    split_ifs
    exacts [rfl, Hop.via_map ..]
end Graupel.Proof.Sign
