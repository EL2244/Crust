import Quantum.Proof.BaseLaw
import Quantum.Statement.Built
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Classical calls of oracles on the live branches of a wrapped adversary

The count of a reduction's own calls reads paths of a program, and the tree has branches that no answers reach. So the
proof follows the shadow and the served tree side by side, from one vector. -/
noncomputable section
namespace Quantum
open Classical Common Matrix
variable {Q G I α β γ σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem Tree.Live.mono {c : Q → Bool} {t : Tree S Q R α} {ψ n m} (h : t.Live c ψ n) (l : n ≤ m) : t.Live c ψ m := by
  have leaves : ∀ {P P' : (S.X → S.V) → Prop} (p : Prog Q R (S.X → S.V)), (∀ v, P v → P' v) → Leaves P p → Leaves P' p := by
    intro P P' p i hp
    induction p with
    | ret a => exact i a hp
    | draw q k ih => exact fun b => ih b (hp b)
    | ask x k ih => exact fun r => ih r (hp r)
  induction t generalizing ψ n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
  | act _ op k ih => exact fun i hi => ih i (h i hi) l
  | layer s f k ih => exact leaves _ (fun v hv => ih hv l) h
theorem live_after {c : Q → Bool} {p : Prog Q R β} {k : β → Tree S Q R α} {ψ n e}
    (h : Law.Spends c p n fun b m => (k b).Live c ψ (m + e)) : (after p k).Live c ψ (n + e) := by
  induction p generalizing n with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    refine ⟨h.1.trans (Nat.le_add_right ..), fun r => ?_⟩
    have := ih r (h.2 r)
    rwa [show n - (c x).toNat + e = n + e - (c x).toNat by have := h.1; omega] at this

namespace Live
theorem imp {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem bind_iff {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} :
    Leaves P (p.bind f) ↔ Leaves (fun a => Leaves P (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
/-- A host gives answers of the right type, so each result of the served program is a result of the program. -/
theorem serve {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact bind_iff.2 (all _ fun r => ih r.1 (hp r.1) r.2)
/-- The program draws nothing and calls oracles alone. -/
def Marked (o : Q → Bool) : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => o x ∧ ∀ r, Marked o (k r)
theorem of_plain {o : Q → Bool} {p : Prog Q R α} {j : ℕ} (h : Law.Plain o p j) : Marked o p := by
  induction p generalizing j with
  | ret a => trivial
  | draw q k ih => exact h
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2.2 r)⟩
theorem Marked.bind {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Marked o p) (hf : ∀ a, Marked o (f a)) :
    Marked o (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact hp
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem marked_each {o : Q → Bool} {n : ℕ} {F : Fin n → Prog Q R β} (hF : ∀ i, Marked o (F i)) : Marked o (each n F) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hF 0).bind fun _ => (ih fun i => hF i.succ).bind fun _ => trivial
theorem marked_every {o : Q → Bool} {f : S.X → Prog Q R S.V} (hf : ∀ x, Marked o (f x)) : Marked o (every f) :=
  (marked_each fun _ => hf _).bind fun _ => trivial
end Live

variable {K : Keeps R RG} {w : Wrap K I α β} {o : Q → Bool} {c : G ⊕ K.Z → Bool}
theorem Wrap.own_alike {p p' : Prog Q R α} (h : Alike p p') (s n) : w.Own o c p s n ↔ w.Own o c p' s n := by
  induction h generalizing s n with
  | ret a => rfl
  | ask x _ ih =>
    unfold Wrap.Own
    split
    · exact and_congr_right fun _ => forall_congr' fun r => ih r s n
    · exact ⟨fun u => u.imp fun r m => (ih r.1 r.2 m).1, fun u => u.imp fun r m => (ih r.1 r.2 m).2⟩
  | map q f _ ih =>
    refine ⟨fun u b hb => ?_, fun u b hb => (ih b hb s n).2 (u _ ((PMF.mem_support_map_iff f q _).2 ⟨b, hb, rfl⟩))⟩
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff f q b).1 hb
    exact (ih a ha s n).1 (u a ha)
  | sure b k =>
    refine ⟨fun u => u b ((PMF.mem_support_pure_iff _ _).2 rfl), fun u a ha => ?_⟩
    rw [(PMF.mem_support_pure_iff _ _).1 ha]; exact u
  | split q f k =>
    refine ⟨fun u a ha b hb => u b ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, hb⟩), fun u b hb => ?_⟩
    obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    exact u a ha b hb
  | symm _ ih => exact (ih s n).symm
  | trans _ _ ih ih' => exact (ih s n).trans (ih' s n)
/-- Calls of oracles keep the state and the count, so each result of a routine starts the rest with both. -/
theorem Wrap.own_leaves {p : Prog Q R γ} {f : γ → Prog Q R α} {s n} (hp : Live.Marked o p) (h : w.Own o c (p.bind f) s n) :
    Leaves (fun v => w.Own o c (f v) s n) p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp.2 r) (((if_pos hp.1).mp h).2 r)
theorem Wrap.live_serve {a : G → Bool} {w : Wrap K I α β} {j k : ℕ} (hw : w.Ok o a k) {t : Tree S Q R α} {q d h ψ s n}
    (ht : t.Caps o (Law.Plain o · j) q d h) (u : w.Own o (Sum.elim a fun _ => true) (t.shadow ψ) s n) :
    (t.serve w.host w.last s).Live (Sum.elim a fun _ => true) ψ (n + k * h) := by
  induction t generalizing q d h ψ s n with
  | ret b => exact live_after ((Law.calls_iff.1 u.2).imp fun _ _ _ => trivial)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      have e : n + k * h = k + (n + k * (h - (o x).toNat)) := by
        obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp [hx, Nat.mul_succ]; omega
      rw [e]
      refine live_after ?_
      rw [(hw s x hx).1]
      refine Law.spends_map.2 ((Law.calls_iff.1 (hw s x hx).2.calls).imp fun r m _ => ?_)
      exact (ih r (ht.2 r) (((if_pos hx).mp u).2 r)).mono (Nat.le_add_left ..)
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => ?_)
      simpa [hx] using ih r.1 (ht.2 r.1) v
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have pw : Law.Pointwise o (Sum.elim a fun _ => true) k w.host := fun x s hx => ⟨_, (hw s x hx).2, (hw s x hx).1⟩
    have v := Live.serve (Live.imp (Wrap.own_leaves (Live.marked_every fun x => Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv) w.host s
    rw [serve_every fun x => stays_plain pw (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem wrap_live {a : G → Bool} {A : Attacker I Q R α} {p : I → Prog Q R α} {j k q d h n : ℕ} (hw : w.Ok o a k)
    (hA : A.Caps o j q d h) (hp : ∀ i, Alike (p i) (A.shadow i)) (u : w.Counted o a p n) :
    ((A.wrap w).tree ()).Live (Sum.elim a fun _ => true) A.start (n + k * h) :=
  live_after (Law.Spends.imp u fun y m v => Wrap.live_serve hw (hA.2 y.1) ((Wrap.own_alike (hp y.1) _ m).1 v))
end Quantum
