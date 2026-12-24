import Refine.GyreHelpedBatch.Proof.Play.Hashed.Plan
/-! # Programs that note what they use -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Guess
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α β : Type}

/-- Programs made of noted uses of spots that `o` allows. -/
inductive Tame (o : Spot c → Prop) : {α : Type} → Traced c α → Prop
  | pure {α : Type} (a : α) : Tame o (pure a)
  | bind {α β : Type} {p : Traced c α} {f : α → Traced c β} : Tame o p → (∀ a, Tame o (f a)) → Tame o (p >>= f)
  | use {s} : o s → (∀ z, s ≠ .back z) → Tame o (use s)
  | back {α : Type} {z} {f : Stream → Traced c α} : o (.back z) → (∀ s, f s = f (lead (0 : Fin (cut z) → Fq) s)) → (∀ s, Tame o (f s)) →
      Tame o (Hashed.use (.back z) >>= f)
  | fresh {s} : o s → (∀ z, s ≠ .back z) → Tame o (fresh s)
  | draw {α : Type} (l : PMF α) : Tame o (draw l)
  | set (f : Trace c → Trace c) : (∀ t, (f t).read = t.read ∧ (f t).fresh = t.fresh ∧ (t.twice → (f t).twice)) →
      Tame o fun t => Pure.pure ((), f t)
  | dep {α : Type} (q : Trace c → Traced c α) : (∀ t, Tame o (q t)) → Tame o fun t => q t t
variable {o : Spot c → Prop}
theorem Tame.map {p : Traced c α} (f : α → β) (h : Tame o p) : Tame o (f <$> p) := by
  have : f <$> p = p >>= fun a => Pure.pure (f a) := by
    funext t
    show (p t).bind _ = (p t).bind _
    rfl
  rw [this]; exact h.bind fun _ => .pure _
theorem Tame.ite {P : Prop} [Decidable P] {p q : Traced c α} (h : Tame o p) (h' : Tame o q) : Tame o (if P then p else q) := by
  split_ifs <;> assumption
theorem Tame.flag (P) : Tame o (flag P) := .set _ fun _ => ⟨rfl, rfl, id⟩
theorem Tame.note (l) : Tame o (note l) := .set _ fun _ => ⟨rfl, rfl, id⟩
theorem Tame.each {n : ℕ} {f : Fin n → Traced c α} (h : ∀ i, Tame o (f i)) : Tame o (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem Tame.foldlM {ι : Type} {f : α → ι → Traced c α} (h : ∀ a i, Tame o (f a i)) (l : List ι) (a : α) : Tame o (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact .pure _
  | cons i l ih => exact (h a i).bind ih
theorem Tame.loop {ι : Type} {f : ι → Traced c α} {l : List ι} (h : ∀ i ∈ l, Tame o (f i)) (acc) : Tame o (List.mapM.loop f l acc) := by
  induction l generalizing acc with
  | nil => exact .pure _
  | cons i l ih => exact (h i List.mem_cons_self).bind fun _ => ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
theorem Tame.serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} {no : Q → Bool}
    (hh : ∀ x s, no x = false → Tame o (h x s)) {p : Prog Q R α} (hp : p.Calls no 0) (s : σ) : Tame o (serveT h p s) := by
  induction p generalizing s with
  | ret a => exact .pure _
  | draw l k ih => exact (Tame.draw l).bind fun b => ih b (hp b) s
  | ask x k ih =>
    have e : no x = false := by have := hp.1; cases e : no x <;> simp_all
    exact (hh x s e).bind fun r => ih r.1 (by simpa using hp.2 r.1) r.2

/-- The part of a reply that a program may read: all of it, but for the first values of the back of a stream. -/
def mask : (s : Spot c) → s.V → s.V
  | .back z, v => lead (0 : Fin (cut z) → Fq) v
  | .dig _, v | .mac _, v | .front _, v | .hid .., v => v
def Blind : Reads c α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask x k => (∀ v, k v = k (mask x.1 v)) ∧ ∀ v, Blind (k v)
theorem Blind.bind {p : Reads c α} {f : α → Reads c β} (h : Blind p) (hf : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨fun v => congrArg (·.bind f) (h.1 v), fun v => ih v (h.2 v)⟩
theorem mask_other {s : Spot c} (h : ∀ z, s ≠ .back z) (v) : mask s v = v := by cases s <;> first | rfl | exact absurd rfl (h _)
theorem lead_lead {n : ℕ} (v w : Fin n → Fq) (s : Stream) : lead v (lead w s) = lead v s := by
  funext i; unfold lead; split_ifs <;> rfl
theorem blind_use {s : Spot c} (h : ∀ z, s ≠ .back z) (t) : Blind (use s t) := ⟨fun v => by rw [mask_other h], fun _ => trivial⟩
theorem Tame.blind {p : Traced c α} (h : Tame o p) (t) : Blind (p t) := by
  induction h generalizing t with
  | pure a => trivial
  | bind _ _ ih ih' => exact (ih t).bind fun r => ih' r.1 r.2
  | use _ h => exact blind_use h t
  | @back _ z f _ e _ ih => exact ⟨fun v => congrFun (e v) _, fun v => ih v _⟩
  | fresh _ h => exact ⟨fun v => by rw [mask_other h], fun _ => trivial⟩
  | draw l => exact fun _ => trivial
  | set => trivial
  | dep q _ ih => exact ih t t

/-- On each path the result and the spots used meet `Ψ`. -/
def Path : Reads c α → List (Spot c) → (α → List (Spot c) → Prop) → Prop
  | .ret a, L, Ψ => Ψ a L
  | .draw _ k, L, Ψ => ∀ b, Path (k b) L Ψ
  | .ask x k, L, Ψ => ∀ v, Path (k v) (x.1 :: L) Ψ
theorem Path.bind {p : Reads c α} {f : α → Reads c β} {L Ψ Φ} (h : Path p L Ψ) (hf : ∀ a L', Ψ a L' → Path (f a) L' Φ) : Path (p >>= f) L Φ := by
  induction p generalizing L with
  | ret a => exact hf a L h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem Path.mono {p : Reads c α} {L Ψ Φ} (h : Path p L Ψ) (i : ∀ a L', Ψ a L' → Φ a L') : Path p L Φ := by
  induction p generalizing L with
  | ret a => exact i a L h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
/-- Some hidden spot is out of place. -/
def Stray (U : Spot c → Prop) : Prop :=
  ∃ r z, U (.hid r z) ∧ (¬ (Shaped c z.inp ∧ z.inp.2.head? = some zeroKey) ∨ ∃ r' ≠ r, U (.hid r' z))
/-- The trace holds the spots used, and its flag shows one that is out of place. -/
def Noted (t : Trace c) (L : List (Spot c)) : Prop := (∀ s, s ∈ L ↔ s ∈ t.read ++ t.fresh) ∧ (Stray (· ∈ L) → t.twice)
theorem Noted.cons {t t' : Trace c} {L s} (h : Noted t L) (e : ∀ x, x ∈ t'.read ++ t'.fresh ↔ x = s ∨ x ∈ t.read ++ t.fresh)
    (tw : t.twice ∨ t.astray s → t'.twice) : Noted t' (s :: L) := by
  refine ⟨fun x => by rw [List.mem_cons, e, h.1], fun ⟨r, z, m, w⟩ => tw ?_⟩
  rcases List.mem_cons.1 m with rfl | m₁
  · refine .inr (w.imp_right fun ⟨r', ne, m'⟩ => ⟨r', ne, (h.1 _).1 ((List.mem_cons.1 m').resolve_left fun e => ne (by cases e; rfl))⟩)
  · rcases w with w | ⟨r', ne, m'⟩
    · exact .inl (h.2 ⟨r, z, m₁, .inl w⟩)
    · rcases List.mem_cons.1 m' with e' | m₂
      · exact .inr (e' ▸ .inr ⟨r, ne.symm, (h.1 _).1 m₁⟩)
      · exact .inl (h.2 ⟨r, z, m₁, .inr ⟨r', ne, m₂⟩⟩)
theorem path_use {s : Spot c} (hs : o s) {t L} (h : Noted t L) :
    Path (use s t) L fun y L' => Noted y.2 L' ∧ ∀ x ∈ L', x ∈ L ∨ o x := fun _ =>
  ⟨h.cons (fun x => by simp) fun w => w.imp_right .inr, fun x hx => (List.mem_cons.1 hx).elim (fun e => .inr (e ▸ hs)) .inl⟩
theorem Tame.path {p : Traced c α} (h : Tame o p) {t L} (n : Noted t L) :
    Path (p t) L fun y L' => Noted y.2 L' ∧ ∀ x ∈ L', x ∈ L ∨ o x := by
  induction h generalizing t L with
  | pure a => exact ⟨n, fun _ => .inl⟩
  | bind _ _ ih ih' => exact (ih n).bind fun r L' ⟨n', s⟩ => (ih' r.1 n').mono fun _ _ ⟨n'', s'⟩ => ⟨n'', fun x hx => (s' x hx).elim (s x) .inr⟩
  | use hs => exact path_use hs n
  | back hb _ _ ih => exact (path_use hb n).bind fun r L' ⟨n', s⟩ => (ih r.1 n').mono fun _ _ ⟨n'', s'⟩ => ⟨n'', fun x hx => (s' x hx).elim (s x) .inr⟩
  | fresh hs => exact fun _ => ⟨n.cons (fun x => by simp [or_left_comm]) fun w => w.imp_right fun a => .inr (.inr a),
      fun x hx => (List.mem_cons.1 hx).elim (fun e => .inr (e ▸ hs)) .inl⟩
  | draw l => exact fun _ => ⟨n, fun _ => .inl⟩
  | set f hf => exact ⟨⟨fun s => by rw [(hf t).1, (hf t).2.1]; exact n.1 s, fun w => (hf t).2.2 (n.2 w)⟩, fun _ => .inl⟩
  | dep q _ ih => exact ih t n
end Refine.GyreHelpedBatch.Play.Hashed.Guess
