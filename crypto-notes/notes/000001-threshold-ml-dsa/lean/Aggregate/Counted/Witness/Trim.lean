import Aggregate.Counted.Proof.Fits
import Aggregate.Counted.Proof.Top
/-! # Players that stop at a long reply, and paths that can occur -/
noncomputable section
namespace Aggregate.Forgers.Witness
open Classical Common Cost
open Cost.Data (code)
variable {Q Q' Q'' Q₃ α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {R₃ : Q₃ → Type}

section
variable [∀ x, Data (R x)] (κ : ℕ)
/-- The program ends with `a` at the first reply of more than `κ` bits. -/
def cut (a : α) : Prog Q R α → Prog Q R α
  | .ret b => .ret b
  | .draw l k => .draw l fun b => cut a (k b)
  | .ask x k => .ask x fun r => if (code r).size ≤ κ then cut a (k r) else .ret a
/-- On each path whose replies have at most `κ` bits, the weights of the calls add up to at most `n`. -/
def Within (w : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Within w (k b) n
  | .ask x k, n => w x ≤ n ∧ ∀ r, (code r).size ≤ κ → Within w (k r) (n - w x)
/-- Each result on such a path meets `P`. -/
def Gives (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Gives P (k b)
  | .ask _ k => ∀ r, (code r).size ≤ κ → Gives P (k r)
variable {κ} {a : α}
theorem cut_calls {o : Q → Bool} : ∀ {p : Prog Q R α} {n}, Within κ (fun x => (o x).toNat) p n → (cut κ a p).Calls o n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun b => cut_calls (h b)
  | .ask _ _, _, h => ⟨h.1, fun r => by dsimp only; split_ifs with e; exacts [cut_calls (h.2 r e), trivial]⟩
theorem cut_sends [Data Q] {o : Q → Bool} : ∀ {p : Prog Q R α} {n}, Within κ (fun x => (o x).toNat * (code x).size) p n →
    Sends o (cut κ a p) n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun b => cut_sends (h b)
  | .ask _ _, _, h => ⟨h.1, fun r => by dsimp only; split_ifs with e; exacts [cut_sends (h.2 r e), trivial]⟩
theorem cut_leaves {P : α → Prop} (ha : P a) : ∀ {p : Prog Q R α}, Gives κ P p → Leaves P (cut κ a p)
  | .ret _, h => h
  | .draw _ _, h => fun b => cut_leaves ha (h b)
  | .ask _ _, h => fun r => by dsimp only; split_ifs with e; exacts [cut_leaves ha (h r e), ha]
end
theorem bind_leaves {P : α → Prop} {f g : α → Prog Q R β} (e : ∀ a, P a → f a = g a) : ∀ {p : Prog Q R α}, Leaves P p → p.bind f = p.bind g
  | .ret a, u => e a u
  | .draw l _, u => congrArg (Prog.draw l) (funext fun x => bind_leaves e (u x))
  | .ask x _, u => congrArg (Prog.ask x) (funext fun r => bind_leaves e (u r))
theorem leaves_each {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : ∀ n, Leaves (fun v => ∀ i, P (v i)) (each n fun _ => p)
  | 0 => fun i => i.elim0
  | n + 1 => Ladder.leaves_bind (fun _ u => Ladder.leaves_bind (fun _ u' i => Fin.cases u u' i) (leaves_each h n)) h
theorem leaves_any {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := leaves_mono (fun a _ => h a) (Ladder.leaves_all p)
/-- Under two hosts whose replies are short, the cut changes nothing. -/
theorem cut_served [∀ x, Data (R x)] {κ : ℕ} {a : α} (w : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ))
    (g : (x : Q'') → τ → Prog Q₃ R₃ (R'' x × τ))
    (short : ∀ x s t, Leaves (fun r => (code r.1.1).size ≤ κ) (((w x).serve h s).serve g t)) (k : α × σ → Prog Q'' R'' β) :
    ∀ (p : Prog Q R α) s t, ((((cut κ a p).via w).serve h s).bind k).serve g t = (((p.via w).serve h s).bind k).serve g t
  | .ret _, _, _ => rfl
  | .draw l f, s, t => congrArg (Prog.draw l) (funext fun b => cut_served w h g short k (f b) s t)
  | .ask x f, s, t => by
    change ((((w x).bind _).serve h s).bind k).serve g t = ((((w x).bind _).serve h s).bind k).serve g t
    have e (F : R x → Prog Q' R' α) : ((((w x).bind F).serve h s).bind k).serve g t =
        (((w x).serve h s).serve g t).bind fun r => (((F r.1.1).serve h r.1.2).bind k).serve g r.2 := by
      rw [Law.serve_bind (h := h), Law.bind_assoc, Law.serve_bind (h := g)]
    rw [e, e]
    refine bind_leaves (fun r e => ?_) (short x s t)
    dsimp only
    rw [if_pos e]
    exact cut_served w h g short k (f r.1.1) r.1.2 r.2
theorem serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) : ∀ (p : Prog Q R α) s,
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s
  | .ret _, _ => rfl
  | .draw l k, s => congrArg (Prog.draw l) (funext fun x => serve_map h f (k x) s)
  | .ask x k, s => (congrArg (Prog.bind (h x s)) (funext fun r : R x × σ => serve_map h f (k r.1) r.2)).trans (Law.bind_assoc ..).symm
theorem via_map (h : (x : Q) → Prog Q' R' (R x)) (f : α → β) : ∀ p : Prog Q R α, (f <$> p).via h = f <$> p.via h
  | .ret _ => rfl
  | .draw _ k => congrArg _ (funext fun x => via_map h f (k x))
  | .ask x k => (congrArg (Prog.bind (h x)) (funext fun r => via_map h f (k r))).trans (Law.bind_assoc ..).symm
theorem via_via (h : (x : Q) → Prog Q' R' (R x)) (g : (x : Q') → Prog Q'' R'' (R' x)) : ∀ p : Prog Q R α,
    (p.via h).via g = p.via fun x => (h x).via g
  | .ret _ => rfl
  | .draw _ k => congrArg _ (funext fun x => via_via h g (k x))
  | .ask x k => (via_bind g (h x) _).trans (congrArg _ (funext fun r => via_via h g (k r)))

/-! ## Paths that can occur -/
/-- A path with no call, whose draws lie in their supports, ends with the value. -/
def Can : Prog Q R α → α → Prop
  | .ret b, a => b = a | .draw l k, a => ∃ x ∈ l.support, Can (k x) a | .ask .., _ => False
theorem Can.bind {f : α → Prog Q R β} {a b} (h' : Can (f a) b) : ∀ {p : Prog Q R α}, Can p a → Can (p.bind f) b
  | .ret _, h => h ▸ h' | .draw _ _, ⟨x, hx, h⟩ => ⟨x, hx, h'.bind h⟩
theorem Can.serve (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) {a} : ∀ {p : Prog Q R α}, Can p a → Can (p.serve g s) (a, s)
  | .ret _, h => congrArg (·, s) h | .draw _ _, ⟨x, hx, h⟩ => ⟨x, hx, h.serve g s⟩
theorem Can.support (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) {a} : ∀ {p : Prog Q R α}, Can p a → (a, s) ∈ (lawWith g p s).support
  | .ret _, h => (PMF.mem_support_pure_iff ..).2 (congrArg (·, s) h.symm)
  | .draw _ _, ⟨x, hx, h⟩ => (PMF.mem_support_bind_iff ..).2 ⟨x, hx, h.support g s⟩
theorem Can.pos {p : Closed Prop} (h : Can p True) : 0 < chance p := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff]
  exact (PMF.mem_support_bind_iff ..).2 ⟨(), (PMF.mem_support_pure_iff ..).2 rfl,
    (PMF.mem_support_map_iff ..).2 ⟨_, h.support _ (), rfl⟩⟩
theorem can_oracle {Stmt : Type} (S : ProofSystem Stmt) (D : S.In → Option S.Out) {a : α} : ∀ {p : Prog S.In (fun _ => S.Out) α},
    NoDraw p → Outer.Ends D p a → ∀ log : S.In → Option S.Out, (∀ c v, log c = some v → D c = some v) →
      ∃ log', Can (p.serve (R' := R) S.oracle log) (a, log')
  | .ret _, _, h, log, _ => ⟨log, congrArg (·, log) h⟩
  | .ask c k, n, ⟨v, hv, h⟩, log, hl => by
    cases e : log c with
    | some v' =>
      obtain rfl : v' = v := Option.some.inj ((hl c v' e).symm.trans hv)
      obtain ⟨log', u⟩ := can_oracle S D (n v') h log hl
      refine ⟨log', Can.bind (a := (v', log)) u ?_⟩
      unfold ProofSystem.oracle keeps; dsimp only; rw [e]; rfl
    | none =>
      obtain ⟨log', u⟩ := can_oracle S D (n v) h (Function.update log c (some v)) fun c' v' h' => by
        by_cases k : c' = c
        · subst k; rw [Function.update_self] at h'; exact h' ▸ hv
        · rw [Function.update_of_ne k] at h'; exact hl c' v' h'
      refine ⟨log', Can.bind (a := (v, Function.update log c (some v))) u ?_⟩
      unfold ProofSystem.oracle keeps; dsimp only; rw [e]
      exact ⟨v, PMF.mem_support_uniformOfFintype v, rfl⟩
theorem noDraw_via {V : Type} (f : Q → Q') : ∀ {p : Prog Q (fun _ => V) α}, NoDraw p → NoDraw (p.via fun c => call (R := fun _ => V) (f c))
  | .ret _, _ => trivial | .ask _ _, h => fun v => noDraw_via f (h v)
theorem noDraw_map (f : α → β) : ∀ {p : Prog Q R α}, NoDraw p → NoDraw (f <$> p)
  | .ret _, _ => trivial | .ask _ _, h => fun v => noDraw_map f (h v)
theorem noDraw_prog {O : Type} : ∀ p : Reader.Calls O, NoDraw (Outer.prog p)
  | .ret _ => trivial | .call _ n => fun v => noDraw_prog (n v)
end Aggregate.Forgers.Witness
