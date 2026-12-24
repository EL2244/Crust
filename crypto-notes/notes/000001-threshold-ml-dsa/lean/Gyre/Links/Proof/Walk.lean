import Gyre.Links.Proof.Defs
import Common.Tools.OracleTable
import Common.Tools.Prog
/-! # Paths of a program: which calls it makes, under which answers, and where it ends -/
noncomputable section
namespace Gyre.Links
open Common Classical Function
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

/-- On each path whose answers meet `ans`, each call meets `ok` and the result meets `post`. -/
def Path (ok : Q → Prop) (ans : (x : Q) → R x → Prop) (post : α → Prop) : Prog Q R α → Prop
  | .ret a => post a
  | .draw _ k => ∀ b, Path ok ans post (k b)
  | .ask x k => ok x ∧ ∀ r, ans x r → Path ok ans post (k r)
namespace Path
variable {ok ok' : Q → Prop} {ans : (x : Q) → R x → Prop} {post post' : α → Prop}
@[simp] theorem pure_iff {a : α} : Path ok ans post (pure a : Prog Q R α) ↔ post a := Iff.rfl
theorem mono {c : Prog Q R α} (h : Path ok ans post c) (ho : ∀ x, ok x → ok' x) (hp : ∀ a, post a → post' a) :
    Path ok' ans post' c := by
  induction c with
  | ret a => exact hp a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨ho x h.1, fun r a => ih r (h.2 r a)⟩
theorem imp {c : Prog Q R α} (h : Path ok ans post c) (hp : ∀ a, post a → post' a) : Path ok ans post' c := h.mono (fun _ => id) hp
theorem bind_iff {c : Prog Q R β} {f : β → Prog Q R α} :
    Path ok ans post (c >>= f) ↔ Path ok ans (fun b => Path ok ans post (f b)) c := by
  induction c with
  | ret a => exact Iff.rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact and_congr Iff.rfl (forall_congr' fun r => imp_congr Iff.rfl (ih r))
theorem bind {c : Prog Q R β} {f : β → Prog Q R α} {mid : β → Prop} (h : Path ok ans mid c)
    (hf : ∀ b, mid b → Path ok ans post (f b)) : Path ok ans post (c >>= f) := bind_iff.2 (h.imp hf)
theorem map_iff {c : Prog Q R β} {f : β → α} : Path ok ans post (f <$> c) ↔ Path ok ans (fun b => post (f b)) c := bind_iff
theorem map {c : Prog Q R β} {f : β → α} {mid : β → Prop} (h : Path ok ans mid c) (hf : ∀ b, mid b → post (f b)) :
    Path ok ans post (f <$> c) := map_iff.2 (h.imp hf)
theorem call {x : Q} (h : ok x) : Path ok ans (ans x) (call x) := ⟨h, fun _ a => a⟩
theorem sample (l : PMF α) : Path ok ans (fun _ => True) (sample l : Prog Q R α) := fun _ => trivial
theorem closed (c : Prog Empty Nil α) : Path ok ans (fun _ => True) (closed c : Prog Q R α) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact x.elim
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Path ok ans (P i) (f i)) :
    Path ok ans (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    exact (h 0).bind fun a ha => (ih (P := fun i => P i.succ) fun i => h i.succ).bind fun v hv i => Fin.cases ha hv i
theorem each' {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Path ok ans (fun _ => True) (f i)) :
    Path ok ans (fun _ => True) (Common.each n f) := (each h).imp fun _ _ => trivial
theorem foldlM {f : α → β → Prog Q R α} (l : List β) (h : ∀ a, ∀ b ∈ l, Path ok ans (fun _ => True) (f a b)) (a : α) :
    Path ok ans (fun _ => True) (l.foldlM f a) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih =>
    rw [List.foldlM_cons]
    exact (h a b (by simp)).bind fun a' _ => ih (fun a b hb => h a b (by simp [hb])) a'
theorem mapM {f : β → Prog Q R α} (l : List β) (h : ∀ b ∈ l, Path ok ans (fun _ => True) (f b)) :
    Path ok ans (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b (by simp)).bind fun a _ => (ih fun b hb => h b (by simp [hb])).bind fun _ _ => trivial
/-- Under a host that keeps an invariant on the allowed calls. -/
theorem holds {h : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop}
    (hh : ∀ x s, ok x → Inv s → ∀ r ∈ (h x s).support, ans x r.1 ∧ Inv r.2) {c : Prog Q R α} (hc : Path ok ans post c)
    {s : σ} (hs : Inv s) : ∀ r ∈ (lawWith h c s).support, post r.1 ∧ Inv r.2 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [show Prog.ret a = pure a from rfl, mem_lawWith_pure] at hr; subst hr; exact ⟨hc, hs⟩
  | draw l k ih =>
    intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hc b) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨h1, h2⟩ := hh x s hc.1 hs y hy
    exact ih y.1 (hc.2 _ h1) h2 r hb
/-- Under two hosts that are coupled on the allowed calls. -/
theorem couples {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop}
    (hh : ∀ x s t, ok x → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ ans x r.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {c : Prog Q R α} (hc : Path ok ans post c) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ post r.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hc, hs⟩
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ post r.1 ∧ Rel r.2 r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (hc b) hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (hh x s t hc.1 hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ post r.1 ∧ Rel r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        obtain ⟨e1, e2, e3⟩ := e
        have := ih r.1 (hc.2 r.1 e2) e3; rwa [e1] at this ⊢
    simpa [lawWith] using this
end Path
/-- A served program, as a run under the joint host. -/
theorem lawWith_serve_eq {Q' : Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (c.serve k s) t = (lawWith (under g k) c (s, t)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun φ => by rw [mean_lawWith_serve, mean_map]
end Gyre.Links
