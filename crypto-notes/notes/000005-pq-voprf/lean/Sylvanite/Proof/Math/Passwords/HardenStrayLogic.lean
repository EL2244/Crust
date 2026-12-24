import Sylvanite.Proof.Math.Passwords.HardenCost
import Sylvanite.Proof.Math.Passwords.EncRun
/-! A small logic for programs whose calls follow a transition relation. -/
namespace Sylvanite
namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ τ : Type}

/-- Every run from `s` along `Tr` ends in `Φ`. -/
def Along (Tr : ∀ q, σ → R q → σ → Prop) (Φ : α → σ → Prop) : Comp Q R α → σ → Prop
  | pure a, s => Φ a s
  | query q k, s => ∀ r s', Tr q s r s' → Along Tr Φ (k r) s'
  | sample p k, s => ∀ b ∈ p.support, Along Tr Φ (k b) s

namespace Along
variable {Tr : ∀ q, σ → R q → σ → Prop} {Φ Φ' : α → σ → Prop} {c : Comp Q R α} {s : σ}

theorem bind {Ψ : β → σ → Prop} {f : α → Comp Q R β} (h : Along Tr Φ c s)
    (hf : ∀ a t, Φ a t → Along Tr Ψ (f a) t) : Along Tr Ψ (c >>= f) s := by
  induction c generalizing s with
  | pure a => exact hf a s h
  | query q k ih => exact fun r t e => ih r (h r t e)
  | sample p k ih => exact fun b e => ih b (h b e)
theorem mono (h : Along Tr Φ c s) (hf : ∀ a t, Φ a t → Φ' a t) : Along Tr Φ' c s := by
  simpa using h.bind (f := Pure.pure) hf
theorem map {Ψ : β → σ → Prop} {f : α → β} (h : Along Tr Φ c s) (hf : ∀ a t, Φ a t → Ψ (f a) t) :
    Along Tr Ψ (f <$> c) s := h.bind hf
theorem ask (q : Q) (s : σ) : Along Tr (Tr q s) (ask q) s := fun _ _ e => e
theorem inv (I : σ → Prop) (hI : ∀ q s r t, Tr q s r t → I s → I t) (c : Comp Q R α) (hs : I s) :
    Along Tr (fun _ => I) c s := by
  induction c generalizing s with
  | pure a => exact hs
  | query q k ih => exact fun r t e => ih r (hI _ _ _ _ e hs)
  | sample p k ih => exact fun b _ => ih b hs
theorem and (h : Along Tr Φ c s) (h' : Along Tr Φ' c s) : Along Tr (fun a t => Φ a t ∧ Φ' a t) c s := by
  induction c generalizing s with
  | pure a => exact ⟨h, h'⟩
  | query q k ih => exact fun r t e => ih r (h r t e) (h' r t e)
  | sample p k ih => exact fun b e => ih b (h b e) (h' b e)
theorem of_sp {w fit P n} (h : SP w fit P c n) (hf : ∀ q s r t, Tr q s r t → fit q r) :
    Along Tr (fun a _ => P a) c s := by
  induction c generalizing s n with
  | pure a => exact h
  | query q k ih => exact fun r t e => ih r (h.2 r (hf _ _ _ _ e))
  | sample p k ih => exact fun b e => ih b (h b e)

theorem sim {Tr : ∀ q, τ × σ → R q → τ × σ → Prop} {Tr' : ∀ q, σ → R' q → σ → Prop}
    {h : ∀ q, τ → Comp Q' R' (R q × τ)}
    (hh : ∀ q t s, Along Tr' (fun o s' => Tr q (t, s) o.1 (o.2, s')) (h q t) s) {Φ : α → τ × σ → Prop} {t s}
    (hc : Along Tr Φ c (t, s)) : Along Tr' (fun o s' => Φ o.1 (o.2, s')) (c.sim h t) s := by
  induction c generalizing t s with
  | pure a => exact hc
  | query q k ih => exact (hh q t s).bind fun o s' e => ih _ (hc _ _ e)
  | sample p k ih => exact fun b e => ih b (hc b e)

theorem sp {fit : ∀ q, R' q → Prop} {h : ∀ q, τ → Comp Q' R' (R q × τ)} (π : τ → σ)
    (hh : ∀ q t, SP (fun _ => 0) fit (fun o => Tr q (π t) o.1 (π o.2)) (h q t) 0) {t}
    (hc : Along Tr Φ c (π t)) : SP (fun _ => 0) fit (fun o => Φ o.1 (π o.2)) (c.sim h t) 0 := by
  induction c generalizing t with
  | pure a => exact hc
  | query q k ih => exact (hh q t).bind fun o e => ih _ (hc _ _ e)
  | sample p k ih => exact fun b e => ih b (hc b e)
end Along

theorem SP.run_fit {w fit} {P : α → Prop} {c : Comp Q R α} {n} (h : SP w fit P c n) (g : ∀ q, σ → PMF (R q × σ))
    (hg : ∀ q s, ∀ o ∈ (g q s).support, fit q o.1) (s : σ) : ∀ o ∈ (c.run g s).support, P o.1 := by
  induction c generalizing s n with
  | pure a => intro o ho; simp at ho; subst ho; exact h
  | query q k ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (h.2 _ (hg _ _ _ hx)) _ o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (h _ hx) _ o ho
end Comp

namespace Pw.Harden.Stray
open Final Sylvanite.Comp
variable {K St SK σ α β : Type} {Tr : ∀ q : Call K St SK, σ → q.Ans → σ → Prop}

/-- A result ends in `P`, an error in `E`. -/
structure Tri (Tr : ∀ q : Call K St SK, σ → q.Ans → σ → Prop) (c : Party K St SK α) (s : σ)
    (P : α → σ → Prop) (E : σ → Prop) : Prop where
  run : Along Tr (fun r t => match r with | .ok a => P a t | .error _ => E t) c.run s

namespace Tri
variable {c : Party K St SK α} {s : σ} {P P' : α → σ → Prop} {T : β → σ → Prop} {E E' : σ → Prop}
theorem mono (h : Tri Tr c s P E) (hP : ∀ a t, P a t → P' a t) (hE : ∀ t, E t → E' t := by exact fun _ e => e) :
    Tri Tr c s P' E' := ⟨h.run.mono fun r t e => by cases r; exacts [hE _ e, hP _ _ e]⟩
theorem pure' {a : α} (h : P a s) : Tri Tr (pure a : Party K St SK α) s P E := ⟨h⟩
theorem throw' {e} (h : E s) : Tri Tr (throw e : Party K St SK α) s P E := ⟨h⟩
theorem bind {f : α → Party K St SK β} (h : Tri Tr c s P E) (hf : ∀ a t, P a t → Tri Tr (f a) t T E) :
    Tri Tr (c >>= f) s T E := ⟨Along.bind h.run fun r t e => by cases r; exacts [e, (hf _ _ e).run]⟩
/-- A step that keeps the state. -/
theorem step {f : α → Party K St SK β} {p : α → Prop} (h : Tri Tr c s (fun a t => p a ∧ t = s) E)
    (hf : ∀ a, p a → Tri Tr (f a) s T E) : Tri Tr (c >>= f) s T E := h.bind fun a _ e => e.2 ▸ hf a e.1
theorem map {f : α → β} (h : Tri Tr c s P E) (hf : ∀ a t, P a t → T (f a) t) : Tri Tr (f <$> c) s T E := by
  rw [map_eq_pure_bind]; exact h.bind fun a t e => pure' (hf a t e)
theorem need {e} (o : Option α) (h : o = none → E s) :
    Tri Tr (need e o : Party K St SK α) s (fun a t => o = some a ∧ t = s) E := by
  cases o; exacts [throw' (h rfl), pure' ⟨rfl, rfl⟩]
theorem check {e} (p : Bool) (h : p = false → E s) :
    Tri Tr (check e p : Party K St SK _) s (fun _ t => p = true ∧ t = s) E := by
  cases p; exacts [throw' (h rfl), pure' ⟨rfl, rfl⟩]
theorem lift (x : Except Err α) (h : (∀ a, x ≠ .ok a) → E s) :
    Tri Tr (lift x : Party K St SK α) s (fun a t => x = .ok a ∧ t = s) E :=
  ⟨by cases x; exacts [h (by simp), ⟨rfl, rfl⟩]⟩
theorem call (q : Call K St SK) : Tri Tr (call q) s (Tr q s) E := ⟨Along.map (Along.ask q s) fun _ _ e => e⟩
theorem inv (I : σ → Prop) (hI : ∀ q s r t, Tr q s r t → I s → I t) (c : Party K St SK α) (hs : I s) :
    Tri Tr c s (fun _ => I) I := ⟨(Along.inv I hI _ hs).mono fun r _ e => by cases r <;> exact e⟩
theorem mapM {ι} {g : ι → Party K St SK α} {p : ι → α → Prop} (l : List ι)
    (h : ∀ i ∈ l, Tri Tr (g i) s (fun a t => p i a ∧ t = s) E) :
    Tri Tr (l.mapM g) s (fun o t => List.Forall₂ p l o ∧ t = s) E := by
  induction l with
  | nil => exact pure' ⟨.nil, rfl⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (h i (.head _)).step fun a pa => (ih fun j e => h j (.tail _ e)).step fun o po => pure' ⟨.cons pa po, rfl⟩
end Tri

variable (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes)
/-- Hashes are those of `f`. -/
def Hashed (Tr : ∀ q : Call K St SK, σ → q.Ans → σ → Prop) : Prop := ∀ b s r t, Tr (.block b) s r t → r = f b ∧ t = s
structure Local (Tr : ∀ q : Call K St SK, σ → q.Ans → σ → Prop) : Prop where
  block : Hashed f Tr
  rand : ∀ n s r t, Tr (.rand n) s r t → r.length = n ∧ t = s
  hard : ∀ c a y s r t, Tr (.hard c a y) s r t → r = hard c a y ∧ t = s

theorem forall₂_map {g : α → β} {l o} (h : List.Forall₂ (fun x a => a = g x) l o) : o = l.map g := by
  induction h <;> simp [*]

variable {f hard} {s : σ} {E : σ → Prop}
theorem Hashed.hash (h : Hashed f Tr) (n l fs) :
    Tri Tr (hash n l fs) s (fun a t => a = hashF f n l fs ∧ t = s) E :=
  (Tri.call _).map fun _ _ e => ⟨by rw [(h _ _ _ _ e).1]; rfl, (h _ _ _ _ e).2⟩
theorem Hashed.mask (h : Hashed f Tr) (l fs d) :
    Tri Tr (mask l fs d) s (fun a t => a = maskF f l fs d ∧ t = s) E :=
  (Tri.mapM _ fun _ _ => h.hash ..).step fun o e => .pure' ⟨by
    rw [forall₂_map e]; rfl, rfl⟩
theorem Hashed.spend (h : Hashed f Tr) (he : E s) (r n now full k c q) :
    Tri Tr (spend r n now full k c q) s (fun _ t => True ∧ t = s) E :=
  (h.hash ..).step fun _ _ => (Tri.lift _ fun _ => he).step fun _ _ => (Tri.check _ fun _ => he).step fun _ _ =>
    .pure' ⟨trivial, rfl⟩
theorem Local.rand' (h : Local f hard Tr) (n) : Tri Tr (Pw.rand n) s (fun a t => a.length = n ∧ t = s) E :=
  (Tri.call _).mono (h.rand _ _)
end Pw.Harden.Stray
end Sylvanite
