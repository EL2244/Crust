import Common.Channels.Proof.Layer
import Common.Channels.Proof.IdealBase
/-! # Tools for couplings with the layer -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
section
variable {Q Q' α β α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type}
theorem Cp.seq {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → σ' → PMF (R' x × σ')} {Rel : α × σ → β × σ' → Prop}
    {Rel' : α' × σ → β' × σ' → Prop} {p : Prog Q R α} {p' : Prog Q' R' β} {f : α → Prog Q R α'} {f' : β → Prog Q' R' β'} {u v}
    (c : Cp Rel (lawWith h p u) (lawWith h' p' v))
    (k : ∀ a b, Rel a b → Cp Rel' (lawWith h (f a.1) a.2) (lawWith h' (f' b.1) b.2)) :
    Cp Rel' (lawWith h (p >>= f) u) (lawWith h' (p' >>= f') v) := by
  rw [lawWith_seq, lawWith_seq]; exact c.bind k
theorem Cp.maps {γ : Type} {Rel : α → β → Prop} (p : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c ∈ p.support, Rel (f c) (g c)) :
    Cp Rel (p.map f) (p.map g) := Coupled.map (Cp.imp (Cp.left (Coupled.refl p) h) fun _ _ e => e.1 ▸ e.2)
theorem win_le_of_cp {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} {I : σ → σ' → Prop}
    (hh : ∀ x s t, I s t → Cp (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (h x s) (h' x t)) (A : Prog Q R Prop) {s t} (i : I s t) :
    win h A s ≤ win h' A t := by
  have := (Cp.run (fun x s t _ => hh x s t) (Only.all A) i).mean_fst_le (fun _ _ e => e.1) ind_le_one
  rwa [one_mul, add_zero] at this
theorem Only.via {G : Q → Prop} {G' : Q' → Prop} {h : (x : Q') → Prog Q R (R' x)} (hh : ∀ x, G' x → Only G (h x))
    {p : Prog Q' R' α} (hp : Only G' p) : Only G (p.via h) := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask x _ ih => exact (hh x hp.1).bind fun r => ih r (hp.2 r)
theorem Only.mapM {G : Q → Prop} {f : α → Prog Q R β} : ∀ {l : List α}, (∀ a ∈ l, Only G (f a)) → Only G (l.mapM f)
  | [], _ => trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a List.mem_cons_self).bind fun _ => (Only.mapM fun b hb => h b (List.mem_cons_of_mem _ hb)).bind fun _ => trivial
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_bind (h x) fun r => ih r (hp r)
end
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)
theorem law_oneOp (i : Ix Γ) (x : Op Γ) (u : Ix Γ → Part Γ) :
    lawWith (par part') (op i x) u = (part' x (u i)).map fun r => (r.1, update u i r.2) := lawWith_call (h := par part') (i, x) u
theorem layered_eq (late : Bool) (x : Core Γ) (s : Lay Γ) (u : Ix Γ → Part Γ) : layered bad late x (s, u) =
    (lawWith (par part') (layer bad late x s) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
end Common.Channels
