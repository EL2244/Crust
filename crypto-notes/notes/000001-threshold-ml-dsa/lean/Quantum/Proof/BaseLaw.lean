import Quantum.Proof.BaseServe
import Common.OracleGames.Proof.AlikeLaw
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Laws under hosts, and the calls that a shadow makes -/
noncomputable section
namespace Quantum
open Classical Common Matrix
variable {Q Q' I α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}
variable {h : (x : Q) → σ → PMF (R x × σ)}

theorem lawWith_each {n : ℕ} {F : Fin n → Prog Q R β} {v : Fin n → β} {s : σ} (hF : ∀ i, lawWith h (F i) s = .pure (v i, s)) :
    lawWith h (each n F) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun u => PMF.pure (u, s)) (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each]
    rw [bind_eq, lawWith_bind, hF 0, PMF.pure_bind, bind_eq, lawWith_bind, ih fun i => hF i.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (u, s)) (Fin.cons_self_tail v)
theorem lawWith_every {f : S.X → Prog Q R S.V} {v : S.X → S.V} {s : σ} (hf : ∀ x, lawWith h (f x) s = .pure (v x, s)) :
    lawWith h (every f) s = .pure (v, s) := by
  unfold every
  rw [lawWith_map, lawWith_each fun n => hf _, PMF.pure_map]
  simp only [Equiv.symm_apply_apply]
theorem lawWith_layer {l} {f : S.X → Prog Q R S.V} {k : Tree S Q R α} {v : S.X → S.V} {s : σ}
    (hf : ∀ x, lawWith h (f x) s = .pure (v x, s)) (ψ) :
    lawWith h ((Tree.layer l f k).shadow ψ) s = lawWith h (k.shadow (shift l v ψ)) s := by
  rw [shadow_layer, lawWith_bind, lawWith_every hf, PMF.pure_bind]
/-- Under a host that is Still, a routine with no draw has a sure value and keeps the state. -/
theorem lawWith_plain {o : Q → Bool} (hs : Still o h) {f : Prog Q R β} {j : ℕ} (u : Law.Plain o f j) (s : σ) :
    ∃ v, lawWith h f s = .pure (v, s) := by
  induction f generalizing j with
  | ret a => exact ⟨a, rfl⟩
  | draw p k ih => exact u.elim
  | ask x k ih =>
    obtain ⟨r, e⟩ := hs x s u.1
    obtain ⟨v, e'⟩ := ih r (u.2.2 r)
    exact ⟨v, by simp only [lawWith, e, PMF.pure_bind, e']⟩
theorem fixed_eq_lawWith (g : (x : Q) → R x) (p : Prog Q R α) :
    fixed g p = (lawWith (fun x (_ : Unit) => .pure (g x, ())) p ()).map Prod.fst := by
  induction p with
  | ret a => simp only [fixed, lawWith, PMF.pure_map]
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => simp only [fixed, lawWith, PMF.pure_bind, ih]
theorem nonempty_of_host (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) : Nonempty α :=
  let ⟨r, _⟩ := (lawWith h p s).support_nonempty; ⟨r.1⟩

/-! ## Calls of a shadow -/
theorem calls_bind_add {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (u : Law.Calls c p a)
    (v : ∀ y, Law.Calls c (f y) b) : Law.Calls c (p.bind f) (a + b) :=
  Law.calls_bind.2 (Law.spends_of_calls u (Nat.le_add_right a b) fun y _ hm => Law.calls_mono (v y) (by omega))
theorem calls_each {c : Q → Bool} {n j : ℕ} {F : Fin n → Prog Q R β} (hF : ∀ i, Law.Calls c (F i) j) :
    Law.Calls c (each n F) (n * j) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [each]
    exact Law.calls_mono (calls_bind_add (hF 0) fun a => Law.calls_map.2 (ih fun i => hF i.succ))
      (le_of_eq (by ring))
theorem calls_every {c : Q → Bool} {j : ℕ} {f : S.X → Prog Q R S.V} (hf : ∀ x, Law.Calls c (f x) j) :
    Law.Calls c (every f) (Fintype.card S.X * j) := Law.calls_map.2 (calls_each fun _ => hf _)
/-- A shadow makes the tree's classical calls, and the routines' calls at each input of each layer. -/
theorem calls_shadow {c : Q → Bool} {t : Tree S Q R α} {ok q d n j} (ht : t.Caps c ok q d n)
    (hok : ∀ f, ok f → Law.Calls c f j) (ψ) : Law.Calls c (t.shadow ψ) (d * (Fintype.card S.X * j) + n) := by
  induction t generalizing q d n ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) ψ
  | ask x k ih =>
    refine ⟨ht.1.trans (Nat.le_add_left ..), fun r => Law.calls_mono (ih r (ht.2 r) ψ) ?_⟩
    have := ht.1; omega
  | act m op k ih => exact fun i _ => ih i (ht.2 i) _
  | layer l f k ih =>
    refine Law.calls_mono (calls_bind_add (calls_every fun x => hok _ (ht.1 x)) fun v => ih ht.2.2.2 _) (le_of_eq ?_)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' ht.2.2.1
    rw [Nat.add_sub_cancel]; ring
/-- Calls that no routine makes are counted on the skeleton alone. -/
theorem calls_shadow_skel {c : Q → Bool} {t : Tree S Q R α} {o ok q d m n} (ht : t.Caps o ok q d m)
    (hok : ∀ f, ok f → Law.Calls c f 0) (hc : Law.Calls c t.skel n) (ψ) : Law.Calls c (t.shadow ψ) n := by
  simpa using calls_shadow (caps_of_skel ht hc) hok ψ
theorem Attacker.Caps.calls {A : Attacker I Q R α} {o j q d n} (hA : A.Caps o j q d n) (i : I) :
    Law.Calls o (A.shadow i) (d * (Fintype.card A.S.X * j) + n) := calls_shadow (hA.2 i) (fun _ u => u.calls) _
theorem calls_of_ofCoins {o : Q → Bool} {c : Common.Coin.Prog Q R α} {n : ℕ} (u : Law.Calls o (ofCoins c) n) : c.Calls o n := by
  induction c generalizing n with
  | ret a => trivial
  | coin m k ih => exact fun i => ih i (u i (PMF.mem_support_uniformOfFintype i))
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
/-- A program with coins that plays an adversary has the bounds on calls of its shadow. -/
theorem Attacker.Plays.calls {A : Attacker I Q R α} {c : I → Common.Coin.Prog Q R α} (hc : A.Plays c) {o : Q → Bool} {i n}
    (u : Law.Calls o (A.shadow i) n) : (c i).Calls o n := calls_of_ofCoins ((Alike.calls_iff (hc i) n).2 u)
end Quantum
