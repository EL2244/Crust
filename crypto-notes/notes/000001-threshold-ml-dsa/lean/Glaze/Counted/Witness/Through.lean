import Glaze.Joined.Proof.Honest.Path
import Glaze.Joined.Proof.Honest.Runs
import Glaze.Counted.Witness.Forward
/-! # On one pool of one block the rules refuse nothing -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {i : Party Γ.ρ} {J : Job Γ} {z z' : Pools Γ} {s s' : State Γ} {run : ℕ}

section Tools
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem map_reach {p : Prog Q R α} {f g : α → β} (h : ∀ a, Reach a p → f a = g a) : f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (h a rfl)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b fun a r => h a ⟨b, r⟩)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b fun a r => h a ⟨b, r⟩)
theorem serve_then (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih => exact (congrArg (h x s >>= ·) (funext fun r => ih r.1 r.2)).trans (bind_assoc ..).symm
theorem serve_mapped (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) : (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := serve_then h p _ s
theorem serve_noted (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (n : Q → τ → τ) (p : Prog Q R α) (s : σ) (t : τ) :
    (fun r => (r.1, r.2.1)) <$> p.serve (fun x (u : σ × τ) => (fun r => (r.1, r.2, n x u.2)) <$> h x u.1) (s, t) = p.serve h s := by
  induction p generalizing s t with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s t)
  | ask x k ih =>
    show _ <$> ((_ <$> h x s) >>= _) = h x s >>= _
    rw [map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2 _)
end Tools

/-- The party holds the pool of the job at most, marks it once, and charges its one block once. -/
structure Single (J : Job Γ) (a : Side Γ) : Prop where
  books : ∀ id p, a.books id = some p → id = J.id ∧ p.set = J.S ∧ p.order = J.B
  marks : a.tally.marks J.S ≠ 0 → J.id ∈ a.tally.flags
  sums : a.tally.sums J.id ≠ 0 → a.Spent J.id 0
/-- Each request to join is that of the job. -/
def Asked (J : Job Γ) : Command (types Γ) ⊕ Joined.In Γ → Prop | .inr (.join id S B) => id = J.id ∧ S = J.S ∧ B = J.B | _ => True
variable {f : Sid → ℕ → Prop}
theorem Single.zero (o : Own κ i ⟨f, s.1.2.1.pools, s.2⟩) (a : Single J ⟨f, s.1.2.1.pools, s.2⟩) (one : J.B.blocks = 1) {id p b} (hp : s.1.2.1.pools id = some p)
    (c : p.stage b = .committed ∨ Pending (p.stage b)) : b = 0 := by
  have st := (o.pool id p hp).2.2.2.2 b
  have : b < p.order.blocks := c.elim (fun c => (c ▸ st.1 : Sound _ _ .committed)) fun c => by obtain ⟨-, -, q, e, lt⟩ := o.bound id b (st.2 c); cases hp.symm.trans e; exact lt
  rw [(a.books id p hp).2.2, one] at this; omega
theorem through {y} (ok : Asked J y) (ad : Admits κ J.S J.B) (one : J.B.blocks = 1) (big : κ.tests → 557 ≤ κ.bound) (o : Own κ i ⟨f, s.1.2.1.pools, s.2⟩) (a : Single J ⟨f, s.1.2.1.pools, s.2⟩) :
    (fun r => (((r.1.1, []), r.1.2.1), r.2)) <$> (step κ i run (y.map id .step) s).serve (link i) z = ((scheme Γ).step i run y () s.1).serve (link i) z ∧
    ∀ r s' z', Via (link i) (step κ i run (y.map id .step) s) z (r, s') z' → Single J ⟨f, s'.1.2.1.pools, s'.2⟩ ∧ ∀ id b ls w, y = .inr (.answer id b ls) → r = .response w → s'.2.answered id b ≠ none := by
  have go {F : (Said Γ × Ledger Γ) × Vault Γ × Mark → Said Γ × State Γ} (keep : ∀ r z', Via (link i) (below i run y s) z r z' → (F r).1 = r.1.1 ∧ (F r).2.1 = (s.1.1, r.1.2, r.2.1)) :
      (fun r => (((r.1.1, ([] : List (Note (types Γ)))), r.1.2.1), r.2)) <$> (F <$> below i run y s).serve (link i) z = ((scheme Γ).step i run y () s.1).serve (link i) z := by
    show _ = Prog.serve _ (_ <$> _) _
    rw [← serve_noted (operate s.1.1 i) (fun y t => (Counted.noted y).or t) _ _ none, serve_mapped, serve_mapped, serve_mapped, Functor.map_map, Functor.map_map]
    exact map_reach fun r u => by rw [(keep r.1 r.2 u).1, (keep r.1 r.2 u).2]
  have no (e : control s.1.1 i run y s.1.2.1 = pure (.refused, s.1.2.1)) :
      (fun r => (((r.1.1, ([] : List (Note (types Γ)))), r.1.2.1), r.2)) <$> (pure (Said.refused, s) : Calls Γ _).serve (link i) z = ((scheme Γ).step i run y () s.1).serve (link i) z := by
    show _ = Prog.serve _ (_ <$> _) _
    rw [e]; rfl
  have soft {l : Books Γ} {t : Tally Γ} (e : Softly s.1.2.1.pools l) (m : t.marks J.S ≠ 0 → J.id ∈ t.flags) (u : t.sums J.id = s.2.sums J.id ∨ Side.Spent ⟨f, l, t⟩ J.id 0) : Single J ⟨f, l, t⟩ :=
    ⟨fun id p c => have ⟨q, d, u, v, _⟩ := e.back c; u ▸ v ▸ a.books id q d, m, fun c => u.elim (fun u => Softly.spent (s := ⟨f, _, s.2⟩) (s' := ⟨f, l, t⟩) e (a.sums (u ▸ c))) id⟩
  have same {r : Said Γ} {s' : State Γ} {z'} (u : Via (link i) (pure (Said.refused, s)) z (r, s') z') : Single J ⟨f, s'.1.2.1.pools, s'.2⟩ ∧ ∀ id b ls w, y = .inr (.answer id b ls) → r = .response w → s'.2.answered id b ≠ none := by
    cases (via_pure.1 u).1; exact ⟨a, fun _ _ _ _ _ c => nomatch c⟩
  have plain (px : Plain y) {r : Said Γ} {s' : State Γ} {z'} (u : Via (link i) ((fun r => (r.1.1, (s.1.1, r.1.2, r.2.1), s.2)) <$> below i run y s) z (r, s') z') :
      Single J ⟨f, s'.1.2.1.pools, s'.2⟩ ∧ ∀ id b ls w, y = .inr (.answer id b ls) → r = .response w → s'.2.answered id b ≠ none := by
    obtain ⟨_, _, _, _, d, e⟩ := via_go u
    cases e; exact ⟨soft (does_plain px d).1 a.marks (.inl rfl), fun _ _ _ _ c => by subst c; exact px.elim⟩
  rcases y with c | (⟨id, S, B⟩ | _ | _ | ⟨id, b, e⟩ | _ | _ | ⟨id, b, ls⟩) <;> try exact ⟨go fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => plain (by trivial)⟩
  all_goals simp only [Sum.map_inr, step]
  · obtain ⟨rfl, rfl, rfl⟩ := ok
    split_ifs with c
    · refine ⟨go fun _ _ _ => ⟨rfl, rfl⟩, fun r s' z' u => ⟨?_, nofun⟩⟩
      obtain ⟨_, _, _, _, d, e⟩ := via_go u
      cases e
      obtain ⟨rfl, rfl, -⟩ | ⟨rfl, new, -, l, -⟩ := does_join d
      · simpa using a
      refine ⟨fun id p c => ?_, ?_, fun c => ?_⟩
      · by_cases n : id = J.id
        · subst n; cases (update_self ..).symm.trans ((congrFun l _).symm.trans c); exact ⟨rfl, rfl, rfl⟩
        · exact a.books id p ((update_of_ne n ..).symm.trans ((congrFun l _).symm.trans c))
      · dsimp only; split_ifs
        exacts [fun _ => mem_insert_self .., a.marks]
      · obtain ⟨p, e, -⟩ := a.sums (by dsimp only at c; split_ifs at c <;> exact c)
        cases new.symm.trans e
    · refine ⟨no ?_, fun _ _ _ => same⟩
      rw [control, if_neg fun d => c ⟨ad.1, ad.2.2.2.2.1, ad.2.2.2.2.2.1, fun _ => ?_⟩]
      exact (by_contra fun n => o.flagged _ (a.marks n) d.1 : s.2.marks J.S = 0) ▸ ad.2.2.2.2.2.2
  · cases hp : s.1.2.1.pools id with
    | none => exact ⟨no (by simp only [control, hp]), fun _ _ _ => same⟩
    | some p =>
      dsimp only
      by_cases c : s.1.2.1.approved run ≠ none ∧ p.stage b = .committed
      swap
      · rw [if_neg c]
        refine ⟨no ?_, fun _ _ _ => same⟩
        cases ha : s.1.2.1.approved run <;> simp only [control, hp, ha]
        exact if_neg fun d => c ⟨ne_none ha, d⟩
      obtain ⟨rfl, ps, -⟩ := a.books id p hp
      have r : J.id ∈ s.2.flags ∨ ¬ κ.early ∧ κ.Room (s.2.marks p.set) := or_iff_not_imp_left.2 fun n =>
        ⟨fun e => n ((o.pool _ p hp).2.2.2.1 e), fun _ => ps ▸ (by_contra fun m => n (a.marks m) : s.2.marks J.S = 0) ▸ ad.2.2.2.2.2.2⟩
      rw [if_pos c, if_pos r]
      have idle (v) : spend (s.1.2.1.staged J.id p b (.bound v)) J.id (fun b' x => κ.drops ∧ b' ≠ b ∧ b' % κ.lanes = b % κ.lanes ∧ Pending x) = s.1.2.1.staged J.id p b (.bound v) := by
        simp only [spend, Ledger.staged, update_self, update_idem, Option.map_some]
        congr 4
        refine funext fun b' => if_neg fun d => d.2.1 ?_
        rw [update_of_ne d.2.1] at d
        rw [a.zero o one hp (.inr d.2.2.2), a.zero o one hp (.inl c.2)]
      refine ⟨go fun r z' u => ⟨rfl, ?_⟩, fun r s' z' u => ⟨?_, nofun⟩⟩
      · obtain ⟨⟨_, v, -, e⟩, -⟩ := does_reveal (y := r.1.1) (l' := r.1.2) hp c.1 c.2 (via_both u)
        rw [e, idle]
      · obtain ⟨_, _, _, _, d, e⟩ := via_go u
        cases e
        obtain ⟨⟨_, v, -, rfl⟩, -⟩ := does_reveal hp c.1 c.2 d
        simp only [idle]
        refine ⟨fun id q e => ?_, fun _ => ?_, fun e => ?_⟩
        · by_cases n : id = J.id
          · subst n; cases (update_self ..).symm.trans e; exact a.books _ p hp
          · exact a.books id q ((update_of_ne n ..).symm.trans e)
        · dsimp only; split_ifs with m
          exacts [m, mem_insert_self ..]
        · obtain ⟨q, e, u⟩ := a.sums (by dsimp only at e; split_ifs at e <;> exact e)
          cases hp.symm.trans e
          rw [← a.zero o one hp (.inl c.2), c.2] at u; cases u
  · cases hp : s.1.2.1.pools id with
    | none => exact ⟨no (by simp only [control, hp]), fun _ _ _ => same⟩
    | some p =>
      rw [Option.map_some]
      cases st : p.stage b <;> try exact ⟨no (by simp only [control, hp, st]), fun _ _ _ => same⟩
      rename_i ct n x os ℓ
      obtain ⟨rfl, -, -⟩ := a.books id p hp
      obtain rfl := a.zero (b := b) o one hp (.inr (by rw [st]; trivial))
      have fit : Fit x.2 := (st ▸ ((o.pool _ p hp).2.2.2.2 0).1 : Sound _ _ (.proved ..)).2
      have zero : s.2.sums J.id = 0 := by_contra fun n => by obtain ⟨q, e, u⟩ := a.sums n; cases hp.symm.trans e; rw [st] at u; cases u
      dsimp only
      rw [if_pos fun t w => ?_]
      · refine ⟨go fun _ _ _ => ⟨rfl, rfl⟩, fun r s' z' u => ?_⟩
        obtain ⟨_, _, _, _, d, e⟩ := via_go u
        cases e
        obtain ⟨rfl, -, c⟩ := does_answer hp st d
        refine ⟨soft (softly_staged hp (.inr (.inl rfl))) a.marks (.inr ⟨_, update_self .., by simp⟩), fun _ _ _ _ e r => ?_⟩
        cases e
        obtain ⟨rfl, -⟩ | ⟨_, c, -⟩ := c
        · cases r
        · simp only [update_self]; exact ne_none c
      · obtain ⟨c, p, -⟩ := charges (49, 4476, 556) (by simp [formats]) x.2 fit
        have u : (charge x.2 w : ℝ) < 2 ^ 16 * power x.2 (w.castLE (by norm_num)) + 1 + 2⁻¹ ^ 16 := (c w).2
        have v : power x.2 (w.castLE (by norm_num)) ≤ (556 : ℕ) := (p _).2
        have b : (557 : ℝ) ≤ κ.bound := by exact_mod_cast big t
        rw [update_self, zero, zero_add]
        exact_mod_cast (show (charge x.2 w : ℝ) ≤ 2 ^ 16 * κ.bound by norm_num at u v ⊢; linarith)

end Glaze.Game.Joined.Counted
