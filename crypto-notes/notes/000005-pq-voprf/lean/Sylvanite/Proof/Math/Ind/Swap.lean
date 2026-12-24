import Sylvanite.Spec.Ind.Machine
import Sylvanite.Spec.Final.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Tokens.Bis
/-! In the simulated world the hidden bit changes nothing, so the observational form gives the interactive one. -/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Tok Function
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' α τ : Type} {RG : G → Type} {RG' : G' → Type}
  {F : Face} {Λ : Leakage F}

/-- The windows are well formed: a hidden client is in its group, all members of the group have the same window,
and the permutation moves only members. -/
def Windows.Ok (s : Windows Λ) : Prop := ∀ n w ns π, s n = some (w, ns, π) →
  n ∈ ns ∧ (∀ k ∈ ns, s k = some (w, ns, π)) ∧ ∀ k ∉ ns, π k = k

theorem mem_of_fix {ns : List ℕ} {π : Equiv.Perm ℕ} (h : ∀ k ∉ ns, π k = k) {n} : π n ∈ ns ↔ n ∈ ns :=
  ⟨fun m => by_contra fun c => c (h n c ▸ m), fun m => by_contra fun c => c ((π.injective (h _ c)).symm ▸ m)⟩

theorem Windows.Ok.to {s : Windows Λ} (h : s.Ok) {n w ns π} (e : s n = some (w, ns, π)) :
    s (π n) = some (w, ns, π) :=
  have ⟨a, b, c⟩ := h _ _ _ _ e
  b _ ((mem_of_fix c).2 a)

theorem Windows.Ok.hide {s : Windows Λ} (h : s.Ok) {w ns π} (a : ∀ n ∈ ns, s n = none)
    (b : ∀ n ∉ ns, π n = n) (ok : Bool) :
    Windows.Ok (fun n => if ok ∧ n ∈ ns then some (w, ns, π) else s n : Windows Λ) := by
  intro n w' ns' π' e
  dsimp only at e ⊢
  split_ifs at e with c
  · cases e; exact ⟨c.2, fun k m => if_pos ⟨c.1, m⟩, b⟩
  · obtain ⟨x, y, z⟩ := h _ _ _ _ e
    refine ⟨x, fun k m => ?_, z⟩
    rw [if_neg fun d => by simpa [a k d.2] using y k m, y k m]

theorem Windows.Ok.release {s : Windows Λ} (h : s.Ok) {n w ns π} (e : s n = some (w, ns, π)) (ok : Bool) :
    Windows.Ok (fun n => if ok ∧ n ∈ ns then none else s n : Windows Λ) := by
  intro k w' ns' π' e'
  dsimp only at e' ⊢
  split_ifs at e' with c
  obtain ⟨x, y, z⟩ := h _ _ _ _ e'
  refine ⟨x, fun j m => ?_, z⟩
  rw [if_neg fun d => c ⟨d.1, ?_⟩, y j m]
  have := (y j m).symm.trans ((h _ _ _ _ e).2.1 j d.2)
  cases this; exact x

open Classical in
/-- `level` over any handler whose leakage calls are pure. -/
theorem wrap_level {k : ∀ q : Obs Λ, τ → M.Adv G RG (q.Ans × τ)} {t : τ} {w} {l : ℕ → Λ.L w}
    (h : ∀ n, k (.leak n w) t = pure (l n, t)) {f g : ℕ → ℕ} {ns : List ℕ} {P : Prop}
    (p : P ↔ ∀ n ∈ ns, l (f n) = l (g n)) :
    wrap k (level w f g ns) t = pure (@decide P (propDecidable P), t) := by
  induction ns generalizing P with
  | nil => simp [level, Comp.pure_def, p]
  | cons n ns ih =>
    simp only [level, wrap_bind, wrap_call, h, pure_bind, wrap_map, ih .rfl, map_pure]
    simp only [p]; congr 2; rw [Bool.eq_iff_iff]; simp

variable {B : Abstract Λ}

/-- The abstract clients of the two worlds. -/
structure Twin (B : Abstract Λ) (s : Windows Λ) (a a' : ℕ → B.A) : Prop where
  ok : s.Ok
  anon : ∀ n w ns π, s n = some (w, ns, π) → Λ.anon w
  free : ∀ n, s n = none → a' n = a n
  get : ∀ n w ns π, s n = some (w, ns, π) → B.get w (a' (π n)) = B.get w (a n)
  rest : ∀ n w ns π, s n = some (w, ns, π) → B.rest w (a' n) = B.rest w (a n)

namespace Twin
variable {s : Windows Λ} {a a' : ℕ → B.A} (h : Twin B s a a')
include h

theorem outside {n} (e : s n = none) (f : B.A → B.A) : Twin B s (update a n (f (a n))) (update a' n (f (a' n))) := by
  have ne : ∀ {k x}, s k = some x → k ≠ n := fun c d => by simp [d, e] at c
  refine ⟨h.ok, h.anon, fun k c => ?_, fun k w ns π c => ?_, fun k w ns π c => ?_⟩
  · by_cases d : k = n
    · simp [d, h.free n e]
    · simp [d, h.free k c]
  · rw [update_of_ne (ne c), update_of_ne (ne (h.ok.to c)), h.get _ _ _ _ c]
  · rw [update_of_ne (ne c), update_of_ne (ne c), h.rest _ _ _ _ c]

theorem aliased {n w ns π} (e : s n = some (w, ns, π)) (u) :
    Twin B s (update a n (B.put w u (a n))) (update a' (π n) (B.put w u (a' (π n)))) := by
  have e' := h.ok.to e
  have rest : ∀ (b : ℕ → B.A) j, s j = some (w, ns, π) → ∀ k w' ns' π', s k = some (w', ns', π') →
      B.rest w' (update b j (B.put w u (b j)) k) = B.rest w' (b k) := fun b j c k w' ns' π' d => by
    by_cases x : k = j
    · subst x; cases c.symm.trans d; rw [update_self, B.rest_put _ (h.anon _ _ _ _ e)]
    · rw [update_of_ne x]
  refine ⟨h.ok, h.anon, fun k c => ?_, fun k w' ns' π' c => ?_, fun k w' ns' π' c => ?_⟩
  · rw [update_of_ne fun d => by simp [d, e'] at c, update_of_ne fun d => by simp [d, e] at c, h.free k c]
  · by_cases x : k = n
    · subst x; cases e.symm.trans c
      rw [update_self, update_self]; exact B.get_put _ (h.anon _ _ _ _ e) _ _ _ (h.get _ _ _ _ e)
    · rw [update_of_ne x, update_of_ne fun d => ?_, h.get _ _ _ _ c]
      cases (d ▸ h.ok.to c).symm.trans e'
      exact x (π.injective d)
  · rw [rest _ _ e' _ _ _ _ c, rest _ _ e _ _ _ _ c, h.rest _ _ _ _ c]

theorem aside {n w ns π m} (e : s n = some (w, ns, π)) (p : Λ.apart w m) (u) :
    Twin B s (update a n (B.put m u (a n))) (update a' n (B.put m u (a' n))) := by
  have get : ∀ (b : ℕ → B.A) k w' ns' π', s k = some (w', ns', π') →
      B.get w' (update b n (B.put m u (b n)) k) = B.get w' (b k) := fun b k w' ns' π' d => by
    by_cases x : k = n
    · subst x; cases e.symm.trans d; rw [update_self, (B.apart_put _ _ u _ (b k) p).1]
    · rw [update_of_ne x]
  refine ⟨h.ok, h.anon, fun k c => ?_, fun k w' ns' π' c => ?_, fun k w' ns' π' c => ?_⟩
  · have : k ≠ n := fun d => by simp [d, e] at c
    rw [update_of_ne this, update_of_ne this, h.free k c]
  · rw [get _ _ _ _ _ c, get _ _ _ _ _ (h.ok.to c), h.get _ _ _ _ c]
  · by_cases x : k = n
    · subst x; cases e.symm.trans c
      rw [update_self, update_self]; exact (B.apart_put _ _ u _ _ p).2 (h.rest _ _ _ _ e)
    · rw [update_of_ne x, update_of_ne x, h.rest _ _ _ _ c]

/-- Both worlds refuse, or reach clients with one leakage, whose updates keep the relation. -/
theorem route (n m) : route false s n m = none ∧ route true s n m = none ∨
    ∃ k k', Ind.route false s n m = some k ∧ Ind.route true s n m = some k' ∧ (k = k' ∨ Λ.anon m) ∧
      B.get m (a' k') = B.get m (a k) ∧
      ∀ u, Twin B s (update a k (B.put m u (a k))) (update a' k' (B.put m u (a' k'))) := by
  unfold Ind.route
  rcases e : s n with _ | ⟨w, ns, π⟩
  · exact .inr ⟨n, n, rfl, rfl, .inl rfl, h.free n e ▸ rfl, fun u => h.outside e _⟩
  · by_cases c : m = w
    · subst c; exact .inr ⟨n, π n, by simp, by simp, .inr (h.anon _ _ _ _ e), h.get _ _ _ _ e, h.aliased e⟩
    by_cases d : Λ.apart w m
    · exact .inr ⟨n, n, by simp [c, d], by simp [c, d], .inl rfl,
        B.apart_get _ _ _ _ d (h.rest _ _ _ _ e), h.aside e d⟩
    · exact .inl ⟨by simp [c, d], by simp [c, d]⟩

theorem hide {w ns π} (v : Λ.anon w) (x : ∀ n ∈ ns, s n = none) (y : ∀ n ∉ ns, π n = n) {ok : Bool}
    (l : ok → ∀ n ∈ ns, B.get w (a n) = B.get w (a (π n))) :
    Twin B (fun n => if ok ∧ n ∈ ns then some (w, ns, π) else s n) a a' := by
  refine ⟨h.ok.hide x y ok, fun k w' ns' π' c => ?_, fun k c => ?_,
     fun k w' ns' π' c => ?_, fun k w' ns' π' c => ?_⟩ <;>
    split_ifs at c with d
  · cases c; exact v
  · exact h.anon _ _ _ _ c
  · exact h.free k c
  · cases c; rw [h.free _ (x _ ((mem_of_fix y).2 d.2)), l d.1 k d.2]
  · exact h.get _ _ _ _ c
  · cases c; rw [h.free _ (x _ d.2)]
  · exact h.rest _ _ _ _ c

theorem release {n w ns π} (e : s n = some (w, ns, π)) {ok : Bool}
    (l : ok → ∀ n ∈ ns, B.get w (a n) = B.get w (a (π n))) :
    Twin B (fun n => if ok ∧ n ∈ ns then none else s n) a a' := by
  obtain ⟨-, y, z⟩ := h.ok _ _ _ _ e
  refine ⟨h.ok.release e ok, fun k w' ns' π' c => ?_, fun k c => ?_,
     fun k w' ns' π' c => ?_, fun k w' ns' π' c => ?_⟩ <;>
    split_ifs at c with d
  · exact h.anon _ _ _ _ c
  · have m : π.symm k ∈ ns := (mem_of_fix z).1 (by simpa using d.2)
    refine B.ext w (h.anon _ _ _ _ e) _ _ ?_ (h.rest _ _ _ _ (y k d.2))
    simpa using (h.get _ _ _ _ (y _ m)).trans (l d.1 _ m)
  · exact h.free k c
  · exact h.get _ _ _ _ c
  · exact h.rest _ _ _ _ c
end Twin

variable (Y : Simulator M G RG B)

private theorem leak_eq (a s n w) : Y.ideal (.leak n w) (a, s) = pure (B.get w (a n), a, s) := rfl

theorem hidden_step (q : Swap Λ) {s a a'} (σ : Y.σ) (h : Twin B s a a') :
    Bis (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = o'.1.2 ∧ o.2.2 = o'.2.2 ∧ Twin B o.1.2 o.2.1 o'.2.1)
      (wrap Y.ideal (hidden false q s) (a, σ)) (wrap Y.ideal (hidden true q s) (a', σ)) := by
  rcases q with (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) | ⟨w, ns, π⟩ | n <;> simp only [hidden]
  · rcases h.route n m with ⟨e, e'⟩ | ⟨k, k', e, e', v, g, t⟩ <;> rw [e, e'] <;> simp only [Option.elim]
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    · simp only [wrap_map, wrap_call, Simulator.ideal]
      rw [g]
      split_ifs
      · rw [Functor.map_map, Functor.map_map]
        exact (Bis.refl _).map fun o _ e => e ▸ ⟨v.elim (fun v => v ▸ rfl) fun v => by simp [o.1.2 v], rfl, rfl, t _⟩
      · exact .pure ⟨by simp, rfl, rfl, h⟩
  · split_ifs with c
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    · exact .pure ⟨rfl, rfl, rfl, h.outside (by simpa using c) _⟩
  · simp only [wrap_map, wrap_call, Simulator.ideal, Functor.map_map]
    exact (Bis.refl _).map fun o _ e => e ▸ ⟨rfl, rfl, rfl, h⟩
  · rcases h.route n m with ⟨e, e'⟩ | ⟨k, k', e, e', v, g, t⟩ <;> rw [e, e'] <;> simp only [Option.elim]
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    · exact .pure ⟨congrArg (fun x => some (x, none)) g.symm, rfl, rfl, h⟩
  · split_ifs with c
    · obtain ⟨v, c⟩ := c
      have : (∀ n ∈ ns, B.get w (a' (id n)) = B.get w (a' (π n))) ↔ ∀ n ∈ ns, B.get w (a (id n)) = B.get w (a (π n)) :=
        forall₂_congr fun n m => by rw [id, h.free _ (c.1 n m), h.free _ (c.1 _ ((mem_of_fix c.2).2 m))]
      rw [wrap_map, wrap_map, wrap_level (leak_eq Y a σ · w) .rfl, wrap_level (leak_eq Y a' σ · w) this.symm]
      exact .pure ⟨rfl, rfl, rfl, h.hide v c.1 c.2 (@of_decide_eq_true _ (_))⟩
    · exact .pure ⟨rfl, rfl, rfl, h⟩
  · rcases e : s n with _ | ⟨w, ns, π⟩
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    · obtain ⟨-, y, z⟩ := h.ok _ _ _ _ e
      dsimp only
      have : (∀ n ∈ ns, B.get w (a' (π n)) = B.get w (a' (π (π n)))) ↔ ∀ n ∈ ns, B.get w (a n) = B.get w (a (π n)) :=
        forall₂_congr fun n m => by rw [h.get _ _ _ _ (y n m), h.get _ _ _ _ (y _ ((mem_of_fix z).2 m))]
      rw [wrap_map, wrap_map, wrap_level (leak_eq Y a σ · w) (P := ∀ n ∈ ns, B.get w (a n) = B.get w (a (π n))) (by simp),
        wrap_level (leak_eq Y a' σ · w) (this.symm.trans (by simp))]
      exact .pure ⟨rfl, rfl, rfl, h.release e (@of_decide_eq_true _ (_))⟩

/-- With the simulator, the two worlds of the interactive game are one program. -/
theorem Simulator.play_swapped (A : M.Adv (Swap Λ) Swap.Ans α) :
    Y.play (swapped false A) = Y.play (swapped true A) := by
  simp only [Simulator.play, swapped, wrap_map, wrap_wrap, Functor.map_map]
  refine ((Bis.wrap (fun (x y : Windows Λ × (ℕ → B.A) × Y.σ) => x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ Twin B x.1 x.2.1 y.2.1)
    ?_ A ⟨rfl, rfl, by simp [Windows.Ok], by simp, by simp, by simp, by simp⟩).map fun _ _ e => e.1).eq
  rintro q ⟨s, a, σ⟩ ⟨_, a', _⟩ ⟨rfl, rfl, h⟩
  exact (hidden_step Y q σ h).map fun _ _ e => e

/-- The interactive advantage is at most the sum of two observational ones, however the oracles of the clients
(`real`) and of the simulator (`ideal`) are answered. -/
theorem swap_le_obs (K : Machine M G' RG' F) (leak : ∀ m, K.Sh → K.St → Λ.L m)
    (real : M.Adv G' RG' α → ℝ≥0∞) (ideal : M.Adv G RG α → ℝ≥0∞) (A : M.Adv (Swap Λ) Swap.Ans α) :
    gap (real (K.play leak (swapped false A))) (real (K.play leak (swapped true A))) ≤
      gap (real (K.play leak (swapped false A))) (ideal (Y.play (swapped false A))) +
      gap (real (K.play leak (swapped true A))) (ideal (Y.play (swapped true A))) := by
  rw [Y.play_swapped A]
  exact sup_le (tsub_le_tsub_add_tsub.trans (add_le_add le_sup_left le_sup_right))
    ((tsub_le_tsub_add_tsub (b := ideal _)).trans ((add_comm _ _).le.trans (add_le_add le_sup_right le_sup_left)))

theorem swap_le_two (K : Machine M G' RG' F) (leak : ∀ m, K.Sh → K.St → Λ.L m)
    (real : M.Adv G' RG' α → ℝ≥0∞) (ideal : M.Adv G RG α → ℝ≥0∞) (A : M.Adv (Swap Λ) Swap.Ans α) {ε}
    (h : ∀ b, gap (real (K.play leak (swapped b A))) (ideal (Y.play (swapped b A))) ≤ ε) :
    gap (real (K.play leak (swapped false A))) (real (K.play leak (swapped true A))) ≤ 2 * ε :=
  (swap_le_obs Y K leak real ideal A).trans ((add_le_add (h _) (h _)).trans_eq (two_mul ε).symm)

/-- A leakage with at most `k` values cannot be split further. -/
theorem split_small (kin ready) {k : Λ.Mode → ℕ∞} (h : ∀ m (s : Finset (Λ.L m)), s.card ≤ k m)
    (A : M.Adv (Obs Λ) (Obs.Ans Λ) (Λ.Mode × List ℕ)) :
    split kin ready k A = (fun _ => false) <$> split kin ready k A := by
  simp only [split, map_bind, map_pure, (h _ _).not_gt, and_false, decide_false]

end Sylvanite.Ind
