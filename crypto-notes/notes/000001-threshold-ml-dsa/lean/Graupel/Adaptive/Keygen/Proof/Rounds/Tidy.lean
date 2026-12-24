import Graupel.Adaptive.Keygen.Proof.Rounds.Worlds
import Graupel.Adaptive.Keygen.Proof.Rounds.Pot
/-! # All rounds on real messages: the commitments and tosses of h, run by run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open MoulinUnaided.EngineWire (Echo.number)
open Moulin.Engine (Echo Coins Piece)
open Net (Seat Base World Opens root)
set_option exponentiation.threshold 512
variable {N : ℕ} {J : Joint N} (h : Seat N)

variable (J) in
/-- The commitment for the echo e in a list. -/
def entry (l : List ℕ) (e : Echo) : Piece × J.W := (l.getD (2 * Echo.number e) 0, J.enc (l.getD (2 * Echo.number e + 1) 0))
/-- The world w, the lines L of h, the tosses τ that h has opened, and the state z of the ideal tosses. -/
structure Tidy (w : World N) (L : ℕ → Line J) (τ : Net.Tosses N) (z : Pot J h) : Prop where
  others : ∀ s j y, j ≠ h → z.vowed (s, j) ≠ some (y, none)
  source : ∀ s, z.vowed (s, h) ≠ none → ∃ i, (L i).nonces = some s.1
  own : ∀ i ns, (L i).nonces = some ns → ns h = .inl i ∧ i < (w.runs h).length
  named : ∀ (i : ℕ) a r, (w.runs h)[i]? = some a → r ∈ a.dg.getLast? → (L i).nonces = some r.nonces
  vowed : ∀ (i : ℕ) a ns e, (w.runs h)[i]? = some a → (L i).nonces = some ns → Opens e → ∃ o,
    z.vowed ((ns, e), h) = some (entry J (a.dg.getLast?.elim (L i).listed (·.aux h)) e, o) ∧ (¬ w.Sent h e i → o = none)
  done : ∀ e d r, (h, e, d) ∈ w.tags → Opens e → r ∈ d.getLast? → ∃ y, τ (e, root d) = some y ∧ z.done (r.nonces, e) = some (d, y, ())
variable {h} {w w₂ : World N} {L : ℕ → Line J} {τ τ₂ : Net.Tosses N} {z z' : Pot J h} (tidy : Tidy h w L τ z)
include tidy
theorem Tidy.same (e : Same z z') : Tidy h w L τ z' := by
  obtain ⟨a, b, c, d, f, g⟩ := tidy
  exact ⟨e.1 ▸ a, e.1 ▸ b, c, d, e.1 ▸ f, e.2 ▸ g⟩
theorem Tidy.world (runs : w₂.runs h = w.runs h) (tags : ∀ e d, (h, e, d) ∈ w₂.tags ↔ (h, e, d) ∈ w.tags) : Tidy h w₂ L τ z := by
  obtain ⟨a, b, c, d, f, g⟩ := tidy
  refine ⟨a, b, runs ▸ c, runs ▸ d, ?_, ?_⟩ <;> simp only [runs, World.Sent, tags]
  exacts [f, g]
/-- A commitment of another party. -/
theorem Tidy.commit {s j y} (ne : j ≠ h) (m : (y, z') ∈ (tossed J h false (.commit s j) z).support) : Tidy h w L τ z' := by
  obtain ⟨done, keep, step⟩ := commit_step (P := J.plan {h}) m
  have own (s') : z'.vowed (s', h) = z.vowed (s', h) := keep _ fun q => ne (congrArg Prod.snd q).symm
  refine ⟨fun s' j' y' ne' => ?_, fun s' => own s' ▸ tidy.source s', tidy.own, tidy.named, fun i a ns e => own (ns, e) ▸ tidy.vowed i a ns e,
    (show z'.done = z.done from done) ▸ tidy.done⟩
  by_cases q : (s', j') = (s, j)
  · cases q
    rcases step with ⟨e, -⟩ | ⟨-, o, e, late⟩
    · exact e ▸ tidy.others _ _ _ ne
    · exact fun f => ne (mem_singleton.1 (late.1 (congrArg (·.2) (Option.some.inj (e.symm.trans f)))))
  · exact keep _ q ▸ tidy.others _ _ _ ne'
/-- A new run of h, which has no nonces yet. -/
theorem Tidy.fresh (x) : Tidy h (w.fresh h) (update L (w.runs h).length { L (w.runs h).length with first := x }) τ z := by
  have same (i) : (update L (w.runs h).length { L (w.runs h).length with first := x } i).nonces = (L i).nonces ∧
      (update L (w.runs h).length { L (w.runs h).length with first := x } i).listed = (L i).listed := by
    by_cases q : i = (w.runs h).length
    exacts [by subst q; simp only [update_self, and_self], by simp only [update_of_ne q, and_self]]
  have old {i a ns} (run : ((w.fresh h).runs h)[i]? = some a) (e : (L i).nonces = some ns) : (w.runs h)[i]? = some a := by
    simp only [World.fresh, update_self] at run
    rwa [List.getElem?_append_left (tidy.own i ns e).2] at run
  refine ⟨tidy.others, ?_, ?_, fun i a r run m => ?_, ?_, tidy.done⟩ <;> simp only [same]
  · exact tidy.source
  · exact fun i ns e => ⟨(tidy.own i ns e).1, (tidy.own i ns e).2.trans_le (by simp [World.fresh])⟩
  · simp only [World.fresh, update_self] at run
    by_cases l : i < (w.runs h).length
    · exact tidy.named i a r ((List.getElem?_append_left l).symm.trans run) m
    · rw [List.getElem?_append_right (not_lt.1 l)] at run
      rcases q : i - (w.runs h).length with _ | k <;> rw [q] at run <;> cases run
      cases m
  · exact fun i a ns e run q => tidy.vowed i a ns e (old run q) q
/-- The three late commitments of run i. -/
theorem Tidy.begin {i ns a b c z₁ z₂} (none : (L i).nonces = none) (nonce : ns h = .inl i) (lt : i < (w.runs h).length) (l : Line J)
    (m₁ : (a, z₁) ∈ (tossed J h false (.commit (ns, .one) h) z).support) (m₂ : (b, z₂) ∈ (tossed J h false (.commit (ns, .two) h) z₁).support)
    (m₃ : (c, z') ∈ (tossed J h false (.commit (ns, .three) h) z₂).support) (e₁ : l.nonces = some ns)
    (e₂ : l.listed = [a, b, c].flatMap fun y : Piece × J.W => [y.1.val, (J.enc.symm y.2).val]) : Tidy h w (update L i l) τ z' := by
  have blank (e) : z.vowed ((ns, e), h) = .none := by_contra fun q => by
    obtain ⟨i', e'⟩ := tidy.source _ q
    cases (tidy.own i' _ e').1.symm.trans nonce
    cases e'.symm.trans none
  have late {e y} {z₀ z₃ : Pot J h} (m : (y, z₃) ∈ (tossed J h false (.commit (ns, e) h) z₀).support) (q : z₀.vowed ((ns, e), h) = .none) :
      z₃.done = z₀.done ∧ (∀ x, x ≠ ((ns, e), h) → z₃.vowed x = z₀.vowed x) ∧ z₃.vowed ((ns, e), h) = some (y, .none) := by
    obtain ⟨d, k, ⟨-, f⟩ | ⟨-, o, f, g⟩⟩ := commit_step (P := J.plan {h}) m
    exacts [absurd q f, ⟨d, k, g.2 (mem_singleton_self h) ▸ f⟩]
  obtain ⟨d₁, k₁, v₁⟩ := late m₁ (blank _)
  obtain ⟨d₂, k₂, v₂⟩ := late m₂ ((k₁ _ (by simp)).trans (blank _))
  obtain ⟨d₃, k₃, v₃⟩ := late m₃ ((k₂ _ (by simp)).trans ((k₁ _ (by simp)).trans (blank _)))
  have keep (x : (Nonces N × Echo) × Seat N) (q : x.1.1 ≠ ns ∨ x.2 ≠ h) : z'.vowed x = z.vowed x := by
    have ne (e) : x ≠ ((ns, e), h) := fun f => by subst f; simp at q
    exact (k₃ x (ne _)).trans ((k₂ x (ne _)).trans (k₁ x (ne _)))
  have other {i' ns'} (q : i' ≠ i) (e : (L i').nonces = some ns') : ns' ≠ ns := fun f =>
    q (Sum.inl.inj ((tidy.own i' _ e).1.symm.trans (f ▸ nonce)))
  refine ⟨fun s j y ne => keep (s, j) (.inr ne) ▸ tidy.others s j y ne, fun s q => ?_, fun i' ns' e => ?_, fun i' a r run m => ?_,
    fun i' u ns' e run q o => ?_, (d₃.trans (d₂.trans d₁)) ▸ tidy.done⟩
  · by_cases f : s.1 = ns
    · exact ⟨i, by rw [update_self, e₁, f]⟩
    · obtain ⟨i', e⟩ := tidy.source s (keep (s, h) (.inl f) ▸ q)
      exact ⟨i', by rwa [update_of_ne fun g => by subst g; cases e.symm.trans none]⟩
  · by_cases f : i' = i
    · subst f; rw [update_self, e₁] at e; cases e; exact ⟨nonce, lt⟩
    · exact tidy.own i' ns' (update_of_ne f l L ▸ e)
  · have := tidy.named i' a r run m
    rwa [update_of_ne fun g => by subst g; cases this.symm.trans none]
  by_cases f : i' = i
  swap
  · rw [update_of_ne f] at q ⊢
    exact keep ((ns', e), h) (.inl (other f q)) ▸ tidy.vowed i' u ns' e run q o
  subst f
  rw [update_self] at q ⊢
  cases q.symm.trans e₁
  have nil : u.dg.getLast? = .none := by
    rcases g : u.dg.getLast? with _ | r
    exacts [rfl, nomatch (tidy.named _ u r run g).symm.trans none]
  refine ⟨.none, ?_, fun _ => rfl⟩
  rw [nil, Option.elim_none, e₂]
  rcases o with rfl | rfl | rfl
  · rw [k₃ _ (by simp), k₂ _ (by simp), v₁]; simp [entry, Echo.number]
  · rw [k₃ _ (by simp), v₂]; simp [entry, Echo.number]
  · rw [v₃]; simp [entry, Echo.number]
/-- Run i of h moves on to a₂ on the digest d. If its echo opens a toss, z' holds the opening and the value x. -/
theorem Tidy.step {i : ℕ} {a a₂ : Net.Run N} {r x} {l : Line J} (run : (w.runs h)[i]? = some a) (runs : w₂.runs h = (w.runs h).set i a₂)
    (tags : w₂.tags = (echo a₂).toList.map (h, ·, r :: a.dg) ++ w.tags) (dg : a₂.dg = r :: a.dg) {ns} (q : (L i).nonces = some ns)
    (first : a.dg = [] → r.nonces = ns ∧ r.aux h = (L i).listed) (old : ∀ y v, τ y = some v → τ₂ y = some v) (e₁ : l.nonces = some ns)
    (sent : ∀ e d, (h, e, d) ∈ w.tags → ∀ r ∈ d.getLast?, ∃ i, w.Sent h e i ∧ r.nonces h = .inl i)
    (pot : (∀ e ∈ echo a₂, ¬ Opens e) ∧ z' = z ∨ ∃ e ∈ echo a₂, Opens e ∧ ¬ w.Sent h e i ∧ τ₂ (e, root (r :: a.dg)) = some x ∧
      (∃ y o, z.vowed ((ns, e), h) = some (y, none) ∧ z'.vowed ((ns, e), h) = some (y, o)) ∧ (∀ y, y ≠ ((ns, e), h) → z'.vowed y = z.vowed y) ∧
      z'.done (ns, e) = some (r :: a.dg, x, ()) ∧ ∀ y, y ≠ (ns, e) → z'.done y = z.done y) : Tidy h w₂ (update L i l) τ₂ z' := by
  have lt := (List.getElem?_eq_some_iff.1 run).1
  have nonces (i') : (update L i l i').nonces = (L i').nonces := by
    by_cases f : i' = i
    exacts [by subst f; rw [update_self, e₁, q], by rw [update_of_ne f]]
  have last (r') (m : r' ∈ (r :: a.dg).getLast?) : r'.nonces = ns ∧ r'.aux h = a.dg.getLast?.elim (L i).listed (·.aux h) := by
    rcases g : a.dg with _ | ⟨u, k⟩
    · rw [g] at m; cases m; exact first g
    · rw [g, List.getLast?_cons_cons, ← g] at m
      exact ⟨Option.some.inj ((tidy.named i a r' run m).symm.trans q), by rw [← g, show a.dg.getLast? = some r' from m]; rfl⟩
  have mem (e d) : (h, e, d) ∈ w₂.tags ↔ e ∈ echo a₂ ∧ d = r :: a.dg ∨ (h, e, d) ∈ w.tags := by
    rw [tags]; cases echo a₂ <;> simp [eq_comm]
  have unsent {e i'} (u : ¬ w₂.Sent h e i') : ¬ w.Sent h e i' := fun ⟨d, m, k⟩ => u ⟨d, (mem ..).2 (.inr m), k⟩
  obtain ⟨r₀, root'⟩ : ∃ r₀, (r :: a.dg).getLast? = some r₀ := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
  have vow (e') (ns') : ∃ o, (∀ y o', z.vowed ((ns', e'), h) = some (y, o') → z'.vowed ((ns', e'), h) = some (y, o'.or o)) ∧
      (z.vowed ((ns', e'), h) = none → z'.vowed ((ns', e'), h) = none) ∧ (¬ (ns' = ns ∧ e' ∈ echo a₂) → o = none) := by
    rcases pot with ⟨-, rfl⟩ | ⟨e, m, -, -, -, ⟨y, o, v, v'⟩, keep, -⟩
    · exact ⟨none, fun _ _ f => by simpa using f, id, fun _ => rfl⟩
    by_cases f : ((ns', e'), h) = ((ns, e), h)
    · cases f
      exact ⟨o, fun _ _ g => by cases v.symm.trans g; exact v', fun g => (nomatch v.symm.trans g), fun g => absurd ⟨rfl, m⟩ g⟩
    · exact ⟨none, fun _ _ g => by simpa [keep _ f] using g, fun g => (keep _ f).trans g, fun _ => rfl⟩
  refine ⟨fun s j y ne => ?_, fun s u => ?_, fun i' ns' e => ?_, fun i' u r' run' m => ?_, fun i' u ns' e run' k o => ?_, fun e d r' m o k => ?_⟩
  · rcases pot with ⟨-, rfl⟩ | ⟨e, -, -, -, -, -, keep, -⟩
    exacts [tidy.others s j y ne, keep (s, j) (fun f => ne (congrArg Prod.snd f)) ▸ tidy.others s j y ne]
  · simp only [nonces]
    exact tidy.source s fun g => u ((vow s.2 s.1).choose_spec.2.1 g)
  · rw [nonces] at e; rw [runs, List.length_set]; exact tidy.own i' ns' e
  · rw [nonces]; rw [runs] at run'
    by_cases f : i = i'
    · subst f
      rw [List.getElem?_set_self lt] at run'; cases run'
      rw [q, (last r' (dg ▸ m)).1]
    · exact tidy.named i' u r' ((List.getElem?_set_ne f).symm.trans run') m
  · rw [nonces] at k; rw [runs] at run'
    obtain ⟨o', keep, -, blank⟩ := vow e ns'
    by_cases f : i = i'
    · subst f
      rw [List.getElem?_set_self lt] at run'; cases run'
      cases q.symm.trans k
      obtain ⟨o₀, v, n₀⟩ := tidy.vowed i a ns e run q o
      refine ⟨_, by rw [dg, root', Option.elim_some, (last r₀ root').2]; exact keep _ _ v, fun u => ?_⟩
      rw [n₀ (unsent u), blank fun g => u ⟨_, (mem ..).2 (.inl ⟨g.2, rfl⟩), r₀, root', (last r₀ root').1 ▸ (tidy.own i ns q).1⟩]; rfl
    · obtain ⟨o₀, v, n₀⟩ := tidy.vowed i' u ns' e ((List.getElem?_set_ne f).symm.trans run') k o
      refine ⟨_, by rw [update_of_ne (Ne.symm f)]; exact keep _ _ v, fun u => ?_⟩
      rw [n₀ (unsent u), blank fun g => f (Sum.inl.inj ((tidy.own i ns q).1.symm.trans (g.1 ▸ (tidy.own i' ns' k).1)))]; rfl
  rcases (mem e d).1 m with ⟨m', rfl⟩ | m'
  · rcases pot with ⟨shut, -⟩ | ⟨e', m'', -, -, v, -, -, done, -⟩
    · exact absurd o (shut e m')
    · cases m'.symm.trans m''
      exact ⟨x, v, (last r' k).1 ▸ done⟩
  · obtain ⟨y, v, done⟩ := tidy.done e d r' m' o k
    refine ⟨y, old _ _ v, ?_⟩
    rcases pot with ⟨-, rfl⟩ | ⟨e', -, -, u, -, -, -, -, keep⟩
    · exact done
    · refine (keep _ fun f => u ?_).trans done
      cases f
      obtain ⟨i', s', k'⟩ := sent e d m' r' k
      cases k'.symm.trans (tidy.own i _ q).1
      exact s'
end Graupel.Adaptive.Keygen.Rounds
