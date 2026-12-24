import MoulinUnaided.Proof.Box.AlgRead
import MoulinUnaided.Proof.Box.KeyFactCurve
import MoulinUnaided.Proof.Box.WitBorn
import MoulinUnaided.Proof.Box.WitReveal
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Live (mem_bind mem_pure mem_map)
variable {G : Setup} {O : Table} {s s₀ : State G} {h : Party G} {D : Draw} {y : WideInputs G} {o : Passed G} {δ : Ln → Moulin.F}

theorem runs_ora (z : Ora) (s : State G) : Runs O (OptionT.lift (call (Call.ora z))) s (some (O z)) s := mem_pure O _
def Draw.omega (D : Draw) (δ : Ln → Moulin.F) : Omega := omegaOf (valW D.ω + δ)
def Draw.rho (D : Draw) (δ : Ln → Moulin.F) : Shared.Gauss.Key := rhoOf (D.omega δ)
def Draw.g (D : Draw) (O : Table) (o : Passed G) (δ : Ln → Moulin.F) : Weights := O (.tie o.1.rid (D.omega δ))
def Draw.db (D : Draw) (y : WideInputs G) : Fin 21 → Fp := spread D.mb - (lift (wides (G.on 0) y)).2
def Draw.dq (D : Draw) (y : WideInputs G) : Vec 5 ℤ := (keyOf D.e).1 - (wides (G.on 0) y).1
def Draw.tee (D : Draw) (g : Weights) (y : WideInputs G) (Tz : Vec 6 Fp) : Ln → Moulin.F :=
  valT (weighed g (modP (keyOf D.e)).1 + (lift (wides (G.on 0) y)).2) (1 + Y) Tz
def Draw.Tz (D : Draw) (O : Table) (δ : Ln → Moulin.F) : Vec 6 Fp := opened (O (.a (D.rho δ))) (keyOf D.e) D.qm
structure Fine (h : Party G) (D : Draw) (y : WideInputs G) : Prop where
  ok : G.Ok
  lead : lead (G.on 0) = some h
  least : Least (G.on 0) h
  bits : Proof.bits (G.cls 0).row (keyOf D.e) = (true, true)
  small : Small (wides (G.on 0) y)
theorem valT_bits (w b Tz) : valT w b Tz (.inr (.inr (.inl ()))) = b := rfl
attribute [local irreducible] valW valT keyT omegaOf teeOf tieOf teeLines omegaLines listed dealt Lines.sigma rowsOf
theorem key_one (F : Fine h D y) (b : Born h D y o s₀) :
    ∃ v s L, ∃ ls : Party G → Lines, ∃ own : Party G → Conversion Fp × Image Fp, Runs O (round (G.on 0) (net 0 o.sums)) s₀ (some v) s ∧
      Next s₀ s 0 (G.on 0 \ G.C) (fun j => ⟨L, .sums (ls j) 0 (.rho (D.dq y) (D.db y) (own j).1.tie (own j).2)⟩)
        nil nil nil ∧ ∑ j, rowsOf (v j) = valW D.ω ∧
      (∀ δ : Ln → Moulin.F, ∑ j ∈ G.on 0 \ G.C, (0 + (ls j).sigma (valW D.ω + δ)) = -∑ x, Sum.elim D.a' 0 x * δ x) ∧
      ∀ A g, Carry (teeLines (own h).1.tie (own h).2 A g (D.db y)) (D.tee g y (opened A (keyOf D.e) D.qm)) (keyT D.a D.β D.β') ∧
        ∀ j ∈ G.on 0 \ G.C, j ≠ h → Blanks (teeLines (own j).1.tie (own j).2 A g (D.db y)) := by
  obtain ⟨z, te, d, dw, own, hz, ht, ho, hm, hs⟩ := b.rows
  have oh := (ho h (mem_sdiff.1 (lead_mem F.lead)).1).trans (if_pos rfl)
  have oj (j) (hj : j ∈ G.on 0 \ G.C) (ne : j ≠ h) := (ho j (mem_sdiff.1 hj).1).trans (if_neg ne)
  obtain ⟨s, a, n⟩ := round_net (O := O) (x := o.sums) (T := nil) (R := nil) (Q := nil) b.early.gen _ fun j hj s' fr => by
    rw [hs, step_made (fr.self.trans (hm j hj).1), Prod.fst_sub, shifted_key (Alg.inRange_keyOf D.e) F.small (add_zero _)]
    rfl
  obtain ⟨e1, e2⟩ := lines_sum (P := G.on 0) (u := .keygen 0 0 o.1.rid) (ls := fun j => omegaLines (own j).1.ω) rfl (lead_mem F.lead) F.least
    (by rw [oh]; exact carry_omega hz) (fun j hj ne => by rw [oj j hj ne]; exact blanks_omega hz) fun _ => none
  exact ⟨_, s, _, _, own, a, n, e1, fun δ => (sum_congr rfl fun _ _ => zero_add _).trans (e2 δ),
    fun A g => ⟨by rw [oh]; exact carry_tee hz ht F.bits A _ _ _ _, fun j hj ne => by
      rw [oj j hj ne]; exact blanks_tee hz ht A⟩⟩
theorem key_two (F : Fine h D y) (b : Born h D y o s₀) (c : ∑ x, Sum.elim D.a' 0 x * δ x = 0) :
    ∃ v v' s s' L, ∃ ls : Party G → Lines, Runs O (round (G.on 0) (net 0 o.sums)) s₀ (some v) s ∧ ∑ j, rowsOf (v j) = valW D.ω ∧
      Runs O (reveal (G.on 0) 0 δ v 0 0) s (some v') s' ∧ Early o.1.rid s' ∧ s'.held = s₀.held ∧ s'.stored = [] ∧ s'.reports = [] ∧
      (∀ j ∈ G.on 0 \ G.C, s'.place 0 j = ⟨L, .sums (ls j) 0 (.tee (D.rho δ) (D.g O o δ) (D.dq y) 0)⟩) ∧
      ∑ j, rowsOf (v' j) = D.tee (D.g O o δ) y (D.Tz O δ) ∧
      (∀ j, listOf (v' j) = if j ∈ G.on 0 \ G.C then listed (D.g O o δ) (dealt 0 (G.on 0) y j) else 0) ∧
      ∑ j ∈ G.on 0 \ G.C, (0 + (ls j).sigma (D.tee (D.g O o δ) y (D.Tz O δ) + δ)) = -∑ x, keyT D.a D.β D.β' x * δ x := by
  obtain ⟨v, s, L, ls, own, a, n, e1, e2, e3⟩ := key_one (O := O) F b
  obtain ⟨Δ, hh⟩ := b.held
  let lt (j : Party G) := teeLines (own j).1.tie (own j).2 (O (.a (D.rho δ))) (D.g O o δ) (D.db y)
  obtain ⟨l, T, t, s', a', n'⟩ := runs_reveal (O := O) (P := G.on 0) (δ := δ) (yc := 0) (yq := 0) (R := nil) (n.run b.early.gen) rfl
    (fun j hj => n.at hj) (congrArg (· + δ) e1) rfl ((e2 δ).trans (by rw [c, neg_zero]))
    (fun j => .lines ((lt j).sent j (.keygen 0 0 o.1.rid)) (listed (D.g O o δ) (dealt 0 (G.on 0) y j)))
    (A := fun L' j => ⟨L', .sums (lt j) 0 (.tee (D.rho δ) (D.g O o δ) (D.dq y) 0)⟩) (T := fun _ => nil)
    fun L' j hj s' e => by
      have : (s'.held 0 j).2 = dealt 0 (G.on 0) y j := by rw [e, n.same.held, hh]
      simp only [Then.took, State.after, fixed_bind, fixed_call, PMF.pure_bind, fixed_pure, this]
      rfl
  obtain ⟨e4, e5⟩ := lines_sum (P := G.on 0) (u := .keygen 0 0 o.1.rid) (ls := lt) rfl (lead_mem F.lead) F.least (e3 _ _).1 (e3 _ _).2
    fun j => listed (D.g O o δ) (dealt 0 (G.on 0) y j)
  have m := n.trans n'
  refine ⟨v, _, s, s', _, lt, a, e1, a', b.early.same m.same fun x hx => ?_, m.same.held,
    List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_, List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_, fun j hj => m.at hj, e4,
    fun j => apply_ite listOf .., (sum_congr rfl fun _ _ => zero_add _).trans (e5 δ)⟩
  · rcases (m.tags x).1 hx with e | ⟨j, -, e⟩
    exacts [b.early.tags x e, t j x (by simpa using e)]
  · simpa [b.recs.1] using (m.recs x).1 hx
  · simpa [b.recs.2] using (m.reports x).1 hx
def Draw.key (D : Draw) (y : WideInputs G) (δ : Ln → Moulin.F) (Tz : Vec 6 Fp) : StoredShare := ⟨0, 0, 0, D.rho δ, reduced Tz, 0, D.dq y⟩
structure Wrote (s₀ s : State G) (rid : Dig) (key : StoredShare) : Prop where
  early : Early rid s
  held : s.held = s₀.held
  recs : ∀ x, x ∈ s.stored ↔ x.1 ∈ G.on 0 \ G.C ∧ x.2 = key
  reports : ∀ x, x ∈ s.reports ↔ x.1 ∈ G.on 0 \ G.C ∧ x.2 = key
theorem key_pass (F : Fine h D y) (b : Born h D y o s₀) (c : ∑ x, Sum.elim D.a' 0 x * δ x = 0)
    (c' : ∑ x, keyT D.a D.β D.β' x * δ x = 0) {Tz : Vec 6 Fp}
    (hT : D.tee (D.g O o δ) y (D.Tz O δ) + δ = D.tee (D.g O o δ) y Tz) (small : ∀ i, (Tz i).val < 2 ^ 20 * q) :
    ∃ s, Runs O (keyRun o δ) s₀ (some ()) s ∧ Wrote s₀ s o.1.rid (D.key y δ Tz) := by
  obtain ⟨v, v', s, s', L, ls, a, e0, a', ea, hh, hr, hp, hm, e1, e2, e3⟩ := key_two (O := O) F b c
  obtain ⟨Δ, hh'⟩ := b.held
  have hq (i) (hi : i ∈ G.on 0) : (listOf ∘ v' + fun c => if c ∈ G.C then listed (D.g O o δ)
      (o.1.heldQ (G.on 0) o.1.loose c) else 0) i = listed (D.g O o δ) (dealt 0 (G.on 0) y i) := by
    rw [Pi.add_apply, comp_apply, e2]
    by_cases hc : i ∈ G.C
    · rw [if_neg fun m => (mem_sdiff.1 m).2 hc, if_pos hc, zero_add, b.given i (mem_inter.2 ⟨hi, hc⟩)]
    · rw [if_pos (mem_sdiff.2 ⟨hi, hc⟩), if_neg hc, add_zero]
  obtain ⟨l, T, t, s₂, a₂, n₂⟩ := runs_reveal (O := O) (P := G.on 0) (δ := δ) (yq := 0) (R := fun j => [(j, D.key y δ Tz)])
    (yc := fun c => if c ∈ G.C then listed (D.g O o δ) (o.1.heldQ (G.on 0) o.1.loose c) else 0) ea.gen rfl hm
    ((congrArg (· + δ) e1).trans hT) rfl (hT ▸ e3.trans (by rw [c', neg_zero])) (fun _ => .quiet)
    (A := fun L' j => ⟨L', .stored (D.key y δ Tz)⟩) (T := fun L' j => [(j, 0, L', none)]) fun L' j hj s' e => by
      rw [Then.took, State.after, Draw.tee, if_pos ⟨valT_bits .., by rw [teeOf_valT]; exact small,
        moved F.ok (Alg.inRange_keyOf _) F.small hq (by rw [e, hh, hh']; rfl)⟩, teeOf_valT]
      rfl
  obtain ⟨s₃, a₃, n₃⟩ := runs_echo (O := O) (P := G.on 0) (n₂.run ea.gen) rfl (fun j hj => n₂.at hj)
    (n₂.tagged fun _ _ => List.mem_append_left _ (List.mem_singleton_self _))
  have m := n₂.trans n₃
  refine ⟨s₃, a.bind ((runs_ora _ _).bind (a'.bind (Runs.bind (a := ()) ?_ a₃.discard))), ea.same m.same fun x hx => ?_,
    m.same.held.trans hh, fun x => ?_, fun x => ?_⟩
  · rw [e0]; exact a₂.discard
  · rcases (m.tags x).1 hx with e | ⟨j, -, e⟩
    · exact ea.tags x e
    · rcases List.mem_cons.1 e with rfl | e
      exacts [rfl, t j x e]
  · rw [m.recs, hr]; simp [Prod.ext_iff]
  · rw [m.reports, hp]; simp [Prod.ext_iff]
theorem key_whole (F : Fine h D y) (b : Born h D y o s₀) (pass : Passes (G.cls 0).row (keyOf D.e))
    (small : ∀ i, (D.Tz O 0 i).val < 2 ^ 20 * q) : ∃ s, Runs O (keyRun o 0) s₀ (some ()) s ∧
      Wrote s₀ s o.1.rid (D.key y 0 (D.Tz O 0)) ∧ Keyed O s (D.key y 0 (D.Tz O 0)) (keyOf D.e) := by
  obtain ⟨s, a, w⟩ := key_pass (O := O) (δ := 0) F b (by simp) (by simp) (add_zero _) small
  obtain ⟨Δ, hh⟩ := b.held
  have held : s.held 0 = _ := (congrFun w.held 0).trans hh
  refine ⟨s, a, w, by rw [w.early.fair]; exact List.mem_singleton_self _, ⟨fun j hj => (w.recs _).2 ⟨hj, rfl⟩,
    Alg.inRange_keyOf _, pass, (reduces _ _ _ (Alg.inRange_keyOf _) small).symm, ⟨D.tk, ?_⟩, ?_⟩, ⟨h, lead_mem F.lead⟩,
    fun j hj => (w.reports _).2 ⟨hj, rfl⟩⟩
  · exact ((onCurve_const F.ok Δ).add (onCurve_curve F.ok _ D.ψ)).congr (add_sub_cancel _ _).symm fun j _ =>
      (add_zero _).trans (congrArg Prod.fst (congrFun held j))
  · exact (sq_curve F.ok _ y).congr rfl fun j _ => congrArg (·.2.1 + _) (congrFun held j)
end MoulinUnaided.Box.Wit
