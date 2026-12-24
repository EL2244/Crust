import Glaze.Game.Quantum.Proof.Joined.FrugalJoin
import Glaze.Game.Proof.Seeded.Top
/-! # The join with the engine: Glaze pays for its own calls -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical Function Sessions.Paid OnEngine
open Finset hiding image
open Sess (Costs Pays)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ}

/-- The pools, with their numbers of blocks, that honest parties were asked to join. -/
def asked (w : Log (All.protocol D oneKey k).scheme) : Finset (B32 × ℕ) :=
  ((plainLog (D.log (sameLog w))).events.filterMap fun | .step _ _ (.inr (.pool1 id _ B)) _ _ => some (id, B) | _ => none).toFinset
/-- The same after a step. -/
def askedAfter (w : Log (All.protocol D oneKey k).scheme) : Command (types Γ) ⊕ In₂ Γ → Finset (B32 × ℕ)
  | .inr (.pool1 id _ B) => insert (id, B) (asked w) | _ => asked w
theorem asked_step (w : Log (All.protocol D oneKey k).scheme) (i run x o n) : asked (w.add (.step i run x o n)) = askedAfter w (x.map id (·.1)) := by
  rcases x with x | ⟨x, os⟩
  · rfl
  · cases x <;> first | rfl | exact List.toFinset_cons
/-- What the pools of all parties owe. -/
def owing (st : Party Γ.ρ → (All.protocol D oneKey k).scheme.State) : ℕ := ∑ i, pending (st i).1.1.1.2
theorem owing_update {_ : DecidableEq (Party Γ.ρ)} (st : Party Γ.ρ → (All.protocol D oneKey k).scheme.State) (i s) :
    owing (update st i s) + pending (st i).1.1.1.2 = owing st + pending s.1.1.1.2 := sum_updated (fun s : (All.protocol D oneKey k).scheme.State => pending s.1.1.1.2) st i s
theorem le_owing (st : Party Γ.ρ → (All.protocol D oneKey k).scheme.State) (i) : pending (st i).1.1.1.2 ≤ owing st :=
  term_le (fun l => pending (st l).1.1.1.2) i
theorem owing_none {st : Party Γ.ρ → (All.protocol D oneKey k).scheme.State} (h : ∀ i, (st i).1.1.1.2 = fun _ => none) : owing st = 0 :=
  sum_eq_zero fun i _ => by rw [h]; exact pending_none
attribute [irreducible] owing
/-- The budget covers the room under the cap, the attempts that may be taken, the pools before their fifth step and one verification. -/
def Funded (Qa : ℕ) (g : Config (All.protocol D oneKey k).scheme) (m : ℕ) : Prop :=
  ∑ p ∈ asked g.log, p.2 * Γ.ρ.K ≤ Qa ∧ (∀ i, Small (Γ := Γ) Qa (g.state i).1.1.2.1) ∧
    4096 * (untaken (asked g.log) g.shared + Γ.ρ.N * (Qa - ∑ p ∈ asked g.log, p.2 * Γ.ρ.K)) + owing g.state + 4 ≤ m
theorem via_reach {Q α : Type} {R : Q → Type} {bad i} {v : (y : _) → Prog Q R _} {h : (x : Q) → Ideal Γ → Every Γ (R x × Ideal Γ)}
    (e : ∀ y z, (v y).serve h z = reach bad i y z) (p : Calls₃ Γ α) (z) : (p.via v).serve h z = p.serve (reach bad i) z := by
  rw [serve_via]; exact congrArg (p.serve · z) (funext fun y => funext (e y))
variable {n : Numbers} {Qr : ℕ}
theorem step_funded (row : Γ.ρ ∈ rows) (hQ : n.Qa ≤ 2 ^ 72) (i run x g m) {b} (hb : 2 ^ 22 ≤ b) (h : Funded n.Qa g m) :
    Pays (fun _ => 1) ((All.model D oneKey k n Qr).answer (.step i run x) g) (b + m) fun r => Funded n.Qa r.2 := by
  refine Pays.ite (fun a => Pays.sample_bind fun c => ?_) fun _ => ⟨h.1, h.2.1, h.2.2.trans (Nat.le_add_left ..)⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = askedAfter g.log (x.map id (·.1)) := ⟨_, rfl⟩
  have cap : ∑ p ∈ J, p.2 * Γ.ρ.K ≤ n.Qa := by
    have := a.2.1
    rw [hJ]
    rcases x with x | ⟨x, os⟩
    · exact h.1
    · cases x <;> first | exact h.1 | exact this.1
  have sub : asked g.log ⊆ J := by simp only [hJ, askedAfter]; split; exacts [subset_insert .., Subset.rfl]
  have room := Sess.sum_room (f := fun p : B32 × ℕ => (Γ.ρ.N - #(takers g.shared p.1)) * (p.2 * Γ.ρ.K))
    (fun p => Nat.mul_le_mul_right _ (Nat.sub_le ..)) sub cap
  have f := h.2.2
  have d := le_owing g.state i
  obtain ⟨e, he⟩ : ∃ e, e = 4096 * (Γ.ρ.N * (n.Qa - ∑ p ∈ J, p.2 * Γ.ρ.K)) + (owing g.state - pending (g.state i).1.1.1.2) + 4 := ⟨_, rfl⟩
  have cov : Covered n.Qa J e (g.state i).1.1.1.2 (((g.state i).1.1.2, none), g.shared) m := ⟨h.2.1 i, by simp only [untaken] at f ⊢; omega⟩
  have fin {i₀ : DecidableEq (Party Γ.ρ)} (y) (s : (All.protocol D oneKey k).scheme.State) (z m') (c : Covered n.Qa J e s.1.1.1.2 ((s.1.1.2, none), z) m') :
      Funded n.Qa ⟨g.log.add (.step i run x y []), @update _ _ i₀ g.state i s, z⟩ m' := by
    unfold Funded; dsimp only; rw [asked_step, ← hJ]
    refine ⟨cap, fun l => ?_, ?_⟩
    · by_cases e : l = i
      · rw [e, update_self]; exact c.1
      · rw [update_of_ne e]; exact h.2.1 l
    · have u : owing (@update _ _ i₀ g.state i s) + _ = _ := owing_update g.state i s
      have := c.2
      dsimp only at this; omega
  simp only [serve_map]
  erw [via_reach (bad := g.log.Corrupt) (i := i) fun y z => by cases y <;> rfl]
  split_ifs
  · exact Pays.pure (P := fun (r : _ × _) => Funded n.Qa r.2) (x := (some (_, []), ⟨_, _, _⟩)) <| fin (.inner .refused, none) (g.state i) _ _ (cov.more (e' := e) (m' := b + m) (by omega))
  · simp only [serve_map, serve_stacked, bind_map_left]
    refine (served_pays row hQ D run _ (fun id S B e' => ?_) _ hb cov).bind fun r m' l =>
      Pays.pure (fin (r.1.1.1, r.2.1.2) (((r.1.1.2, r.2.1.1), r.1.2), (g.state i).2) _ _ ⟨l.1, l.2⟩)
    have : (id, B) ∈ J := by simp only [hJ, e', askedAfter]; exact mem_insert_self ..
    exact ⟨this, (single_le_sum (f := fun p : B32 × ℕ => p.2 * Γ.ρ.K) (fun _ _ => Nat.zero_le _) this).trans cap⟩
theorem pays_dealt {Q α β Z : Type} {V : Z → Type} {p : Prog Z V α} {a e n} {T : α → Prop} {f : α → β}
    {W : Q → Type} {P : β → ℕ → Prop} (h : Costs (fun _ => 1) p a) (s : Sess.Runs (fun _ => True) T p) (le : a + e ≤ n) (fin : ∀ x m, T x → e ≤ m → P (f x) m) :
    Pays (fun _ => 1) ((f <$> p).via fun z => call (R := Two W V) (.inr z)) n P := by
  induction p generalizing a n with
  | ret x => exact fin x n s (by omega)
  | draw l k ih => exact fun b hb => ih b (h b hb) (s b) le
  | ask x k ih =>
    have : 1 ≤ a := h.1
    exact ⟨show 1 ≤ n by omega, fun r => ih r (h.2 r) (s.2 r) (show a - 1 + e ≤ n - 1 by omega)⟩
theorem costs_onOracles {O Ask α : Type} {RO : O → Type} {Ans : Ask → Type} {p : Prog O RO α} {n} (h : Costs (fun _ => 1) p n) :
    Costs (fun _ => 1) (onOracles (Ans := Ans) p) n := h.via fun _ => Costs.call le_rfl
theorem frugal : Frugal := by
  intro Γ D oneKey k C R n Qr row hQ
  obtain ⟨hK, hN⟩ := Sess.row_sizes row
  refine ⟨Funded n.Qa, ?_, ⟨fun g m m' h l => ⟨h.1, h.2.1, h.2.2.trans l⟩, fun x g m h => ?_⟩, fun id t u g m h => ?_, fun f g m h => ?_⟩
  · have c : (setup₄ Γ oneKey k).Calls (fun _ => true) (k * 2 ^ (Γ.ρ.N + 2) + 1) :=
      .bind (.firstSome (.map Seeding.calls_dealing) k) fun _ => .bind (b := 0) (.call_one _) fun _ => .pure ..
    have s : Sess.Runs (fun _ => True) (fun x => x.2.2 = {} ∧ ∀ i, (x.2.1 i).1.1.2 = (fun _ => none) ∧ (x.2.1 i).1.2.1 = 0) (setup₄ Γ oneKey k) :=
      (Sess.Runs.all _).bind fun _ _ => (Sess.Runs.all _).bind fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    refine Pays.map (pays_dealt (costs_of_calls c) s (e := 2 ^ 17 * n.Qa + 4) (by omega) ?_)
    rintro x m ⟨z, y⟩ l
    have j : asked (D := D) (oneKey := oneKey) (k := k) ⟨x.1, C.toList.map .corrupt⟩ = ∅ := by
      unfold asked
      induction C.toList with
      | nil => rfl
      | cons a l ih => exact ih
    unfold Funded; dsimp only; rw [j]
    refine ⟨by simp, fun i id => by rw [(y i).2]; simp, ?_⟩
    rw [owing_none fun i => (y i).1]
    have := Nat.mul_le_mul_right n.Qa hN
    simp only [untaken, sum_empty, Nat.sub_zero]; omega
  · cases x
    · exact ⟨Nat.le_add_right .., fun _ => ⟨h.1, h.2.1, h.2.2.trans (Nat.add_sub_cancel_left ..).ge⟩⟩
    · exact step_funded row hQ _ _ _ g m le_rfl h
    all_goals exact ⟨h.1, h.2.1, h.2.2.trans (Nat.le_add_left ..)⟩
  · unfold store
    split
    · rename_i i₀ e _
      have t (id') : takers { g.shared with coins := update g.shared.coins id (some { set := t.old, blocks := blocks t, last := i₀, named := 0, shares := some u }) } id' =
          takers g.shared id' := by
        by_cases c : id' = id
        · subst c; simp [takers, e]
        · simp [takers, update_of_ne c]
      exact ⟨h.1, h.2.1, by simpa only [untaken, t] using h.2.2⟩
    · exact h
  · have v : Costs (fun _ => 1) ((All.protocol D oneKey k).scheme.verify g.log.pub f.origin.key f.msg f.sig) (4 * 1) :=
      costs_onOracles (costs_of_calls (Prog.Calls.accepts (hash := (world₃ Γ).hash) (k := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) ..))
    refine Costs.map (Costs.mono (Costs.bind_free (Costs.bind_free v fun _ => Costs.pure) fun _ => Costs.pure) ?_)
    have := h.2.2; omega
end Glaze.Game.Quantum.Joining
