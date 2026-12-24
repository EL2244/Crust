import Consensus.Proof.Wide.Path
import Consensus.Proof.Wide.Start
import Consensus.Proof.Cost
/-! From runs of the wider game with no forgery and no collision to the bound on safety. -/
noncomputable section
namespace Consensus.Wide
open Common Classical _root_.Consensus.Frame
open scoped ENNReal

variable (M : Mode) (G : Setting) (n : ℕ)
def front : Front WCall where
  allowed := Allowed M G
  shows := WCall.shows G
  act
    | .base c => c.key G
    | _ => none
  shown
    | .base c => (Consensus.front G).shown c
    | .certify i T j p g => (Consensus.front G).shown (.vote i T j (.finalize p) g)
    | .read .. => by simp [WCall.shows]
theorem answer_eq : answer M G = (front M G).answer := by
  funext c log
  cases c with
  | base c => cases c <;> rfl
  | _ => rfl
theorem keys_eq (W : WLog) : (front M G).keys W = keys W.calls := by
  rw [← Consensus.keys_eq G]
  unfold Front.keys WLog.calls
  rw [List.filterMap_filterMap]
  congr 2
  funext ⟨c, r⟩
  cases c <;> simp [front, Consensus.front]
  congr

variable {M G n} in
theorem clean_of_inv {W st} (h : (front M G).Inv n W st) (hf : ∀ i < n, ¬ Forged (S G) i st) {c r e}
    (he : (c, r) :: e <:+ W) {k} (hk : k ∈ c.shows G) : CleanAt G (WLog.calls W) (WLog.calls e) k := by
  rintro pk m sig rfl hv i hi hc
  rcases h.clean hf he hk hv ((keys_eq M G W).symm ▸ hi) with ⟨⟨c', r'⟩, hx, a⟩ | ⟨⟨c', r'⟩, hx, a⟩
  · cases c' with
    | base c' =>
      cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.sign.injEq] at a
      · obtain ⟨rfl, rfl⟩ := a; exact .inl ⟨_, _, _, _, rfl, did_base hx⟩
      · obtain ⟨rfl, rfl⟩ := a; exact .inr (did_base hx)
    | _ => cases a
  · cases c' with
    | base c' =>
      cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.leak.injEq] at a
      subst a; exact absurd (did_base hx) hc
    | _ => cases a

theorem run_inv (A : Adversary) :
    Leaves (fun r => (front M G).Inv n r.1 r.2) ((run M G A).serve (store (S G) n) ([], [])) := by
  unfold run
  rw [map_eq, serve_bind, answer_eq]
  exact leaves_bind ((front M G).inv_run (S G) n A) fun r hr => hr

theorem all_trusted : AllTrusted := fun M G n A _ hW few =>
  have : Leaves (fun W : WLog => Sound₀ G W.calls) (play M G n A) :=
    leaves_bind (run_inv M G n A) fun _ hr => sound₀ hr.sound
  Frame.all_trusted (of_support this hW) few _ List.suffix_rfl

/-- An event that no run without forgery and collision shows. -/
theorem bound (A : Adversary) (hM : M.Fits) (hL : 2 ≤ G.length) (E : WLog → Prop) (none : ∀ W, Run M G W → ¬ E W) :
    chance (E <$> play M G n A) ≤
      ∑ i ∈ Finset.range n, (S G).euf (forger (S G) n i (run M G A)) + (S G).coll (finder M G n A) := by
  let far (W : WLog) : Prop := ∀ x ∈ inputs M W, ∀ y ∈ inputs M W, G.hash x.1 x.2 = G.hash y.1 y.2 → x = y
  have h := union_bound (S G) n (run M G A) E (fun W => ¬ far W)
    (leaves_mono (run_inv M G n A) fun r hr e => by
      by_contra hn
      push Not at hn
      exact none _ ⟨hM, hL, hr.sound, fun _ _ _ he _ hk => clean_of_inv hr hn.1 he hk, hn.2⟩ e)
  have h2 := coll_ge (S G) (play M G n A) (inputs M)
  have e1 : ∀ P : WLog → Prop, (ex (play M G n A) fun a => ind (P a)) =
      ex ((run M G A).serve (store (S G) n) ([], [])) fun r => ind (P r.1) := fun P => ex_bind _ _ _
  rw [chance_map, e1]
  refine (real_of_le h (fun _ => wins_ne_top _ _) (ex_ind_ne_top _ _)).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (euf_eq _ _).ge
  · rw [← e1 fun W => ¬ far W]
    exact h2

theorem safety : Safety := fun M G n A hM hL => bound M G n A hM hL _ fun _ R e =>
  e.elim R.safe.1 fun e => e.elim R.safe.2 fun ⟨_, a, b⟩ => b (R.frame.line_final (R.frame.trusted_line a))
theorem start_safety : StartSafety := fun M G n A hM hL => bound M G n A hM hL _ fun _ R e =>
  e.elim (fun ⟨_, _, _, hx, hy, a, b⟩ => (R.frame.cmp_from (R.frame.from_line hx) (R.frame.from_line hy)).elim a b)
    fun e => e.elim (fun ⟨_, _, a, b⟩ => b (R.frame.final_from (R.frame.from_line a))) R.safe.2
theorem few_queries : FewQueries := fun M G n i _ _ pk hA =>
  forger_calls _ n i (calls_map (calls_serve (o' := KeyCall.signs) (fun c log => by
    unfold answer
    split
    · refine calls_mono (calls_bind (shows_calls _ ((front M G).shown c)) fun _ =>
        calls_bind (a := c.signs.toNat) (b := 0) ?_ fun _ => trivial) (by simp)
      rcases c with c | _ | _
      · cases c <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
      all_goals trivial
    · trivial) hA _) _) pk

end Consensus.Wide
