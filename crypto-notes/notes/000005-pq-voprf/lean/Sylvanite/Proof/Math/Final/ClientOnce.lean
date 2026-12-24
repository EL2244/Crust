import Sylvanite.Proof.Math.Final.ClientCanon
import Sylvanite.Proof.Math.Final.ClientSym
import Sylvanite.Proof.Math.Final.ClientDev
/-! Two worlds that agree in the exact simulation, marks included, differ by one deviation term. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  {ok : (∀ q, R q) → Prop} {S : Scheme Q R Leak} {X : S.ClientSim}

theorem SimLaws.marked {H} (h : SimLaws X H) : SimLaws X.marked H where
  det := h.det
  devs ck t lens l req st m resp l' d st' m' := by
    simp only [ClientSim.marked, May, eval_map] at m m'
    obtain ⟨⟨l₀, _ | ⟨r, u⟩⟩, n, e⟩ := (PMF.mem_support_map_iff ..).1 m <;> cases e
    obtain ⟨⟨o, v⟩, n', e⟩ := (PMF.mem_support_map_iff ..).1 m'
    cases e
    exact h.devs _ _ _ _ _ _ n _ _ _ _ n'
  once st resp o st' m resp' o' st'' m' := by
    simp only [ClientSim.marked, May, eval_map] at m m'
    obtain ⟨⟨a, u⟩, n, e⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨⟨b, v⟩, n', e'⟩ := (PMF.mem_support_map_iff ..).1 m'
    cases e; cases e'
    exact h.once _ _ _ _ n _ _ _ n'

theorem serve_canon {β} (T : Scheme Q R Leak) (hM : M.Pointwise ok) (lim : ℕ∞) (A : Env M Leak α)
    (f : α → List (Option ((Bytes × Bytes × List Bytes) × T.St)) → β) :
    M.run ((fun o => f o.1 o.2.sessions) <$> serve (T.canon lim) A {}) =
      M.run ((fun o => f o.1 o.2.sessions) <$>
        serve (T.clients lim) (Prod.fst <$> wrap T.unshort A ([], [], 0)) {}) := by
  rw [serve_map, serve_wrap_of _ _ (T.unshorted lim), Functor.map_map, Functor.map_map]
  · exact (map_eq hM (fun _ => T.Aliased) (fun _ _ => aliased_step) A
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, .nil⟩) fun _ _ a _ _ h => congrArg (f a) h.2.2.1).symm
  · rintro ((⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩) ⟨s, c⟩ <;> simp only [unshort, unshorted]
    · simp
    · split_ifs
      · simp
      · rfl
    · simp
    · simp

def Flagged {β : Type} (l : List (Option (β × Bool))) : Prop := ∃ a, some a ∈ l ∧ a.2 = true

theorem flagged_iff (s : S.MarkedClients X) :
    Flagged (s.sessions.map (Option.map (·.2.2))) ↔ S.Deviated X s := by
  constructor
  · rintro ⟨a, m, e⟩
    obtain ⟨_ | b, n, e'⟩ := List.mem_map.1 m <;> cases e'
    exact ⟨b, n, e⟩
  · rintro ⟨a, m, e⟩
    exact ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, e⟩

variable (hM : M.Pointwise ok) (lim : ℕ∞)
include hM

theorem canonSt_eq (A : Env M Leak α) : canonSt X.marked true lim A =
    (M.run (serve ((S.simulated X.marked true).clients lim)
      (Prod.fst <$> wrap S.unshort A ([], [], 0)) {})).map
      fun o : α × S.MarkedClients X => (o.1, o.2.sessions.map (Option.map (·.2.2))) := by
  have := serve_canon (S.simulated X.marked true) hM lim A
    (β := α × List (Option (X.St × Bool))) fun a l => (a, l.map (Option.map (·.2.2)))
  rw [run_map' _ (serve _ (_ <$> _) _)] at this
  exact this

theorem pr_canonSt (A : Env M Leak α) (E : α × List (Option (X.St × Bool)) → Prop) :
    Pr (canonSt X.marked true lim A) E = Pr (M.run (serve ((S.simulated X.marked true).clients lim)
      (Prod.fst <$> wrap S.unshort A ([], [], 0)) {}))
      fun o : α × S.MarkedClients X => E (o.1, o.2.sessions.map (Option.map (·.2.2))) :=
  (congrArg (Pr · E) (canonSt_eq hM lim A)).trans (Pr_map ..)

theorem unflagged_le (A : Env M Leak α) (E : α → Prop) :
    Pr (canonSt X.marked true lim A) (fun o => E o.1 ∧ ¬ Flagged o.2) ≤
      Pr ((S.simulated X false).withCanon lim A) E := by
  refine (pr_canonSt hM lim A _).trans_le ?_
  rw [withCanon_eq hM, withClients, run_map', Pr_map,
    show (S.simulated X false).unshort (M := M) = S.unshort from rfl]
  generalize (Prod.fst <$> wrap S.unshort A ([], [], 0) : Env M Leak α) = B
  refine avg_le hM fun H o τ e t => ?_
  have l := serve_until_bad (h := (S.simulated X.marked true).clients lim)
    (h' := (S.simulated X false).clients lim) e t (fun s s' => s' = S.unmark X s) (S.Deviated X)
    (fun _ => False) (S.deviated_keeps X H lim) (by simp)
    (fun q s _ e _ _ => e ▸ (S.unmark_step X H lim false q s).mono (by tauto) le_rfl) B
    (s := {}) (s' := {}) rfl
  rw [← serve_at, ← serve_at] at l
  refine (l.pr_le ?_).trans_eq (add_zero _)
  rintro a b (x | x | ⟨x, -⟩) ⟨y, z⟩
  exacts [absurd ((flagged_iff _).2 x) z, x.elim, x ▸ y]

theorem close_once {A A' : Env M Leak α}
    (e : canonSt X.marked true lim A = canonSt X.marked true lim A') :
    Close (S.devAdv X true lim (Prod.fst <$> wrap S.unshort A ([], [], 0)))
      ((S.simulated X false).withCanon lim A) ((S.simulated X false).withCanon lim A') := by
  have d : Pr (canonSt X.marked true lim A) (fun o => Flagged o.2) =
      S.devAdv X true lim (Prod.fst <$> wrap S.unshort A ([], [], 0)) := by
    exact (pr_canonSt hM lim A _).trans (congrArg _ (funext fun o => propext (flagged_iff _)))
  refine Close.of_le fun E => ?_
  have a := unflagged_le (X := X) hM lim A fun x => ¬ E x
  have b := e ▸ unflagged_le (X := X) hM lim A' E
  rw [← d]
  generalize canonSt X.marked true lim A = p at a b
  have fin := ne_top_of_le_ne_top one_ne_top
    (Pr_le_one ((S.simulated X false).withCanon lim A) fun x => ¬ E x)
  rw [← ENNReal.add_le_add_iff_right fin, Pr_add_not, ← Pr_true p]
  refine (Pr_mono p (F := fun o => ((E o.1 ∧ ¬ Flagged o.2) ∨ Flagged o.2) ∨ (¬ E o.1 ∧ ¬ Flagged o.2))
    fun o _ _ => by tauto).trans ((Pr_or ..).trans (add_le_add ((Pr_or ..).trans ?_) a))
  exact add_le_add b le_rfl

end Sylvanite.Final.Scheme
