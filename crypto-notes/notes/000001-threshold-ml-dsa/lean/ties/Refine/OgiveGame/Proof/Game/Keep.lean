import Refine.OgiveGame.Proof.Frame
import Ogive.Proof.Shared.Eval
/-! # A new keeper, a kept pool, and the win -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common Common.Hop
open _root_.Ogive (Hash)
variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y}

/-- A new keeper lies under each keeper of the model that has seen no pool. -/
theorem holds_new (piece) (h : k.seen = []) (p : ∀ pid, (k.pools pid).isSome → pid ∈ k.seen) :
    Holds W i (.new (signer (Y.group W.a W.t) i piece)) k :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, nofun, ⟨by simp [h], p⟩, nofun, nofun, nofun⟩
theorem Holds.unseen (h : Holds W i K k) (e : K.named = []) : k.seen = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun pid m => by simpa [e] using h.seen.1 pid m
theorem keep_ok {a : Pool} (h : (K.keep a).2.isOk) : a.id ∉ K.named ∧ (K.keep a).1 = { K with pools := K.pools ++ [a], named := K.named ++ [a.id] } := by
  unfold Keeper.keep at h ⊢
  split at h
  · rename_i c; exact ⟨c.2.2.1, by rw [if_pos c]⟩
  · cases h
theorem keep_not {a : Pool} (h : ¬ (K.keep a).2.isOk) : (K.keep a).1 = K := by
  unfold Keeper.keep at h ⊢
  split
  · rename_i c; rw [if_pos c] at h; exact (h rfl).elim
  · rfl

/-- A win at the host is a win in the model. -/
theorem wins_of {g : Y.Tables} {pk : PK} {G approved log o} (fit : Y.Fit) (l : Logged log approved) (w : Wins G g pk approved o) :
    fixed g (Ogive.wins G.model pk log o) = .pure true := by
  have v : eval g (accepts _root_.Ogive.fips 55 pk o.1 o.2) := by
    have e := w.1
    rw [fixed_eval g (Ogive.noDraw_accepts Ogive.noDraw_fips 55 pk o.1 o.2)] at e
    have : True ∈ (PMF.pure (eval g (accepts _root_.Ogive.fips 55 pk o.1 o.2)) : PMF Prop).support := by rw [e]; simp
    exact (PMF.mem_support_pure_iff _ _).1 this ▸ trivial
  rw [fixed_eval g (Ogive.noDraw_wins _ pk log o), Ogive.eval_wins]
  exact congrArg _ (decide_eq_true ⟨v, l.new fit w.2⟩)
/-- The verdict of the host is at most that of the model. -/
theorem verdict_le {κ : Type} {g : Y.Tables} (key : Option κ) (pk : κ → PK) {G approved log o} (fit : Y.Fit) (l : Logged log approved) :
    (PMF.pure (∃ s ∈ key, Wins G g (pk s) approved o) : PMF Prop) True ≤
      fixed g (key.elim (pure false) fun s => Ogive.wins G.model (pk s) log o) true := by
  by_cases w : ∃ s ∈ key, Wins G g (pk s) approved o
  · obtain ⟨s, rfl, w⟩ := w
    rw [Option.elim_some, wins_of fit l w, PMF.pure_apply_self]
    exact PMF.coe_le_one _ _
  · rw [PMF.pure_apply, if_neg fun e => w (by rw [← e]; trivial)]; exact zero_le
end Refine.Ogive.Play
