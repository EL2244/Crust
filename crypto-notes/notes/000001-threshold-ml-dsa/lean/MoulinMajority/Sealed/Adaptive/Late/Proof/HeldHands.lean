import MoulinMajority.Sealed.Adaptive.Late.Proof.Redraw
import MoulinMajority.Adaptive.Proof.HeldHands
/-! # The simulator need not move the secrets of a resharing, with late names -/
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Late
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Later MoulinMajority.Adaptive.Back
open scoped ENNReal
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {w : World G} {a : PrepRun G} {k : ℕ} {κ : PrepResult G} {I : SessionId G}
  {v v' : Party G → OutputShares} {ω ω' : Draw G} {α : Type} {pay : Pay U α} {f f' : First U}

/-- The draws of session k may be made first. -/
theorem early_first (hG : G.Ok) (hρ : Fitting ρ) (f : First U) (k : ℕ) (pay : Pay U α) (A s) :
    worthLate ρ (withFirst ρ f) pay A s = avg drawLaw fun ω => worthLate ρ ((withFirst ρ f).given k ω) pay A s := by
  rw [draws_worth (late_table ρ (withFirst ρ f) (fun _ => rfl) k) (fun _ _ => by rw [late_tables]) hG hρ pay A s, drawLaw_eq, avg_bind₁]
  refine congrArg _ (funext fun T => ?_)
  have all (D : Finset (Party G)) : worthLate ρ ((withFirst ρ f).fixT k T) pay A s =
      avg early_dithLaw fun v => worthLate ρ ((withFirst ρ f).givenOn k T D v) pay A s := by
    induction D using Finset.induction_on with
    | empty => simp only [givenOn_empty]; exact (mean_const _ _).symm
    | insert j D hj ih =>
      refine ih.trans (Eq.trans ?_ (each_redraw seatDith j _))
      exact congrArg _ (funext fun v => draws_worth (late_dith ρ (withFirst ρ f) (fun _ _ => rfl) k T hj v)
        (fun _ _ => drewAt_named) hG hρ pay A s)
  rw [all univ, Check.Post.avg_map']
  simp only [givenOn_univ]

theorem dead_late (hG : G.Ok) (hρ : Fitting ρ) (agree : ∀ w a κ, w.index a.transcript ≠ some k → f w a κ = f' w a κ) (s A) (h : w.Sane ρ) (dead : w.Dead k) :
    valOnLate ρ k pay f ω A (w, s) = valOnLate ρ k pay f' ω A (w, s) := by
  refine Eq.symm (val_map id (fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.Dead k) (fun _ _ => rfl) (fun x z e y hy => ?_)
    (fun x z e => ?_) A (w, s) ⟨h, dead⟩)
  · obtain ⟨sane, mv⟩ := keepsLate hG hρ _ x z e.1 y hy
    exact ⟨sane, dead_grow (grows_move hG hρ (late_sane e.1) mv) (dead_named.2 e.2)⟩
  · simp only [stepLate, step, id]
    rw [answer_same (late_sane e.1).toTidy (fun w a κ i => (agree w a κ i).symm) ω x
      (not_atPass keeps passed hG hρ (late_sane e.1) (dead_named.2 e.2) x)]
    exact (PMF.map_id _).symm
theorem past_named (hG : G.Ok) (hρ : Fitting ρ) (hU : U.Ok pay) (hf : Turns k f f') (s A) (ha : a ∈ w.runs) (index : w.index a.transcript = some k)
    (kept : a.result = some κ) (rid : a.transcript.sid = some I) (new : w.committed.lookup I = none) (explains : (w.add I v).Explains ρ k ω)
    (kin : ∀ j ∈ a.transcript.task.enters, Kin a.transcript.task j (carried a.transcript.task κ j ((w.put k ω).holds a.transcript j) (v j))
      (carried a.transcript.task κ j ((w.put k ω').holds a.transcript j) (v' j))) :
    valOnLate ρ k pay f ω A ((w.put k ω).add I v, s) = valOnLate ρ k pay f' ω' A ((w.put k ω').add I v', s) := by
  have start : turn k I v' ω' ((w.put k ω).add I v) = (w.put k ω').add I v' := by
    have e := reset_append (I := I) (J := I) (v := v') w.committed v
    rw [if_pos rfl, reset_none new] at e
    have e' := put_put (w.add I v) k ω ω'
    have e'' := congrArg₂ (fun (z : World G) l => World.mk z.runs z.tags z.tables l) e' e
    exact e''
  rw [← start]
  have kept' : (w.putRun k ω a).result = some κ := by simpa using kept
  have rid' : (w.putRun k ω a).transcript.sid = some I := by simpa using rid
  refine Eq.symm (val_map (fun z : World G × U.σ => (turn k I v' ω' z.1, z.2))
    (fun z => Past ρ (w.putRun k ω a) k κ I v v' ω' z.1) (fun _ _ => rfl) (fun x z e y hy => ?_) (fun x z e => ?_) A
    ((w.put k ω).add I v, s) ⟨explains, ?_, ?_, ?_, ?_⟩)
  · obtain ⟨sane, mv⟩ := keepsLate hG hρ _ x z e.sane y hy
    exact (past_late hG hρ kept' e).grow passed hG hρ kept' sane (grows_move hG hρ (late_sane e.sane) mv)
  · simp only [stepLate, step]
    rw [turn_named, Back.answer_turn passed hG hρ kept' rid' hU hf (past_late hG hρ kept' e) x, StateT.run_map, PMF.map_comp, PMF.monad_map_eq_map, PMF.map_comp]
    rfl
  · exact put_runs w k ω ▸ List.mem_map_of_mem ha
  · rw [putRun_dg]; exact (put_index w k ω _).trans index
  · show (w.committed ++ [(I, v)]).lookup I = some v
    rw [List.lookup_append, new]; simp
  · have e : ((w.put k ω).add I v).put k ω' = (w.add I v).put k ω' := put_put (w.add I v) k ω ω'
    rw [putRun_dg, e]; exact kin
/-- At the pass in session k, the rule f moves the secrets of a resharing and f' does not. Else they agree. -/
theorem pass_backLate (hG : G.Ok) (hρ : Fitting ρ) (hU : U.Ok pay) (h₁ : Turns k f f) (h₂ : Turns k f' f)
    (plain : ∀ z b κ, b.transcript.task.receivers = ∅ → f z b κ = f' z b κ)
    (hand : ∀ (t : Task G) s, t.receivers ≠ ∅ → ∃ pre : PMF U.σ, ∀ z b X ω, b.transcript.task = t → z.index b.transcript = some k →
      Shows ρ z b X ω → f z b X.κ s = pre.bind (fun s' => (X.anew ω).map (·, s')) ∧ f' z b X.κ s = pre.map (0, ·))
    (x : Move G) (g : x.Reply → Prog (Move G) Move.Reply α) (w : World G) (s : U.σ) (h : AtPass k x w) :
    atPassLate ρ k pay f x g w s ≤ atPassLate ρ k pay f' x g w s := by
  obtain ⟨c, r, p, rfl⟩ : ∃ c r p, x = .reply c r p := let ⟨c, r, p, _, _, e, _⟩ := h; ⟨c, r, p, e⟩
  by_cases some : ∃ ω, w.Explains ρ k ω
  swap
  · exact le_of_eq (tsum_congr fun ω => by rw [if_neg fun e => some ⟨ω, e⟩, if_neg fun e => some ⟨ω, e⟩])
  obtain ⟨ω₀, h₀⟩ := some
  obtain ⟨w₁, a, I, X, no, of, run, index, kept, dg, rid, new, seat, ended, same, all⟩ := bridge (U := U) hG hρ h h₀
  let e (o : OutputShares) : Entry G := ⟨a.party, X.d.afterCommit, no, of, X.κ.revealed, o⟩
  let Φ (s : U.σ) (o : Party G → OutputShares) : ℝ≥0∞ := avg (U.enter (e (o a.party)) s) fun z =>
    valOnLate ρ k pay f ω₀ (g z.1) ((w₁.put k ω₀).add I (fun j => o j - X.takes ω₀ 0 j), z.2)
  have back (o : Party G → OutputShares) (j) : X.takes ω₀ (fun j => o j - X.takes ω₀ 0 j) j = o j := by
    simp only [Scene.takes, carried, Pi.zero_apply]; abel
  have after (f₀ : First U) (t : Turns k f₀ f) (ω ω' v v' A s') (hω : w.Explains ρ k ω) (hω' : w.Explains ρ k ω')
      (kin : ∀ j ∈ X.d.task.enters, Kin X.d.task j (X.takes ω v j) (X.takes ω' v' j)) :
      valOnLate ρ k pay f₀ ω A ((w₁.put k ω).add I v, s') = valOnLate ρ k pay f ω' A ((w₁.put k ω').add I v', s') :=
    past_named hG hρ hU t s' A run index kept (dg ▸ rid) new ((all ω hω).1 v) (by
      rw [dg, (all ω hω).2.1, (all ω' hω').2.1]; exact kin)
  have kin (s') (o o' : Party G → OutputShares) (hk : ∀ j ∈ X.d.task.enters, Kin X.d.task j (o j) (o' j)) : Φ s' o = Φ s' o' := by
    simp only [Φ]
    rw [show U.enter (e (o a.party)) s' = U.enter (e (o' a.party)) s' from
      hU.kin (e (o a.party)) _ s' ((Later.kin_after ..).2 (hk _ seat))]
    exact congrArg _ (funext fun z => after f h₁ _ _ _ _ _ _ h₀ h₀ fun j hj => by rw [back, back]; exact hk j hj)
  have one (ω) (hω : w.Explains ρ k ω) : ∃ b : PrepRun G, b.transcript = X.d ∧ Shows ρ (w₁.put k ω) b X ω ∧ ∀ f₀ : First U, Turns k f₀ f →
      (avg (step ρ ((withFirst ρ f₀).given k ω) (.reply c r p) (w.put k ω, s)) fun y => valOnLate ρ k pay f₀ ω (g y.1) y.2) =
        avg (f₀ (w₁.put k ω) b X.κ s) fun y => Φ y.2 (X.takes ω y.1) := by
    obtain ⟨b, hb, shows, go⟩ := (all ω hω).2.2
    refine ⟨b, hb, shows, fun f₀ t => ?_⟩
    rw [go, avg_bind₁]
    refine congrArg _ (funext fun y => ?_)
    rw [avg_map₀]
    exact congrArg _ (funext fun z => after f₀ t _ _ _ _ _ _ hω h₀ fun j _ => by rw [back]; exact Kin.same ..)
  by_cases hn : X.d.task.receivers = ∅
  · refine le_of_eq (tsum_congr fun ω => congrArg _ ?_)
    split_ifs with hω
    · obtain ⟨b, hb, -, go⟩ := one ω hω
      rw [go f h₁, go f' h₂, plain _ b _ (hb ▸ hn)]
    · rfl
  obtain ⟨pre, hpre⟩ := hand X.d.task s hn
  have hX : X.Ended := ended.resolve_right fun t => hn (Task.new_packed t.ok.packed)
  refine le_of_eq_of_le (tsum_congr fun ω => congrArg _ ?_) ((swap_back hG hX hn (w.Explains ρ k) (fun o => avg pre (Φ · o)) same
    fun o o' hk => congrArg _ (funext fun s' => kin s' o o' hk)).trans_eq (tsum_congr fun ω => congrArg _ ?_))
  all_goals
    split_ifs with hω
    swap
    · rfl
    obtain ⟨b, hb, shows, go⟩ := one ω hω
    have e := hpre _ b X ω (hb ▸ rfl) (by rw [put_index, hb, ← dg]; exact index) shows
  · rw [go f h₁, e.1, avg_bind₁]
    simp only [avg_map₀]
    exact Up.mean_comm ..
  · rw [go f' h₂, e.2, avg_map₀]

theorem handsLate : HandsLate := fun G g B k hG => by
  have hρ := planned G hG
  have hU := (heldOk G g).2
  have l (n) : First.Local k (freeFirst (G := G) g n) := fun w a κ ω nd hd => free_off g n nd hd ω _ rfl
  have agree := free_agree (G := G) (k := k) g (.inl rfl) (.inr rfl)
  refine (early_first hG hρ (freeFirst g k) k (freePay g) B _).trans_le (le_of_le_of_eq ?_ (early_first hG hρ (freeFirst g (k + 1)) k (freePay g) B _).symm)
  exact posteriorLate hG hρ (l k) (l (k + 1)) agree
    (fun ω w s A h dead => (dead_late hG hρ agree s A h ((put_dead ..).2 dead)).le)
    (fun x r w s h => pass_backLate hG hρ hU (free_turns g (.inl rfl) (.inl rfl)) (free_turns g (.inr rfl) (.inl rfl))
      (fun z b κ e => by funext s; simp only [freeFirst, e, ne_eq, not_true_eq_false, false_and]) (free_hand g) x r w s h) B _
end MoulinMajority.Adaptive.Late
