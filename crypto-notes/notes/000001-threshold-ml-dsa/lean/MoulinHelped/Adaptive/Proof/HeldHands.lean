import MoulinHelped.Adaptive.Proof.HeldHandsBridge
import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Programs.All
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
/-! # The simulator need not move the secrets of a resharing -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Back
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Later
open scoped ENNReal
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k n n' : ℕ} {α : Type} {pay : Pay U α} {f f' : First U}

/-- At the pass in session k, the rule f moves the secrets of a resharing and f' does not. Else they agree. -/
theorem pass_back (hG : G.Ok) (hρ : Fitting ρ) (hU : U.Ok pay) (h₁ : Turns k f f) (h₂ : Turns k f' f)
    (plain : ∀ z b κ, b.transcript.task.receivers = ∅ → f z b κ = f' z b κ)
    (hand : ∀ (t : Task G) s, t.receivers ≠ ∅ → ∃ pre : PMF U.σ, ∀ z b X ω, b.transcript.task = t → z.index b.transcript = some k →
      Shows ρ z b X ω → f z b X.κ s = pre.bind (fun s' => (X.anew ω).map (·, s')) ∧ f' z b X.κ s = pre.map (0, ·))
    (x : Move G) (g : x.Reply → Prog (Move G) Move.Reply α) (w : World G) (s : U.σ) (h : AtPass k x w) :
    atPass ρ k pay f x g w s ≤ atPass ρ k pay f' x g w s := by
  obtain ⟨c, r, p, rfl⟩ : ∃ c r p, x = .reply c r p := let ⟨c, r, p, _, _, e, _⟩ := h; ⟨c, r, p, e⟩
  by_cases some : ∃ ω, w.Explains ρ k ω
  swap
  · exact le_of_eq (tsum_congr fun ω => by rw [if_neg fun e => some ⟨ω, e⟩, if_neg fun e => some ⟨ω, e⟩])
  obtain ⟨ω₀, h₀⟩ := some
  obtain ⟨w₁, a, I, X, no, of, run, index, kept, dg, rid, new, seat, ended, same, all⟩ := bridge (U := U) hG hρ h h₀
  let e (o : OutputShares) : Entry G := ⟨a.party, X.d.afterCommit, no, of, X.κ.revealed, o⟩
  let Φ (s : U.σ) (o : Party G → OutputShares) : ℝ≥0∞ := avg (U.enter (e (o a.party)) s) fun z =>
    valOn ρ k pay f ω₀ (g z.1) ((w₁.put k ω₀).add I (fun j => o j - X.takes ω₀ 0 j), z.2)
  have back (o : Party G → OutputShares) (j) : X.takes ω₀ (fun j => o j - X.takes ω₀ 0 j) j = o j := by
    simp only [Scene.takes, carried, Pi.zero_apply]; abel
  have after (f₀ : First U) (t : Turns k f₀ f) (ω ω' v v' A s') (hω : w.Explains ρ k ω) (hω' : w.Explains ρ k ω')
      (kin : ∀ j ∈ X.d.task.enters, Kin X.d.task j (X.takes ω v j) (X.takes ω' v' j)) :
      valOn ρ k pay f₀ ω A ((w₁.put k ω).add I v, s') = valOn ρ k pay f ω' A ((w₁.put k ω').add I v', s') :=
    past_eq keeps passed hG hρ hU t s' A run index kept (dg ▸ rid) new ((all ω hω).1 v) (by
      rw [dg, (all ω hω).2.1, (all ω' hω').2.1]; exact kin)
  have kin (s') (o o' : Party G → OutputShares) (hk : ∀ j ∈ X.d.task.enters, Kin X.d.task j (o j) (o' j)) : Φ s' o = Φ s' o' := by
    simp only [Φ]
    rw [show U.enter (e (o a.party)) s' = U.enter (e (o' a.party)) s' from
      hU.kin (e (o a.party)) _ s' ((Later.kin_after ..).2 (hk _ seat))]
    exact congrArg _ (funext fun z => after f h₁ _ _ _ _ _ _ h₀ h₀ fun j hj => by rw [back, back]; exact hk j hj)
  have one (ω) (hω : w.Explains ρ k ω) : ∃ b : PrepRun G, b.transcript = X.d ∧ Shows ρ (w₁.put k ω) b X ω ∧ ∀ f₀ : First U, Turns k f₀ f →
      (avg (step ρ ((withFirst ρ f₀).given k ω) (.reply c r p) (w.put k ω, s)) fun y => valOn ρ k pay f₀ ω (g y.1) y.2) =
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

variable (g : Oracles) {w w' : World G} {a : PrepRun G} {κ : PrepResult G}
theorem opening_congr (h1 : w'.secrets a κ = w.secrets a κ) (h2 : w'.holds a.transcript = w.holds a.transcript)
    (h3 : w'.otherDithers a.transcript = w.otherDithers a.transcript) (h4 : w'.committed.length = w.committed.length) :
    Sim.opening w' a κ = Sim.opening w a κ := by
  funext n ω
  have h2' (h) : (w'.peerRun a.transcript h).elim ⟨0, 0, 0⟩ w'.own = (w.peerRun a.transcript h).elim ⟨0, 0, 0⟩ w.own := congrFun h2 h
  unfold Sim.opening
  dsimp only
  rw [h1, h3, h4]
  rcases (a.transcript.task.holders \ G.corrupt).min with _ | h
  · rfl
  · dsimp only; rw [h2']
theorem free_agree (hn : n ∈ ({k, k + 1} : Set ℕ)) (hn' : n' ∈ ({k, k + 1} : Set ℕ)) (w : World G) (a κ)
    (i : w.index a.transcript ≠ some k) : freeFirst g n w a κ = freeFirst g n' w a κ := by
  have t : (∃ m ∈ w.index a.transcript, m < n) ↔ ∃ m ∈ w.index a.transcript, m < n' :=
    exists_congr fun m => and_congr_right fun h => by
      have : m ≠ k := fun t => i (t ▸ h)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn hn'
      omega
  funext z
  simp only [freeFirst, t]
theorem free_off (n : ℕ) (nd : (w.tables.map (·.1)).Nodup) (hd : w.index a.transcript ≠ some k) (ω : Draw G) (q)
    (hq : q.length = w.committed.length) : freeFirst g n { w.put k ω with committed := q } a κ = freeFirst g n w a κ := by
  generalize hz : ({ w.put k ω with committed := q } : World G) = z
  have e1 : z.Sound Task.plan a.transcript ↔ w.Sound Task.plan a.transcript := hz ▸ sound_put (ω := ω) _ nd hd
  have tot : z.secrets a κ = w.secrets a κ := hz ▸ put_totals_off (ω := ω) nd hd κ
  have mate : z.peerRun a.transcript = w.peerRun a.transcript := hz ▸ put_mate_off (ω := ω) hd
  have e2 : Sim.opening z a κ = Sim.opening w a κ := opening_congr tot (hz ▸ put_holds_off (ω := ω) nd hd)
    (by funext h c; simp only [World.otherDithers, mate]) (hz ▸ hq)
  have e3 : z.index a.transcript = w.index a.transcript := hz ▸ put_index w k ω _
  have e4 : z.added a κ = w.added a κ := hz ▸ put_added_off (ω := ω) nd hd κ
  have e5 : z.Doomed a.transcript ↔ w.Doomed a.transcript := hz ▸ put_doomed_off (ω := ω) hd
  have late : Sim.firstLate z a κ = Sim.firstLate w a κ := by unfold Sim.firstLate; rw [e2]
  funext s
  simp only [freeFirst, World.handed, e1, late, e3, e4, e5, tot]
theorem free_turns (hn : n ∈ ({k, k + 1} : Set ℕ)) (hn' : n' ∈ ({k, k + 1} : Set ℕ)) : Turns k (freeFirst (G := G) g n) (freeFirst g n') :=
  fun w b κ _ _ ω nd hd => (free_off g n' nd hd ω _ (List.length_map ..)).trans (free_agree g hn' hn w b κ hd)
theorem free_hand (t : Task G) (s : (freeOn G g).σ) (hn : t.receivers ≠ ∅) : ∃ pre : PMF (freeOn G g).σ, ∀ z b X ω, b.transcript.task = t →
    z.index b.transcript = some k → Shows Task.plan z b X ω →
    freeFirst g k z b X.κ s = pre.bind (fun s' => (X.anew ω).map (·, s')) ∧ freeFirst g (k + 1) z b X.κ s = pre.map (0, ·) := by
  have slots := Task.plain_of_new hn
  let p : Sims G Unit := fun n => do
    let ω ← sample (lateLaw G); pure ((), { n with coins := n.coins ++ [ω], moved := n.moved ++ [⟨n.coins.length, t.holders, 0, 0, 0, 0⟩] })
  refine ⟨(onBox G g (p.run s.2.1) s.2.2).map fun r => (s.1, r.1.2, r.2), fun z b X ω ht i shows => ?_⟩
  have sound : z.Sound Task.plan b.transcript := ⟨fun _ e => (hn (ht ▸ e)).elim, fun e => (e (ht ▸ slots)).elim⟩
  have late : Sim.firstLate z b X.κ = p := by
    have e (n c) : Sim.opening z b X.κ n c = pure ⟨n, t.holders, 0, 0, 0, 0⟩ := by
      unfold Sim.opening
      rw [ht]
      cases t with
      | keygen => exact (hn rfl).elim
      | batch => exact (hn rfl).elim
      | reshare S key ρ => dsimp only; split <;> rfl
    funext n
    simp only [Sim.firstLate, e, pure_bind, p]
  have law : (do pure (z.added b X.κ (← z.handed b X.κ) (← unif (Table G))) : PMF _) = X.anew ω := by
    rw [Scene.anew, ← shows.redraw, ← shows.added, World.redraw]
    simp only [ht, slots, hn, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false]
  simp only [freeFirst, sound, not_true_eq_false, if_false, late, law, ht, hn, i, ne_eq, not_false_eq_true, true_and, Option.mem_def,
    Option.some.injEq, exists_eq_left', lt_irrefl, Nat.lt_succ_self, if_true, pure_bind]
  exact ⟨Eq.symm ((PMF.bind_map ..).trans rfl), Eq.symm ((PMF.map_comp ..).trans rfl)⟩
end Back
open Back in
theorem handsBack (ok : HeldOk) : HandsBack := fun G g B k hG => by
  have hρ := planned G hG
  have hU := (ok G g).2.2
  have l (n) : First.Local k (freeFirst (G := G) g n) := fun w a κ ω nd hd => free_off g n nd hd ω _ rfl
  have agree := free_agree (G := G) (k := k) g (.inl rfl) (.inr rfl)
  refine (early hG hρ (freeFirst g k) k (freePay g) B _).trans_le (le_of_le_of_eq ?_ (early hG hρ (freeFirst g (k + 1)) k (freePay g) B _).symm)
  exact posterior keeps G Win Task.plan _ (freePay g) k _ _ hG hρ hU (l k) (l (k + 1)) agree
    (fun ω w s A h dead => (dead_eq keeps passed hG hρ agree s A h ((put_dead ..).2 dead)).le)
    (fun x r w s h _ => pass_back hG hρ hU (free_turns g (.inl rfl) (.inl rfl)) (free_turns g (.inr rfl) (.inl rfl))
      (fun z b κ e => by funext s; simp only [freeFirst, e, ne_eq, not_true_eq_false, false_and]) (free_hand g) x r w s h) B _
end MoulinHelped.Adaptive
