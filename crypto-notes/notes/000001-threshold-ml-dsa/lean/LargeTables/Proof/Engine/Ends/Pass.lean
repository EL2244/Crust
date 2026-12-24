import LargeTables.Proof.Engine.Ends.Moves

/-! A pass in the public program on the simulator's values, and in the ideal world. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {ω : Omega G} {z : Pub G} {s : G.Sim} {F : G.Func} {τ : Log G}

theorem now_eq {j n p a} (h : RunOk C X z j n p a) : p.L.now = p.digest p.L.seen.length := by
  rw [h.shape.2.1]; exact congrArg (·.L.now) h.shape.1
theorem past_of {j n p a} (h : RunOk C X z j n p a) (hp : z.runs j n = some (p, a)) : z.past p.L.rid j = some p := by
  simp only [Pub.past, h.named.1, Option.bind_some, hp, Option.map_some]
theorem took_last {L L' : G.Live} {i e} {s s' : Pub G} (d : Due L i e) (k : Took X L s e (some L') s') (w : L'.taken = L'.levels + 4) :
    ∃ sum y, e = .last sum y ∧ L' = { L with taken := L.taken + 1 } ∧ s' = s ∧ L.taken = L.levels + 3 := by
  have t : L.taken = L.levels + 3 := by have := k.next; simp only [Live.levels, this.1, this.2.2.2.2] at w ⊢; omega
  cases k <;> simp only [Due, Live.levels] at d t
  case last sum y => exact ⟨sum, y, rfl, rfl, rfl, t⟩
  all_goals omega

/-- The state is not reachable, or not both good and sound. -/
def Dead (C C' : Finset G.H) (X : G.Profile) (ω : Omega G) (s : Pub G × Log G) : Prop := ¬ Reach C C' X s.1 s.2 ∨ ¬ (s.1.Good ∧ Sound C C' true ω s.2)

theorem pass_le (hX : ∀ x y, X x = some y → y.prog.Good) (h : Twin C C' X ω z s F) (b : Base z) (f : Facts C X z τ) (nc : ¬ z.clash) {i n p sum y} (hp : z.runs i n = some (p, .live))
    (t : p.L.taken = p.L.levels + 3) (τ₁ : Log G) (φ : Pub G × Log G → ℝ≥0∞) (ψ : G.Sim × G.Func × Tab (Hash.Ans G) → ℝ≥0∞)
    (le : ∀ z' τ' s' F', Twin C C' X ω z' s' F' → φ (z', τ') ≤ ψ (s', F', z'.tab)) (zero : ∀ a, Dead C C' X ω a → φ a = 0) :
    let p' := p.next { p.L with taken := p.L.taken + 1 }; let L := p'.as C' true i
    let s' : G.Sim := { s with parties := { s.parties with runs := put s.parties.runs i n (.passed L) } }
    mean (lawWith ((world C C' true false).host ω) (passes i n p' ((z.tested C i p (.last sum y)).set i n p' .passed)) τ₁) φ ≤
      mean (lawWith (ro (Hash.law G)) (adversary C C' (.pass i n (L.seen.map (·.1)) (s'.shift C C' L.prog L.rid) (s'.vectors C C' L.rid)) F) z.tab)
        fun r => ψ ({ s' with named := update s.named L.now (some ((s.named L.now).getD (s'.vectors C C' L.rid))) }, r.1.2, r.2) := by
  intro p' L s'
  rw [mean_passes]
  by_cases fg : z.Forges C i p (.last sum y)
  · simp only []
    split_ifs
    · exact (mean_le _ fun m _ => (zero _ (.inr fun g => g.1.2.2 (Or.inr fg))).le).trans zero_le
    · exact (zero _ (.inr fun g => g.1.2.2 (Or.inr fg))).le.trans zero_le
  have others := (not_not.1 fg).1
  have ok := f.runs i n p _ hp
  have joined : F.joined i n = some p.L.rid := by rw [h.joined, hp]; rfl
  obtain ⟨B, hB⟩ : ∃ B, F.records p.L.rid = some B :=
    Option.ne_none_iff_exists'.1 fun e => by simpa [(h.blank _ e).1 i] using ok.named.1
  obtain ⟨r₁, ⟨y₁, r₂, r₃⟩, r₄, r₅⟩ := h.records _ B hB
  obtain ⟨x₂, y₂, n₂, n₃, n₄⟩ := ok.named.2
  have unpassed : F.passed i n = none := Option.eq_none_iff_forall_ne_some.2 fun g e => by
    obtain ⟨_, x, -⟩ := (h.passed i n g).1 e; cases hp.symm.trans x
  have all : ∀ j ∉ C, (B.priv j).isSome := fun j hj => by
    rw [r₄]
    by_cases c : j = i
    · rw [c, past_of ok hp]; rfl
    · obtain ⟨q, hq, -⟩ := others j hj c
      rw [show z.past p.L.rid j = some q from hq]; rfl
  have down : lawWith (ro (Hash.law G)) (descend (L.seen.map (·.1)) 0 p.L.rid) z.tab = PMF.pure (p.L.now, z.tab) := by
    have := descend_eq z.tab p.digest p.L.seen 0 fun k e c x => by rw [Nat.zero_add]; exact ok.chain k e c x
    rwa [Nat.zero_add, ← now_eq ok] at this
  simp only [adversary, joined, Option.bind_some, hB]
  rw [if_pos (And.intro unpassed all), mean_lawWith_seq, down, mean_pure]
  dsimp only
  cases fi : z.first p.L.rid with
  | some g =>
    obtain ⟨j, m, q, hq, e₁, e₂⟩ := b.first _ g fi
    have ok' := f.runs j m q _ hq
    have c : j ≠ i := fun c => by
      subst c
      have := ok'.named.1.symm.trans (e₁ ▸ ok.named.1); cases this; cases hp.symm.trans hq
    obtain ⟨q', hq', -, d⟩ := others j ok'.honest c
    have pq := past_of ok' hq
    rw [e₁] at pq
    obtain rfl : q = q' := Option.some.inj (pq.symm.trans hq')
    have pr : q.L.prog = p.L.prog := f.one _ j i q p pq (past_of ok hp)
    have gn : g = p.L.now := by
      rw [← e₂, now_eq ok', now_eq ok, ok'.shape.2.1, ok.shape.2.1, ok'.shape.2.2.2.2.2.1 rfl, t, Live.levels, Live.levels, pr]
      convert d using 2 <;> (unfold pubs; rw [if_neg (by omega)]; omega)
    subst gn
    have md := h.madeOf j m _ ((h.passed j m _).2 ⟨q, hq, e₂⟩)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 md
    obtain ⟨y', hy', -⟩ := h.named _ v hv
    rw [if_neg (show ¬ ((z.tested C i p (.last sum y)).set i n p' .passed).first p'.L.rid = none from fun e => by cases fi.symm.trans e),
      if_pos (r₅.trans fi), mean_lawWith_pure, if_pos trivial]
    have u : update s.named L.now (some ((s.named L.now).getD (s'.vectors C C' L.rid))) = s.named := by
      rw [show s.named L.now = some y' from hy', Option.getD_some]; exact update_eq_self_iff.2 hy'.symm
    rw [u]
    exact le _ _ _ _ (h.kept (p' := p') hp rfl rfl md)
  | none =>
    have md : z.made p.L.now = none := Option.not_isSome_iff_eq_none.1 fun e => by
      obtain ⟨j, m, q, hq, e₂⟩ := b.made _ e
      have ok' := f.runs j m q _ hq
      have := (f.views j m q _ i n p _ _ _ hq hp ok'.shape.2.2.1.ge ok.shape.2.2.1.ge ((now_eq ok').symm.trans (e₂.trans (now_eq ok)))).2.1
      simpa [this, fi] using b.passed j m q hq
    have pr : B.prog = p.L.prog := by
      have : (Hash.name B.x : G.Hash) = .name x₂ := b.inj nc _ _ _ _ _ r₁ n₄ rfl rfl
      cases this; cases r₂.symm.trans n₂; exact r₃.symm.trans n₃
    set z' := (z.tested C i p (.last sum y)).set i n p' .passed with hz'
    have pts : s'.points C C' p'.L.rid = (z'.snap p').points C C' true ω.1 := by
      refine sim_points ?_ h.run (fun l => ?_) (b.known i n (by simp [hp])) fun l m o => ?_
      · rw [parties_put (z := z) (p := p') (a := .passed) (by rfl) (by rfl), ← h.parties]; rfl
      · exact (put_ne _ _ fun c => by rw [← c.2, b.above i 0 (.inr rfl)] at hp; cases hp).trans (b.above l 0 (.inr rfl))
      · rcases put_cases z.runs i n (some (p', .passed)) l m with ⟨-, -, x⟩ | ⟨-, x⟩
        · exact ⟨_, _, x, rfl⟩
        · obtain ⟨q, a, hq, e⟩ := f.run _ l m o
          exact ⟨q, a, x.trans hq, f.one p.L.rid i l p q (past_of ok hp) (e ▸ past_of (f.runs l m q a hq) hq)⟩
    have sh : s'.shift C C' L.prog L.rid = (z'.snap p').shift C C' ω.1 p.L.prog := by unfold Sim.shift Snap.shift; rw [← pts]; rfl
    have vc : s'.vectors C C' L.rid = (z'.snap p').vectors C C' true ω.1 := by unfold Sim.vectors Snap.vectors; rw [← pts]; rfl
    have pv : (fun l => (B.priv l).getD 0) = (z'.snap p').priv := funext fun l => by
      rw [r₄, ← past_put (z' := z') (p' := p') hp rfl rfl rfl]; rfl
    rw [if_pos (show z'.first p'.L.rid = none from fi), if_neg (show ¬ B.first = some p.L.now by simp [r₅, fi]), sh, vc, pv, pr]
    simp only [answer, if_true]
    by_cases wi : p.L.prog.Within ((z'.snap p').shift C C' ω.1 p.L.prog)
    · rw [if_pos (show p'.L.prog.Within ((z'.snap p').shift C C' ω.1 p'.L.prog) from wi), if_pos (And.intro (r₅.trans fi) (And.intro (h.made ▸ md) wi)),
        mean_lawWith_map, mean_lawWith_sample, mean_map', show s.named L.now = none from h.unnamed _ md, h.store, h.outs]
      refine mean_mono _ fun piece _ => le _ _ _ _ ?_
      have := (h.opened (p := p') hB md p.L.prog (p.L.prog.run (p.L.prog.start C' (z.given p.L.prog) (z'.snap p').priv piece
        ((z'.snap p').shift C C' ω.1 p.L.prog)) p.L.prog.depth) ((z'.snap p').vectors C C' true ω.1)).kept (p' := p') (b := z.forged ∨ z.Forges C i p (.last sum y))
        hp rfl rfl (by simp [Pub.opened])
      rw [h.store, pr] at this
      exact this
    · rw [if_neg (show ¬ p'.L.prog.Within ((z'.snap p').shift C C' ω.1 p'.L.prog) from wi), mean_pure']
      refine (zero _ (.inr fun g => wi (within (n₃ ▸ hX x₂ y₂ n₂) _ ?_))).le.trans zero_le
      exact (g.2 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).2.1

end LargeTables.Engine.Ends
