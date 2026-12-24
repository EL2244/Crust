import ExactSeeds.Robust.Proof.Join.RunCouple
/-! # The acts of runs and audits -/
namespace ExactSeeds.Robust.Join.Proof
open Classical Common Setup Runs

namespace Runs
variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat} {cap : ℕ}
  {a : Rho × Mat} {s : Pair} {hid : G.Streams} {u : Left J h a} {v : Right J h a} {i : G.H}
theorem host_run (t streams) (st : (J a.2).State) (r) : Setup.host H a s t streams (.inr (.run i r)) st =
    (own (st.party i).books r).elim (pure (.refused, st)) fun x =>
      if Admits (st.party i).books x r.lays then acts H a s streams st i (.start i x r.lays) else pure (.refused, st) := rfl
theorem host_audit (t streams) (st : (J a.2).State) (l) : Setup.host H a s t streams (.inr (.audit i l)) st =
    (l.mapM (item (st.party i).books)).elim (pure (.refused, st)) fun l => acts H a s streams st i (.audit i l) := rfl
theorem clerk_run (W pk) (w : Clerk J h a.2) (r) : clerk W pk (.inr (.run i r)) w = (own (w.books i) r).elim (pure (.refused, w)) fun x =>
    if Admits (w.books i) x r.lays then w.follows W pk i (.start i (onRun (w.number i) x) r.lays) (.start i x r.lays)
    else pure (.refused, w) := rfl
theorem clerk_audit (W pk) (w : Clerk J h a.2) (l) : clerk W pk (.inr (.audit i l)) w = (l.mapM (item (w.books i))).elim (pure (.refused, w))
    fun l => w.follows W pk i (.audit i (l.map (onName (w.number i)))) (.audit i l) := rfl
/-- An ask that both sides refuse at once. -/
theorem coupled_none (R : Rel H s u v) {c : (J a.2).Ask}
    (q : quiet H a s (moved hid) (.inr c) u.1 = (fun y => (y.1, { u.1 with st := y.2 })) <$>
      (Setup.host H a s (Classical.arbitrary _) (moved hid) (.inr c) u.1.st).via blind)
    (e : Setup.host H a s (Classical.arbitrary _) (moved hid) (.inr c) u.1.st = pure (.refused, u.1.st))
    (e' : clerk (.plain H E) (a, image a.2 s) (.inr c) v.1 = pure (.refused, v.1)) :
    Coupled (fun r r' => Bad cap r.2 ∨ (r'.1 = r.1 ∧ Rel H s r.2 r'.2)) 1 0
      (left J h H a s hid (.inr c) u) (right J h H E cap a s hid (.inr c) v) := by
  unfold left right
  rw [under, under, q, e, e']
  exact .map (.pure (.inr ⟨rfl, R⟩))
end Runs

theorem stepRun_of (rules : RulesRenamed) (points : PointsTrue) (response : ResponseTrue) (usable : UsableStays) (marks : MarksStay) :
    StepRun := by
  intro Γ G J h H E cap a s hid F F' c u v p R _
  rcases c with _ | c
  · exact p.elim
  cases c <;> try exact p.elim
  case run i r =>
    rcases e : own (u.1.st.party i).books r with _ | q
    · exact coupled_none R rfl (by rw [host_run, e]; rfl) (by rw [clerk_run, rel_own R i, e]; rfl)
    by_cases ok : Admits (u.1.st.party i).books q r.lays
    swap
    · exact coupled_none R rfl (by rw [host_run, e]; exact if_neg ok) (by rw [clerk_run, rel_own R i, rel_admits R i, e]; exact if_neg ok)
    exact coupled_acts points response usable marks F F' R _ i rfl (by rw [host_run, e]; exact if_pos ok)
      (by rw [clerk_run, rel_own R i, rel_admits R i, e]; exact if_pos ok)
      (acts_start rules F' (rel_ready R i) (rel_views R i) R.tally.2 _ q _ (own_lt e) (rel_start R i points F F' ok))
  case audit i l =>
    rcases e : l.mapM (item (u.1.st.party i).books) with _ | q
    · exact coupled_none R rfl (by rw [host_audit, e]; rfl) (by rw [clerk_audit, rel_item R i, e]; rfl)
    refine coupled_acts points response usable marks F F' R _ i rfl (by rw [host_audit, e]; rfl) (by rw [clerk_audit, rel_item R i, e]; rfl)
      (acts_audit rules F' (rel_ready R i) (rel_views R i) R.tally.2 _ q (items_lt e) fun z c => ⟨?_, rel_served R i points F F' z c⟩)
    obtain ⟨⟨x, l, e⟩, -⟩ := (R.party i).usable.ended z c
    exact e ▸ (R.party i).minds.inside.2.2.1 x l
  case reply i au n e root list =>
    exact coupled_acts points response usable marks F F' R _ i rfl rfl rfl
      (acts_reply rules F' (rel_ready R i) (rel_views R i) R.tally.2 _ (fun au n _ => rel_fed R i points F F' au n) ..)
end ExactSeeds.Robust.Join.Proof
