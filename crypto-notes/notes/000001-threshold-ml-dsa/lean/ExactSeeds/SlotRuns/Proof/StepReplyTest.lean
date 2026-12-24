import ExactSeeds.SlotRuns.Proof.StepReplySound
/-! The two tests of Verdict agree. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

theorem Inv.test (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (run : (m.runs i)[n]? = some (some (true, u)))
    (q : u.check X.t ≠ none) (y : X.G.Ver) :
    boxIdeal X.C (.test u.g i (X.frame u) (X.own μ m st u i) y) L = .pure (Passes m x i u y, L) := by
  obtain ⟨-, l, -, s, -⟩ := I.order.runs i n u run (by simp)
  have t : Tied μ (pub ((m, st), L, T) ((m, x), (st', W), T)) st L x W := I.tied
  have v : st.values = st'.values := (congrArg Protocol.State.values t.same :)
  have o : X.own μ m st u i = X.own μ m st' u i := by simp only [own, points, v]
  obtain ⟨⟨k, a⟩, q'⟩ := Option.ne_none_iff_exists'.1 q
  have fair : ¬ L.Fouls X.C (.test u.g i (X.frame u) (X.own μ m st' u i) y) := by
    rintro (f | f)
    · have s' : x.sent u.g i ≠ none := s
      rw [← t.sent] at s'
      rcases z : L.sent u.g i with _ | ⟨f', d, w⟩
      · simp [z] at s'
      · obtain ⟨rfl, rfl⟩ : f' = X.frame u ∧ d = X.own μ m st' u i := t.data u i _ l z
        exact f ⟨w, z⟩
    · exact f ((Leads.grown l).check_lt q').2
  have log : ({ L with foul := L.foul ∨ L.Fouls X.C (.test u.g i (X.frame u) (X.own μ m st' u i) y) } : BoxLog X.G) = L := by
    rw [show (L.foul ∨ L.Fouls X.C (.test u.g i (X.frame u) (X.own μ m st' u i) y)) = L.foul from propext (or_iff_left fair)]
  have others : Others X.C u.req.O i (L.sent u.g) ↔ Others X.C u.req.O i (x.sent u.g) :=
    forall₂_congr fun l _ => by rw [← t.sent]; simp
  rw [o, boxIdeal, log]
  refine congrArg (fun z => PMF.pure (z, L)) (propext ((and_congr_left' others).trans (and_congr_right fun h =>
    forall₂_congr fun c w => ?_)))
  obtain ⟨c₁, c₂⟩ := t.cancels I.order (fun _ _ => Iff.rfl) l s h w
  refine (and_congr_left' c₁).trans (and_congr_right fun z => ?_)
  rw [add_assoc, add_sub_assoc]
  exact (congrArg (fun b => y c + b = 0) (c₂ z i)).to_iff
theorem Inv.whole (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (run : (m.runs i)[n]? = some (some (true, u)))
    {y : X.G.Ver} (h : Passes m x i u y) : (pub ((m, st), L, T) ((m, x), (st', W), T)).Whole u := by
  obtain ⟨-, l, -, s, -⟩ := I.order.runs i n u run (by simp)
  refine ⟨l, (I.order.fit l s).1.1, fun j hj => ?_⟩
  by_cases e : j = i
  exacts [e ▸ s, h.1 j (mem_erase.2 ⟨e, hj⟩)]
end ExactSeeds.SlotRuns.Proof.Setup
