import RobustTools.Proof.BatchAcrossMarkCalls
/-! A step of the middle world is a step on its shadow, and what the shadow keeps. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
open ToIdeal Count
variable {X : G.Profile} {M : G.Program → G.Matching} {y₀ : G.Entry} {o : Ext G → Bool} {O : G.Dg → Prop} {V : Vault G} {Tp : Tape G}
  {m : Mid G} {Γ : Ghost G} {a : Aux G}

theorem start_eq (s : G.Sim) (i : G.H) (x : G.Name) (priv : G.Priv) : plusMid y₀ X M (.start i x priv) (s, a) =
    usr (.start i x priv) >>= fun o => match o, X.parse x with
      | some (rid, n), some y => (fun r => (some (n, y, rid), r.2, a)) <$> plain (Setting.simulator X M (.started i n x rid) s)
      | _, _ => pure (none, s, a) := by
  simp only [plusMid, plusFront]
  rw [via_bind, via_call]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | ⟨rid, n⟩
  · rfl
  rcases X.parse x with _ | y
  · rfl
  · show Prog.via _ (_ <$> _) = _
    rw [via_map, acts_via]

theorem quiet_plusMid (hadv : ∀ c, (∀ i n x, c ≠ .judge i n (some x)) → o (.inl (.inr c)) = false)
    (husr : ∀ c, (∀ k l v y, c ≠ .store k l v y) → o (.inl (.inl c)) = false) (hsides : ∀ k, o (.inr (.sides k)) = false)
    (hhelp : ∀ rid, ¬ a.spoiled rid → (∀ S v z ask, o (.inr (.reveal rid S v z ask)) = false) ∧ ∀ t, o (.inr (.world rid t)) = false)
    (s : G.Sim) (c : Plus G) (hc : ∀ i n, c ≠ .finish i n) : (plusMid y₀ X M c (s, a)).Calls o 0 := by
  have mild (rid) (h : ¬ a.spoiled rid) : Mild o rid :=
    ⟨hadv, (hhelp rid h).1, (hhelp rid h).2, fun _ _ _ => husr _ fun _ _ _ _ h => by cases h⟩
  have u (c : G.User) (h : ∀ k l v y, c ≠ .store k l v y) : o (.inl (.inl c)) = false := husr c h
  cases c with
  | hash z => exact ⟨by rw [hadv _ fun _ _ _ h => by cases h]; rfl, fun _ => trivial⟩
  | fix k =>
    refine Prog.Calls.map (calls_then ?_ fun _ => calls_then (Prog.Calls.call_zero (hsides _) _) fun _ => trivial)
    exact ⟨by rw [show o _ = false from hadv _ fun _ _ _ h => by cases h]; rfl, fun _ => trivial⟩
  | draw i => exact ⟨by rw [u _ fun _ _ _ _ h => by cases h]; rfl, fun _ => trivial⟩
  | result i n => exact ⟨by rw [u _ fun _ _ _ _ h => by cases h]; rfl, fun _ => trivial⟩
  | start i x priv =>
    rw [start_eq]
    refine calls_then (Prog.Calls.call_zero (u _ fun _ _ _ _ h => by cases h) _) fun r => ?_
    rcases r with _ | ⟨rid, n⟩
    · trivial
    rcases e : X.parse x with _ | y
    · trivial
    simp only [Setting.simulator, e]
    exact fun _ => trivial
  | enter i n =>
    simp only [plusMid]
    split
    · next c hc =>
      split
      · next h => exact ((mild _ h.1).join hc rfl _ _).map
      · trivial
    · trivial
  | hear i n e =>
    simp only [plusMid]
    split
    · split
      · next h => exact calls_then (Prog.Calls.call_zero ((mild _ h).give ..) _) fun _ => ((mild _ h).takes _ _ _ rfl _).map
      · trivial
    · trivial
  | finish i n => exact absurd rfl (hc i n)
  | spoil P rid =>
    simp only [plusMid]
    split
    · split
      · next h => exact (Mild.spoils (mild _ h.1) ..).map
      · trivial
    · trivial
  | _ => trivial

theorem finish_eq (s : G.Sim) (i : G.H) (n : ℕ) : plusMid y₀ X M (.finish i n) (s, a) = match s.runs i n with
    | .live c => if ¬ a.spoiled c.view.rid ∧ a.good c.view then
        (fun r => (r.1, r.2, a)) <$> plain (Setting.simulator X M (.verdict i n (sums s i c)) s) else pure ((), s, a)
    | _ => pure ((), s, a) := by
  simp only [plusMid, plusFront]
  cases s.runs i n <;> try rfl
  dsimp only
  split
  · rw [via_map, ← acts_via]; rfl
  · rfl

theorem Slides.map {α β : Type} {p : Plays G α} (h : Slides X M O p V Tp) (f : α → β) : Slides X M O (f <$> p) V Tp := by
  unfold Slides at *
  rw [lawWith_map, lawWith_map, h, PMF.map_comp, PMF.map_comp]; rfl

theorem slides_call {β : Type} {c : G.Adv} {k : Adv.Ans G c → Plays G β} (hO : ∀ rid, O rid → (V.F.records rid).isSome)
    (hc : ¬ Judges O V.F c) (hk : ∀ b, (k b).Calls (touch O) 0) : Slides X M O (adv c >>= k) V Tp := by
  unfold Slides
  rw [lawWith_seq, lawWith_seq, SeedEngine.Proof.Game.law_adv, SeedEngine.Proof.Game.law_adv, inner_mark hO (.inl (.inr c)) hc, PMF.bind_map, PMF.map_bind]
  exact bind_congr_support _ fun r hr => slides_of_calls (hk r.1) (filed_stays (inner_stays _ _ r hr) hO)

theorem slides (hs : Inv X M m Γ none) (hk : Kept X m a) (c : Plus G) : Slides X M a.spoiled (plusMid y₀ X M c (m.1, a)) m.2.1 m.2.2 := by
  by_cases hc : ∀ i n, c ≠ .finish i n
  · refine slides_of_calls (quiet_plusMid (fun c h => ?_) (fun _ _ => rfl) (fun _ => rfl) (fun rid h => ?_) _ c hc) hk.filed
    · cases c with
      | judge i n o => cases o; exacts [rfl, absurd rfl (h _ _ _)]
      | _ => rfl
    · exact ⟨fun _ _ _ _ => decide_eq_false h, fun _ => decide_eq_false h⟩
  · push Not at hc
    obtain ⟨i, n, rfl⟩ := hc
    rw [finish_eq]
    split
    · next c hc =>
      split
      · next h =>
        refine Slides.map ?_ _
        obtain ⟨k, B, T, hh, hB, hT, hc', -⟩ := Reply.live hs hc
        obtain rfl : c = copy k.L := by rw [hc] at hc'; cases hc'; rfl
        have st := (hs.runAt hh hB hT).state
        rw [hc] at st
        simp only [Setting.simulator, hc, show m.1.tracks (copy k.L).view.rid = some T from hT]
        rw [plain_bind, plain_call]
        unfold Slides
        rw [seq_points, seq_points]
        show Slides X M a.spoiled (plain (if _ then _ else _)) m.2.1 m.2.2
        split
        · rw [plain_bind, plain_call]
          refine slides_call hk.filed ?_ fun _ => trivial
          rintro ⟨rid, r, e, b⟩
          rw [st.2.2] at e
          cases e
          exact h.1 b
        · rw [plain_map]
          refine Slides.map (slides_of_calls ?_ hk.filed) _
          exact ⟨le_rfl, fun _ => trivial⟩
      · exact slides_of_calls trivial hk.filed
    · exact slides_of_calls trivial hk.filed

/-- What a step keeps of the simulator's state and the further state. -/
def Holds (s : G.Sim) (a : Aux G) (r : G.Sim × Aux G) : Prop :=
  (∀ g j, (s.told g j).isSome → (r.1.told g j).isSome) ∧ r.2.spoiled = a.spoiled

theorem told_sends (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    Common.Leaves (fun r => ∀ g l, (s.told g l).isSome → (r.2.told g l).isSome) (sends₀ X N s j n L T) := by
  unfold sends₀
  split
  · exact Ends.seq _ fun _ => Ends.pure fun _ _ h => h
  · refine Ends.via ?_ _
    unfold sends
    dsimp only
    split
    · split
      · exact Ends.seq _ fun _ => Ends.pure fun _ _ h => h
      · exact Ends.pure fun _ _ h => h
    · refine Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun b => Ends.pure fun g l h => ?_
      dsimp only
      split
      · by_cases e : g = L.view.now
        · subst e
          rw [update_self]
          by_cases e : l = j
          · subst e; rw [update_self]; rfl
          · rwa [update_of_ne e]
        · rwa [update_of_ne e]
      · exact h

theorem holds_plusMid (s : G.Sim) (c : Plus G) (hc : ∀ P rid, c ≠ .spoil P rid) :
    Common.Leaves (fun r => Holds s a r.2 ∧ ((∀ i P v, c ≠ .probe i P v) → r.2.2 = a)) (plusMid y₀ X M c (s, a)) := by
  have same : Holds s a (s, a) := ⟨fun _ _ h => h, rfl⟩
  have lift {β γ : Type} {p : Plays G (β × G.Sim)} (f : β × G.Sim → γ) {b : Prop}
      (h : Common.Leaves (fun r => ∀ g l, (s.told g l).isSome → (r.2.told g l).isSome) p) :
      Common.Leaves (fun r : γ × G.Sim × Aux G => Holds s a r.2 ∧ (b → r.2.2 = a)) ((fun r => (f r, r.2, a)) <$> p) :=
    Ends.map' h fun _ h => ⟨⟨h, rfl⟩, fun _ => rfl⟩
  have stop {β : Type} (b : β) (i n) : Common.Leaves (fun r : β × G.Sim => ∀ g l, (s.told g l).isSome → (r.2.told g l).isSome)
      ((b, ·) <$> fails s i n) := Ends.map' (P := fun r : G.Sim => r.told = s.told) (Ends.map _ fun _ => rfl) fun _ h _ _ k => h ▸ k
  cases c with
  | hash z => exact fun _ => ⟨same, fun _ => rfl⟩
  | fix k => exact lift _ fun _ _ _ _ h => h
  | draw i => exact fun _ => ⟨same, fun _ => rfl⟩
  | result i n => exact fun _ => ⟨same, fun _ => rfl⟩
  | start i x priv =>
    rw [start_eq]
    refine Ends.seq _ fun r => ?_
    rcases r with _ | ⟨rid, n⟩
    · exact ⟨same, fun _ => rfl⟩
    rcases e : X.parse x with _ | y
    · exact ⟨same, fun _ => rfl⟩
    simp only [Setting.simulator, e]
    exact fun _ => ⟨same, fun _ => rfl⟩
  | enter i n =>
    simp only [plusMid]
    split
    · next c hc =>
      split
      · refine lift _ (Ends.seq _ fun _ => ?_)
        simp only [simulator₀, hc]
        split
        · split
          · exact Ends.seq _ fun _ => told_sends ..
          · rw [← plain_map]; exact Ends.via (stop _ _ _) _
        · exact fun _ _ h => h
      · exact ⟨same, fun _ => rfl⟩
    · exact ⟨same, fun _ => rfl⟩
  | hear i n e =>
    simp only [plusMid]
    split
    · split
      · refine Ends.seq _ fun _ => lift _ ?_
        unfold takes₀
        dsimp only
        split
        · split
          · refine Ends.seq _ fun b => ?_
            rcases b with _ | v
            · exact fun _ _ h => h
            · dsimp only
              split <;> exact Ends.seq _ fun _ => told_sends ..
          · exact fun _ _ h => h
        · exact fun _ _ h => h
      · exact ⟨same, fun _ => rfl⟩
    · exact ⟨same, fun _ => rfl⟩
  | finish i n =>
    rw [finish_eq]
    split
    · next c hc =>
      split
      · refine lift _ (Ends.via ?_ _)
        simp only [Setting.simulator, hc]
        split
        · refine Ends.seq _ fun _ => ?_
          split
          · exact Ends.seq _ fun _ => Ends.pure fun _ _ h => h
          · exact stop _ _ _
        · exact fun _ _ h => h
      · exact ⟨same, fun _ => rfl⟩
    · exact ⟨same, fun _ => rfl⟩
  | probe i P v => exact ⟨same, fun h => absurd rfl (h i P v)⟩
  | spoil P rid => exact absurd rfl (hc P rid)
  | _ => exact ⟨same, fun _ => rfl⟩

theorem shadow_open {c : Plus G} (hc : ∀ P rid, c ≠ .spoil P rid) : shadow y₀ X M c m a =
    (lawWith (inner X M true) (plusMid y₀ X M c (m.1, a)) m.2).map fun r => ((r.1.1, r.1.2.2), r.1.2.1, r.2) := by
  cases c with
  | spoil P rid => exact absurd rfl (hc P rid)
  | _ => rfl

end RobustTools.Proof.Batch
