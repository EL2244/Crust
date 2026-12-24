import Block.Active.Free.Proof.Moves
/-! # One move through the screen -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinUnaided.Active.Keyed (Fine any)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin Z.n}
open MoulinBlock.EngineWire.Keyed (good Noted)
open MoulinBlock.Active.Keyed (answer sided)
variable {u : ℕ} {w : Known T σ} {g : State Q T L n}

/-- A program of moves on the parties. -/
def run (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (g : State Q T L n) : Heard T κ σ X (β × State Q T L n) := (Keyed.raised p).serve (reading (board Q T L n)) g
theorem run_bind {γ : Type} (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (f : β → Prog (Moved Q T L n κ σ X) Moved.Ans γ) :
    run (p >>= f) g = run p g >>= fun r => run (f r.1) r.2 := by simp only [run, Keyed.raised, via_bind, serve_seq]
abbrev one (y : Moved Q T L n κ σ X) : Prog (Moved Q T L n κ σ X) Moved.Ans y.Ans := call y
theorem step_eq (i k x) : run (one (κ := κ) (σ := σ) (X := X) (.inl (.step i k x))) g =
    Prog.bind (reading (board Q T L n) (.inl (.step i k x)) g) fun r => .ret (r.1, r.2) := by
  rw [run, Keyed.raised, via_call]
  simp only [up, Prog.via, Prog.bind, Prog.serve]
theorem run_step {i k x} {Rel} {g' : State Q T L n} (h : Twin Rel (answer (.step i k x) g') (answer (.step i k x) g)) :
    Twin Rel (run (one (κ := κ) (σ := σ) (X := X) (.inl (.step i k x))) g') (run (one (.inl (.step i k x))) g) := by
  rw [step_eq, step_eq]
  exact ((h.bind fun _ _ e => .ret e).via _).bind fun _ _ e => .ret e
theorem run_ideal {c x} {Rel} {g' : State Q T L n} (h : Twin Rel (answer (.ideal c x) g') (answer (.ideal c x) g)) :
    Twin Rel (run (one (κ := κ) (σ := σ) (X := X) (.inl (.ideal c x))) g') (run (one (.inl (.ideal c x))) g) := by
  rw [run, run, Keyed.raised, via_call]
  simp only [up, Prog.via, Prog.bind, Prog.serve]
  exact ((h.bind fun _ _ e => .ret e).via _).bind fun _ _ e => .ret e
/-- The number of runs after a move. -/
def runsAfter : (y : Moved Q T L n κ σ X) → y.Ans → ℕ → ℕ
  | .inl (.ideal _ (.inl (.engine (.inl (.start ..))))), r, m => if r = some (some true) then m + 1 else m
  | _, _, m => m
/-- What a move needs before it goes to the screen. -/
def Sound (w : Known T σ) (g : State Q T L n) : Moved Q T L n κ σ X → Prop
  | .inl (.step _ k _) => k < 2 ^ 80
  | .inl (.ideal _ (.inl (.engine (.inl (.start j t))))) => (cited j t).isSome → w.runs.length ∈ joined g.shared.1
  | .inl (.ideal _ (.inl (.engine (.inl (.pass c v _))))) => v.1 = c
  | _ => True
abbrev Screened (u : ℕ) (w : Known T σ) (y : Moved Q T L n κ σ X) (r r' : (y.Ans × Known T σ) × State Q T L n) : Prop :=
  r.1 = r'.1 ∧ r.2 = cut r'.2 ∧ Holds u r'.1.2 r'.2 ∧ r'.1.2.runs.length = runsAfter y r'.1.1 w.runs.length
theorem asked {y : Moved Q T L n κ σ X} {f : y.Ans → Known T σ} {P : y.Ans × State Q T L n → Prop}
    (h : Twin (fun r r' => r.1 = r'.1 ∧ r.2 = cut r'.2 ∧ P r') (run (one y) (cut g)) (run (one y) g))
    (i : ∀ r, P r → Holds u (f r.1) r.2 ∧ (f r.1).runs.length = runsAfter y r.1 w.runs.length) :
    Twin (Screened u w y) (run (.ask y fun r => .ret (r, f r)) (cut g)) (run (.ask y fun r => .ret (r, f r)) g) := by
  rw [Prog.ask_eq, run_bind, run_bind]
  refine h.bind ?_
  rintro ⟨r, g₀⟩ ⟨_, g'⟩ ⟨rfl, e, p⟩
  obtain rfl : g₀ = cut g' := e
  exact .ret ⟨rfl, rfl, i _ p⟩
theorem cited_leads {j} {t : Job Z C R} (b : t.kind matches .batch ..) (h : (Engine.honest t.old).head? = some j) : (cited j t).isSome := by
  obtain ⟨_ | _ | _⟩ := t
  · cases b
  · exact (congrArg Option.isSome (if_pos h)).trans rfl
  · cases b
set_option maxHeartbeats 1000000 in
theorem screen_twin (I : Holds u w g) (y : Moved Q T L n κ σ X) (o : Sound w g y) :
    Twin (Screened u w y) (run (screen party y w) (cut g)) (run (screen party y w) g) := by
  have st (i k x) (h : k < 2 ^ 80) : Twin (Screened (κ := κ) (X := X) u w (.inl (.step i k x))) (run (.ask (.inl (.step i k x)) fun r => .ret (r, w)) (cut g))
      (run (.ask (.inl (.step i k x)) fun r => .ret (r, w)) g) := asked (run_step (step_twin I i k x h)) fun _ p => ⟨p, rfl⟩
  have ot (c x) (h) (e : ∀ r m, runsAfter (κ := κ) (σ := σ) (X := X) (.inl (.ideal c x)) r m = m) : Twin (Screened (κ := κ) (X := X) u w (.inl (.ideal c x)))
      (run (.ask (.inl (.ideal c x)) fun r => .ret (r, w)) (cut g)) (run (.ask (.inl (.ideal c x)) fun r => .ret (r, w)) g) :=
    asked (run_ideal (other_twin I c x h)) fun _ p => ⟨p, (e _ _).symm⟩
  rcases y with (z | ⟨i, k, x | ⟨x, _ | _ | _ | ⟨b, tags, past⟩⟩⟩ | _ |
    ⟨c, (_ | _ | _ | ((_ | ⟨j, t⟩ | ⟨k, ns⟩ | ⟨k, r, held, sum, tags⟩ | ⟨k, v, tags⟩ | _ | _) | _) | _) | _⟩) | y | ⟨s, b, a, c⟩
  · exact .ask fun _ => .ret ⟨rfl, rfl, I, rfl⟩
  iterate 4 exact st _ _ _ o
  · simp only [screen]; split_ifs with h
    exacts [st _ _ _ o, .ret ⟨rfl, rfl, I, rfl⟩]
  · exact .ret ⟨rfl, rfl, I, rfl⟩
  iterate 4 exact ot _ _ trivial fun _ _ => rfl
  · refine asked (run_ideal (engine_twin c _ (EngineWire.Keyed.lines_start I.eng (rules_ok layouts_fit n) j t) rfl)) ?_
    rintro ⟨m, g'⟩ (h | ⟨m, rfl, l, e, p⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [runsAfter]; rw [if_neg (by simp), if_neg (by simp)]; exact ⟨I, rfl⟩
    · cases m
      · simp only [runsAfter]; rw [if_neg (by simp), if_neg (by simp)]; exact ⟨I.next l e p.superset rfl, rfl⟩
      · simp only [runsAfter]; rw [if_pos trivial, if_pos trivial]
        refine ⟨⟨l ▸ I.bad, e, l ▸ I.high, l ▸ I.cap, fun k y a b => p.superset ?_⟩, List.length_append⟩
        rcases lt_or_ge k w.runs.length with q | q
        · exact I.took k y ((List.getElem?_append_left q).symm.trans a) b
        · replace a := (List.getElem?_append_right q).symm.trans a
          rw [List.getElem?_singleton] at a
          split_ifs at a with h; cases a
          obtain rfl : k = w.runs.length := by omega
          exact o b
  · refine asked (run_ideal (engine_twin c _ (EngineWire.Keyed.lines_begin I.eng k ns) rfl)) ?_
    rintro ⟨m, g'⟩ (h | ⟨m, rfl, l, e, p⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only; rw [if_neg (by simp)]; exact ⟨I, rfl⟩
    · cases m <;> dsimp only <;> (first | rw [if_pos (by rfl)] | rw [if_neg nofun]) <;> exact ⟨I.next l e p.superset rfl, rfl⟩
  · simp only [screen]; split_ifs with h
    swap; · exact .ret ⟨rfl, rfl, I, rfl⟩
    refine asked (run_ideal (engine_twin c _ (EngineWire.Keyed.lines_reply I.eng (fun _ _ _ _ _ _ _ => trivial) r held sum tags) rfl)) ?_
    rintro ⟨m, g'⟩ (h | ⟨m, rfl, l, e, p⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only; rw [if_neg (by simp)]; exact ⟨I, rfl⟩
    · cases m <;> dsimp only <;> (first | rw [if_pos (by rfl)] | rw [if_neg nofun]) <;> exact ⟨I.next l e p.superset rfl, rfl⟩
  · simp only [screen]; split_ifs with h
    swap; · exact .ret ⟨rfl, rfl, I, rfl⟩
    refine asked (run_ideal (engine_twin c _ (EngineWire.Keyed.lines_pass I.eng (fun _ _ _ _ _ _ _ => trivial) v tags h.2.1
      fun y e ld b => (show v.1 = k from o) ▸ I.took k y e (cited_leads b ld)) rfl)) ?_
    rintro ⟨m, g'⟩ (h | ⟨m, rfl, l, e, p⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨I.next rfl I.eng subset_rfl rfl, rfl⟩
    · exact ⟨I.next l e p.superset rfl, rfl⟩
  iterate 5 exact ot _ _ trivial fun _ _ => rfl
  · exact .ask fun _ => .ret ⟨rfl, rfl, I, rfl⟩
  · refine .ask fun _ => .ret ⟨rfl, rfl, ?_⟩
    dsimp only
    split_ifs
    exacts [⟨I.next rfl I.eng subset_rfl rfl, rfl⟩, ⟨I, rfl⟩]

end MoulinBlock.Active.Free
