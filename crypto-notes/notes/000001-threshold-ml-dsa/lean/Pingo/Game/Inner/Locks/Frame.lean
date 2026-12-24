import Pingo.Game.Inner.Locks.Defs

/-! # Pingo: what each call of stage 9 keeps of the state -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The fields that a call does not write are kept. -/
structure Frame (x : Inner Γ) (s s' : St Γ) : Prop where
  tapes : s'.tapes = s.tapes
  hid : s'.hid = s.hid
  vals : (∀ c k j, x ≠ .prove c k j) → s'.vals = s.vals
  vecs : (∀ c j w, x ≠ .weights c j w) → (∀ c j z, x ≠ .coin c j z) → s'.vecs = s.vecs
  lock : (∀ v j, x ≠ .respond v j) → s'.lock = s.lock
  key : (∀ v j p, x ≠ .part v j p) → s'.key = s.key
  locks : (∀ v j p, x ≠ .part v j p) → s'.locks = s.locks
theorem Frame.at {x : Inner Γ} {s s' : St Γ} (h : Frame x s s') (C : Finset (Party Γ)) : s'.at C = s.at C := by
  funext L; simp only [St.at, h.tapes, h.hid]
theorem Frame.same {x : Inner Γ} {s s' : St Γ} (a : s'.tapes = s.tapes) (b : s'.hid = s.hid) (c : s'.vals = s.vals)
    (d : s'.vecs = s.vecs) (e : s'.lock = s.lock) (f : s'.key = s.key) (g : s'.locks = s.locks) : Frame x s s' :=
  ⟨a, b, fun _ => c, fun _ _ => d, fun _ => e, fun _ => f, fun _ => g⟩

variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ)
theorem frame_commit (x : Inner Γ) (s : St Γ) (L pid b k j w) : ∀ s' ∈ (s.commit key part 9 L pid b k j w).support, Frame x s s' := by
  simp only [St.commit, Nat.reduceLT, if_false]
  rcases s.late pid b k j with _ | a <;> intro s' h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact .same rfl rfl rfl rfl rfl rfl rfl
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact .same rfl rfl rfl rfl rfl rfl rfl

theorem frame (x : Inner Γ) (s : St Γ) : Ends (fun r => Frame x s r.2) (stage C key part 9 l x s) := by
  have same : Frame x s s := .same rfl rfl rfl rfl rfl rfl rfl
  cases x <;> simp only [stage, base, truth, opens, scores, proves, parts, Nat.reduceLT, if_true, if_false, pure_bind]
  case cells =>
    refine Ends.bind (P := Frame _ s) (.elim (fun _ => same) fun _ _ => .sample (frame_commit key part _ s _ _ _ _ _ _))
      fun _ h => .map_all _ fun _ => h
  case leaf => exact .map_all _ fun _ => .same rfl rfl rfl rfl rfl rfl rfl
  case opens ct j last =>
    refine .elim (fun _ => same) fun _ _ => .seq _ fun _ => ?_
    cases last <;> exact .same rfl rfl rfl rfl rfl rfl rfl
  case score => exact .elim (fun _ => same) fun _ _ => .seq _ fun _ => .same rfl rfl rfl rfl rfl rfl rfl
  case prove =>
    refine .elim (fun _ => same) fun _ _ => .seq _ fun _ => .seq _ fun _ => .pure ?_
    split_ifs
    · exact .same rfl rfl rfl rfl rfl rfl rfl
    · generalize Squares.Secrets.entries _ _ _ = e
      rcases e with _ | v
      · exact same
      · dsimp only [Option.elim]
        split_ifs
        · exact ⟨rfl, rfl, fun h => (h _ _ _ rfl).elim, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        · exact same
  case weights =>
    refine .map (.pure ?_)
    generalize Option.bind _ _ = e
    rcases e with _ | v
    · exact same
    · exact ⟨rfl, rfl, fun _ => rfl, fun h => (h _ _ _ rfl).elim, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  case coin =>
    refine .map (.pure ?_)
    generalize Option.bind _ _ = e
    rcases e with _ | v
    · exact same
    · exact ⟨rfl, rfl, fun _ => rfl, fun _ h => (h _ _ _ rfl).elim, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  case respond =>
    refine .elim (fun _ => same) fun _ _ => .ite (fun _ => .seq _ fun _ => .pure ?_) fun _ => .pure ?_ <;>
      exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun h => (h _ _ rfl).elim, fun _ => rfl, fun _ => rfl⟩
  case part =>
    refine .elim (fun _ => same) fun _ _ => .ite (fun _ => .ite (fun _ => .pure ?_) fun _ => .seq _ fun _ => .pure ?_)
      fun _ => .map_all _ fun _ => same
    all_goals exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun h => (h _ _ _ rfl).elim, fun h => (h _ _ _ rfl).elim⟩
  all_goals first | exact same | exact .map_all _ fun _ => same | exact .map (.map_all _ fun _ => same) | exact .map (.pure same)
end Pingo.Game.Locks
