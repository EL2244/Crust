import Nunatak.Engine.Proof.Honest.Shape
/-! # Erasing the values of a run, and runs that agree after the erasure -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Inputs
open scoped ENNReal
variable {F : Field₂} {M : EtaMac}

/-- The law of a program of the engine's oracles from a table, with the oracles drawn as they are read. -/
abbrev lr {α : Type} (p : Ask F M α) (T : Tab (Call.Reply F M)) : PMF (α × Tab (Call.Reply F M)) := lawWith (ro (ν F M)) p T

variable (F M) in
/-- A way to erase values of a run: of its bodies (keeping their shapes), its part, its digests and its roundings. -/
structure Eraser where
  body : Body F → Body F
  part : Part F M → Part F M
  gs : (Fin 6 → B64) → Fin 6 → B64
  g : Vec 5 (ZMod 8) → Vec 5 (ZMod 8)
  shape : ∀ b, (body b).shape = b.shape
  g0 : g 0 = 0
namespace Eraser
/-- The eraser that keeps every value. -/
def keepAll : Eraser F M := ⟨id, id, id, id, fun _ => rfl, rfl⟩
variable (e : Eraser F M)
/-- The state of an exchange with its values erased. -/
def st (st : RunState F M) : RunState F M := ⟨st.part.map e.part, st.mine.map e.body, st.theirs.map e.body, st.failed⟩
/-- An answer of a run with the values of its body erased. -/
def out (o : Option (Option (Body F) × Bool)) : Option (Option (Body F) × Bool) := o.map fun x => (x.1.map e.body, x.2)
theorem keepAll_st (st : RunState F M) : (keepAll : Eraser F M).st st = st := by simp [Eraser.st, keepAll]
theorem keepAll_out (o : Option (Option (Body F) × Bool)) : (keepAll : Eraser F M).out o = o := by
  rcases o with _ | ⟨x, y⟩ <;> simp [out, keepAll]

theorem first_some (b : Body F) : (e.body b).first.isSome = b.first.isSome := by
  simpa [Body.shape] using congrArg (·.first.isSome) (e.shape b)
theorem halves_len (b : Body F) : (e.body b).halves.length = b.halves.length := by
  simpa [Body.shape] using congrArg (·.halves.length) (e.shape b)
theorem coin_some (b : Body F) : (e.body b).coin.isSome = b.coin.isSome := by
  simpa [Body.shape] using congrArg (·.coin.isSome) (e.shape b)
theorem level_some (b : Body F) : (e.body b).level.isSome = b.level.isSome := by
  simpa [Body.shape] using congrArg (·.level.isSome) (e.shape b)
theorem fin_some (b : Body F) : (e.body b).fin.isSome = b.fin.isSome := by
  simpa [Body.shape] using congrArg (·.fin.isSome) (e.shape b)
theorem len_flat (l : List (Body F)) : ((l.map e.body).flatMap (·.halves)).length = (l.flatMap (·.halves)).length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, halves_len]
theorem len_filter {β : Type} (f : Body F → Option β) (hf : ∀ b, (f (e.body b)).isSome = (f b).isSome) (l : List (Body F)) :
    ((l.map e.body).filterMap f).length = (l.filterMap f).length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have := hf b
    simp only [List.map_cons, List.filterMap_cons]
    cases h : f (e.body b) <;> cases h' : f b <;> simp_all
theorem fins_nil (l : List (Body F)) : (l.map e.body).filterMap (·.fin) = [] ↔ l.filterMap (·.fin) = [] := by
  rw [← List.length_eq_zero_iff, len_filter e _ e.fin_some, List.length_eq_zero_iff]
variable (s : RunState F M)
theorem halvesOf_len (m : Bool) : (halvesOf (e.st s) m).length = (halvesOf s m).length := by
  cases m <;> exact e.len_flat _
theorem coinsOut_st : coinsOut (e.st s) = coinsOut s := e.len_filter _ e.coin_some _
theorem levelsOut_st : levelsOut (e.st s) = levelsOut s := e.len_filter _ e.level_some _
theorem coinsIn_len : (coinsIn (e.st s)).length = (coinsIn s).length := e.len_filter _ e.coin_some _
theorem levelsIn_len : (levelsIn (e.st s)).length = (levelsIn s).length := e.len_filter _ e.level_some _
theorem mine_nil : (e.st s).mine = [] ↔ s.mine = [] := List.map_eq_nil_iff
theorem theirs_nil : (e.st s).theirs = [] ↔ s.theirs = [] := List.map_eq_nil_iff
theorem mine_fins : (e.st s).mine.filterMap (·.fin) = [] ↔ s.mine.filterMap (·.fin) = [] := e.fins_nil _
theorem theirs_fins : (e.st s).theirs.filterMap (·.fin) = [] ↔ s.theirs.filterMap (·.fin) = [] := e.fins_nil _
theorem delivered_st : (e.st s).delivered ↔ s.delivered := by
  simp only [RunState.delivered, ne_eq, mine_fins, theirs_fins]
theorem nextOpenings_st (n : ℕ) : nextOpenings n (e.st s) = nextOpenings n s := by
  simp only [nextOpenings, halvesOf_len]
theorem sendsCoin_st (n : ℕ) : sendsCoin n (e.st s) ↔ sendsCoin n s := by
  simp only [sendsCoin, halvesOf_len, nextOpenings_st, coinsOut_st, levelsIn_len]
theorem sendsLevel_st : sendsLevel (e.st s) ↔ sendsLevel s := by simp only [sendsLevel, levelsOut_st, coinsIn_len]
theorem sendsEnd_st : sendsEnd (e.st s) ↔ sendsEnd s := by
  have : ((e.st s).mine.filterMap (·.fin)).length = (s.mine.filterMap (·.fin)).length := e.len_filter _ e.fin_some _
  simp only [sendsEnd, this, levelsIn_len, ne_eq, theirs_nil, levelsOut_st, sendsLevel_st]
theorem nextShape_st (n : ℕ) : nextShape n (e.st s) = nextShape n s := by
  simp only [nextShape, mine_nil, nextOpenings_st, sendsCoin_st, sendsLevel_st, sendsEnd_st]
theorem shapeOk_st (n : ℕ) (b : Body F) : shapeOk n (e.st s) (e.body b) ↔ shapeOk n s b := by
  have : (e.body b).halves = [] ↔ b.halves = [] := by rw [← List.length_eq_zero_iff, halves_len, List.length_eq_zero_iff]
  simp only [shapeOk, first_some, halves_len, coin_some, level_some, fin_some, ne_eq, this, theirs_nil, halvesOf_len,
    coinsIn_len, levelsOut_st, levelsIn_len, coinsOut_st, theirs_fins]
theorem empty_iff (b : Body F) : e.body b = ⟨none, [], none, none, none⟩ ↔ b = ⟨none, [], none, none, none⟩ := by
  have key : ∀ b : Body F, b = ⟨none, [], none, none, none⟩ ↔ b.shape = ⟨none, [], none, none, none⟩ := fun b => by
    obtain ⟨a, b, c, d, f⟩ := b; simp [Body.shape]
  rw [key, e.shape, ← key]
end Eraser

/-- Two programs of the engine's oracles give one law, the first through `f` and with the points of `bad` dropped. -/
def Agree {α β : Type} (bad : Call F M → Prop) (f : α → β) (p : Ask F M α) (p' : Ask F M β) (T : Tab (Call.Reply F M)) : Prop :=
  ∀ G : β × Tab (Call.Reply F M) → ℝ≥0∞, mean (lr p T) (fun r => G (f r.1, dropAt bad r.2)) = mean (lr p' (dropAt bad T)) G
variable {α β γ δ : Type} {bad : Call F M → Prop} {T : Tab (Call.Reply F M)}
theorem Agree.of_avoids {p : Ask F M α} (hp : Avoids bad p) : Agree bad id p p T := fun G => mean_avoids _ hp T G
theorem Agree.pure {f : α → β} {a : α} {b : β} (h : f a = b) : Agree bad f (pure a) (pure b) T := fun G => by
  simp only [lr, mean_lawWith_pure, h]
theorem Agree.bind {f : α → β} {g : γ → δ} {p : Ask F M α} {p' : Ask F M β} {k : α → Ask F M γ} {k' : β → Ask F M δ}
    (hp : Agree bad f p p' T) (hk : ∀ r ∈ (lr p T).support, Agree bad g (k r.1) (k' (f r.1)) r.2) :
    Agree bad g (p >>= k) (p' >>= k') T := fun G => by
  simp only [lr, mean_lawWith_seq]
  rw [← hp]
  exact mean_congr _ fun r hr => hk r hr G
theorem Agree.bind_left {g : γ → δ} {p : Ask F M α} {k : α → Ask F M γ} {p' : Ask F M δ}
    (hk : ∀ r ∈ (lr p T).support, dropAt bad r.2 = dropAt bad T ∧ Agree bad g (k r.1) p' r.2) :
    Agree bad g (p >>= k) p' T := fun G => by
  simp only [lr, mean_lawWith_seq]
  exact mean_eq_const _ fun r hr => by rw [← (hk r hr).1]; exact (hk r hr).2 G
theorem Agree.replay_left {g : γ → δ} {p : Ask F M α} {k : α → Ask F M γ} {p' : Ask F M δ} {a : α}
    (h : replay T p = some a) (hk : Agree bad g (k a) p' T) : Agree bad g (p >>= k) p' T :=
  Agree.bind_left fun r hr => by rw [mem_replay _ h hr]; exact ⟨rfl, hk⟩

/-- A run's sending agrees with another's after the erasure if their next bodies do. -/
theorem send_agree (e : Eraser F M) {π π' : Play F M} {I I' : Inputs F M} {P P' : Part F M} {st : RunState F M}
    (h : Agree bad e.body (π.next I P st) (π'.next I' P' (e.st st)) T) :
    Agree bad (fun x => (e.body x.1, e.st x.2)) (π.send I P st) (π'.send I' P' (e.st st)) T :=
  h.bind fun r _ => Agree.pure (by simp [Eraser.st])
/-- A run's taking of a body agrees with another's after the erasure if their verdicts and their next bodies do. -/
theorem take_agree (e : Eraser F M) {π π' : Play F M} {I I' J J' : Inputs F M} {P P' Q Q' : Part F M} {st : RunState F M}
    {b : Body F} (hacc : Agree bad id (π.accepts I J P Q st b) (π'.accepts I' J' P' Q' (e.st st) (e.body b)) T)
    (hnext : ∀ r ∈ (lr (π.accepts I J P Q st b) T).support, r.1 →
      Agree bad e.body (π.next I P { st with theirs := st.theirs ++ [b] })
        (π'.next I' P' (e.st { st with theirs := st.theirs ++ [b] })) r.2) :
    Agree bad (fun x => (e.out x.1, e.st x.2)) (π.take I J P Q st b) (π'.take I' J' P' Q' (e.st st) (e.body b)) T := by
  unfold Play.take
  refine hacc.bind fun r hr => ?_
  have hs : ({ e.st st with theirs := (e.st st).theirs ++ [e.body b] } : RunState F M) =
      e.st { st with theirs := st.theirs ++ [b] } := by simp [Eraser.st]
  by_cases ha : r.1
  · simp only [id, if_pos ha, hs]
    by_cases hf : st.mine.filterMap (·.fin) = []
    · have hf' : (e.st st).mine.filterMap (·.fin) = [] := (e.mine_fins st).2 hf
      rw [if_neg (by simpa using hf), if_neg (by simpa using hf')]
      refine (send_agree e (hnext r hr ha)).bind fun r' _ => ?_
      obtain ⟨⟨o, s'⟩, T'⟩ := r'
      simp only [e.empty_iff, e.delivered_st]
      split
      · exact Agree.pure (by simp [Eraser.st, Eraser.out])
      · exact Agree.pure rfl
    · have hf' : ¬ (e.st st).mine.filterMap (·.fin) = [] := mt (e.mine_fins st).1 hf
      rw [if_pos (by simpa using hf), if_pos (by simpa using hf')]
      exact Agree.pure (by simp only [Eraser.out, e.delivered_st]; rfl)
  · simp only [id, if_neg ha]
    exact Agree.pure rfl
end Nunatak.Engine.Honest
