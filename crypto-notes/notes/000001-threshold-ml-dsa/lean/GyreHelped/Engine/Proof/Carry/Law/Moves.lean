import GyreHelped.Engine.Proof.Carry.Law.Low
import GyreHelped.Engine.Proof.Extend
/-! # One move of the simulator, in the middle game and against the bare layer

The simulator's answer to one move, with its calls answered in the middle game and against the bare layer, is coupled
(`move_cpl`). The game's host inside the simulator reads pads and `G` only under names that were taken in a run that is not the
planted one (`answer_only`), so its reads are the simulator's own; the rounds of the planted run, the keys and the hand-offs go to
the bare layer; and the adversary's calls of `G` are answered from the simulator's table or by the bare layer. -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Classical Function Common

variable {p : Setup} {L : Layer.LockField}

theorem taken_of_took {s : State p L} {a : Name p} {j : Fin p.N} (h : s.took a j ≠ none) : Taken s a.1 := by
  obtain ⟨y, hy⟩ : ∃ y, s.takes.find? (fun y => y.1 = j ∧ y.2.1 = a.1) = some y := by
    cases e : s.takes.find? (fun y => y.1 = j ∧ y.2.1 = a.1) with
    | none => exact (h (by simp only [State.took, e, Option.map_none])).elim
    | some y => exact ⟨y, rfl⟩
  have h1 := List.find?_some hy
  simp only [decide_eq_true_eq] at h1
  exact ⟨y, List.mem_of_find?_eq_some hy, h1.2⟩

/-- The moves that the simulator passes to the game's host: all but the calls of `G` and the rounds of the planted run. -/
def HostOk (g : ℕ) (s : State p L) : Move p L → Prop
  | .oracle _ => False
  | .round1 a .. => s.born[g]? ≠ some a.1.rid.run
  | .round2 a .. => s.born[g]? ≠ some a.1.rid.run
  | .round3 a .. => s.born[g]? ≠ some a.1.rid.run
  | _ => True

section Only
variable {Q : Type} {R : Q → Type} {Pc : Q ⊕ Oracle p L → Prop}
theorem shareOf_only (h : ∀ lab g a j, Pc (.inr (.stream lab g a j))) (a : Name p) (j : Fin p.N)
    (named : ℕ → Fin p.M → Layer.Share L p.N) : Only Pc (shareOf (Q := Q) (R := R) a j named) := by
  unfold shareOf
  refine Only.bind (Only.each fun b => ?_) fun _ => Only.pure _
  split
  · split
    · exact Only.pure _
    · exact Only.call (h ..)
  · exact Only.pure _
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L)
/-- The game's host reads pads and `G` only under the name of the round's attempt, once its label was taken. -/
theorem answer_only {g : ℕ} {s : State p L} {mv : Move p L} (hm : HostOk g s mv) :
    Only (OwnOk g s) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  have hst : ∀ lab g' a j, OwnOk (Q := Q) g s (.inr (.stream lab g' a j)) := fun _ _ _ _ _ h => by cases h
  have hco : ∀ x, OwnOk (Q := Q) g s (.inr (.coin x)) := fun _ _ h => by cases h
  have round : ∀ (a : Name p) (j : Fin p.N), s.born[g]? ≠ some a.1.rid.run → s.took a j = none ∨
      ∀ o, nameOf o = some a → Only (OwnOk g s) (ask o : Act p L Q R o.Reply) := fun a j hb => by
    by_cases h : s.took a j = none
    · exact .inl h
    · refine .inr fun o ho => Only.call fun a' ha' => ?_
      obtain rfl : a = a' := Option.some.inj (ho.symm.trans ha')
      exact ⟨taken_of_took h, hb⟩
  cases mv with
  | oracle => exact hm.elim
  | round1 a j msg =>
    rcases round a j hm with h | h
    · simp only [answerWith, h]; exact Only.pure _
    · simp only [answerWith]
      repeat' (first
        | exact Only.pure _
        | exact h _ rfl
        | exact shareOf_only hst _ _ _
        | refine Only.bind ?_ fun _ => ?_
        | split)
  | round2 a j e =>
    rcases round a j hm with h | h
    · simp only [answerWith, h]; exact Only.pure _
    · simp only [answerWith, digest_pure, pure_bind]
      repeat' (first
        | exact Only.pure _
        | exact h _ rfl
        | exact shareOf_only hst _ _ _
        | refine Only.bind ?_ fun _ => ?_
        | split)
  | round3 a j psi psi' =>
    rcases round a j hm with h | h
    · simp only [answerWith, h]; exact Only.pure _
    · simp only [answerWith, digest_pure, pure_bind]
      repeat' (first
        | exact Only.pure _
        | exact h _ rfl
        | exact Only.sample _
        | exact shareOf_only hst _ _ _
        | refine Only.bind ?_ fun _ => ?_
        | split)
  | _ =>
    simp only [answerWith, procStep, stepPlan]
    all_goals
      repeat' (first
        | exact Only.pure _
        | exact Only.call (hst _ _ _ _)
        | exact Only.call (hco _)
        | refine Only.map ?_
        | refine Only.bind ?_ fun _ => ?_
        | refine Only.mapM _ fun _ => ?_
        | refine Only.each fun _ => ?_
        | split)
end Only

variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {A : Mat} {sk : Pair} {pk : PK}
  {K₀ : Fin p.N → Fin L.ℓ → L.F} {n : ℕ} {hs : Fin n → Bare.Draw} {g : ℕ} {s : State p L} {cm cb : GCache p L}
  {key : (Rho × Mat) × Vec 6 Fq} {ω : Table p L} {kd : Bool} {ak : ℕ} {m b : BSt p L × OTab p L}

/-- After a move from the game's state `s`: the same simulator's state but for the tables of `G`, whose runs that count and takes
extend those of `s`, and `Rel` at `s`. -/
structure After (g : ℕ) (s : State p L) (z : SimState p L) (m : BSt p L × OTab p L) (z' : SimState p L)
    (b : BSt p L × OTab p L) : Prop where
  state : z.s = z'.s
  keyed : z.keyed = z'.keyed
  asked : z.asked = z'.asked
  born : s.born <+: z'.s.born
  takes : s.takes <+: z'.s.takes
  rel : Rel g s z.gcache m z'.gcache b

/-- A move that the simulator passes to the game's host. -/
theorem host_cpl {mv : Move p L} (hm : HostOk g s mv) (R : Rel g s cm m cb b) :
    Cpl (fun r r' => r.1.1 = r'.1.1 ∧ After g s r.1.2 r.2 r'.1.2 r'.2 ∧ r'.1.2.keyed = kd ∧ r'.1.2.asked = ak)
      (lawWith (lowM H expandA A sk pk K₀ hs) (simHost H expandA sl g key ω mv ⟨s, kd, ak, cm⟩) m)
      (lawWith (lowB H expandA A sk pk K₀ hs) (simHost H expandA sl g key ω mv ⟨s, kd, ak, cb⟩) b) := by
  simp only [simHost, lawWith_map, lawWith_serve, PMF.map_comp]
  refine Cpl.map ((((answer_only H expandA sl (planting g key ω) ω hm).cpl
    (Inv := fun u u' => Rel g s u.1 u.2 u'.1 u'.2) (fun x u u' hx hu => cache_cpl x u u' hx hu) (s := (cm, m)) (t := (cb, b))
    R).and_right (lawWith_leaves (answer_extends H expandA sl (planting g key ω) ω mv s) _)).mono ?_)
  rintro ⟨y, u⟩ ⟨y', u'⟩ ⟨⟨e, R'⟩, hx⟩
  cases e
  exact ⟨rfl, ⟨rfl, rfl, rfl, hx.born, hx.takes, R'⟩, rfl, rfl⟩

/-- Two results of a move that leaves the tables of `G`, the runs that count and the takes alone. -/
structure Same {β : Type} (s : State p L) (cm cb : GCache p L) (y y' : β × SimState p L) : Prop where
  reply : y.1 = y'.1
  state : y.2.s = y'.2.s
  keyed : y.2.keyed = y'.2.keyed
  asked : y.2.asked = y'.2.asked
  left : y.2.gcache = cm
  right : y'.2.gcache = cb
  born : s.born <+: y'.2.s.born
  takes : s.takes <+: y'.2.s.takes
/-- A part of a move that makes its calls outside the simulator's table of `G`. -/
theorem direct_cpl {β : Type} {c c' : Act p L (BareQ H expandA p L) (BareR H expandA p L) (β × SimState p L)}
    (h : Tw (LowOk H expandA g s) (Same s cm cb) c c') (R : Rel g s cm m cb b) :
    Cpl (fun r r' => r.1.1 = r'.1.1 ∧ After g s r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (lowM H expandA A sk pk K₀ hs) c m) (lawWith (lowB H expandA A sk pk K₀ hs) c' b) :=
  (h.cpl (Inv := fun u u' => Rel g s cm u cb u') (fun x u u' hx hu => low_cpl x u u' hx hu) R).mono fun _ _ ⟨e, R'⟩ =>
    ⟨e.reply, e.state, e.keyed, e.asked, e.born, e.takes, by rw [e.left, e.right]; exact R'⟩

/-- **One move.** -/
theorem move_cpl (mv : Move p L) (R : Rel g s (fun _ => none) m cb b) :
    Cpl (fun r r' => r.1.1 = r'.1.1 ∧ After g s r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (lowM H expandA A sk pk K₀ hs) (simAnswer H expandA sl g n key ω mv ⟨s, kd, ak, fun _ => none⟩) m)
      (lawWith (lowB H expandA A sk pk K₀ hs) (simAnswer H expandA sl g n key ω mv ⟨s, kd, ak, cb⟩) b) := by
  have hst : ∀ lab g' a j, LowOk H expandA g s (.inr (.stream lab g' a j)) := fun _ _ _ _ =>
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have host : ∀ {mv : Move p L}, HostOk g s mv → Cpl (fun r r' => r.1.1 = r'.1.1 ∧ After g s r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (lowM H expandA A sk pk K₀ hs) (simHost H expandA sl g key ω mv ⟨s, kd, ak, fun _ => none⟩) m)
      (lawWith (lowB H expandA A sk pk K₀ hs) (simHost H expandA sl g key ω mv ⟨s, kd, ak, cb⟩) b) := fun hm =>
    (host_cpl hm R).mono fun _ _ h => ⟨h.1, h.2.1⟩
  cases mv with
  | oracle y =>
    cases hb : cb y with
    | some v =>
      simp only [simAnswer, hb, lawWith_map, bare, lawWith_call, oracle_hit R hb, PMF.pure_map, lawWith_pure]
      refine Cpl.pure ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, { R with mine := fun y' w hw => ?_ }⟩
      by_cases h : y' = y
      · subst h
        obtain rfl : v = w := by simpa using hw
        rw [R.merge.merged]; simp [simTab, hb]
      · simp [update_of_ne h] at hw
    | none =>
      simp only [simAnswer, hb, lawWith_map, bare, lawWith_call]
      refine Cpl.map (((oracle_miss R hb).and_left (S := fun r => r.2.2 (.g y) = some r.1) ?_).mono ?_)
      · rw [show m = (m.1, m.2) from rfl, lowM_oracle]
        intro r hr
        obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact tab_holds hr'
      rintro ⟨v, m'⟩ ⟨v', b'⟩ ⟨⟨e, R'⟩, hv⟩
      cases e
      refine ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, { R' with mine := fun y' w hw => ?_ }⟩
      by_cases h : y' = y
      · subst h
        obtain rfl : v = w := by simpa using hw
        exact hv
      · simp [update_of_ne h] at hw
  | accept i lab named =>
    simp only [simAnswer, lawWith_seq]
    refine (host_cpl (mv := .accept i lab named) trivial R).bind ?_
    rintro ⟨⟨ok, s₁, kd₁, ak₁, c₁⟩, m₁⟩ ⟨⟨ok', s₂, kd₂, ak₂, c₂⟩, b₁⟩ ⟨e, ⟨e₁, e₂, e₃, hborn, htakes, R'⟩, -, -⟩
    dsimp only at e e₁ e₂ e₃ hborn htakes R' ⊢
    subst e e₁ e₂ e₃
    refine direct_cpl ?_ R'
    by_cases hc : ok = true ∧ s.born[g]? = some lab.rid.run ∧ ¬ ∃ y ∈ s.takes, y.2.1 = lab
    swap
    · rw [if_neg hc, if_neg hc]; exact Tw.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, hborn, htakes⟩
    rw [if_pos hc, if_pos hc]
    have fold : Only (LowOk H expandA g s) (((s₁.lanes lab.rid.run).filter (·.1 = lab)).foldlM (fun k a => if k < n then
        (fun _ => k + 1) <$> bare (p := p) (L := L) H expandA (.handoff a ((a.pub.map (·.2)).getD 0) lab.req.signers (fun _ => 0) 0)
        else pure k) ak) := Only.foldlM _ (fun k a ha => by
      obtain rfl : a.1 = lab := by simpa using (List.mem_filter.1 ha).2
      split
      · exact Only.map (Only.call ⟨hc.2.2, rfl, hc.2.1⟩)
      · exact Only.pure _) _
    split
    · exact Tw.bind_same fold fun _ => Tw.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, hborn, htakes⟩
    · exact Tw.bind_same (Only.call trivial) fun _ => Tw.bind_same fold fun _ =>
        Tw.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, hborn, htakes⟩
  | round1 a j msg =>
    by_cases hp : s.born[g]? = some a.1.rid.run
    · refine direct_cpl ?_ R
      simp only [simAnswer, hp, if_true]
      repeat' (first
        | exact Tw.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩
        | exact shareOf_only hst _ _ _
        | exact Only.call trivial
        | refine Tw.bind_same ?_ fun _ => ?_
        | split)
    · simp only [simAnswer, hp, if_false]; exact host hp
  | round2 a j e =>
    by_cases hp : s.born[g]? = some a.1.rid.run
    · refine direct_cpl ?_ R
      simp only [simAnswer, hp, if_true, digest_pure, pure_bind]
      repeat' (first
        | exact Tw.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩
        | exact shareOf_only hst _ _ _
        | exact Only.call trivial
        | refine Tw.bind_same ?_ fun _ => ?_
        | split)
    · simp only [simAnswer, hp, if_false]; exact host hp
  | round3 a j psi psi' =>
    by_cases hp : s.born[g]? = some a.1.rid.run
    · refine direct_cpl ?_ R
      simp only [simAnswer, hp, if_true, digest_pure, pure_bind]
      repeat' (first
        | exact Tw.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩
        | exact shareOf_only hst _ _ _
        | exact Only.call trivial
        | refine Tw.bind_same ?_ fun _ => ?_
        | split)
    · simp only [simAnswer, hp, if_false]; exact host hp
  | _ => simp only [simAnswer]; exact host trivial
end GyreHelped.Engine.MidLaw
