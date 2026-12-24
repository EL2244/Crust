import Freshet.Proof.Late.Plan
import ShortLived.Proof.Ahead
/-! # The set values and the challenges drawn at the start

Each slot is bound once and sets one value, so the values may be drawn at the start. The challenge of a slot is read from
`H` at the first 48 bytes of its value, and a random oracle gives one answer at a point whenever it is read, so the
challenges may be read at the start too. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Classical Finset Function
open ShortLived.Plan (spread spread_lt leaves_mono table_keeps hash_some reads_support Table)
open scoped ENNReal
variable {S : Signer}

/-- A given value with its challenge. -/
def reading (out : Out) : Prg (Out × (Fin 256 → ℤ)) := do pure (out, sampleInBall (← call (take 48 out)))
/-- The values of the slots are given, and each challenge is read at the binding. -/
def givenPick (v : Fin S.cap → Out) (k : ℕ) : Prg (Out × (Fin 256 → ℤ)) :=
  if h : k < S.cap then reading (v ⟨k, h⟩) else sample (unif Out) >>= reading
/-- The binding of a shown slot, with its value and challenge from `pick`. -/
def binding (a : Rho × Mat) (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (g : Setting S) (t : Vec 6 Fq) (y : Pair)
    (r : ZMod 512) (b : Bool) (pick : Prg (Out × (Fin 256 → ℤ))) : Prg (Option Salt × Setting S) := do
  let salt ← sample (unif Salt)
  let mu ← digest (look g.table) (PK.of a t) (formatted salt msg)
  let v ← pick
  pure (some salt, ⟨{ g.st with slots := update g.st.slots k (some ⟨y, r, some ⟨msg, w1, salt, mu, v.2⟩, b⟩) },
    update g.table (mu ++ w1Encode w1) (some v.1)⟩)
/-- A move reads no value, or it is the binding of a shown slot that is not bound. -/
theorem setWith_cases (a : Rho × Mat) (x : Move S.X S.Off) (g : Setting S) :
    (∃ f, ∀ pick, setWith S a pick x g = f) ∨ ∃ k msg w1 t y r b, ∃ e : x = .bind k msg w1,
      g.st.slots k = some ⟨y, r, none, b⟩ ∧ ∀ pick, setWith S a pick (.bind k msg w1) g = binding a k msg w1 g t y r b (pick k) := by
  cases x with
  | bind k msg w1 =>
    obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
    rcases t with _ | t
    · exact .inl ⟨_, fun _ => rfl⟩
    rcases h : ss k with _ | ⟨y, rg, _ | bd, b⟩
    · exact .inl ⟨pure (none, ⟨⟨s, some t, r, ss⟩, tb⟩), fun _ => by simp only [setWith, h]⟩
    · exact .inr ⟨k, msg, w1, t, y, rg, b, rfl, h, fun _ => by simp only [setWith, h]; rfl⟩
    · exact .inl ⟨pure (none, ⟨⟨s, some t, r, ss⟩, tb⟩), fun _ => by simp only [setWith, h]⟩
  | _ => exact .inl ⟨_, fun _ => rfl⟩
/-- A move keeps the slots, shows a free slot below `cap`, or leaves a shown slot bound. -/
theorem leaves_setWith (a : Rho × Mat) (pick) (x : Move S.X S.Off) (g : Setting S) :
    Leaves (fun r => r.2.st.slots = g.st.slots ∨ ∃ k e, r.2.st.slots = update g.st.slots k (some e) ∧
      (g.st.slots k = none ∧ k < S.cap ∨ g.st.slots k ≠ none ∧ e.bound.isSome)) (setWith S a pick x g) := by
  obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
  cases x with
  | hash x => exact leaves_map _ fun _ => .inl rfl
  | key r' o => cases t <;> exact .inl rfl
  | «show» k rg =>
    rcases t with _ | t
    · exact .inl rfl
    rcases h : ss k with _ | e
    · by_cases l : k < S.cap
      · simp only [setWith, step, h, if_pos l]
        exact fun y => .inr ⟨k, _, rfl, .inl ⟨h, l⟩⟩
      · simp only [setWith, step, h, if_neg l]; exact .inl rfl
    · simp only [setWith, step, h]; exact .inl rfl
  | bind k msg w1 =>
    rcases t with _ | t
    · exact .inl rfl
    rcases h : ss k with _ | ⟨y, rg, _ | bd, b⟩
    · simp only [setWith, h]; exact .inl rfl
    · simp only [setWith, h]
      exact leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => .inr ⟨k, _, rfl, .inr ⟨by simp [h], rfl⟩⟩
    · simp only [setWith, h]; exact .inl rfl
  | answer k =>
    rcases h : ss k with _ | ⟨y, rg, _ | bd, b⟩
    · simp only [setWith, step, h]; exact .inl rfl
    · simp only [setWith, step, h]; exact .inl rfl
    · simp only [setWith, step, h]
      split
      · exact .inr ⟨k, _, rfl, .inr ⟨by simp [h], rfl⟩⟩
      · exact .inl rfl
/-- Slot `i` is bound. -/
def IsBound (i : ℕ) (g : Setting S) : Prop := ∃ e, g.st.slots i = some e ∧ e.bound.isSome
/-- Each shown slot lies below `cap`. -/
def BelowCap (g : Setting S) : Prop := ∀ k, g.st.slots k ≠ none → k < S.cap
theorem isBound_stays (a : Rho × Mat) (pick) (x : Move S.X S.Off) {g : Setting S} {i : ℕ} (h : IsBound i g) :
    Leaves (fun r => IsBound i r.2) (setWith S a pick x g) :=
  leaves_mono (leaves_setWith a pick x g) fun r hr => by
    obtain ⟨e, he, hb⟩ := h
    rcases hr with hr | ⟨k, e', hr, c⟩
    · exact ⟨e, by rw [hr, he], hb⟩
    by_cases ik : i = k
    · subst ik
      rcases c with ⟨c, -⟩ | ⟨-, c⟩
      · rw [c] at he; cases he
      · exact ⟨e', by rw [hr, update_self], c⟩
    · exact ⟨e, by rw [hr, update_of_ne ik, he], hb⟩
theorem belowCap_stays (a : Rho × Mat) (pick) (x : Move S.X S.Off) {g : Setting S} (h : BelowCap g) :
    Leaves (fun r => BelowCap r.2) (setWith S a pick x g) :=
  leaves_mono (leaves_setWith a pick x g) fun r hr i hi => by
    rcases hr with hr | ⟨k, e', hr, c⟩
    · exact h i (hr ▸ hi)
    by_cases ik : i = k
    · subst ik
      exact c.elim (·.2) fun c => h i c.1
    · rw [hr, update_of_ne ik] at hi; exact h i hi

/-- The set values may be drawn at the start. -/
theorem set_same_given (a : Rho × Mat) {α : Type} (p : Prog (Move S.X S.Off) Move.Reply α) (fin : α × Setting S → Prg Prop)
    (g : Setting S) : (p.serve (setWith S a fun _ => sample (unif Out) >>= reading) g >>= fin).Same
      (sample (each S.cap fun _ => unif Out) >>= fun v => p.serve (setWith S a (givenPick v)) g >>= fin) := by
  have refl : ∀ {β : Type} (q : Prg (β × Setting S)), Along Eq q q := fun q F F' c => Prog.Same.right q fun r => c r.1 r.2 r.2 rfl
  refine ahead_same (Rel := Eq) (full := fun i g => IsBound i g) _ ?_ ?_ (fun i v x g full => isBound_stays a _ x full)
    (fun a s t e => e ▸ Prog.Same.refl _) p rfl
  · rintro x g _ rfl
    rcases setWith_cases a x g with ⟨f, hf⟩ | ⟨k, msg, w1, t, y, r, b, rfl, -, hf⟩
    · exact .inl ⟨f, fun _ => hf _, by rw [hf]; exact refl _⟩
    by_cases l : k < S.cap
    swap
    · exact .inl ⟨_, fun v => by rw [hf, givenPick, dif_neg l], by rw [hf]; exact refl _⟩
    refine .inr ⟨⟨k, l⟩, fun out => binding a k msg w1 g t y r b (reading out), fun v => by rw [hf, givenPick, dif_pos l],
      fun out => leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => ⟨_, update_self .., rfl⟩, ?_⟩
    refine Along.of_same ?_ (Prog.Same.refl _) (refl _)
    rw [hf]
    simp only [binding, LawfulMonad.bind_assoc]
    exact (Prog.Same.right _ fun salt => (Prog.Same.sample_comm _ _ _).symm).trans (Prog.Same.sample_swap _ _ _)
  · intro i v out x g ⟨e, he, hb⟩
    rcases setWith_cases a x g with ⟨f, hf⟩ | ⟨k, msg, w1, t, y, r, b, rfl, hk, hf⟩
    · rw [hf, hf]
    have ne : k ≠ i := fun c => by subst c; rw [hk] at he; cases he; cases hb
    rw [hf, hf, givenPick, givenPick]
    split
    · rw [update_of_ne fun c => ne (congrArg Fin.val c)]
    · rfl

/-- Where the table holds each slot's answer, a binding reads the challenge that was read at the start. -/
theorem ahead_eq_given (a : Rho × Mat) {v : Fin S.cap → Out} {cs : ℕ → Fin 256 → ℤ} (x : Move S.X S.Off) (g : Setting S)
    (T : Table) (h : BelowCap g) (hT : ∀ k, ∃ o, T (take 48 (v k)) = some o ∧ cs k = sampleInBall o) :
    lawWith Plan.hash (setWith S a (fun k => pure (spread v k, cs k)) x g) T =
      lawWith Plan.hash (setWith S a (givenPick v) x g) T := by
  rcases setWith_cases a x g with ⟨f, hf⟩ | ⟨k, msg, w1, t, y, r, b, rfl, hk, hf⟩
  · rw [hf, hf]
  have l : k < S.cap := h k (by simp [hk])
  obtain ⟨o, ho, hc⟩ := hT ⟨k, l⟩
  rw [hf, hf, givenPick, dif_pos l]
  simp only [binding, reading, lawWith_sample_seq, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun salt => ?_)
  rw [lawWith_seq, lawWith_seq]
  refine bind_congr_support _ fun r hr => ?_
  rw [lawWith_call_seq, hash_some (table_keeps _ ho r hr), PMF.pure_bind, spread_lt v l, hc]
/-- The challenges may be read at the start. -/
theorem oddsAt_given (a : Rho × Mat) {α : Type} (p : Prog (Move S.X S.Off) Move.Reply α) (fin : α × Setting S → Prg Prop)
    (g : Setting S) (h : BelowCap g) (v : Fin S.cap → Out) (T : Table) :
    oddsAt (p.serve (setWith S a (givenPick v)) g >>= fin) T =
      oddsAt ((each S.cap fun k => sampleInBall <$> (call (take 48 (v k)) : Prg Out)) >>= fun cs =>
        p.serve (setWith S a fun k => pure (spread v k, spread cs k)) g >>= fin) T := by
  rw [← oddsAt_unread (each S.cap fun k => sampleInBall <$> (call (take 48 (v k)) : Prg Out)), oddsAt_seq, oddsAt_seq]
  refine mean_congr _ fun r hr => ?_
  have hT : ∀ k : Fin S.cap, ∃ o, r.2 (take 48 (v k)) = some o ∧ spread r.1 k = sampleInBall o := fun k => by
    rw [spread_lt r.1 k.2]; exact reads_support _ _ _ r hr k
  rw [oddsAt_seq, oddsAt_seq, lawWith_serve, lawWith_serve]
  congr 2
  refine (lawWith_congr (Inv := fun u : Setting S × Table => BelowCap u.1 ∧
    ∀ k : Fin S.cap, ∃ o, u.2 (take 48 (v k)) = some o ∧ spread r.1 k = sampleInBall o)
    (fun x u hu => by rw [ahead_eq_given a x u.1 u.2 hu.1 hu.2]) (fun x u hu w hw => ?_) p ⟨h, hT⟩).symm
  obtain ⟨w', hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact ⟨lawWith_leaves (belowCap_stays a _ x hu.1) _ w' hw', fun k => by
    obtain ⟨o, ho, hc⟩ := hu.2 k; exact ⟨o, table_keeps _ ho w' hw', hc⟩⟩

theorem ahead_step : Ahead := fun S 𝒜 => by
  rw [pr_eq (setGame S 𝒜), pr_eq (aheadGame S False 𝒜)]
  refine congrArg ENNReal.toReal ?_
  unfold setGame aheadGame
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  refine (oddsAt_of_same (set_same_given a (𝒜 a) _ _) _).trans ?_
  rw [oddsAt_sample]
  unfold ahead
  simp only [LawfulMonad.bind_assoc, pure_bind, false_implies]
  rw [oddsAt_sample, ← unif_pi]
  exact congrArg _ (funext fun v => oddsAt_given a (𝒜 a) _ _ (fun _ c => (c rfl).elim) v _)
end Freshet.Core.Late
