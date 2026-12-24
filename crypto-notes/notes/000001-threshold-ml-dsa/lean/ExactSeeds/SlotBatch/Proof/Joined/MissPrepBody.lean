import ExactSeeds.SlotBatch.Proof.Joined.MissPrepPlay
/-! # The simulator of the preparation, in named parts -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Adv Both Hash known user put adversary)
open Prep (Ask.Ans)

section Parts
open Prep
variable {E : SeedEngine.Setting} [E.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Batch.Dealing B} (K : Link E Δ) (L : Reading E N) (A : Mat)
  (M : E.Program → E.Matching)
/-- The step that hands a round taken or a verdict on. -/
def handOn (c : E.Adv) (s s' : E.Func) (first : Acts (G := E) Δ Unit) : Acts (G := E) Δ Unit :=
  match c with
  | .enter i n .. => if s'.stand i n = s.stand i n then pure () else call (R := Ask.Ans) (.take i n)
  | .judge i n o => match s'.stand i n, o with
    | .passed out, some (g, _, _, y) => do first; call (R := Ask.Ans) (.judge i n (some (g, out.shown, y)))
    | _, _ => call (R := Ask.Ans) (.judge i n none)
  | _ => pure ()
variable {K} in
def playOn (c : E.Adv) (s : E.Func) (book : E.Dg → Option (Page K)) : Acts (G := E) Δ (Adv.Ans E c × E.Func) :=
  (adversary M c (mix s book)).via fun z => call (R := Ask.Ans) (.hash z)
/-- The steps after the first mending. -/
def afterMend (c : E.Adv) (book : E.Dg → Option (Page K)) (s : E.Func) (rid : E.Dg) (y : Page K) :
    Acts (G := E) Δ (Adv.Ans E c × (E.Dg → Option (Page K))) := do
  let (a, s') ← playOn M c s (update book rid (some y))
  let y := { y with R := (s'.records rid).getD y.R }
  handOn c s s' (if y.drawn then pure () else draws K L A s rid y)
  let y := { y with drawn := y.drawn || y.R.first.isSome }
  let y ← if ¬ Ties (y.note K L A s rid) ∧ !y.mended then mends K L A s rid y else pure y
  pure (a, update book rid (some y))
/-- The steps on a name that all have joined. -/
def onPage (c : E.Adv) (book : E.Dg → Option (Page K)) (s : E.Func) (rid : E.Dg) (R : E.Record) :
    Acts (G := E) Δ (Adv.Ans E c × (E.Dg → Option (Page K))) := do
  let y ← (book rid).elim (sample (opens K L A s rid R)) pure
  if c = .spoil rid ∧ y.R.first = none ∧ !y.mended then mends K L A s rid y >>= afterMend K L A M c book s rid
  else afterMend K L A M c book s rid y
def body (c : E.Adv) (book : E.Dg → Option (Page K)) : Acts (G := E) Δ (Adv.Ans E c × (E.Dg → Option (Page K))) := do
  let s : E.Func ← call (R := Ask.Ans) .look
  match (about s c).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
  | none => do let (a, s') ← playOn M c s book; handOn c s s' (pure ()); pure (a, book)
  | some (rid, R) => onPage K L A M c book s rid R
theorem simulator_body (c : E.Adv) (p : match c with | .hash _ | .fix _ | .points | .go .. => False | _ => True)
    (book : E.Dg → Option (Page K)) : simulator K L A M c book = body K L A M c book := by
  cases c with
  | hash | fix | points | go => exact p.elim
  | _ => rfl
end Parts

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ : Low J h} {want : Option J.E.Dg}

variable (J h) in
abbrev Acts := Prep.Acts (G := J.E) (Prep.Design.dealing h)
theorem simulator_eq (c : J.E.Adv) (p : Plays c) (book : J.Pages h) :
    Prep.simulator (J.link h) J.π.reading J.D.A J.matching c book = body (J.link h) J.π.reading J.D.A J.matching c book :=
  simulator_body _ _ _ _ c (by cases c <;> exact p) book

theorem mem_playOn {c : J.E.Adv} (p : Plays c) {s} {book : J.Pages h} {x : Pair J h} {r}
    (m : r ∈ (lawWith (bot l₀ want) (playOn J.matching c s book) x).support) : r.2 = x ∧ Played c (Prep.mix s book) r.1.2 :=
  mem_silent (played J.matching c p _).1 (played J.matching c p _).2 _ _ _ r m
theorem opens_record {s rid R} {y : Prep.Page (J.link h)} (m : y ∈ (Prep.opens (J.link h) J.π.reading J.D.A s rid R).support) :
    y.R = R := by
  unfold Prep.opens at m
  simp only [bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, rfl⟩ := m
  rfl
theorem bare_stand {s : J.E.Func} {i n} : (∀ out, (Prep.bare s).stand i n ≠ .passed out) ∧
    ∀ rid k, (Prep.bare s).stand i n = .going rid k ↔ s.stand i n = .going rid k := by
  unfold Prep.bare
  dsimp only
  split
  · rename_i e; simp [e]
  · rename_i e; exact ⟨fun out t => e out t, fun _ _ => .rfl⟩
theorem bare_record {s : J.E.Func} {rid R} (e : (Prep.bare s).records rid = some R) : ∃ B, s.records rid = some B ∧ R.req = B.req ∧
    R.named = B.named ∧ R.stage = B.stage ∧ R.first = B.first ∧ (R.Joined ↔ B.Joined) := by
  obtain ⟨B, b, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨B, b, rfl, rfl, rfl, rfl, joined_congr (B' := B) rfl fun j t => by simpa [Prep.blank] using t,
    joined_congr (B := B) rfl fun j t => by simpa [Prep.blank] using t⟩

/-- The step that hands on, where a pass comes with a batch under the right digest. -/
theorem mem_handOn {c : J.E.Adv} {s s' : J.E.Func} {first : Acts J h Unit} {x : Pair J h} (ok : DeskOk x.1) {o : Option J.E.Dg}
    {Q : Pair J h → Prop} (same : ∀ x', Step none x x' → Q x') (more : ∀ x' x'', Q x' → Step none x' x'' → Q x'')
    (pass : ∀ i n g e got y out, c = .judge i n (some (g, e, got, y)) → s'.stand i n = .passed out →
      ∀ r ∈ (lawWith (bot l₀ want) first x).support, Step o x r.2 ∧ Q r.2 ∧
        ∀ rid k, r.2.1.state.1.stand i n = .going rid k → Under r.2.1 rid (some g)) :
    ∀ r ∈ (lawWith (bot l₀ want) (handOn c s s' first) x).support, Step o x r.2 ∧ Q r.2 := by
  intro r m
  have one : ∀ x', Step none x x' → Step o x x' ∧ Q x' := fun x' a => ⟨a.widen o, same x' a⟩
  unfold handOn at m
  split at m
  · split_ifs at m
    · cases mem_lawWith_pure.1 m; exact one _ (.refl ok _)
    · rw [lawWith_call] at m; exact one _ (bot_take ok m)
  · split at m
    · rename_i st
      obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
      obtain ⟨a, q, u⟩ := pass _ _ _ _ _ _ _ rfl st r₁ m₁
      rw [lawWith_call] at m
      have b := bot_judge a.ok m fun _ _ _ rid k e t => by cases e; exact u rid k t
      exact ⟨a.trans (b.widen o), more _ _ q b⟩
    · rw [lawWith_call] at m; exact one _ (bot_judge ok m (by simp))
  · cases mem_lawWith_pure.1 m; exact one _ (.refl ok _)
end ExactSeeds.SlotBatch.Joined.Proof.Miss
