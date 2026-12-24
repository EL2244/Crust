import ExactSeeds.Robust.Proof.Join.MissPrepPlay
import ExactSeeds.SlotBatch.Proof.Joined.MissPrepBody
/-! # The simulator of the preparation, in named parts -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open SeedEngine.Setting (Call User Adv Both Hash known user put adversary)
open SlotBatch.Prep (Ask.Ans)

open SlotBatch.Joined.Proof.Miss (handOn playOn body simulator_body mem_silent)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ : Low J h} {want : Option J.E.Dg}

variable (J h) in
abbrev Acts := SlotBatch.Prep.Acts (G := J.E) (SlotBatch.Prep.Design.dealing h)
theorem simulator_eq (c : J.E.Adv) (p : Plays c) (book : J.Pages h) :
    SlotBatch.Prep.simulator (J.link h) J.π.reading J.D.A J.matching c book = body (J.link h) J.π.reading J.D.A J.matching c book :=
  simulator_body _ _ _ _ c (by cases c <;> exact p) book

theorem mem_playOn {c : J.E.Adv} (p : Plays c) {s} {book : J.Pages h} {x : Pair J h} {r}
    (m : r ∈ (lawWith (bot l₀ want) (playOn J.matching c s book) x).support) : r.2 = x ∧ Played c (SlotBatch.Prep.mix s book) r.1.2 :=
  mem_silent (played J.matching c p _).1 (played J.matching c p _).2 _ _ _ r m
theorem opens_record {s rid R} {y : SlotBatch.Prep.Page (J.link h)} (m : y ∈ (SlotBatch.Prep.opens (J.link h) J.π.reading J.D.A s rid R).support) :
    y.R = R := by
  unfold SlotBatch.Prep.opens at m
  simp only [bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, rfl⟩ := m
  rfl
theorem bare_stand {s : J.E.Func} {i n} : (∀ out, (SlotBatch.Prep.bare s).stand i n ≠ .passed out) ∧
    ∀ rid k, (SlotBatch.Prep.bare s).stand i n = .going rid k ↔ s.stand i n = .going rid k := by
  unfold SlotBatch.Prep.bare
  dsimp only
  split
  · rename_i e; simp [e]
  · rename_i e; exact ⟨fun out t => e out t, fun _ _ => .rfl⟩
theorem bare_record {s : J.E.Func} {rid R} (e : (SlotBatch.Prep.bare s).records rid = some R) : ∃ B, s.records rid = some B ∧ R.req = B.req ∧
    R.named = B.named ∧ R.stage = B.stage ∧ R.first = B.first ∧ (R.Joined ↔ B.Joined) := by
  obtain ⟨B, b, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨B, b, rfl, rfl, rfl, rfl, joined_congr (B' := B) rfl fun j t => by simpa [SlotBatch.Prep.blank] using t,
    joined_congr (B := B) rfl fun j t => by simpa [SlotBatch.Prep.blank] using t⟩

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
end ExactSeeds.Robust.Join.Proof.Miss
