import ExactSeeds.SlotBatch.Proof.Joined.SignsPageCalls
import ExactSeeds.SlotBatch.Proof.Joined.GuessLow
/-! # The simulator of the preparation does not raise the worth -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Page
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (User Hash Adv Both user adversary put)
open Prep (preparing mends draws opens mix about)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq leaves_via)
open scoped ENNReal

section Engine
variable {G : SeedEngine.Setting} [G.Chosen] (M : G.Program → G.Matching)
/-- The functionality keeps the request of a name, and a pass needs that all rounds are named. -/
theorem adversary_req (c : G.Adv) (s : G.Func) {rid B} (hB : s.records rid = some B) :
    Leaves (fun y => ∃ B', y.2.records rid = some B' ∧ B'.req = B.req ∧ ∀ i n o r out, c = .judge i n o →
      s.stand i n = .going rid r → y.2.stand i n = .passed out → B.req.prog.depth ≤ B'.stage) (adversary M c s) := by
  have note {r B₀} (h : s.records r = some B₀) (s' : G.Func) (B₁) (e : s'.records = update s.records r (some B₁))
      (q : B₁.req = B₀.req) :
      ∃ B', s'.records rid = some B' ∧ B'.req = B.req := by
    by_cases c : rid = r
    · subst c; cases h.symm.trans hB; exact ⟨B₁, by rw [e, update_self], q⟩
    · exact ⟨B, by rwa [e, update_of_ne c], rfl⟩
  cases c with
  | hash z => exact fun _ => ⟨B, hB, rfl, nofun⟩
  | fix | points | «show» => exact ⟨B, hB, rfl, nofun⟩
  | go i n =>
    refine ⟨B, ?_, rfl, nofun⟩
    dsimp only
    repeat' first | exact hB | split
  | name r e =>
    refine leaves_pure ?_
    dsimp only
    split
    · have k := note ‹s.records _ = some _›
      split
      exacts [(k _ _ rfl (by rfl)).imp fun _ h => ⟨h.1, h.2, nofun⟩, ⟨B, hB, rfl, nofun⟩]
    · exact ⟨B, hB, rfl, nofun⟩
  | spoil r =>
    refine leaves_pure ?_
    split
    · have k := note ‹s.records _ = some _›
      split
      exacts [(k _ _ rfl (by rfl)).imp fun _ h => ⟨h.1, h.2, nofun⟩, ⟨B, hB, rfl, nofun⟩]
    · exact ⟨B, hB, rfl, nofun⟩
  | enter i n e offset =>
    simp only [adversary]
    repeat' split
    all_goals first
      | exact ⟨B, hB, rfl, nofun⟩
      | (have k := note ‹s.records _ = some _›; exact fun _ => (k _ _ rfl (by rfl)).imp fun _ h => ⟨h.1, h.2, nofun⟩)
  | judge i n o =>
    have fail : ∃ B', s.records rid = some B' ∧ B'.req = B.req ∧ ∀ i' n' o' r out, Adv.judge i n o = .judge i' n' o' →
        s.stand i' n' = .going rid r → put s.stand i n .over i' n' = .passed out → B.req.prog.depth ≤ B'.stage :=
      ⟨B, hB, rfl, fun _ _ _ _ _ e _ p => by cases e; simp [put] at p⟩
    refine leaves_pure ?_
    dsimp only
    split
    · rename_i r _ _ _ _ _ st
      split
      · rename_i B₀ h₀
        split
        · split
          · rename_i ok
            by_cases c : rid = r
            · subst c; cases h₀.symm.trans hB
              exact ⟨_, update_self rid _ s.records, rfl, fun _ _ _ _ _ _ _ _ => (Nat.le_add_right _ _).trans ok.1.2.1⟩
            · exact ⟨B, (update_of_ne c _ s.records).trans hB, rfl, fun _ _ _ _ _ e g _ => by
                cases e; cases st.symm.trans g; exact (c rfl).elim⟩
          · exact fail
        · exact fail
      · exact fail
    · exact fail
    · exact fail
    · exact ⟨B, hB, rfl, fun _ _ _ _ _ e g p => by cases e; cases g.symm.trans p⟩
theorem note_gives {N : ℕ} {B : Batch.Program N} {Δ : Batch.Dealing B} (K : Prep.Link G Δ) (L : Prep.Reading G N) (A : Mat)
    (y : Prep.Page K) (s : G.Func) (rid : G.Dg) (all : ∀ F, K.enters y.R.req.prog F ≤ y.R.stage) :
    (y.note K L A s rid).Gives = y.o.Gives B 0 (L.req y.R.req.prog) := by
  funext P i
  simp [Batch.Note.Gives, Batch.Note.Has, Prep.Page.note, Prep.Link.note, all, Batch.Opened.upTo]
omit [G.Chosen] in
/-- What the simulator hands on after it has played a call. -/
def handed {N : ℕ} {B : Batch.Program N} {Δ : Batch.Dealing B} (c : G.Adv) (s s' : G.Func) (first : Prep.Acts (G := G) Δ Unit) :
    Prep.Acts (G := G) Δ Unit :=
  match c with
  | .enter i n .. => if s'.stand i n = s.stand i n then pure () else call (R := Prep.Ask.Ans) (.take i n)
  | .judge i n o => match s'.stand i n, o with
    | .passed out, some (g, _, _, y) => do first; call (R := Prep.Ask.Ans) (.judge i n (some (g, out.shown, y)))
    | _, _ => call (R := Prep.Ask.Ans) (.judge i n none)
  | _ => pure ()
end Engine

namespace Data
variable {D : Data} {o : Batch.Opened} (w : D.Keeper)
  (ends : D.S.Table → ℕ → D.S.E.Dg → D.S.E.Str → D.S.Offer (D.h _) → Prop) (want : Option D.S.E.Dg)
abbrev K (D : Data) := D.S.link (D.h _)
abbrev L (D : Data) := D.S.π.reading
/-- The side of the adversary, as a host. -/
abbrev side (c : Prep.Ask D.S.E (D.S.ρ (D.h _))) (u : D.Low) : PMF (c.Ans × D.Low) := low w ends want (.inr c) u
theorem side_plain {c : Prep.Ask D.S.E (D.S.ρ (D.h _))} (p : Plain c) :
    Lasts (side w ends want) (D.Φ o) (call (R := Prep.Ask.Ans) c) fun _ => True := fun u => by
  simpa only [lawWith_call] using plain_lasts (o := o) w ends want p u
theorem order (D : Data) : D.S.π.get (program D.x.y) = some D.x.y := by
  obtain ⟨z, -, -, e, -⟩ := D.fits.parse fun _ => Classical.arbitrary _
  rw [(D.S.π.ok _ _ e).2, e]
theorem req (D : Data) : D.L.req (program D.x.y) = D.x.y.r := by simp only [Prep.Design.Picker.reading, D.order, Option.elim_some]
theorem draws_lasts (s rid) (y : Prep.Page D.K) (p : y.R.req.prog = program D.x.y) (st : y.R.req.prog.depth ≤ y.R.stage) :
    Lasts (side w ends want) (D.Φ y.o) (draws D.K D.L D.S.D.A s rid y) fun _ => True := fun u => by
  have all (F) : D.K.enters y.R.req.prog F ≤ y.R.stage := by
    have t := D.set.batches.design.times
    rw [p] at st
    exact (t.1 F).2.trans (t.2.2.2.2.2.2.2.2.2.1.trans st)
  have e : (y.note D.K D.L D.S.D.A s rid).Gives = D.gives y.o := by rw [note_gives _ _ _ _ _ _ all, p, D.req]
  have := draw_lasts (o := y.o) w ends want rid (y.note D.K D.L D.S.D.A s rid, y.o)
    (y.note D.K D.L D.S.D.A s rid).pieces.gates.named u
  rw [lawWith_call, ← e] at this
  rw [draws, lawWith_call]
  exact this
theorem mends_lasts (s rid) (y : Prep.Page D.K) :
    Lasts (side w ends want) (D.Φ o) (mends D.K D.L D.S.D.A s rid y) fun y' => y'.o = y.o ∧ y'.R.req = y.R.req := by
  refine Lasts.mono (Lasts.leaves (P := fun _ => True) (.of_support fun u k r hr => ⟨trivial, ?_⟩) ?_) fun _ h => h.2
  swap
  · refine leaves_any fun _ => leaves_any fun _ => ?_
    split <;> exact ⟨rfl, rfl⟩
  have k := kept_of k
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  have e : r.2 = b.2 := by split at hr <;> rw [mem_lawWith_pure.1 hr]
  rw [lawWith_call] at hb
  obtain ⟨b', hb', rfl⟩ := mem_under hb
  obtain ⟨⟨m, v', sp⟩, t, same⟩ := spoil_moves w ends want rid a.2 b' hb'
  rw [draws, lawWith_call] at ha
  obtain ⟨a', ha', rfl⟩ := mem_under ha
  clear ha hb hr hb'
  rename' ha' => ha
  obtain ⟨⟨⟨s₀, v⟩, T, offers, gone⟩, u⟩ := u
  rw [e]
  simp only [base] at ha
  split at ha
  swap
  · obtain rfl := mem_lawWith_pure.1 ha; exact calm m v' t same
  rename_i B hB
  split_ifs at ha with c
  swap
  · obtain rfl := mem_lawWith_pure.1 ha; exact calm m v' t same
  obtain ⟨g, hg, ha⟩ := mem_lawWith_seq.1 ha
  obtain ⟨z, hz, ha⟩ := mem_lawWith_seq.1 ha
  obtain rfl := mem_lawWith_pure.1 ha
  obtain ⟨z', hz', rfl⟩ := mem_lawWith_map.1 hz
  have sg := digest_same w _ _ u g hg
  have f := go_fine _ (k.fine.same sg) (mt sg.going.1 (k.idle (k.unset hB c.2.1))) z' hz'
  have first : B.first = none := by_contra fun n => (k.records _ _ hB).2.2 n c.2.1
  obtain ⟨B', hB', sp'⟩ := sp B hB (by simp) first
  have kept := k.draw (s' := s₀.note rid { B with spoiled := True }) (B' := { B with spoiled := True })
     (y := (Held.empty _, (y.note D.K D.L D.S.D.A s rid).Gives))
    (offers' := offers) (gone' := gone) hB c.2.1 f rfl (.inl trivial) rfl
  refine (calm (u := (_, z'.2)) ⟨fun r B₀ h₀ => ?_, fun r B₀ h₀ h₁ => ?_⟩ v' t same).trans
    (((if_pos kept).trans ?_).le.trans zero_le)
  · obtain rfl := (kept.records _ _ h₀).1.eq (k.records _ _ hB).1
    cases (update_self r _ s₀.records).symm.trans h₀
    obtain ⟨B₁, h₁, q, -, f₁⟩ := m.stay _ _ hB
    cases hB'.symm.trans h₁
    exact ⟨_, hB', q, fun _ => sp', f₁⟩
  · have ne : r ≠ rid := fun c => by subst c; cases (update_self r _ s₀.records).symm.trans h₀
    exact m.new r B₀ ((update_of_ne ne _ s₀.records).symm.trans h₀) h₁
  · rw [value, if_neg fun c => by simpa using c rid, if_neg]
    rintro ⟨⟨r, B₀, h₀, n⟩, -⟩
    obtain rfl := (kept.records _ _ h₀).1.eq (k.records _ _ hB).1
    cases (update_self r _ s₀.records).symm.trans h₀
    exact n trivial
theorem play_lasts (c : D.S.E.Adv) (s : D.S.E.Func) : Lasts (side w ends want) (D.Φ o)
    ((adversary D.S.matching c s).via fun z => call (R := Prep.Ask.Ans) (.hash z)) fun _ => True :=
  Lasts.only (ok := Plain) ((Only.all (ok := fun _ => True) (fun _ => trivial) _).via fun _ _ => .call trivial)
    fun _ p => side_plain w ends want p

theorem handed_lasts (c s s') (first : Prep.Acts (G := D.S.E) (Prep.Design.dealing (D.h D.a.2)) Unit) (h : ∀ i n y out, c = .judge i n y → s'.stand i n = .passed out →
    Lasts (side w ends want) (D.Φ o) first fun _ => True) : Lasts (side w ends want) (D.Φ o) (handed c s s' first) fun _ => True := by
  unfold handed
  split
  · exact .ite (fun _ => .pure trivial) fun _ => side_plain w ends want trivial
  · split
    exacts [(h _ _ _ _ rfl ‹_›).bind fun _ _ => side_plain w ends want trivial, side_plain w ends want trivial]
  · exact .pure trivial
/-- The simulator on a name with the page `y`. -/
def onPage (c : D.S.E.Adv) (s : D.S.E.Func) (book : D.S.Pages (D.h _)) (rid : D.S.E.Dg) (y : Prep.Page D.K) :
    Prep.Acts (G := D.S.E) (Prep.Design.dealing (D.h D.a.2)) (Adv.Ans D.S.E c × D.S.Pages (D.h _)) := do
  let y ← if c = .spoil rid ∧ y.R.first = none ∧ !y.mended then mends D.K D.L D.S.D.A s rid y else pure y
  let (a, s') ← (adversary D.S.matching c (mix s (update book rid (some y)))).via fun z => call (R := Prep.Ask.Ans) (.hash z)
  let y := { y with R := (s'.records rid).getD y.R }
  handed c s s' (if y.drawn then pure () else draws D.K D.L D.S.D.A s rid y)
  let y := { y with drawn := y.drawn || y.R.first.isSome }
  let y ← if ¬ Prep.Ties (y.note D.K D.L D.S.D.A s rid) ∧ !y.mended then mends D.K D.L D.S.D.A s rid y else pure y
  pure (a, update book rid (some y))
theorem onPage_lasts (c s book rid) (y : Prep.Page D.K) (p : y.R.req.prog = program D.x.y) (at' : about s c = some rid) :
    Lasts (side w ends want) (D.Φ y.o) (onPage c s book rid y) fun r =>
      ∃ y', r.2 = update book rid (some y') ∧ y'.o = y.o ∧ y'.R.req.prog = program D.x.y := by
  have join {t : Prop} [Decidable t] {y' : Prep.Page D.K} {k : Prep.Page D.K → Prep.Acts _ (Adv.Ans D.S.E c × D.S.Pages (D.h _))}
      {P} (hk : ∀ y'', y''.o = y'.o ∧ y''.R.req = y'.R.req → Lasts (side w ends want) (D.Φ y.o) (k y'') P) :
      Lasts (side w ends want) (D.Φ y.o) (if t then mends D.K D.L D.S.D.A s rid y' >>= k else pure y' >>= k) P :=
    .ite (fun _ => (mends_lasts w ends want s rid y').bind hk) fun _ => hk y' ⟨rfl, rfl⟩
  unfold onPage
  refine join fun y₁ ⟨o₁, q₁⟩ => ?_
  have here : (mix s (update book rid (some y₁))).records rid = some y₁.R := by simp [mix]
  refine ((play_lasts w ends want c _).leaves (leaves_via (adversary_req _ c _ here) _)).bind fun ⟨a, s'⟩ ⟨_, B', hB', q, st⟩ => ?_
  dsimp only at hB' st
  simp only [hB', Option.getD_some]
  refine (handed_lasts w ends want _ _ _ _ fun i n z out ec ps => .ite (fun _ => .pure trivial) fun _ => ?_).bind fun _ _ =>
    join fun y₂ ⟨o₂, q₂⟩ => .pure ⟨y₂, rfl, o₂.trans o₁, by rw [q₂]; exact (q.trans q₁) ▸ p⟩
  subst ec
  have go : ∃ r, s.stand i n = .going rid r := by
    simp only [about] at at'
    split at at'
    · cases at'; exact ⟨_, ‹_›⟩
    · cases at'
  obtain ⟨r, go⟩ := go
  exact o₁ ▸ draws_lasts w ends want s rid { y₁ with R := B' } ((q.trans q₁) ▸ p) (q ▸ st i n z r out rfl go ps)
end Data
end ExactSeeds.SlotBatch.Joined.Proof.Page
