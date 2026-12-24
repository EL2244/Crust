import ExactSeeds.Joined.Proof.CarriesPageCalls
/-! # The simulator of the preparation does not raise the worth, after an earlier batch -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Paging
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (User Hash Adv Both Call user adversary put front)
open Prep (preparing mends draws opens mix about)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq leaves_via middle)
open Page (Lasts Same Under Mild Soft Bounds ask_same ask_name ask_go went mem_under adversary_req note_gives handed mean_opens)
open scoped ENNReal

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
theorem order (D : Data) : D.S.π.get D.P = some (D.z.y D.old) := by
  obtain ⟨z, -, -, e, -⟩ := D.later.parse D.old D.g fun _ => Classical.arbitrary _
  rw [P, (D.S.π.ok _ _ e).2, e]
theorem req (D : Data) : D.L.req D.P = D.z.r := by
  simp only [Prep.Design.Picker.reading, D.order, Option.elim_some, (D.later.order _).1]
theorem draws_lasts (s rid) (y : Prep.Page D.K)
    (p : rid ≠ D.old → y.o = o ∧ y.R.req.prog = D.P ∧ y.R.req.prog.depth ≤ y.R.stage) :
    Lasts (side w ends want) (D.Φ o) (draws D.K D.L D.S.D.A s rid y) fun _ => True := fun u => by
  have := draw_lasts (o := o) w ends want rid (y.note D.K D.L D.S.D.A s rid, y.o)
    (y.note D.K D.L D.S.D.A s rid).pieces.gates.named (y.note D.K D.L D.S.D.A s rid).Gives (fun ne => by
      obtain ⟨rfl, p, st⟩ := p ne
      have all (F) : D.K.enters y.R.req.prog F ≤ y.R.stage := by
        have t := D.set.batches.design.times
        rw [p] at st
        exact (t.1 F).2.trans (t.2.2.2.2.2.2.2.2.2.1.trans st)
      rw [note_gives _ _ _ _ _ _ all, p, D.req]) u
  rw [lawWith_call] at this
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
  have ne : rid ≠ D.old := k.ne c.2.1
  have f := go_fine _ (k.fine.same sg) z' hz'
  have first : B.first = none := by_contra fun n => (k.records _ _ ne hB).2.2 n c.2.1
  obtain ⟨B', hB', sp'⟩ := sp B hB (by simp) first
  have kept := k.draw (s' := s₀.note rid { B with spoiled := True }) (B' := { B with spoiled := True })
     (y := (Held.empty _, (y.note D.K D.L D.S.D.A s rid).Gives))
    (offers' := offers) (gone' := gone) hB c.2.1 f rfl (.inl trivial) rfl
  refine (calm (u := (_, z'.2)) ⟨fun r B₀ h₀ => ?_, fun r B₀ h₀ h₁ => ?_⟩ v' t same).trans
    (((if_pos kept).trans ?_).le.trans zero_le)
  · by_cases c' : r = rid
    swap
    · exact m.stay r B₀ ((update_of_ne c' _ s₀.records).symm.trans h₀)
    subst c'
    cases (update_self r _ s₀.records).symm.trans h₀
    obtain ⟨B₁, h₁, q, -, f₁⟩ := m.stay _ _ hB
    cases hB'.symm.trans h₁
    exact ⟨_, hB', q, fun _ => sp', f₁⟩
  · have ne : r ≠ rid := fun c => by subst c; cases (update_self r _ s₀.records).symm.trans h₀
    exact m.new r B₀ ((update_of_ne ne _ s₀.records).symm.trans h₀) h₁
  · rw [value, if_neg fun c => by simpa using c rid ne, if_neg]
    rintro ⟨⟨r, nr, B₀, h₀, n⟩, -⟩
    obtain rfl := (kept.records _ _ nr h₀).1.eq (k.records _ _ ne hB).1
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
theorem onPage_lasts (c s book rid) (y : Prep.Page D.K) (p : rid ≠ D.old → y.o = o ∧ y.R.req.prog = D.P)
    (at' : about s c = some rid) : Lasts (side w ends want) (D.Φ o) (onPage c s book rid y) fun r =>
      ∃ y', r.2 = update book rid (some y') ∧ y'.o = y.o ∧ y'.R.req = y.R.req := by
  have join {t : Prop} [Decidable t] {y' : Prep.Page D.K} {k : Prep.Page D.K → Prep.Acts _ (Adv.Ans D.S.E c × D.S.Pages (D.h _))}
      {P} (hk : ∀ y'', y''.o = y'.o ∧ y''.R.req = y'.R.req → Lasts (side w ends want) (D.Φ o) (k y'') P) :
      Lasts (side w ends want) (D.Φ o) (if t then mends D.K D.L D.S.D.A s rid y' >>= k else pure y' >>= k) P :=
    .ite (fun _ => (mends_lasts w ends want s rid y').bind hk) fun _ => hk y' ⟨rfl, rfl⟩
  unfold onPage
  refine join fun y₁ ⟨o₁, q₁⟩ => ?_
  have here : (mix s (update book rid (some y₁))).records rid = some y₁.R := by simp [mix]
  refine ((play_lasts w ends want c _).leaves (leaves_via (adversary_req _ c _ here) _)).bind fun ⟨a, s'⟩ ⟨_, B', hB', q, st⟩ => ?_
  dsimp only at hB' st
  simp only [hB', Option.getD_some]
  refine (handed_lasts w ends want _ _ _ _ fun i n z out ec ps => .ite (fun _ => .pure trivial) fun _ => ?_).bind fun _ _ =>
    join fun y₂ ⟨o₂, q₂⟩ => .pure ⟨y₂, rfl, o₂.trans o₁, q₂.trans (q.trans q₁)⟩
  subst ec
  have go : ∃ r, s.stand i n = .going rid r := by
    simp only [about] at at'
    split at at'
    · cases at'; exact ⟨_, ‹_›⟩
    · cases at'
  obtain ⟨r, go⟩ := go
  exact draws_lasts w ends want s rid { y₁ with R := B' } fun ne =>
    ⟨o₁.trans (p ne).1, (q.trans q₁) ▸ (p ne).2, q ▸ st i n z r out rfl go ps⟩
end Data
end ExactSeeds.Joined.Proof.Carry.Paging
