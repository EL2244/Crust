import MoulinTables.Witness.Two.Wire.Run.Told

/-! # Lists are served alike on messages: shifts, List and Reclaim -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open MoulinCores (Chal)
open Honest (Guide Ext parties)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {V₀ : Vault p}
  {e : Name → Vec 5 Fq}

theorem joint_bind {α γ δ : Type} {S : γ → δ → Prop} {l : PMF α} {f : α → PMF γ} {f' : α → PMF δ} (h : ∀ a ∈ l.support, Joint S (f a) (f' a)) :
    Joint S (l.bind f) (l.bind f') :=
  (Joint.diag (Rel := fun a b => a = b ∧ a ∈ l.support) fun _ ha => ⟨rfl, ha⟩).bind fun _ _ x => x.1 ▸ h _ x.2
/-- The shifts of all positions whose bodies were sent are drawn. -/
def Drawn (B : Book p) (V : Vault p) : Prop := ∀ j n o, B.lists j n = some o → ∀ i < o.sent,
  i < o.view.list.positions.length ∧ V.shifts (o.view.toss, o.view.list, i) ≠ none
theorem Drawn.grow {B B' : Book p} {V V' : Vault p} (h : Drawn B V) (l : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) (a : Grows V V') :
    Drawn B' V' := fun j n o x i hi => by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h j n o (l j n o x) i hi).2
  exact ⟨(h j n o (l j n o x) i hi).1, by rw [a.2 _ _ hy]; nofun⟩
variable (H g key C C' V₀) in
/-- The two runs while lists are served. The secrets are those of `V₀`. -/
structure Tied (s : Book p × Vault p) (t : Tally R × Desk R × Vault p) : Prop where
  vault : t.2.2 = s.2
  secrets : s.2 = { V₀ with shifts := s.2.shifts }
  twin : Twin key C s.1 t.2.1
  book : t.1.book = s.1
  keyed : s.1.key = some key.pub
  drawn : Drawn s.1 s.2
  told : ∀ G, Ext G s.2 → Told H g key G V₀ C C' s.1 t.1
variable (H g key C C' Q V₀ e) in
/-- One call gives one reply in both runs. -/
def Alike (x : Call p) : Prop := ∀ s t, Tied H g key C C' V₀ s t → Joint (fun r r' => r.1 = r'.1 ∧ Tied H g key C C' V₀ r.2 r'.2)
  (idealHost H key C Q (.inr x) s) (clerkHost H g key C C' Q e (.inr x) t)
theorem step_act {B : Book p} {k : Public} {F : Finset p.Party} (h : B.key = some k) (x : Call p) : Book.step C F Q x B = B.act C F Q k x := by
  simp only [Book.step, h]
/-- The related states, written out. -/
theorem alike_of {x : Call p} (h : ∀ (T : Tally R) ρ π nm cm sh,
    let W : Desk R := ⟨{ T.book with records := ρ, passed := π }, nm, cm⟩; let V := { V₀ with shifts := sh }
    Tied H g key C C' V₀ (T.book, V) (T, W, V) → Joint (fun r r' => r.1.1 = r'.1.1 ∧ Tied H g key C C' V₀ (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (Honest.beside H key) (T.book.act C ∅ Q key.pub x) V) (lawWith (wire H g key C C' Q) (clerk C Q e (.inr x) T) (W, V))) :
    Alike H g key C C' Q V₀ e x := by
  rintro ⟨B, V⟩ ⟨T, ⟨Wb, nm, cm⟩, V'⟩ t
  obtain rfl : V' = V := t.vault
  obtain rfl : T.book = B := t.book
  have a : V' = _ := t.secrets
  have b : Wb = _ := t.twin.book
  generalize V'.shifts = sh at a
  generalize Wb.records = ρ, Wb.passed = π at b
  subst a b
  refine Joint.map _ _ ?_
  have k : T.book.key = _ := t.keyed
  simpa only [parties, step_act k] using h T ρ π nm cm sh t
variable (H g key C C' Q V₀ e) in
/-- The same, from a book that meets `P`. -/
def AlikeIf (P : Book p → Prop) (x : Call p) : Prop := ∀ s t, Tied H g key C C' V₀ s t → P s.1 →
  Joint (fun r r' => r.1 = r'.1 ∧ Tied H g key C C' V₀ r.2 r'.2) (idealHost H key C Q (.inr x) s) (clerkHost H g key C C' Q e (.inr x) t)
theorem alike_if {P : Book p → Prop} {x : Call p} (h : ∀ (T : Tally R) ρ π nm cm sh,
    let W : Desk R := ⟨{ T.book with records := ρ, passed := π }, nm, cm⟩; let V := { V₀ with shifts := sh }
    Tied H g key C C' V₀ (T.book, V) (T, W, V) → P T.book → Joint (fun r r' => r.1.1 = r'.1.1 ∧ Tied H g key C C' V₀ (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (Honest.beside H key) (T.book.act C ∅ Q key.pub x) V) (lawWith (wire H g key C C' Q) (clerk C Q e (.inr x) T) (W, V))) :
    AlikeIf H g key C C' Q V₀ e P x := by
  rintro ⟨B, V⟩ ⟨T, ⟨Wb, nm, cm⟩, V'⟩ t w
  obtain rfl : V' = V := t.vault
  obtain rfl : T.book = B := t.book
  have a : V' = _ := t.secrets
  have b : Wb = _ := t.twin.book
  generalize V'.shifts = sh at a
  generalize Wb.records = ρ, Wb.passed = π at b
  subst a b
  refine Joint.map _ _ ?_
  have k : T.book.key = _ := t.keyed
  simpa only [parties, step_act k] using h T ρ π nm cm sh t w
theorem Twin.change {B B' : Book p} {ρ ρ' π π' nm cm} (t : Twin key C B (⟨{ B with records := ρ, passed := π }, nm, cm⟩ : Desk R))
    (a : B'.committed = B.committed) (b : B'.key = B.key) (c : ∀ n, ρ' n = none ↔ B'.records n = none) :
    Twin key C B' (⟨{ B' with records := ρ', passed := π' }, nm, cm⟩ : Desk R) :=
  ⟨rfl, c, t.named, a ▸ t.committed, b ▸ t.keyed⟩
theorem mailed_eq {G : Guide p} {W : Desk R} {B : Book p} (t : Twin key C B W) (k : B.key = some key.pub) (sh j l) (v : View p) :
    sentAt g C C' (jobAt key W { V₀ with shifts := sh } (chalsOf H key G v) 0) j l = sentAt g C C' (jobOf R H key G V₀ v) j l := by
  have : W.setting (chalsOf H key G v) = (jobOf R H key G V₀ v).setting := by
    simp only [Desk.setting, t.named, jobOf, plainJob, show W.book.key = _ from (congrArg Book.key t.book).trans k]; rfl
  simp only [jobAt, this]; cases l <;> rfl
theorem job_congr {G G' : Guide p} {v : View p} (h : chalsOf H key G v = chalsOf H key G' v) : jobOf R H key G V₀ v = jobOf R H key G' V₀ v := by
  simp only [jobOf, h]

theorem alike_plus (κ l i) : Alike H g key C C' Q V₀ e (.plus κ l i) := alike_of fun T ρ π nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  show Joint _ _ (lawWith _ (relay' (.plus κ l i) >>= fun r => mirror C Q T (0, none) (.plus κ l i) r.1) _)
  rw [lawWith_seq, wire_quiet H g key C C' Q (.plus κ l i) _ _ trivial fun _ _ => rfl, PMF.bind_map, step_act (by exact k)]
  simp only [Book.act, lawWith_map, vault, lawWith_call, PMF.bind_map]
  refine joint_bind (l := Vault.answer key (.plus κ l i) _) fun a ha => ?_
  obtain ⟨x, y⟩ := plus_law ha
  simp only [comp_apply, Desk.note]
  rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k)]
  simp only [Book.act, lawWith_map, vault, lawWith_call, heard, plus_again y, PMF.pure_map]
  exact .pure ⟨rfl, rfl, x.1, t.twin, rfl, k, t.drawn.grow (fun _ _ _ => id) x, fun G z => t.told G (x.ext z)⟩

section Acts
variable {B : Book p} {F : Finset p.Party} {k : Public} {j : p.Party} {l : Listing p}
def Listable (B : Book p) (j : p.Party) (l : Listing p) : Prop := let names := l.positions.map (·.attempt)
  l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ names ≠ [] ∧ names.length ≤ 16 ∧ names.Nodup ∧ B.mark j (.coin l.coin) = some .free ∧
    ∀ x ∈ l.positions, x.kit = x.attempt ∧ B.mark j (.attempt x.attempt) = some .free ∧ B.took j x.attempt = x.commit
theorem Listable.formed (c : Listable B j l) : Formed l := ⟨c.1, c.2.1, by simpa using c.2.2.2.2.1, c.2.2.2.2.2.1, fun x z => (c.2.2.2.2.2.2.2 x z).1⟩
theorem list_no (c : ¬ Listable B j l) : B.act C F Q k (.list j l) = pure (none, B) := by rw [Book.act]; exact if_neg c
theorem list_yes (c : Listable B j l) : B.act C F Q k (.list j l) = if (B.listing j l).Agreed C { list := l } then (fun κ => (some (some κ),
    { (B.listing j l).note l.coin { list := l, toss := κ } with signed := l.msg :: (B.listing j l).signed })) <$> vault (.complete l)
    else pure (some none, B.listing j l) := by
  rw [Book.act]; refine (if_pos c).trans ?_
  generalize hB : Book.send _ j l.coin _ = B'
  obtain rfl : B' = B.listing j l := by rw [← hB]; unfold Book.listing; congr!
  rfl
theorem drawn_listing {V : Vault p} (h : Drawn B V) : Drawn (B.listing j l) V := fun i n o x => by
  rw [listing, send_lists] at x
  split_ifs at x
  exacts [Option.some.inj x ▸ fun _ hi => absurd hi (Nat.not_lt_zero _), h i n o x]
end Acts

variable (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f)
include hp hR hC hf
theorem alike_list (j l) : Alike H g key C C' Q V₀ e (.list j l) := alike_of fun T ρ π nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh } : Vault p)
  have je (G') : jobOf R H key G V₀ { list := l } = jobOf R H key G' V₀ { list := l } := job_congr (by simp [chalsOf])
  rw [clerk, lawWith_seq, wire_call H g key C C' Q (.list j l) _ _ trivial, PMF.bind_bind, step_act (by exact k)]
  by_cases c : Listable T.book j l
  · obtain ⟨c₁, c₂, c₃⟩ : j ∈ l.signers ∧ T.book.mark j (.coin l.coin) = some .free ∧
        ∀ x ∈ l.positions, T.book.mark j (.attempt x.attempt) = some .free := ⟨c.2.2.1, c.2.2.2.2.2.2.1, fun x z => (c.2.2.2.2.2.2.2 x z).2.1⟩
    rw [list_yes c, list_yes (by exact c)]
    by_cases a : (T.book.listing j l).Agreed C { list := l }
    · rw [if_pos a, if_pos (by exact a)]
      simp only [lawWith_map, vault, lawWith_call, faint, Stays, Honest.beside, Vault.answer, Bool.false_eq_true, if_false, pure, PMF.pure_map,
        PMF.pure_bind, Desk.note, Option.elim_some, Desk.picks]
      have tw := t.twin.change (B' := { (T.book.listing j l).note l.coin { list := l, toss := V₀.coins l.coin } with signed := l.msg :: T.book.signed })
        (ρ' := update ρ l.coin (some { list := l, toss := 0 })) (π' := π) rfl rfl fun n => by
          simp only [note, update_apply]; split_ifs; exacts [by simp, t.twin.records n]
      erw [lawWith_pure, PMF.pure_map, PMF.pure_bind, mailed_eq (g := g) (H := H) (C' := C') (V₀ := V₀) (G := G) tw k sh j (.list l) { list := l }]
      rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), list_yes (by exact c), if_pos (by exact a)]
      have tt (G' hG') (T' : Tally R)
          (e : T' = { T.add j (some ⟨.list l, sentAt g C C' (jobOf R H key G V₀ { list := l }) j (.list l)⟩) with book := T'.book }) :=
        (t.told G' hG').complete (T' := T') c.formed c₁ c₂ c₃ (by rw [← je G']; exact e) hp hC hf.le a
      have hj : j ∈ l.signers \ C := mem_sdiff.2 ⟨c₁, (t.told G hG).sound.honest j _ (by rw [c₂]; nofun)⟩
      have s := sum_list hp hR hC hf ((tt G hG (T.add j (some ⟨.list l, sentAt g C C' (jobOf R H key G V₀ { list := l }) j (.list l)⟩)) rfl).heard
        (v := { list := l }) a hj) rfl
      simp only [lawWith_map, vault, lawWith_call, heard, told, PMF.pure_map]
      erw [s]
      exact .pure ⟨rfl, rfl, rfl, tw, rfl, k, drawn_listing t.drawn, fun G' h' => tt G' h' _ rfl⟩
    · rw [if_neg a, if_neg (by exact a)]
      simp only [lawWith_pure, PMF.pure_bind, Desk.note, Option.elim_some, Desk.picks, PMF.pure_map]
      have tw := t.twin.change (B' := T.book.listing j l) (ρ' := ρ) (π' := π) rfl rfl t.twin.records
      erw [mailed_eq (g := g) (H := H) (C' := C') (V₀ := V₀) (G := G) tw k sh j (.list l) { list := l }]
      rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), list_yes (by exact c), if_neg (by exact a), lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, tw, rfl, k, drawn_listing t.drawn, fun G' h' => (t.told G' h').list c.formed c₁ c₂ c₃ (by rw [← je G']) a⟩
  · rw [list_no c, list_no (by exact c)]
    simp only [lawWith_pure, PMF.pure_bind, Desk.note, Option.elim_none]
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), list_no (by exact c), lawWith_pure, PMF.pure_map]
    exact Joint.pure ⟨rfl, t⟩

omit hp hR hC hf in
theorem alike_reclaim (j n i) : Alike H g key C C' Q V₀ e (.reclaim j n i) := alike_of fun T ρ π nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  have end' (W : Desk R) (hW : W.book.key = T.book.key) : lawWith (wire H g key C C' Q) (mirror C Q T (0, none) (.reclaim j n i) ()) (W, { V₀ with shifts := sh }) =
      (lawWith (Honest.beside H key) (T.book.act C ∅ Q key.pub (.reclaim j n i)) { V₀ with shifts := sh }).map
        fun o => ((o.1.1, { T with book := o.1.2 }), W, o.2) := by rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ hW, step_act k]; rfl
  rw [clerk]
  cases ho : T.book.lists j n with
  | none =>
    simp only [Option.filter_none]
    rw [end' _ rfl]
    simp only [Book.act, ho, lawWith_pure, PMF.pure_map]
    exact Joint.pure ⟨by trivial, t⟩
  | some o =>
    obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh } : Vault p)
    have z : Desk.sentAt (⟨{ T.book with records := ρ, passed := π }, nm, cm⟩ : Desk R) j n i = if i < o.sent then some (attemptAt o.view i) else none := by
      simp only [Desk.sentAt, ho, Option.bind_some]
    by_cases c : attemptAt o.view i ∈ T.book.passed
    · rw [Option.filter_some, if_pos (by simpa using c)]
      dsimp only
      rw [lawWith_seq, wire_show, z]
      by_cases lt : i < o.sent ∧ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ T.book.passed
      · have key' : T.keys (attemptAt o.view i) j = Named.bunch C C' {} (hiddenAt g (attemptAt o.view i)) (attemptAt o.view i) j true := by
          obtain ⟨m, r, u, hr, r₁, r₂, r₃⟩ := (t.told G hG).sound.passed _ c
          rw [((t.told G hG).records m r hr).keys u (by omega) _ r₃ j, decide_eq_true ⟨r₁, r₂⟩]; rfl
        rw [if_pos lt.1, Option.elim_some, t.twin.named, if_pos key', step_act (by exact k)]
        simp only [Book.act, ho, lawWith_pure, PMF.pure_map, PMF.pure_bind, if_pos (show i < o.sent ∧ _ from ⟨lt.1, Or.inr lt.2⟩),
          if_pos (show i < o.sent ∧ _ from ⟨lt.1, Or.inl (mem_univ j)⟩)]
        rw [end' _ rfl]
        simp only [Book.act, ho, lawWith_pure, PMF.pure_map, if_pos (show i < o.sent ∧ _ from ⟨lt.1, Or.inr lt.2⟩)]
        exact Joint.pure ⟨by trivial, rfl, rfl, t.twin.change rfl rfl t.twin.records, rfl, k, t.drawn.grow (fun _ _ _ => leave_lists _) (.refl _),
          fun G h => (t.told G h).same ((t.told G h).sound.reclaim ho (.inr lt.2)) ((t.told G h).views.leave ..) rfl rfl rfl
            (fun _ _ _ => leave_lists _) rfl⟩
      · have nl : ¬ i < o.sent := fun x => lt ⟨x, by
          have lp := (t.drawn j n o ho i x).1
          exact ⟨_, List.getElem?_eq_getElem lp, by simpa [attemptAt, List.getD, lp] using c⟩⟩
        rw [if_neg nl, Option.elim_none, PMF.pure_bind, end' _ rfl]
        simp only [Book.act, ho, lawWith_pure, PMF.pure_map, if_neg (show ¬ (i < o.sent ∧ _) from fun x => nl x.1)]
        exact Joint.pure ⟨by trivial, t⟩
    · rw [Option.filter_some, if_neg (by simpa using c)]
      dsimp only
      rw [end' _ rfl]
      have no : ¬ (i < o.sent ∧ (j ∈ (∅ : Finset p.Party) ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ T.book.passed)) := fun x =>
        x.2.elim (by simp) fun ⟨y, a, b⟩ => c (by simpa [attemptAt, List.getD, Option.mem_def.1 a] using b)
      simp only [Book.act, ho, lawWith_pure, PMF.pure_map, if_neg no]
      exact Joint.pure ⟨by trivial, t⟩

end MoulinTables.Two.Wire.Witness
