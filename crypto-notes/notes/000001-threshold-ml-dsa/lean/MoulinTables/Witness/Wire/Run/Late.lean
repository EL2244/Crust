import MoulinTables.Witness.Wire.Run.Picks

/-! # Lists are served alike on messages: shifts, List, the verdict and Reclaim -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open MoulinCores (Chal)
open Honest (Guide Ext beside parties)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {V₀ : Vault p}
  {e : Name → Vec 5 Fq}

theorem _root_.MoulinCores.Wire.Witness.Run.Joint.bind' {α γ δ : Type} {S : γ → δ → Prop} {l : PMF α} {f : α → γ} {f' : α → PMF δ}
    (_ : Joint Eq l l) (h : ∀ a ∈ l.support, Joint S (.pure (f a)) (f' a)) : Joint S (l.map f) (l.bind f') :=
  (Joint.diag (Rel := fun a b => a = b ∧ a ∈ l.support) fun _ ha => ⟨rfl, ha⟩).bind fun _ _ x => x.1 ▸ h _ x.2
variable (H g key C C' V₀) in
/-- The two runs while lists are served. The secrets are those of `V₀`. -/
structure Tied (s : Book p × Vault p) (t : Tally R × Desk R × Vault p) : Prop where
  vault : t.2.2 = s.2
  secrets : s.2 = { V₀ with shifts := s.2.shifts }
  twin : Twin key C s.1 t.2.1
  book : t.1.book = s.1
  keyed : s.1.key = some key.pub
  told : ∀ G, Ext G s.2 → Told H g key G V₀ C C' s.1 t.1
variable (H g key C C' Q V₀ e) in
/-- One call gives one reply in both runs. -/
def Alike (x : Call p) : Prop := ∀ s t, Tied H g key C C' V₀ s t → Joint (fun r r' => r.1 = r'.1 ∧ Tied H g key C C' V₀ r.2 r'.2)
  (idealHost H key C C' Q (.inr x) s) (clerkHost H g key C C' Q e (.inr x) t)
theorem step_act {B : Book p} {k : Public} {F : Finset p.Party} (h : B.key = some k) (x : Call p) : Book.step C F Q x B = B.act C F Q k x := by
  simp only [Book.step, h]
/-- The related states, written out. -/
theorem alike_of {x : Call p} (h : ∀ (T : Tally R) ρ nm cm sh, let W : Desk R := ⟨{ T.book with records := ρ }, nm, cm⟩; let V := { V₀ with shifts := sh }
    Tied H g key C C' V₀ (T.book, V) (T, W, V) → Joint (fun r r' => r.1.1 = r'.1.1 ∧ Tied H g key C C' V₀ (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (beside H key) (T.book.act C C' Q key.pub x) V) (lawWith (wire H g key C C' Q) (clerk C C' Q e (.inr x) T) (W, V))) :
    Alike H g key C C' Q V₀ e x := by
  rintro ⟨B, V⟩ ⟨T, ⟨Wb, nm, cm⟩, V'⟩ t
  obtain rfl : V' = V := t.vault
  obtain rfl : T.book = B := t.book
  have a : V' = _ := t.secrets
  have b : Wb = _ := t.twin.book
  generalize V'.shifts = sh at a
  generalize Wb.records = ρ at b
  subst a b
  refine Joint.map _ _ ?_
  have k : T.book.key = _ := t.keyed
  simpa only [parties, step_act k] using h T ρ nm cm sh t
variable (H g key C C' Q V₀ e) in
/-- The same, from a book that meets `P`. -/
def AlikeIf (P : Book p → Prop) (x : Call p) : Prop := ∀ s t, Tied H g key C C' V₀ s t → P s.1 →
  Joint (fun r r' => r.1 = r'.1 ∧ Tied H g key C C' V₀ r.2 r'.2) (idealHost H key C C' Q (.inr x) s) (clerkHost H g key C C' Q e (.inr x) t)
theorem alike_if {P : Book p → Prop} {x : Call p} (h : ∀ (T : Tally R) ρ nm cm sh, let W : Desk R := ⟨{ T.book with records := ρ }, nm, cm⟩; let V := { V₀ with shifts := sh }
    Tied H g key C C' V₀ (T.book, V) (T, W, V) → P T.book → Joint (fun r r' => r.1.1 = r'.1.1 ∧ Tied H g key C C' V₀ (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (beside H key) (T.book.act C C' Q key.pub x) V) (lawWith (wire H g key C C' Q) (clerk C C' Q e (.inr x) T) (W, V))) :
    AlikeIf H g key C C' Q V₀ e P x := by
  rintro ⟨B, V⟩ ⟨T, ⟨Wb, nm, cm⟩, V'⟩ t w
  obtain rfl : V' = V := t.vault
  obtain rfl : T.book = B := t.book
  have a : V' = _ := t.secrets
  have b : Wb = _ := t.twin.book
  generalize V'.shifts = sh at a
  generalize Wb.records = ρ at b
  subst a b
  refine Joint.map _ _ ?_
  have k : T.book.key = _ := t.keyed
  simpa only [parties, step_act k] using h T ρ nm cm sh t w
theorem Twin.change {B B' : Book p} {ρ ρ' nm cm} (t : Twin key C B (⟨{ B with records := ρ }, nm, cm⟩ : Desk R)) (a : B'.committed = B.committed)
    (b : B'.key = B.key) (c : ∀ n, ρ' n = none ↔ B'.records n = none) : Twin key C B' (⟨{ B' with records := ρ' }, nm, cm⟩ : Desk R) :=
  ⟨rfl, c, t.named, a ▸ t.committed, b ▸ t.keyed⟩
theorem mailed_eq {G : Guide p} {W : Desk R} {B : Book p} (t : Twin key C B W) (k : B.key = some key.pub) (sh j l) (v : View p) :
    mailed g key C C' W { V₀ with shifts := sh } (j, l, chalsOf H key G v) = ⟨l, sentAt g C C' (jobOf R H key G V₀ v) j l⟩ := by
  have : W.setting (chalsOf H key G v) = (jobOf R H key G V₀ v).setting := by
    simp only [Desk.setting, t.named, jobOf, show W.book.key = _ from (congrArg Book.key t.book).trans k]; rfl
  simp only [mailed, jobAt, this]; cases l <;> rfl

theorem job_congr {G G' : Guide p} {v : View p} (h : chalsOf H key G v = chalsOf H key G' v) : jobOf R H key G V₀ v = jobOf R H key G' V₀ v := by
  simp only [jobOf, h]
theorem alike_plus (κ l i) : Alike H g key C C' Q V₀ e (.plus κ l i) := alike_of fun T ρ nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  show Joint _ _ (lawWith _ (relay' (.plus κ l i) >>= fun r => mirror C C' Q T none none (.plus κ l i) r.1) _)
  rw [lawWith_seq, wire_call H g key C C' Q (.plus κ l i) _ _ trivial, PMF.bind_map, step_act (by exact k)]
  simp only [Book.act, lawWith_map, vault, lawWith_call, PMF.bind_map]
  refine (Joint.same (Vault.answer key (.plus κ l i) _)).bind' fun a ha => ?_
  obtain ⟨x, y⟩ := plus_law ha
  simp only [comp_apply, Desk.note]
  rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k)]
  simp only [Book.act, lawWith_map, vault, lawWith_call, heard, plus_again y, PMF.pure_map]
  exact .pure ⟨rfl, rfl, x.1, t.twin, rfl, k, fun G z => t.told G (x.ext z)⟩

section Acts
variable {B : Book p} {F : Finset p.Party} {k : Public} {j : p.Party} {l : Listing p}
def Listable (B : Book p) (j : p.Party) (l : Listing p) : Prop :=
  l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
    B.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, B.mark j y = some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit
theorem Listable.lists (c : Listable B j l) : B.Lists j l :=
  ⟨⟨c.1, c.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩, c.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.1⟩
theorem list_no (c : ¬ Listable B j l) : B.act C F Q k (.list j l) = pure (none, B) := by rw [Book.act]; exact if_neg c
theorem list_wait (c : Listable B j l) (a : ¬ (B.listed j l).Agreed C l.base) : B.act C F Q k (.list j l) = pure (some none, B.listed j l) := by
  rw [Book.act]; exact (if_pos c).trans (if_neg a)
theorem list_done (c : Listable B j l) (a : (B.listed j l).Agreed C l.base) : B.act C F Q k (.list j l) = (fun κ => (some (some κ),
    { (B.listed j l).note l.coin { list := l, toss := κ } with signed := l.msg :: (B.listed j l).signed })) <$> vault (.complete l) := by
  rw [Book.act]; exact (if_pos c).trans (if_pos a)
end Acts

variable (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f)
include hp hR hC hf
theorem alike_list (j l) : Alike H g key C C' Q V₀ e (.list j l) := alike_of fun T ρ nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh } : Vault p)
  have je (G') : jobOf R H key G V₀ l.base = jobOf R H key G' V₀ l.base := job_congr (by simp [chalsOf, View.total])
  rw [clerk, lawWith_seq, wire_call H g key C C' Q (.list j l) _ _ trivial, PMF.bind_map, step_act (by exact k)]
  by_cases c : Listable T.book j l
  · by_cases a : (T.book.listed j l).Agreed C l.base
    · rw [list_done c a, list_done (by exact c) (by exact a)]
      simp only [lawWith_map, vault, lawWith_call, faint, Stays, beside, Vault.answer, Bool.false_eq_true, if_false, pure, PMF.pure_map, PMF.pure_bind,
        comp_apply, Desk.note, Option.map_some]
      have tw := t.twin.change (B' := { (T.book.listed j l).note l.coin { list := l, toss := V₀.coins l.coin } with signed := l.msg :: T.book.signed })
        (ρ' := update ρ l.coin (some { list := l, toss := 0 })) rfl rfl fun n => by
          simp only [note, update_apply]; split_ifs; exacts [by simp, t.twin.records n]
      erw [mailed_eq (g := g) (H := H) (C' := C') (V₀ := V₀) (G := G) tw k sh j (.list l) l.base]
      rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), list_done (by exact c) (by exact a)]
      have tt (G' hG') (T' : Tally R) (e : T' = { T.add j (some ⟨.list l, sentAt g C C' (jobOf R H key G V₀ l.base) j (.list l)⟩) with book := T'.book }) :=
        (t.told G' hG').complete (T' := T') c.lists (by rw [← je G']; exact e) hp hC hf.le a
      have hj : j ∈ l.signers \ C := mem_sdiff.2 ⟨c.lists.signs, ((t.told G hG).sound.honest j _ (by rw [c.lists.coin]; nofun)).1⟩
      have s := sum_list hp hR hC hf ((tt G hG (T.add j (some ⟨.list l, sentAt g C C' (jobOf R H key G V₀ l.base) j (.list l)⟩)) rfl).heard
        (v := l.base) a hj) rfl
      simp only [lawWith_map, vault, lawWith_call, heard, told, PMF.pure_map]
      erw [s]
      exact .pure ⟨rfl, rfl, rfl, tw, rfl, k, fun G' h' => tt G' h' _ rfl⟩
    · rw [list_wait c a, list_wait (by exact c) (by exact a)]
      simp only [lawWith_pure, PMF.pure_bind, comp_apply, Desk.note, Option.map_some]
      have tw := t.twin.change (B' := T.book.listed j l) (ρ' := ρ) rfl rfl t.twin.records
      erw [mailed_eq (g := g) (H := H) (C' := C') (V₀ := V₀) (G := G) tw k sh j (.list l) l.base]
      rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), list_wait (by exact c) (by exact a), lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, tw, rfl, k, fun G' h' => (t.told G' h').list c.lists (by rw [← je G']) a⟩
  · rw [list_no c, list_no (by exact c)]
    simp only [lawWith_pure, PMF.pure_bind, comp_apply, Desk.note, Option.map_none]
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), list_no (by exact c), lawWith_pure, PMF.pure_map]
    exact Joint.pure ⟨rfl, t⟩

omit hp hR hC hf in
theorem alike_reclaim (j n i) : Alike H g key C C' Q V₀ e (.reclaim j n i) := alike_of fun T ρ nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  have end' (W : Desk R) (hW : W.book.key = T.book.key) : lawWith (wire H g key C C' Q) (mirror C C' Q T none none (.reclaim j n i) ()) (W, { V₀ with shifts := sh }) =
      (lawWith (beside H key) (T.book.act C C' Q key.pub (.reclaim j n i)) { V₀ with shifts := sh }).map
        fun o => ((o.1.1, { T with book := o.1.2 }), W, o.2) := by rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ hW, step_act k]; rfl
  rw [clerk]
  cases ho : T.book.lists j n with
  | none =>
    have z : Desk.kitAt (⟨{ T.book with records := ρ }, nm, cm⟩ : Desk R) j n i = none := by simp [Desk.kitAt, ho]
    split_ifs
    all_goals
      try rw [lawWith_seq, wire_show, z, Option.elim_none, PMF.pure_bind]
      rw [end' _ rfl]
      simp only [Book.act, ho, lawWith_pure, PMF.pure_map]
      exact Joint.pure ⟨by trivial, t⟩
  | some o =>
    have z : Desk.kitAt (⟨{ T.book with records := ρ }, nm, cm⟩ : Desk R) j n i = if i < o.sent then some (position o.view i).kit else none := by
      simp only [Desk.kitAt, ho, Option.bind_some]
    by_cases c : j ∈ C' ∨ ∃ r ∈ T.book.records n, r.list = o.view.list ∧ r.passed = some i
    · rw [if_pos (by simpa using c), lawWith_seq, wire_show, z]
      by_cases lt : i < o.sent
      · obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh } : Vault p)
        have key' : (if j ∈ C' then 0 else T.seed n i j) = Named.accept C' {} (g (.kitKeys (position o.view i).kit)) j := by
          split_ifs with x
          · simp [Named.accept, Named.seeds, x]
          · obtain ⟨r, hr, rl, rp⟩ := c.resolve_left x
            obtain ⟨u, y⟩ := (t.told G hG).records n r hr
            have := y.seeds i (by rw [((t.told G hG).sound.records n r hr).2.2.2.2.2.2.2 i rp]; omega) j
              (rl ▸ ((t.told G hG).sound.called j _ ((t.told G hG).sound.opened j n o ho).1).1)
            rw [if_pos rp, rl] at this; exact this
        rw [if_pos lt, Option.elim_some, t.twin.named, if_pos key', step_act (by exact k)]
        simp only [Book.act, ho, lawWith_pure, PMF.pure_map, PMF.pure_bind, if_pos (show i < o.sent ∧ _ from ⟨lt, c⟩),
          if_pos (show i < o.sent ∧ _ from ⟨lt, Or.inl (mem_univ j)⟩)]
        rw [end' _ rfl]
        simp only [Book.act, ho, lawWith_pure, PMF.pure_map, if_pos (show i < o.sent ∧ _ from ⟨lt, c⟩)]
        exact Joint.pure ⟨by trivial, rfl, rfl, t.twin.change rfl rfl t.twin.records, rfl, k, fun G h => let f := Fades.reclaim (t.told G h).sound.toLocal ho c
          (t.told G h).same ((t.told G h).sound.fades f) rfl rfl (fun j n o x => (f.lists j n o x).1) rfl⟩
      · rw [if_neg lt, Option.elim_none, PMF.pure_bind, end' _ rfl]
        simp only [Book.act, ho, lawWith_pure, PMF.pure_map, if_neg (show ¬ (i < o.sent ∧ _) from fun x => lt x.1)]
        exact Joint.pure ⟨by trivial, t⟩
    · rw [if_neg (by simpa using c), end' _ rfl]
      simp only [Book.act, ho, lawWith_pure, PMF.pure_map, if_neg (show ¬ (i < o.sent ∧ _) from fun x => c x.2)]
      exact Joint.pure ⟨by trivial, t⟩

end MoulinTables.Wire.Witness
