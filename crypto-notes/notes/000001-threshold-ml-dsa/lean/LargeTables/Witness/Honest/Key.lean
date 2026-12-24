import LargeTables.Witness.Honest.KeyLists
import LargeTables.Witness.Honest.KeyGame

/-! # Key generation can end with any short key that passes its test -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame Over Over.Bad

/-- The lists 2 to 4. -/
theorem lists_end {p : Profile} {F : Frame p} {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {H g k} {C' : Finset p.Party} {N : ℕ} {E : Ports F Q A Z β B}
    {h : (z : Q) → τ → PMF (A z × τ)} {key : KeyOnly.Key} {ν} {s : F.Home} {u : τ} [Nonempty p.Party] {o₁ o₂ : p.Party → F.setting.Outs} {y : p.Party → F.Entries}
    (hd : s.desk = { book := { made := Set.univ } }) (sp : ¬ s.split) (f₂ : ∀ j, Entries.at y (.inl j) = y j)
    (f₃ : ∀ j, Entries.at (fun l => thirdList (o₁ l)) (.inl j) = thirdList (o₁ j))
    (f₄ : ∀ j, Entries.at (fun l => fourthList (o₂ l) key.1.2 l) (.inl j) = fourthList (o₂ j) key.1.2 j) {v₁ g₁ g₂} (pass : Frame.Passes (slotsOfList y) (opened v₁))
    (shows : ((seedOf (slotsOfList fun l => thirdList (o₁ l)), key.1.2), imageOf (slotsOfList fun l => fourthList (o₂ l) key.1.2 l)) = key.pub) :
    let l : F.Label := ⟨2, g₁, some g₂, [v₁]⟩
    ∃ r ∈ (lawWith (stepOn H g k C' N E h false key ν) (do
        let m₃ ← listOn β B (sent k l y); let M : Option Mat ← turned β B .matrix
        let m₄ ← listOn β B m₃; let _ ← listOn β B m₄
        pure (g₁, (seedOf fun a => Entries.at (pointsOf m₃) (.inr a), M.getD 0), imageOf fun a => Entries.at (pointsOf m₄) (.inr a)))
        ({ s with stage := fun j => .listed l (o₁ j) (o₂ j) (y j) }, u)).support, r.1 = (g₁, key.pub) ∧ r.2.1 = { s with
          seeded := True, stage := fun _ => .stored (some g₁)
          desk := { book := { made := Set.univ, key := some key.pub }, mine := fun j => { key := keyOf (o₁ j) (o₂ j) } } } ∧ r.2.2 = u := by
  intro l
  refine ⟨((g₁, key.pub), _, u), ?_, rfl, rfl, rfl⟩
  refine mem_lawWith_seq.2 ⟨_, take_second (fun _ => rfl) f₂ rfl pass, ?_⟩
  refine mem_lawWith_seq.2 ⟨(some key.1.2, _, u), mem_turned.2 (mem_lawWith_pure.2 (by rw [if_pos trivial])), ?_⟩
  refine mem_lawWith_seq.2 ⟨_, take_third (fun _ => rfl) f₃ rfl, ?_⟩
  refine mem_lawWith_seq.2 ⟨_, take_fourth (key := key) (c := key.pub) (l := after (after l y) fun l => thirdList (o₁ l)) (o₁ := o₁) (o₂ := o₂)
    (s := { s with seeded := True, stage := fun j => .listed (after (after l y) fun l => thirdList (o₁ l)) (o₁ j) (o₂ j) (fourthList (o₂ j) key.1.2 j) }) (fun _ => rfl) f₄ rfl (by simp only [hd]) sp shows,
    mem_lawWith_pure.2 ?_⟩
  simp only [hd, points_sent, Option.getD_some, ← shows]
  rfl

theorem partKey : PartKey := by
  intro p F X C' Q Z β A B E K allowed W N H g k ν key ok al₀ al₁ ne fine
  haveI : Nonempty p.Party := Fintype.card_pos_iff.1 (by have h : 2 * F.setting.f' + 1 ≤ Fintype.card p.Party := ok.frame.engine.holders; omega)
  obtain ⟨w₁, st₁, a⟩ := exists_first ok.frame fine (X .first)
  obtain ⟨a₀, b₀⟩ := W.batch .first (F.firstBatch.program (X .first)) w₁ ∅ _ _ rfl al₀ (notMem_empty _) (given_first _) st₁
  obtain ⟨out₁, e₁⟩ : ∃ x, x = (F.firstBatch.program (X .first)).outs C' ((F.firstBatch.program (X .first)).last w₁) 0 := ⟨_, rfl⟩
  obtain ⟨o, eo⟩ : ∃ x, x = opened fun z => Entries.at (fun l => firstList (out₁ l)) (.inr z) := ⟨_, rfl⟩
  obtain ⟨P₂, eP⟩ : ∃ x, x = (F.secondBatch (W.last 0) o).program (X (.second (W.last 0) o)) := ⟨_, rfl⟩
  obtain ⟨out₂, e₂⟩ : ∃ x, x = P₂.outs C' (P₂.last (secondStart P₂)) 0 := ⟨_, rfl⟩
  let f : F.setting.Func := { made := fun x => if x = W.last 0 then some out₁ else some out₂ }
  have m₁ : f.made (W.last 0) = some out₁ := if_pos rfl
  have m₂ : f.made (W.last 1) = some out₂ := if_neg ne
  have u₁ := outs_eq m₁; have u₂ := outs_eq m₂
  have h₁ := e₁ ▸ m₁; have h₂ := m₂; rw [e₂, eP] at h₂
  have ho : o = opened (slotsOfList fun l => firstList (f.outs l (W.last 0))) := by simp only [u₁]; exact eo
  obtain ⟨gv₂, st₂⟩ := starts_second ok h₁ a o (X (.second (W.last 0) o)) (mem := fun j => update (fun _ _ _ => none) (W.last 0) (out₁ j))
    fun j => by rw [u₁, update_self]
  obtain ⟨a₁, b₁⟩ := W.batch (.second (W.last 0) o) ((F.secondBatch (W.last 0) o).program (X (.second (W.last 0) o))) _ (insert 0 ∅) _ _ rfl al₁ (show (1 : Fin 4) ∉ _ by decide) gv₂ st₂
  have hw := st₂.begins (Rules.sane_second ok.frame _ o _)
  have z₂ : (∀ t b, (secondStart ((F.secondBatch (W.last 0) o).program (X (.second (W.last 0) o)))).1 .res (.r t b) = 0) ∧
    ∀ i, (secondStart ((F.secondBatch (W.last 0) o).program (X (.second (W.last 0) o)))).1 .bit (.maskBit i) = 0 := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have f₁ := HasE.points ok.frame (has_first ok h₁)
  have f₂ := HasE.points ok.frame (has_second ok h₁ h₂ (k (.weights (W.last 1))))
  have f₃ := HasE.points ok.frame (has_third ok h₁)
  have f₄ := HasE.points ok.frame (has_fourth ok h₂ key.1.2)
  have top (i) : o.number i ≠ 2 ^ 64 - 1 := by
    have : o.number i ≤ cap i := ho ▸ number_le ok h₁ a fine i
    cases i <;> simp only [cap] at this <;> omega
  have pass := passes_second ok h₁ a fine ho hw z₂ h₂ (k (.weights (W.last 1)))
  have shows := shows_key ok h₁ a fine ho hw z₂ h₂
  have kept := stored_points ok h₁ a fine ho hw z₂ h₂
  simp only [u₁, u₂] at f₁ f₂ f₃ f₄ pass shows kept
  refine ⟨a₀, a₁, fun j => update (update (fun _ _ _ => none) (W.last 0) (out₁ j)) (W.last 1) (out₂ j), fun aid u x₀ x₁ st => ?_⟩
  obtain ⟨r₁, hr₁, gd₁, l₁, s₁, res₁⟩ := b₀ aid u 0 x₀ st
  rw [← e₁] at s₁ res₁
  obtain ⟨r₂, hr₂, gd₂, l₂, s₂, res₂⟩ := b₁ aid r₁.2 1 x₁ s₁
  rw [← eP] at s₂ res₂; rw [← e₂] at s₂ res₂
  have c₁ := batch_lifts (H := H) (g := g) (k := k) (C' := C') (N := N) (dealer := false) (key := key) (ν := ν) (s := {}) (next := fun _ => .joined)
    (fun _ => rfl) (fun _ => rfl) nofun hr₁ gd₁ (collect_first (fun j => ⟨rfl, by simp [started]⟩) res₁)
  have c₂ := take_first (H := H) (g := g) (k := k) (C' := C') (N := N) (E := E) (h := W.h) (key := key) (ν := ν) (u := r₁.2)
    (s := { started {} .first 1 fun _ => .joined with stage := fun j => .listed { number := 1, first := W.last 0 } (out₁ j) (fun _ _ => none) (firstList (out₁ j)) })
    (fun _ => rfl) f₁ rfl (eo ▸ top)
  rw [← eo] at c₂
  have c₃ := batch_lifts (H := H) (g := g) (k := k) (C' := C') (N := N) (dealer := false) (key := key) (ν := ν) (o := .second (W.last 0) o) (n := 1)
    (s := { started {} .first 1 fun _ => .joined with stage := fun j => .opened (after { number := 1, first := W.last 0 } fun l => firstList (out₁ l)) (out₁ j) o })
    (next := fun j => .second (after { number := 1, first := W.last 0 } fun l => firstList (out₁ l)) (out₁ j))
    (fun _ => rfl) (fun _ => by simp [Stage.next, after]) nofun hr₂ gd₂ (collect_second (g₁ := W.last 0) (o := o) (fun j => ⟨rfl, by simp [started]⟩) res₂)
  rw [l₁] at c₁
  generalize hs : started _ (.second (W.last 0) o) (1 + 1) _ = s₃ at c₃
  have k₃ : s₃.desk = { book := { made := Set.univ } } ∧ (∀ j, s₃.salts j = 2) ∧ ¬ s₃.split := hs ▸ ⟨rfl, fun _ => rfl, not_false⟩
  obtain ⟨r, hr, e, ky, eu⟩ := lists_end (H := H) (g := g) (k := k) (C' := C') (N := N) (E := E) (h := W.h) (ν := ν) (u := r₂.2) (s := s₃) k₃.1 k₃.2.2 f₂ f₃ f₄
    (v₁ := fun z => Entries.at (fun l => firstList (out₁ l)) (.inr z)) (g₁ := W.last 0) (g₂ := W.last 1) (eo ▸ pass) shows
  refine ⟨r, ?_, e, ⟨by rw [ky]; simp only [kept], by rw [ky]; exact ⟨fun j => ⟨rfl, k₃.2.1 j⟩, k₃.2.2⟩, fun e j => ?_⟩, by rw [eu, show ({0, 1} : Finset (Fin 4)) = insert 1 (insert 0 ∅) by decide]; exact s₂⟩
  · refine mem_lawWith_seq.2 ⟨_, c₁, ?_⟩
    refine mem_lawWith_seq.2 ⟨_, c₂, ?_⟩
    refine mem_lawWith_seq.2 ⟨_, by rw [points_sent, ← eo]; exact c₃, ?_⟩
    exact hr
  have out : (F.firstBatch.program (X .first)).output .long (.equal e) := ⟨_, rfl, rfl⟩
  have used : ((F.firstBatch.program (X .first)).shape .long (.equal e)).used = univ := (used_all ok.frame .long).2
  simp only [update_of_ne ne.symm, update_self, e₁, Program.outs, out, if_true, used, a.equal]
  simp [coefficient]

end LargeTables.Witness.Honest
