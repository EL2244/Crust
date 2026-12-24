import Moulin.Proof.Engine.TossShape
import Moulin.Proof.Engine.TossTidyLot
import Moulin.Proof.Engine.TossTidyMove
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w w' : World G}

theorem Task.left_sub {t : Task G} {e : Echo} (h : e ∈ t.left) : e ≠ .final ∧ e ≠ .one := by
  simp only [Task.left] at h; rcases h with rfl | rfl | ⟨rfl, -⟩ <;> simp
theorem Task.left_four {t : Task G} (h : Echo.four ∈ t.left) : t.to.isSome := by
  simpa [Task.left] using h
theorem option_mem_filter {α : Type} {p : α → Bool} {o : Option α} {a : α} : a ∈ o.filter p ↔ a ∈ o ∧ p a = true := by
  cases o with
  | none => simp [Option.filter]
  | some b =>
    simp only [Option.filter, Option.mem_def]
    split <;> simp_all <;> rintro rfl <;> simp_all
theorem not_stops (a : Run G) (kept : Kept G) : ¬ (real (F := F) ρ s).stops a kept := id

theorem World.Tidy.started (h : w.Tidy ρ) {j : Party G} {t : Task G} {x : FirstDraws G} {y} (hs : w.Starts ρ j t)
    (hy : Next ((real (F := F) ρ s).steps ρ s w.runs.length j t x).run y)
    (hS : ((w.push (.fresh j t x)).after (real (F := F) ρ s) w.runs.length (.fresh j t x) y).2.Sane ρ) :
    ((w.push (.fresh j t x)).after (real (F := F) ρ s) w.runs.length (.fresh j t x) y).2.Tidy ρ := by
  have hj : j ∈ t.old ∪ t.new := (Finset.mem_sdiff.1 hs.2.1).1
  have hsh := shaped_steps (F := F) ρ s w.runs.length x (h.ok t hs.1) hj
  have hR := getElem?_set_push w.runs (Run.fresh j t x)
  rcases y with (_ | kept) | ⟨m, k⟩
  · exact h.put (τs := []) (hR _) rfl hS (by simp) (by simp) (fun e k hw => by simp at hw)
      (fun hl => by simp [Run.fresh] at hl) (by simp) (by simp) (by simp)
  · simp only [World.after, if_neg (not_stops (F := F) (ρ := ρ) (s := s) _ _)] at hS ⊢
    exact h.put (τs := [⟨j, .final, (t, []), 0, none⟩]) (hR _) rfl hS (by simp [Run.fresh]) (by simp)
      (fun e k hw => by simp at hw) (fun hl => by simp [Run.fresh] at hl) (by simp) (by simp) (by simp)
  · obtain ⟨left, hl, hW, -, -⟩ := hsh.next hy
    have he : m.echo = none := by
      cases h' : m.echo with
      | none => rfl
      | some e' =>
        exfalso
        by_cases h1 : e' = .one
        · subst h1; exact absurd (hW.one.1 h') (by decide)
        · have := (hW.late e' h').2 h1; omega
    refine h.put (τs := []) (hR _) (by simp [World.after, World.push, he]) hS (by simp) (by simp) ?_
      (fun hl => by simp [Run.fresh] at hl) (by simp) (by simp) (by simp)
    intro e k' hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨left, hl, hW, fun h4 => by simp [he] at h4, fun τ hτ _ hd hm => ?_, fun e' he' => by simp [he] at he'⟩
    have hg := (Task.left_sub (hl hm)).1
    have hlen := h.length τ (by simpa using hτ) hg
    have hne : τ.dg.2 ≠ [] := by
      intro h0; rw [h0] at hlen; split at hlen <;> simp at hlen
    have := congrArg (fun d : Digest G => d.2) hd
    simp only [Digest.rid, Run.fresh, List.getLast?_nil, Option.toList] at this
    cases h2 : τ.dg.2.getLast? with
    | none => exact hne (List.getLast?_eq_none_iff.1 h2)
    | some r => rw [h2] at this; simp at this

theorem World.Tidy.replied (h : w.Tidy ρ) {c : ℕ} {a : Run G} {e : Option Echo} {k : Got G → Steps G (Kept G)}
    {r : Common G} {held off g w₁ y} (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : w.Admits c a e r)
    (hf : if e = some .four then w.Fourth a.dg g w₁ else g = 0 ∧ w₁ = w)
    (hy : Next (k (w₁.got (real (F := F) ρ s) a e r held off g)).run y)
    (hS : (w₁.after (real (F := F) ρ s) c (w₁.heard (real (F := F) ρ s) a e r off) y).2.Sane ρ) :
    (w₁.after (real (F := F) ρ s) c (w₁.heard (real (F := F) ρ s) a e r off) y).2.Tidy ρ := by
  obtain ⟨hr₁, ht₁, hS₁⟩ : w₁.runs = w.runs ∧ w₁.tags = w.tags ∧ w₁.Sane ρ := by
    split at hf
    · refine ⟨?_, ?_, h.sane.fourth hf⟩ <;> rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    · obtain ⟨-, rfl⟩ := hf; exact ⟨rfl, rfl, h.sane⟩
  have h₁ : w₁.Tidy ρ := h.of_map (f := id) hr₁ hS₁ (by simp [ht₁]) fun _ => ⟨rfl, rfl, rfl⟩
  have ha₁ : w₁.runs[c]? = some a := hr₁ ▸ ha
  have hm₁ := List.mem_of_getElem? ha₁
  obtain ⟨left, hl, hW, -, hT, -⟩ := h₁.waits a hm₁ e k hw
  have hL : 2 ≤ a.dg.2.length + 1 → w₁.Tests a.party .one (Digest.rid (a.dg.1, r :: a.dg.2)) := by
    intro h2
    have hne : a.dg.2 ≠ [] := by intro h0; rw [h0] at h2; simp at h2
    rw [Digest.rid_cons _ _ _ hne]
    show w₁.Tests a.party .one a.dg.rid
    by_cases h1 : a.dg.2.length = 1
    · have he1 : e = some .one := hW.one.2 h1
      have ht := hr.2 .one (by simp [he1])
      rw [Digest.rid_one h1]
      exact ht.mono fun τ hτ => ht₁ ▸ hτ
    · exact h₁.late a hm₁ (by omega)
  rcases y with (_ | kept) | ⟨m, k'⟩
  · exact h₁.put (τs := []) (getElem?_set_eq ha₁ _) rfl hS (by simp) (by simp) (fun e k hw => by simp at hw) hL
      (by simp) (by simp) (by simp)
  · simp only [World.after, if_neg (not_stops (F := F) (ρ := ρ) (s := s) _ _)] at hS ⊢
    exact h₁.put (getElem?_set_eq ha₁ _) rfl hS (by simp) (by simp) (fun e k hw => by simp at hw) hL
      (by simp) (by simp) (by simp)
  obtain ⟨left', hl', hW', hout, -⟩ := (hW.steps _).next hy
  have hlt : left' ⊆ a.dg.1.left := hl'.trans hl
  have mem : ∀ τ ∈ (m.echo.filter fun e => decide (a.party ∈ e.senders a.dg.1)).toList.map fun e =>
      (⟨a.party, e, (a.dg.1, r :: a.dg.2), m.dealing, m.coin⟩ : Tag G), ∃ e'' ∈ m.echo,
      τ = ⟨a.party, e'', (a.dg.1, r :: a.dg.2), m.dealing, m.coin⟩ := by
    intro τ hτ
    simp only [List.mem_map, Option.mem_toList] at hτ
    obtain ⟨e'', he'', rfl⟩ := hτ
    exact ⟨e'', (option_mem_filter.1 he'').1, rfl⟩
  refine h₁.put (getElem?_set_eq ha₁ _) rfl hS (fun τ hτ => ?_) ?_ ?_ hL (fun τ hτ hg => ?_) (fun τ hτ hg τ' hτ' hs hec hd => ?_)
    (fun _ _ _ => List.cons_ne_nil _ _)
  · obtain ⟨e'', -, rfl⟩ := mem τ hτ; exact ⟨rfl, rfl⟩
  · rw [List.length_map]; cases Option.filter _ m.echo <;> simp
  · intro e0 k0 hw0
    simp only [Option.some.injEq, Prod.mk.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    refine ⟨left', hlt, hW', fun h4 => Task.left_four (hl (hout .four (by simp [h4]) (by intro h; cases h)).1), fun τ hτ hs hd hm => ?_,
      fun e'' he'' hsnd => ⟨⟨a.party, e'', (a.dg.1, r :: a.dg.2), m.dealing, m.coin⟩, ?_, rfl⟩⟩
    · rcases List.mem_append.1 hτ with hτ | hτ
      · obtain ⟨e'', he'', rfl⟩ := mem τ hτ
        by_cases h1 : e'' = .one
        · exact (Task.left_sub (hlt hm)).2 h1
        · exact (hout e'' he'' h1).2 hm
      · have hg : τ.echo ≠ .final := (Task.left_sub (hlt hm)).1
        by_cases h0 : a.dg.2 = []
        · obtain ⟨c₁, b₁, r₁, hc₁, hbs, -, hsuf, hr₁', -, hn₁, -⟩ := h₁.run_of_tag hτ hg
          have hrr : τ.dg.2.getLast? = some r := by
            rw [← Digest.getLast_rid, hd]; simp [Digest.rid, World.heard, h0]
          rw [hrr] at hr₁'; cases hr₁'
          have hcc : c₁ = c := by
            have hs' : τ.party = a.party := hs
            rw [hs', (hr.1 h0).1] at hn₁; exact (Sum.inl.inj hn₁).symm
          subst hcc
          rw [ha₁] at hc₁; cases hc₁
          rw [h0] at hsuf
          rw [List.suffix_nil.1 hsuf] at hrr; simp at hrr
        · exact hT τ hτ hs (hd.trans (Digest.rid_cons _ _ _ h0)) (hl' hm)
    · refine List.mem_map.2 ⟨e'', ?_, rfl⟩
      simp only [Option.mem_toList]
      exact option_mem_filter.2 ⟨he'', by simpa using hsnd⟩
  · obtain ⟨e'', he'', rfl⟩ := mem τ hτ
    show if e'' = .one then a.dg.2.length + 1 = 1 else 2 ≤ a.dg.2.length + 1
    split
    · rename_i h1; exact hW'.one.1 (by rw [← h1]; exact he'')
    · rename_i h1; exact (hW'.late e'' he'').2 h1
  · obtain ⟨e'', he'', rfl⟩ := mem τ hτ
    by_cases h1 : e'' = .one
    · have hn : a.dg.2.length + 1 = 1 := hW'.one.1 (by rw [← h1]; exact he'')
      have h0 : a.dg.2 = [] := List.length_eq_zero_iff.1 (by omega)
      have hg' : τ'.echo ≠ .final := by rw [hec]; exact hg
      have hl1 := h₁.length τ' hτ' hg'
      rw [if_pos (hec.trans h1)] at hl1
      rw [← Digest.rid_one hl1, hd]
      exact Digest.rid_one (by simp [World.heard, h0])
    · have h2 : 2 ≤ a.dg.2.length + 1 := (hW'.late e'' he'').2 h1
      have h0 : a.dg.2 ≠ [] := by intro h0; rw [h0] at h2; simp at h2
      exact absurd (hec ▸ (hout e'' he'' h1).1) (hT τ' hτ' hs (hd.trans (Digest.rid_cons _ _ _ h0)))

theorem World.Tidy.moves' {x : Move F} (h : w.Tidy ρ) (hm : Moves ρ s (real ρ s) x w w') : w'.Tidy ρ := by
  have hS := h.sane.moves hm
  cases hm with
  | stay => exact h
  | start hs _ hy => exact h.started hs hy hS
  | reply ha hw hr hf hy => exact h.replied ha hw hr hf hy hS
  | refuse ha _ => exact h.drop ha hS
  | audit ha _ => exact h.drop ha hS
  | four _ _ _ hf => exact h.fourth hf hS
  | pass _ _ _ _ _ => exact h.of_map (f := id) rfl hS (List.map_id _).symm fun _ => ⟨rfl, rfl, rfl⟩
end Moulin.Engine
