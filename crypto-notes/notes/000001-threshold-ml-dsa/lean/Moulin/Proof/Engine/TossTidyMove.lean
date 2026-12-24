import Moulin.Proof.Engine.TossTidyBase
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ρ : Rules G} {w w' : World G}

theorem Task.gate_not_left (t : Task G) : Echo.final ∉ t.left := by simp [Task.left]
theorem eq_of_length_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  match l, h with
  | [_], _ => simp at hx hy; rw [hx, hy]
theorem getElem?_set_eq {α : Type} {l : List α} {c : ℕ} {a : α} (ha : l[c]? = some a) (b : α) (c' : ℕ) :
    (l.set c b)[c']? = if c' = c then some b else l[c']? := by
  have hc : c < l.length := (List.getElem?_eq_some_iff.1 ha).1
  by_cases h : c' = c
  · subst h; simp [hc]
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]
theorem getElem?_set_push {α : Type} (l : List α) (a b : α) (c' : ℕ) :
    ((l ++ [a]).set l.length b)[c']? = if c' = l.length then some b else l[c']? := by
  by_cases h : c' = l.length
  · subst h; simp
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h), List.getElem?_append]
    split
    · rfl
    · rename_i h'
      have : l.length < c' := by omega
      simp [List.getElem?_eq_none (by omega : l.length ≤ c'), List.getElem?_eq_none (by simp; omega : [a].length ≤ c' - l.length)]

theorem World.Tidy.put (h : w.Tidy ρ) {w'' : World G} {c : ℕ} {b : Run G} {τs : List (Tag G)}
    (hR : ∀ c', w''.runs[c']? = if c' = c then some b else w.runs[c']?) (ht : w''.tags = τs ++ w.tags) (hS : w''.Sane ρ)
    (hτs : ∀ τ ∈ τs, τ.party = b.party ∧ τ.dg = b.dg) (h1 : τs.length ≤ 1)
    (hW : ∀ e k, b.wait = some (e, k) → ∃ left ⊆ b.dg.1.left,
      Waits (b.party ∈ b.dg.1.old) b.dg.2.length left e (fun got => (k got).run) ∧ (e = some .four → b.dg.1.to.isSome) ∧
      (∀ τ ∈ τs ++ w.tags, τ.party = b.party → τ.dg.rid = b.dg.rid → τ.echo ∉ left) ∧
      ∀ e' ∈ e, b.party ∈ e'.senders b.dg.1 → ∃ τ ∈ τs, τ.echo = e')
    (hL : 2 ≤ b.dg.2.length → w.Tests b.party .one b.dg.rid)
    (hlen : ∀ τ ∈ τs, τ.echo ≠ .final → if τ.echo = .one then b.dg.2.length = 1 else 2 ≤ b.dg.2.length)
    (hone : ∀ τ ∈ τs, τ.echo ≠ .final → ∀ τ' ∈ w.tags, τ'.party = b.party → τ'.echo = τ.echo → τ'.dg.rid = b.dg.rid →
      τ'.dg = b.dg)
    (hne : ∀ τ ∈ τs, τ.echo ≠ .final → b.dg.2 ≠ []) : w''.Tidy ρ := by
  have grow : ∀ τ ∈ w.tags, τ ∈ w''.tags := fun τ hτ => ht ▸ List.mem_append_right _ hτ
  have runs : ∀ a ∈ w''.runs, a = b ∨ ∃ c', c' ≠ c ∧ w.runs[c']? = some a ∧ w''.runs[c']? = some a := by
    intro a ha
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 ha
    have := hR c'
    by_cases hcc : c' = c
    · left; rw [if_pos hcc] at this; exact Option.some.inj (hc'.symm.trans this)
    · right; rw [if_neg hcc] at this; exact ⟨c', hcc, this ▸ hc', hc'⟩
  have hbc : w''.runs[c]? = some b := by simpa using hR c
  have other : ∀ c' a, c' ≠ c → w''.runs[c']? = some a → a.party = b.party → b.dg.2 ≠ [] → a.dg.rid ≠ b.dg.rid := by
    intro c' a hcc ha hs hne' hrid
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hne')
    have har : a.dg.2.getLast? = some r := by rw [← Digest.getLast_rid, hrid, Digest.getLast_rid, hr]
    exact hcc (hS.unique ha hbc hs har hr)
  refine ⟨h.ok, hS, fun a ha e k hw => ?_, fun a ha hl => ?_, fun τ hτ he => ?_, fun τ hτ τ' hτ' he hs hec hd => ?_⟩
  · rcases runs a ha with rfl | ⟨c', hcc, hw₀, hw₁⟩
    · obtain ⟨left, hl, hW', h4, hT, hex⟩ := hW e k hw
      refine ⟨left, hl, hW', h4, ht ▸ hT, fun e' he' hs => ?_⟩
      obtain ⟨τ, hτ, hτe⟩ := hex e' he' hs
      obtain ⟨h1', h2'⟩ := hτs τ hτ
      exact World.isSome_tag.2 ⟨τ, ht ▸ List.mem_append_left _ hτ, h1', hτe, h2' ▸ rfl⟩
    · obtain ⟨left, hl, hW', h4, hT, hex⟩ := h.waits a (List.mem_of_getElem? hw₀) e k hw
      refine ⟨left, hl, hW', h4, fun τ hτ hs hd => ?_, fun e' he' hs => ?_⟩
      · rw [ht] at hτ
        rcases List.mem_append.1 hτ with hτ | hτ
        · obtain ⟨h1', h2'⟩ := hτs τ hτ
          intro hm
          by_cases hg : τ.echo = .final
          · exact Task.gate_not_left _ (hg ▸ hl hm)
          · exact other c' a hcc hw₁ (hs.symm.trans h1') (hne τ hτ hg) (by rw [← hd, h2'])
        · exact hT τ hτ hs hd
      · obtain ⟨τ, hτ, h1'⟩ := World.isSome_tag.1 (hex e' he' hs)
        exact World.isSome_tag.2 ⟨τ, grow τ hτ, h1'⟩
  · rcases runs a ha with rfl | ⟨c', -, hw₀, -⟩
    · exact (hL hl).mono grow
    · exact (h.late a (List.mem_of_getElem? hw₀) hl).mono grow
  · rw [ht] at hτ
    rcases List.mem_append.1 hτ with hτ | hτ
    · rw [(hτs τ hτ).2]; exact hlen τ hτ he
    · exact h.length τ hτ he
  · rw [ht] at hτ hτ'
    rcases List.mem_append.1 hτ with hτ | hτ <;> rcases List.mem_append.1 hτ' with hτ' | hτ'
    · rw [eq_of_length_le_one h1 hτ hτ']
    · obtain ⟨h1', h2'⟩ := hτs τ hτ
      rw [h2']; exact (hone τ hτ he τ' hτ' (hs.symm.trans h1') hec.symm (by rw [← hd, h2'])).symm
    · obtain ⟨h1', h2'⟩ := hτs τ' hτ'
      rw [h2']; exact hone τ' hτ' (hec ▸ he) τ hτ (hs.trans h1') hec (by rw [hd, h2'])
    · exact h.once τ hτ τ' hτ' he hs hec hd

theorem World.Tidy.drop (h : w.Tidy ρ) {c : ℕ} {a : Run G} (ha : w.runs[c]? = some a) (hS : (w.drop c a).Sane ρ) :
    (w.drop c a).Tidy ρ :=
  h.put (τs := []) (getElem?_set_eq ha _) rfl hS (by simp) (by simp) (fun e k hw => by simp at hw)
    (fun hl => h.late a (List.mem_of_getElem? ha) hl) (by simp) (by simp) (by simp)
theorem World.Tidy.fourth (h : w.Tidy ρ) {d : Digest G} {g : Coin} (hf : w.Fourth d g w') (hS : w'.Sane ρ) : w'.Tidy ρ :=
  h.of_map (f := id) (by rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl) hS
    (by rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp) fun _ => ⟨rfl, rfl, rfl⟩
end Moulin.Engine
