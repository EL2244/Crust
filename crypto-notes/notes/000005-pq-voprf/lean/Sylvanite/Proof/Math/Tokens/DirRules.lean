import Sylvanite.Proof.Math.Tokens.DirClient
/-!
Lemmas on the model: the mirror's rules for a new version, the span in which a key within the rules is selected, and
`entryOk`.
-/
namespace Sylvanite.Tok.Dir
variable {cs : List (Option Directory)} {c c' : Consistent} {last : Option Consistent} {now w k n : ℕ} {d : Directory}
  {e x : Entry}

/-- The mirror's rules for a new version. -/
theorem next_rules {m m'} (h : next m d now w = some m') :
    (∀ e ∈ d.keys, e ∉ m.served.keys → hasKind m.seen e.kind → 0 < e.na → now + w + maxAge ≤ e.nb) ∧
    (∀ x, x ∈ m.dropped ∨ (x ∈ m.served.keys ∧ x ∉ d.keys ∧ 0 < x.na) → x ∈ m'.dropped) ∧
    (∀ x ∈ m'.dropped, ∀ e ∈ d.keys, e.kind = x.kind → e.nb < x.nb → e.na ≤ x.nb) ∧
    ∀ x ∈ m.served.keys, x ∉ d.keys → x.na ≤ now := by
  obtain ⟨-, -, -, dr, -, -, -, ea, be, go⟩ := next_some h
  refine ⟨fun e m n k v => ?_, fun x hx => dr ▸ mem_union.2 (hx.imp_right fun q => by simp [gone, q]), fun x m e he k l => ?_,
    fun x m n => ?_⟩
  · simpa [k, n, v] using List.any_eq_false.1 ea e m
  · simpa [k, l] using List.any_eq_false.1 (Bool.eq_false_iff.2 (List.any_eq_false.1 be x m)) e he
  · simpa [n] using List.filter_eq_nil_iff.1 go x m

theorem next_fresh {m m'} (h : next m d now w = some m') : ∀ e ∈ d.keys, e ∉ m.seen → now < e.na := by
  simp only [next] at h
  split_ifs at h with c
  have s : spent d.keys m.seen now = false := by tauto
  intro e he n
  simpa [n] using List.any_eq_false.1 s e he

theorem next_near {m m'} (h : next m d now w = some m') : ∀ e ∈ d.keys, e.na ≤ now + horizon := by
  simp only [next] at h
  split_ifs at h with c
  have s : (!far d.keys now) = true := by tauto
  intro e he
  have := List.any_eq_false.1 (by simpa using s : far d.keys now = false) e he
  exact (Nat.le_of_not_lt fun l => this (decide_eq_true l)).trans (min_le_left ..)

/-- The span in which a key is selected from any list within the rules, and how long it outlasts it. -/
theorem Rules.span {S} (R : Rules w S) (he : S e) : ∃ b, e.nb + max w 1 ≤ b ∧ b ≤ e.na ∧ e.na ≤ b + Dir.tail ∧
    ∀ c : Consistent, Ordered c.listed.keys → (∀ x ∈ c.listed.keys, S x) → e ∈ c.listed.keys →
      ∀ n, e.nb ≤ n → n < b → current c e.kind n = some e := by
  classical
  let P := fun t => t = e.na ∨ ∃ x, S x ∧ x.kind = e.kind ∧ e.nb < x.nb ∧ x.nb = t
  have ex : ∃ t, P t := ⟨_, .inl rfl⟩
  have le : ∀ t, P t → Nat.find ex ≤ t := fun _ => Nat.find_min' ex
  have l := R.long e he
  have top := le _ (.inl rfl)
  refine ⟨Nat.find ex, ?_, top, ?_, fun c o s m n a b => ?_⟩
  · rcases Nat.find_spec ex with q | ⟨x, sx, k, p, q⟩
    · omega
    · have := R.gap x e sx he k (by rintro rfl; omega); omega
  · rcases Nat.find_spec ex with q | ⟨x, sx, k, p, q⟩
    · omega
    · have := R.tail e x he sx k.symm p; omega
  have v : e ∈ valid c e.kind n := mem_valid.2 ⟨m, rfl, a, by omega⟩
  rcases x : current c e.kind n with _ | y
  · obtain ⟨z, hz, k, p, q⟩ := current_none o x v
    have := le _ (.inr ⟨z, s z hz, k, p, rfl⟩); omega
  · obtain ⟨k, my, vy, ny⟩ := current_newest x
    by_contra ne
    have p := ny e m k.symm a fun q => ne (q ▸ rfl)
    have := le _ (.inr ⟨y, s y my, k, p, rfl⟩)
    have := vy.1; omega

theorem entryOk_iff (h : e.na < 2 ^ 64) : entryOk e = true ↔ e.WF := by
  unfold entryOk Entry.WF
  cases kind e.kind <;> simp [and_assoc]
  exact fun _ _ _ => h

end Sylvanite.Tok.Dir
