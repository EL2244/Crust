import MoulinHelped.Proof.LinkHideDefs
open Common.Hop MoulinMajority.Linking.Hide
noncomputable section
namespace MoulinHelped.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {Q Z Z' α α' β : Type} {V : Z → Type} {V' : Z' → Type}

theorem _root_.MoulinMajority.Linking.Hide.Coup.leaves {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {p : Prog Z V α} {p' : Prog Z' V' α'} {T T'}
    {P : α → Tab V → α' → Tab V' → Prop} {L : α → Prop} (l : Leaves L p) (h : Coup ν ν' p T p' T' P) :
    Coup ν ν' p T p' T' fun a U a' U' => L a ∧ P a U a' U' := fun F F' w => by
  refine (avg_le_avg fun r hr => ?_).trans (h (fun r => if L r.1 then F r else 0) F' fun a U a' U' x => ?_)
  · rw [if_pos (leaves_of_path l r hr)]
  · split
    · next y => exact w _ _ _ _ ⟨y, x⟩
    · exact zero_le
theorem _root_.MoulinMajority.Linking.Hide.Coup.leaves' {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {p : Prog Z V α} {p' : Prog Z' V' α'} {T T'}
    {P : α → Tab V → α' → Tab V' → Prop} {L : α' → Prop} (l : Leaves L p') (h : Coup ν ν' p T p' T' P) :
    Coup ν ν' p T p' T' fun a U a' U' => L a' ∧ P a U a' U' := fun F F' w => by
  refine (h F (fun r => if L r.1 then F' r else ⊤) fun a U a' U' x => ?_).trans (avg_le_avg fun r hr => ?_)
  · split
    · next y => exact w _ _ _ _ ⟨y, x⟩
    · exact le_top
  · rw [if_pos (leaves_of_path l r hr)]
def Free : Cell ⊕ Names → Prop
  | .inl (.pub (.g ..)) => False | .inl (.pub _) => True | .inl (.own x) => x.1 = 0 ∨ x.1 = 1 ∧ x.2.2.1 ≠ label "run" | _ => False
variable (k : Kit G) (s : HiddenStore G)
theorem free_kemAt (e y) : Only Free (kemAt 5 e y) := by
  cases e
  exacts [⟨.inl rfl, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
theorem free_pairAt (e) {w : String} (h : label w ≠ label "run") (y) : Only Free (pairAt 5 s e w y) := by
  cases e
  exacts [⟨.inr ⟨rfl, h⟩, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
theorem echo_ok : label "echo" ≠ label "run" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem pad_ok : label "pad" ≠ label "run" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem free_level {x : SecretCall G} (h : op s x = none) (hw : x ≠ .wideMask) : Only Free (level k 5 s x) := by
  cases x with
  | ask f => cases f <;> first | exact ⟨trivial, fun _ => trivial⟩ | cases h
  | hash y => exact ⟨trivial, fun _ => trivial⟩
  | hedge | source | seed => trivial
  | nonce => exact fun _ => trivial
  | enc e =>
    cases e with
    | inl h => simp only [level, HiddenStore.answer]; split <;> first | exact fun _ => trivial | trivial
    | inr b => exact fun _ => trivial
  | pair h' ct n x y =>
    simp only [level]; split
    · exact (free_kemAt _ _).bind fun _ => (free_kemAt _ _).bind fun _ => trivial
    · next e => simp only [HiddenStore.answer, e]; trivial
  | outside h ct y => exact (free_kemAt _ _).map _
  | run n y => simp only [level, HiddenStore.answer]; split <;> first | exact ⟨trivial, fun _ => trivial⟩ | trivial
  | tag n y => exact (free_pairAt s _ echo_ok _).map _
  | check n y τ =>
    simp only [level, HiddenStore.answer]; rw [if_neg (by decide)]; split
    · trivial
    · cases s.pairs.getD n (.inr [])
      exacts [⟨.inr ⟨rfl, echo_ok⟩, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  | onlinePad n y b => exact (free_pairAt s _ pad_ok _).map _
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    exacts [(nomatch h), (free_pairAt s _ pad_ok _).map _]
  | wideMask => exact (hw rfl).elim
  | _ => cases h
theorem level_rest {x : SecretCall G} (h : op s x = none) (hw : x ≠ .wideMask) (l : List (ℕ × Bytes)) :
    level k 6 { s with disclosed := l } x = (fun r => (r.1, { r.2 with disclosed := l })) <$> level k 5 s x := by
  have kem (e y) : kemAt 6 e y = kemAt 5 e y := by cases e <;> rfl
  have pair (e w y) : pairAt 6 { s with disclosed := l } e w y = pairAt 5 s e w y := by cases e <;> rfl
  cases x with
  | ask f => cases f <;> first | rfl | cases h
  | hash | hedge | source | seed | nonce => rfl
  | enc e =>
    cases e with
    | inl h => simp only [level, HiddenStore.answer]; split <;> rfl
    | inr b => rfl
  | pair h' ct n x y =>
    simp only [level]; split
    · simp only [kem, _root_.map_bind]; rfl
    · next a e =>
      simp only [HiddenStore.answer, e]
      by_cases hc : ∃ c, s.dec k h' ct = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ s.edges
      · first | (erw [if_pos hc, if_pos hc]; rfl) | (erw [if_pos hc]; rfl)
      · first | (erw [if_neg hc, if_neg hc]; rfl) | (erw [if_neg hc]; rfl)
  | outside h ct y => simp only [level, kem, Functor.map_map]; rfl
  | run n y => simp only [level, HiddenStore.answer]; split <;> rfl
  | tag n y => simp only [level, pair, Functor.map_map]
  | check n y τ =>
    simp only [level, HiddenStore.answer]; rw [if_neg (by decide : ¬ 6 < 5), if_neg (by decide : ¬ 5 < 5)]; split_ifs
    · rfl
    · cases s.pairs.getD n (.inr []) <;> rfl
  | onlinePad n y b => simp only [level, pair, drawn, Functor.map_map]
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    · cases h
    · simp only [level, pair, Functor.map_map]
  | wideMask => exact (hw rfl).elim
  | _ => cases h
def Next (s s' : HiddenStore G) : Prop := s'.disclosed = s.disclosed ∧ s'.fixed = s.fixed ∧ (s'.names = s.names ∧ s'.made = s.made ∨
  (∃ e, s'.names = s.names ++ [e] ∧ s'.made = s.made ∧ (e = .inl s.names.length ∨ e.isRight)) ∨
  ∃ key, s'.names = s.names ++ [.inl ((s.made.lookup key).getD s.names.length)] ∧
    s'.made = s.made ++ [(key, (s.made.lookup key).getD s.names.length)])
theorem next_level {x : SecretCall G} (h : op s x = none) (hw : x ≠ .wideMask) : Leaves (fun r => Next s r.2) (level k 5 s x) := by
  have same : Next s s := ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  cases x with
  | ask f => cases f <;> first | exact fun _ => same | cases h
  | hash y => exact fun _ => same
  | hedge | source => exact same
  | seed => exact ⟨rfl, rfl, .inr (.inl ⟨_, rfl, rfl, .inl rfl⟩)⟩
  | nonce => exact fun _ => same
  | enc e =>
    cases e with
    | inl h => simp only [level, HiddenStore.answer]; split <;> first | exact fun _ => same | exact same
    | inr b => exact fun _ => same
  | pair h' ct n x y =>
    simp only [level]; split
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => same
    · next a e =>
      simp only [HiddenStore.answer, e]
      by_cases hc : ∃ c, s.dec k h' ct = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ s.edges
      · first | (erw [if_pos hc, if_pos hc]; exact same) | (erw [if_pos hc]; exact same)
      · first | (erw [if_neg hc, if_neg hc]; exact same) | (erw [if_neg hc]; exact same)
  | outside h ct y => exact leaves_map _ fun _ => same
  | run n y =>
    simp only [level, HiddenStore.answer]; split
    · exact fun _ => ⟨rfl, rfl, .inr (.inl ⟨_, rfl, rfl, .inr rfl⟩)⟩
    · exact ⟨rfl, rfl, .inr (.inr ⟨_, rfl, rfl⟩)⟩
  | tag n y => exact leaves_map _ fun _ => same
  | check n y τ =>
    simp only [level, HiddenStore.answer]; rw [if_neg (by decide)]; split
    · exact same
    · cases s.pairs.getD n (.inr []) <;> exact fun _ => same
  | onlinePad n y b => exact leaves_map _ fun _ => same
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    exacts [(nomatch h), leaves_map _ fun _ => same]
  | wideMask => exact (hw rfl).elim
  | _ => cases h
def Valid (s : HiddenStore G) : Prop := (∀ c, .inl c ∈ s.names → c < s.names.length) ∧
  ∀ x ∈ s.made, x.2 < s.names.length ∧ ∀ x' ∈ s.made, x.1 = x'.1 ↔ x.2 = x'.2
theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons] at h; split at h
    · next e => cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem lookup_none {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} (h : l.lookup a = none) : ∀ x ∈ l, x.1 ≠ a :=
  fun x m e => by simpa [e] using List.lookup_eq_none_iff.1 h x m
theorem Valid.next {s s' : HiddenStore G} (v : Valid s) (n : Next s s') : Valid s' ∧ s'.names.length ≤ s.names.length + 1 := by
  obtain ⟨-, -, ⟨a, b⟩ | ⟨e, a, b, c⟩ | ⟨key, a, b⟩⟩ := n
  · unfold Valid; rw [a, b]; exact ⟨v, by omega⟩
  · unfold Valid; rw [a, b, List.length_append, List.length_singleton]
    refine ⟨⟨fun d m => ?_, fun x m => ⟨(v.2 x m).1.trans (Nat.lt_succ_self _), (v.2 x m).2⟩⟩, le_rfl⟩
    rcases List.mem_append.1 m with m | m
    · exact (v.1 d m).trans (Nat.lt_succ_self _)
    · rw [← List.mem_singleton.1 m] at c; rcases c with c | c
      · cases c; exact Nat.lt_succ_self _
      · cases c
  · have lt : (s.made.lookup key).getD s.names.length < s.names.length + 1 := by
      cases h : s.made.lookup key with
      | none => exact Nat.lt_succ_self _
      | some c => exact (v.2 _ (lookup_mem h)).1.trans (Nat.lt_succ_self _)
    have new (x) (m : x ∈ s.made) : x.1 = key ↔ x.2 = (s.made.lookup key).getD s.names.length := by
      cases h : s.made.lookup key with
      | none => exact iff_of_false (lookup_none h x m) (v.2 x m).1.ne
      | some c => exact (v.2 x m).2 _ (lookup_mem h)
    unfold Valid; rw [a, b, List.length_append, List.length_singleton]
    refine ⟨⟨fun d m => ?_, fun x m => ?_⟩, le_rfl⟩
    · rcases List.mem_append.1 m with m | m
      · exact (v.1 d m).trans (Nat.lt_succ_self _)
      · cases List.mem_singleton.1 m; exact lt
    · rcases List.mem_append.1 m with m | m
      · refine ⟨(v.2 x m).1.trans (Nat.lt_succ_self _), fun x' m' => ?_⟩
        rcases List.mem_append.1 m' with m' | m'
        exacts [(v.2 x m).2 x' m', by rw [List.mem_singleton.1 m']; exact new x m]
      · rw [List.mem_singleton.1 m]
        refine ⟨lt, fun x' m' => ?_⟩
        rcases List.mem_append.1 m' with m' | m'
        exacts [eq_comm.trans ((new x' m').trans eq_comm), by rw [List.mem_singleton.1 m']; exact iff_of_true rfl rfl]
def Under (n : ℕ) : Svc → Prop | .g .. => True | .at c .. | .show c => c < n
theorem under_op {x : SecretCall G} {p} (h : op s x = some p) (v : Valid s) : Only (Under s.names.length) p := by
  have get (n c : ℕ) (e : s.names.getD n (.inr []) = .inl c) : c < s.names.length := by
    rw [List.getD_eq_getElem?_getD] at e
    cases u : s.names[n]? with
    | none => rw [u] at e; cases e
    | some y => rw [u] at e; exact v.1 c (e ▸ List.mem_of_getElem? u)
  have g (n w ok y) : Only (Under s.names.length) (gS (s.names.getD n (.inr [])) w ok y) := by
    cases e : s.names.getD n (.inr []) with
    | inl c => exact ⟨get n c e, fun _ => trivial⟩
    | inr b => exact ⟨trivial, fun _ => trivial⟩
  cases x with
  | ask f => cases f <;> cases h; exact ⟨trivial, fun _ => trivial⟩
  | commitHash n key y => cases h; exact (g ..).map _
  | draws n x => cases h; split; exacts [trivial, (g ..).map _]
  | refused n x =>
    rcases x with x | _ <;> cases h
    split; exacts [trivial, (g ..).map _]
  | dither n y r => cases h; exact (Only.each fun _ => g ..).map _
  | disclose n l =>
    cases h; cases e : s.names.getD n (.inr []) with
    | inl c => exact ⟨get n c e, fun _ => trivial⟩
    | inr b => trivial
  | _ => cases h
end MoulinHelped.Linking.Hide
