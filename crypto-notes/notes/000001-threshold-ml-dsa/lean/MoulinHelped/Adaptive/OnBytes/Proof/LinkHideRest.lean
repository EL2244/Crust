-- Counterpart under static corruption: `MoulinHelped.Proof.LinkHideRest`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideDefs
open Common.Hop MoulinMajority.Linking.Hide
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {Q Z Z' α α' β : Type} {V : Z → Type} {V' : Z' → Type}

theorem _root_.MoulinMajority.Linking.Hide.Coup.leavesAt {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {p : Prog Z V α} {p' : Prog Z' V' α'} {T T'}
    {P : α → Tab V → α' → Tab V' → Prop} {L : α → Prop} (l : Leaves L p) (h : Coup ν ν' p T p' T' P) :
    Coup ν ν' p T p' T' fun a U a' U' => L a ∧ P a U a' U' := fun F F' w => by
  refine (avg_le_avg fun r hr => ?_).trans (h (fun r => if L r.1 then F r else 0) F' fun a U a' U' x => ?_)
  · rw [if_pos (leaves_of_path l r hr)]
  · split
    · next y => exact w _ _ _ _ ⟨y, x⟩
    · exact zero_le
theorem _root_.MoulinMajority.Linking.Hide.Coup.leavesAt' {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {p : Prog Z V α} {p' : Prog Z' V' α'} {T T'}
    {P : α → Tab V → α' → Tab V' → Prop} {L : α' → Prop} (l : Leaves L p') (h : Coup ν ν' p T p' T' P) :
    Coup ν ν' p T p' T' fun a U a' U' => L a' ∧ P a U a' U' := fun F F' w => by
  refine (h F (fun r => if L r.1 then F' r else ⊤) fun a U a' U' x => ?_).trans (avg_le_avg fun r hr => ?_)
  · split
    · next y => exact w _ _ _ _ ⟨y, x⟩
    · exact le_top
  · rw [if_pos (leaves_of_path l r hr)]
/-- The cells that the other calls read, where P lists the pair keys that are shown. -/
def Free (P : List ℕ) : Cell ⊕ Names → Prop
  | .inl (.pub (.g ..)) => False | .inl (.pub _) => True | .inl (.own x) => x.1 ≠ 2 ∧ (isRun x → x.2.1 ∈ P) | _ => False
/-- All that is stated is the start of a stream under a KEM secret or a call of the source. -/
def Plain (s : HiddenStore G) : Prop := ∀ p ∈ s.fixed, (p.1.1 = 0 ∨ p.1.1 = 3) ∧ ∃ b, p.2.1 = .head b
theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons] at h; split at h
    · next e => cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem lookup_none {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} (h : l.lookup a = none) : ∀ x ∈ l, x.1 ≠ a :=
  fun x m e => by simpa [e] using List.lookup_eq_none_iff.1 h x m
variable (k : Kit G) (s : HiddenStore G)
theorem Plain.own {s : HiddenStore G} (pl : Plain s) (x : Place) :
    s.own x = call (Cell.own x) ∨ (x.1 = 0 ∨ x.1 = 3) ∧ ∃ b, s.own x = (headed · b) <$> call (Cell.own x) := by
  unfold HiddenStore.own
  cases e : s.fixed.lookup x with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨a, b, c⟩ := pl _ (lookup_mem e); obtain ⟨p, j⟩ := p; cases c
    exact .inr ⟨a, b, rfl⟩
theorem Plain.none {s : HiddenStore G} (pl : Plain s) {x : Place} (h : x.1 = 1 ∨ x.1 = 2) : s.fixed.lookup x = none := by
  cases e : s.fixed.lookup x with
  | none => rfl
  | some p => have := (pl _ (lookup_mem e)).1; simp only at this; rcases h with h | h <;> rw [h] at this <;> exact absurd this (by decide)
abbrev keysOf (s : HiddenStore G) : List ℕ := s.shownPairs.map (·.1)
theorem Only.cells {ok : Cell ⊕ Names → Prop} {p : Sh α} (h : Only (fun c => ok (.inl c)) p) : Only ok (cells p) := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
abbrev FreeC (s : HiddenStore G) (c : Cell) : Prop := Free (keysOf s) (.inl c)
variable {s}
theorem free_own (pl : Plain s) {x : Place} (h : FreeC s (.own x)) : Only (FreeC s) (s.own x) := by
  rcases pl.own x with e | ⟨-, b, e⟩ <;> rw [e] <;> exact ⟨h, fun _ => trivial⟩
theorem free_prf (pl : Plain s) (key w y) : Only (FreeC s) (s.ask (.prf key w y)) := by
  simp only [HiddenStore.ask]; split
  · next x e =>
    refine free_own pl ?_
    split_ifs at e with c
    · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨by simp, fun u => absurd u.1 (by simp)⟩
    · obtain ⟨a, m, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨by simp, fun _ => List.mem_map.2 ⟨a, List.mem_of_find?_eq_some m, rfl⟩⟩
  · exact ⟨trivial, fun _ => trivial⟩
theorem free_kemAt (pl : Plain s) (e y) : Only (FreeC s) (s.kemAt e y) := by
  cases e with
  | inl c => simp only [HiddenStore.kemAt, Sum.elim_inl]; split; exacts [free_prf pl .., ⟨⟨by simp, fun u => absurd u.1 (by simp)⟩, fun _ => trivial⟩]
  | inr b => exact free_prf pl ..
theorem askAt_prf {L : ℕ} (l : 4 ≤ L) (s : HiddenStore G) (key w y) : askAt L s (.prf key w y) = cells (s.ask (.prf key w y)) :=
  if_neg fun u => absurd u.1 (by omega)
theorem pairAt_eq {L : ℕ} (l : 4 ≤ L) (s : HiddenStore G) (e w y) :
    pairAt L s e w y = cells (e.elim (fun c => s.own (1, c, label w, y)) fun b => s.ask (.prf b (label w) y)) := by
  cases e with
  | inl c => exact if_neg (by omega)
  | inr b => exact askAt_prf l ..
theorem free_pairAt (pl : Plain s) (e) {w : String} (h : label w = label "run" → ∀ c, e = .inl c → c ∈ keysOf s) (y) :
    Only (Free (keysOf s)) (pairAt 5 s e w y) := by
  rw [pairAt_eq (by decide)]; refine .cells ?_
  cases e with
  | inl c => exact free_own pl ⟨by simp, fun u => h u.2 c rfl⟩
  | inr b => exact free_prf pl ..
theorem echo_ok : label "echo" ≠ label "run" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem pad_ok : label "pad" ≠ label "run" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem free_level (pl : Plain s) {x : SecretCall G} (h : op s x = none) (hw : ¬ IsFall x) : Only (Free (keysOf s)) (level k 5 s x) := by
  cases x with
  | ask f =>
    cases f with
    | hash y => exact ⟨trivial, fun _ => trivial⟩
    | g => cases h
    | prf key w y => exact .map _ (by rw [askAt_prf (by decide)]; exact .cells (free_prf pl ..))
  | hash y => exact ⟨trivial, fun _ => trivial⟩
  | hedge | source | seed => trivial
  | nonce => exact fun _ => trivial
  | enc e =>
    cases e with
    | inl h => refine .cells ?_; simp only [HiddenStore.answer]; cases s.owner; exacts [trivial, fun _ => trivial]
    | inr b => exact fun _ => trivial
  | pair h' ct n x y =>
    have pl' : Plain { s with pairsOf := s.pairsOf ++ [some h'] } := pl
    refine .cells ?_; simp only [HiddenStore.answer]; refine .map _ ?_; split
    · exact (free_kemAt pl' _ _).bind fun _ => (free_kemAt pl' _ _).bind fun _ => trivial
    · split; exacts [trivial, (free_kemAt pl' _ _).map _]
  | outside h ct y => exact .cells ((free_kemAt pl _ _).map _)
  | run n y =>
    simp only [level]; split
    · next e =>
      obtain ⟨c, e, u⟩ := e
      refine .cells ?_; simp only [HiddenStore.answer, e]; rw [if_neg u]; trivial
    · next e => exact (free_pairAt pl _ (fun _ c u => by_contra fun v => e ⟨c, u, v⟩) _).map _
  | tag n y => exact (free_pairAt pl _ (fun u => absurd u echo_ok) _).map _
  | check n y τ =>
    simp only [level]; rw [if_neg (by decide)]; refine .cells ?_; simp only [HiddenStore.answer]; split
    · trivial
    · refine .map _ ?_
      cases s.pairs.getD n (.inr [])
      exacts [⟨⟨by simp, fun u => absurd u.2 echo_ok⟩, fun _ => trivial⟩, free_prf pl ..]
  | onlinePad n y b => exact (free_pairAt pl _ (fun u => absurd u pad_ok) _).map _
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    exacts [(nomatch h), (free_pairAt pl _ (fun u => absurd u pad_ok) _).map _]
  | fall => exact (hw trivial).elim
  | _ => cases h
/-- Name c stands for bytes of a source's stream. -/
def Item (s : HiddenStore G) (c : ℕ) : Prop := ∃ x ∈ s.sources, .inl c ∈ x.items
theorem item_note {n x c} (h : Item (s.note n x) c) : Item s c ∨ x = .inl c := by
  have one (s : HiddenStore G) (i) (h : ∃ y ∈ s.sources.modify i fun y => { y with items := y.items ++ [x] }, Sum.inl c ∈ y.items) :
      Item s c ∨ x = .inl c := by
    obtain ⟨y, m, u⟩ := h
    obtain ⟨j, e⟩ := List.getElem?_of_mem m
    rw [List.getElem?_modify] at e
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
    by_cases q : i = j
    · rw [if_pos q] at u
      rcases List.mem_append.1 u with u | u
      exacts [.inl ⟨z, List.mem_of_getElem? hz, u⟩, .inr (List.mem_singleton.1 u).symm]
    · rw [if_neg q] at u; exact .inl ⟨z, List.mem_of_getElem? hz, u⟩
  unfold HiddenStore.note at h
  split_ifs at h
  · refine (one _ _ h).imp_left ?_
    rintro ⟨y, m, u⟩
    rcases List.mem_append.1 m with m | m
    exacts [⟨y, m, u⟩, by rw [List.mem_singleton.1 m] at u; cases u]
  · exact one _ _ h
def Next (s s' : HiddenStore G) : Prop := s'.disclosed = s.disclosed ∧ (s'.fixed = s.fixed ∧ s'.shownPairs = s.shownPairs ∧
    ∀ c, Item s' c → Item s c ∨ c < s'.names.length) ∧ (s'.names = s.names ∧ s'.made = s.made ∨
  (∃ e, s'.names = s.names ++ [e] ∧ s'.made = s.made ∧ (e = .inl s.names.length ∨ e.isRight)) ∨
  ∃ key, s'.names = s.names ++ [.inl ((s.made.lookup key).getD s.names.length)] ∧
    s'.made = s.made ++ [(key, (s.made.lookup key).getD s.names.length)] ∧ key.1 ∉ keysOf s)
theorem note_same (s : HiddenStore G) (n x) : (s.note n x).disclosed = s.disclosed ∧ (s.note n x).fixed = s.fixed ∧
    (s.note n x).shownPairs = s.shownPairs ∧ (s.note n x).names = s.names ∧ (s.note n x).made = s.made := by
  unfold HiddenStore.note; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Next.noted {s' : HiddenStore G} (h : Next s s') (n) (b : Bytes) : Next s (s'.note n (.inr b)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := note_same s' n (.inr b)
  unfold Next; rw [a1, a2, a3, a4, a5]
  exact ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, fun c u => (item_note u).elim (h.2.1.2.2 c) nofun⟩, h.2.2⟩
theorem leaves_cells {P : α → Prop} {p : Sh α} (h : Leaves P p) : Leaves P (cells p) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun r => ih r (h r)
variable (s)
theorem next_level {x : SecretCall G} (h : op s x = none) (hw : ¬ IsFall x) : Leaves (fun r => Next s r.2) (level k 5 s x) := by
  have same : Next s s := ⟨rfl, ⟨rfl, rfl, fun _ => .inl⟩, .inl ⟨rfl, rfl⟩⟩
  cases x with
  | ask f => exact leaves_map _ fun _ => same
  | hash y => exact fun _ => same
  | hedge => exact same
  | source h =>
    refine ⟨rfl, ⟨rfl, rfl, ?_⟩, .inl ⟨rfl, rfl⟩⟩
    rintro c ⟨y, m, u⟩
    rcases List.mem_append.1 m with m | m
    exacts [.inl ⟨y, m, u⟩, by rw [List.mem_singleton.1 m] at u; cases u]
  | seed =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := note_same { s with names := s.names ++ [.inl s.names.length], namesOf := s.namesOf ++ [s.owner] } 64 (.inl s.names.length)
    refine ⟨a1, ⟨a2, a3, fun c u => (item_note u).imp_right fun e => ?_⟩, .inr (.inl ⟨_, a4, a5, .inl rfl⟩)⟩
    cases e; show _ < (HiddenStore.note _ _ _).names.length; rw [a4]; simp
  | nonce => exact fun _ => same.noted _ _
  | enc e =>
    cases e with
    | inl h =>
      refine leaves_cells ?_; simp only [HiddenStore.answer]; cases s.owner with
      | none => exact same
      | some g => refine leaves_map _ fun m => ?_; dsimp only; split_ifs <;> exact Next.noted (by exact same) _ _
    | inr b => exact fun _ => Next.noted (by exact same) _ _
  | pair h' ct n x y =>
    refine leaves_cells ?_; simp only [HiddenStore.answer]
    refine leaves_bind (P := Next s) ?_ fun _ u => u
    split
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => same
    · split; exacts [same, leaves_map _ fun _ => same]
  | outside h ct y => exact leaves_cells (leaves_map _ fun _ => same)
  | run n y =>
    simp only [level]; split
    · next e =>
      obtain ⟨c, e, u⟩ := e
      refine leaves_cells ?_; simp only [HiddenStore.answer, e]; rw [if_neg u]
      exact ⟨rfl, ⟨rfl, rfl, fun _ => .inl⟩, .inr (.inr ⟨_, rfl, rfl, u⟩)⟩
    · exact leaves_map _ fun _ => ⟨rfl, ⟨rfl, rfl, fun _ => .inl⟩, .inr (.inl ⟨_, rfl, rfl, .inr rfl⟩)⟩
  | tag n y => exact leaves_map _ fun _ => same
  | check n y τ =>
    simp only [level]; rw [if_neg (by decide)]; refine leaves_cells ?_; simp only [HiddenStore.answer]; split
    exacts [same, leaves_map _ fun _ => same]
  | onlinePad n y b => exact leaves_map _ fun _ => same
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    exacts [(nomatch h), leaves_map _ fun _ => same]
  | fall => exact (hw trivial).elim
  | _ => cases h
def Valid (s : HiddenStore G) : Prop := (∀ c, .inl c ∈ s.names → c < s.names.length) ∧
  ∀ x ∈ s.made, x.2 < s.names.length ∧ ∀ x' ∈ s.made, x.1 = x'.1 ↔ x.2 = x'.2
theorem Valid.next {s s' : HiddenStore G} (v : Valid s) (n : Next s s') : Valid s' ∧ s'.names.length ≤ s.names.length + 1 := by
  obtain ⟨-, -, ⟨a, b⟩ | ⟨e, a, b, c⟩ | ⟨key, a, b, -⟩⟩ := n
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
/-- The names are numbered well, and all that is stated is plain. -/
structure Sound (s : HiddenStore G) : Prop where
  valid : Valid s
  items : ∀ c, Item s c → c < s.names.length
  plain : Plain s
theorem Sound.next {s s' : HiddenStore G} (v : Sound s) (n : Next s s') : Sound s' ∧ s'.names.length ≤ s.names.length + 1 := by
  have len : s.names.length ≤ s'.names.length := by
    obtain ⟨-, -, ⟨a, -⟩ | ⟨e, a, -⟩ | ⟨key, a, -⟩⟩ := n <;> simp [a]
  exact ⟨⟨(v.valid.next n).1, fun c u => (n.2.1.2.2 c u).elim (fun w => (v.items c w).trans_le len) id, fun p m => v.plain p (n.2.1.1 ▸ m)⟩,
    (v.valid.next n).2⟩
theorem Sound.naming {s : HiddenStore G} (v : Sound s) (h : Party G) : ∀ c ∈ s.naming h, c < s.names.length := fun c m => by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨x, m', e⟩ := List.mem_map.1 m; exact e ▸ (v.valid.2 x (List.mem_filter.1 m').1).1
  · obtain ⟨e, m, u⟩ := List.mem_filterMap.1 m
    obtain rfl : e = .inl c := by cases e <;> simp_all
    rcases List.mem_append.1 m with m | m
    · obtain ⟨x, m, u⟩ := List.mem_flatMap.1 m
      exact v.items c ⟨x.1, List.fst_mem_of_mem_zipIdx (List.mem_filter.1 m).1, u⟩
    · obtain ⟨x, m, u⟩ := List.mem_filterMap.1 m
      split_ifs at u; cases u' : x; rw [u'] at m u; cases u; exact v.valid.1 c (List.of_mem_zip m).1
/-- What the steps of a fall keep. -/
structure Kin (s s' : HiddenStore G) : Prop where
  names : s'.names = s.names
  made : s'.made = s.made
  shown : s'.disclosed = s.disclosed
  items : ∀ c, Item s' c → Item s c
  plain : Plain s → Plain s'
theorem Kin.sound {s s' : HiddenStore G} (h : Kin s s') (v : Sound s) : Sound s' :=
  ⟨by unfold Valid; rw [h.names, h.made]; exact v.valid, fun c u => h.names ▸ v.items c (h.items c u), h.plain v.plain⟩
theorem Kin.trans {s s' s'' : HiddenStore G} (h : Kin s s') (h' : Kin s' s'') : Kin s s'' :=
  ⟨h'.names.trans h.names, h'.made.trans h.made, h'.shown.trans h.shown, fun c u => h.items c (h'.items c u), fun u => h'.plain (h.plain u)⟩
theorem kin_opening (h : Party G) : Kin s (opening s h) := ⟨rfl, rfl, rfl, fun _ => id, id⟩
theorem kin_pair (e b) : Kin s (s.showPair e b) := ⟨rfl, rfl, rfl, fun _ => id, fun u p m => (List.mem_append.1 m).elim (u p) fun m => by
  rw [List.mem_singleton.1 m]; exact ⟨.inl rfl, _, rfl⟩⟩
theorem kin_source {n x} (m : ∀ c, .inl c ∈ x.items → Item s c) (c b) : Kin s (s.showSource n x c b) := ⟨rfl, rfl, rfl, fun d ⟨y, u, w⟩ =>
  (List.mem_or_eq_of_mem_set u).elim (fun u => ⟨y, u, w⟩) fun e => m d (by rw [e] at w; exact w),
  fun u p m => (List.mem_append.1 m).elim (u p) fun m => by rw [List.mem_singleton.1 m]; exact ⟨.inr rfl, _, rfl⟩⟩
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
  | wide n => cases h; exact (Only.each fun _ => g ..).map _
  | disclose n l =>
    cases h; cases e : s.names.getD n (.inr []) with
    | inl c => exact ⟨get n c e, fun _ => trivial⟩
    | inr b => trivial
  | _ => cases h
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
