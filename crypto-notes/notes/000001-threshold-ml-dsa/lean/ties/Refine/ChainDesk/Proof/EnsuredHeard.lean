import Refine.ChainDesk.Properties
import Refine.ChainStreams.Proof.Keeps
/-! # Announced blocks keep their invariant, and are drawn only on f' + 1 announcements -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open _root_.Consensus.Receipts (faults)
set_option linter.unusedSectionVars false

section
variable {K V : Type} [LinearOrder K]
theorem look_isSome {m : List (K × V)} {k : K} : (look m k).isSome ↔ ∃ x ∈ m, x.1 = k := by
  rw [← Option.ne_none_iff_isSome, Ne, look_eq_none]; push_neg; rfl
theorem Rises.eq_of_key {m : List (K × V)} (h : Rises m) {a b : K × V} (ha : a ∈ m) (hb : b ∈ m) (e : a.1 = b.1) : a = b := by
  have h1 := look_of_mem h (k := a.1) (v := a.2) ha
  have h2 := look_of_mem h (k := b.1) (v := b.2) hb
  rw [e, h2] at h1
  exact Prod.ext e (Option.some.inj h1).symm
theorem countP_erase_le (q : K × V → Bool) (m : List (K × V)) (k : K) : (erase m k).countP q ≤ m.countP q :=
  List.Sublist.countP_le List.filter_sublist
theorem countP_erase_mem (q : K × V → Bool) {m : List (K × V)} (h : Rises m) {x : K × V} (hx : x ∈ m) :
    (erase m x.1).countP q + (if q x then 1 else 0) = m.countP q := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  obtain ⟨k, v⟩ := x
  rw [erase_mid h]; simp only [List.countP_append, List.countP_cons]; omega
theorem countP_put (q : K × V → Bool) {m : List (K × V)} (h : Rises m) (k : K) (v : V) :
    (put m k v).countP q = (erase m k).countP q + (if q (k, v) then 1 else 0) := by
  rw [erase_eq h, put]; simp only [List.countP_append, List.countP_cons]; omega
end

variable {P : Type} [LinearOrder P]

theorem place_bounds {names : List P} {p : P} {k : ℕ} (h : place names p = some k) : 1 ≤ k ∧ k ≤ names.length := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  have := (List.findIdx?_eq_some_iff_getElem.1 hi).1
  omega

theorem Told.view_le {a b : Told} (h : a < b) : a.view ≤ b.view := by
  rcases Prod.Lex.lt_iff.1 h with c | c
  · exact le_of_lt c
  · exact le_of_eq c.1

/-- Voter k has announced the block. -/
def By (k : ℕ) (x : Told × Seen) : Bool := (look x.2.voters k).isSome
/-- Two blocks of one voter differ in their views. -/
def Apart (m : List (Told × Seen)) : Prop := ∀ k, ∀ a ∈ m, ∀ b ∈ m, By k a → By k b → a.1 ≠ b.1 → a.1.view ≠ b.1.view
def Voters (n largest : ℕ) (told : List (ℕ × ℕ)) (m : List (Told × Seen)) : Prop := ∀ x ∈ m, Rises x.2.voters ∧
  x.2.voters ≠ [] ∧ ∀ y ∈ x.2.voters, 1 ≤ y.1 ∧ y.1 ≤ n ∧ y.2 ≤ largest ∧ ∃ last ∈ look told y.1, x.1.view ≤ last

theorem apart_iff {h : Heard P} (hr : Rises h.seen) : (∀ k, (h.own k).Pairwise (·.1.view < ·.1.view)) ↔ Apart h.seen := by
  constructor
  · intro H k a ha b hb pa pb ne
    have : (h.own k).Pairwise fun a b : Told × Seen => a.1.view ≠ b.1.view := (H k).imp fun c => ne_of_lt c
    have ma : a ∈ h.own k := List.mem_filter.2 ⟨ha, pa⟩
    have mb : b ∈ h.own k := List.mem_filter.2 ⟨hb, pb⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mb
    rcases lt_trichotomy i j with c | rfl | c
    exacts [List.pairwise_iff_getElem.1 this i j hi hj c, absurd rfl ne,
      (List.pairwise_iff_getElem.1 this j i hj hi c).symm]
  · intro H k
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb c => ?_) (List.Pairwise.filter _ hr)
    have ha := List.mem_filter.1 ha
    have hb := List.mem_filter.1 hb
    exact lt_of_le_of_ne (Told.view_le c) (H k a ha.1 b hb.1 ha.2 hb.2 (ne_of_lt c))

theorem own_length (h : Heard P) (k : ℕ) : (h.own k).length = h.seen.countP (By k) := by
  rw [List.countP_eq_length_filter]; rfl

theorem Heard.good_iff {h : Heard P} {n : ℕ} : h.Good n ↔ 0 < h.length ∧ Rises h.seen ∧ Rises h.told ∧ Rises h.early ∧
    Voters n h.largest h.told h.seen ∧ (∀ k, h.seen.countP (By k) ≤ 64) ∧ Apart h.seen ∧ (∀ e ∈ h.early, e.2.length ≤ 64) ∧
    ∀ x ∈ h.seen, 4 ≤ n := by
  constructor
  · intro g
    exact ⟨g.length, g.maps.1, g.maps.2.1, g.maps.2.2, g.voters, fun k => own_length h k ▸ (g.few k).1,
      (apart_iff g.maps.1).1 fun k => (g.few k).2, g.early, fun x hx => g.four (List.ne_nil_of_mem hx)⟩
  · rintro ⟨a, b, c, d, e, f, g, i, j⟩
    exact { length := a, maps := ⟨b, c, d⟩, voters := e, early := i
            few := fun k => ⟨(own_length h k).symm ▸ f k, (apart_iff b).2 g k⟩
            four := fun ne => (List.exists_mem_of_ne_nil _ ne).elim j }

/-- Each record of m' is one of m with the same marks and some of its announcers. -/
def Sub (m' m : List (Told × Seen)) : Prop := ∀ a ∈ m', ∃ b ∈ m, b.1 = a.1 ∧ Rises a.2.voters ∧ a.2.voters ≠ [] ∧
  (∀ y ∈ a.2.voters, y ∈ b.2.voters) ∧ (a.2.lacks = some true → b.2.lacks = some true ∨ a.2.asked) ∧ (b.2.asked → a.2.asked)

theorem By.of_sub {k : ℕ} {a b : Told × Seen} (h : ∀ y ∈ a.2.voters, y ∈ b.2.voters) (p : By k a) : By k b := by
  obtain ⟨y, hy, e⟩ := look_isSome.1 p
  exact look_isSome.2 ⟨y, h y hy, e⟩
theorem Sub.apart {m' m} (s : Sub m' m) (h : Apart m) : Apart m' := by
  intro k a ha b hb pa pb ne
  obtain ⟨a', ha', ea, -, -, sa, -⟩ := s a ha
  obtain ⟨b', hb', eb, -, -, sb, -⟩ := s b hb
  rw [← ea, ← eb] at ne ⊢
  exact h k a' ha' b' hb' (By.of_sub sa pa) (By.of_sub sb pb) ne
theorem Sub.voters {m' m n largest told} (s : Sub m' m) (h : Voters n largest told m) : Voters n largest told m' := by
  intro a ha
  obtain ⟨b, hb, e, r, ne, sb, -⟩ := s a ha
  exact ⟨r, ne, fun y hy => e ▸ (h b hb).2.2 y (sb y hy)⟩
theorem Sub.asked {m' m : List (Told × Seen)} (s : Sub m' m) (h : ∀ x ∈ m, x.2.lacks = some true → x.2.asked) :
    ∀ x ∈ m', x.2.lacks = some true → x.2.asked := by
  intro a ha hl
  obtain ⟨b, hb, -, -, -, -, l, k⟩ := s a ha
  exact (l hl).elim (fun c => k (h b hb c)) id
theorem Sub.keys {m' m : List (Told × Seen)} (s : Sub m' m) {Q : Told → Prop} (h : ∀ x ∈ m, Q x.1) : ∀ x ∈ m', Q x.1 := by
  intro a ha
  obtain ⟨b, hb, e, -⟩ := s a ha
  exact e ▸ h b hb
theorem Sub.of_mem {m' m n largest told} (v : Voters n largest told m) (h : ∀ a ∈ m', a ∈ m) : Sub m' m :=
  fun a ha => ⟨a, h a ha, rfl, (v a (h a ha)).1, (v a (h a ha)).2.1, fun _ c => c, .inl, id⟩

theorem Heard.makeRoom_spec {h : Heard P} {n : ℕ} (g : h.Good n) (k : ℕ) :
    Rises (h.makeRoom k) ∧ Sub (h.makeRoom k) h.seen ∧ (∀ j, (h.makeRoom k).countP (By j) ≤ h.seen.countP (By j)) ∧
      (h.makeRoom k).countP (By k) ≤ 63 ∧
      ∀ x, (∀ s ∈ look h.seen x, ¬ By k (x, s)) → look (h.makeRoom k) x = look h.seen x := by
  obtain ⟨-, r, -, -, v, f, -⟩ := Heard.good_iff.1 g
  have len := own_length h k
  unfold Heard.makeRoom
  split
  · rename_i x s rest e
    have hm : (x, s) ∈ h.own k := by rw [e]; simp
    have hs := (List.mem_filter.1 hm).1
    have hk : By k (x, s) := (List.mem_filter.1 hm).2
    have other : ∀ y, (∀ t ∈ look h.seen y, ¬ By k (y, t)) → y ≠ x := by
      rintro y hy rfl; exact hy s (look_of_mem r hs) hk
    have er := countP_erase_mem (By k) r hs
    have fk := f k
    split_ifs with c1 c2
    · exact ⟨r, Sub.of_mem v fun _ c => c, fun _ => le_rfl, by omega, fun _ _ => rfl⟩
    · refine ⟨r.erase _, Sub.of_mem v fun _ c => (mem_erase.1 c).1, fun j => countP_erase_le .., ?_, fun y hy => ?_⟩
      · simp only [hk, if_true] at er; omega
      · rw [look_erase, if_neg (other y hy)]
    · refine ⟨r.put .., fun a ha => ?_, fun j => ?_, ?_, fun y hy => ?_⟩
      · rcases mem_put.1 ha with rfl | ⟨ha, -⟩
        · exact ⟨(x, s), hs, rfl, (v _ hs).1.erase _, c2, fun y hy => (mem_erase.1 hy).1, .inl, id⟩
        · exact Sub.of_mem v (m' := [a]) (by simpa using ha) a (by simp)
      · rw [countP_put _ r, ← countP_erase_mem (By j) r hs]
        by_cases c : By j (x, { s with voters := erase s.voters k })
        · have : By j (x, s) := By.of_sub (fun y hy => (mem_erase.1 hy).1) c
          simp [c, this]
        · simp [c]
      · have : ¬ By k (x, { s with voters := erase s.voters k }) := by simp [By, look_erase]
        rw [countP_put _ r]
        simp only [hk, if_true] at er
        simp only [this]; simp; omega
      · rw [look_put, if_neg (other y hy)]
  · rename_i e
    rw [e] at len
    exact ⟨r, Sub.of_mem v fun _ c => c, fun _ => le_rfl, by rw [← len]; simp, fun _ _ => rfl⟩

/-- The three ways of an announcement. -/
theorem Heard.have_cases (h : Heard P) (c : Chain P) (p : P) (x : Told) (size : ℕ) :
    h.have c p x size = (h, false, false) ∨
    (p ∈ c.names ∧ ∃ w, (w = (look h.early p).getD [] ∨ ((look h.early p).getD []).length < 64 ∧
      w = (look h.early p).getD [] ++ [(x, size)]) ∧ h.have c p x size = ({ h with early := put h.early p w }, false, false)) ∨
    ∃ k s, place c.voters p = some k ∧ 4 ≤ c.voters.length ∧ x.height / h.length = (c.height + 1) / h.length ∧ size ≤ h.largest ∧
      (∀ last ∈ look h.told k, last < x.view) ∧ s = (look (h.makeRoom k) x).getD {} ∧
      ∃ ask : Bool, (ask ↔ faults c.voters.length < (put s.voters k size).length ∧ s.asked = false) ∧
        (h.have c p x size).1 = { h with
          told := put h.told k x.view
          seen := put (h.makeRoom k) x { s with voters := put s.voters k size, asked := s.asked || ask } } ∧
        (h.have c p x size).2.2 = ask := by
  unfold Heard.have
  dsimp only
  split_ifs with c1 c2
  · exact .inr (.inl ⟨c1.2, _, .inr ⟨c2, rfl⟩, rfl⟩)
  · exact .inr (.inl ⟨c1.2, _, .inl rfl, rfl⟩)
  · split
    · exact .inl rfl
    · rename_i k e
      split_ifs with c3
      · exact .inr (.inr ⟨k, _, e, c3.2.1, c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2, rfl, _, by simp, rfl, rfl⟩)
      · exact .inl rfl

/-- A voter's blocks lie below a view above its last one. -/
theorem Voters.below {n largest told m} (v : Voters n largest told m) {k view : ℕ} (hl : ∀ last ∈ look told k, last < view)
    {a : Told × Seen} (ha : a ∈ m) (p : By k a) : a.1.view < view := by
  obtain ⟨y, hy, rfl⟩ := look_isSome.1 p
  obtain ⟨-, -, -, last, e, le⟩ := (v a ha).2.2 y hy
  exact lt_of_le_of_lt le (hl last e)

theorem Heard.have_good {h : Heard P} {n : ℕ} (g : h.Good n) (c : Chain P) (hn : c.voters.length ≤ n) (p x size) :
    (h.have c p x size).1.Good n := by
  obtain ⟨l, r, rt, re, v, f, ap, ea, fo⟩ := Heard.good_iff.1 g
  rcases h.have_cases c p x size with e | ⟨-, w, hw, e⟩ | ⟨k, s, hk, h4, -, hs, hl, es, ask, -, e, -⟩
  · rw [e]; exact g
  · rw [e]
    refine Heard.good_iff.2 ⟨l, r, rt, re.put .., v, f, ap, fun y hy => ?_, fo⟩
    have old : ((look h.early p).getD []).length ≤ 64 := by
      cases o : look h.early p with
      | none => simp
      | some z => exact ea _ (mem_of_look o)
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    · rcases hw with rfl | ⟨c, rfl⟩
      · exact old
      · simp; omega
    · exact ea _ hy
  · rw [e]
    obtain ⟨r1, sub, c1, c2, -⟩ := Heard.makeRoom_spec g k
    have v1 := sub.voters v
    have a1 := sub.apart ap
    have pb := place_bounds hk
    have old : (look (h.makeRoom k) x = some s ∧ (x, s) ∈ h.makeRoom k) ∨ (look (h.makeRoom k) x = none ∧ s.voters = []) := by
      cases o : look (h.makeRoom k) x with
      | none => rw [o] at es; exact .inr ⟨rfl, by rw [es]; rfl⟩
      | some z => rw [o] at es; exact .inl ⟨by rw [es]; rfl, es ▸ mem_of_look o⟩
    have mono : ∀ a ∈ h.makeRoom k, ∀ y ∈ a.2.voters, ∃ last ∈ look (put h.told k x.view) y.1, a.1.view ≤ last := by
      intro a ha y hy
      rw [look_put]
      split_ifs with c
      · exact ⟨_, rfl, le_of_lt (v1.below hl ha (look_isSome.2 ⟨y, hy, c⟩))⟩
      · exact ((v1 a ha).2.2 y hy).2.2.2
    have byj : ∀ j, j ≠ k → By j (x, { s with voters := put s.voters k size, asked := s.asked || ask }) →
        (x, s) ∈ h.makeRoom k ∧ By j (x, s) := by
      intro j hj b
      have b' : By j (x, s) := by simpa [By, look_put, hj] using b
      rcases old with o | o
      · exact ⟨o.2, b'⟩
      · simp [By, o.2] at b'
    refine Heard.good_iff.2 ⟨l, r1.put .., rt.put .., re, fun a ha => ?_, fun j => ?_, ?_, ea, fun _ _ => h4.trans hn⟩
    · rcases mem_put.1 ha with rfl | ⟨ha, -⟩
      · have rs : Rises s.voters := by
          rcases old with o | o
          · exact (v1 _ o.2).1
          · rw [o.2]; exact List.Pairwise.nil
        refine ⟨rs.put .., by simp [put], fun y hy => ?_⟩
        rcases mem_put.1 hy with rfl | ⟨hy, -⟩
        · exact ⟨pb.1, by dsimp only; omega, hs, _, by rw [look_put, if_pos rfl]; rfl, le_rfl⟩
        · rcases old with o | o
          · have := (v1 _ o.2).2.2 y hy
            exact ⟨this.1, this.2.1, this.2.2.1, mono _ o.2 y hy⟩
          · simp [o.2] at hy
      · exact ⟨(v1 a ha).1, (v1 a ha).2.1, fun y hy =>
          ⟨((v1 a ha).2.2 y hy).1, ((v1 a ha).2.2 y hy).2.1, ((v1 a ha).2.2 y hy).2.2.1, mono a ha y hy⟩⟩
    · dsimp only
      rw [countP_put _ r1]
      have le := countP_erase_le (By j) (h.makeRoom k) x
      have := c1 j
      have := f j
      split_ifs with b
      · by_cases hj : j = k
        · subst hj; omega
        · have := countP_erase_mem (By j) r1 (byj j hj b).1
          simp only [(byj j hj b).2, if_true] at this
          omega
      · omega
    · have half : ∀ j, ∀ b ∈ h.makeRoom k, b.1 ≠ x →
          By j (x, { s with voters := put s.voters k size, asked := s.asked || ask }) → By j b → x.view ≠ b.1.view := by
        intro j b hb ne pa qb
        by_cases hj : j = k
        · subst hj; exact ne_of_gt (v1.below hl hb qb)
        · exact a1 j _ (byj j hj pa).1 b hb (byj j hj pa).2 qb ne.symm
      intro j a ha b hb pa pb ne
      rcases mem_put.1 ha with rfl | ⟨ha, na⟩ <;> rcases mem_put.1 hb with rfl | ⟨hb, nb⟩
      · exact absurd rfl ne
      · exact half j b hb nb pa pb
      · exact (half j a ha na pb pa).symm
      · exact a1 j a ha b hb pa pb ne

theorem Heard.have_marks {h : Heard P} {n : ℕ} (g : h.Good n) (c : Chain P) (p x size) :
    (h.have c p x size).1.length = h.length ∧ (h.have c p x size).1.largest = h.largest ∧
      (h.Asked → (h.have c p x size).1.Asked) ∧
      (∀ e, (c.height + 1) / h.length ≤ e → h.Within e → (h.have c p x size).1.Within e) ∧
      ((∀ y ∈ h.early, y.1 ∈ c.names) → ∀ y ∈ (h.have c p x size).1.early, y.1 ∈ c.names) := by
  rcases h.have_cases c p x size with e | ⟨hp, w, -, e⟩ | ⟨k, s, -, -, hh, -, -, es, ask, -, e, -⟩
  · rw [e]; exact ⟨rfl, rfl, id, fun _ _ => id, id⟩
  · rw [e]
    refine ⟨rfl, rfl, id, fun _ _ => id, fun H y hy => ?_⟩
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    exacts [hp, H y hy]
  · rw [e]
    obtain ⟨-, sub, -⟩ := Heard.makeRoom_spec g k
    refine ⟨rfl, rfl, fun H a ha hl => ?_, fun e he H a ha => ?_, id⟩
    · rcases mem_put.1 ha with rfl | ⟨ha, -⟩
      · cases o : look (h.makeRoom k) x with
        | none => rw [o] at es; rw [es] at hl; simp at hl
        | some z =>
          rw [o] at es
          have := sub.asked H _ (mem_of_look o) (by rw [es] at hl; exact hl)
          rw [es]; simp only [Option.getD_some] at this ⊢; simp [this]
      · exact sub.asked H a ha hl
    · rcases mem_put.1 ha with rfl | ⟨ha, -⟩
      · exact hh ▸ he
      · exact sub.keys (Q := fun t => t.height / h.length ≤ e) H a ha

theorem Heard.change_good {h : Heard P} {n : ℕ} (g : h.Good n) (x : Told) (f : Seen → Seen)
    (hv : ∀ s, (f s).voters = s.voters) : (h.change x f).Good n := by
  obtain ⟨l, r, rt, re, v, fw, ap, ea, fo⟩ := Heard.good_iff.1 g
  unfold Heard.change
  cases o : look h.seen x with
  | none => exact g
  | some s =>
    have hs := mem_of_look o
    have back : ∀ a ∈ put h.seen x (f s), ∃ b ∈ h.seen, b.1 = a.1 ∧ b.2.voters = a.2.voters := by
      intro a ha
      rcases mem_put.1 ha with rfl | ⟨ha, -⟩
      exacts [⟨(x, s), hs, rfl, (hv s).symm⟩, ⟨a, ha, rfl, rfl⟩]
    refine Heard.good_iff.2 ⟨l, r.put .., rt, re, fun a ha => ?_, fun j => ?_, fun j a ha c hc pa pc ne => ?_, ea,
      fun _ _ => fo _ hs⟩
    · obtain ⟨b, hb, e1, e2⟩ := back a ha
      rw [← e1, ← e2]; exact v b hb
    · simp only [Option.map_some, Option.getD_some]
      have : By j (x, f s) = By j (x, s) := by simp [By, hv]
      rw [countP_put _ r, this, countP_erase_mem (By j) r hs]
      exact fw j
    · obtain ⟨a', ha', e1, e2⟩ := back a ha
      obtain ⟨c', hc', e3, e4⟩ := back c hc
      rw [← e1, ← e3] at ne ⊢
      exact ap j a' ha' c' hc' (by simpa [By, e2] using pa) (by simpa [By, e4] using pc) ne
theorem Heard.change_marks (h : Heard P) (x : Told) (f : Seen → Seen)
    (hf : ∀ s ∈ look h.seen x, (s.lacks = some true → s.asked) → (f s).lacks = some true → (f s).asked) :
    (h.Asked → (h.change x f).Asked) ∧ ∀ e, h.Within e → (h.change x f).Within e := by
  unfold Heard.change
  cases o : look h.seen x with
  | none => exact ⟨id, fun _ => id⟩
  | some s =>
    refine ⟨fun H a ha => ?_, fun e H a ha => ?_⟩ <;> rcases mem_put.1 ha with rfl | ⟨ha, -⟩
    exacts [hf s o (H _ (mem_of_look o)), H a ha, H (x, s) (mem_of_look o), H a ha]

theorem Heard.voted_good {h : Heard P} {n : ℕ} (g : h.Good n) (x : Told) : (h.voted x).Good n :=
  Heard.change_good g x _ fun _ => rfl
theorem Heard.taken_good {h : Heard P} {n : ℕ} (g : h.Good n) (x : Told) : (h.taken x).1.Good n :=
  Heard.change_good g x _ fun _ => rfl
theorem Heard.held_good {h : Heard P} {n : ℕ} (g : h.Good n) (x : Told) (b : Bool) : (h.held x b).1.Good n := by
  unfold Heard.held
  split_ifs
  exacts [Heard.change_good g x _ fun _ => rfl, g]
theorem Heard.finalized_spec {h : Heard P} {n : ℕ} (g : h.Good n) (height : ℕ) : (h.finalized height).Good n ∧
    (h.Asked → (h.finalized height).Asked) ∧ ∀ e, h.Within e → (h.finalized height).Within e := by
  obtain ⟨l, r, rt, re, v, fw, ap, ea, fo⟩ := Heard.good_iff.1 g
  have sub : Sub (h.finalized height).seen h.seen := Sub.of_mem v fun a ha => (List.mem_filter.1 ha).1
  exact ⟨Heard.good_iff.2 ⟨l, r.filter _, rt, re, sub.voters v,
    fun j => le_trans (List.Sublist.countP_le List.filter_sublist) (fw j), sub.apart ap, ea,
    fun a ha => fo a (List.mem_filter.1 ha).1⟩,
    fun H a ha => H a (List.mem_filter.1 ha).1, fun e H a ha => H a (List.mem_filter.1 ha).1⟩
theorem Heard.finalized_good {h : Heard P} {n : ℕ} (g : h.Good n) (height : ℕ) : (h.finalized height).Good n :=
  (Heard.finalized_spec g height).1

/-- With no announced block, views may start again. -/
theorem Heard.cleared_good {h : Heard P} {n : ℕ} (g : h.Good n) (e : h.seen = []) :
    ({ h with told := [], early := [] } : Heard P).Good n :=
  Heard.good_iff.2 ⟨g.length, g.maps.1, List.Pairwise.nil, List.Pairwise.nil, by simp [Voters, e], by simp [e],
    by simp [Apart, e], by simp, by simp [e]⟩

theorem Heard.begin_ind (h : Heard P) (c : Chain P) (I : Heard P → Prop) (h0 : I { h with told := [], early := [] })
    (hs : ∀ r p x size, I r → I (r.have c p x size).1) : I (h.begin c).1 := by
  unfold Heard.begin
  refine List.foldlRecOn (motive := fun r : Heard P × Bool × List Told => I r.1) _ _ h0 fun r hr y _ => hs _ _ _ _ hr
theorem Heard.begin_good {h : Heard P} {n : ℕ} (g : h.Good n) (e : h.seen = []) (c : Chain P) (hn : c.voters.length ≤ n) :
    (h.begin c).1.Good n :=
  h.begin_ind c (·.Good n) (Heard.cleared_good g e) fun _ p x size hr => Heard.have_good hr c hn p x size

theorem announcements : Announcements := by
  intro P _ h c e Kept he ⟨g, ha, hw⟩
  refine ⟨fun p x size => ?_, fun x => ⟨?_, ?_⟩, fun x b => ?_, fun height => ⟨?_, fun hl => ?_⟩, fun h0 => ?_⟩
  · have := Heard.have_marks g c p x size
    exact ⟨Heard.have_good g c le_rfl p x size, this.2.2.1 ha, this.2.2.2.1 e he hw⟩
  · have := h.change_marks x (fun s => { s with lacks := some false, asked := true }) (by simp)
    exact ⟨Heard.voted_good g x, this.1 ha, this.2 e hw⟩
  · have := h.change_marks x (fun s => { s with lacks := some false }) (by simp)
    exact ⟨Heard.taken_good g x, this.1 ha, this.2 e hw⟩
  · refine ⟨Heard.held_good g x b, ?_⟩
    unfold Heard.held
    split_ifs with q
    · obtain ⟨t, ht, hq, -⟩ := q
      have := h.change_marks x (fun s => { s with lacks := some (!b) }) fun s hs _ _ => by
        rw [Option.mem_unique hs ht]; exact hq
      exact ⟨this.1 ha, this.2 e hw⟩
    · exact ⟨ha, hw⟩
  · have := Heard.finalized_spec g height
    exact ⟨this.1, this.2.1 ha, this.2.2 e hw⟩
  · refine List.filter_eq_nil_iff.2 fun a hx => ?_
    have h1 : a.1.height / h.length < e + 1 := Nat.lt_succ_of_le (hw a hx)
    have := (Nat.div_lt_iff_lt_mul g.length).1 h1
    simp; omega
  · have := h.begin_ind c (fun r => r.length = h.length ∧ Kept r ∧ ∀ y ∈ r.early, y.1 ∈ c.names)
      ⟨rfl, ⟨Heard.cleared_good g h0, ha, hw⟩, by simp⟩ (by
        rintro r p x size ⟨l, ⟨g, a, w⟩, ea⟩
        have := Heard.have_marks g c p x size
        exact ⟨this.1.trans l, ⟨Heard.have_good g c le_rfl p x size, this.2.2.1 a, this.2.2.2.1 e (l ▸ he) w⟩,
          this.2.2.2.2 ea⟩)
    exact ⟨this.2.1, List.forall_iff_forall_mem.2 this.2.2⟩

theorem Heard.makeRoom_same (h : Heard P) (k : ℕ) : ∀ a ∈ h.makeRoom k, ∃ b ∈ h.seen, b.1 = a.1 ∧
    (∀ y ∈ a.2.voters, y ∈ b.2.voters) ∧ b.2.lacks = a.2.lacks ∧ b.2.asked = a.2.asked := by
  have same : ∀ a ∈ h.seen, ∃ b ∈ h.seen, b.1 = a.1 ∧ (∀ y ∈ a.2.voters, y ∈ b.2.voters) ∧ b.2.lacks = a.2.lacks ∧
      b.2.asked = a.2.asked := fun a ha => ⟨a, ha, rfl, fun _ => id, rfl, rfl⟩
  unfold Heard.makeRoom
  split
  · rename_i x s rest e
    have hs : (x, s) ∈ h.seen := (List.mem_filter.1 (show (x, s) ∈ h.own k by rw [e]; simp)).1
    split_ifs
    · exact same
    · exact fun a ha => same a (mem_erase.1 ha).1
    · intro a ha
      rcases mem_put.1 ha with rfl | ⟨ha, -⟩
      exacts [⟨(x, s), hs, rfl, fun y hy => (mem_erase.1 hy).1, rfl, rfl⟩, same a ha]
  · exact same

/-- The voters that have announced x. -/
noncomputable def announcers (voters : List P) (log : List (P × Told)) (x : Told) : ℕ :=
  (voters.toFinset.filter fun p => (p, x) ∈ log).card
theorem announcers_mono (voters : List P) (log : List (P × Told)) (y : P × Told) (x : Told) :
    announcers voters log x ≤ announcers voters (y :: log) x :=
  Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, List.mem_cons_of_mem _ hp.2⟩
theorem le_announcers {voters : List P} {log : List (P × Told)} {x : Told} {m : List (ℕ × ℕ)} (r : Rises m)
    (h : ∀ y ∈ m, ∃ p, place voters p = some y.1 ∧ (p, x) ∈ log) : m.length ≤ announcers voters log x := by
  have nd : (m.map (·.1)).Nodup := List.pairwise_map.2 (List.Pairwise.imp ne_of_lt r)
  rw [← List.length_map (·.1), ← List.toFinset_card_of_nodup nd]
  refine le_trans (Finset.card_le_card fun k hk => ?_) (Finset.card_image_le (f := fun p => (place voters p).getD 0))
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
  obtain ⟨p, e, hp⟩ := h y hy
  refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ?_, hp⟩, by rw [e]; rfl⟩
  obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨lt, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  simp only [decide_eq_true_eq] at q
  exact q ▸ List.getElem_mem lt

/-- The announcers of a record stand in the log, and a record that asked, with no vote or draw, had more than f'. -/
def Logged (voters : List P) (log : List (P × Told)) (x : Told × Seen) : Prop :=
  (∀ y ∈ x.2.voters, ∃ p, place voters p = some y.1 ∧ (p, x.1) ∈ log) ∧ (x.2.lacks = some true → x.2.asked) ∧
    (x.2.asked → x.2.lacks ≠ some false → faults voters.length < announcers voters log x.1)
theorem Logged.more {voters : List P} {log x} (h : Logged voters log x) (y : P × Told) : Logged voters (y :: log) x :=
  ⟨fun z hz => let ⟨p, e, hp⟩ := h.1 z hz; ⟨p, e, List.mem_cons_of_mem _ hp⟩, h.2.1,
    fun a b => lt_of_lt_of_le (h.2.2 a b) (announcers_mono ..)⟩
theorem Heard.change_logged {voters : List P} {log} {h : Heard P} (H : ∀ x ∈ h.seen, Logged voters log x) (x : Told)
    (f : Seen → Seen) (hf : ∀ s ∈ look h.seen x, Logged voters log (x, s) → Logged voters log (x, f s)) :
    ∀ y ∈ (h.change x f).seen, Logged voters log y := by
  unfold Heard.change
  cases o : look h.seen x with
  | none => exact H
  | some s =>
    intro a ha
    rcases mem_put.1 ha with rfl | ⟨ha, -⟩
    exacts [hf s o (H _ (mem_of_look o)), H a ha]

theorem draws : Draws := by
  intro P _ h c g
  obtain ⟨-, r, -, -, v, -, ap, -⟩ := Heard.good_iff.1 g
  refine ⟨fun p x size ha => ?_, fun view f => ?_⟩
  · rcases h.have_cases c p x size with e | ⟨-, w, -, e⟩ | ⟨k, s, -, -, -, -, hl, es, ask, hask, e, e'⟩
    · simp [e] at ha
    · simp [e] at ha
    · rw [e'] at ha
      have same := (Heard.makeRoom_spec g k).2.2.2.2 x fun t ht b => lt_irrefl _ (v.below hl (mem_of_look ht) b)
      refine ⟨fun t ht => ?_, _, by rw [e]; dsimp only; rw [look_put, if_pos rfl]; rfl, by simp [ha], (hask.1 ha).1⟩
      have := (hask.1 ha).2
      rw [es, same, Option.mem_def.1 ht] at this
      exact this
  · set L := h.seen.filter fun x => decide (x.1.view = view ∧ f < x.2.voters.length) with hL
    have mem : ∀ x ∈ L, x ∈ h.seen ∧ x.1.view = view ∧ f < x.2.voters.length := fun x hx => by
      simpa [hL] using hx
    have nd : (L.flatMap fun x => x.2.voters.map (·.1)).Nodup := by
      refine List.nodup_flatMap.2 ⟨fun x hx => (v x (mem x hx).1).1.nodup, ?_⟩
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb lt => ?_) (List.Pairwise.filter _ r)
      intro k ka kb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ka
      obtain ⟨z, hz, e⟩ := List.mem_map.1 kb
      exact ap y.1 a (mem a ha).1 b (mem b hb).1 (look_isSome.2 ⟨y, hy, rfl⟩) (look_isSome.2 ⟨z, hz, e⟩) (ne_of_lt lt)
        ((mem a ha).2.1.trans (mem b hb).2.1.symm)
    have sub : (L.flatMap fun x => x.2.voters.map (·.1)) ⊆ List.range' 1 c.voters.length := by
      intro k hk
      obtain ⟨x, hx, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
      have := (v x (mem x hx).1).2.2 y hy
      simp; omega
    have le := (List.subperm_of_subset nd sub).length_le
    have lo := List.card_nsmul_le_sum (L.map fun x => (x.2.voters.map (·.1)).length) (f + 1) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have := (mem x hx).2.2
      simp; omega)
    rw [List.countP_eq_length_filter, ← hL]
    rw [List.length_flatMap, List.length_range'] at le
    simpa using le_trans lo le

end Refine.ChainDesk.Spec
