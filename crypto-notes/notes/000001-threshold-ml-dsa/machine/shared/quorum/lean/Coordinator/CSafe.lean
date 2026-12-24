import Coordinator.CForm
/-! What the coordinator in a dispute keeps of honest parties is true. -/
namespace Threshold.Moulin.Out.C
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical DisputeCoord
variable {o : Ops} {c : Case} {D : DisputeCoord} {l : Nat} {a : Bytes} {ans : Nat → Bytes → Bytes} {m : Com} {d : Nat} {F : Nat → Option File}

structure Bar (o : Ops) (c : Case) (ans : Nat → Bytes → Bytes) (m : Com) (d : Nat) (F : Nat → Option File) : Prop where
  filed : Filed o ans m d c.name F
  reads : ∃ inp file, c.Reads inp file
  par : c.f = m.f ∧ c.N = m.N
/-- The call for l after the name. -/
noncomputable def text (c : Case) (D : DisputeCoord) (l : Nat) : Bytes :=
  l :: if D.step = 2 then 2 :: c.i :: aim c l :: (bytesOf D.dg ++ note c D l) else match c.st with
    | none => [0]
    | some st => if D.step = 1 then 1 :: (encClaim st ++ c.tk)
        else 3 :: (encClaim st ++ (List.range c.N).flatMap fun u => if u = c.i then note c D l else D.pass u)
theorem dial_text (h : D.out l = true) : (D.dial c l).2 = 13 :: (bytesOf c.name ++ text c D l) := if_neg (not_not_intro h)
theorem Bar.facts (B : Bar o c ans m d F) : m.N ≤ 128 ∧ c.i < m.N ∧ (c.st = none → ∀ l, aim c l = l) ∧ ∀ st, c.st = some st → (∀ l, aim c l = st.j.val) ∧
    ClaimOk st ∧ Small st.ty ∧ st.Form ∧ st.name = c.name ∧ st.i.val = c.i ∧ st.j.val < m.N ∧ st.j ≠ st.i ∧
    c.tk.length = if (encClaim st ++ c.tk)[131]? = some 3 then 32 else 0 := by
  obtain ⟨inp, file, -, -, -, -, a, b, r⟩ := B.reads
  rw [B.par.2] at a b r
  refine ⟨a, b, fun e l => by rw [aim, e]; rfl, fun st e => ⟨fun l => by rw [aim, e]; rfl, ?_⟩⟩
  rw [e] at r
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, rfl, r9⟩ := r
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r9⟩
theorem Bar.aim_ok (B : Bar o c ans m d F) (hl : l < m.N) (ne : l ≠ c.i) : aim c l < m.N ∧ aim c l ≠ c.i := by
  obtain ⟨-, -, a, b⟩ := B.facts
  cases e : c.st with
  | none => rw [a e]; exact ⟨hl, ne⟩
  | some st => obtain ⟨k, -, -, -, -, u, v, w, -⟩ := b st e; rw [k, ← u]; exact ⟨v, fun z => w (Fin.ext z)⟩
theorem Bar.some (B : Bar o c ans m d F) {b} (ne : ans l (bytesOf c.name ++ b) ≠ []) : ∃ x, F l = some x := by
  cases e : F l with
  | none => rw [B.filed.ans, e] at ne; exact absurd rfl ne
  | some x => exact ⟨x, rfl⟩
theorem note_length (B : Bar o c ans m d F) (h : Form o c D) (n : D.notes ≠ none) (hl : l < m.N) (ne : l ≠ c.i) : (note c D l).length = 32 := by
  obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 n
  have := B.facts.2.1
  rw [DisputeCoord.note, e, Option.getD_some, cut, List.length_take, List.length_drop, (h.notes.2 b e).1, B.par.2]
  split <;> omega
variable (B : Bar o c ans m d F)
include B
theorem says1 {x} (f : F c.i = some x) (s : D.step = 1) (e : a = ans c.i (bytesOf c.name ++ text c D c.i)) (ne : a ≠ []) :
    ¬ Bad c D c.i a ∧ ∀ b dg, Made o c a b dg → (∀ l, l < m.N → l ≠ c.i → cut b (32 * ix c.i l) 32 = nt o d c.name (x.pk (pl l)) dg c.i l c.i) ∧
      ∀ st, c.st = some st → Printed o (x.pk st.j) st ∧ ¬ Agrees o (x.pk st.j) st := by
  obtain ⟨hN, hi, -, k⟩ := B.facts
  have en := (B.filed.file _ _ f).2.2.1
  rw [B.filed.ans, f, Option.elim, text, if_neg (by omega)] at e
  rw [Bad, if_pos s, Classical.not_not]
  unfold Made
  rw [B.par.2]
  cases z : c.st with
  | none =>
    rw [z] at e
    obtain ⟨u, v⟩ := says_row hN hi en e
    exact ⟨u, fun b dg y => y.elim (fun ⟨_, y, _⟩ => nomatch y) fun ⟨_, _, y1, y2⟩ => ⟨y1 ▸ y2 ▸ v, nofun⟩⟩
  | some st =>
    obtain ⟨-, k1, k2, -, -, -, -, -, k3⟩ := k st z
    simp only [z, if_pos s] at e
    obtain ⟨u, v, w⟩ := says_accuse hN hi en k1 k2 k3 e ne
    exact ⟨u, fun b dg y => y.elim (fun ⟨_, y, _, y1, y2⟩ => by cases y; exact ⟨y1 ▸ y2 ▸ v, fun _ y => by cases y; exact w⟩) fun y => nomatch y.1⟩
theorem says2 (h : Form o c D) {y} (f : F l = some y) (s : D.step = 2) (ne : l ≠ c.i) : ans l (bytesOf c.name ++ text c D l) =
    if note c D l = nt o d c.name (y.pk (pl c.i)) D.dg c.i l c.i then
      1 :: (if aim c l = l then [] else nt o d c.name (y.pk (pl (aim c l))) D.dg l (aim c l) c.i) else [0] := by
  obtain ⟨hl, -, en, -⟩ := B.filed.file _ _ f
  rw [B.filed.ans, f, Option.elim, text, if_pos s]
  exact says_witness B.facts.1 B.facts.2.1 en hl (B.aim_ok hl ne).1 ne (B.aim_ok hl ne).2 _ (note_length B h (h.notes.1 (.inl s)) hl ne)
theorem says3 (h : Form o c D) {y st} (z : c.st = some st) (f : F st.j.val = some y) (s : D.step = 3) (e : a = ans st.j.val (bytesOf c.name ++ text c D st.j.val)) :
    (y.pk st.i).length = 64 ∧ (a = [] ∨ a = y.pk st.i) ∧ (Fits o (y.pk st.i) st → ∀ Z : List Nat, Z.Nodup → (c.i ∈ Z ∨ m.f < Z.length) →
      (∀ l ∈ Z, l < m.N ∧ l ≠ st.j.val ∧ (if l = c.i then note c D st.j.val else D.pass l) = nt o d c.name (y.pk (pl l)) D.dg l st.j.val c.i) →
      a = y.pk st.i) := by
  obtain ⟨hN, hi, -, k⟩ := B.facts
  obtain ⟨-, k1, k2, k3, k4, k5, k6, k7, -⟩ := k st z
  obtain ⟨hl, -, en, ln⟩ := B.filed.file _ _ f
  have ne : st.j.val ≠ c.i := fun u => k7 (Fin.ext (u.trans k5.symm))
  obtain ⟨b, eb⟩ := Option.ne_none_iff_exists'.1 (h.notes.1 (.inr s))
  rw [B.filed.ans, f, Option.elim, text, if_neg (by omega)] at e
  simp only [z, if_neg (show ¬ D.step = 1 by omega), B.par.2] at e
  obtain ⟨u, v⟩ := says_show hN hi en k1 k2 (fun u => by
    split
    · exact note_length B h (h.notes.1 (.inr s)) hl ne
    · exact h.pass u) k5 k6 e
  rw [(h.notes.2 b eb).2 st z]
  exact ⟨by have := ln _ hi ne.symm; rwa [← k5, show Fin.ofNat 256 st.i.val = st.i from pl_self _] at this, u.imp_right (·.1),
    fun t => v k4 k3 k7 t.1 t.2⟩
theorem not_bad (h : Form o c D) (op : D.opn l = true) (e : a = ans l (bytesOf c.name ++ text c D l)) (ne : a ≠ []) : ¬ Bad c D l a := by
  obtain ⟨y, f⟩ := B.some (e ▸ ne)
  rcases h.calls l op with ⟨s, rfl, -⟩ | ⟨s, -, n⟩ | ⟨s, rfl⟩
  · exact (says1 B f s e ne).1
  · rw [Bad, if_neg (by omega), if_pos s, e, says2 B h f s n]
    split
    · exact fun z => z.2 ⟨rfl, by split; rfl; rw [List.length_cons, nt_len]⟩
    · exact fun z => z.1 rfl
  · obtain ⟨st, z⟩ := Option.ne_none_iff_exists'.1 (h.few s).2
    rw [(B.facts.2.2.2 st z).1] at e f
    obtain ⟨u, v, -⟩ := says3 B h z f s e
    rw [Bad, if_neg (by omega), if_neg (by omega), v.resolve_left ne, u]; exact fun z => z rfl

omit B
/-- A key other than that of the honest accuser has met the fingerprint. -/
def Slip (o : Ops) (c : Case) (F : Nat → Option File) (D : DisputeCoord) : Prop :=
  ∃ x st, F c.i = some x ∧ c.st = some st ∧ Fits o D.key st ∧ Printed o (x.pk st.j) st ∧ ¬ Agrees o (x.pk st.j) st
structure Safe (o : Ops) (c : Case) (m : Com) (d : Nat) (F : Nat → Option File) (D : DisputeCoord) : Prop where
  named : ∀ l, l < m.N → l ∉ m.bad → D.named l = true → Slip o c F D
  notes : c.i ∉ m.bad → D.notes ≠ none → ∃ x, F c.i = some x ∧
    (∀ l, l < m.N → l ≠ c.i → note c D l = nt o d c.name (x.pk (pl l)) D.dg c.i l c.i) ∧
    ∀ st, c.st = some st → Printed o (x.pk st.j) st ∧ ¬ Agrees o (x.pk st.j) st
  said : ∀ l, l < m.N → l ∉ m.bad → D.said l ≠ 0 → ∃ y, F l = some y ∧
    (D.said l = 1 ∧ note c D l ≠ nt o d c.name (y.pk (pl c.i)) D.dg c.i l c.i ∨ D.said l = 2 ∧ note c D l = nt o d c.name (y.pk (pl c.i)) D.dg c.i l c.i ∧
      (aim c l ≠ l → D.pass l = nt o d c.name (y.pk (pl (aim c l))) D.dg l (aim c l) c.i))
theorem Safe.init : Safe o c m d F {} := ⟨nofun, fun _ z => absurd rfl z, fun _ _ _ z => absurd rfl z⟩
include B
theorem Safe.take (h : Form o c D) (S : Safe o c m d F D)
    (ev : D.opn l = true → l < m.N → l ∉ m.bad → a = [] ∨ a = ans l (bytesOf c.name ++ text c D l)) : Safe o c m d F (D.take o c l a) := by
  refine take_cases (fun _ => S) fun op Z eZ => ?_
  subst eZ
  have two : D.step = 2 → l < m.N → l ∉ m.bad → a ≠ [] → ∃ y, F l = some y ∧ a = _ := fun s u v ne =>
    have e := (ev op u v).resolve_left ne
    (B.some (e ▸ ne)).imp fun _ f => ⟨f, e.trans (says2 B h f s (by have := h.calls l op; omega))⟩
  refine ⟨fun _ => ⟨S.named, S.notes, S.said⟩, fun ne bad => ⟨fun u a1 a2 z => ?_, S.notes, S.said⟩,
    fun s ne b dg md => ⟨S.named, fun hi _ => ?_, fun u _ _ z => absurd (h.early.1 (by omega) u) z⟩,
    fun s e => ⟨S.named, S.notes, fun u a1 a2 z => ?_⟩, fun s y => ⟨S.named, S.notes, fun u a1 a2 z => ?_⟩,
    fun s1 s2 st e ft => ⟨fun u a1 a2 z => ?_, S.notes, S.said⟩⟩
  · rcases upd_or.1 z with rfl | z
    · exact absurd bad (not_bad B h op ((ev op a1 a2).resolve_left ne) ne)
    · exact S.named u a1 a2 z
  · obtain rfl : l = c.i := by have := h.calls l op; omega
    have e := (ev op B.facts.2.1 hi).resolve_left ne
    obtain ⟨x, f⟩ := B.some (e ▸ ne)
    exact ⟨x, f, (says1 B f s e ne).2 b dg md⟩
  · by_cases k : u = l
    · subst k
      obtain ⟨y, f, g⟩ := two s a1 a2 (e ▸ nofun)
      exact ⟨y, f, .inl ⟨upd_at .., fun v => by rw [if_pos (by exact v), e] at g; cases g⟩⟩
    · dsimp only at z ⊢; rw [upd_off _ _ k] at z ⊢; exact S.said u a1 a2 z
  · by_cases k : u = l
    · subst k
      obtain ⟨x, f, g⟩ := two s a1 a2 fun v => by have := y.1; rw [v] at this; cases this
      split at g
      · next v => exact ⟨x, f, .inr ⟨upd_at .., v, fun n => by dsimp only; rw [if_neg n, upd_at, g, if_neg n]; rfl⟩⟩
      · have := y.1; rw [g] at this; cases this
    · have p : (if aim c l = l then D.pass else upd D.pass l a.tail) u = D.pass u := by split; rfl; exact upd_off _ _ k
      dsimp only at z ⊢; rw [upd_off _ _ k] at z ⊢; rw [p]; exact S.said u a1 a2 z
  · rcases upd_or.1 z with rfl | z
    · obtain ⟨x, f, -, g⟩ := S.notes a2 (h.notes.1 (.inr (by have := h.calls l op; omega)))
      exact ⟨x, st, f, e, ft, g st e⟩
    · obtain ⟨x, st', f, e', -, g⟩ := S.named u a1 a2 z
      cases e.symm.trans e'
      exact ⟨x, st, f, e, ft, g⟩
/-- No honest party denies the note of an honest accuser. -/
theorem Safe.yes (h : Form o c D) (S : Safe o c m d F D) (hi : c.i ∉ m.bad) (n : D.notes ≠ none) (a1 : l < m.N) (a2 : l ∉ m.bad) (z : D.said l ≠ 0) :
    D.said l = 2 := by
  obtain ⟨x, f, g, -⟩ := S.notes hi n
  obtain ⟨y, f', k⟩ := S.said l a1 a2 z
  have ne : l ≠ c.i := fun e => z (e ▸ h.said)
  exact k.elim (fun k => absurd ((g l a1 ne).trans (by rw [B.filed.pair _ _ _ _ f f' ne.symm])) k.2) (·.1)
theorem Safe.next (h : Form o c D) (S : Safe o c m d F D) (late : Bool) : Safe o c m d F (D.next c late) := by
  refine next_cases h.early.2.2.2 (fun _ => ⟨S.named, S.notes, S.said⟩) (fun _ => S) fun _ Z eZ => ?_
  subst eZ
  refine ⟨fun _ _ => ⟨S.named, S.notes, S.said⟩, fun _ _ _ _ => ⟨S.named, S.notes, S.said⟩, fun s k => ⟨fun u a1 a2 z => ?_, S.notes, S.said⟩,
    fun _ => ⟨S.named, S.notes, S.said⟩, fun _ _ _ => ⟨S.named, S.notes, S.said⟩⟩
  rcases upd_or.1 z with rfl | z
  · refine absurd k (Nat.not_lt.2 (B.par.1 ▸ Nat.le_trans (List.Nodup.length_le_of_subset (List.nodup_range.sublist List.filter_sublist) fun v hv => ?_)
      B.filed.fit.2.2.2.2.1))
    obtain ⟨v1, v2⟩ := List.mem_filter.1 hv
    replace v2 := of_dec v2
    refine Classical.byContradiction fun v3 => ?_
    have := S.yes B h a2 (h.notes.1 (.inl s)) (B.par.2 ▸ List.mem_range.1 v1) v3 (by omega)
    omega
  · exact S.named u a1 a2 z
end Threshold.Moulin.Out.C
