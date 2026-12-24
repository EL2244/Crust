import Coordinator.CSafe
/-! Good parties are heard. -/
namespace Threshold.Moulin.Out.C
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical DisputeCoord
variable {o : Ops} {c : Case} {D : DisputeCoord} {l : Nat} {a : Bytes} {ans : Nat → Bytes → Bytes} {m : Com} {d : Nat} {F : Nat → Option File} {X : List Nat}

def Many (m : Com) (F : Nat → Option File) (X : List Nat) : Prop := X.Nodup ∧ 2 * m.f < X.length ∧ ∀ k ∈ X, (F k).isSome
structure Fair (o : Ops) (c : Case) (ans : Nat → Bytes → Bytes) (F : Nat → Option File) (X : List Nat) (D : DisputeCoord) : Prop where
  said : D.notes ≠ none → 2 ≤ D.step → ∀ l ∈ X, l ≠ c.i → D.said l ≠ 0 ∨ D.step = 2 ∧ D.opn l = true
  shown : D.step = 3 → ∀ st y, c.st = some st → st.j.val ∈ X → F st.j.val = some y → Fits o (y.pk st.i) st → D.opn st.j.val = true ∨ D.named c.i = true
  late : ∀ l ∈ X, D.late l = true → ∃ st y, c.st = some st ∧ l = st.j.val ∧ F l = some y ∧ ¬ Fits o (y.pk st.i) st
  made : c.i ∈ X → ans c.i (bytesOf c.name ++ text c { step := 1 } c.i) ≠ [] → D.step ≠ 0 → D.notes ≠ none ∨ D.step = 1 ∧ D.opn c.i = true
theorem Fair.init : Fair o c ans F X {} := ⟨fun z => absurd rfl z, nofun, nofun, fun _ _ z => absurd rfl z⟩
theorem to_dec {p : Prop} {_ : Decidable p} (h : p) : decide p = true := decide_eq_true h
theorem text_one (s : D.step = 1) : text c D l = text c { step := 1 } l := by
  unfold text
  rw [if_neg (by omega), if_neg (show ¬ 1 = 2 by decide)]
  cases c.st with
  | none => rfl
  | some st => simp only [if_pos s, if_true]
theorem count_ge {v : Nat} {Z : List Nat} (nd : Z.Nodup) (h : ∀ l ∈ Z, l < c.N ∧ D.said l = v) : Z.length ≤ count c D v :=
  nd.length_le_of_subset fun l hl => List.mem_filter.2 ⟨List.mem_range.2 (h l hl).1, decide_eq_true (h l hl).2⟩
theorem split_len (p : Nat → Bool) (Z : List Nat) : (Z.filter p).length + (Z.filter fun x => !p x).length = Z.length := by
  induction Z with
  | nil => rfl
  | cons x Z ih => cases e : p x <;> simp only [List.filter_cons, e, Bool.not_true, Bool.not_false, if_true, List.length_cons, Bool.false_eq_true, if_false] <;> omega
variable (B : Bar o c ans m d F) (M : Many m F X)
include B M
theorem Many.hon (hl : l ∈ X) : ∃ y, F l = some y ∧ l < m.N ∧ l ∉ m.bad :=
  (Option.isSome_iff_exists.1 (M.2.2 l hl)).imp fun _ f => ⟨f, (B.filed.file _ _ f).1, (B.filed.file _ _ f).2.1⟩
variable (h : Form o c D) (S : Safe o c m d F D) (G : Fair o c ans F X D)
include h S G
/-- A good j shows its key on a true value. -/
theorem vouch {st y} (s : D.step = 3) (z : c.st = some st) (hj : st.j.val ∈ X) (f : F st.j.val = some y) (t : Fits o (y.pk st.i) st) :
    ans st.j.val (bytesOf c.name ++ text c D st.j.val) = y.pk st.i := by
  obtain ⟨hN, hi, -, k⟩ := B.facts
  obtain ⟨am, -, -, -, -, k5, k6, k7, -⟩ := k st z
  have ne : st.j.val ≠ c.i := fun u => k7 (Fin.ext (u.trans k5.symm))
  have n := h.notes.1 (.inr s)
  have sd : ∀ l ∈ X, l ≠ c.i → D.said l ≠ 0 := fun l a b => (G.said n (by omega) l a b).resolve_right (by omega)
  have go := (says3 B h z f s rfl).2.2 t
  obtain ⟨y', f', e⟩ := S.said _ k6 (B.filed.file _ _ f).2.1 (sd _ hj ne)
  cases f.symm.trans f'
  rcases e with e | e
  case inr =>
    refine go [c.i] (List.pairwise_singleton ..) (.inl List.mem_cons_self) fun l hl => ?_
    cases List.mem_singleton.1 hl; exact ⟨hi, ne.symm, (if_pos rfl).trans e.2.1⟩
  have out : c.i ∉ X := fun v => by
    obtain ⟨x, fx, -, b⟩ := M.hon B v
    have := S.yes B h b n k6 (B.filed.file _ _ f).2.1 (sd _ hj ne)
    omega
  have no := count_ge (c := c) (D := D) (v := 1) (M.1.sublist (List.filter_sublist (p := fun l => D.said l = 1))) fun l hl => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hl
    exact ⟨B.par.2 ▸ (M.hon B a).choose_spec.2.1, of_dec b⟩
  refine go (X.filter fun l => !decide (D.said l = 1)) (M.1.sublist List.filter_sublist) (.inr ?_) fun l hl => ?_
  · have := split_len (fun l => D.said l = 1) X; have := (h.few s).1; have := B.par.1; have := M.2.1; omega
  obtain ⟨a, b⟩ := List.mem_filter.1 hl
  replace b : D.said l ≠ 1 := by simpa using b
  obtain ⟨x, fx, u, v⟩ := M.hon B a
  have li : l ≠ c.i := fun w => out (w ▸ a)
  have lj : l ≠ st.j.val := fun w => b (w ▸ e.1)
  obtain ⟨x', fx', g⟩ := S.said l u v (sd l a li)
  refine ⟨u, lj, ?_⟩
  rw [if_neg li, (g.resolve_left fun w => b w.1).2.2 (am l ▸ lj.symm), am, B.filed.pair _ _ _ _ fx' f lj]
theorem Fair.take (ev : D.opn l = true → l ∈ X → a = ans l (bytesOf c.name ++ text c D l)) : Fair o c ans F X (D.take o c l a) := by
  refine take_cases (fun _ => G) fun op Z eZ => ?_
  subst eZ
  have keep : ∀ {u}, u ≠ l → D.opn u = true → upd D.opn l false u = true := fun e z => (upd_off _ _ e).trans z
  have n2 : D.step ≠ 1 → D.notes ≠ none := fun s => h.notes.1 (by have := h.calls l op; omega)
  have two : ∀ v, v ≠ 0 → D.notes ≠ none → 2 ≤ D.step → ∀ u ∈ X, u ≠ c.i → upd D.said l v u ≠ 0 ∨ D.step = 2 ∧ upd D.opn l false u = true :=
    fun v hv n s u a b => if e : u = l then .inl (by rw [e, upd_at]; exact hv) else by
      rw [upd_off _ _ e]; exact (G.said n s u a b).imp_right (·.imp_right (keep e))
  refine ⟨fun k => ⟨fun n s u a b => (G.said n s u a b).imp_right fun z => ⟨z.1, keep (fun e => ?_) z.2⟩,
      fun s st y z a f t => (G.shown s st y z a f t).imp_left (keep fun e => ?_), G.late,
      fun a b s => (G.made a b s).imp_right fun z => ⟨z.1, keep (fun e => ?_) z.2⟩⟩, fun ne bad => ?_,
    fun s _ _ _ _ => ⟨fun _ z => absurd (s ▸ z) (by decide), fun z => absurd (s.symm.trans z) (by decide), G.late, fun _ _ _ => .inl nofun⟩,
    fun s _ => ⟨two 1 nofun, fun z => absurd (s.symm.trans z) (by decide), G.late, fun _ _ _ => .inl (n2 (by omega))⟩,
    fun s _ => ⟨two 2 nofun, fun z => absurd (s.symm.trans z) (by decide), G.late, fun _ _ _ => .inl (n2 (by omega))⟩,
    fun s1 s2 _ _ _ => ⟨fun n s u a b => .inl ((G.said n s u a b).resolve_right (s2 ·.1)), fun _ _ _ _ _ _ _ => .inr (upd_at ..), G.late,
      fun _ _ _ => .inl (n2 s1)⟩⟩
  · subst e
    obtain ⟨y, f, -⟩ := M.hon B a
    have := (ev op a).trans (says2 B h f z.1 b)
    rw [k.resolve_right (·.2.1 z.1)] at this
    split at this <;> cases this
  · subst e
    have w := (ev op a).trans (vouch B M h S G s z a f t)
    refine k.elim (fun k => ?_) fun k => k.2.2 st z (w ▸ t)
    have := (says3 B h z f s rfl).1
    rw [← w, k] at this; cases this
  · subst e
    exact b (by rw [← text_one z.1, ← ev op a]; exact k.resolve_right (·.1 z.1))
  · have off : ∀ u ∈ X, u ≠ l := fun u a e => not_bad B h op (ev op (e ▸ a)) ne bad
    exact ⟨fun n s u a b => (G.said n s u a b).imp_right (·.imp_right (keep (off u a))),
      fun s st y z a f t => (G.shown s st y z a f t).imp (keep (off _ a)) fun w => upd_or.2 (.inr w), G.late,
      fun a b s => (G.made a b s).imp_right (·.imp_right (keep (off _ a)))⟩
theorem Fair.next {late : Bool} (due : late = true → ∀ l ∈ X, D.opn l = false) : Fair o c ans F X (D.next c late) := by
  refine next_cases h.early.2.2.2 (fun s => ⟨fun n => absurd (h.early.2.1 s) n, nofun, G.late, fun _ _ _ => .inr ⟨rfl, to_dec rfl⟩⟩)
    (fun _ => G) fun k Z eZ => ?_
  have shut : ∀ l ∈ X, ¬ D.opn l = true := fun l a => Bool.eq_false_iff.1 (k.elim (due · l a) fun k => k l (B.par.2 ▸ (M.hon B a).choose_spec.2.1))
  have sd : D.step = 2 ∨ D.step = 3 → ∀ l ∈ X, l ≠ c.i → D.said l ≠ 0 := fun s l a b =>
    (G.said (h.notes.1 s) (by omega) l a b).resolve_right (shut l a ·.2)
  subst eZ
  refine ⟨fun s n => ⟨fun _ _ l a b => .inr ⟨rfl, to_dec ⟨B.par.2 ▸ (M.hon B a).choose_spec.2.1, b⟩⟩, nofun, G.late, fun _ _ _ => .inl n⟩,
    fun s _ _ _ => ⟨fun _ _ l a b => .inl (sd (.inl s) l a b), fun _ st _ z _ _ _ => .inl (to_dec ((B.facts.2.2.2 st z).1 _).symm), G.late,
      fun _ _ _ => .inl (h.notes.1 (.inl s))⟩,
    fun s _ => ⟨fun _ _ l a b => .inl (sd (.inl s) l a b), nofun, G.late, fun _ _ _ => .inl (h.notes.1 (.inl s))⟩,
    fun z => ⟨fun n _ l a b => .inl (sd ((z.resolve_left (n ·.2)).1.imp_left (·.1)) l a b), nofun, G.late, fun a b _ => .inl (z.elim
      (fun z => (G.made a b (by omega)).resolve_right (shut _ a ·.2)) fun z => h.notes.1 (z.1.imp_left (·.1)))⟩,
    fun z n ni => ⟨fun _ _ l a b => .inl (sd (z.imp_left (·.1)) l a b), nofun, fun l a e => ?_, fun _ _ _ => .inl (h.notes.1 (z.imp_left (·.1)))⟩⟩
  obtain ⟨st, es⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨y, f, u, v⟩ := M.hon B a
  rw [(B.facts.2.2.2 st es).1] at z e
  rcases of_dec e with rfl | ⟨rfl, -, e⟩
  · exact ⟨st, y, es, rfl, f, fun t => (G.shown (z.resolve_left (shut _ a ·.2.2)) st y es a f t).elim (shut _ a) (Bool.eq_false_iff.1 ni)⟩
  have s := z.imp_left (·.1)
  have yes := count_ge (c := c) (D := D) (v := 2) (M.1.erase c.i) fun l hl => by
    obtain ⟨b, a⟩ := M.1.mem_erase_iff.1 hl
    obtain ⟨_, -, u', v'⟩ := M.hon B a
    exact ⟨B.par.2 ▸ u', S.yes B h v (h.notes.1 s) u' v' (sd s l a b)⟩
  rw [List.length_erase_of_mem a] at yes
  have := B.par.1; have := M.2.1; omega
end Threshold.Moulin.Out.C
