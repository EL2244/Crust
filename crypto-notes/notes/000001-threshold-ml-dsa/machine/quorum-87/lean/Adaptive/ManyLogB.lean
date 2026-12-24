import Adaptive.ManyLogA
/-! The key in the task of a batch is that of its head. -/
namespace Threshold.Moulin.Log
open Skel E2E E2E.RO Fields MM Spec Classical Ty
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {E : Env} {pad : Orc.Pad}
  {s s' : Shadow} {U : Setup}

def Tie (msg : Bytes) (hd : E2E.Head) : Prop := ∀ k, hd.kh = some k → (msg.drop 1632).take 8736 = k.pk ++ encQ k.t
def Faces (s : Shadow) : Prop := ∀ (h : Nat) P j, s.w.procs[h]? = some P → s.ix.getD h none = some j → P.task.e = .batch → Tie P.task.msg j.2.hd
def Held (s s' : Shadow) : Prop := Faces s' ∧ ∀ h j, s.ix.getD h none = some j → ∃ f, s'.ix.getD h none = some (j.1, f)
theorem ix_iff {α : Type} {l : List (Option α)} {h : Nat} {j : α} : l.getD h none = some j ↔ l[h]? = some (some j) := by
  rw [List.getD_eq_getElem?_getD]; cases l[h]? <;> simp
theorem advance_hd (f : Face) (e : Entry) (inp : Bytes) (went : Bool) (a : RAns K) : (advance U f e inp went a).hd = f.hd := by
  unfold advance Face.mark
  dsimp only
  repeat' split
  all_goals rfl
theorem held_push (len : s.ix.length = s.w.procs.length) (F : Faces s) {P x} (e1 : s'.w.procs = s.w.procs ++ [P]) (e2 : s'.ix = s.ix ++ [x])
    (n : ∀ j, x = some j → P.task.e = .batch → Tie P.task.msg j.2.hd) : Held s s' := by
  refine ⟨fun h Q j a c => ?_, fun h j a => ⟨j.2, ix_iff.2 (e2 ▸ get_snoc _ (ix_iff.1 a))⟩⟩
  rw [e1] at a
  rw [e2, ix_iff] at c
  by_cases z : h < s.ix.length
  · rw [List.getElem?_append_left z] at c
    rw [List.getElem?_append_left (len ▸ z)] at a
    exact F h Q j a (ix_iff.2 c)
  · rw [List.getElem?_append_right (by omega)] at a c
    cases List.mem_singleton.1 (List.mem_of_getElem? a)
    exact n j (List.mem_singleton.1 (List.mem_of_getElem? c)).symm
theorem tie_accepted {σ : Type} {v : World σ} {p other a b inp coins x h t} {ek : Bytes} (l : ek.length = 1568)
    (c : accepted room W U v p .batch other a b inp coins x h = some t) : Tie (ek ++ x) t.1 := by
  have c := (Option.filter_eq_some_iff.1 c).1
  rw [if_pos (.inl rfl)] at c
  simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at c
  obtain ⟨y, r, -, e⟩ := c
  cases e
  intro k e
  cases e
  unfold readFile at r
  split at r
  · next q =>
    have z := (choose_spec q).2
    rw [Option.some.inj r, List.append_assoc] at z
    rw [show 1632 = 1568 + 64 from rfl, ← List.drop_drop, List.drop_left' l, show 8736 = 8800 - 64 from rfl, ← List.drop_take, ← z,
      List.drop_left' (length_bytesOf _)]
  · cases r
theorem red_held (len : s.ix.length = s.w.procs.length) (ek : ∀ p e, Honest W p → s.w.ek p = some e → e.length = 1568) (F : Faces s) (c : Cmd XQ) :
    SK.All (fun r => Held s r.2) (red code room W U E pad s c) := by
  have id' : Held s s := ⟨F, fun _ j a => ⟨j.2, a⟩⟩
  cases c with
  | xof p => exact SK.All.bind' _ fun _ => id'
  | make p =>
    simp only [red]; split
    · exact fun a => by cases a <;> first | exact fun b => b.elim | exact SK.All.bind' _ fun _ => id'
    · exact id'
  | claim p e =>
    simp only [red]; split
    · exact SK.All.bind' _ fun _ => id'
    · exact id'
  | start p e other x y inp coins =>
    simp only [red]; split
    · next k z h1 h2 =>
      split
      · next hon =>
        refine SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => held_push len F rfl rfl fun j a c => ?_
        have c : e = .batch := c
        subst c
        obtain ⟨t, q, rfl⟩ := Option.map_eq_some_iff.1 a
        exact tie_accepted (ek p k hon h1) q
      · exact id'
    · exact id'
  | copy n kg =>
    simp only [red]; split
    · next P hP =>
      split
      · refine SK.All.bind' _ fun _ => held_push len F rfl rfl fun j a c => ?_
        obtain ⟨t, q, rfl⟩ := Option.map_eq_some_iff.1 a
        exact F n P t hP q c
      · exact id'
    · exact id'
  | hear p inp =>
    simp only [red]; split
    · exact SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => id'
    · exact id'
  | call n e inp msg =>
    simp only [red]; split
    · next P hP =>
      split
      · have lt := (List.getElem?_eq_some_iff.1 hP).1
        refine SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => ⟨fun h Q j a c => ?_, fun h j a => ?_⟩
        · dsimp only at a c
          rw [ix_iff] at c
          by_cases z : n = h
          · subst z
            rw [List.getElem?_set_self lt] at a
            rw [List.getElem?_set_self (len ▸ lt)] at c
            cases a
            obtain ⟨t, q, rfl⟩ := Option.map_eq_some_iff.1 (Option.some.inj c)
            dsimp only
            rw [advance_hd]
            exact F n P t hP q
          · rw [List.getElem?_set_ne z] at a c
            exact F h Q j a (ix_iff.2 c)
        · dsimp only
          by_cases z : n = h
          · subst z
            exact ⟨_, ix_iff.2 (by rw [List.getElem?_set_self (len ▸ lt), a]; rfl)⟩
          · exact ⟨j.2, ix_iff.2 ((List.getElem?_set_ne z).trans (ix_iff.1 a))⟩
      · exact id'
    · exact id'
theorem codes_inj {a b : Bytes} (ha : IsBytes a) (hb : IsBytes b) (ea : a.length % 2 = 0) (eb : b.length % 2 = 0) (h : codesOf a = codesOf b) :
    a = b := by
  have l := congrArg List.length h
  simp only [codesOf, tab, List.length_map, List.length_range] at l
  refine List.ext_getElem (by omega) fun i h1 h2 => ?_
  have e := congrArg (·[i / 2]?) h
  simp only [codesOf, tab, List.getElem?_map, List.getElem?_range (show i / 2 < a.length / 2 by omega),
    List.getElem?_range (show i / 2 < b.length / 2 by omega), Option.map_some, Option.some.injEq] at e
  have a0 := getD_byte ha (2 * (i / 2))
  have b0 := getD_byte hb (2 * (i / 2))
  have g : a.getD i 0 = b.getD i 0 := by
    rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with z | z
    · rw [z]; omega
    · rw [z]; omega
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] using g
/-- The items of a request that is answered. -/
theorem begun_codes {o : Ops} {P : SP} {e inp msg hd rid i th I M} (h : .begun hd rid i th I M ∈ logOf o P e inp msg (call o U P e inp msg))
    (he : e = .begin ∨ e = .assist) : I = codesOf (inp.drop 32) ∧ P.rid = some rid ∧ inp.length % 2 = 0 := by
  have ne : call o U P e inp msg ≠ still P := fun z => by rw [z] at h; cases h
  have k : P.rid.isSome ∧ inp.length % 2 = 0 := by
    unfold call at ne
    rcases he with rfl | rfl <;> dsimp only at ne <;> (repeat' split at ne) <;>
      first | exact absurd rfl ne | exact ⟨by simp [*], (‹inp.length % 2 = 0 ∧ msg ≠ []›).1⟩
  unfold logOf at h
  split at h
  · rw [if_neg (by rcases he with rfl | rfl <;> decide), if_pos he] at h
    obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 k.1
    simp [z] at h
    exact ⟨h.2.2.2.2.1, h.2.1 ▸ z, k.2⟩
  · cases h
end Threshold.Moulin.Log
