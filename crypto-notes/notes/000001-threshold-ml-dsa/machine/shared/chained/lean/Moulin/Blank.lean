import Moulin.Fits
/-! Starts on a description with a blank key. -/
namespace Threshold.Moulin
open E2E E2E.RO Lang Spec Classical
/-- The start e of party i reads a blank key: that of another party of the own committee c (keygen, join), of a party of the new
committee c' (leave), or of a party in the set of the task (join). -/
def ReadsBlank (e : Entry) (i : Nat) (c c' : Com) (ek ek' : Nat → Bytes) (inp : Bytes) : Prop :=
  match e with
  | .keygen => ∃ j, j < c.N ∧ j ≠ i ∧ blankKey (ek j)
  | .leave => ∃ j, j < c'.N ∧ blankKey (ek' j)
  | .join => (∃ j, j < c.N ∧ j ≠ i ∧ blankKey (ek j)) ∨ ∃ j ∈ setOf inp, blankKey (ek' j)
  | _ => False
/-- No fault, no reveal, one empty reply, and a store without a process whose secret part is zero. -/
def Mute (l : Events) : Prop := Ev.fault ∉ l ∧ reveals l = [] ∧ replies l = [([], [])] ∧
  ∀ s, stored l = some s → s.1.headD 0 = 0 ∧ Zero s.2 0 s.2.length
/-- Q holds for each start on the inputs of Refines.start that reads a blank key. -/
def OnBlank (Q : Entry → List Bytes → Prop) : Prop :=
  ∀ W : Num → Com, (∀ d, (W d).Fit) → ∀ (d d' : Num) (i : Fin 128) e seed hedge ek ek' file x a b inp coins, i.val < (W d).N →
    Octs 64 seed → Octs 64 hedge → ek i.val = (Kem.keyGen seed).1 → (∀ j, j < (W d).N → Octs 1184 (ek j)) →
    (∀ j, j < (W d').N → Octs 1184 (ek' j)) → (∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64) →
    given W (d, i) e d d' ek ek' file = some x → IsBytes inp → IsBytes coins → ReadsBlank e i (W d) (W d') ek ek' inp →
    Q e [.replicate a 0, .replicate b 0, inp, ek i ++ x.1, secretOf (Kem.keyGen seed).2 hedge ++ x.2, coins]

theorem blank_place {W : Num → Com} {h : ∀ d, (W d).Fit} {d d' : Num} {i : Fin 128} {e ek ek' file inp w t}
    (ht : taskOf e i d d' (W d) (W d') file inp w = some t) (r : ReadsBlank e i (W d) (W d') ek ek' inp) :
    ∃ j ∈ keyPlaces ((setup W h).par t.1) (if e = .join then newId i else oldId i), blankKey (keyAt e ek ek' j) = true := by
  have fin : ∀ {d j}, j < (W d).N → (Fin.ofNat 128 j).val = j := fun {d _} a => Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a (h d).2.2.2.1)
  have old : ∀ i : Fin 128, (oldId i).val % 128 = i.val ∧ ¬ 128 ≤ (oldId i).val := fun i => ⟨Nat.mod_eq_of_lt i.isLt, Nat.not_le.2 i.isLt⟩
  have new : ∀ i : Fin 128, (newId i).val % 128 = i.val ∧ 128 ≤ (newId i).val := fun i => by have := i.isLt; simp only [newId]; omega
  have mem : ∀ {d : Num} {j}, j < (W d).N → Fin.ofNat 128 j ∈ ((setup W h).com d.val).parties := fun {d _} a =>
    List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by rw [(JPf.setup_f (h := h) d).2.1, fin a]; exact a)⟩
  cases e <;> simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at ht
  · obtain ⟨-, ht⟩ := ht
    cases ht
    obtain ⟨j, a, n, z⟩ := r
    refine ⟨oldId (Fin.ofNat 128 j), List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.2 a)),
      decide_eq_true fun c => n ((fin a).symm.trans (congrArg Fin.val (c.trans (if_neg nofun)) :))⟩, ?_⟩
    rw [keyAt, if_pos (by simp [(old _).2]), (old _).1, fin a]; exact z
  · cases r
  · obtain ⟨y, rfl, ⟨-, c2, -⟩, ht⟩ := ht
    cases ht
    obtain ⟨j, a, z⟩ := r
    have me : oldId i ∈ ((setup W h).par ⟨.reshare, 0, d, toFin (setOf inp), d', some y.key, 0, w⟩).S :=
      List.mem_map_of_mem (List.mem_map.2 ⟨_, c2, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩)
    refine ⟨newId (Fin.ofNat 128 j), ?_, by rw [keyAt, if_neg (by simp), (new _).1, fin a]; exact z⟩
    rw [if_neg nofun, keyPlaces]
    simp only [Setup.par] at me ⊢
    rw [if_pos me, if_pos trivial]
    exact List.mem_map_of_mem (mem a)
  · obtain ⟨k, -, ⟨c1, -⟩, ht⟩ := ht
    cases ht
    have me : newId i ∉ ((setup W h).par ⟨.reshare, 0, d', toFin (setOf inp), d, some k, 0, w⟩).S := fun a => by
      obtain ⟨j, -, a⟩ := List.mem_map.1 a
      exact (old j).2 (a ▸ (new _).2)
    rw [if_pos rfl, keyPlaces]
    simp only [Setup.par] at me ⊢
    rw [if_neg me]
    rcases r with ⟨j, a, n, z⟩ | ⟨j, a, z⟩
    · refine ⟨newId (Fin.ofNat 128 j), List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem (mem a)), decide_eq_true fun c => n ?_⟩, ?_⟩
      · rw [← fin a, ← (new _).1, c, (new _).1]
      · rw [keyAt, if_pos (by simp [(new _).2]), (new _).1, fin a]; exact z
    · refine ⟨oldId (Fin.ofNat 128 j), List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem a)),
        decide_eq_true fun c => (old _).2 (c ▸ (new i).2)⟩, ?_⟩
      rw [keyAt, if_neg (by simp [(old _).2]), (old _).1, fin (c1.2.1 j a)]; exact z
/-- **A start that reads a blank key gives an empty reply, reveals nothing, stores no secret and starts no process.** -/
theorem blank_refused (O : Oracle) (o : Ops) (T : Tied O o) : OnBlank fun e ins => Mute (marks O (JCode.entry e) ins) := by
  intro W h d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 r
  obtain ⟨Rep, R, S⟩ := refines
  have k := R.start W h O o T d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have z : ∀ {s l}, Idle (Rep W (setup W h) o) s l → Mute l := fun I =>
    ⟨I.fault, I.shown, I.reply, fun s c => by
      have := S _ _ _ _ _ I.next
      rw [c] at this; exact ⟨this.2, this.1.2.2 (.inl this.2)⟩⟩
  dsimp only at k
  split at k
  · exact z k
  · next t ht =>
    obtain ⟨j, m, y⟩ := blank_place (h := h) ht r
    rw [if_neg fun c => (of_decide_eq_true (c.2.2 j m)).2 y] at k
    exact z k
/-- Control: a line of zeros is blank, and passes the check of FIPS 203. -/
theorem blank_checks : blankKey (.replicate 1184 0) = true ∧ Kem.checkKey (.replicate 1184 0) = true := by
  have z : ∀ l : List Nat, (∀ x ∈ l, x = 0) → Sig.Encode.bitsToInt l = 0 := fun l h => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [Sig.Encode.bitsToInt, h a List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m)]
  refine ⟨decide_eq_true List.take_replicate, (KCode.check_iff List.length_replicate fun x m => List.eq_of_mem_replicate m ▸ by decide).2 fun n _ => ?_⟩
  rw [← Kem.bitUnpack_eq, Sig.Encode.simpleBitUnpack, z _ fun x m => ?_]
  · decide
  · obtain ⟨b, m, k⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop (List.mem_of_mem_take m))
    cases List.eq_of_mem_replicate (List.mem_of_mem_take m)
    exact List.eq_of_mem_replicate (n := 8) k
end Threshold.Moulin
