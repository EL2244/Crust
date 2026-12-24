import Gyre.Erasure.Witness.Premises
/-! # A history with erasures that meets the premises, and four controls that lose the key -/
noncomputable section
namespace Gyre.Erasure.Witness
open Common Classical Polynomial Gyre.Party
variable {w : Bool} {lab : Fin 256} {h : History} {j : ℕ} {vk : Bytes} {s t : Share} {c : Option Committee}

@[simp] theorem made_stores : (made' j).Stores vk s ↔ K j = vk ∧ share 9 1 j 1 = s := .rfl
@[simp] theorem gave_stores : (gave' lab j).Stores vk s ↔ False := .rfl
@[simp] theorem took_stores : (took' lab j).Stores vk s ↔ K j = vk ∧ share (sid lab) lab j (val lab) = s := .rfl
@[simp] theorem erased_stores : (erased' t c lab).Stores vk s ↔ False := .rfl
@[simp] theorem made_erases : (made' j).Erases vk s ↔ False := .rfl
@[simp] theorem gave_erases : (gave' lab j).Erases vk s ↔ False := .rfl
@[simp] theorem took_erases : (took' lab j).Erases vk s ↔ False := .rfl
@[simp] theorem erased_erases : (erased' t c lab).Erases vk s ↔ K t.party = vk ∧ t = s := .rfl
@[simp] theorem share_party {n l v} : (share n l j v).party = j := rfl
@[simp] theorem sids : sid 2 = 12 ∧ sid 3 = 13 ∧ sid 5 = 12 ∧ val 2 = 1 ∧ val 3 = 1 ∧ val 5 = 0 := by decide
theorem run_cons {ab e} (r : Run (toy w) honest ab h) (a : Allowed (toy w) honest ab h e) : Run (toy w) honest ab (e :: h) := ⟨r, a⟩
theorem abandoned {n l} (p : (table l).1 = (table lab).1 ∧ (table l).2.1 = (table lab).2.1) :
    Moved (toy w) (task lab) (proof lab) ∧ (recd l).Valid (toy w) ∧ (share n l j 1).committee = (recd l).name (toy w) ∧
      (∀ old ∈ (task lab).sharing, (recd l).origin = old.name) ∧ ∀ next ∈ (task lab).target, (recd l).parent = next.parent :=
  ⟨moved, record_valid, record_name.symm, by rintro _ ⟨⟩; exact congrArg D p.1, by rintro _ ⟨⟩; exact congrArg D p.2⟩
theorem label_lt {a b : Fin 256} (e : a < b) : rep 32 a < rep 32 b := by
  rw [← rep_add 1 31, ← rep_add 1 31]; unfold rep; exact List.Lex.rel e
theorem given_of (p : (table lab).2.1 = 1) (a : ∀ j ∈ [1, 2, 3], gave' lab j ∈ h) : Given h lab := .inr ⟨p, a⟩
theorem taken_of (p : (table lab).2.2 = 0) (a : ∀ j ∈ [1, 2, 3], took' lab j ∈ h) : Taken w h lab := .inr ⟨p, lab, a, rfl, .inl rfl⟩
/-- If no share under this name is held, the key is not whole there. -/
theorem not_whole {name c} (none : ∀ vk s, Holds h vk s → s.sharing.name ≠ name) : ¬ Whole (toy w) honest root h name c := by
  rintro ⟨-, P, ⟨v, fit, -⟩, all⟩
  have : c.keys.filter (fun k => ¬ honest k) = c.keys := List.filter_eq_self.2 fun k hk => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have e : key c (i + 1) = c.keys[i] := List.getD_eq_getElem _ _ hi
    refine decide_eq_true fun a => ?_
    obtain ⟨s, held, n, -⟩ := all (i + 1) (by simp [Committee.all, upTo, List.mem_range'_1]; omega) (e ▸ a)
    exact none _ _ held n
  rw [Fit, this] at fit
  have := v.2.1; have := v.2.2.1; omega
/-- The root was stored, and nothing is held. -/
theorem lost (m : made' 1 ∈ h) (none : ∀ vk s, ¬ Holds h vk s) : ¬ Safe (toy w) honest root h := fun safe =>
  (safe (K 1) (share 9 1 1 1) ⟨_, m, rfl, rfl⟩ (by have := Tree.root (O := toy w) (root := root) (h := h); rwa [root, recd, record_name] at this)).elim
    (none _ _) fun ⟨_, _, _, a⟩ => not_whole (fun _ _ x => absurd x (none _ _)) a

def generated : History := [made' 3, made' 2, made' 1]
def gives (lab : Fin 256) (h : History) : History := gave' lab 3 :: gave' lab 2 :: gave' lab 1 :: h
def takes (lab : Fin 256) (h : History) : History := took' lab 3 :: took' lab 2 :: took' lab 1 :: h
def erases (n l : Fin 256) (c : Option Committee) (lab : Fin 256) (h : History) : History :=
  erased' (share n l 3 1) c lab :: erased' (share n l 2 1) c lab :: erased' (share n l 1 1) c lab :: h
variable {ab : Share → Committee → Task → Bytes → Prop}
theorem run_generated : Run (toy w) honest ab generated :=
  run_cons (run_cons (run_cons trivial (made_ok (by simp))) (made_ok (by simp))) (made_ok (by simp))
theorem run_gives (r : Run (toy w) honest ab h) (p : (table lab).1 = 9 ∧ (table lab).2.1 = 1) (m : generated ⊆ h) :
    Run (toy w) honest ab (gives lab h) := by
  have st {j g} (hj : j ∈ [1, 2, 3]) (sub : h ⊆ g) : Stored g (K j) (share 9 1 j 1) :=
    ⟨made' j, sub (m (by rcases three hj with rfl | rfl | rfl <;> simp [generated])), rfl, rfl⟩
  exact run_cons (run_cons (run_cons r (gave_ok (by simp) p (st (by simp) (by simp)))) (gave_ok (by simp) p (st (by simp) (by simp))))
    (gave_ok (by simp) p (st (by simp) fun _ a => by simp [a]))
theorem Given.cons {e} (g : Given h lab) : Given (e :: h) lab := g.imp_right fun ⟨p, a⟩ => ⟨p, fun j hj => .tail _ (a j hj)⟩
theorem Taken.cons {e} (g : Taken w h lab) : Taken w (e :: h) lab := g.imp_right fun ⟨p, l, a, b⟩ => ⟨p, l, fun j hj => .tail _ (a j hj), b⟩
theorem run_takes (r : Run (toy w) honest ab h) (p : (table lab).2.2 = 0) (g : Given h lab) : Run (toy w) honest ab (takes lab h) :=
  run_cons (run_cons (run_cons r (took_ok (by simp) p g)) (took_ok (by simp) p g.cons)) (took_ok (by simp) p g.cons.cons)
theorem run_erases {n l} (r : Run (toy w) honest ab h) (held : ∀ j ∈ [1, 2, 3], Holds h (K j) (share n l j 1)) (sz : ∀ c' ∈ c, Sized c')
    (rule : ∀ j, c.elim (MayErase (toy w) (share n l j 1) (task lab) (proof lab)) (ab (share n l j 1) · (task lab) (proof lab)))
    (g : Given h lab) (t : Taken w h lab) : Run (toy w) honest ab (erases n l c lab h) :=
  run_cons (run_cons (run_cons r (erased_ok (by simp) (held 1 (by simp)) sz (rule 1) g t))
    (erased_ok (by simp) (.inr ⟨held 2 (by simp), by simp⟩) sz (rule 2) g.cons t.cons))
    (erased_ok (by simp) (.inr ⟨.inr ⟨held 3 (by simp), by simp⟩, by simp⟩) sz (rule 3) g.cons.cons t.cons.cons)
theorem sized {l} : ∀ c' ∈ some (recd l), Sized c' := by rintro _ ⟨⟩; exact record_sized
def Forms (v fit : Bool) (h : History) : Prop := ∀ e ∈ h, Form v fit e
instance : Decidable (Moves lab) := by unfold Moves; infer_instance
variable {v fit : Bool}
theorem Forms.add {a b c} (f : Forms v fit h) (x : Form v fit a) (y : Form v fit b) (z : Form v fit c) : Forms v fit (a :: b :: c :: h) :=
  List.forall_mem_cons.2 ⟨x, List.forall_mem_cons.2 ⟨y, List.forall_mem_cons.2 ⟨z, f⟩⟩⟩
theorem forms : Forms v fit generated := Forms.add (h := []) (fun _ a => nomatch a) (.made (by simp)) (.made (by simp)) (.made (by simp))
theorem Forms.gives (f : Forms v fit h) (lab) (p : Moves lab ∧ val lab = 1 ∧ (fit → (table lab).2.2 = 0) := by decide) : Forms v fit (gives lab h) :=
  f.add (.gave p.1 p.2.1 p.2.2) (.gave p.1 p.2.1 p.2.2) (.gave p.1 p.2.1 p.2.2)
theorem Forms.takes (f : Forms v fit h) (lab) (p : Moves lab := by decide) : Forms v fit (takes lab h) := f.add (.took p) (.took p) (.took p)
theorem Forms.old {n l} (f : Forms v fit h) (lab) (p : Moves lab := by decide) : Forms v fit (erases n l none lab h) :=
  f.add (.old p) (.old p) (.old p)
theorem Forms.left {n} (f : Forms v fit h) (l lab) (p : Moves lab ∧ l ≠ 0 := by decide) : Forms v fit (erases n l (some (recd l)) lab h) :=
  f.add (.left p.1 p.2) (.left p.1 p.2) (.left p.1 p.2)

/-- The key moves to the records 2 and 3, and all three parties take shares in both. -/
def twice : History := takes 3 (takes 2 (gives 3 (gives 2 generated)))
theorem run_twice : Run (toy w) honest ab twice :=
  run_takes (run_takes (run_gives (run_gives run_generated (by decide) (by simp)) (by decide) fun _ a => by simp [gives, a]) (by decide)
    (given_of (by decide) (by simp [gives]))) (by decide) (given_of (by decide) (by simp [gives, takes]))
/-- The old name goes, and then the name under the lower label. -/
def cleaned : History := erases 12 2 (some (recd 2)) 3 (erases 9 1 none 3 twice)
theorem run_cleaned (rule : ∀ j, ab (share 12 2 j 1) (recd 2) (task 3) (proof 3)) : Run (toy w) honest ab cleaned :=
  run_erases (run_erases run_twice (by simp [Holds, twice, generated, gives, takes, erases]) (by simp) (fun _ => mayErase (by decide))
    (given_of (by decide) (by simp [twice, gives, takes])) (taken_of (by decide) (by simp [twice, takes])))
    (by simp [Holds, twice, generated, gives, takes, erases]) sized rule (given_of (by decide) (by simp [twice, gives, takes, erases]))
    (taken_of (by decide) (by simp [twice, takes, erases]))
theorem forms_cleaned : Forms false true cleaned := (((((forms.gives 2).gives 3).takes 2).takes 3).old 3).left 2 3

/-- **Witness.** The premises hold in a history in which an old and an abandoned share of the tree are erased. -/
def Alive : Prop := ∃ O honest root h, Run O honest (MayEraseAbandoned O) h ∧ Premises O honest root (fun _ => Eq) h ∧
  (∃ vk s x b, .erased vk s none x b ∈ h ∧ Stored h vk s ∧ Tree O root h s.sharing.name s.committee ∧ ¬ Holds h vk s) ∧
  ∃ vk s c x b, .erased vk s (some c) x b ∈ h ∧ Stored h vk s ∧ Tree O root h s.sharing.name s.committee ∧ ¬ Holds h vk s
theorem tree_root : Tree (toy w) root h (D 9) (D 1) := by
  have := Tree.root (O := toy w) (root := root) (h := h); rwa [root, recd, record_name] at this
theorem alive : Alive := by
  refine ⟨toy false, honest, root, cleaned, run_cleaned fun j => ?_, agree_eq ▸ premises forms_cleaned,
    ⟨K 1, share 9 1 1 1, task 3, proof 3, ?_, ⟨made' 1, ?_, rfl, rfl⟩, tree_root, ?_⟩,
    K 1, share 12 2 1 1, recd 2, task 3, proof 3, ?_, ⟨took' 2 1, ?_, rfl, rfl⟩, ?_, ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := abandoned (w := false) (j := j) (n := 12) (l := 2) (lab := 3) (by decide)
    exact ⟨a, b, c, d, fun x hx => ⟨e x hx, by cases hx; exact label_lt (by decide)⟩⟩
  · show erased' (share 9 1 1 1) none 3 ∈ _; simp [cleaned, erases]
  · simp [cleaned, twice, erases, takes, gives, generated]
  · simp [Holds, cleaned, twice, generated, gives, takes, erases]
  · show erased' (share 12 2 1 1) (some (recd 2)) 3 ∈ _; simp [cleaned, erases]
  · simp [cleaned, twice, erases, takes]
  · refine .moved (me := me 1) (x := task 2) (j := 1) (link := D (byte 1)) (b := body 2) (old := _) ?_ rfl ?_
    · show took' 2 1 ∈ _; simp [cleaned, twice, erases, takes]
    · show Tree _ _ _ (D 9) ((recd 1).name _); rw [recd, record_name]; exact tree_root
  · simp [Holds, cleaned, twice, generated, gives, takes, erases]

/-- The rule for abandoned names with any other label in place of a lower one. -/
def Unordered (O : Oracles) (s : Share) (c : Committee) (x : Task) (b : Bytes) : Prop :=
  Moved O x b ∧ c.Valid O ∧ s.committee = c.name O ∧ (∀ old ∈ x.sharing, c.origin = old.name) ∧
    ∀ next ∈ x.target, c.parent = next.parent ∧ c.label ≠ next.label
/-- **Control.** With no order on labels, two names erase each other after the old one, and nothing is held. -/
def Order : Prop := ∃ O honest root h, Run O honest (Unordered O) h ∧ Premises O honest root (fun _ => Eq) h ∧
  (∀ vk s, ¬ Holds h vk s) ∧ ¬ Safe O honest root h
theorem unordered {n l} (p : (table l).1 = (table lab).1 ∧ (table l).2.1 = (table lab).2.1) (ne : l ≠ lab) :
    Unordered (toy w) (share n l j 1) (recd l) (task lab) (proof lab) :=
  let ⟨a, b, c, d, e⟩ := abandoned (w := w) (j := j) (n := n) p
  ⟨a, b, c, d, fun x hx => ⟨e x hx, by cases hx; exact mt (rep_inj (by norm_num)).1 ne⟩⟩
theorem order : Order := by
  have none : ∀ vk s, ¬ Holds (erases 13 3 (some (recd 3)) 2 cleaned) vk s := by simp [Holds, cleaned, twice, generated, gives, takes, erases]; aesop
  exact ⟨toy false, honest, root, _, run_erases (run_cleaned fun _ => unordered (by decide) (by decide)) (by simp [Holds, cleaned, twice, generated, gives, takes, erases]) sized
    (fun _ => unordered (by decide) (by decide)) (given_of (by decide) (by simp [cleaned, twice, gives, takes, erases]))
    (taken_of (by decide) (by simp [cleaned, twice, takes, erases])), agree_eq ▸ premises (forms_cleaned.left 3 2), none,
    lost (by simp [cleaned, twice, gives, takes, erases, generated]) none⟩

/-- **Control.** If a receipt's digest binds the name alone, newcomers take zeros from strangers under a false parent, the old
shares go on their receipts, and each share that is still held is zero, where the secret is one. -/
def Record : Prop := ∃ O honest root h, Run O honest (MayEraseAbandoned O) h ∧
  Premises O honest root (fun k a a' => if k = 25 then a.take 64 = a'.take 64 else a = a') h ∧
  (∀ i, (root.poly i).eval 0 = 1) ∧ (∀ vk s, Holds h vk s → s.s1 = 0) ∧ ¬ Safe O honest root h
theorem record' : Record := by
  let g := erases 9 1 none 2 (takes 5 (gives 2 generated))
  have only : ∀ vk s, Holds g vk s → ∃ j, s = share 12 5 j 0 := by simp [Holds, g, generated, gives, takes, erases]; aesop
  have same : agree true false = fun k a a' => if k = 25 then a.take 64 = a'.take 64 else a = a' := by
    funext k a a'; by_cases e : k = 25 <;> simp [agree, bound, e]
  refine ⟨toy true, honest, root, g, run_erases (run_takes (run_gives run_generated (by decide) (by simp)) (by decide) (.inl (by decide)))
    (by simp [Holds, generated, gives, takes, erases]) (by simp) (fun _ => mayErase (by decide)) (given_of (by decide) (by simp [gives, takes]))
    (.inr ⟨by decide, 5, by simp [takes], by decide, .inr rfl⟩), same ▸ premises (((forms.gives 2).takes 5).old 2), fun _ => by simp [root],
    fun vk s a => by obtain ⟨j, rfl⟩ := only vk s a; funext i; simp [share], fun safe => ?_⟩
  have tree {n r} (t : Tree (toy true) root g n r) : n = D 9 ∧ r = D 1 := by
    induction t with
    | root => exact ⟨rfl, record_name⟩
    | moved m _ _ ih =>
      simp only [g, erases, takes, gives, generated, erased', took', gave', made', List.mem_cons, reduceCtorEq, false_or, or_false,
        List.not_mem_nil, Event.took.injEq] at m
      have := ih.2
      rcases m with m | m | m <;> (rw [m.2.1] at this; exact absurd (record_name.symm.trans this) (by simp; decide))
  rcases safe (K 1) (share 9 1 1 1) ⟨made' 1, by simp [g, erases, takes, gives, generated], rfl, rfl⟩ tree_root with a | ⟨n, c, t, a⟩
  · obtain ⟨j, e⟩ := only _ _ a; simp at e
  · refine not_whole (fun vk s x => ?_) a
    obtain ⟨j, rfl⟩ := only vk s x
    rw [(tree t).1]; simp [share]

/-- **Control.** If a purpose's digest does not bind the parent, strangers pose as the old committee, and a fresh key is erased. -/
def Parent : Prop := ∃ O honest root h, Run O honest (MayEraseAbandoned O) h ∧
  Premises O honest root (fun k a a' => if k = 1 then a.take 96 ++ a.drop 160 = a'.take 96 ++ a'.drop 160 else a = a') h ∧
  (∀ vk s, ¬ Holds h vk s) ∧ ¬ Safe O honest root h
theorem parent : Parent := by
  have none : ∀ vk s, ¬ Holds (erases 9 1 (some (record 1 0 4 0)) 6 generated) vk s := by simp [Holds, generated, gives, takes, erases]; aesop
  have same : agree false true = fun k a a' => if k = 1 then a.take 96 ++ a.drop 160 = a'.take 96 ++ a'.drop 160 else a = a' := by
    funext k a a'; by_cases e : k = 1 <;> simp [agree, bound, e]
  have posed {s} : Form true true (erased' s (some (record 1 0 4 0)) 6) := .posed (by decide) rfl
  refine ⟨toy false, honest, root, erases 9 1 (some (record 1 0 4 0)) 6 generated, run_erases run_generated (by simp [Holds, generated, gives, takes, erases]) (by rintro _ ⟨⟩; exact record_sized)
    (fun _ => ?_) (.inl (by decide)) (.inl (by decide)), same ▸ premises (forms.add posed posed posed), none, lost (by simp [erases, generated]) none⟩
  exact ⟨moved, record_valid, record_name.symm, by rintro _ ⟨⟩; rfl, by rintro _ ⟨⟩; exact ⟨rfl, label_lt (by decide)⟩⟩

/-- **Control.** If honest holders give to a committee of strangers, the old shares go, and nothing is held. The root is fit, and the other
premises hold, since they do not read who is honest: they are stated here with all keys taken as honest, which makes each record fit. -/
def Careless : Prop := ∃ O honest root h, Run O honest (MayEraseAbandoned O) h ∧
  Fit honest root.record ∧ Premises O (fun _ => True) root (fun _ => Eq) h ∧ (∀ vk s, ¬ Holds h vk s) ∧ ¬ Safe O honest root h
theorem careless : Careless := by
  have gone : ∀ vk s, ¬ Holds (erases 9 1 none 7 (gives 7 generated)) vk s := by simp [Holds, generated, gives, takes, erases]; aesop
  exact ⟨toy false, honest, root, erases 9 1 none 7 (gives 7 generated), run_erases (run_gives run_generated (by decide) (by simp)) (by simp [Holds, generated, gives, takes, erases]) (by simp)
    (fun _ => mayErase (by decide)) (given_of (by decide) (by simp [gives])) (.inl (by decide)),
    record_fit, agree_eq ▸ premises_of (fit := false) ((forms.gives 7).old 7) (by simp [Fit]) (fun _ _ _ _ _ _ _ _ _ _ => by simp [Fit]), gone, lost (by simp [erases, gives, generated]) gone⟩
end Gyre.Erasure.Witness
