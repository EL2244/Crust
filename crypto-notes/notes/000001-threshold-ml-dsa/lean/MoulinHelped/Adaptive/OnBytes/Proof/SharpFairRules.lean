-- Counterpart under static corruption: `MoulinHelped.Proof.SharpFairRules`.
import MoulinHelped.Adaptive.OnBytes.Proof.SharpFairBase
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Fairly
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β ι : Type}

def sends (t : Task G) (i : Party G) : List (Party G) := ((t.rounds.getD 0 []).filter (i ∈ ·.senders t)).flatMap (·.targets t i)
def Good (L : Got) (l : Link G) : Prop :=
  l.n = 0 → l.runBelow.isLeft ∧ l.attempts = 0 ∧ ∀ j ∈ sends l.task l.party, l.sent j ∈ L ∧ (l.sent j).1.length = 1568
def Inv (L : Got) (s : Wires G) : Prop := ∀ l ∈ s.links, Good L l
theorem Good.mono {L L' : Got} {l : Link G} (h : Good L l) (u : L ⊆ L') : Good L' l :=
  fun e => ⟨(h e).1, (h e).2.1, fun j m => ⟨u ((h e).2.2 j m).1, ((h e).2.2 j m).2⟩⟩
def J (p : W G β) (L : Got) (Q : β → Got → Prop := fun _ _ => True) : Prop :=
  ∀ s, Inv L s → Obeys onVault L (p s) fun r L' => L ⊆ L' ∧ Inv L' r.2 ∧ ∀ x ∈ r.1, Q x L'
variable {L : Got} {Q : β → Got → Prop}
theorem J.mono {p : W G β} {P} (h : J p L P) (u : ∀ x L', L ⊆ L' → P x L' → Q x L') : J p L Q :=
  fun s i => (h s i).mono fun _ _ r => ⟨r.1, r.2.1, fun x m => u x _ r.1 (r.2.2 x m)⟩
theorem j_pure {x : β} (h : Q x L := by exact True.intro) : J (pure x : W G β) L Q :=
  fun _ i => ⟨List.Subset.refl _, i, fun _ e => Option.some.inj e ▸ h⟩
theorem j_fail : J (failure : W G β) L Q := fun _ i => ⟨List.Subset.refl _, i, nofun⟩
theorem j_then {p : W G α} {f : α → W G β} {P} (h : J p L P) (u : ∀ x L', L ⊆ L' → P x L' → J (f x) L' Q) : J (p >>= f) L Q :=
  fun s i => Obeys.bind (h s i) fun r L' m => by
    rcases r with ⟨_ | x, s'⟩
    exacts [⟨m.1, m.2.1, nofun⟩, (u x L' m.1 (m.2.2 x rfl) s' m.2.1).mono fun _ _ v => ⟨List.Subset.trans m.1 v.1, v.2⟩]
theorem j_ite {p q : W G α} {f : α → W G β} {x : Prop} [Decidable x] {P} (h : J (if x then p else q) L P)
    (u : ∀ x L', L ⊆ L' → P x L' → J (f x) L' Q) : J (if x then p >>= f else q >>= f) L Q := by
  split_ifs at h ⊢ <;> exact j_then h u
theorem j_map {p : W G α} {f : α → β} (h : J p L fun x => Q (f x)) : J (f <$> p) L Q :=
  j_then (f := fun x => pure (f x)) h fun _ _ _ r => j_pure r
theorem j_get {f : Wires G → W G β} (h : ∀ s, Inv L s → J (f s) L Q) : J (get >>= f) L Q := fun s i => h s i s i
theorem j_set {s' : Wires G} {f : Unit → W G β} (i : Inv L s') (h : J (f ()) L Q) : J (set s' >>= f) L Q := fun _ _ => h s' i
theorem j_modify {u : Wires G → Wires G} {f : Unit → W G β} (i : ∀ s, Inv L s → Inv L (u s)) (h : J (f ()) L Q) :
    J (modify u >>= f) L Q := fun s m => h (u s) (i s m)
theorem j_need {p : Prop} {f : Unit → W G β} (h : p → J (f ()) L Q) : J (need' p >>= f) L Q := by
  unfold need'; split_ifs with c
  exacts [h c, j_fail]
theorem j_down {x : Vault G} (o : onVault.ok L x := by exact True.intro) (n : ∀ r, onVault.upd L x r = L := by exact fun _ => rfl) :
    J (down x) L := fun _ i => ⟨o, fun r _ => by rw [n r]; exact ⟨List.Subset.refl _, i, fun _ _ => trivial⟩⟩
theorem j_enc (h : Party G ⊕ Bytes) : J (down (.sec (.enc h)) : W G _) L fun r L' => ∀ y ∈ r, y ∈ L' ∧ y.1.length = 1568 :=
  fun _ i => ⟨trivial, fun r f => ⟨List.subset_append_right _ _, fun l m => (i l m).mono (List.subset_append_right _ _), by
    rintro _ ⟨⟩ y m; exact ⟨List.mem_append_left _ (by simpa using m), f y m⟩⟩⟩
theorem j_hash (w : String) (p : List Bytes) : J (Hash w p : W G Bytes) L := j_down
theorem j_mapM {f : ι → W G α} (l : List ι) {P : ι → α → Got → Prop} (up : ∀ i a L L', L ⊆ L' → P i a L → P i a L')
    (h : ∀ i ∈ l, ∀ L', L ⊆ L' → J (f i) L' (P i)) : J (l.mapM f) L fun out L' => List.Forall₂ (P · · L') l out := by
  induction l generalizing L with
  | nil => exact j_pure .nil
  | cons i l ih =>
    rw [List.mapM_cons]
    refine j_then (h i (by simp) _ (List.Subset.refl _)) fun a L₁ u p => ?_
    refine j_then ((ih fun j m L' v => h j (by simp [m]) L' (List.Subset.trans u v)).mono (Q := fun out L' => P i a L' ∧ List.Forall₂ (P · · L') l out)
      fun _ _ v e => ⟨up _ _ _ _ v p, e⟩) fun _ _ _ e => j_pure (.cons e.1 e.2)
theorem j_loop {f : ι → W G α} (l : List ι) (h : ∀ i ∈ l, ∀ L', L ⊆ L' → J (f i) L') : J (l.mapM f) L :=
  (j_mapM l (fun _ _ _ _ _ _ => trivial) h).mono fun _ _ _ _ => trivial
theorem j_filterM {f : ι → W G Bool} (l : List ι) (h : ∀ i L, J (f i) L) : J (l.filterM f) L := by
  suffices u : ∀ (l acc : List ι) L, J (List.filterAuxM f l acc) L by
    unfold List.filterM; exact j_then (u l [] L) fun _ _ _ _ => j_pure
  intro l; induction l with
  | nil => exact fun _ _ => j_pure
  | cons i l ih => exact fun acc L => j_then (h i L) fun _ _ _ _ => ih _ _
theorem inv_set {l : Link G} (h : Good L l) (c : ℕ) (s : Wires G) (i : Inv L s) : Inv L { s with links := s.links.set c l } :=
  fun x m => (List.mem_or_eq_of_mem_set m).elim (i x) (· ▸ h)
theorem inv_add {l : Link G} (h : Good L l) (s : Wires G) (i : Inv L s) : Inv L { s with links := s.links ++ [l] } :=
  fun x m => (List.mem_append.1 m).elim (i x) fun m => List.mem_singleton.1 m ▸ h

theorem encode_one {y : Bytes} (h : y.length = 1568) : ∃ p : Bytes, p.length = 3 ∧ encode [y] = p ++ y := by
  refine ⟨_, ?_, by simp only [encode_form, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl⟩
  simp only [h, List.length_cons, List.length_reverse, le, List.length_map, List.length_range]; decide
theorem tails_two (p : List Bytes) {a b : Bytes} (ha : a.length = 1568) (hb : b.length = 1568) : tails (encode (p ++ [a, b])) = [b, a] := by
  obtain ⟨x, hx, ea⟩ := encode_one ha; obtain ⟨y, hy, eb⟩ := encode_one hb
  have e : encode (p ++ [a, b]) = encode p ++ x ++ a ++ (y ++ b) := by
    rw [List.append_assoc (encode p), ← ea, ← eb]; simp [encode_form]
  have r (u v : Bytes) (n) (h : v.length = n) : (u ++ v).rtake n = v ∧ (u ++ v).rdrop n = u := by
    subst h; simp [List.rtake, List.rdrop]
  rw [tails, e, (r _ (y ++ b) 1571 (by simp [hy, hb])).2, (r _ a _ ha).1, ← List.append_assoc, (r _ b _ hb).1]

theorem cut_mem {l : Link G} {common private' x} (e : l.cut common private' = some x) {f j ct} (m : ((f, j), ct) ∈ x.ps) :
    f ∈ l.fields ∧ j ∈ f.sources l.task l.party ∧ ct.length = (f.pieceAt l.task j).1.size + (f.pieceAt l.task j).2 := by
  simp only [Link.cut, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨c, -, p, hp, rfl⟩ := e
  have u := List.of_mem_zip m
  obtain ⟨f', hf, u1⟩ := List.mem_flatMap.1 u.1
  obtain ⟨j', hj, u2⟩ := List.mem_map.1 u1
  cases u2
  refine ⟨hf, hj, ?_⟩
  simp only [cutBy] at hp
  split_ifs at hp with c
  cases hp
  have := List.forall₂_map_left_iff.1 c.2
  exact (List.forall₂_zip this m).1
theorem first_caps {t : Task G} {f : Field G} {i j : Party G} (hf : f ∈ t.rounds.getD 0 []) (hj : j ∈ f.sources t i) :
    f.pieceAt t j = ([], 1568) ∧ j ∈ sends t i := by
  have m {g : Field G} (hg : g ∈ t.rounds.getD 0 []) (a : i ∈ g.senders t) (b : j ∈ g.targets t i) : j ∈ sends t i :=
    List.mem_flatMap.2 ⟨g, List.mem_filter.2 ⟨hg, decide_eq_true a⟩, b⟩
  have c : ∃ u v, f = .ciphertexts u v := by
    rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;>
      simp only [Task.rounds, List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
      rcases hf with rfl | rfl | rfl <;> first | exact ⟨_, _, rfl⟩ | cases of_decide_eq_true (List.mem_filter.1 hj).2
  obtain ⟨u, v, rfl⟩ := c
  obtain ⟨a, b⟩ := List.mem_filter.1 hj
  replace b := of_decide_eq_true b
  refine ⟨rfl, ?_⟩
  by_cases e : i = j
  · subst e; exact m hf a b
  have b' := List.mem_of_mem_erase b
  have n (v : List (Party G)) (h : j ∈ v) : j ∈ v.erase i := (List.mem_erase_of_ne (Ne.symm e)).2 h
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;>
    simp only [Task.rounds, List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
    false_or, Field.ciphertexts.injEq] at hf m
  · obtain ⟨rfl, rfl⟩ := hf; exact m (.inr rfl) b' (n _ a)
  · rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact m (.inr (.inr rfl)) b' (n _ (List.mem_append_left _ a))
    · rcases List.mem_append.1 b' with b' | b'
      exacts [m (.inr (.inl rfl)) b' (n _ a), m (.inr (.inr rfl)) b' (n _ (List.mem_append_right _ a))]
end MoulinHelped.Adaptive.OnBytes.Linking.Fairly
