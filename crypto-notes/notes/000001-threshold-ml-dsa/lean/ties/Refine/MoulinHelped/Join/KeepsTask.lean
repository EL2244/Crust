import Refine.MoulinHelped.Join.KeepsFrame
import Refine.MoulinHelped.Join.StartTask
open MoulinHelped
/-! # The task of a start, as the caller finds it and as the game tests it -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {u : Fin 2 → Fin 64 → Fin 256}
variable {j : Party G} {task : Bytes} {ρ ρ' : ℕ} {y y' : Bytes} {c c' : committee.Committee}

theorem mem_on {i : Party G} : i ∈ G.members ρ ↔ G.committee i = ρ := by simp [Setup.members]
theorem heldIn_congr {v : Wires G} {S S' : Finset (Party G)} (h : j ∈ S ↔ j ∈ S') (ρ nm) : heldIn v j S ρ nm = heldIn v j S' ρ nm := by
  simp only [heldIn, h]
theorem heldIn_some {v : Wires G} {S nm r} (h : heldIn v j S ρ nm = some r) : r.2.1 = nm ∧ r.2.2.1.committee = ρ ∧ (j ∈ S → r.1 = j) := by
  unfold heldIn at h; have := List.find?_some h; exact of_decide_eq_true this
theorem pairwise_eq {α : Type} {R : α → α → Prop} (symm : ∀ a b, R a b → R b a) {l : List α} (h : l.Pairwise R) {a b} (ha : a ∈ l) (hb : b ∈ l)
    (n : ¬ R a b) : a = b := by
  induction h with
  | nil => cases ha
  | cons u _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    exacts [rfl, absurd (u _ hb') n, absurd (symm _ _ (u _ ha')) n, ih ha' hb']
theorem named_mem {z} (h : w.named X z = some (ρ, y, c)) : (ρ, y, c) ∈ w.committees ∧ List.ofFn (X.hashOf "cohort" [y]) = z :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem find_rows {α β γ : Type} (p : α → Bool) (q : β → Bool) : ∀ (a : List α) (b : List β) (d : List γ), b.length = a.length → d.length = a.length →
    (∀ r ∈ a.zip (b.zip d), p r.1 = q r.2.1) →
    a.find? p = none ∧ b.find? q = none ∨ ∃ r ∈ a.zip (b.zip d), a.find? p = some r.1 ∧ b.find? q = some r.2.1
  | [], [], _, _, _, _ => .inl ⟨rfl, rfl⟩
  | x :: a, z :: b, v :: d, h1, h2, h => by
    have e := h (x, z, v) (by simp)
    cases c : q z
    · rw [List.find?_cons_of_neg (by simp [show p x = _ from e, c]), List.find?_cons_of_neg (by simp [c])]
      exact (find_rows p q a b d (by simpa using h1) (by simpa using h2) fun r m => h r (by simp [m])).imp_right
        fun ⟨r, m, u⟩ => ⟨r, by simp [m], u⟩
    · exact .inr ⟨(x, z, v), by simp, List.find?_cons_of_pos (by simp [show p x = _ from e, c]), List.find?_cons_of_pos c⟩
theorem byte_val {p : ℕ} (h : p < 256) : (Fin.ofNat 256 p).val = p := Nat.mod_eq_of_lt h
theorem le_one_byte (b : Fin 256) : le 1 b.val = [b] := by rw [le_one']; simp
/-- The points of the signers read back from their list. -/
theorem points_counted (ok : G.Ok) {S : Finset (Party G)} {P : Finset ℕ} (h : P ⊆ S.image G.point) : pointsIn (counted (P.sort (· ≤ ·))) = P := by
  have b (p) (hp : p ∈ P) : (Fin.ofNat 256 p).val = p := by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (h hp); exact byte_val (by have := (ok.1 i).2; omega)
  ext p
  simp only [pointsIn, List.mem_toFinset, List.mem_map, mem_counted, mem_sort]
  exact ⟨fun ⟨_, ⟨q, m, rfl⟩, e⟩ => e ▸ (b q m).symm ▸ m, fun m => ⟨_, ⟨p, m, rfl⟩, b p m⟩⟩
/-- The signers that a task names are its signers. -/
theorem named_keepers (ok : G.Ok) {S : Finset (Party G)} {P : Finset ℕ} (sub : S ⊆ G.members ρ) (h : P ⊆ S.image G.point) :
    namedIn ρ (counted (P.sort (· ≤ ·))) = {i ∈ S | G.point i ∈ P} := by
  ext i
  simp only [namedIn, mem_filter, List.contains_iff_mem, mem_counted, mem_sort]
  refine ⟨fun ⟨a, p, m, e⟩ => ?_, fun ⟨a, m⟩ => ⟨sub a, _, m, rfl⟩⟩
  obtain ⟨i', m', rfl⟩ := mem_image.1 (h m)
  exact point_byte ok a (sub m') e ▸ ⟨m', m⟩
theorem parts_make (v : Bytes) : taskParts X y [] v (.keygen ρ : MoulinHelped.Task G) =
    [text "moulin-h-1", [1], [0], List.ofFn (X.hashOf "cohort" [y]), counted (pointsOf (G.members ρ)), []] := by
  simp only [taskParts, Task.attempts, le_one']; rfl
theorem parts_reshare (v : Bytes) (S : Finset (Party G)) (key) : taskParts X y y' v (.reshare S key ρ') = [text "moulin-h-1", [3], [0],
    List.ofFn (X.hashOf "cohort" [y]), le 1 #S ++ (pointsOf S).flatMap (le 2), v, List.ofFn (X.hashOf "cohort" [y']), startKeyHash X key] := by
  simp only [taskParts, Task.attempts, Task.partyList, Task.parties, List.length_map, length_sort, le_one' 0]; rfl
/-- The caller's search for the share that the task names. -/
def World.held (w : World G) (j : Party G) (ρ : ℕ) (task : Bytes) : Option (Owned G) :=
  w.shares.find? fun x => bytes x.share.public.name.val = part task 5 ∧ G.committee x.party = ρ ∧ (G.committee j = ρ → x.party = j)
/-- The bytes of the task t₀ on these committees, which passes its test and holds j. -/
def Bears (X : Tables) (j : Party G) (task old new : Bytes) (t₀ : MoulinHelped.Task G) : Prop :=
  t₀.Ok ∧ j ∈ t₀.parties ∪ t₀.receivers ∧ task = encode (taskParts X old new (part task 5) t₀)
variable (T : Tied k X Ready Signs n w t s)
include T

theorem Tied.home (z : Bytes) : homeOf s.1.1 z = (w.named X z).map (·.1) := by
  rw [homeOf, T.committees, List.find?_map, Option.map_map]; rfl
theorem Tied.same_bytes {d e} (h : (ρ, y, c) ∈ w.committees) (h' : (ρ, d, e) ∈ w.committees) : d = y :=
  congrArg (·.2.1) (List.inj_on_of_nodup_map T.once h' h rfl)
/-- Both searches find the same row, or none. -/
theorem Tied.held (ρ : ℕ) : w.held j ρ task = none ∧ heldIn s.1.1 j (G.members ρ) ρ (part task 5) = none ∨
    ∃ r ∈ rows w s, w.held j ρ task = some r.1 ∧ heldIn s.1.1 j (G.members ρ) ρ (part task 5) = some r.2.1 := by
  refine find_rows _ _ _ _ _ T.lengths.1 T.lengths.2 fun r m => ?_
  obtain ⟨⟨p1, -, p3, -⟩, ⟨_, _, x, -, a, -, b, -⟩, -⟩ := T.stores r m
  simp only [decide_eq_decide, mem_on, a.shared.1, b, a.home, p1, p3]
/-- What the row that the task names holds. -/
theorem Tied.row {r} (m : r ∈ rows w s) (hm : (ρ, y, c) ∈ w.committees) (h : heldIn s.1.1 j (G.members ρ) ρ (part task 5) = some r.2.1) :
    r.2.1.2.2.1.committee = ρ ∧ (G.committee j = ρ → r.1.party = j) ∧ KeyOf w s r.1 r.2.1.2.2.1 ∧ ∃ x, ShareIs X r.1.share r.1.party r.2.1.2.2.1 y x ∧
      x.view = part task 5 ∧ (s.1.2.2.2.stored.find? fun v => v.1 = r.1.party ∧ v.2.1 = r.2.1.2.2.1).map (·.2.2) = some x.share ∧
      ∀ i ∈ (G.members ρ).erase r.1.party, s.2.1.pairs.getD (r.2.1.2.2.2 i) [] = x.keys (G.point i) ∧ r.2.1.2.2.2 i < s.2.1.pairs.length := by
  obtain ⟨⟨p1, p2, p3, -⟩, ⟨d, e, x, a1, a2, a3, a4, a5⟩, -⟩ := T.stores r m
  obtain ⟨f1, f2, f3⟩ := heldIn_some h
  rw [p3, f2] at a1 a5
  rw [p3, T.same_bytes hm a1] at a2
  refine ⟨f2, fun u => p1.symm.trans (f3 (mem_on.2 u)), ⟨_, _, m, p3⟩, x, a2, a4.trans f1, ?_, a5⟩
  have mv : r.2.2 ∈ s.1.2.2.2.stored := (List.of_mem_zip (List.of_mem_zip m).2).2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨r.2.2, mv, by simp [p2, p3]⟩ :
    (s.1.2.2.2.stored.find? fun v => v.1 = r.1.party ∧ v.2.1 = r.2.1.2.2.1).isSome)
  have ev : v.1 = r.2.2.1 ∧ v.2.1 = r.2.2.2.1 := by rw [p2, p3]; simpa using List.find?_some hv
  have : v = r.2.2 := pairwise_eq (fun _ _ h e u => h e.symm u.symm) T.single (List.mem_of_find?_eq_some hv) mv fun h => h ev.1 ev.2
  rw [hv, this, a3]; rfl

/-- A task that the game takes is one that the caller finds. -/
theorem Tied.taken {parts t₀ keys} (h : testsOf X s.1.1 j task = some (parts, t₀, keys)) (ok : t₀.Ok) (hj : j ∈ t₀.parties ∪ t₀.receivers) :
    ∃ ρ y c, w.named X (part task 3) = some (ρ, y, c) ∧ ((part task 1 = [1] ∧ part task 5 = [] ∧ Bears X j task y [] (.keygen ρ)) ∨
      ∃ r, heldIn s.1.1 j (G.members ρ) ρ (part task 5) = some r ∧ part task 1 ≠ [1] ∧
        ((part task 1 ≠ [3] ∧ ∃ S K, Bears X j task y [] (.batch S r.2.2.1 K)) ∨
        part task 1 = [3] ∧ ∃ S ρ' y' c', w.named X (part task 6) = some (ρ', y', c') ∧ Bears X j task y y' (.reshare S r.2.2.1 ρ'))) := by
  obtain ⟨e, kd, kb, ros, sts, nm, more, ρ, rfl, hρ, h⟩ := tests_names h
  have p := part_of e
  have en := decode_some e
  obtain ⟨⟨_, y, c⟩, hn, rfl⟩ := Option.map_eq_some_iff.1 ((T.home ros).symm.trans hρ)
  have ey := (named_mem hn).2
  refine ⟨_, y, c, by rw [p]; exact hn, ?_⟩
  simp only [Bears, p, List.getD_cons_succ, List.getD_cons_zero]
  dsimp only at h
  have sub {ρ} : namedIn (G := G) ρ sts ⊆ G.members ρ := filter_subset _ _
  rcases h with ⟨rfl, rfl, ⟨rfl, rfl, eS, es⟩, rfl, rfl⟩ | ⟨x, hx, ⟨T, rfl, rfl, es, eT, rfl, rfl⟩ | ⟨T, a, b, rfl, rfl, ha, es, eT, rfl, rfl⟩ |
    ⟨new, ρ', rfl, rfl, h', rfl, es, rfl, rfl⟩⟩
  · exact .inl ⟨rfl, rfl, ok, hj, by rw [en, es, eS, ← ey, parts_make]⟩
  · have hj' := (mem_union.1 hj).resolve_right (notMem_empty _)
    refine .inr ⟨x, (heldIn_congr (iff_of_true (sub hj') hj') _ _).trans hx, by simp, .inl ⟨by simp, _, _, ok, hj, ?_⟩⟩
    rw [en, ← ey]; simp only [taskParts, Task.attempts, le_one_byte, if_true]; erw [← es, ← eT]; rfl
  · have hj' := (mem_union.1 hj).resolve_right (notMem_empty _)
    refine .inr ⟨x, (heldIn_congr (iff_of_true (sub hj') hj') _ _).trans hx, by simp, .inl ⟨by simp, _, _, ok, hj, ?_⟩⟩
    rw [en, ← ey]; simp only [taskParts, Task.attempts, le_one_byte, if_neg (show ¬ a.val = 0 by simpa using ha)]
    erw [← es, ← eT]; rfl
  · obtain ⟨⟨_, y', c'⟩, hn', rfl⟩ := Option.map_eq_some_iff.1 ((T.home new).symm.trans h')
    have both : j ∈ G.members _ ↔ j ∈ namedIn _ sts := ⟨fun u => (mem_union.1 hj).resolve_right fun v =>
      ok.2.2.2.1 ((mem_on.1 v).symm.trans ((mem_on.1 u).trans (heldIn_some hx).2.1.symm)), fun u => sub u⟩
    refine .inr ⟨x, (heldIn_congr both _ _).trans hx, by simp, .inr ⟨rfl, _, _, y', c', hn', ok, hj, ?_⟩⟩
    rw [parts_reshare, ← es, ey, (named_mem hn').2]; exact en
variable (ok : G.Ok) (short : task.length < 2 ^ 60) (hn : w.named X (part task 3) = some (ρ, y, c))
include short hn
omit T hn in
theorem Bears.decode {old new t₀} (b : Bears X j task old new t₀) : decodeParts task = some (taskParts X old new (part task 5) t₀) := by
  have := Code.decodeParts_encode (p := taskParts X old new (part task 5) t₀) (by rw [← b.2.2]; omega)
  rwa [← b.2.2] at this
theorem Tied.home_old : homeOf s.1.1 (List.ofFn (X.hashOf "cohort" [y])) = some ρ := by rw [T.home, (named_mem hn).2, hn]; rfl
include ok
theorem Tied.tests_make (b : Bears X j task y [] (.keygen ρ)) :
    testsOf X s.1.1 j task = some (taskParts X y [] (part task 5) (.keygen ρ : MoulinHelped.Task G), .keygen ρ, 0) :=
  have e := named_counted ok (S := G.members ρ) subset_rfl
  names_tests (b.decode short) ⟨1, 0, _, counted (pointsOf (G.members ρ)), [], [], ρ, parts_make _, T.home_old short hn,
    .inl ⟨rfl, rfl, ⟨rfl, rfl, e, by rw [e]⟩, rfl, rfl⟩⟩
variable {r : WireRec G} (hr : heldIn s.1.1 j (G.members ρ) ρ (part task 5) = some r)
include hr
theorem Tied.tests_batch {S K} (sz : #S ≤ 128) (b : Bears X j task y [] (.batch S r.2.2.1 K)) :
    testsOf X s.1.1 j task = some (taskParts X y [] (part task 5) (.batch S r.2.2.1 K : MoulinHelped.Task G), .batch S r.2.2.1 K, r.2.2.2) := by
  have home : r.2.2.1.committee = ρ := (heldIn_some hr).2.1
  have sub : S ⊆ G.members ρ := home ▸ b.1.1
  have hj : j ∈ S := by simpa [Task.parties, Task.receivers] using b.2.1
  have e := named_counted ok sub
  have hx : heldIn s.1.1 j (namedIn ρ (counted (pointsOf S))) ρ (part task 5) = some r := by
    rw [e]; exact (heldIn_congr (iff_of_true hj (sub hj)) _ _).trans hr
  obtain ⟨K, a, u, P⟩ := K
  obtain ⟨-, -, ⟨-, -, kP⟩, -, k2, -, k3⟩ := b.1
  have eP := points_counted ok kP
  refine names_tests (b.decode short) ?_
  rcases k3 with ⟨rfl, rfl⟩ | ⟨k3, k4, -, k5⟩
  · exact ⟨2, .ofNat 256 K, _, counted (pointsOf S), _, _, ρ, by simp only [taskParts, Task.attempts, le_one', if_true]; rfl, T.home_old short hn,
      .inr ⟨r, hx, .inl ⟨_, rfl, rfl, by rw [e], by rw [eP], by rw [e, eP, byte_val (by omega)], rfl⟩⟩⟩
  · exact ⟨4, .ofNat 256 K, _, counted (pointsOf S), _, _, ρ, by simp only [taskParts, Task.attempts, le_one', if_neg (show ¬ a = 0 by omega)]; rfl,
      T.home_old short hn, .inr ⟨r, hx, .inr (.inl ⟨_, .ofNat 256 a, .ofNat 256 u, rfl, rfl, fun z => by
        have := congrArg Fin.val z; rw [byte_val (by omega)] at this; simp at this; omega, by rw [e], by rw [eP],
        by rw [e, eP, byte_val (by omega), byte_val (by omega), byte_val (by omega)], rfl⟩)⟩⟩
theorem Tied.tests_reshare {S} (hn' : w.named X (part task 6) = some (ρ', y', c')) (b : Bears X j task y y' (.reshare S r.2.2.1 ρ')) :
    testsOf X s.1.1 j task = some (taskParts X y y' (part task 5) (.reshare S r.2.2.1 ρ' : MoulinHelped.Task G), .reshare S r.2.2.1 ρ',
      if j ∈ S then r.2.2.2 else 0) := by
  have home : r.2.2.1.committee = ρ := (heldIn_some hr).2.1
  have sub : S ⊆ G.members ρ := home ▸ b.1.1
  have e := named_wide ok sub #S
  have both : j ∈ S ↔ j ∈ G.members ρ := ⟨fun u => sub u, fun u => (mem_union.1 b.2.1).resolve_right fun v =>
    b.1.2.2.2.1 ((mem_on.1 v).symm.trans ((mem_on.1 u).trans home.symm))⟩
  refine names_tests (b.decode short) ⟨3, 0, _, le 1 #S ++ (pointsOf S).flatMap (le 2), _, _, ρ,
    parts_reshare .., T.home_old short hn, .inr ⟨r, ?_, .inr (.inr
      ⟨List.ofFn (X.hashOf "cohort" [y']), ρ', rfl, rfl, by rw [T.home, (named_mem hn').2, hn']; rfl, rfl, by rw [e], by rw [e], by rw [e]⟩)⟩⟩
  rw [e]; exact (heldIn_congr both _ _).trans hr
end Refine.Helped
