import MoulinMajority.Proof.AlgSeats
import MoulinMajority.Proof.LinkPlaceCore
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace MoulinMajority.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {t : Task G} {a b j : Party G} {l : Link G}

abbrev In (t : Task G) (a : Party G) : Prop := a ∈ t.parties ∪ t.receivers
theorem number_le (hG : G.Ok) (a : Party G) : t.number a ≤ 256 ∧ (t.receivers = ∅ → t.number a ≤ 128) := by
  have := point_le hG a
  unfold Task.number; split_ifs with h
  · exact ⟨by omega, fun e => by simp [e] at h⟩
  · exact ⟨by omega, fun _ => this.2⟩
theorem number_inj (hG : G.Ok) (ht : t.Ok) (ha : In t a) (hb : In t b) (e : t.number a = t.number b) : a = b := by
  have pa := point_le hG a; have pb := point_le hG b
  unfold Task.number at e
  by_cases x : a ∈ t.receivers <;> by_cases y : b ∈ t.receivers <;> simp only [x, y, if_true, if_false] at e
  · cases t with
    | reshare S key ρ => exact point_injOn hG ρ x y (by omega)
    | _ => cases x
  · omega
  · omega
  · exact point_injOn hG _ (old_subset ht ((mem_union.1 ha).resolve_right x)) (old_subset ht ((mem_union.1 hb).resolve_right y)) e
theorem part_inj (hG : G.Ok) (ht : t.Ok) (ha : In t a) (hb : In t b) (e : t.part a = t.part b) : a = b := by
  have x := number_le (t := t) hG a; have y := number_le (t := t) hG b
  refine number_inj hG ht ha hb ?_
  unfold Task.part at e; split_ifs at e with n
  · exact Byte.le_inj (by have := x.2 n; omega) (by have := y.2 n; omega) e
  · exact Byte.le_inj (by omega) (by omega) e
theorem all_nodup (ht : t.Ok) : (t.partyList ++ t.receiverList).Nodup :=
  List.Nodup.append (sort_nodup ..) (sort_nodup ..) fun _ x y =>
    disjoint_left.1 (disjoint_old_new ht) ((mem_sort _).1 x) ((mem_sort _).1 y)
theorem mem_others (ht : l.task.Ok) : j ∈ others l ↔ j ≠ l.party ∧ In l.task j := by
  rw [others, (all_nodup ht).mem_erase_iff]; simp [Task.partyList, Task.receiverList]
theorem partners_others (h : j ∈ l.task.partners l.party) : j ∈ others l := by
  unfold Task.partners at h; split_ifs at h with hi
  · exact h
  · have m := List.mem_of_mem_erase h
    exact (List.mem_erase_of_ne fun (e : j = l.party) => hi (.inl (e ▸ m))).2
      (List.mem_append_left _ ((mem_sort _).2 (dealers_subset _ (List.mem_toFinset.2 m))))
def Dir (l : Link G) (j a b : Party G) : Prop := a = l.party ∧ b = j ∨ a = j ∧ b = l.party
def ptOf (pc rc : Option (ℕ ⊕ Bytes)) (l : Link G) (a b : Party G) (u : Use) (h : Bool) : Option Place :=
  if u = .online then (pc.bind (·.getLeft?)).map fun c => (1, c, label "pad", encode ([l.sid, l.task.part a, l.task.part b] ++ [le 8 (modulus h)]))
  else (rc.bind (·.getLeft?)).bind fun c => (l.streamId a b u h).input.map fun w => (2, c, label w.1, encode w.2)
def pt (s : HiddenStore G) (l : Link G) (j a b : Party G) (u : Use) (h : Bool) : Option Place := ptOf (pairOf s l j) (runOf s l j) l a b u h
theorem left_some {o : Option (ℕ ⊕ Bytes)} {c} : o.bind (·.getLeft?) = some c ↔ o = some (.inl c) := by
  rcases o with _ | _ | _ <;> simp
variable {s : HiddenStore G} {u u' : Use} {h h' : Bool} {x : Place}
theorem pt_cases (e : pt s l j a b u h = some x) :
    (u = .online ∧ ∃ c, pairOf s l j = some (.inl c) ∧ x = (1, c, label "pad", encode ([l.sid, l.task.part a, l.task.part b] ++ [le 8 (modulus h)]))) ∨
    u ≠ .online ∧ ∃ c w, runOf s l j = some (.inl c) ∧ (l.streamId a b u h).input = some w ∧ x = (2, c, label w.1, encode w.2) := by
  unfold pt ptOf at e; split_ifs at e with q
  · obtain ⟨c, p, rfl⟩ := Option.map_eq_some_iff.1 e; exact .inl ⟨q, c, left_some.1 p, rfl⟩
  · obtain ⟨c, p, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨w, i, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .inr ⟨q, c, w, left_some.1 p, i, rfl⟩
theorem spot_label {sp : StreamId} {w} (i : sp.input = some w) : w.1 ∈ ["point", "deal", "show pad", "round pad", "field pad"] := by
  obtain ⟨u, h, a, b⟩ := sp
  cases u <;> cases h <;> simp only [StreamId.input] at i <;> cases i <;> simp
theorem label_inj {v w : String} (hv : v ∈ labels) (hw : w ∈ labels) (e : label v = label w) : v = w :=
  List.inj_on_of_nodup_map Byte.labels_apart hv hw e
theorem pt_facts (e : pt s l j a b u h = some x) : At x h ∧ x.2.2.1 ≠ label "dither" ∧ x.2.2.1 ≠ label "key" ∧ x.2.2.1 ≠ label "seed" := by
  rcases pt_cases e with ⟨-, c, -, rfl⟩ | ⟨-, c, w, -, i, rfl⟩
  · exact ⟨nofun, fun q => by simpa using label_inj (by decide) (by decide) q, fun q => by simpa using label_inj (by decide) (by decide) q,
      fun q => by simpa using label_inj (by decide) (by decide) q⟩
  · have m := spot_label i
    have ne (v : String) (hv : v ∈ labels) (n : v ∉ ["point", "deal", "show pad", "round pad", "field pad"]) : label w.1 ≠ label v :=
      fun q => n (label_inj (Byte.input_ok i).1 hv q ▸ m)
    exact ⟨fun _ => ⟨_, w, i, rfl, rfl⟩, ne _ (by decide) (by decide), ne _ (by decide) (by decide), ne _ (by decide) (by decide)⟩
theorem modulus_inj (e : le 8 (modulus h) = le 8 (modulus h')) : h = h' := by
  cases h <;> cases h'
  exacts [rfl, (Byte.le8_ne e.symm).elim, (Byte.le8_ne e).elim, rfl]
theorem part_length (a : Party G) : (t.part a).length ≤ 2 := by unfold Task.part; rw [Byte.le_length]; split_ifs <;> omega
theorem pt_eq {l' : Link G} {j' a' b' : Party G} (r : l.sid.length = 64) (e : pt s l j a b u h = some x) (e' : pt s l' j' a' b' u' h' = some x) :
    u = u' ∧ h = h' ∧ ((∃ c, pairOf s l j = some (.inl c) ∧ pairOf s l' j' = some (.inl c) ∧ l.sid = l'.sid ∧
      l.task.part a = l'.task.part a' ∧ l.task.part b = l'.task.part b') ∨
    ∃ c, runOf s l j = some (.inl c) ∧ runOf s l' j' = some (.inl c) ∧ l.streamId a b u h = l'.streamId a' b' u' h') := by
  rcases pt_cases e with ⟨rfl, c, p, rfl⟩ | ⟨-, c, w, p, i, rfl⟩ <;>
    rcases pt_cases e' with ⟨rfl, c', p', q⟩ | ⟨-, c', w', p', i', q⟩ <;> simp only [Prod.mk.injEq] at q
  · obtain ⟨-, rfl, -, q⟩ := q
    have pa := part_length (t := l.task) a; have pb := part_length (t := l.task) b
    have := Byte.encode_inj _ _ ((Byte.encode_length_le _ fun p m => Byte.small_lt (by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl <;> first | omega | simp [Byte.le_length])).trans_lt
      (Byte.small_lt (by simp [Byte.le_length]; omega))) q
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at this
    exact ⟨rfl, modulus_inj this.2.2.2, .inl ⟨c, p, p', this.1, this.2.1, this.2.2.1⟩⟩
  · exact absurd q.1 (by decide)
  · exact absurd q.1 (by decide)
  · obtain ⟨-, rfl, q, q'⟩ := q
    have := Byte.inputs_apart _ _ _ _ i i' q q'
    exact ⟨congrArg (·.1) this, congrArg (·.2.1) this, .inr ⟨c, p, p', this⟩⟩
theorem spot_inj (hG : G.Ok) (ht : l.task.Ok) {l' : Link G} {a' b' : Party G} (q : l'.task = l.task) (ha : In l.task a) (hb : In l.task b) (ha' : In l.task a')
    (hb' : In l.task b') (e : l.streamId a b u h = l'.streamId a' b' u' h') : a = a' ∧ b = b' := by
  simp only [Link.streamId, q, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  have n (c : Party G) : l.task.number c % 2 ^ 16 = l.task.number c := Nat.mod_eq_of_lt (by have := (number_le (t := l.task) hG c).1; omega)
  simp only [n] at e
  exact ⟨number_inj hG ht ha ha' e.2.2.1, number_inj hG ht hb hb' e.2.2.2⟩

abbrev First (G : Setup) := ℕ × SessionId G × Link G
def Cond (s : HiddenStore G) (y : First G) (j : Party G) (y' : First G) (j' : Party G) : Prop :=
  if Placed y.2.2 j ∧ Placed y'.2.2 j' ∧ y'.2.1 = y.2.1 ∧ y'.2.2.party = j ∧ j' = y.2.2.party then
    pairOf s y.2.2 j = pairOf s y'.2.2 j' ∧ runOf s y.2.2 j = runOf s y'.2.2 j' ∧ y.2.2.sid = y'.2.2.sid
  else (∀ c, runOf s y.2.2 j = some (.inl c) → runOf s y'.2.2 j' ≠ some (.inl c)) ∧
    (Placed y.2.2 j ∨ Placed y'.2.2 j' → pairOf s y.2.2 j ≠ pairOf s y'.2.2 j' ∨ y.2.2.sid ≠ y'.2.2.sid) ∧
    (y'.1 ≠ y.1 → ¬ (y'.2.1 = y.2.1 ∧ y'.2.2.party = y.2.2.party))
theorem Cond.symm {y y' : First G} {j j'} (c : Cond s y j y' j') : Cond s y' j' y j := by
  unfold Cond at *
  by_cases q : Placed y.2.2 j ∧ Placed y'.2.2 j' ∧ y'.2.1 = y.2.1 ∧ y'.2.2.party = j ∧ j' = y.2.2.party
  · rw [if_pos q] at c; rw [if_pos ⟨q.2.1, q.1, q.2.2.1.symm, q.2.2.2.2.symm, q.2.2.2.1.symm⟩]; exact ⟨c.1.symm, c.2.1.symm, c.2.2.symm⟩
  · rw [if_neg q] at c; rw [if_neg fun r => q ⟨r.2.1, r.1, r.2.2.1.symm, r.2.2.2.2.symm, r.2.2.2.1.symm⟩]
    exact ⟨fun e p p' => c.1 e p' p, fun p => (c.2.1 p.symm).imp Ne.symm Ne.symm, fun n p => c.2.2 n.symm ⟨p.1.symm, p.2.symm⟩⟩
def Fits (y : First G) : Prop := y.2.1.1 = y.2.2.task ∧ y.2.2.task.Ok ∧ y.2.2.sid.length = 64 ∧ In y.2.2.task y.2.2.party
def Pairs (s : HiddenStore G) (L : List (First G)) : Prop := (∀ y ∈ L, Fits y) ∧ ∀ y ∈ L, ∀ y' ∈ L, (y.1 = y'.1 → y = y') ∧
  ∀ j ∈ others y.2.2, ∀ j' ∈ others y'.2.2, (y'.1, j') ≠ (y.1, j) → Cond s y j y' j'
variable {L : List (First G)} {y y' : First G} {j' a' b' : Party G}
theorem Dir.in (f : Fits y) (m : j ∈ others y.2.2) (d : Dir y.2.2 j a b) : In y.2.2.task a ∧ In y.2.2.task b := by
  have := ((mem_others f.2.1).1 m).2
  rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨f.2.2.2, this⟩, ⟨this, f.2.2.2⟩]
theorem Pairs.run (P : Pairs s L) (hy : y ∈ L) (hy' : y' ∈ L) (m : j ∈ others y.2.2) (m' : j' ∈ others y'.2.2) {c}
    (e : runOf s y.2.2 j = some (.inl c)) (e' : runOf s y'.2.2 j' = some (.inl c)) : (y' = y ∧ j' = j) ∨
    Placed y.2.2 j ∧ Placed y'.2.2 j' ∧ y'.2.1 = y.2.1 ∧ y'.2.2.party = j ∧ j' = y.2.2.party := by
  by_cases q : (y'.1, j') = (y.1, j)
  · exact .inl ⟨((P.2 y hy y' hy').1 (Prod.mk.inj q).1.symm).symm, (Prod.mk.inj q).2⟩
  · have := (P.2 y hy y' hy').2 j m j' m' q
    unfold Cond at this; split_ifs at this with w
    exacts [.inr w, (this.1 c e e').elim]
theorem Pairs.pt_inj (hG : G.Ok) (P : Pairs s L) (hy : y ∈ L) (hy' : y' ∈ L) (m : j ∈ others y.2.2) (m' : j' ∈ others y'.2.2)
    (d : Dir y.2.2 j a b) (d' : Dir y'.2.2 j' a' b') (pl : Placed y.2.2 j ∨ Placed y'.2.2 j')
    (e : pt s y.2.2 j a b u h = some x) (e' : pt s y'.2.2 j' a' b' u' h' = some x) :
    (y.2.1, a, b, u, h) = (y'.2.1, a', b', u', h') ∧ Placed y.2.2 j ∧ Placed y'.2.2 j' := by
  have f := P.1 y hy; have f' := P.1 y' hy'
  obtain ⟨rfl, rfl, q⟩ := pt_eq f.2.2.1 e e'
  have same : y'.2.1 = y.2.1 ∧ Placed y.2.2 j ∧ Placed y'.2.2 j' := by
    rcases q with ⟨c, p, p', r, -⟩ | ⟨c, p, p', -⟩
    · by_cases q : (y'.1, j') = (y.1, j)
      · obtain rfl := (P.2 y hy y' hy').1 (Prod.mk.inj q).1.symm; obtain rfl := (Prod.mk.inj q).2
        exact ⟨rfl, pl.elim id id, pl.elim id id⟩
      · have := (P.2 y hy y' hy').2 j m j' m' q
        unfold Cond at this; split_ifs at this with w
        exacts [⟨w.2.2.1, w.1, w.2.1⟩, ((this.2.1 pl).elim (· (p.trans p'.symm)) (· r)).elim]
    · rcases P.run hy hy' m m' p p' with ⟨rfl, rfl⟩ | w
      exacts [⟨rfl, pl.elim id id, pl.elim id id⟩, ⟨w.2.2.1, w.1, w.2.1⟩]
  have tt : y'.2.2.task = y.2.2.task := by rw [← f.1, ← f'.1, same.1]
  obtain ⟨i1, i2⟩ := d.in f m; obtain ⟨i3, i4⟩ := d'.in f' m'; rw [tt] at i3 i4
  have ab : a = a' ∧ b = b' := by
    rcases q with ⟨c, -, -, -, pa, pb⟩ | ⟨c, -, -, sp⟩
    · rw [tt] at pa pb; exact ⟨part_inj hG f.2.1 i1 i3 pa, part_inj hG f.2.1 i2 i4 pb⟩
    · exact spot_inj hG f.2.1 tt i1 i2 i3 i4 sp
  exact ⟨by rw [same.1, ab.1, ab.2], same.2⟩
theorem Pairs.ent_inj (P : Pairs s L) (hy : y ∈ L) (hy' : y' ∈ L) (m : j ∈ others y.2.2) (m' : j' ∈ others y'.2.2)
    (d : Dir y.2.2 j a b) (d' : Dir y'.2.2 j' a b) (pl : Placed y.2.2 j) (pl' : Placed y'.2.2 j') (I : y'.2.1 = y.2.1) :
    pt s y.2.2 j a b u h = pt s y'.2.2 j' a b u h := by
  have f := P.1 y hy; have f' := P.1 y' hy'
  have n := ((mem_others f.2.1).1 m).1; have n' := ((mem_others f'.2.1).1 m').1
  by_cases q : (y'.1, j') = (y.1, j)
  · obtain rfl := (P.2 y hy y' hy').1 (Prod.mk.inj q).1.symm; obtain rfl := (Prod.mk.inj q).2; rfl
  have := (P.2 y hy y' hy').2 j m j' m' q
  have tt : y'.2.2.task = y.2.2.task := by rw [← f.1, ← f'.1, I]
  unfold Cond at this; split_ifs at this with w
  · simp only [pt, ptOf, this.1, this.2.1, this.2.2, Link.streamId, tt]
  have two : y'.2.2.party = y.2.2.party ∧ j' = j := by
    rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨h1.symm, h2.symm⟩, (w ⟨pl, pl', I, h2.symm, h1.symm⟩).elim, (w ⟨pl, pl', I, h1.symm, h2.symm⟩).elim, ⟨h2.symm, h1.symm⟩]
  exact (this.2.2 (fun e => q (Prod.ext e two.2)) ⟨I, two.1⟩).elim
end MoulinMajority.Linking.Place
