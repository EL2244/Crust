import Rime.Estimates.Repair.Proof.MoveLidBase
import Rime.Estimates.Repair.Proof.MoveLidBytes
import Rime.Estimates.Repair.Proof.MovePlan
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Common
variable {G : Setting}
abbrev Made := ℕ × Dig × ℕ × Bytes × Dig
abbrev Tb (G : Setting) := Tab (Spot.Ans (G := G))
abbrev macAt (k : ℕ) (gid : Dig) (j : ℕ) (x : Bytes) : Spot G := .fresh k (.mac gid j x)
abbrev boxAt (k : ℕ) (v : Dig) : Spot G := .fresh k (.box v)
def boxy : Spot G → Bool | .fresh _ (.mac ..) | .fresh _ (.box _) | .lid .. => true | _ => false
def Foreign (G : Setting) (far : List Dig) (gid : Dig) (j : ℕ) : Prop := gid ∈ far ∨ ∀ q : Party G, Honest q → number q ≠ j
section
variable (sd : ℕ → PieceSet G → Key) (lids : List (Lid G))
def secret (q : Party G) (n : ℕ) : Bytes := Rime.flat ((held q).map (sd n))
def entry (o : Lid G) : Made := (o.k, o.gid, number o.q, secret sd o.q o.n, o.b.2)
def first (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) : ℕ := (lids.find? fun o => o.k = k ∧ o.gid = gid ∧ o.q = q).elim n (·.n)
def gap (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) : List Key := (held q).map fun C => xor (sd n C) (sd (first lids k gid q n) C)
end
structure Boxes (sd : ℕ → PieceSet G → Key) (far : List Dig) (lids : List (Lid G)) (made m : List Made) (U U' : Tb G) : Prop where
  off : ∀ z, boxy z = false → U z = U' z
  split : ∀ z, z ∈ made ↔ z ∈ m ∨ ∃ o ∈ lids, z = entry sd o
  abroad : ∀ z ∈ m, Foreign G far z.2.1 z.2.2.1
  apart : ∀ z ∈ made, ∀ z' ∈ made, z.1 = z'.1 → z.2.2.2.2 = z'.2.2.2.2 → z = z'
  macL : ∀ k gid j x (v : Dig), U (macAt k gid j x) = some v ↔ (k, gid, j, x, v) ∈ made
  macR : ∀ k gid j x (v : Dig), U' (macAt k gid j x) = some v ↔ (k, gid, j, x, v) ∈ m
  boxL : ∀ k v, (∀ z ∈ made, z.1 = k → z.2.2.2.2 ≠ v) → U (boxAt k v) = none
  boxR : ∀ k v, (∀ z ∈ m, z.1 = k → z.2.2.2.2 ≠ v) → U' (boxAt k v) = none
  both : ∀ z ∈ m, ∃ y : B (32 * G.width), U (boxAt z.1 z.2.2.2.2) = some y ∧ U' (boxAt z.1 z.2.2.2.2) = some y
  lidL : ∀ o ∈ lids, ∃ y : B (32 * G.width), U (boxAt o.k o.b.2) = some y ∧ o.b.1 = xorBytes (secret sd o.q o.n) y.bytes ∧
    o.b.1 ≠ secret sd o.q o.n
  lidR : ∀ o ∈ lids, ∃ w : Dig × B (32 * G.width), U' (.lid o.k o.gid o.q (gap sd lids o.k o.gid o.q o.n)) = some w ∧
    o.b = (w.2.bytes.take (32 * secretLength o.q), w.1)
  lidN : ∀ k gid q d w, U' (.lid k gid q d) = some w → ∃ o ∈ lids, o.k = k ∧ o.gid = gid ∧ o.q = q ∧ d = gap sd lids k gid q o.n
variable {sd sd' : ℕ → PieceSet G → Key} {far far' : List Dig} {lids : List (Lid G)} {made made' m m' : List Made} {U U' X X' : Tb G}
  {k j n n' : ℕ} {gid v : Dig} {q : Party G} {x : Bytes}
theorem boxes_nil : Boxes sd far [] [] [] (fun _ => none) fun _ => none := by constructor <;> simp
theorem secret_length : (secret sd q n).length = 32 * secretLength q := by simp [secret, flat_length, secretLength]
theorem secret_eq : secret sd q n = secret sd q n' ↔ ∀ C ∈ held q, sd n C = sd n' C :=
  ⟨fun h => List.map_inj_left.1 (flat_inj h), fun h => congrArg Rime.flat (List.map_inj_left.2 h)⟩
theorem first_old {o : Lid G} (h : o ∈ lids) (l : List (Lid G)) (n n' : ℕ) :
    first (lids ++ l) o.k o.gid o.q n = first lids o.k o.gid o.q n' := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨o, h, show decide (o.k = o.k ∧ o.gid = o.gid ∧ o.q = o.q) by simp⟩ :
    (lids.find? fun a => a.k = o.k ∧ a.gid = o.gid ∧ a.q = o.q).isSome)
  simp only [first, List.find?_append, e, Option.some_or, Option.elim_some]
theorem first_same {o : Lid G} (h : o ∈ lids) (n n' : ℕ) : first lids o.k o.gid o.q n = first lids o.k o.gid o.q n' := by
  simpa using first_old h [] n n'
theorem first_new (b : Box) : first (lids ++ [⟨k, gid, q, n, b⟩]) k gid q n = first lids k gid q n := by
  simp only [first, List.find?_append]
  rcases lids.find? _ with _ | f <;> simp
theorem gap_old {o : Lid G} (h : o ∈ lids) (l : List (Lid G)) (n : ℕ) : gap sd (lids ++ l) o.k o.gid o.q n = gap sd lids o.k o.gid o.q n := by
  simp only [gap, first_old h l n n]
theorem gap_new (b : Box) : gap sd (lids ++ [⟨k, gid, q, n, b⟩]) k gid q n = gap sd lids k gid q n := by simp only [gap, first_new]
theorem gap_eq {o : Lid G} (h : o ∈ lids) : gap sd lids o.k o.gid o.q n = gap sd lids o.k o.gid o.q o.n ↔
    secret sd o.q n = secret sd o.q o.n := by
  simp only [secret_eq, gap, first_same h n o.n, List.map_inj_left]
  exact forall₂_congr fun C _ => (xor_invol _).injective.eq_iff
theorem gap_congr (e : ∀ o ∈ lids, sd' o.n = sd o.n) {o : Lid G} (h : o ∈ lids) :
    gap sd' lids k gid q o.n = gap sd lids k gid q o.n := by
  have : sd' (first lids k gid q o.n) = sd (first lids k gid q o.n) := by
    unfold first; rcases f : lids.find? _ with _ | a
    exacts [e o h, e a (List.mem_of_find?_eq_some f)]
  simp only [gap, e o h, this]
theorem Boxes.sub (b : Boxes sd far lids made m U U') {z} (h : z ∈ m) : z ∈ made := (b.split z).2 (.inl h)
theorem Boxes.lid (b : Boxes sd far lids made m U U') {o} (h : o ∈ lids) : entry sd o ∈ made := (b.split _).2 (.inr ⟨o, h, rfl⟩)
theorem Boxes.congr (b : Boxes sd far lids made m U U') (c : Calm boxy U U' X X') (e : ∀ o ∈ lids, sd' o.n = sd o.n)
    (f : ∀ a ∈ far, a ∈ far') (l : ∀ z, z ∈ made' ↔ z ∈ made) (r : ∀ z, z ∈ m' ↔ z ∈ m) : Boxes sd' far' lids made' m' X X' := by
  have s (o) (h : o ∈ lids) : secret sd' o.q o.n = secret sd o.q o.n := by simp only [secret, e o h]
  have L (z) (h : boxy z) := (c.2 z h).1
  have R (z) (h : boxy z) := (c.2 z h).2
  refine ⟨c.1, fun z => ?_, fun z h => (b.abroad z ((r z).1 h)).imp_left (f _),
    fun z h z' h' => b.apart z ((l z).1 h) z' ((l z').1 h'), fun _ _ _ _ _ => by rw [L _ rfl, l, b.macL],
    fun _ _ _ _ _ => by rw [R _ rfl, r, b.macR], fun k v h => (L _ rfl).trans (b.boxL k v fun z a => h z ((l z).2 a)),
    fun k v h => (R _ rfl).trans (b.boxR k v fun z a => h z ((r z).2 a)), fun z h => ?_, fun o h => ?_, fun o h => ?_,
    fun k gid q d w h => ?_⟩
  · rw [l, r, b.split]
    exact or_congr_right (exists_congr fun o => and_congr_right fun h => by simp only [entry, s o h])
  · rw [L _ rfl, R _ rfl]; exact b.both z ((r z).1 h)
  · rw [L _ rfl, s o h]; exact b.lidL o h
  · rw [R _ rfl, gap_congr e h]; exact b.lidR o h
  · obtain ⟨o, a, h₁, h₂, h₃, h₄⟩ := b.lidN k gid q d w ((R _ rfl).symm.trans h)
    exact ⟨o, a, h₁, h₂, h₃, h₄.trans (gap_congr e a).symm⟩
theorem Boxes.calm (b : Boxes sd far lids made m U U') : Calm boxy U U' U U' := ⟨b.off, fun _ _ => ⟨rfl, rfl⟩⟩

theorem mac_mac (U : Tb G) (v : Dig) (k' gid' j' x') : update U (macAt k gid j x) (some v) (macAt k' gid' j' x') =
    if (k', gid', j', x') = (k, gid, j, x) then some v else U (macAt k' gid' j' x') := by
  split_ifs with h
  · cases h; exact update_self ..
  · exact update_of_ne (by simpa using h) ..
theorem box_box (U : Tb G) (y) {k' v'} (h : k' = k → v' ≠ v) : update U (boxAt k v) y (boxAt k' v') = U (boxAt k' v') :=
  update_of_ne (by simpa using h) ..
def grown (U : Tb G) (k : ℕ) (gid : Dig) (j : ℕ) (x : Bytes) (v : Dig) (y : B (32 * G.width)) : Tb G :=
  update (update U (macAt k gid j x) (some v)) (boxAt k v) (some y)
variable {y : B (32 * G.width)}
theorem grown_off {z} (h : boxy z = false) : grown U k gid j x v y z = U z :=
  (update_of_ne (by rintro rfl; cases h) ..).trans (update_of_ne (by rintro rfl; cases h) ..)
theorem grown_lid (k' gid' q d) : grown U k gid j x v y (.lid k' gid' q d) = U (.lid k' gid' q d) :=
  (update_of_ne (by simp) ..).trans (update_of_ne (by simp) ..)
theorem grown_new : grown U k gid j x v y (boxAt k v) = some y := update_self ..
theorem grown_box {k' v'} (h : k' = k → v' ≠ v) : grown U k gid j x v y (boxAt k' v') = U (boxAt k' v') :=
  (box_box _ _ h).trans (update_of_ne (by simp) ..)
theorem grown_mac {l : List Made} (h : ∀ k gid j x (v : Dig), U (macAt k gid j x) = some v ↔ (k, gid, j, x, v) ∈ l)
    (new : U (macAt k gid j x) = none) (k' gid' j' x') (v' : Dig) :
    grown U k gid j x v y (macAt k' gid' j' x') = some v' ↔ (k', gid', j', x', v') ∈ (k, gid, j, x, v) :: l := by
  rw [grown, update_of_ne (by simp), mac_mac, List.mem_cons, ← h]
  split_ifs with e
  · cases e; simp [new, eq_comm]
  · simp only [Prod.mk.injEq] at e ⊢; tauto
theorem grown_none {l : List Made} (h : ∀ k v, (∀ z ∈ l, z.1 = k → z.2.2.2.2 ≠ v) → U (boxAt k v) = none) (k' v')
    (e : ∀ z ∈ (k, gid, j, x, v) :: l, z.1 = k' → z.2.2.2.2 ≠ v') : grown U k gid j x v y (boxAt k' v') = none :=
  (grown_box fun a => (e _ List.mem_cons_self a.symm).symm).trans (h _ _ fun z a => e z (by simp [a]))
theorem apart_cons (a : ∀ z ∈ made, ∀ z' ∈ made, z.1 = z'.1 → z.2.2.2.2 = z'.2.2.2.2 → z = z')
    (free : ∀ z ∈ made, z.1 = k → z.2.2.2.2 ≠ v) : ∀ z ∈ (k, gid, j, x, v) :: made, ∀ z' ∈ (k, gid, j, x, v) :: made,
    z.1 = z'.1 → z.2.2.2.2 = z'.2.2.2.2 → z = z' := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨fun _ _ => trivial, fun z h e e' => (free z h e.symm e'.symm).elim⟩, fun z h => ⟨fun e e' => (free z h e e').elim, a z h⟩⟩
theorem Boxes.none_right (b : Boxes sd far lids made m U U') (new : U (macAt k gid j x) = none) : U' (macAt k gid j x) = none := by
  rcases e : U' (macAt k gid j x) with _ | v
  · rfl
  · cases new.symm.trans ((b.macL ..).2 (b.sub ((b.macR ..).1 e)))
theorem Boxes.shut_new (b : Boxes sd far lids made m U U') (f : Foreign G far gid j) (new : U (macAt k gid j x) = none)
    (free : ∀ z ∈ made, z.1 = k → z.2.2.2.2 ≠ v) : Boxes sd far lids ((k, gid, j, x, v) :: made) ((k, gid, j, x, v) :: m)
      (grown U k gid j x v y) (grown U' k gid j x v y) := by
  refine ⟨fun z h => by rw [grown_off h, grown_off h, b.off z h], fun z => by simp only [List.mem_cons, b.split, or_assoc],
    List.forall_mem_cons.2 ⟨f, b.abroad⟩, apart_cons b.apart free, grown_mac b.macL new, grown_mac b.macR (b.none_right new),
    grown_none b.boxL, grown_none b.boxR, List.forall_mem_cons.2 ⟨⟨y, grown_new, grown_new⟩, fun z h => ?_⟩, fun o h => ?_,
    fun o h => by rw [grown_lid]; exact b.lidR o h, fun _ _ _ _ w h => b.lidN _ _ _ _ w (by rwa [grown_lid] at h)⟩
  · rw [grown_box (free z (b.sub h)), grown_box (free z (b.sub h))]; exact b.both z h
  · rw [grown_box (k' := o.k) (v' := o.b.2) (free _ (b.lid h))]; exact b.lidL o h
theorem Boxes.none_lid (b : Boxes sd far lids made m U U') (new : U (macAt k gid (number q) (secret sd q n)) = none) :
    U' (.lid k gid q (gap sd lids k gid q n)) = none := by
  rcases e : U' (.lid k gid q (gap sd lids k gid q n)) with _ | w
  · rfl
  obtain ⟨o, h, rfl, rfl, rfl, d⟩ := b.lidN _ _ _ _ w e
  rw [(gap_eq h).1 d] at new
  cases new.symm.trans ((b.macL ..).2 (b.lid h))
theorem Boxes.take_new (b : Boxes sd far lids made m U U') (new : U (macAt k gid (number q) (secret sd q n)) = none)
    (free : ∀ z ∈ made, z.1 = k → z.2.2.2.2 ≠ v) (some_bit : xorBytes (secret sd q n) y.bytes ≠ secret sd q n)
    {y' : B (32 * G.width)} (e : y'.bytes.take (32 * secretLength q) = xorBytes (secret sd q n) y.bytes) :
    Boxes sd far (lids ++ [⟨k, gid, q, n, xorBytes (secret sd q n) y.bytes, v⟩]) ((k, gid, number q, secret sd q n, v) :: made) m
      (grown U k gid (number q) (secret sd q n) v y) (update U' (.lid k gid q (gap sd lids k gid q n)) (some (v, y'))) := by
  have R (z : Spot G) (h : ∀ d, z ≠ .lid k gid q d) : update U' (.lid k gid q (gap sd lids k gid q n)) (some (v, y')) z = U' z :=
    update_of_ne (h _) ..
  refine ⟨fun z h => by rw [grown_off h, R z (by rintro _ rfl; cases h), b.off z h], fun z => ?_, b.abroad, apart_cons b.apart free,
    grown_mac b.macL new, fun _ _ _ _ _ => by rw [R _ (by simp), b.macR], grown_none b.boxL,
    fun _ _ h => (R _ (by simp)).trans (b.boxR _ _ h), fun z h => ?_, fun o h => ?_, fun o h => ?_, fun k' gid' q' d w h => ?_⟩
  · simp only [List.mem_cons, b.split, List.mem_append, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left, entry]
    exact or_comm.trans or_assoc
  · rw [grown_box (free z (b.sub h)), R _ (by simp)]; exact b.both z h
  · rcases List.mem_append.1 h with h | h
    · rw [grown_box (k' := o.k) (v' := o.b.2) (free _ (b.lid h))]; exact b.lidL o h
    · cases List.mem_singleton.1 h; exact ⟨y, grown_new, rfl, some_bit⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨w, a, c⟩ := b.lidR o h
      refine ⟨w, (update_of_ne (fun d => ?_) ..).trans (by rwa [gap_old h]), c⟩
      rw [gap_old h] at d
      have := b.none_lid new
      cases (d ▸ this : U' (.lid o.k o.gid o.q (gap sd lids o.k o.gid o.q o.n)) = none).symm.trans a
    · cases List.mem_singleton.1 h; exact ⟨(v, y'), by rw [gap_new]; exact update_self .., by rw [e]⟩
  · by_cases c : Spot.lid k' gid' q' d = .lid k gid q (gap sd lids k gid q n)
    · cases c; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, (gap_new _).symm⟩
    · obtain ⟨o, a, rfl, rfl, rfl, rfl⟩ := b.lidN _ _ _ _ w ((update_of_ne c ..).symm.trans h)
      exact ⟨o, List.mem_append_left _ a, rfl, rfl, rfl, (gap_old a ..).symm⟩
theorem Boxes.take_old (b : Boxes sd far lids made m U U') {o} (h : o ∈ lids) (e : secret sd o.q n = secret sd o.q o.n) :
    Boxes sd far (lids ++ [⟨o.k, o.gid, o.q, n, o.b⟩]) (entry sd o :: made) m U U' := by
  have l (z) : z ∈ entry sd o :: made ↔ z ∈ made := by simpa using fun a => a ▸ b.lid h
  have c := b.congr b.calm (fun _ _ => rfl) (fun _ a => a) l fun _ => Iff.rfl
  refine { c with split := fun z => ?_, lidL := fun a ha => ?_, lidR := fun a ha => ?_, lidN := fun k gid q d w a => ?_ }
  · simp only [List.mem_cons, b.split, List.mem_append, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left, entry, e]
    exact or_comm.trans or_assoc
  · rcases List.mem_append.1 ha with ha | ha
    · exact b.lidL a ha
    · cases List.mem_singleton.1 ha; simpa only [e] using b.lidL o h
  · rcases List.mem_append.1 ha with ha | ha
    · rw [gap_old ha]; exact b.lidR a ha
    · cases List.mem_singleton.1 ha; rw [gap_new, (gap_eq h).2 e]; exact b.lidR o h
  · obtain ⟨c, ha, rfl, rfl, rfl, rfl⟩ := b.lidN _ _ _ _ w a
    exact ⟨c, List.mem_append_left _ ha, rfl, rfl, rfl, (gap_old ha ..).symm⟩
end Rime.Estimates.Repair.Moves.Lidded
