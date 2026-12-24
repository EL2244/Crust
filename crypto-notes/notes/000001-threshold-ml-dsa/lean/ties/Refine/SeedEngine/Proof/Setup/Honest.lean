import Refine.SeedEngine.Proof.Setup.Family
/-! # The set-up: an honest run -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {κ : Kem} {t : Ground} {d s : ℕ → Bytes} {sid : Bytes} {c e : ℕ → ℕ → Bytes} {w : ℕ → ℕ → Bytes × Bytes} {j : ℕ} {h : Holder} {z : Bool}

theorem mapM_range {α β : Type} (f : α → Except Abort β) (a : ℕ → α) (b : ℕ → β) (n : ℕ) (H : ∀ j < n, f (a j) = .ok (b j)) :
    ((List.range n).map a).mapM f = .ok ((List.range n).map b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.mapM_append, ih fun j hj => H j (by omega)]
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, H n (by omega), List.map_append]
    rfl
theorem ok_bind {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
/-- One round, from the replies and the steps of all holders. -/
theorem round_ok {β : Type} (f : Holder → Bytes → Except Abort β) (r : ℕ) (a : ℕ → Holder) (m rep : ℕ → Bytes) (b : ℕ → β)
    (R : relay t r ((List.range t.n.val).map m) = .ok ((List.range t.n.val).map rep)) (H : ∀ j < t.n.val, f (a j) (rep j) = .ok (b j)) :
    (relay t r (((List.range t.n.val).map fun j => (a j, m j)).map (·.2)) >>= fun replies =>
      (((List.range t.n.val).map fun j => (a j, m j)).zip replies).mapM fun x => f x.1.1 x.2) = .ok ((List.range t.n.val).map b) := by
  rw [List.map_map]
  erw [R]
  show List.mapM _ (List.zip _ _) = _
  rw [List.zip_map']
  exact mapM_range _ _ _ _ H
theorem getElem!_range {α : Type} [Inhabited α] (a : ℕ → α) {n j : ℕ} (hj : j < n) : ((List.range n).map a)[j]! = a j := by
  rw [getElem!_pos _ _ (by simpa)]; simp
theorem relay_salts (V : t.Good) : relay t 1 ((List.range t.n.val).map fun j => saltOf (s j)) =
    .ok ((List.range t.n.val).map fun _ => (List.range t.n.val).flatMap fun j => saltOf (s j)) := by
  rw [relay, if_neg (by simp [show t.Serves from V.2]), if_pos rfl, if_pos (by simp [saltOf])]
  simp [List.flatMap_def]
theorem relay_parts (V : t.Good) {r : ℕ} (h2 : 2 ≤ r) (h4 : r ≤ 4) (f : ℕ → ℕ → Bytes)
    (L : ∀ j < t.n.val, ∀ v ∈ others t.n.val j, (f j v).length = size t r j v) :
    relay t r ((List.range t.n.val).map fun j => (others t.n.val j).flatMap (f j)) =
      .ok ((List.range t.n.val).map fun v => (others t.n.val v).flatMap fun j => f j v) := by
  rw [relay, if_neg (by simp [show t.Serves from V.2]; omega), if_neg (by omega), if_pos fun j hj => by rw [getElem!_range _ hj, flatMap_length (L j hj)]]
  congr 1
  refine List.map_congr_left fun v hv => List.flatMap_congr fun j hj => ?_
  obtain ⟨hj, ne⟩ := mem_others.1 hj
  rw [getElem!_range _ hj, part_flatMap (L j hj) (List.mem_range.1 hv) ne.symm]

/-! ## The values of the run -/
variable (z sid c e) in
/-- The pair key and the mark of a < b after a round of ciphertexts, in a sealed run if z is set. -/
def madePair (a b : ℕ) : Bytes × Bytes :=
  let o := if z then some (sentOf (c a b) ++ sentOf (c b a)) else none
  (pairOf sid a b o (e a b) (e b a), o.elim [] (digest "seed-engine/ciphertexts"))
/-- The pair key and mark of j and l, where w a b is that of a < b. The key of a set, the digest of the common keys and the MAC follow. -/
def truePair (_sid : Bytes) (w : ℕ → ℕ → Bytes × Bytes) (j l : ℕ) : Bytes × Bytes := w (min j l) (max j l)
variable (t sid w) in
def trueTape (j l : ℕ) (label : String) (x : Bytes) : Tape := pairTape (truePair sid w j l).1 sid j l label ((truePair sid w j l).2 ++ x)
variable (t sid w) in
def trueKey (u : Entry) : Bytes := read (trueTape sid w (maker t.n.val u.set) (next t.n.val u.set)
  (if u.cover then "seed-engine/cover-key" else "seed-engine/setup-key") (le 4 u.set)) 0 32
variable (t sid w) in
def trueBoth (j l : ℕ) : Bytes :=
  digest "seed-engine/setup-both" (((heldBy t j).filter fun u => !u.set.testBit l).flatMap fun u =>
    digest (if u.cover then "seed-engine/cover-seed" else "seed-engine/setup-seed") (trueKey t sid w u ++ sid ++ le 4 u.set))
variable (t sid w) in
def trueMac (a b : ℕ) : Bytes := read (trueTape sid w a b "seed-engine/setup-echo" (le 1 a ++ le 1 b ++ trueBoth t sid w a b)) 0 32
variable (t sid w) in
def trueSend (j v : ℕ) : Bytes :=
  padded (trueTape sid w j v "seed-engine/setup-send" (le 1 j ++ le 1 v)) ((sends t j v).flatMap (trueKey t sid w))

theorem truePair_comm {l : ℕ} (_ne : j ≠ l) : truePair sid w j l = truePair sid w l j := by
  rw [truePair, truePair, min_comm, max_comm]
theorem trueTape_comm {l : ℕ} (ne : j ≠ l) (label x) : trueTape sid w j l label x = trueTape sid w l j label x := by
  rw [trueTape, trueTape, truePair_comm ne, pairTape, pairTape, min_comm, max_comm]
theorem trueBoth_comm (j l : ℕ) : trueBoth t sid w j l = trueBoth t sid w l j := by
  simp only [trueBoth, heldBy, List.filter_filter, Bool.and_comm]
theorem trueKey_length (u : Entry) : (trueKey t sid w u).length = 32 := by simp [trueKey]
theorem trueSend_length (j v : ℕ) : (trueSend t sid w j v).length = 32 * (sends t j v).length := by
  rw [trueSend, padded_length, flatMap_const_length _ 32 _ fun u _ => trueKey_length u]

/-- The keys that a holder has once its pair keys stand. -/
structure Paired (t : Ground) (sid : Bytes) (w : ℕ → ℕ → Bytes × Bytes) (j : ℕ) (k : Stock) : Prop where
  terms : k.terms = t
  me : k.me = j
  named : k.sid = sid
  pair : ∀ l ∈ others t.n.val j, (k.pair l, k.mark l) = truePair sid w j l
theorem Paired.tape {k : Stock} (H : Paired t sid w j k) {l : ℕ} (hl : l ∈ others t.n.val j) (label x) :
    k.tape l label x = trueTape sid w j l label x := by
  rw [Stock.tape, H.named, H.me, trueTape, ← H.pair l hl]

/-! ## The steps -/
theorem named_salts (hj : j < t.n.val) {kems : List Bytes}
    (S : sid = (if h.sealing.isSome then sealedName else id) (nameOf t kems ((List.range t.n.val).flatMap fun l => saltOf (s l))))
    (terms : h.terms = t) (me : h.me = j) (hk : h.kems = kems) (salt : h.salt = saltOf (s j)) (free : ∀ x ∈ h.sealing, (sid, j) ∉ x.names) :
    h.named ((List.range t.n.val).flatMap fun l => saltOf (s l)) = .ok { h with sid := sid } := by
  have L : ∀ l ∈ List.range t.n.val, (saltOf (s l)).length = 64 := fun _ _ => by simp [saltOf]
  rw [Holder.named, Stock.n, terms, hk, ← S, if_neg (by rw [flatMap_const_length _ 64 _ L]; simp),
    if_neg (by rw [me, salt, flatMap_piece _ 64 _ L j (by simpa)]; simp), if_neg fun ⟨x, hx, bad⟩ => free x hx (me ▸ bad)]
theorem step_salts (hj : j < t.n.val) (S : sid = (if h.sealing.isSome then sealedName else id)
      (nameOf t ((List.range t.n.val).map fun l => κ.key (d l)) ((List.range t.n.val).flatMap fun l => saltOf (s l))))
    (E : ∀ l ∈ others t.n.val j, κ.encaps (κ.key (d l)) (coinsOf (d j) (s j) sid j l) = some (c j l, e j l))
    (terms : h.terms = t) (me : h.me = j) (round : h.round = 1) (kems : h.kems = (List.range t.n.val).map fun l => κ.key (d l))
    (own : h.own = d j) (fresh : h.fresh = s j) (salt : h.salt = saltOf (s j)) (free : ∀ x ∈ h.sealing, (sid, j) ∉ x.names) :
    ∃ h', h.step κ ((List.range t.n.val).flatMap fun l => saltOf (s l)) = .ok (h', (others t.n.val j).flatMap (c j)) ∧
      h'.terms = t ∧ h'.me = j ∧ h'.round = 2 ∧ h'.sid = sid ∧ h'.own = d j ∧ (∀ l ∈ others t.n.val j, h'.held l = e j l) ∧
      h'.sealing.isSome = h.sealing.isSome ∧ h'.mark = h.mark ∧ ∀ x ∈ h'.sealing, ∀ l ∈ others t.n.val j, x.kept l = sentOf (c j l) := by
  have out : ∀ l ∈ others t.n.val j, κ.encaps ((List.range t.n.val).map fun l => κ.key (d l))[l]! (coinsOf (d j) (s j) sid j l) =
      some (c j l, e j l) := fun l hl => by rw [getElem!_range _ (mem_others.1 hl).1, E l hl]
  rw [Holder.step, if_neg (by omega), if_pos round, Holder.encapsulate, named_salts hj S terms me kems salt free]
  simp only [Except.bind, Stock.n, terms, me, kems, own, fresh, salt, round, Holder.keeps]
  rw [if_neg]
  · refine ⟨_, congrArg Except.ok (Prod.ext rfl (List.flatMap_congr fun l hl => by rw [out l hl]; rfl)), rfl, rfl, rfl, rfl, rfl,
      fun l hl => ?_, Option.isSome_map, rfl, fun x hx l hl => ?_⟩
    · show (if _ then _ else _) = _
      rw [if_neg (mem_others.1 hl).2, out l hl]; rfl
    · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      show (if _ then _ else _) = _
      rw [if_neg (mem_others.1 hl).2, out l hl]; rfl
  · rintro ⟨l, hl, bad⟩
    rw [out l hl] at bad; cases bad

theorem step_ciphertexts (V : t.Good) (hj : j < t.n.val) (L : ∀ l ∈ others t.n.val j, (c l j).length = 1568)
    (D : ∀ l ∈ others t.n.val j, κ.decaps (d j) (c l j) = some (e l j))
    (terms : h.terms = t) (me : h.me = j) (round : h.round = 2) (hs : h.sid = sid) (own : h.own = d j)
    (held : ∀ l ∈ others t.n.val j, h.held l = e j l) (kind : h.sealing.isSome = z) (plain : z = false → ∀ l, h.mark l = [])
    (kept : ∀ x ∈ h.sealing, ∀ l ∈ others t.n.val j, x.kept l = sentOf (c j l)) :
    ∃ h', h.step κ ((others t.n.val j).flatMap fun l => c l j) = .ok (h', (others t.n.val j).flatMap (trueSend t sid (madePair sid c e z) j)) ∧
      h'.round = 3 ∧ Paired t sid (madePair sid c e z) j h'.toStock ∧ h'.sealing.isSome = z ∧
      ∀ u ∈ keyed t, j = maker t.n.val u.set ∨ j = next t.n.val u.set → h'.key u = trueKey t sid (madePair sid c e z) u := by
  have theirs : ∀ l ∈ others t.n.val j, part j (fun _ => 1568) ((others t.n.val j).flatMap fun l => c l j) l = c l j :=
    fun l hl => part_flatMap L (mem_others.1 hl).1 (mem_others.1 hl).2
  have len : ((others t.n.val j).flatMap fun l => c l j).length = (t.n.val - 1) * 1568 := by
    rw [flatMap_length L, total_const, if_pos hj, mul_comm]
  generalize ((others t.n.val j).flatMap fun l => c l j) = b at theirs len ⊢
  let theirs' l := κ.decaps h.own (part h.me (fun _ => 1568) b l)
  let both l := h.sealing.map fun x => if h.me < l then x.kept l ++ sentOf (part h.me (fun _ => 1568) b l)
    else sentOf (part h.me (fun _ => 1568) b l) ++ x.kept l
  let pair l := if h.me < l then pairOf h.sid h.me l (both l) (h.held l) ((theirs' l).getD [])
    else if l < h.me then pairOf h.sid l h.me (both l) ((theirs' l).getD []) (h.held l) else h.pair l
  let mark l := if l = h.me then h.mark l else (both l).elim (h.mark l) (digest "seed-engine/ciphertexts")
  let k : Stock := { h.toStock with pair := pair, mark := mark }
  let key (u : Entry) := if h.me = maker h.n u.set ∨ h.me = next h.n u.set then k.derived u else h.key u
  have eq : h.make κ b = if b.length ≠ (h.n - 1) * 1568 ∨ ∃ l ∈ others h.n h.me, theirs' l = none then .error .Malformed
      else .ok ({ h with pair := pair, mark := mark, key := key, own := zeros 64, held := fun _ => zeros 32 }, (others h.n h.me).flatMap fun v =>
        padded (k.tape v "seed-engine/setup-send" (le 1 h.me ++ le 1 v)) ((sends h.terms h.me v).flatMap key)) := rfl
  rw [Holder.step, if_neg (by omega), if_neg (by omega), if_pos round, eq]
  have K : Paired t sid (madePair sid c e z) j k := ⟨terms, me, hs, fun l hl => by
    have ne := (mem_others.1 hl).2
    have eb : both l = if z then some (if j < l then sentOf (c j l) ++ sentOf (c l j) else sentOf (c l j) ++ sentOf (c j l)) else none := by
      simp only [both, me, theirs l hl, ← kind]
      cases hx : h.sealing with
      | none => rfl
      | some x => simp [kept x hx l hl]
    have em : z = true ∨ h.mark l = [] := by
      cases z
      exacts [.inr (plain rfl l), .inl rfl]
    simp only [k, pair, mark, eb, theirs', me, own, hs, theirs l hl, D l hl, held l hl, truePair, Option.getD_some, if_neg ne, madePair]
    split
    · rw [min_eq_left (by omega), max_eq_right (by omega)]
      rcases em with em | em <;> simp [em]
    · rw [if_pos (by omega), min_eq_right (by omega), max_eq_left (by omega)]
      rcases em with em | em <;> simp [em]⟩
  have key_eq : ∀ u ∈ keyed t, j = maker t.n.val u.set ∨ j = next t.n.val u.set → key u = trueKey t sid (madePair sid c e z) u := fun u hu hm => by
    obtain ⟨m1, m2, -, -, ne⟩ := makers_hold V hu
    simp only [key, Stock.n, terms, me]
    rw [if_pos hm, Stock.derived, trueKey, Stock.n, K.terms, K.me]
    rcases hm with hm | hm
    · rw [if_pos hm, K.tape (mem_others.2 ⟨m2, hm ▸ ne.symm⟩), hm]
    · rw [if_neg (hm ▸ ne.symm), K.tape (mem_others.2 ⟨m1, hm ▸ ne⟩), hm, trueTape_comm ne.symm]
  rw [if_neg]
  · refine ⟨_, congrArg Except.ok (Prod.ext rfl ?_), by show h.round + 1 = 3; omega, ⟨terms, me, hs, K.pair⟩, kind, key_eq⟩
    simp only [Stock.n, terms, me]
    refine List.flatMap_congr fun v hv => ?_
    rw [K.tape hv, trueSend, List.flatMap_congr fun u hu => key_eq u (mem_sends.1 hu).1 (.inl (mem_sends.1 hu).2.2.1.symm)]
  · simp only [Stock.n, terms, me, theirs', own]
    rintro (bad | ⟨l, hl, bad⟩)
    · exact bad len
    · rw [theirs l hl, D l hl] at bad; cases bad

theorem step_second (V : t.Good) (hj : j < t.n.val) {kems : List Bytes}
    (S : sid = nameOf t kems ((List.range t.n.val).flatMap fun l => saltOf (s l)))
    (terms : h.terms = t) (me : h.me = j) (round : h.round = 0) (hk : h.kems = kems) (salt : h.salt = saltOf (s j))
    (pair : ∀ l ∈ others t.n.val j, (h.pair l, h.mark l) = truePair sid w j l) (plain : h.sealing = none) :
    ∃ h', h.step κ ((List.range t.n.val).flatMap fun l => saltOf (s l)) = .ok (h', (others t.n.val j).flatMap (trueSend t sid w j)) ∧
      h'.round = 3 ∧ Paired t sid w j h'.toStock ∧
      ∀ u ∈ keyed t, j = maker t.n.val u.set ∨ j = next t.n.val u.set → h'.key u = trueKey t sid w u := by
  have named := named_salts (h := h) (sid := sid) hj (by rw [plain]; exact S) terms me hk salt (by simp [plain])
  generalize ((List.range t.n.val).flatMap fun l => saltOf (s l)) = b at named ⊢
  let k : Stock := { h.toStock with sid := sid }
  let key (u : Entry) := if h.me = maker h.n u.set ∨ h.me = next h.n u.set then k.derived u else h.key u
  have eq : h.second b = .ok ({ h with sid := k.sid, key := key, round := 2 }, (others h.n h.me).flatMap fun v =>
        padded (k.tape v "seed-engine/setup-send" (le 1 h.me ++ le 1 v)) ((sends h.terms h.me v).flatMap key)) := by
    rw [Holder.second, named]; rfl
  have K : Paired t sid w j k := ⟨terms, me, rfl, pair⟩
  have key_eq : ∀ u ∈ keyed t, j = maker t.n.val u.set ∨ j = next t.n.val u.set → key u = trueKey t sid w u := fun u hu hm => by
    obtain ⟨m1, m2, -, -, ne⟩ := makers_hold V hu
    simp only [key, Stock.n, terms, me]
    rw [if_pos hm, Stock.derived, trueKey, Stock.n, K.terms, K.me]
    rcases hm with hm | hm
    · rw [if_pos hm, K.tape (mem_others.2 ⟨m2, hm ▸ ne.symm⟩), hm]
    · rw [if_neg (hm ▸ ne.symm), K.tape (mem_others.2 ⟨m1, hm ▸ ne⟩), hm, trueTape_comm ne.symm]
  rw [Holder.step, if_pos round, eq]
  refine ⟨_, congrArg Except.ok (Prod.ext rfl ?_), rfl, ⟨terms, me, K.named, K.pair⟩, key_eq⟩
  simp only [Stock.n, terms, me]
  refine List.flatMap_congr fun v hv => ?_
  rw [K.tape hv, trueSend, List.flatMap_congr fun u hu => key_eq u (mem_sends.1 hu).1 (.inl (mem_sends.1 hu).2.2.1.symm)]

theorem step_keys (V : t.Good) (round : h.round = 3) (K : Paired t sid w j h.toStock)
    (made : ∀ u ∈ keyed t, j = maker t.n.val u.set ∨ j = next t.n.val u.set → h.key u = trueKey t sid w u) :
    ∃ h', h.step κ ((others t.n.val j).flatMap fun i => trueSend t sid w i j) = .ok (h', (others t.n.val j).flatMap (trueMac t sid w j)) ∧
      h'.round = 4 ∧ Paired t sid w j h'.toStock ∧ (∀ u ∈ heldBy t j, h'.key u = trueKey t sid w u) ∧
      (∀ l ∈ others t.n.val j, h'.held l = trueMac t sid w l j) ∧ h'.sealing.isSome = h.sealing.isSome ∧
      ∀ x ∈ h'.sealing, ∀ l ∈ others t.n.val j, x.kept l = trueBoth t sid w j l := by
  have terms : h.terms = t := K.terms
  have me : h.me = j := K.me
  have L : ∀ i ∈ others t.n.val j, (trueSend t sid w i j).length = 32 * (sends t i j).length := fun i _ => trueSend_length i j
  have whole := flatMap_length L
  have piece := fun i (hi : i ∈ others t.n.val j) => part_flatMap L (mem_others.1 hi).1 (mem_others.1 hi).2
  generalize ((others t.n.val j).flatMap fun i => trueSend t sid w i j) = b at whole piece ⊢
  let len i := 32 * (sends h.terms i h.me).length
  let plain i := padded (h.tape i "seed-engine/setup-send" (le 1 i ++ le 1 h.me)) (part h.me len b i)
  let key (u : Entry) := if u ∈ sends h.terms (maker h.n u.set) h.me then
    ((plain (maker h.n u.set)).drop (32 * (sends h.terms (maker h.n u.set) h.me).idxOf u)).take 32 else h.key u
  let k : Stock := { h.toStock with key := key }
  have eq : h.echo b = if b.length ≠ total h.n h.me len then .error .Malformed
      else .ok ({ h with key := key, held := fun l => if l = h.me then h.held l else k.mac l l h.me, sealing := h.keeps k.both },
        (others h.n h.me).flatMap fun l => k.mac l h.me l) := rfl
  rw [Holder.step, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos round, eq]
  have plain_eq : ∀ i ∈ others t.n.val j, plain i = (sends t i j).flatMap (trueKey t sid w) := fun i hi => by
    simp only [plain, len, terms, me]
    rw [K.tape hi, piece i hi, trueSend, trueTape_comm (mem_others.1 hi).2, padded_padded]
  have key_eq : ∀ u ∈ heldBy t j, key u = trueKey t sid w u := fun u hu => by
    obtain ⟨fam, free⟩ := mem_heldBy.1 hu
    simp only [key, Stock.n, terms, me]
    split
    · rename_i got
      have at' := List.idxOf_lt_length_of_mem got
      rw [plain_eq _ (mem_others.2 ⟨(makers_hold V fam).1, (mem_sends.1 got).2.2.2.1.symm⟩),
        flatMap_piece _ 32 _ (fun u _ => trueKey_length u) _ at', List.getElem_idxOf]
    · rename_i got
      refine made u fam ?_
      by_contra bad
      exact got (mem_sends.2 ⟨fam, free, rfl, fun c => bad (.inl c), fun c => bad (.inr c)⟩)
  have K' : Paired t sid w j k := ⟨terms, me, K.named, K.pair⟩
  have both : ∀ l, k.both l = trueBoth t sid w j l := fun l => by
    rw [Stock.both, trueBoth, K'.terms, K'.me, K'.named]
    exact congrArg _ (List.flatMap_congr fun u hu => by rw [show k.key u = _ from key_eq u (List.mem_filter.1 hu).1])
  have mac : ∀ l ∈ others t.n.val j, ∀ a b, k.mac l a b =
      read (trueTape sid w j l "seed-engine/setup-echo" (le 1 a ++ le 1 b ++ trueBoth t sid w j l)) 0 32 := fun l hl a b => by
    rw [Stock.mac, K'.tape hl, both]
  rw [if_neg (by simp only [Stock.n, terms, me, len]; rw [whole]; simp)]
  refine ⟨_, congrArg Except.ok (Prod.ext rfl ?_), by show h.round + 1 = 4; omega, ⟨terms, me, K.named, K.pair⟩, key_eq,
    fun l hl => ?_, Option.isSome_map, fun x hx l hl => ?_⟩
  · show (others h.terms.n.val h.me).flatMap (fun l => k.mac l h.me l) = _
    rw [terms, me]
    exact List.flatMap_congr fun l hl => mac l hl j l
  · have ne := (mem_others.1 hl).2
    show (if l = h.me then h.held l else k.mac l l h.me) = _
    rw [me, if_neg ne, mac l hl, trueMac, trueTape_comm ne, trueBoth_comm l j]
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact (if_neg (me ▸ (mem_others.1 hl).2)).trans (both l)

theorem finish_macs (hj : j < t.n.val) (round : h.round = 4) (K : Paired t sid w j h.toStock)
    (held : ∀ l ∈ others t.n.val j, h.held l = trueMac t sid w l j) :
    h.finish ((others t.n.val j).flatMap fun l => trueMac t sid w l j) = .ok { h.toStock with mark := h.sealing.elim h.mark (·.kept) } := by
  rw [Holder.finish, if_neg (by simp [round]), Stock.n, K.terms, K.me, if_neg, if_pos (List.flatMap_congr fun l hl => (held l hl).symm)]
  rw [flatMap_length (len := fun _ => 32) fun l _ => by simp [trueMac], total_const, if_pos hj]; simp

/-- A run from first steps that are all plain or all sealed. -/
theorem played_ok (size : κ.Sized) (V : t.Good) (first : ℕ → Except Abort (Holder × Bytes))
    (S : sid = (if z then sealedName else id)
      (nameOf t ((List.range t.n.val).map fun l => κ.key (d l)) ((List.range t.n.val).flatMap fun l => saltOf (s l))))
    (E : ∀ j < t.n.val, ∀ l ∈ others t.n.val j,
      ∃ c e, κ.encaps (κ.key (d l)) (coinsOf (d j) (s j) sid j l) = some (c, e) ∧ κ.decaps (d l) c = some e)
    (H1 : ∀ j < t.n.val, ∃ h, first j = .ok (h, saltOf (s j)) ∧
      h.terms = t ∧ h.me = j ∧ h.round = 1 ∧ h.kems = ((List.range t.n.val).map fun l => κ.key (d l)) ∧ h.own = d j ∧ h.fresh = s j ∧
      h.salt = saltOf (s j) ∧ h.sealing.isSome = z ∧ (z = false → ∀ l, h.mark l = []) ∧ ∀ x ∈ h.sealing, (sid, j) ∉ x.names) :
    ∃ k : ℕ → Stock, played κ t first = .ok ((List.range t.n.val).map k) ∧ ∀ j < t.n.val, (k j).terms = t ∧ (k j).me = j ∧ (k j).sid = sid ∧
      ∀ l ∈ others t.n.val j, (k j).pair l = (k l).pair j ∧ (k j).mark l = (k l).mark j ∧
        ∀ u ∈ heldBy t j, u ∈ heldBy t l → (k j).key u = (k l).key u := by
  choose! c e E using E
  have flip : ∀ {j l}, j < t.n.val → l ∈ others t.n.val j → j ∈ others t.n.val l := fun hj hl => mem_others.2 ⟨hj, (mem_others.1 hl).2.symm⟩
  have L : ∀ j < t.n.val, ∀ l ∈ others t.n.val j, (c j l).length = 1568 := fun j hj l hl => size.2 _ _ _ (E j hj l hl).1
  have : Nonempty Holder := by obtain ⟨h, -⟩ := H1 0 (by have := V.valid.1; have := V.valid.2.1; omega); exact ⟨h⟩
  choose! h1 R1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 using H1
  have H2 := fun j hj => step_salts (c := c) (e := e) hj (by rw [a8 j hj]; exact S) (fun l hl => (E j hj l hl).1) (a1 j hj) (a2 j hj)
    (a3 j hj) (a4 j hj) (a5 j hj) (a6 j hj) (a7 j hj) (a10 j hj)
  choose! h2 R2 b1 b2 b3 b4 b5 b6 b7 b8 b9 using H2
  have H3 := fun j hj => step_ciphertexts (κ := κ) V hj (fun l hl => L l (mem_others.1 hl).1 j (flip hj hl))
    (fun l hl => (E l (mem_others.1 hl).1 j (flip hj hl)).2) (b1 j hj) (b2 j hj) (b3 j hj) (b4 j hj) (b5 j hj) (b6 j hj)
    ((b7 j hj).trans (a8 j hj)) (b8 j hj ▸ a9 j hj) (b9 j hj)
  choose! h3 R3 c1 c2 c0 c3 using H3
  have H4 := fun j (hj : j < t.n.val) => step_keys (κ := κ) V (c1 j hj) (c2 j hj) (c3 j hj)
  choose! h4 R4 d1 d2 d3 d4 d5 d6 using H4
  refine ⟨fun j => { (h4 j).toStock with mark := (h4 j).sealing.elim (h4 j).mark (·.kept) }, ?_,
    fun j hj => ⟨(d2 j hj).terms, (d2 j hj).me, (d2 j hj).named, fun l hl => ?_⟩⟩
  · have r0 := mapM_range first id _ _ R1
    have r1 := round_ok (Holder.step κ) 1 h1 _ _ _ (relay_salts V) R2
    have r2 := round_ok (Holder.step κ) 2 h2 _ _ _ (relay_parts V le_rfl (by omega) c fun j hj l hl => by rw [L j hj l hl]; rfl) R3
    have r3 := round_ok (Holder.step κ) 3 h3 _ _ _ (relay_parts V (by omega) (by omega) (trueSend t sid (madePair sid c e z)) fun j _ l _ => by
      rw [trueSend_length]; rfl) R4
    have r4 := round_ok Holder.finish 4 h4 _ _ _ (relay_parts V (by omega) le_rfl (trueMac t sid (madePair sid c e z)) fun j _ l _ => by
      simp [trueMac, SeedEngine.size]) fun j hj => finish_macs hj (d1 j hj) (d2 j hj) (d4 j hj)
    rw [List.map_id] at r0
    unfold played
    dsimp only
    rw [r0, ok_bind, r1, ok_bind, r2, ok_bind, r3, ok_bind, r4]
  · have hl' := (mem_others.1 hl).1
    have two := ((d2 j hj).pair l hl).trans ((truePair_comm (mem_others.1 hl).2).symm.trans ((d2 l hl').pair j (flip hj hl)).symm)
    refine ⟨congrArg Prod.fst two, ?_, fun u hu hu' => (d3 j hj u hu).trans (d3 l hl' u hu').symm⟩
    have kind := ((d5 j hj).trans (c0 j hj)).trans ((d5 l hl').trans (c0 l hl')).symm
    dsimp only
    cases ex : (h4 j).sealing <;> cases ey : (h4 l).sealing <;> rw [ex, ey] at kind
    · exact congrArg Prod.snd two
    · cases kind
    · cases kind
    · exact (d6 j hj _ ex l hl).trans ((trueBoth_comm j l).trans (d6 l hl' _ ey j (flip hj hl)).symm)
theorem honest_holds : Honest := fun κ t d s size ⟨V, apart, named, E⟩ => by
  obtain ⟨k, e, H⟩ := played_ok (z := false) size V _ rfl E fun j hj =>
    ⟨_, (if_pos ⟨V.2, hj, by simp, getElem!_range _ hj, by simp [size.1], apart, named⟩ : start κ t j _ (d j) (s j) = _),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp⟩
  exact ⟨_, k, e, fun j hj => ⟨(H j hj).1, (H j hj).2.1, (H j hj).2.2.1, fun l hl => ⟨((H j hj).2.2.2 l hl).1, ((H j hj).2.2.2 l hl).2.2⟩⟩⟩
theorem honestBeside_holds : HonestBeside := by
  intro κ t₀ F first s id K c1 S H
  let t : Ground := ⟨t₀, some F⟩
  have V : t.Good := ⟨by simpa [t] using K, S⟩
  let w (a b : ℕ) : Bytes × Bytes := ((keyList (first a).pairs)[b]!, [])
  let sid := nameOf t [id] ((List.range t.n.val).flatMap fun l => saltOf (s l))
  have mine : ∀ j < t.n.val, ∀ l ∈ others t.n.val j, w j l = truePair sid w j l := fun j hj l hl => by
    unfold truePair
    rcases le_total j l with c | c
    · rw [min_eq_left c, max_eq_right c]
    · rw [min_eq_right c, max_eq_left c]; exact Prod.ext ((H j hj).2.2.2.2.2 l hl) rfl
  have H1 : ∀ j < t.n.val, ∃ h, beside (first j) F (s j) = .ok (h, saltOf (s j)) ∧
      h.terms = t ∧ h.me = j ∧ h.round = 0 ∧ h.kems = [id] ∧ h.salt = saltOf (s j) ∧ (∀ l, (h.pair l, h.mark l) = w j l) ∧
      h.sealing = none := fun j hj => by
    obtain ⟨a, b, c, d, f, -⟩ := H j hj
    exact ⟨_, if_pos ⟨c1, a ▸ S, d, f⟩, by simp only [t, a], b, rfl, by rw [c], rfl, fun _ => rfl, rfl⟩
  have : Nonempty Holder := by obtain ⟨h, -⟩ := H1 0 (by have := V.valid.1; have := V.valid.2.1; omega); exact ⟨h⟩
  choose! h1 R1 a1 a2 a3 a4 a5 a6 a7 using H1
  have H3 := fun j hj => step_second (κ := κ) (sid := sid) (w := w) V hj rfl (a1 j hj) (a2 j hj) (a3 j hj) (a4 j hj) (a5 j hj)
    (fun l hl => by rw [a6 j hj, mine j hj l hl]) (a7 j hj)
  choose! h3 R3 c1 c2 c3 using H3
  have H4 := fun j (hj : j < t.n.val) => step_keys (κ := κ) V (c1 j hj) (c2 j hj) (c3 j hj)
  choose! h4 R4 d1 d2 d3 d4 using H4
  refine ⟨sid, fun j => { (h4 j).toStock with mark := (h4 j).sealing.elim (h4 j).mark (·.kept) }, ?_, fun j hj => ⟨(d2 j hj).terms, (d2 j hj).me, (d2 j hj).named, fun l hl => ?_⟩⟩
  · have r0 := mapM_range (fun j => beside (first j) F (s j)) _root_.id _ _ R1
    have r1 := round_ok (Holder.step κ) 1 h1 _ _ _ (relay_salts V) R3
    have r3 := round_ok (Holder.step κ) 3 h3 _ _ _ (relay_parts V (by omega) (by omega) (trueSend t sid w) fun j _ l _ => by
      rw [trueSend_length]; rfl) R4
    have r4 := round_ok Holder.finish 4 h4 _ _ _ (relay_parts V (by omega) le_rfl (trueMac t sid w) fun j _ l _ => by
      simp [trueMac, size]) fun j hj => finish_macs hj (d1 j hj) (d2 j hj) (d4 j hj).1
    rw [List.map_id] at r0
    unfold honestBeside
    dsimp only
    rw [r0, ok_bind, r1, ok_bind, r3, ok_bind, r4]
  · have hl' := (mem_others.1 hl).1
    exact ⟨congrArg Prod.fst (((d2 j hj).pair l hl).trans (mine j hj l hl).symm), fun u hu hu' => (d3 j hj u hu).trans (d3 l hl' u hu').symm⟩

end Refine.SeedEngine.Proof.Setup
