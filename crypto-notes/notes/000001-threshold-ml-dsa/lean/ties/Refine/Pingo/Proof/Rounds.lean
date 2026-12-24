import Refine.Pingo.Statement.Rounds
import Refine.Pingo.Proof.Reloads
/-! # Rounds 3 to 5 of several runs -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn range replicate)
open Coin (Row)
namespace Rd
open Witness

theorem xor_twice (x p : Bytes) (h : x.length = p.length) : xor (xor x p) p = x :=
  List.ext_getElem (by simp [Pingo.xor, h]) fun i _ _ => by
    simp only [Pingo.xor, List.getElem_zipWith]
    apply Fin.ext
    rw [Fin.xor_val_of_two_pow (w := 8), Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
/-- A message of round 3 on the stream f and the contribution (u, w). -/
def entryOf (f : Flow) (u w : List ℕ) : Bytes :=
  read f 0 64 ++ xor (putBits (.replicate 2816 10) u ++ putBits (.replicate 1536 23) w) (read f 64 7936)
def Form (u w : List ℕ) : Prop := (u.length = 2816 ∧ ∀ v ∈ u, v < 2 ^ 10) ∧ w.length = 1536 ∧ ∀ v ∈ w, v < Common.q
theorem lr (f i n) : (read f i n).length = n := List.length_ofFn
theorem entry_length (f u w) : (entryOf f u w).length = 8000 := by
  rw [entryOf, List.length_append, lr, Pingo.xor, List.length_zipWith, lr, List.length_append, Rl.bits_length, Rl.bits_length]; rfl
/-- The record that round 5 forms on the opened values y. -/
def recordOf {ρ : Row} (s : Run ρ) (y : List (List ℕ × List ℕ)) : Record :=
  let steps := (range 2816).map fun c => (y.map (·.1[c]!)).sum % 1024
  let less := Run.imageOf s.rho (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ))
  ⟨didOf s.desc, s.k.sid, hashed "pingo/key-list" (s.k.sid ++ s.listed) 64, s.k.salt, s.rho, steps,
    ofFn fun c => (((y.map (·.2[c.val]!)).sum : ℕ) - less c).val⟩
/-- Round 5 passes on any strings sd and any well-formed contributions, and sums just these. -/
theorem opens (C : Crypto) {ρ : Row} (s : Run ρ) (sd : ℕ → Bytes) (u w : ℕ → List ℕ)
    (hsd : ∀ j < ρ.N, (sd j).length = 64) (hf : ∀ j < ρ.N, Form (u j) (w j))
    (hl : s.listed = (range ρ.N).flatMap fun j => entryOf (s.sealing j (sd j)) (u j) (w j)) :
    (∃ st sg, (s.certify C ((range ρ.N).flatMap sd)).run =
      some (.ok (((recordOf s ((range ρ.N).map fun j => (u j, w j))).bytes, st, sg), []))) ∨
    (s.certify C ((range ρ.N).flatMap sd)).run = some (.error .Own) ∧
      ¬ s.Signs C (recordOf s ((range ρ.N).map fun j => (u j, w j))).bytes := by
  have q23 : Common.q < 2 ^ 23 := by norm_num [Common.q]
  have g1 (j) (hj : j < ρ.N) := Rl.bits_back 2816 10 (u j) (hf j hj).1.1 (hf j hj).1.2
  have g2 (j) (hj : j < ρ.N) := Rl.bits_back 1536 23 (w j) (hf j hj).2.1 fun v hv => ((hf j hj).2.2 v hv).trans q23
  have l1 (j) : (putBits (.replicate 2816 10) (u j)).length = 3520 := Rl.bits_length ..
  have l2 (j) : (putBits (.replicate 1536 23) (w j)).length = 4416 := Rl.bits_length ..
  have e (j) (hj : j < ρ.N) : slice s.listed 8000 j = entryOf (s.sealing j (sd j)) (u j) (w j) := by
    rw [hl, Rl.slice_flat _ 8000 _ j (by simpa using hj) fun _ _ => entry_length .., List.getElem_range]
  unfold Run.Signs Run.certify image' recordOf
  unfold entryOf at e
  generalize getBits (.replicate 2816 10) = G at *
  generalize getBits (.replicate 1536 23) = G' at *
  generalize putBits (.replicate 2816 10) = A at *
  generalize putBits (.replicate 1536 23) = B at *
  have m := Eats.mapM (f := fun j => (do
      let sd ← take 64
      need (read (s.sealing j sd) 0 64 = (slice s.listed 8000 j).take 64) .Test
      within (xor ((slice s.listed 8000 j).drop 64) (read (s.sealing j sd) 64 7936)) do pure (← orElse .Malformed (G (← take 3520)), ← (do
        let t ← orElse .Malformed (G' (← take 4416))
        need (∀ v ∈ t, v < Common.q) .Malformed
        pure t)) : P (List ℕ × List ℕ))) (range ρ.N) sd (fun j => (u j, w j)) fun j hj => by
    have hj : j < ρ.N := by simpa using hj
    have lo : (A (u j) ++ B (w j)).length = 7936 := by rw [List.length_append, l1, l2]
    refine (Eats.take (hsd j hj)).bind1 ((Eats.need ?_).bind0 ?_)
    · rw [e j hj]; exact (List.take_left' (lr ..)).symm
    · rw [e j hj, List.drop_left' (lr ..), xor_twice _ _ (by rw [lo, lr])]
      exact Eats.within ((Eats.take (l1 j)).bind ((Eats.orElse (g1 j hj)).bind0
        (((Eats.take (l2 j)).bind1 ((Eats.orElse (g2 j hj)).bind0 ((Eats.need (hf j hj).2.2).bind0 (f := fun _ => pure (w j)) (.pure (w j))))).bind1 (.pure _))))
  have := m []
  rw [List.append_nil] at this
  rw [run_bind, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_orElse]
  generalize C.sign _ _ _ _ = o
  cases o
  exacts [.inr ⟨rfl, nofun⟩, .inl ⟨_, _, rfl⟩]
/-- Round 4 passes on each list of the right length with the own entry in place. -/
theorem opened {ρ : Row} (s : Run ρ) (l : Bytes) (h : l.length = 8000 * ρ.N) (o : slice l 8000 s.k.i = s.own ++ s.part) :
    (s.open l).run = some (.ok (({ s with listed := l }, s.sd), [])) := by
  have := (Eats.take h) []
  rw [List.append_nil] at this
  unfold Run.open
  rw [run_bind, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need, if_pos o]
  rfl

theorem inv {β δ} {p : P β} {f : β → P δ} {m y} (h : ((p >>= f) m).run = some (.ok y)) :
    ∃ v, (p m).run = some (.ok v) ∧ (f v.1 v.2).run = some (.ok y) := by
  rw [run_bind] at h
  rcases e : (p m).run with _ | _ | v <;> rw [e] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact ⟨v, rfl, h⟩
/-- What round 3 sends has the form that round 5 opens. -/
theorem committed {ρ : Row} (s : Run ρ) (m : Bytes) (y) (h : (s.commit m).run = some (.ok y)) :
    ∃ u w, Form u w ∧ y.1.2 = entryOf (s.sealing s.k.i y.1.1.sd) u w ∧ y.1.1.own ++ y.1.1.part = y.1.2 ∧ y.1.1.sd.length = 64 ∧
      y.1.1.k.sid = s.k.sid ∧ y.1.1.k.i = s.k.i ∧ y.1.1.desc = s.desc ∧
      y.1.1.rho = (hashed "pingo/key-toss" (s.k.sid ++ m.take (64 * ρ.N)) 96).take 32 ∧
      y.1.1.k.salt = (hashed "pingo/key-toss" (s.k.sid ++ m.take (64 * ρ.N)) 96).drop 32 := by
  unfold Run.commit at h
  obtain ⟨c, hc, h⟩ := inv h
  have hc' : c.1 = m.take (64 * ρ.N) := by
    rw [run_take] at hc
    split at hc
    · exact (congrArg Prod.fst (Except.ok.inj (Option.some.inj hc))).symm
    · exact absurd hc (by simp)
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨ms, -, h⟩ := inv h
  have fl (x : Common.Pair) (g : ℕ → ℤ → ℤ) : ((Run.coeffs x).mapIdx fun c v => (g c v % 1024).toNat).length = 2816 ∧
      ∀ v ∈ (Run.coeffs x).mapIdx fun c v => (g c v % 1024).toNat, v < 2 ^ 10 := by
    refine ⟨by rw [List.length_mapIdx, Run.coeffs, List.length_append, List.length_ofFn, List.length_ofFn], fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hv
    generalize g _ _ = z
    omega
  rw [run_pure] at h
  have e := Except.ok.inj (Option.some.inj h)
  subst e
  rw [← hc']
  have ee (f u w) : read f 0 64 ++ xor (putBits (.replicate 2816 10) u ++ putBits (.replicate 1536 23) w) (read f 64 7936) = entryOf f u w := rfl
  dsimp only
  refine ⟨_, _, ?_, ee _ _ _, rfl, Rl.hashed_length .., rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨fl _ _, Rl.fn_length _, Rl.fn_lt _⟩

/-- Runs on one name, description and list of coins that pass round 3 pass rounds 4 and 5 on the relayed messages, with one record. -/
theorem honest (C : Crypto) {ρ : Row} (s : ℕ → Run ρ) (m : ℕ → Bytes) (y : ℕ → (Run ρ × Bytes) × Bytes)
    (sid desc coins : Bytes) (h : ∀ j < ρ.N, ((s j).k.i : ℕ) = j ∧ (s j).k.sid = sid ∧ (s j).desc = desc ∧ (m j).take (64 * ρ.N) = coins ∧
      ((s j).commit (m j)).run = some (.ok (y j))) :
    ∃ record, ∀ j < ρ.N, let l := (range ρ.N).flatMap fun j => (y j).1.2
      let r : Run ρ := { (y j).1.1 with listed := l }
      let o := (r.certify C ((range ρ.N).flatMap fun j => (y j).1.1.sd)).run
      ((y j).1.1.open l).run = some (.ok ((r, (y j).1.1.sd), [])) ∧
      ((∃ st sg, o = some (.ok ((record, st, sg), []))) ∨ o = some (.error .Own) ∧ ¬ r.Signs C record) := by
  have c (j) (hj : j < ρ.N) := committed (s j) (m j) (y j) (h j hj).2.2.2.2
  choose! u w c using c
  have out (j) (hj : j < ρ.N) : (y j).1.2 = entryOf (cshake "pingo/key-commit" (sid ++ two j ++ (y j).1.1.sd)) (u j) (w j) := by
    rw [(c j hj).2.1, Run.sealing, (h j hj).1, (h j hj).2.1]
  have len (j) (hj : j ∈ range ρ.N) : (y j).1.2.length = 8000 := by rw [out j (by simpa using hj), entry_length]
  let toss := hashed "pingo/key-toss" (sid ++ coins) 96
  let r (i : Fin ρ.N) : Run ρ := ⟨desc, [], [], 0, ⟨sid, toss.drop 32, [], i, fun _ => []⟩, [], [], (range ρ.N).flatMap fun j => (y j).1.2, toss.take 32, [], []⟩
  have same (a b : Run ρ) (z) (h1 : a.desc = b.desc) (h2 : a.k.sid = b.k.sid) (h3 : a.listed = b.listed) (h4 : a.k.salt = b.k.salt) (h5 : a.rho = b.rho) :
      recordOf a z = recordOf b z := by unfold recordOf; rw [h1, h2, h3, h4, h5]
  by_cases hN : 0 < ρ.N
  swap
  · exact ⟨[], fun j hj => absurd (Nat.zero_lt_of_lt hj) hN⟩
  refine ⟨(recordOf (r ⟨0, hN⟩) ((range ρ.N).map fun j => (u j, w j))).bytes, fun j hj => ⟨opened _ _ ?_ ?_, ?_⟩⟩
  · rw [Rl.flat_length _ 8000 _ len, List.length_range]
  · have e : ((y j).1.1.k.i : ℕ) = j := by rw [(c j hj).2.2.2.2.2.1, (h j hj).1]
    rw [e, Rl.slice_flat _ 8000 _ j (by simpa using hj) len, List.getElem_range, (c j hj).2.2.1]
  · have sj : (y j).1.1.k.sid = sid := by rw [(c j hj).2.2.2.2.1, (h j hj).2.1]
    have e := opens C ({ (y j).1.1 with listed := (range ρ.N).flatMap fun j => (y j).1.2 } : Run ρ) (fun j => (y j).1.1.sd) u w
      (fun j hj => (c j hj).2.2.2.1) (fun j hj => (c j hj).1) (List.flatMap_congr fun l hl => by
        rw [out l (by simpa using hl), Run.sealing]; exact congrArg (fun z => entryOf (cshake _ (z ++ _ ++ _)) _ _) sj.symm)
    rw [same ({ (y j).1.1 with listed := (range ρ.N).flatMap fun j => (y j).1.2 } : Run ρ) (r ⟨0, hN⟩) _ ((c j hj).2.2.2.2.2.2.1.trans (h j hj).2.2.1) sj rfl
      (by show (y j).1.1.k.salt = _; rw [(c j hj).2.2.2.2.2.2.2.2, (h j hj).2.1, (h j hj).2.2.2.1])
      (by show (y j).1.1.rho = _; rw [(c j hj).2.2.2.2.2.2.2.1, (h j hj).2.1, (h j hj).2.2.2.1])] at e
    exact e

theorem certified {C : Crypto} {ρ : Row} {s : Run ρ} {m r st sg rest} (h : (s.certify C m).run = some (.ok ((r, st, sg), rest))) :
    ∃ y, r = (recordOf s y).bytes := by
  unfold Run.certify at h
  obtain ⟨y, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  rw [run_pure] at h
  have := congrArg (·.1.1) (Except.ok.inj (Option.some.inj h))
  dsimp only at this
  refine ⟨y.1, ?_⟩
  unfold recordOf
  dsimp only
  exact this.symm
/-- Two runs that form one record hold one list, or show a collision under the label list. So a list that passed (G6) at its owner stands at each signer. -/
theorem agree {C : Crypto} {ρ : Row} (a b : Run ρ) {m m' r st sg st' sg' t t'} (ha : (a.certify C m).run = some (.ok ((r, st, sg), t)))
    (hb : (b.certify C m').run = some (.ok ((r, st', sg'), t'))) (la : a.k.sid.length = 64 ∧ a.k.salt.length = 64 ∧ a.rho.length = 32)
    (lb : b.k.sid.length = 64 ∧ b.k.salt.length = 64 ∧ b.rho.length = 32) (g6 : slice b.listed 8000 b.k.i = b.own ++ b.part) :
    a.k.sid = b.k.sid ∧ (slice a.listed 8000 b.k.i = b.own ++ b.part ∨ (a.listed ≠ b.listed ∧
      hashed "pingo/key-list" (a.k.sid ++ a.listed) 64 = hashed "pingo/key-list" (a.k.sid ++ b.listed) 64)) := by
  obtain ⟨y, ea⟩ := certified ha
  obtain ⟨z, eb⟩ := certified hb
  have fa : Rl.Formed (recordOf a y) := Rl.formed_of _ _ (Rl.hashed_length ..) la.1 (Rl.hashed_length ..) la.2.1 la.2.2
  have fb : Rl.Formed (recordOf b z) := Rl.formed_of _ _ (Rl.hashed_length ..) lb.1 (Rl.hashed_length ..) lb.2.1 lb.2.2
  have ra := fa.read []
  have rb := fb.read []
  rw [← ea] at ra
  rw [← eb, ra] at rb
  have e : recordOf a y = recordOf b z := congrArg Prod.fst (Except.ok.inj (Option.some.inj rb))
  have s : a.k.sid = b.k.sid := congrArg Record.sid e
  have l : hashed "pingo/key-list" (a.k.sid ++ a.listed) 64 = hashed "pingo/key-list" (b.k.sid ++ b.listed) 64 := congrArg Record.lst e
  refine ⟨s, ?_⟩
  by_cases q : a.listed = b.listed
  · exact .inl (q ▸ g6)
  · exact .inr ⟨q, by rw [l, s]⟩

def sg (i j : ℕ) : ℤ := if i < j then 1 else -1
theorem cancel (N : ℕ) (M : ℕ → ℕ → ℤ) (sym : ∀ i < N, ∀ j < N, M i j = M j i) :
    ((range N).map fun i => (((range N).filter (· ≠ i)).map fun j => sg i j * M i j).sum).sum = 0 := by
  have r (f : ℕ → ℤ) : ((range N).map f).sum = ∑ i ∈ Finset.range N, f i := by simp [Finset.sum, Finset.range, Multiset.range]
  have fl (l : List ℕ) (i : ℕ) (f : ℕ → ℤ) : ((l.filter (· ≠ i)).map f).sum = (l.map fun j => if j ≠ i then f j else 0).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases e : a = i <;> simp_all [List.filter_cons]
  simp only [fl, r]
  have anti : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (if j ≠ i then sg i j * M i j else 0) =
      -∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (if j ≠ i then sg i j * M i j else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [sym j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi)]
    unfold sg
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h.ne, if_pos h.ne', if_neg (by omega), if_pos h]; ring
    · simp [h]
    · rw [if_pos h.ne', if_pos h.ne, if_pos h, if_neg (by omega)]; ring
  linarith
section
variable {ρ : Row} (s : Run ρ)
def strm (l : String) (j : ℕ) : Flow := cshake l (s.k.salt ++ le 8 (2 ^ s.k.i.val + 2 ^ j) ++ s.pairRoot j)
def uOf : List ℕ := (Run.coeffs (Run.carried s)).mapIdx fun c v =>
  ((v + (s.others.map fun j => sg s.k.i j * number (read (strm s "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat
def wOf : List ℕ := ofFn fun c => (Run.imageOf s.rho (Run.carried s) c + ((s.others.zip (s.others.map fun j =>
  (Run.below (strm s "pingo/key-mask" j)).getD [])).map fun y => (sg s.k.i y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val
end
theorem mapM_ends {β} (f : ℕ → Option β) (d : β) : ∀ (l : List ℕ) (m v), ((l.mapM fun j => ends (f j) : P _) m).run = some (.ok v) →
    v.1 = l.map fun j => (f j).getD d
  | [], m, v, h => by rw [List.mapM_nil, run_pure] at h; rw [← Except.ok.inj (Option.some.inj h)]; rfl
  | a :: l, m, v, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, hx, h⟩ := inv h
    obtain ⟨z, hz, h⟩ := inv h
    rw [run_pure] at h
    rw [← Except.ok.inj (Option.some.inj h), List.map_cons, ← mapM_ends f d l _ _ hz]
    rw [run_ends] at hx
    obtain ⟨b, e, hb⟩ := Option.map_eq_some_iff.1 hx
    rw [e, ← Except.ok.inj hb]; rfl
/-- The values behind the pad of round 3. -/
theorem committed_values {ρ : Row} (s : Run ρ) (m : Bytes) (y) (h : (s.commit m).run = some (.ok y)) :
    y.1.2 = entryOf (s.sealing s.k.i y.1.1.sd) (uOf y.1.1) (wOf y.1.1) := by
  unfold Run.commit at h
  obtain ⟨c, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨⟨ms, rest⟩, hm, h⟩ := inv h
  have hm := mapM_ends _ [] _ _ _ hm
  dsimp only at hm
  subst hm
  rw [run_pure] at h
  have e := Except.ok.inj (Option.some.inj h)
  subst e
  have ee (f f' u u' w w') (a : f = f') (b : u = u') (c : w = w') :
      read f 0 64 ++ xor (putBits (.replicate 2816 10) u ++ putBits (.replicate 1536 23) w) (read f 64 7936) = entryOf f' u' w' := by
    subst a b c; rfl
  dsimp only
  refine ee _ _ _ _ _ _ rfl ?_ ?_
  · unfold uOf Run.carried strm sg; rfl
  · unfold wOf Run.carried strm sg; rfl
/-- With one salt and equal roots of pairs the masks cancel in both sums. -/
theorem sums {ρ : Row} (z : ℕ → Run ρ) (salt : Bytes) (h : ∀ j < ρ.N, ((z j).k.i : ℕ) = j ∧ (z j).k.salt = salt)
    (pair : ∀ i < ρ.N, ∀ j < ρ.N, (z i).pairRoot j = (z j).pairRoot i) :
    (∀ c < 2816, ((((range ρ.N).map fun j => (uOf (z j))[c]!).sum : ℕ) : ZMod 1024) =
      ((((range ρ.N).map fun j => (Run.coeffs (Run.carried (z j)))[c]!).sum : ℤ) : ZMod 1024)) ∧
    ∀ c, ((((range ρ.N).map fun j => (wOf (z j))[c.val]!).sum : ℕ) : Fq) = ((range ρ.N).map fun j => Run.imageOf (z j).rho (Run.carried (z j)) c).sum := by
  have st (l) (i) (hi : i < ρ.N) (j) (hj : j < ρ.N) : strm (z i) l j = strm (z j) l i := by
    unfold strm; rw [(h i hi).1, (h j hj).1, (h i hi).2, (h j hj).2, pair i hi j hj, add_comm]
  have ot (j) (hj : j < ρ.N) : (z j).others = (range ρ.N).filter (· ≠ j) := by rw [Run.others, (h j hj).1]
  have key {R : Type} [CommRing R] (a b : ℕ → R) (M : ℕ → ℕ → ℤ) (sym : ∀ i < ρ.N, ∀ j < ρ.N, M i j = M j i)
      (e : ∀ j < ρ.N, a j = b j + (((((range ρ.N).filter (· ≠ j)).map fun l => sg j l * M j l).sum : ℤ) : R)) :
      ((range ρ.N).map a).sum = ((range ρ.N).map b).sum := by
    have := congrArg (Int.cast : ℤ → R) (cancel ρ.N M sym)
    rw [Int.cast_list_sum, List.map_map, Int.cast_zero] at this
    rw [List.map_congr_left fun j hj => e j (by simpa using hj), List.sum_map_add]
    exact add_eq_left.2 this
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · rw [Nat.cast_list_sum, Int.cast_list_sum, List.map_map, List.map_map]
    refine key _ _ (fun i j => number (read (strm (z i) "pingo/key-fraction" j) (2 * c) 2)) (fun i hi j hj => by rw [st _ i hi j hj]) fun j hj => ?_
    have l : (Run.coeffs (Run.carried (z j))).length = 2816 := by rw [Run.coeffs, List.length_append, List.length_ofFn, List.length_ofFn]
    simp only [Function.comp]
    unfold uOf
    generalize Run.coeffs (Run.carried (z j)) = L at l
    rw [getElem!_pos _ c (by rw [List.length_mapIdx]; omega), getElem!_pos L c (by omega), List.getElem_mapIdx, ot j hj, (h j hj).1, ← Int.cast_add,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact ZMod.intCast_mod _ 1024
  · rw [Nat.cast_list_sum, List.map_map]
    refine key _ _ (fun i j => (((Run.below (strm (z i) "pingo/key-mask" j)).getD [])[c.val]! : ℕ)) (fun i hi j hj => by rw [st _ i hi j hj]) fun j hj => ?_
    simp only [Function.comp]
    unfold wOf
    have zp (L : List ℕ) (g : ℕ → List ℕ) (n : ℕ) : ((L.zip (L.map g)).map fun y => (sg j y.1 : Fq) * (y.2[n]! : ℕ)).sum =
        (((L.map fun l => sg j l * ((g l)[n]! : ℕ)).sum : ℤ) : Fq) := by
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [getElem!_pos _ c.val (by rw [List.length_ofFn]; exact c.2), List.getElem_ofFn, ZMod.natCast_zmod_val, ot j hj, (h j hj).1, zp]

theorem form_of {ρ : Row} (s : Run ρ) : Form (uOf s) (wOf s) := by
  refine ⟨⟨by rw [uOf, List.length_mapIdx, Run.coeffs, List.length_append, List.length_ofFn, List.length_ofFn], fun v hv => ?_⟩, Rl.fn_length _, Rl.fn_lt _⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hv
  omega
end Rd

theorem one_list : OneList := fun _ _ a b _ _ _ _ _ _ _ _ _ => Rd.agree a b
theorem finishes : Finishes := fun C _ s m y a b c => Rd.honest C s m y a b c
open Rd in
attribute [local irreducible] Rd.uOf Rd.wOf Rd.entryOf Run.carried Run.imageOf in
theorem cancels : Cancels := by
  intro C ρ s m y sid desc coins h pair j hj r hr
  have c (j) (hj : j < ρ.N) := committed (s j) (m j) (y j) (h j hj).2.2.2.2
  choose! u w c using c
  have out (j) (hj : j < ρ.N) : (y j).1.2 = entryOf (cshake "pingo/key-commit" (sid ++ two j ++ (y j).1.1.sd)) (uOf (y j).1.1) (wOf (y j).1.1) := by
    rw [committed_values (s j) (m j) (y j) (h j hj).2.2.2.2, Run.sealing, (h j hj).1, (h j hj).2.1]
  have sj : (y j).1.1.k.sid = sid := by rw [(c j hj).2.2.2.2.1, (h j hj).2.1]
  have e := Rd.opens C ({ (y j).1.1 with listed := (range ρ.N).flatMap fun j => (y j).1.2 } : Run ρ) (fun j => (y j).1.1.sd)
    (fun j => uOf (y j).1.1) (fun j => wOf (y j).1.1) (fun j hj => (c j hj).2.2.2.1) (fun j _ => form_of _) (List.flatMap_congr fun l hl => by
      rw [out l (by simpa using hl), Run.sealing]; exact congrArg (fun z => entryOf (cshake _ (z ++ _ ++ _)) _ _) sj.symm)
  rw [hr] at e
  obtain ⟨st, sg, e⟩ | ⟨e, -⟩ := e
  swap
  · cases e
  obtain rfl := Except.ok.inj (Option.some.inj e)
  obtain ⟨a, b⟩ := Rd.sums (fun j => (y j).1.1) ((hashed "pingo/key-toss" (sid ++ coins) 96).drop 32) (fun j hj =>
    ⟨by rw [(c j hj).2.2.2.2.2.1, (h j hj).1], by rw [(c j hj).2.2.2.2.2.2.2.2, (h j hj).2.1, (h j hj).2.2.2.1]⟩) pair
  have g1 (N : ℕ) (f : ℕ → ℕ) (n) (hn : n < N) : ((range N).map f)[n]! = f n := by
    rw [getElem!_pos _ n (by rw [List.length_map, List.length_range]; exact hn), List.getElem_map, List.getElem_range]
  have g2 {N : ℕ} (f : Fin N → ℕ) (n : Fin N) : (ofFn f)[n.val]! = f n := by
    rw [getElem!_pos _ n.val (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
  have p0 (r : Run ρ) (z) : (recordOf r z).rho = r.rho := by unfold recordOf; dsimp only
  have p1 (r : Run ρ) (z) : (recordOf r z).steps = (range 2816).map fun c => (z.map (·.1[c]!)).sum % 1024 := by unfold recordOf; dsimp only
  have p2 (r : Run ρ) (z) : (recordOf r z).t = ofFn fun c => (((z.map (·.2[c.val]!)).sum : ℕ) -
      Run.imageOf (recordOf r z).rho (fun c => ((recordOf r z).steps[c.val]! : ℕ), fun c => ((recordOf r z).steps[1280 + c.val]! : ℕ)) c).val := by
    unfold recordOf; dsimp only
  have rg (n : ℕ) (f : ℕ → ℕ) : ((range n).map fun c => f c % 1024).length = n ∧ ∀ v ∈ (range n).map fun c => f c % 1024, v < 2 ^ 10 :=
    ⟨by simp, fun v hv => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hv; exact Nat.mod_lt _ (by norm_num)⟩
  refine ⟨_, rfl, ⟨p0 _ _, by rw [p1]; exact rg _ _, by rw [p2]; exact ⟨Rl.fn_length _, Rl.fn_lt _⟩⟩, fun n hn => ?_, fun n => ?_⟩
  · rw [← a n hn, p1, g1 _ _ n hn, List.map_map]
    exact ZMod.natCast_mod _ 1024
  · rw [← b n, p2, g2, ZMod.natCast_zmod_val, List.map_map]
    rfl
theorem inv_map {β} (Q : ℕ → Bytes → Prop) (f : ℕ → P β) (hf : ∀ j m v, (f j m).run = some (.ok v) → Q j (m.take 64) ∧ v.2 = m.drop 64) :
    ∀ (l : List ℕ) m v, ((l.mapM f : P _) m).run = some (.ok v) → ∀ i (h : i < l.length), Q l[i] (slice m 64 i)
  | [], _, _, _, _, h => absurd h (by simp)
  | a :: l, m, v, e, i, h => by
    rw [List.mapM_cons] at e
    obtain ⟨x, hx, e⟩ := Rd.inv e
    obtain ⟨z, hz, -⟩ := Rd.inv e
    obtain ⟨q, r⟩ := hf _ _ _ hx
    cases i with
    | zero => simpa [slice] using q
    | succ i =>
      have := inv_map Q f hf l _ _ hz i (by simpa using h)
      rw [r] at this
      simpa [slice, List.drop_drop, Nat.mul_succ, Nat.add_comm] using this
theorem binds_sd : BindsSd := by
  intro C ρ a m r h j hj sd e
  unfold Run.certify at h
  obtain ⟨y, hy, -⟩ := Rd.inv h
  have := inv_map (fun j s => read (a.sealing j s) 0 64 = (slice a.listed 8000 j).take 64) _ (fun j m v hv => by
    obtain ⟨s, hs, hv⟩ := Rd.inv hv
    obtain ⟨n, hn, hv⟩ := Rd.inv hv
    rw [run_take] at hs
    split at hs
    swap
    · exact absurd hs (by simp)
    obtain rfl := Except.ok.inj (Option.some.inj hs)
    rw [run_need] at hn
    split at hn
    swap
    · exact absurd hn (by simp)
    obtain rfl := Except.ok.inj (Option.some.inj hn)
    refine ⟨‹_›, ?_⟩
    unfold within at hv
    generalize (do let x ← _; done; pure x : P _) _ = z at hv
    rcases z with _ | _ | z
    · cases hv
    · cases hv
    · have : (Except.ok (z.1, m.drop 64) : Except Abort _) = .ok v := Option.some.inj hv
      rw [← Except.ok.inj this]) (range ρ.N) m y hy j (by simpa using hj)
  rw [List.getElem_range, e] at this
  by_cases q : slice m 64 j = sd
  exacts [.inl q, .inr ⟨q, this⟩]


end Refine.Pingo
