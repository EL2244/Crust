import Rep3.EndToEnd.Parse
import Potluck.Threshold.Lagrange
import Faest.Proof.GFIrred
/-! The masked shares of the program are parts of those of the static game. -/
namespace Faest.Rep3.E2E.Batching
open List (range)
open Parse
variable {α β : Type} {C : Ctx}

theorem flatMap_congr {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

theorem eq_range (l : List α) (z : α) {n} (h : l.length = n) : l = (range n).map (l.getD · z) :=
  List.ext_getElem (by simp [h]) fun i h _ => by simp [h]

theorem vget {m n} (v : Vector α m) (z) (h : n < m) : v.getD n z = v[n] := by simp [Vector.getD, h]

abbrev Facts (b : Batch) : Prop := (ticketEntries b).Nodup ∧ (∀ n ∈ ticketEntries b, n < 16) ∧ b.first.toList.Nodup ∧
    b.signers.Nodup ∧ 2 ≤ b.signers.length ∧ ∀ p : Fin 2, b.first[p] ∈ b.signers

theorem batch_facts (b : Batch) : Facts b :=
  have : ∀ a, Facts ⟨a, 0, false, false, false⟩ := fun | none | some 0 | some 1 | some 2 => by decide
  this b.absent

theorem append_get (a : Vector α 7) (x y z : Vector α 3) (d) (i : Fin 3) :
    [7 + i.val, 10 + i.val, 13 + i.val].map ((a ++ x ++ y ++ z).getD · d) = [x[i], y[i], z[i]] := by
  simp only [List.map]
  rw [vget _ _ (by omega), vget _ _ (by omega), vget _ _ (by omega)]
  simp (disch := omega) only [Vector.getElem_append, dite_eq_left, dite_eq_right]
  simp

def part (b : Batch) (s : (trio C).Ticket) (v : (trio C).Nodes) (c : Nat) : C.K := (ticketPart b s ++ treePart b v).getD c 0

theorem part_cases (hf : Fits C) {b : Batch} {c} (hc : c < b.width C) :
    (∃ n, ∃ h : n < 16, (ticketEntries b).idxOf n = c ∧ ∀ s v, part (C := C) b s v c = s[n]) ∨
    ∃ n, ∃ h : n < 2 * C.P.L - 2, 7 + 3 * b.signers.length + n = c ∧ ∀ s v, part (C := C) b s v c = v[n] := by
  have len := entries_length b
  by_cases h : c < (ticketEntries b).length
  · have lt := (batch_facts b).2.1 _ (List.getElem_mem h)
    refine .inl ⟨(ticketEntries b)[c], lt, (batch_facts b).1.idxOf_getElem _ h, fun s v => ?_⟩
    rw [part, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ticketPart_length]; omega), ticketPart,
      List.getElem?_map, List.getElem?_eq_getElem h]
    exact vget s 0 lt
  · have := hf.le b
    unfold Batch.width at hc
    have lt : c - (7 + 3 * b.signers.length) < 2 * C.P.L - 2 := by omega
    refine .inr ⟨_, lt, by omega, fun s v => ?_⟩
    rw [part, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ticketPart_length]; omega), ticketPart_length, treePart,
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simpa using lt)]
    rfl

theorem share_get {m} (x pad : Vector C.K m) (r : Vector (Vector C.K m) 1) (i : Party) (n) (h : n < m) :
    ((trio C).plus ((trio C).shareOf x r i) pad)[n] = x[n] + r[0][n] * (trio C).point i + pad[n] := by
  simp only [Group.plus, Group.shareOf, Vector.getElem_zipWith, Vector.getElem_ofFn]
  show x[n] + (r[0][n] * (1 * (trio C).point i) + 0) + pad[n] = _
  rw [Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.add_zero]

theorem part_share (hf : Fits C) {b : Batch} {c} (hc : c < b.width C) (x s : (trio C).Ticket) (y v : (trio C).Nodes)
    (rs : Vector (trio C).Ticket 1) (rk : Vector (trio C).Nodes 1) (i : Party) :
    part b ((trio C).plus ((trio C).shareOf x rs i) s) ((trio C).plus ((trio C).shareOf y rk i) v) c =
      part b x y c + part b rs[0] rk[0] c * (trio C).point i + part b s v c := by
  obtain ⟨n, h, -, e⟩ | ⟨n, h, -, e⟩ := part_cases hf hc <;> simp only [e] <;> exact share_get ..

theorem ticket_eq (R : Presigning C) {j} {coins : Vector (trio C).Coins 3} (h : ∀ i ∈ R.batch.signers, Holds R j i coins[i]) :
    R.ticket j = ticketPart R.batch ((trio C).ticket (R.presig j).a coins) := by
  rw [Presigning.ticket, ticketPart, ticketEntries, List.map_append, List.map_flatMap]
  generalize (R.presig j).a = a
  congr 1
  · refine List.ext_getElem (by simp) fun n h _ => ?_
    have h : n < 7 := by simpa using h
    rw [List.getElem_map, List.getElem_range, vget _ _ (by show n < 16; omega), Group.ticket,
      Vector.getElem_append_left (by show n < 13; omega), Vector.getElem_append_left (by show n < 10; omega), Vector.getElem_append_left h]
    rfl
  refine flatMap_congr fun i hi => ?_
  have e : [7 + i.val, 10 + i.val, 13 + i.val].map (((trio C).ticket a coins).getD · 0) =
      [(trio C).mac coins[i] a 0, coins[i].δ[7], coins[i].δ[8]] := by
    exact (append_get a _ _ _ 0 i).trans (by simp)
  have m0 : C.mu0 0 = 0 := congrArg GF.mk (by simp)
  have m1 : C.mu1 0 = 0 := congrArg GF.mk (by simp)
  rw [e, (h i hi).β, (h i hi).δ 7 (by decide), (h i hi).δ 8 (by decide), Group.mac, m0, m1]
  simp only [Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.add_zero, fun c : Fin 7 => (h i hi).δ c (by omega)]
  rfl

def blobOf (b : Batch) (pre : C.Presig) (coins : Vector (trio C).Coins 3) (rs : Vector (trio C).Ticket 1) (rk : Vector (trio C).Nodes 1) :
    (trio C).Blob :=
  ⟨pre.pub, b.signers.map fun i => (trio C).plus ((trio C).shareOf ((trio C).ticket pre.a coins) rs i) coins[i].s,
    b.signers.map fun i => (trio C).plus ((trio C).shareOf ((b.code C).encode ((trio C).nodesOf pre)) rk i) coins[i].pad⟩

theorem map_idxOf {l : List Party} {i} (f : Party → α) (z) (h : i ∈ l) : (l.map f).getD (l.idxOf i) z = f i := by
  simp [List.idxOf_lt_length_iff.2 h]

theorem normal_form {m} [GF.IsField m] (x r p q a b c : GF m) (h : a * b = 1) :
    x + r * c + p + (x + r * a + q) * b * c = x + (x + q) * b * c + p := by grind

theorem maskedShares_eq {D : Scenario} (hD : D.Standard) (R : Presigning D.C) {j} {coins : Vector (trio D.C).Coins 3} {rs rk}
    (h : ∀ i ∈ R.batch.signers, Holds R j i coins[i])
    (hc : ∀ c, c < R.batch.width D.C → R.coin (R.batch.coinAt D.C j + (9 + c)) =
      part R.batch (rs : Vector (trio D.C).Ticket 1)[0] (rk : Vector (trio D.C).Nodes 1)[0] c) :
    D.maskedShares R.batch (blobOf R.batch (R.presig j) coins rs rk) = R.maskedShares j := by
  have ⟨lam, hf⟩ := standard hD
  have : GF.IsField D.C.P.lam := lam ▸ inferInstance
  have of (i) (hi : i ∈ R.batch.signers) :
      ticketPart R.batch ((blobOf R.batch (R.presig j) coins rs rk).s.getD (R.batch.signers.idxOf i) default) ++
        treePart R.batch ((blobOf R.batch (R.presig j) coins rs rk).k.getD (R.batch.signers.idxOf i) default) =
      (range (R.batch.width D.C)).map fun c => R.secret j c + R.coin (R.batch.coinAt D.C j + (9 + c)) * (trio D.C).point i + R.pad j i c := by
    simp only [blobOf, map_idxOf _ _ hi]
    refine (eq_range _ 0 (parts_length hf ..)).trans (List.map_congr_left fun c lt => ?_)
    rw [List.mem_range] at lt
    rw [hc c lt, (h i hi).pad c lt, Presigning.secret, ticket_eq R h]
    exact part_share hf lt ..
  simp only [Scenario.maskedShares, Presigning.maskedShares, Presigning.slope]
  split
  · refine flatMap_congr fun i hi => ?_
    rw [of i (List.mem_of_mem_tail hi), of R.batch.first[0] ((batch_facts _).2.2.2.2.2 0), List.zipWith_map, List.zipWith_self]
    exact List.map_congr_left fun c _ => normal_form _ _ _ _ _ _ _ (GF.mul_inverse (Thr.Shamir.point_ne_zero (G := trio D.C) (by show 3 < 2 ^ D.C.P.lam; rw [lam]; decide) _))
  · exact flatMap_congr of

theorem holds_sessionInput {D : Scenario} (hf : Fits D.C) (R : Presigning D.C) (i j) : Holds R j i (D.sessionInput R.batch i (R.input i) j) := by
  refine ⟨fun n h => by simp only [Scenario.sessionInput, Vector.getElem_ofFn]; rfl, rfl, fun c hc => ?_⟩
  obtain ⟨n, h, k, e⟩ | ⟨n, h, k, e⟩ := part_cases hf hc <;> refine Eq.trans ?_ (e _ _).symm <;>
    simp only [Scenario.sessionInput, Vector.getElem_ofFn, k] <;> rfl

end Faest.Rep3.E2E.Batching
