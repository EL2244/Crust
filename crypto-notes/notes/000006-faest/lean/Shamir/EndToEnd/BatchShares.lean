import Shamir.EndToEnd.Parse
import Shamir.EndToEnd.Normal
import Faest.Proof.GFIrred
/-! The masked shares and the coins of the program are parts of those of the static game. -/
namespace Faest.Shamir.E2E.Batching
open Rep3 (element)
open Rep3.E2E.Parse (At Fits)
open Rep3.E2E.Batching (flatMap_congr eq_range vget mean mean_add mean_vec mean_select mean_take mean_flatMap mean_elements)
open List (range)
open Parse
variable {α β : Type} {G : Group}

structure Facts (b : Batch G) : Prop where
  first : b.first.toList.Nodup
  signers : b.signers.Nodup
  enough : G.t ≤ b.signers.length
  sub : ∀ i ∈ b.first.toList, i ∈ b.signers

theorem facts {b : Batch G} (h : b.proper = true) : Facts b := by
  simp only [Batch.proper, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem entries_lt (b : Batch G) : ∀ n ∈ ticketEntries b, n < 7 + G.n + G.n + G.n := by
  intro n hn
  simp only [ticketEntries, List.mem_append, List.mem_range, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | ⟨i, -, h⟩
  · omega
  · have := i.isLt; omega

theorem entries_nodup {b : Batch G} (h : b.signers.Nodup) : (ticketEntries b).Nodup := by
  have key (l : List G.Party) (h : l.Nodup) : (l.flatMap fun i : G.Party => [7 + i.val, 7 + G.n + i.val, 7 + G.n + G.n + i.val]).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      rw [List.nodup_cons] at h
      have := a.isLt
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨by simp; omega, ih h.2, fun x hx y hy e => ?_⟩
      obtain ⟨i, hi, hy⟩ := List.mem_flatMap.1 hy
      have := i.isLt
      have : a.val ≠ i.val := fun e => h.1 (Fin.ext e ▸ hi)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      omega
  refine List.nodup_append.2 ⟨List.nodup_range, key _ h, fun x hx y hy e => ?_⟩
  obtain ⟨i, -, hy⟩ := List.mem_flatMap.1 hy
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hx hy
  omega

theorem append_get {n} (a : Vector α 7) (x y z : Vector α n) (d) (i : Fin n) :
    [7 + i.val, 7 + n + i.val, 7 + n + n + i.val].map ((a ++ x ++ y ++ z).getD · d) = [x[i], y[i], z[i]] := by
  have := i.isLt
  simp only [List.map]
  rw [vget _ _ (by omega), vget _ _ (by omega), vget _ _ (by omega)]
  simp (disch := omega) only [Vector.getElem_append, dite_eq_left, dite_eq_right]
  simp

def part (b : Batch G) (s : G.Ticket) (v : G.Nodes) (c : Nat) : G.K := (ticketPart b s ++ treePart b v).getD c 0

theorem part_cases (hf : Fits G.C) {b : Batch G} (nd : b.signers.Nodup) {c} (hc : c < b.width) :
    (∃ n, ∃ h : n < 7 + G.n + G.n + G.n, (ticketEntries b).idxOf n = c ∧ ∀ s v, part b s v c = s[n]) ∨
    ∃ n, ∃ h : n < 2 * G.C.P.L - 2, 7 + 3 * b.signers.length + n = c ∧ ∀ s v, part b s v c = v[n] := by
  have len := entries_length b
  by_cases h : c < (ticketEntries b).length
  · have lt := entries_lt b _ (List.getElem_mem h)
    refine .inl ⟨(ticketEntries b)[c], lt, (entries_nodup nd).idxOf_getElem _ h, fun s v => ?_⟩
    rw [part, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ticketPart_length]; omega), ticketPart,
      List.getElem?_map, List.getElem?_eq_getElem h]
    exact vget s 0 lt
  · have := fits_le hf b
    unfold Batch.width at hc
    have lt : c - (7 + 3 * b.signers.length) < 2 * G.C.P.L - 2 := by omega
    refine .inr ⟨_, lt, by omega, fun s v => ?_⟩
    rw [part, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ticketPart_length]; omega), ticketPart_length, treePart,
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simpa using lt)]
    rfl

theorem share_get {m} (x pad : Vector G.K m) (r : Vector (Vector G.K m) (G.t - 1)) (i : G.Party) (n) (h : n < m) :
    (G.plus (G.shareOf x r i) pad)[n] = x[n] + (GF.sumOver fun d : Fin (G.t - 1) => r[d][n] * G.point i ^ (d.val + 1)) + pad[n] := by
  simp only [Group.plus, Group.shareOf, Vector.getElem_zipWith, Vector.getElem_ofFn]
  rfl

theorem part_share (hf : Fits G.C) {b : Batch G} (nd : b.signers.Nodup) {c} (hc : c < b.width) (x s : G.Ticket) (y v : G.Nodes)
    (rs : Vector G.Ticket (G.t - 1)) (rk : Vector G.Nodes (G.t - 1)) (i : G.Party) :
    part b (G.plus (G.shareOf x rs i) s) (G.plus (G.shareOf y rk i) v) c =
      part b x y c + (GF.sumOver fun d : Fin (G.t - 1) => part b rs[d] rk[d] c * G.point i ^ (d.val + 1)) + part b s v c := by
  obtain ⟨n, h, -, e⟩ | ⟨n, h, -, e⟩ := part_cases hf nd hc <;> simp only [e] <;> exact share_get ..

theorem ticket_eq (R : Presigning G) {j} {coins : Vector G.Coins G.n} (h : ∀ i ∈ R.batch.signers, Holds R j i coins[i]) :
    R.ticket j = ticketPart R.batch (G.ticket (R.presig j).a coins) := by
  rw [Presigning.ticket, ticketPart, ticketEntries, List.map_append, List.map_flatMap]
  generalize (R.presig j).a = a
  congr 1
  · refine List.ext_getElem (by simp) fun n h _ => ?_
    have h : n < 7 := by simpa using h
    rw [List.getElem_map, List.getElem_range, vget _ _ (by omega), Group.ticket,
      Vector.getElem_append_left (by omega), Vector.getElem_append_left (by omega), Vector.getElem_append_left h]
    rfl
  refine flatMap_congr fun i hi => ?_
  have e : [7 + i.val, 7 + G.n + i.val, 7 + G.n + G.n + i.val].map ((G.ticket a coins).getD · 0) =
      [G.mac coins[i] a 0, coins[i].δ[7], coins[i].δ[8]] := by
    exact (append_get a _ _ _ 0 i).trans (by simp)
  have m0 : G.C.mu0 0 = 0 := congrArg GF.mk (by simp)
  have m1 : G.C.mu1 0 = 0 := congrArg GF.mk (by simp)
  rw [e, (h i hi).β, (h i hi).δ 7 (by decide), (h i hi).δ 8 (by decide), Group.mac, m0, m1]
  simp only [Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.add_zero, fun c : Fin 7 => (h i hi).δ c (by omega)]
  rfl

def blobOf (b : Batch G) (pre : G.C.Presig) (coins : Vector G.Coins G.n) (rs : Vector G.Ticket (G.t - 1)) (rk : Vector G.Nodes (G.t - 1)) :
    G.Blob :=
  ⟨pre.pub, b.signers.map fun i => G.plus (G.shareOf (G.ticket pre.a coins) rs i) coins[i].s,
    b.signers.map fun i => G.plus (G.shareOf (b.code.encode (G.nodesOf pre)) rk i) coins[i].pad⟩

theorem map_idxOf {l : List G.Party} {i} (f : G.Party → α) (z) (h : i ∈ l) : (l.map f).getD (l.idxOf i) z = f i := by
  simp [List.idxOf_lt_length_iff.2 h]

theorem normal_alg {m} (x a p u v : GF m) : x + a + p + (u + (a + v)) = x + (u + v) + p := by
  have := GF.add_self a; grind

theorem maskedShares_eq {D : Scenario} (hD : D.Standard) (R : Presigning D.G) (hb : Facts R.batch) {j}
    {coins : Vector D.G.Coins D.G.n} {rs : Vector D.G.Ticket (D.G.t - 1)} {rk : Vector D.G.Nodes (D.G.t - 1)}
    (h : ∀ i ∈ R.batch.signers, Holds R j i coins[i])
    (hc : ∀ (d : Fin (D.G.t - 1)) c, c < R.batch.width → R.slope j d c = part R.batch rs[d] rk[d] c) :
    D.maskedShares R.batch (blobOf R.batch (R.presig j) coins rs rk) = R.maskedShares j := by
  have ⟨lam, hf⟩ := standard hD
  have : GF.IsField D.G.C.P.lam := lam ▸ inferInstance
  have hn : D.G.n < 2 ^ D.G.C.P.lam := lam ▸ hD.2.2.1
  have of (i) (hi : i ∈ R.batch.signers) (c) (lt : c < R.batch.width) :
      (ticketPart R.batch ((blobOf R.batch (R.presig j) coins rs rk).s.getD (R.batch.signers.idxOf i) default) ++
        treePart R.batch ((blobOf R.batch (R.presig j) coins rs rk).k.getD (R.batch.signers.idxOf i) default)).getD c 0 =
      R.secret j c + (GF.sumOver fun d : Fin (D.G.t - 1) => R.slope j d c * D.G.point i ^ (d.val + 1)) + R.pad j i c := by
    simp only [blobOf, map_idxOf _ _ hi, hc _ c lt]
    rw [(h i hi).pad c lt, Presigning.secret, ticket_eq R h]
    exact part_share hf hb.signers lt ..
  refine flatMap_congr fun i hi => List.map_congr_left fun c lt => ?_
  rw [List.mem_range] at lt
  dsimp only
  rw [of i (Batch.receivers_sub hi) c lt, Presigning.offset]
  split
  · rw [Batch.spread_congr hb.enough (z := fun h => R.secret j c + ((GF.sumOver fun d : Fin (D.G.t - 1) =>
        R.slope j d c * D.G.point h ^ (d.val + 1)) + R.pad j h c)) fun h hh => by rw [of h hh c lt, GF.add_assoc],
      Batch.spread_add, Batch.spread_add, Batch.spread_add, Batch.spread_poly hn hb.signers hb.enough]
    exact normal_alg ..
  · rfl

theorem holds_sessionInput {D : Scenario} (hf : Fits D.G.C) (R : Presigning D.G) (nd : R.batch.signers.Nodup) {i j x}
    (hj : j < R.batch.size) (hx : ∀ c, c < R.batch.inputAt R.batch.size → R.input i c = x c) :
    Holds R j i (D.sessionInput R.batch x j) := by
  refine ⟨fun n h => ?_, hx _ (inputAt_lt _ hj (by omega)), fun c hc => ?_⟩
  · simp only [Scenario.sessionInput, Vector.getElem_ofFn]; exact hx _ (inputAt_lt _ hj (by omega))
  obtain ⟨n, h, k, e⟩ | ⟨n, h, k, e⟩ := part_cases hf nd hc <;> refine Eq.trans ?_ (e _ _).symm <;>
    simp only [Scenario.sessionInput, Vector.getElem_ofFn, k] <;> exact hx _ (inputAt_lt _ hj (by omega))

/-! ## The coins -/

/-- What the static game draws for a session: r, iv_pre, the coefficients and p. -/
abbrev Draw (G : Group) := G.C.Key × BitVec 128 × Vector G.Ticket (G.t - 1) × Vector G.Nodes (G.t - 1) × Vector G.K 7

def slopes (b : Batch G) (l : List (G.Ticket × G.Nodes)) : List G.K := l.flatMap fun x => ticketPart b x.1 ++ treePart b x.2

def coinList (b : Batch G) (z : Draw G) : List G.K :=
  ⟨z.1⟩ :: ⟨z.2.1.setWidth _⟩ :: (z.2.2.2.2.toList ++ slopes b (z.2.2.1.zip z.2.2.2.1).toList)

theorem reg_zip [Enum α] [Enum β] {m} : Reg fun x : Vector α m × Vector β m => x.1.zip x.2 :=
  Reg.of_bij (fun x y h => Prod.ext
      (Vector.ext fun i hi => by have := congrArg (·[i].1) h; simpa using this)
      (Vector.ext fun i hi => by have := congrArg (·[i].2) h; simpa using this))
    fun v => ⟨(v.map (·.1), v.map (·.2)), Vector.ext fun i hi => by simp⟩

theorem mean_parts (hf : Fits G.C) {b : Batch G} (nd : b.signers.Nodup) (F : List G.K → Rat) :
    mean b.width F = avg fun x : G.Ticket × G.Nodes => F (ticketPart b x.1 ++ treePart b x.2) := by
  rw [show b.width = (ticketEntries b).length + b.treeWidth by rw [entries_length, Batch.width], avg_prod]
  simp only [mean_add, mean_select (entries_nodup nd) (entries_lt b) (0 : G.K), mean_take (fits_le hf b)]
  rfl

theorem mean_coinList (lam : G.C.P.lam = 128) (hf : Fits G.C) {b : Batch G} (nd : b.signers.Nodup) (F : List G.K → Rat) :
    mean (9 + (G.t - 1) * b.width) F = avg fun z : Draw G => F (coinList b z) := by
  rw [show 9 + (G.t - 1) * b.width = 7 + b.width * (G.t - 1) + 1 + 1 by rw [Nat.mul_comm]; omega, mean, ← Reg.gf_mk, avg_prod]
  refine avg_congr fun r => ?_
  rw [mean, ← Reg.gf_mk.comp (Reg.setWidth (Nat.le_of_eq lam)), avg_prod]
  refine avg_congr fun iv => ?_
  rw [mean_add, mean_vec]
  simp only [mean_flatMap (mean_parts hf nd), mean_vec]
  rw [avg_comm, ← reg_zip, avg_prod, avg_prod]
  refine avg_congr fun rs => ?_
  rw [avg_prod]
  rfl

theorem mean_coins (lam : G.C.P.lam = 128) (hf : Fits G.C) {b : Batch G} (nd : b.signers.Nodup) (F : (Nat → G.K) → Rat) :
    (avg fun x : BitVec (G.C.P.lam * b.coinAt b.size) => F (element G.C x)) =
      avg fun ω : G.K => mean b.size fun zs => F ((ω :: zs.flatMap (coinList b)).getD · 0) := by
  rw [mean_elements, Batch.coinAt, Nat.add_comm 1, mean]
  simp only [mean_flatMap (mean_coinList lam hf nd)]

theorem read_coins (lam : G.C.P.lam = 128) (hf : Fits G.C) (R : Presigning G) {ω} {z : Nat → Draw G}
    (h : ∀ n, R.coin n = (ω :: ((range R.batch.size).map z).flatMap (coinList R.batch)).getD n 0) {j} (hj : j < R.batch.size) :
    R.root j = (z j).1 ∧ R.ivpre j = (z j).2.1 ∧ R.p j = (z j).2.2.2.2 ∧
      ∀ (d : Fin (G.t - 1)) c, c < R.batch.width → R.slope j d c = part R.batch (z j).2.2.1[d] (z j).2.2.2.1[d] c := by
  have pl (x : G.Ticket × G.Nodes) := parts_length hf R.batch x.1 x.2
  have len (j) : (coinList R.batch (z j)).length = 9 + (G.t - 1) * R.batch.width := by
    rw [coinList, List.length_cons, List.length_cons, List.length_append, slopes, Rep3.E2E.Parse.length_flatMap pl, Vector.length_toList,
      Vector.length_toList, Nat.mul_comm]; omega
  have e (c) (hc : c < 9 + (G.t - 1) * R.batch.width) : R.coin (R.batch.coinAt j + c) = (coinList R.batch (z j)).getD c 0 := by
    rw [h, List.flatMap_map]
    exact (((At.refl ([ω] ++ _)).right (k := 1) rfl).each len hj).getD 0 (by rwa [len])
  refine ⟨congrArg GF.val (e 0 (by omega)), ?_, Vector.ext fun c hc => ?_, fun d c hc => ?_⟩
  · rw [Presigning.ivpre, e 1 (by omega)]
    show ((z j).2.1.setWidth G.C.P.lam).setWidth 128 = _
    generalize (z j).2.1 = x
    rw [lam]; simp
  · rw [Presigning.p, Vector.getElem_ofFn, e _ (by show 2 + c < _; omega), Nat.add_comm, coinList, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hc)]
    simp [hc]
  · have h1 := Nat.mul_le_mul_left R.batch.width (show d.val + 1 ≤ G.t - 1 from d.isLt)
    rw [Nat.mul_succ, Nat.mul_comm _ (G.t - 1)] at h1
    rw [Presigning.slope, e _ (by omega), show 9 + (R.batch.width * d + c) = 0 + 7 + R.batch.width * d + c + 1 + 1 by omega, coinList,
      List.getD_cons_succ, List.getD_cons_succ]
    have := (((At.refl ((z j).2.2.2.2.toList ++ slopes R.batch ((z j).2.2.1.zip (z j).2.2.2.1).toList)).right Vector.length_toList).flatMap
      pl d (by simp)).getD 0 (c := c) (by rwa [pl])
    rw [this]; simp [part]

end Faest.Shamir.E2E.Batching
