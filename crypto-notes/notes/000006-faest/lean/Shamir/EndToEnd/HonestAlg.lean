import Shamir.Spec.HonestRun
import Shamir.EndToEnd.Parse
import Shamir.EndToEnd.Normal
import Rep3.EndToEnd.SanityAlg
/-! The honest coordinator's arithmetic, on the bits that presigning opens. -/
namespace Faest.Shamir.E2E.Honest
open List (range)
open Rep3.E2E.Parse (At Fits)
open Rep3.E2E.Sanity (valueAt valueAt_mac)
open Parse (Holds)
open Checks (total_congr total_add total_mul add_twice vgetD)
variable {G : Group}

structure Fine (G : Group) : Prop where
  ok : G.C.OK
  lam : G.C.P.lam = 128
  fits : Fits G.C
  interp : Checks.Interp G
  pos : 1 ≤ G.t
  few : G.n < 2 ^ G.C.P.lam

theorem Fine.line (h : Fine G) (x : G.K) (r : Fin (G.t - 1) → G.K) {l : List G.Party} (hl : l.Nodup) (h2 : G.t ≤ l.length) :
    Checks.total l (fun i => G.weight l i * (x + GF.sumOver fun d : Fin (G.t - 1) => r d * G.point i ^ (d.val + 1))) = x := by
  refine (total_congr fun i _ => ?_).trans (h.interp #v[x] (Vector.ofFn fun d => #v[r d]) l hl h2 0 (by decide))
  rw [Group.shareOf, Vector.getElem_ofFn]
  simp

theorem layout {C : Ctx} {n : Nat} {S : List (Fin n)} {p rest : List C.K} {f : Fin n → List C.K} (hp : p.length = 7) (hf : ∀ i, (f i).length = 3) :
    (∀ c, c < 7 → (p ++ S.flatMap f ++ rest).getD c 0 = p.getD c 0) ∧
    (∀ x ∈ S, ∀ t, t < 3 → (p ++ S.flatMap f ++ rest).getD (7 + 3 * S.idxOf x + t) 0 = (f x).getD t 0) ∧
    ∀ c, c < rest.length → (p ++ S.flatMap f ++ rest).getD (7 + 3 * S.length + c) 0 = rest.getD c 0 := by
  have a := At.refl (p ++ S.flatMap f ++ rest)
  refine ⟨fun c h => ?_, fun x hx t h => ?_, fun c h => ?_⟩
  · rw [← a.left.left.getD 0 (hp ▸ h), Nat.zero_add]
  · rw [((a.left.right hp).flatMap hf _ (List.idxOf_lt_length_of_mem hx)).getD 0 (by rw [hf]; exact h), List.getElem_idxOf]
  · exact ((a.right rfl).cast (by rw [Nat.zero_add, List.length_append, hp, Rep3.E2E.Parse.length_flatMap hf])).getD 0 h

variable (R : Presigning G)

def Signers : Prop := R.batch.signers.Nodup ∧ G.t ≤ R.batch.signers.length

theorem masked_of (h0 : R.keyCheck = 0) (nonce) {j i c} (hj : j < R.batch.size) (hi : i ∈ R.batch.receivers) (hc : c < R.batch.width) :
    masked ⟨R.batch, nonce, j⟩ R.opened i c =
      R.secret j c + R.offset j (R.secret j c) i c + R.pad j i c := by
  unfold masked; dsimp only; rw [ite_eq_left hi]
  have ms (j) : R.maskedShares j = _ := Presigning.maskedShares.eq_1 R j
  have len (j) : (R.maskedShares j).length = R.batch.width * R.batch.receivers.length := by
    rw [ms]; exact Rep3.E2E.Parse.length_flatMap (by simp)
  have lenb (j) : (bitsK (R.maskedShares j)).length = R.batch.width * R.batch.receivers.length * G.C.P.lam := by rw [bitsK_length, len]
  obtain ⟨p, e⟩ : ∃ p, R.opened = p ++ (range R.batch.size).flatMap fun j => bitsK (R.maskedShares j) := by
    simp only [Presigning.opened, h0, ne_eq, not_true_eq_false, ite_false, ← List.append_assoc]; exact ⟨_, rfl⟩
  have a : At R.opened (R.opened.length - R.batch.width * R.batch.receivers.length * G.C.P.lam * R.batch.size)
      ((range R.batch.size).flatMap fun j => bitsK (R.maskedShares j)) :=
    ⟨p, [], by rw [List.append_nil]; exact e, by rw [e, List.length_append, Rep3.E2E.Parse.each_length lenb]; omega⟩
  have lt := List.idxOf_lt_length_of_mem hi
  have := Nat.mul_le_mul_left R.batch.width (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at this
  rw [(a.each lenb hj).sliceK _ (by rw [len]; omega), List.getElem_eq_getD 0, ms,
    (((At.refl _).flatMap (k := R.batch.width) (by simp) _ lt).cast (Nat.zero_add _)).getD 0 (by simpa using hc)]
  simp [hc]

theorem masked_eq (h : Fine G) (hb : Signers R) (h0 : R.keyCheck = 0) (nonce) {j i c} (hj : j < R.batch.size) (hi : i ∈ R.batch.signers)
    (hc : c < R.batch.width) :
    masked ⟨R.batch, nonce, j⟩ R.opened i c = R.secret j c + R.offset j (R.secret j c) i c + R.pad j i c := by
  by_cases r : i ∈ R.batch.receivers
  · exact masked_of R h0 nonce hj r hc
  have : GF.IsField G.C.P.lam := h.lam ▸ inferInstance
  obtain ⟨e, p, rfl⟩ := Batch.of_not_receiver hb.2 hi r
  rw [masked, ite_eq_right r, Presigning.offset, ite_eq_left e, Batch.spread_head h.few hb.1 hb.2, GF.add_assoc, add_twice, GF.add_self]

theorem unmask (h : Fine G) (hb : Signers R) (h0 : R.keyCheck = 0) (nonce) {j} (hj : j < R.batch.size) {l : List G.Party}
    (hl : l.Nodup ∧ G.t ≤ l.length ∧ ∀ i ∈ l, i ∈ R.batch.signers) {c} (hc : c < R.batch.width) :
    Checks.total l (fun i => G.weight l i * (masked ⟨R.batch, nonce, j⟩ R.opened i c + R.pad j i c)) = R.secret j c := by
  have : GF.IsField G.C.P.lam := h.lam ▸ inferInstance
  obtain ⟨z, hz⟩ : ∃ z : Fin (G.t - 1) → G.K, ∀ i, R.offset j (R.secret j c) i c = GF.sumOver fun d => z d * G.point i ^ (d.val + 1) := by
    unfold Presigning.offset; split
    · exact Batch.spread_coeffs h.few hb.1 hb.2 _
    · exact ⟨_, fun _ => rfl⟩
  exact (total_congr fun i hi => by rw [masked_eq R h hb h0 nonce hj (hl.2.2 i hi) hc, add_twice, hz]).trans (h.line _ z hl.1 hl.2.1)

theorem unmask_value (h : Fine G) (hb : Signers R) (h0 : R.keyCheck = 0) (nonce) {j} (hj : j < R.batch.size) {l : List G.Party}
    (hl : l.Nodup ∧ G.t ≤ l.length ∧ ∀ i ∈ l, i ∈ R.batch.signers) (mu) {c} (hc : c < 7 + R.batch.signers.length) :
    Checks.total l (fun i => G.weight l i * valueAt G.C mu (R.pad j i) c +
      G.weight l i * valueAt G.C mu (masked ⟨R.batch, nonce, j⟩ R.opened i) c) = valueAt G.C mu (R.secret j) c := by
  have u (c) (hc : c < 7 + 3 * R.batch.signers.length) := unmask R h hb h0 nonce hj hl (c := c) (Nat.lt_add_right _ hc)
  unfold valueAt
  split
  · rw [← u c (by omega)]; exact total_congr fun i _ => by rw [GF.mul_add, GF.add_comm]
  · rw [← u _ (by omega), ← u (_ + 1) (by omega), ← u (_ + 2) (by omega), ← total_mul, ← total_mul, ← total_add, ← total_add]
    have alg {m} (w u v a b c a' b' c' : GF m) : w * (a' + (u * b' + v * c')) + w * (a + (u * b + v * c)) =
      w * (a + a') + (u * (w * (b + b')) + v * (w * (c + c'))) := by clear hl hc h0 hj; grind
    exact total_congr fun i _ => alg ..

theorem ticketPart_eq (b : Batch G) (s : G.Ticket) : ticketPart b s = (range 7).map (s.getD · 0) ++
    b.signers.flatMap fun i : G.Party => [s.getD (7 + i.val) 0, s.getD (7 + G.n + i.val) 0, s.getD (7 + G.n + G.n + i.val) 0] := by
  rw [ticketPart, ticketEntries, List.map_append, List.map_flatMap]; rfl

/-- Entry `n` of an answer to Round 1 is entry `e` of a word. -/
def Entry (j n : Nat) : Prop := n < 7 + R.batch.signers.length ∧ ∃ (e : Nat) (he : e < 7 + G.n),
  (∀ y : G.Word, (wordPart R.batch y).getD n 0 = y[e]) ∧
  ∀ i c mu, Holds R j i c → (G.eval c.s mu)[e] = valueAt G.C mu (R.pad j i) n

theorem entry_a (j) {n} (h : n < 7) : Entry R j n := by
  refine ⟨by omega, n, by omega, fun y => ?_, fun i c mu H => ?_⟩
  · rw [← vgetD y _ 0]; simp [wordPart, List.getElem?_append_left, h]
  · rw [valueAt, ite_eq_left h, H.pad n (by unfold Batch.width; omega), ticketPart_eq, (layout rfl fun _ => rfl).1 n h,
      Group.eval, Vector.getElem_ofFn, ite_eq_left h, GF.add_zero, ← vgetD c.s _ 0]
    simp [h]

theorem entry_mac (j) {x} (h : x ∈ R.batch.signers) : Entry R j (7 + R.batch.signers.idxOf x) := by
  have lt := List.idxOf_lt_length_of_mem h
  refine ⟨by omega, 7 + x.val, by omega, fun y => ?_, fun i c mu H => ?_⟩
  · rw [← vgetD y _ 0]; simp [wordPart, lt]
  · have e (t) (ht : t < 3) : R.pad j i (7 + 3 * R.batch.signers.idxOf x + t) =
        [c.s.getD (7 + x.val) 0, c.s.getD (7 + G.n + x.val) 0, c.s.getD (7 + G.n + G.n + x.val) 0].getD t 0 := by
      rw [H.pad _ (by unfold Batch.width; omega), ticketPart_eq, (layout rfl fun _ => rfl).2.1 x h t ht]
    rw [valueAt_mac, e 0 (by omega), e 1 (by omega), e 2 (by omega), Group.eval, Vector.getElem_ofFn, ite_eq_right (by simp)]
    simp only [← vgetD c.s _ 0, show 7 + x.val + G.n = 7 + G.n + x.val by omega, show 7 + G.n + x.val + G.n = 7 + G.n + G.n + x.val by omega]
    rfl

theorem secret_layout (j) :
    (∀ c, c < 7 → R.secret j c = (R.presig j).a.toList.getD c 0) ∧
    (∀ i ∈ R.batch.signers, ∀ t, t < 3 → R.secret j (7 + 3 * R.batch.signers.idxOf i + t) =
      [R.β j i + GF.sumOver fun c : Fin 7 => R.δ j i c * (R.presig j).a[c], R.δ j i 7, R.δ j i 8].getD t 0) ∧
    ∀ c, c < (R.tree j).length → R.secret j (7 + 3 * R.batch.signers.length + c) = (R.tree j).getD c 0 :=
  layout Vector.length_toList fun _ => rfl

theorem value_a (j mu) {n} (h : n < 7) : valueAt G.C mu (R.secret j) n = (R.presig j).a[n] := by
  rw [valueAt, ite_eq_left h, (secret_layout R j).1 n h]; simp [h]

theorem value_mac (mu) {j i c} (h : i ∈ R.batch.signers) (H : Holds R j i c) :
    valueAt G.C mu (R.secret j) (7 + R.batch.signers.idxOf i) = G.mac c (R.presig j).a mu := by
  have e := (secret_layout R j).2.1 i h
  rw [valueAt_mac, e 0 (by omega), e 1 (by omega), e 2 (by omega), H.β, H.δ 7 (by omega), H.δ 8 (by omega), ← GF.add_assoc,
    GF.mul_comm (G.C.mu0 mu), GF.mul_comm (G.C.mu1 mu)]
  simp only [fun n : Fin 7 => H.δ n (by omega)]
  rfl

theorem round1_sum (h : Fine G) (hb : Signers R) (h0 : R.keyCheck = 0) (nonce) {j} (hj : j < R.batch.size) {Q : G.Quorum}
    (hQ : G.t ≤ (G.members Q).length ∧ ∀ i ∈ G.members Q, i ∈ R.batch.signers) (mu) {c : G.Party → G.Coins}
    (H : ∀ i ∈ R.batch.signers, Holds R j i (c i)) {M : G.Party → G.Party → G.Word} (hM : ∀ i j, M i j = M j i) {n} (hn : Entry R j n) :
    Checks.total (G.members Q) (fun i =>
      (wordPart R.batch (G.round1 (c i) i Q mu (((G.members Q).filter (· ≠ i)).map (M i)))).getD n 0 +
      G.weight (G.members Q) i * valueAt G.C mu (masked ⟨R.batch, nonce, j⟩ R.opened i) n) = valueAt G.C mu (R.secret j) n := by
  obtain ⟨lt, e, he, h1, h2⟩ := hn
  rw [← unmask_value R h hb h0 nonce hj ⟨Checks.members_nodup Q, hQ⟩ mu lt]
  refine Eq.trans ?_ (GF.zero_add _)
  conv => rhs; rw [← Checks.total_symm (G.members Q) (g := fun i o => if decide (o ≠ i) then (M i o)[e] else 0)
    (fun i o => by simp only [hM i o, ne_comm (a := o)]) (by simp), ← total_add]
  refine total_congr fun i hi => ?_
  rw [h1, Checks.round1_get, h2 i _ _ (H i (hQ.2 i hi)), Checks.total_map, Checks.total_filter, GF.add_assoc]

theorem round2_sum (h : Fine G) (hb : Signers R) (h0 : R.keyCheck = 0) (ht : R.batch.compact = false) (nonce) {j} (hj : j < R.batch.size) {l : List G.Party}
    (hl : l.Nodup ∧ G.t ≤ l.length ∧ ∀ i ∈ l, i ∈ R.batch.signers) {c : G.Party → G.Coins}
    (H : ∀ i ∈ R.batch.signers, Holds R j i (c i)) (ch3 : G.C.Key) :
    ((G.C.revealed (ch3.setWidth _)).zipIdx.map fun x => GF.val <| Checks.total l fun i => G.weight l i *
      (masked ⟨R.batch, nonce, j⟩ R.opened i (7 + 3 * R.batch.signers.length + (x.1 - 1)) + (G.select (c i).pad ch3).getD x.2 0)) =
    (G.C.revealed (ch3.setWidth _)).map fun α => (R.presig j).keys.getD α 0 := by
  refine List.ext_getElem (by simp) fun n _ hn => ?_
  rw [List.length_map] at hn
  obtain ⟨a0, a1, -⟩ := (Ctx.mem_revealed _ _).1 (List.getElem_mem hn)
  have sel (v : G.Nodes) : (G.select v ch3).getD n 0 = v.getD ((G.C.revealed (ch3.setWidth _))[n] - 1) 0 := by
    simp [Group.select, hn]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, sel]
  generalize (G.C.revealed (ch3.setWidth _))[n] = α at a0 a1
  have lt : α - 1 < 2 * G.C.P.L - 2 := by omega
  have tw : R.batch.treeWidth = 2 * G.C.P.L - 2 := by simp [Batch.treeWidth, ht]
  have tp (v : G.Nodes) : α - 1 < (treePart R.batch v).length ∧ (treePart R.batch v).getD (α - 1) 0 = v.getD (α - 1) 0 := by
    rw [vgetD v lt]; simp [treePart, tw, lt]
  have tr : R.tree j = treePart R.batch (G.nodesOf (R.presig j)) := by simp only [Presigning.tree, Batch.code, ht]; rfl
  have w : 7 + 3 * R.batch.signers.length + (α - 1) < R.batch.width := by unfold Batch.width; omega
  rw [(total_congr fun i hi => ?_).trans (unmask R h hb h0 nonce hj hl w)]
  · rw [(secret_layout R j).2.2 _ (tr ▸ (tp _).1), tr, (tp _).2, vgetD _ lt]
    simp only [Group.nodesOf, Vector.getElem_ofFn, Nat.sub_add_cancel a0]
  · rw [(H i (hl.2.2 i hi)).pad _ w, ticketPart_eq, (layout rfl fun _ => rfl).2.2 _ (tp _).1, (tp _).2]

end Faest.Shamir.E2E.Honest
