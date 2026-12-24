import Rep3.Spec.RealSanity
import Rep3.EndToEnd.Parse
import Potluck.Checks.Main
/-! The honest coordinator's arithmetic, on the bits that presigning opens. -/
namespace Faest.Rep3.E2E.Sanity
open List (range)
open Parse (At Holds Fits)
open Checks (total_congr total_add total_mul add_twice vgetD)
variable {C : Ctx}

structure Fine (C : Ctx) : Prop where
  ok : C.OK
  big : 3 < 2 ^ C.P.lam
  fits : Fits C

theorem fine {D : Scenario} (h : D.Standard) (hT : D.C.TablesOK) : Fine D.C := by
  refine ⟨?_, by rw [(Parse.standard h).1]; decide, (Parse.standard h).2⟩
  obtain ⟨s, T, b, e, -⟩ := h
  rw [e] at hT ⊢; exact faest_OK s T b hT

theorem Fine.interp (h : Fine C) : Checks.Interp (trio C) := Checks.interp (G := trio C) h.ok (Nat.le_succ 1) h.big

theorem batch_facts (b : Batch) : b.first.toList.Nodup ∧ (∀ p : Fin 2, b.first[p] ∈ b.signers) ∧ ∀ i ∈ b.signers, i ∉ b.signers.tail → i = b.first[0] := by
  suffices ∀ a, let b : Batch := ⟨a, 0, false, false, false⟩
    b.first.toList.Nodup ∧ (∀ p : Fin 2, b.first[p] ∈ b.signers) ∧ ∀ i ∈ b.signers, i ∉ b.signers.tail → i = b.first[0] from this b.absent
  intro a
  rcases a with _ | a
  · decide
  · revert a; decide

theorem Fine.line (h : Fine C) (x r : C.K) {l : List Party} (hl : l.Nodup) (h2 : 2 ≤ l.length) :
    Checks.total l (fun i => (trio C).weight l i * (x + r * (trio C).point i)) = x := by
  refine (total_congr fun i _ => ?_).trans (h.interp #v[x] #v[#v[r]] l hl h2 0 (by decide))
  rw [Group.shareOf, Vector.getElem_ofFn]
  show _ = _ * (x + (r * (1 * (trio C).point i) + 0))
  rw [GF.add_zero, GF.one_mul]

variable (R : Presigning C)

theorem masked_eq (h : Fine C) (h0 : R.keyCheck = 0) (nonce) {j i c} (hj : j < R.batch.size) (hi : i ∈ R.batch.signers) (hc : c < R.batch.width C) :
    masked C ⟨R.batch, nonce, j⟩ R.opened i c = R.secret j c + R.slope j c * (trio C).point i + R.pad j i c := by
  unfold masked; dsimp only
  have ms (j) : R.maskedShares j = _ := Presigning.maskedShares.eq_1 R j
  generalize hw : (if R.batch.normal = true then R.batch.signers.tail else R.batch.signers) = who at ms ⊢
  split
  next m =>
    have len (j) : (R.maskedShares j).length = R.batch.width C * who.length := by rw [ms]; exact Parse.length_flatMap (by simp)
    have lenb (j) : (bitsK (R.maskedShares j)).length = R.batch.width C * who.length * C.P.lam := by rw [bitsK_length, len]
    obtain ⟨p, e⟩ : ∃ p, R.opened = p ++ (range R.batch.size).flatMap fun j => bitsK (R.maskedShares j) := by
      simp only [Presigning.opened, h0, ne_eq, not_true_eq_false, ite_false, ← List.append_assoc]; exact ⟨_, rfl⟩
    have a : At R.opened (R.opened.length - R.batch.width C * who.length * C.P.lam * R.batch.size)
        ((range R.batch.size).flatMap fun j => bitsK (R.maskedShares j)) :=
      ⟨p, [], by rw [List.append_nil]; exact e, by rw [e, List.length_append, Parse.each_length lenb]; omega⟩
    have lt := List.idxOf_lt_length_of_mem m
    have := Nat.mul_le_mul_left (R.batch.width C) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at this
    rw [(a.each lenb hj).sliceK _ (by rw [len]; omega), List.getElem_eq_getD 0, ms,
      (((At.refl _).flatMap (k := R.batch.width C) (by simp) _ lt).cast (Nat.zero_add _)).getD 0 (by simpa using hc)]
    simp [hc]
  next m =>
    split at hw
    next n =>
      have := h.ok.field
      rw [Presigning.slope, ite_eq_left n, ← (batch_facts R.batch).2.2 i hi (hw ▸ m), GF.mul_assoc, GF.mul_comm _ ((trio C).point i),
        GF.mul_inverse (Thr.Shamir.point_ne_zero (G := trio C) h.big i), GF.mul_one, ← GF.add_assoc, add_twice, GF.add_self]
    next => exact absurd (hw ▸ hi) m

theorem unmask (h : Fine C) (h0 : R.keyCheck = 0) (nonce) {j} (hj : j < R.batch.size) {l : List Party}
    (hl : l.Nodup ∧ 2 ≤ l.length ∧ ∀ i ∈ l, i ∈ R.batch.signers) {c} (hc : c < R.batch.width C) :
    Checks.total l (fun i => (trio C).weight l i * (masked C ⟨R.batch, nonce, j⟩ R.opened i c + R.pad j i c)) = R.secret j c :=
  (total_congr fun i hi => by rw [masked_eq R h h0 nonce hj (hl.2.2 i hi) hc, add_twice]).trans (h.line _ (R.slope j c) hl.1 hl.2.1)

theorem unmask_value (h : Fine C) (h0 : R.keyCheck = 0) (nonce) {j} (hj : j < R.batch.size) {l : List Party}
    (hl : l.Nodup ∧ 2 ≤ l.length ∧ ∀ i ∈ l, i ∈ R.batch.signers) (mu) {c} (hc : c < 7 + R.batch.signers.length) :
    Checks.total l (fun i => (trio C).weight l i * valueAt C mu (R.pad j i) c +
      (trio C).weight l i * valueAt C mu (masked C ⟨R.batch, nonce, j⟩ R.opened i) c) = valueAt C mu (R.secret j) c := by
  have u (c) (hc : c < 7 + 3 * R.batch.signers.length) := unmask R h h0 nonce hj hl (c := c) (Nat.lt_add_right _ hc)
  unfold valueAt
  split
  · rw [← u c (by omega)]; exact total_congr fun i _ => by rw [GF.mul_add, GF.add_comm]
  · rw [← u _ (by omega), ← u (_ + 1) (by omega), ← u (_ + 2) (by omega), ← total_mul, ← total_mul, ← total_add, ← total_add]
    have alg {m} (w u v a b c a' b' c' : GF m) : w * (a' + (u * b' + v * c')) + w * (a + (u * b + v * c)) =
      w * (a + a') + (u * (w * (b + b')) + v * (w * (c + c'))) := by clear hl hc h0 hj; grind
    exact total_congr fun i _ => alg ..

/-- The entries of a ticket followed by a tree. -/
theorem layout {S : List Party} {p rest : List C.K} {f : Party → List C.K} (hp : p.length = 7) (hf : ∀ i, (f i).length = 3) :
    (∀ c, c < 7 → (p ++ S.flatMap f ++ rest).getD c 0 = p.getD c 0) ∧
    (∀ x ∈ S, ∀ t, t < 3 → (p ++ S.flatMap f ++ rest).getD (7 + 3 * S.idxOf x + t) 0 = (f x).getD t 0) ∧
    ∀ c, c < rest.length → (p ++ S.flatMap f ++ rest).getD (7 + 3 * S.length + c) 0 = rest.getD c 0 := by
  have a := At.refl (p ++ S.flatMap f ++ rest)
  refine ⟨fun c h => ?_, fun x hx t h => ?_, fun c h => ?_⟩
  · rw [← a.left.left.getD 0 (hp ▸ h), Nat.zero_add]
  · rw [((a.left.right hp).flatMap hf _ (List.idxOf_lt_length_of_mem hx)).getD 0 (by rw [hf]; exact h), List.getElem_idxOf]
  · exact ((a.right rfl).cast (by rw [Nat.zero_add, List.length_append, hp, Parse.length_flatMap hf])).getD 0 h

theorem ticketPart_eq (b : Batch) (s : (trio C).Ticket) : ticketPart b s = (range 7).map (s.getD · 0) ++
    b.signers.flatMap fun i : Party => [s.getD (7 + i.val) 0, s.getD (10 + i.val) 0, s.getD (13 + i.val) 0] := by
  rw [ticketPart, ticketEntries, List.map_append, List.map_flatMap]; rfl

theorem valueAt_mac (mu) (T : Nat → C.K) (n) :
    valueAt C mu T (7 + n) = T (7 + 3 * n + 0) + (C.mu0 mu * T (7 + 3 * n + 1) + C.mu1 mu * T (7 + 3 * n + 2)) := by
  rw [valueAt, ite_eq_right (by omega), Nat.add_sub_cancel_left]; rfl

/-- Entry `n` of an answer to Round 1 is entry `e` of a word. -/
def Entry (j n : Nat) : Prop := n < 7 + R.batch.signers.length ∧ ∃ (e : Nat) (he : e < 7 + 3),
  (∀ y : (trio C).Word, (wordPart R.batch y).getD n 0 = y[e]) ∧
  ∀ i c mu, Holds R j i c → ((trio C).eval c.s mu)[e] = valueAt C mu (R.pad j i) n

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
        [c.s.getD (7 + x.val) 0, c.s.getD (10 + x.val) 0, c.s.getD (13 + x.val) 0].getD t 0 := by
      rw [H.pad _ (by unfold Batch.width; omega), ticketPart_eq, (layout rfl fun _ => rfl).2.1 x h t ht]
    rw [valueAt_mac, e 0 (by omega), e 1 (by omega), e 2 (by omega), Group.eval, Vector.getElem_ofFn, ite_eq_right (by simp)]
    simp only [← vgetD c.s _ 0, show 7 + x.val + 3 = 10 + x.val by omega, show 10 + x.val + 3 = 13 + x.val by omega]
    rfl

theorem secret_layout (j) :
    (∀ c, c < 7 → R.secret j c = (R.presig j).a.toList.getD c 0) ∧
    (∀ i ∈ R.batch.signers, ∀ t, t < 3 → R.secret j (7 + 3 * R.batch.signers.idxOf i + t) =
      [R.β j i + GF.sumOver fun c : Fin 7 => R.δ j i c * (R.presig j).a[c], R.δ j i 7, R.δ j i 8].getD t 0) ∧
    ∀ c, c < (R.tree j).length → R.secret j (7 + 3 * R.batch.signers.length + c) = (R.tree j).getD c 0 :=
  layout Vector.length_toList fun _ => rfl

theorem value_a (j mu) {n} (h : n < 7) : valueAt C mu (R.secret j) n = (R.presig j).a[n] := by
  rw [valueAt, ite_eq_left h, (secret_layout R j).1 n h]; simp [h]

theorem value_mac (mu) {j i c} (h : i ∈ R.batch.signers) (H : Holds R j i c) :
    valueAt C mu (R.secret j) (7 + R.batch.signers.idxOf i) = (trio C).mac c (R.presig j).a mu := by
  have e := (secret_layout R j).2.1 i h
  rw [valueAt_mac, e 0 (by omega), e 1 (by omega), e 2 (by omega), H.β, H.δ 7 (by omega), H.δ 8 (by omega), ← GF.add_assoc,
    GF.mul_comm (C.mu0 mu), GF.mul_comm (C.mu1 mu)]
  simp only [fun n : Fin 7 => H.δ n (by omega)]
  rfl

theorem round1_sum (h : Fine C) (h0 : R.keyCheck = 0) (nonce) {j} (hj : j < R.batch.size) {Q : (trio C).Quorum}
    (hQ : 2 ≤ ((trio C).members Q).length ∧ ∀ i ∈ (trio C).members Q, i ∈ R.batch.signers) (mu) {c : Party → (trio C).Coins}
    (H : ∀ i ∈ R.batch.signers, Holds R j i (c i)) {M : Party → Party → (trio C).Word} (hM : ∀ i j, M i j = M j i) {n} (hn : Entry R j n) :
    Checks.total ((trio C).members Q) (fun i =>
      (wordPart R.batch ((trio C).round1 (c i) i Q mu ((((trio C).members Q).filter (· ≠ i)).map (M i)))).getD n 0 +
      (trio C).weight ((trio C).members Q) i * valueAt C mu (masked C ⟨R.batch, nonce, j⟩ R.opened i) n) = valueAt C mu (R.secret j) n := by
  obtain ⟨lt, e, he, h1, h2⟩ := hn
  rw [← unmask_value R h h0 nonce hj ⟨Checks.members_nodup Q, hQ⟩ mu lt]
  refine Eq.trans ?_ (GF.zero_add _)
  conv => rhs; rw [← Checks.total_symm ((trio C).members Q) (g := fun i o => if decide (o ≠ i) then (M i o)[e] else 0)
    (fun i o => by simp only [hM i o, ne_comm (a := o)]) (by simp), ← total_add]
  refine total_congr fun i hi => ?_
  rw [h1, Checks.round1_get, h2 i _ _ (H i (hQ.2 i hi)), Checks.total_map, Checks.total_filter, GF.add_assoc]

theorem round2_sum (h : Fine C) (h0 : R.keyCheck = 0) (ht : R.batch.compact = false) (nonce) {j} (hj : j < R.batch.size) {l : List Party}
    (hl : l.Nodup ∧ 2 ≤ l.length ∧ ∀ i ∈ l, i ∈ R.batch.signers) {c : Party → (trio C).Coins}
    (H : ∀ i ∈ R.batch.signers, Holds R j i (c i)) (ch3 : C.Key) :
    ((C.revealed (ch3.setWidth _)).zipIdx.map fun x => GF.val <| Checks.total l fun i => (trio C).weight l i *
      (masked C ⟨R.batch, nonce, j⟩ R.opened i (7 + 3 * R.batch.signers.length + (x.1 - 1)) + ((trio C).select (c i).pad ch3).getD x.2 0)) =
    (C.revealed (ch3.setWidth _)).map fun α => (R.presig j).keys.getD α 0 := by
  refine List.ext_getElem (by simp) fun n _ hn => ?_
  rw [List.length_map] at hn
  obtain ⟨a0, a1, -⟩ := (Ctx.mem_revealed _ _).1 (List.getElem_mem hn)
  have sel (v : (trio C).Nodes) : ((trio C).select v ch3).getD n 0 = v.getD ((C.revealed (ch3.setWidth _))[n] - 1) 0 := by
    simp [Group.select, hn]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, sel]
  generalize (C.revealed (ch3.setWidth _))[n] = α at a0 a1
  have lt : α - 1 < 2 * C.P.L - 2 := by omega
  have tw : R.batch.treeWidth C = 2 * C.P.L - 2 := by simp [Batch.treeWidth, ht]
  have tp (v : (trio C).Nodes) : α - 1 < (treePart R.batch v).length ∧ (treePart R.batch v).getD (α - 1) 0 = v.getD (α - 1) 0 := by
    rw [vgetD v lt]; simp [treePart, tw, lt]
  have tr : R.tree j = treePart R.batch ((trio C).nodesOf (R.presig j)) := by simp only [Presigning.tree, Batch.code, ht]; rfl
  have w : 7 + 3 * R.batch.signers.length + (α - 1) < R.batch.width C := by unfold Batch.width; omega
  rw [(total_congr fun i hi => ?_).trans (unmask R h h0 nonce hj hl w)]
  · rw [(secret_layout R j).2.2 _ (tr ▸ (tp _).1), tr, (tp _).2, vgetD _ lt]
    simp only [Group.nodesOf, Vector.getElem_ofFn, Nat.sub_add_cancel a0]
  · rw [(H i (hl.2.2 i hi)).pad _ w, ticketPart_eq, (layout rfl fun _ => rfl).2.2 _ (tp _).1, (tp _).2]

/-! ## Signatures verify under a fixed hash -/

theorem evalIn_graph {m α} (H : Query → BitVec m) {p : Prog (RO m) α} (hp : NoCoin p) {l : List Query} (h : ∀ q ∈ Checks.asked H p, q ∈ l) :
    evalIn (l.map fun q => (q, H q)) p = some (withHash H p) := by
  induction p with
  | pure a => rfl
  | unif => exact hp.elim
  | query q k ih => rw [evalIn, Checks.lookup_graph H (h q (.head _))]; exact ih _ (hp _) fun x e => h x (.tail _ e)

theorem withHash_of {m α} (H : Query → BitVec m) {p : Prog (RO m) α} {a} {l : List Query} (h : ∀ q ∈ Checks.asked H p, q ∈ l)
    (e : evalIn (l.map fun q => (q, H q)) p = some a) : withHash H p = a := by
  induction p with
  | pure a => exact Option.some.inj e
  | unif => cases e
  | query q k ih => rw [evalIn, Checks.lookup_graph H (h q (.head _))] at e; exact ih _ (fun x e => h x (.tail _ e)) e

theorem withHash_bind {m α β} (H : Query → BitVec m) (p : Prog (RO m) α) (f : α → Prog (RO m) β) :
    withHash H (p.bind f) = withHash H (f (withHash H p)) := by simp only [withHash_eq, Thr.val_bind]

theorem Fine.verify (h : Fine C) {H k pk r iv msg σ} (hk : C.validKey pk k = true)
    (e : withHash H (C.finish (withHash H (C.preSign k pk r iv)) (withHash H (C.digest pk msg))) = some σ) :
    withHash H (C.verifyBits' pk msg σ.toBits) = true := by
  obtain ⟨l, a, b, c, d⟩ := (fun a b c d => ⟨a ++ b ++ c ++ d, by simp +contextual⟩ : ∀ a b c d : List Query, ∃ l : List Query,
    (∀ q ∈ a, q ∈ l) ∧ (∀ q ∈ b, q ∈ l) ∧ (∀ q ∈ c, q ∈ l) ∧ ∀ q ∈ d, q ∈ l)
    (Checks.asked H (C.digest pk msg)) (Checks.asked H (C.preSign k pk r iv))
    (Checks.asked H (C.finish (withHash H (C.preSign k pk r iv)) (withHash H (C.digest pk msg)))) (Checks.asked H (C.verify' pk msg σ))
  rw [Checks.verifyBits_toBits]
  exact withHash_of H d (Checks.finish_verify h.ok hk (evalIn_graph H (Thr.noCoin_digest C pk msg) a)
    (evalIn_graph H (Checks.noCoin_pre k pk r iv) b) ((evalIn_graph H (Checks.noCoin_fin _ _) c).trans (congrArg some e)))

end Faest.Rep3.E2E.Sanity
