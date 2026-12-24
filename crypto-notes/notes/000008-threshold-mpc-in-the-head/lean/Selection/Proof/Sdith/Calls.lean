import Selection.Proof.Seeds.Calls
import Selection.Proof.Sdith.Eval
/-! Bounds on the calls of the cipher. -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
variable {S : Sig} {α β : Type} {P : Params}

theorem atMost_each {p : S.Q → Bool} {g : α → Prog S β} (c : α → Nat) {l : List α} (h : ∀ a ∈ l, (g a).AtMost p (c a))
    (done) : (each g l done).AtMost p (l.map c).sum := by
  induction l generalizing done with
  | nil => trivial
  | cons a l ih => exact (h a (by simp)).bind fun _ => ih (fun x hx => h x (by simp [hx])) _

theorem atMost_each_const {p : S.Q → Bool} {g : α → Prog S β} {c : Nat} (l : List α) (h : ∀ a, (g a).AtMost p c)
    (done) : (each g l done).AtMost p (l.length * c) := by
  have := atMost_each (fun _ => c) (l := l) (fun a _ => h a) done
  rwa [List.map_const', List.sum_replicate_nat] at this

abbrev Costs (p : Prog (O P) α) (n : Nat) : Prop := p.AtMost (S := O P) Call.isCipher n

theorem enc_calls (k x) : Costs (enc (P := P) k x) 1 := atMost_ask (S := O P) (.enc k x)
theorem hash_calls (t x) : Costs (hash (P := P) t x) 0 := atMost_ask (S := O P) (.hash t x)

theorem encAll_calls {m} (k) (xs : Blocks 128 m) : Costs (encAll (P := P) k xs) m := by
  have := (atMost_each_const xs.toList (enc_calls (P := P) k) #[]).map
    fun ys => (Vector.ofFn fun b : Fin m => ys.getD b 0 : Blocks 128 m)
  rw [Vector.length_toList, Nat.mul_one] at this
  exact this

theorem matrix_calls (s) : Costs (matrix (P := P) s) 39712 := by
  have h (l : List Nat) : Costs (each (matrixColumn (P := P) s) l) (l.length * 4) :=
    atMost_each_const l (fun _ => by unfold matrixColumn; exact (encAll_calls _ _).map _) _
  rw [matrix_eq]
  have hl : (List.range 9928).length = 9928 := List.length_range
  generalize List.range 9928 = l at hl
  exact (h l).mono (by omega)

theorem acceptedWords_calls (s n found) : Costs (acceptedWords (P := P) s n found) n := by
  induction n generalizing found with
  | zero => trivial
  | succ n ih =>
    unfold acceptedWords
    split
    · trivial
    · exact ((enc_calls _ _).bind fun _ => ih _).mono (by omega)

theorem gen_calls : Costs (gen (P := P)) (2 ^ 26 + 39712) := by
  have h (n) (s s' : Block) : Costs ((acceptedWords (P := P) s' n []).bind fun words =>
      keyPair s fun c => words.getD c 0 % 185) (n + 39712) :=
    (acceptedWords_calls _ _ _).bind fun _ => (matrix_calls _).map _
  exact fun _ _ => h _ _ _

theorem challengeAt_calls (row ctr) : Costs (challengeAt (P := P) row ctr) (if P.cipher then 2 else 0) := by
  unfold challengeAt
  split
  · refine (hash_calls _ _).bind fun _ => (enc_calls _ _).bind (m := 1) fun _ => (enc_calls _ _).bind (m := 0) fun _ => ?_
    split
    · exact (hash_calls _ _).map _
    · trivial
  · exact (hash_calls _ _).map _

theorem search_calls (row n) : Costs (search (P := P) row n) (n * if P.cipher then 2 else 0) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ((challengeAt_calls _ _).bind (m := n * if P.cipher then 2 else 0) fun r => ?_).mono (by grind)
    cases r
    · exact ih
    · trivial

theorem sel_calls (row) : Costs (sampleChallenge (P := P) row) (if P.cipher then 2 ^ 33 else 0) :=
  (search_calls row (2 ^ 32)).mono (by split <;> omega)

/-! The tree -/

/-- The number of inner nodes below `v`. -/
def innerBelow (L v : Nat) : Nat :=
  if 0 < v ∧ v < L then 1 + innerBelow L (2 * v) + innerBelow L (2 * v + 1) else 0
termination_by L - v

def innerFrom (L a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => innerFrom L a n + innerBelow L (a + n)

theorem innerFrom_step (L a n : Nat) : innerFrom L a n ≤ min n (L - a) + innerFrom L (2 * a) (2 * n) := by
  induction n with
  | zero => simp [innerFrom]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, innerFrom, innerFrom, innerFrom, innerBelow,
      show 2 * a + 2 * n = 2 * (a + n) by omega, show 2 * a + (2 * n + 1) = 2 * (a + n) + 1 by omega]
    split <;> omega

theorem innerFrom_zero {L a : Nat} (h : L ≤ a) (n : Nat) : innerFrom L a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [innerFrom, ih, innerBelow, ite_eq_right (by omega)]

theorem innerFrom_le (L a : Nat) (ha : 0 < a) : innerFrom L a a ≤ L - a := by
  induction h : L - a using Nat.strongRecOn generalizing a with
  | _ d ih =>
    by_cases hl : L ≤ a
    · rw [innerFrom_zero hl]; omega
    · have := innerFrom_step L a a
      have := ih (L - 2 * a) (by omega) (2 * a) (by omega) rfl
      omega

theorem innerBelow_root (L : Nat) : innerBelow L 1 ≤ L - 1 := by
  simpa [innerFrom] using innerFrom_le L 1 (by omega)

theorem below_calls (salt v k) : Costs (below (P := P) salt v k) (2 * innerBelow P.leaves v) := by
  fun_induction below (P := P) salt v k with
  | case1 v k h ih1 ih2 =>
    rw [innerBelow, ite_eq_left h]
    exact ((encAll_calls _ _).bind fun _ => (ih1 _).bind fun _ => (ih2 _).map _).mono (by omega)
  | case2 => trivial

theorem cover_inner (L hidden v) :
    ((hiddenBelow L hidden v).cover.map fun u => 2 * innerBelow L u).sum ≤ 2 * innerBelow L v := by
  fun_induction hiddenBelow L hidden v with
  | case1 => simp [Paths.cover]
  | case2 v _ h ih1 ih2 =>
    rw [innerBelow, ite_eq_left h]; simp only [Paths.cover, List.map_append, List.sum_append_nat]; omega
  | case3 => simp [Paths.cover]

theorem expand_calls (salt) (i : Indices P) {o : Opening 128 11} (h : o.z.map (·.1) = i.paths.cover) :
    Costs (expand (P := P) salt o) P.treeCalls := by
  have h1 := atMost_each (p := Call.isCipher) (g := fun ((v, k) : Nat × Block) => below (P := P) salt v k)
    (fun x => 2 * innerBelow P.leaves x.1) (l := o.z) (fun x _ => below_calls salt x.1 x.2) #[]
  have h2 : (o.z.map fun x => 2 * innerBelow P.leaves x.1).sum ≤ 2 * (P.leaves - 1) := by
    have := cover_inner P.leaves (fun v => i.leaves.any fun u => u >>> (u.log2 - v.log2) == v) 1
    have h3 := innerBelow_root P.leaves
    rw [show hiddenBelow _ _ _ = i.paths from rfl, ← h, List.map_map] at this
    exact Nat.le_trans this (by omega)
  refine (((h1.mono h2).map _).bind fun _ => (atMost_each_const (c := 11) _ (fun v => ?_) _).map _).mono ?_
  · cases o.outs.lookup v
    · exact encAll_calls _ _
    · trivial
  · rw [List.length_range']; cases P <;> decide

theorem auxDigest_calls (salt coms aux) : Costs (auxDigest (P := P) salt coms aux) 0 :=
  ((atMost_each_const _ (fun _ => hash_calls _ _) _).bind fun _ => (hash_calls _ _).bind fun _ => hash_calls _ _).mono
    (by simp)

theorem signer_calls (pk w ch) (i : Indices P) {o} (h : Seeds.TreeFits i.paths o) :
    Costs ((tree P).signer pk w ch o) (P.treeCalls + 39712) :=
  ((expand_calls _ i h.1).bind (m := 39712) fun _ => ((auxDigest_calls _ _ _).bind fun _ =>
    ((hash_calls _ _).map _).bind fun _ => (hash_calls _ _).bind fun _ =>
      ((matrix_calls _).bind fun _ => (hash_calls _ _).map _).map _).mono (by omega)).map _

theorem calls_bind {O : Sig} {Q A : Type} {p : O.Q → Bool} {fits : Q → A → Prop} {a : Prog O α} {k : α → Adv O Q A}
    {n m : Nat} (h : a.AtMost p n) (hk : ∀ x, (k x).Calls p fits m) : Adv.Calls p fits (a.bind k) (n + m) := by
  have mono : ∀ (B : Adv O Q A) (n n' : Nat), B.Calls p fits n → n ≤ n' → B.Calls p fits n' := by
    intro B
    induction B with
    | pure r => exact fun n n' h hn as h1 h2 => (h as h1 h2).mono hn
    | unif j k ih => exact fun n n' h hn i => ih i n n' (h i) hn
    | query x k ih =>
      intro n n' h hn
      simp only [Adv.Calls] at h ⊢
      split at h
      · rw [ite_eq_left (by assumption)]; exact ⟨by omega, fun r => ih r _ _ (h.2 r) (by omega)⟩
      · rw [ite_eq_right (by assumption)]; exact fun r => ih r _ _ (h r) hn
  induction a generalizing n with
  | pure x => exact mono _ _ _ (hk x) (by omega)
  | unif j g ih => exact fun i => ih i (h i)
  | query x g ih =>
    simp only [query_bind, Adv.Calls, AtMost] at h ⊢
    split at h
    · rw [ite_eq_left (by assumption)]; exact ⟨by omega, fun r => mono _ _ _ (ih r (h.2 r)) (by omega)⟩
    · rw [ite_eq_right (by assumption)]; exact fun r => ih r (h r)

theorem fits_of_zip {cs : List ((scheme P).Row × Option (scheme P).Ch × Indices P)} {os : List (Block × Opening 128 11)}
    (h : ∀ x ∈ (cs.map fun (_, _, i) => i.paths).zip os, Seeds.TreeFits x.1 x.2) :
    ∀ x ∈ cs.zip os, Seeds.TreeFits x.1.2.2.paths x.2 := fun x hx =>
  h (x.1.2.2.paths, x.2) (by rw [List.zip_map_left]; exact List.mem_map.2 ⟨x, hx, rfl⟩)

theorem treeAdv_calls {qp} {D : (scheme P).Distinguisher} {g s q} (hg : (gen (P := P)).AtMost Call.isCipher g)
    (hs : ∀ R, ((scheme P).sel R).AtMost Call.isCipher s) (hD : ∀ pk l, l.length = qp → (D pk l).AtMost Call.isCipher q) :
    ((tree P).treeAdv qp D).Calls Call.isCipher Seeds.TreeFits (g + q + qp * (s + P.treeCalls + 39712)) := by
  have hc : ((tree P).challenge).AtMost Call.isCipher s := by
    have h (ch) : Costs (coinsOnly (index (P := P) ch) : Prog (O P) _) 0 :=
      atMost_lift_zero (S := Sig.empty) (fun (q : Empty) => nomatch q) _
    have := (atMost_blocks (p := Call.isCipher) (O := O P) (lam := 256) 1).bind fun R => (hs R).bind (m := 0) fun ch =>
      (h ch).map fun i => (R, ch, i)
    rw [Nat.zero_add] at this
    exact this
  have := calls_bind (fits := Seeds.TreeFits) (m := qp * s + (qp * (P.treeCalls + 39712) + q)) hg
    (k := fun (pk, w) => (vec (tree P).challenge qp).bind fun cs =>
      .pure (cs.toList.map fun (_, _, i) => (tree P).paths i, fun os =>
        (mapList (fun ((R, ch, _), o) => ((tree P).signer pk w ch o).bind fun t => .pure (R, t))
          (cs.toList.zip os)).bind (D pk)))
    fun (pk, w) => calls_bind (atMost_vec hc qp) fun cs => by
      intro os hl hf
      exact ((atMost_mapList fun x hx => (signer_calls pk w _ _ (fits_of_zip hf x hx)).map _).bind_on
        (all_mapList_length _ _) fun _ h => hD _ _ (h.trans (List.length_zip.trans (by simp at hl; exact (Nat.min_eq_right (Nat.le_of_eq (hl.trans Vector.length_toList.symm))).trans hl)))).mono
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq List.length_zip)
          (Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_eq Vector.length_toList)))) _)
  rw [show g + q + qp * (s + P.treeCalls + 39712) = g + (qp * s + (qp * (P.treeCalls + 39712) + q)) by grind]
  exact this

end Selection.Sdith
