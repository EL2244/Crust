import Selection.Proof.Threshold.Votes
/-! The coordinator's sums in the two rounds. -/
namespace Selection.Thr
open Faest Protocol Protocol.Sanity
open Faest.Thr.Shamir hiding weight_eq point_inj point_ne_zero sumOver_weight sumL_weight Local avg_shareOf exists_shift
variable {G : Protocol} {k : Nat} {ι κ : Type}

theorem zip_map_map {γ : Type} (l : List ι) (g : ι → κ) (f : ι × κ → γ) :
    (l.zip (l.map g)).map f = l.map fun i => f (i, g i) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem entry_map {sid : Sid G} (f : G.Party → Vector G.K k) {i} (h : i ∈ sid.signers) :
    entry G sid (sid.signers.map f) i = f i := by
  unfold entry
  generalize sid.signers = l at h
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.idxOf_cons]
    by_cases e : a = i
    · simp [e]
    · rw [show (a == i) = false by simpa using e]
      exact ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))

structure Linear (L : Vector G.K k → G.K) : Prop where
  zero : L zeros = 0
  add : ∀ x e y, L (addMul x e y) = L x + e * L y

theorem Linear.plus {L : Vector G.K k → G.K} (h : Linear L) (x y) : L (plus x y) = L x + L y := by
  rw [show Selection.plus x y = addMul x 1 y from vext fun c => by rw [plus_get, addMul_get, GF.one_mul], h.add, GF.one_mul]

theorem Linear.interpolate {L : Vector G.K k → G.K} (h : Linear L) (l : List G.Party) (sh) :
    L (G.interpolate l sh) = sumL l fun i => G.weight l i * L (sh i) := by
  unfold Protocol.interpolate
  generalize G.weight l = w
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, sumL_cons, ← ih, GF.add_comm, ← h.add]
    exact congrArg L (vext fun c => by rw [plus_get, addMul_get, map_get, GF.add_comm])

theorem linear_eval (Y : G.Digest) (c : Fin (G.S.k + G.n)) : Linear fun s : G.Ticket => (G.eval s Y)[c] where
  zero := by
    unfold eval
    simp only [get_ofFn, zeros_nat, GF.mul_zero, GF.add_zero, ite_self]
  add x e y := by rw [eval_lin, addMul_get]

theorem linear_ip (r : Vector G.K k) : Linear (ip r) where
  zero := by simp only [ip, zeros_get, GF.mul_zero, sumOver_zero]
  add x e y := ip_addMul r x y e

theorem phi_eq (ch) (x : G.S.Table) : G.S.phi ch x = (ch.elim [] G.S.rows).map (ip · x) := by cases ch <;> rfl

theorem add_twice {m} (a b : GF m) : a + b + b = a := by rw [GF.add_assoc, GF.add_self, GF.add_zero]

variable (hG : G.Valid) (ht : 0 < G.t)
include hG ht

theorem combine1 {sid Q} (hQ : G.isQuorum sid Q = true) (tk : G.Ticket) (c : G.Party → Coins G) (r Y) (known : G.Party → G.Word)
    {M : G.Party → G.Party → G.Word} (hM : ∀ i j, M i j = M j i) {P : G.Party → G.Party → Bool} (hP : ∀ i j, P i j = P j i)
    (hd : ∀ i, P i i = false) :
    ((G.members Q).map fun i => plus (plus (known i) (G.answer (c i) i Q Y (known i :: ((G.members Q).filter (P i)).map (M i))))
      ((G.eval (entry G sid (sid.signers.map fun i => plus (G.shareOf tk r i) (c i).s) i) Y).map
        (G.weight (G.members Q) i * ·))).foldr plus zeros = G.eval tk Y := by
  obtain ⟨h1, h2⟩ := quorum_iff.1 hQ
  refine vext fun j => ?_
  have hL := linear_eval Y j
  conv => rhs; rw [← interpolate_shareOf hG ht (members_nodup Q) h1 tk r]
  rw [foldr_get, zeros_get, GF.add_zero, hL.interpolate, ← GF.zero_add (sumL _ fun i => G.weight _ i * _),
    ← sumL_sym (G.members Q) (e := fun i o => if P i o then (M i o)[j] else 0)
      (fun i o => by simp only [hM i o, hP i o]) (by simp [hd]), ← sumL_add]
  refine sumL_congr fun i hi => ?_
  rw [entry_map _ (h2 i hi), plus_get, map_get, hL.plus, answer, List.foldr_cons, plus_cancel, foldr_get, map_get, sumL_filter,
    GF.mul_add, GF.add_comm (G.weight _ i * (G.eval (G.shareOf tk r i) Y)[j]), ← GF.add_assoc, add_twice]

theorem combine2 {sid : Sid G} {R : List G.Party} (hn : R.Nodup) (hk : G.t ≤ R.length) (hR : ∀ i ∈ R, i ∈ sid.signers)
    (x : G.S.Table) (p : G.Party → G.S.Table) (r ch) :
    (R.map fun i => List.zipWith (fun u v => G.weight R i * (u + v))
      (G.S.phi ch (entry G sid (sid.signers.map fun i => plus (G.shareOf x r i) (p i)) i)) (G.S.phi ch (p i))).foldr
        (List.zipWith (· + ·)) (G.S.phi ch zeros) = G.S.phi ch x := by
  have sum (l : List G.Party) (rows : List G.S.Table) (f : G.Party → G.S.Table → G.K) :
      (l.map fun i => rows.map (f i)).foldr (List.zipWith (· + ·)) (rows.map (ip · zeros)) =
        rows.map fun row => sumL l (f · row) := by
    induction l with
    | nil => exact List.map_congr_left fun row _ => (linear_ip row).zero
    | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih, List.zipWith_map, List.zipWith_self, sumL_cons]
  simp only [phi_eq, List.zipWith_map, List.zipWith_self, sum]
  refine List.map_congr_left fun row _ => ?_
  conv => rhs; rw [← interpolate_shareOf hG ht hn hk x r]
  rw [(linear_ip row).interpolate]
  exact sumL_congr fun i hi => by rw [entry_map _ (hR i hi), (linear_ip row).plus, add_twice]

end Selection.Thr
