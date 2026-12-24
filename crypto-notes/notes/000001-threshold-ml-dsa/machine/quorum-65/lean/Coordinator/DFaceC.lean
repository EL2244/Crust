import Coordinator.DFaceC2
/-! Lists, bits, challenge and rows at honest holders. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}

theorem fc_zlen (z key : Sec) : (b.zT o s z key).length = 1280 := PB.Tr.z_len ..
theorem at_zero (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) :
    b.cT o U s 0 0 = b.seed s ∧ b.cT o U s 1 0 = (b.rows o s).map (Hon.vOf b.x b.d) ∧
    (tru o U s hon P b).cz 0 = zShare b.a b.ka ((nonces s.I).getD (b.chalIx o s / 2) 0) ((b.cs o s).getD (b.chalIx o s) 0) :=
  ⟨((eq_tab (n := 10) (l := b.seed s) (PB.Alg.tab_len ..)).trans (tab_ext.2 fun t _ => (fc_zero B h t).1.symm)).symm,
    ((eq_tab (n := 2 * s.n) (by rw [List.length_map, rows_len])).trans (tab_ext.2 fun t _ => (fc_one B h t).1.symm)).symm,
    ((eq_tab (fc_zlen b.a b.ka)).trans (tab_ext.2 fun t _ => (fc_z B h t).1.symm)).symm⟩
theorem fc_zon (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) :
    b.zT o s (proc P b i).out (proc P b i).share.sec = (tru o U s hon P b).cz (ptQ i) :=
  (eq_tab (fc_zlen (proc P b i).out (proc P b i).share.sec)).trans (tab_ext.2 fun t _ => (fc_z B h t).2.symm)
attribute [local irreducible] Bat.zT in
theorem fc_zeq (i : Place) : (tru o U s hon P b).z i = b.zT o s (proc P b i).out (proc P b i).share.sec := rfl
theorem fc_len (k : SOk s) (hi : i ∈ s.S) : (s.peers i).length = s.S.length - 1 := by
  have : (s.peers i).length + 1 = s.S.length := length_filter_ne k.nodup hi
  omega
section
variable (k : SOk s) {l u : Place} (z : Sec) (p j : Nat) (x : FP)
theorem fc_term (hl : l ∈ s.peers u) : termB s (partAt (s.partySlotAt u) z p j x) u l =
    tab 10 fun e => farAt z p l (20 * j + e) * x + farAt z p l (20 * j + 10 + e) := PB.Alg.tab_congr fun e he => by
  rw [Hon.ra_part, Hon.ra_skip _ _ (m := 10 * s.slot u l + e) (by rw [List.length_singleton]; omega)]
  exact Hon.ra_get (fun l e => farAt z p l (20 * j + e) * x + farAt z p l (20 * j + 10 + e)) _ he _ _ (Hon.ra_idx hl)
include k
theorem fc_own (hl : l ∈ s.S) (x' : FP) (y : List FP) : pointB s (partAt (s.partySlotAt l) z p j x) l l x' y =
    tab 10 fun e => curve (s.partySlotAt l) z p s.f (20 * j + e) l * x + curve (s.partySlotAt l) z p (2 * s.f) (20 * j + 10 + e) l := by
  have gl : (s.partySlotAt l).peers.length = s.S.length - 1 := fc_len k hl
  refine PB.Alg.tab_congr fun e he => ?_
  rw [if_pos rfl, Hon.ra_part, Hon.ra_skip _ _ (m := 10 * (s.S.length - 1) + e) (by rw [List.length_singleton]; omega),
    Hon.ra_skip _ _ (m := e) (by rw [Hon.ra_len, gl]), Hon.ra_tab _ _ he]
  rfl
theorem fc_far (hl : l ∈ s.S) (hu : u ∈ s.peers l) (x' : FP) {y : List FP} (t : TermOk z p j u (x' :: y)) :
    pointB s (partAt (s.partySlotAt l) z p j x) l u x' y =
    tab 10 fun e => curve (s.partySlotAt l) z p s.f (20 * j + e) u * x' + curve (s.partySlotAt l) z p (2 * s.f) (20 * j + 10 + e) u := by
  have gl : (s.partySlotAt l).peers.length = s.S.length - 1 := fc_len k hl
  have dG : Distinct ptP (s.partySlotAt l).peers := k.dp.filter _
  have ne : u ≠ l := of_decide_eq_true (List.mem_filter.1 hu).2
  have ey : y = tab 10 fun e => ownAt z p u (20 * j + e) * x' + ownAt z p u (20 * j + 10 + e) := t
  refine PB.Alg.tab_congr fun e he => ?_
  have r : ∀ m, (partAt (s.partySlotAt l) z p j x).getD (11 + 10 * (s.S.length - 1) + m) 0 =
      (rests (s.partySlotAt l) z p s.f (20 * j) ++ (rests (s.partySlotAt l) z p (2 * s.f) (20 * j + 10) ++ [])).getD m 0 := fun m => by
    rw [Hon.ra_part, Hon.ra_skip _ _ (m := 10 * (s.S.length - 1) + (10 + m)) (by rw [List.length_singleton]; omega),
      Hon.ra_skip _ _ (m := 10 + m) (by rw [Hon.ra_len, gl]), Hon.ra_skip _ _ (m := m) (by rw [Hon.ra_ten])]
    rfl
  have a1 := Hon.ra_rest dG z p s.f (20 * j) (rests (s.partySlotAt l) z p (2 * s.f) (20 * j + 10) ++ []) he (Hon.ra_idx hu)
  have a2 := Hon.ra_rest dG z p (2 * s.f) (20 * j + 10) [] he (Hon.ra_idx hu)
  rw [← r, ← Nat.add_assoc] at a1
  rw [← Hon.ra_skip (rests (s.partySlotAt l) z p s.f (20 * j)) _ rfl, ← r, Hon.ra_rests, gl, ← Nat.add_assoc, ← Nat.add_assoc] at a2
  rw [if_neg ne, ey, PB.Alg.tab_getD, if_pos he]
  refine (congr (congrArg _ (congrArg _ (congrArg (· * x') a1))) a2).trans ?_
  grind
end
theorem fc_chalIx {n : Nat} {B : Nat → FP} {o : Option Nat} (h3 : n ≤ 3)
    (F : ((List.range n).find? fun j => decide (B j ≠ 0)).map (fun j => 2 * j + if B j = 1 then 0 else 1) = o ∧
      ∀ g, o = some g → g < 2 * n ∧ (∀ u, u < g / 2 → B u = 0) ∧ B (g / 2) = if g % 2 = 0 then 1 else -1) :
    (∀ j, j < n → (∀ u, u < j → B u = 0) → (B j ≠ 0 → o.getD 6 = 2 * j + if B j = 1 then 0 else 1) ∧ (B j = 0 → j + 1 = n → o.getD 6 = 6)) ∧
    (o.getD 6 < 6 → o.getD 6 / 2 < n ∧ B (o.getD 6 / 2) = if o.getD 6 % 2 = 0 then 1 else -1) := by
  refine ⟨fun j hj z => ⟨fun ne => ?_, fun e l => ?_⟩, fun c => ?_⟩
  · rw [← F.1, List.find?_range_eq_some.2 ⟨decide_eq_true ne, List.mem_range.2 hj, fun u hu => by simp [z u hu]⟩]; rfl
  · rw [← F.1, List.find?_range_eq_none.2 fun u hu => by
      have : B u = 0 := if c : u < j then z u c else by rw [show u = j by omega, e]
      simp [this]]; rfl
  · cases o with
    | none => exact absurd c (Nat.lt_irrefl 6)
    | some g => have := F.2 g rfl; exact ⟨by show g / 2 < n; omega, this.2.2⟩
theorem fc_b (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) {j : Nat} (hj : j < s.n) : (tru o U s hon P b).b j =
    (if Hon.Accepts b.x b.d ((b.rows o s).getD (2 * j) (0, 0, 0)) then 1 else 0) -
      if Hon.Accepts b.x b.d ((b.rows o s).getD (2 * j + 1) (0, 0, 0)) then 1 else 0 := by
  have l : (b.rows o s).length = 2 * s.n := rows_len
  refine (fc_two B h j).1.trans ?_
  unfold bOf; rw [Hon.bit_getD (by omega), Hon.bit_getD (by omega)]; rfl
theorem faceC (B : Base o U s hon P b) : FaceC o s (tru o U s hon P b) where
  poly := ⟨fun _ _ => fc_poly (fc_ok B) _ _, fun _ => fc_poly (fc_ok B) _ _⟩
  on i h := by
    refine ⟨fun k hk => ?_, (fc_zeq i).trans (fc_zon B h)⟩
    show (b.entT o s (proc P b i).out (proc P b i).share.sec i k).take (s.len k) = tab (s.len k) (b.gT o U s k · (ptP i))
    by_cases c0 : k = 0
    · subst c0
      have l : (b.entT o s (proc P b i).out (proc P b i).share.sec i 0).length = s.len 0 := PB.Alg.tab_len ..
      rw [List.take_of_length_le (Nat.le_of_eq l)]
      exact (eq_tab l).trans (tab_ext.2 fun t _ => (fc_zero B h t).2.symm)
    by_cases c1 : k = 1
    · subst c1
      have l : (b.entT o s (proc P b i).out (proc P b i).share.sec i 1).length = s.len 1 := (List.length_map _).trans rows_len
      rw [List.take_of_length_le (Nat.le_of_eq l)]
      exact (eq_tab l).trans (tab_ext.2 fun t _ => (fc_one B h t).2.symm)
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j := ⟨k - 2, by omega⟩
    rw [show s.len (2 + j) = 1 by unfold Sheet.len; rw [if_neg c0, if_neg c1], fc_head, ← (fc_two B h j).2]
    rfl
  picks i h := by
    show (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (b.cT o U s 0 0) (tab s.n s.w).zipIdx)).mapM id = b.picks o s
    rw [(at_zero B h).1]; rfl
  bit i h j hj := by
    rw [fc_b B h hj]
    split <;> split
    · exact .inl (by grind)
    · exact .inr (.inl (by grind))
    · exact .inr (.inr (by grind))
    · exact .inl (by grind)
  chalIx i h := by
    have F := fc_chalIx (fc_ok B).n.2.1 (Hon.g_find (fun g => Hon.Accepts b.x b.d ((b.rows o s).getD g (0, 0, 0))) s.n (tru o U s hon P b).b _
      (fun j hj => fc_b B h hj) (fun _ _ _ => rfl) (fun g => decide (Hon.Accepts b.x b.d ((b.rows o s).getD g (0, 0, 0)) ∧
        ¬ Hon.Accepts b.x b.d ((b.rows o s).getD (g + 1 - 2 * (g % 2)) (0, 0, 0)))) (fun _ => decide_eq_true_iff) _ (fun _ => decide_eq_true_iff)
      _ fun j => ⟨fun c => by simp only [if_pos c, Nat.add_zero], fun c => by simp only [if_neg c]⟩)
    rw [← rows_len (o := o) (b := b)] at F
    change _ ∧ ((Hon.selected b.x b.d (b.rows o s)).getD 6 < 6 → _) at F
    have eL : (tru o U s hon P b).L = b.picks o s := rfl
    have eg : (tru o U s hon P b).chalIx = b.chalIx o s := rfl
    rw [eL, eg]
    cases e : b.picks o s with
    | none =>
      have g : b.chalIx o s = 7 := by unfold Bat.chalIx; rw [e]
      exact ⟨fun _ => g, fun c => absurd rfl c, fun c => by omega⟩
    | some L =>
      have g : b.chalIx o s = (Hon.selected b.x b.d (b.rows o s)).getD 6 := by unfold Bat.chalIx Bat.rows Bat.cs; rw [e]
      rw [g]
      exact ⟨nofun, fun _ => F.1, F.2⟩
  row l h j hj := by
    have k := fc_ok B
    have n3 := k.n.2.1
    have th := fun d u v => Hon.ra_through (l := (s.peers l).take d) ((k.dp.filter _).take d) u v
    have en : ∀ u, (tru o U s hon P b).act u → (tru o U s hon P b).ent u (2 + j) =
        partAt (s.partySlotAt u) (proc P b u).out (phNo s.I) j (b.gT o U s (2 + j) 0 (ptP u)) := fun u a => by
      rw [(fc_two B a j).2]; exact fc_head ..
    refine ⟨fun e => ?_, fun x y => ?_, fun u hu y t => ?_, fun u hu a => ?_, fun c => ?_⟩
    · exact ((((th s.f _ _).1.mono (Nat.succ_le_succ (List.length_take_le ..))).mul (fc_poly k _ _)).mono (by omega)).add
        ((th (2 * s.f) _ _).1.mono (Nat.succ_le_succ (List.length_take_le ..)))
    · rw [en l h]; exact fc_own k _ _ _ _ h.1 x y
    · rw [en l h]; exact fc_far k _ _ _ _ h.1 hu _ t
    · have m := List.mem_filter.1 hu
      have ne : u ≠ l := of_decide_eq_true m.2
      have pr := (B.pair l h.1 u m.1 _ _ h.2.1 a.2.1 h.2.2.1 a.2.2.1 h.2.2.2.1 a.2.2.2.1 ne).2 (phNo s.I)
      have p := (fc_shape B).2
      rw [en u a, fc_term _ _ _ _ (List.mem_filter.2 ⟨h.1, decide_eq_true ne.symm⟩)]
      exact PB.Alg.tab_congr fun e he => by rw [← pr _ (by omega) (by omega), ← pr _ (by omega) (by omega)]; rfl
    · refine PB.Alg.tab_congr fun e he => ?_
      show _ = _ + (through _ _ _ 0 * b.gT o U s (2 + j) 0 0 + through _ _ _ 0)
      rw [(th _ _ _).2.1, (th _ _ _).2.1, lsum_range_succ]
      cases j with
      | zero => show _ + (0 + _) = (0 : FP) + _; grind
      | succ j =>
        have z : b.gT o U s (2 + j) 0 0 = 0 := c.resolve_left (Nat.succ_ne_zero j)
        rw [if_neg (Nat.succ_ne_zero j)]
        show _ = (keyO (proc P b l).out (phNo s.I) j (b.gT o U s (2 + j) 0 0)).getD e 0 + _
        rw [z, keyO, PB.Alg.tab_getD, if_pos he]
        grind
end Threshold.Moulin.Out
