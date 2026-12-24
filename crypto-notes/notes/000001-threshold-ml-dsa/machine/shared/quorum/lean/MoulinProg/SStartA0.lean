import MoulinProg.SEng
import MoulinProg.SKeyed
import MoulinProg.SAdm
import Kem.Spec
/-! The public tests of a start: committee, set, places. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

theorem bit_and' {p q : Prop} [Decidable p] [Decidable q] : bit p &&& bit q = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem _root_.Threshold.JCode.j_used.spec (pub : Vec) : j_used.Does O [] [pub] fun r _ => r = rd pub 0 := by
  vc_start; vc
  all_goals first | assumption | rfl | (have := rd_of_le (a := pub) (i := 0) (by omega); omega)
theorem _root_.Threshold.JCode.j_quorum.spec (msg : Vec) (o : Nat) (h : o + 11 ≤ msg.size) (ho : o < 2 ^ 40) (b : Bnd msg 256) :
    j_quorum.Does O [o] [msg] fun r _ => r = max (rd msg (o + 8)) (2 * (rd msg (o + 9) % 64) + 1) := by
  have := b (o + 9)
  vc_start; vc
  subst_vars
  split <;> omega
theorem _root_.Threshold.JCode.j_comok.spec (msg : Vec) (o : Nat) (h : o + 12 ≤ msg.size) (ho : o < 2 ^ 40) (bm : Bnd msg 256) :
    j_comok.Does O [o] [msg] fun r _ => r = bit (193 ≤ rd msg (o + 9) ∧ rd msg (o + 9) < 192 + rd msg (o + 8) ∧ rd msg (o + 8) ≤ rd msg (o + 10) ∧
      2 * rd msg (o + 9) < 384 + rd msg (o + 10) ∧ rd msg (o + 10) ≤ 128 ∧ rd msg (o + 9) < 192 + rd msg (o + 11) ∧
      (rd msg (o + 11) ≤ rd msg (o + 8) ∨ rd msg (o + 11) + 383 ≤ 2 * rd msg (o + 9))) := by
  vc_start; vc
  subst_vars
  exact bit_congr (by simp only [and_assoc])
/-- What j_set tests. -/
def SetIs (l : Bytes) (t n rest : Nat) : Prop :=
  68 ≤ l.length ∧ l.length = 68 + l.getD 67 0 + rest ∧ t ≤ l.getD 67 0 ∧ (setOf l).Pairwise (· < ·) ∧ ∀ i ∈ setOf l, i < n
def Rise (g : Nat → Nat) (n k : Nat) : Prop := (∀ a b, a < b → b < k → g a < g b) ∧ ∀ a, a < k → g a < n
theorem rise_succ {g : Nat → Nat} {n k : Nat} : Rise g n (k + 1) ↔ (Rise g n k ∧ (if k = 0 then 0 else g (k - 1) + 1) ≤ g k) ∧ g k < n := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨⟨fun a b x y => h1 a b x (by omega), fun a x => h2 a (by omega)⟩, ?_⟩, h2 k (by omega)⟩
    split
    · omega
    · exact h1 _ _ (by omega) (by omega)
  · intro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun a b x y => ?_, fun a x => ?_⟩
    · by_cases e : b = k
      · subst e
        rw [if_neg (by omega)] at h3
        by_cases e' : a = b - 1
        · subst e'; omega
        · have := h1 a (b - 1) (by omega) (by omega); omega
      · exact h1 a b x (by omega)
    · by_cases e : a = k
      · subst e; exact h4
      · exact h2 a (by omega)
theorem setOf_eq {a : Vec} (h : 68 + rd a 67 ≤ a.size) : setOf a.toList = (List.range (rd a 67)).map fun k => rd a (68 + k) := by
  rw [Moulin.setOf, getD_toList, ← toList_slice, toList_slice_map h]
theorem rise_iff {g : Nat → Nat} {n k : Nat} : Rise g n k ↔ ((List.range k).map g).Pairwise (· < ·) ∧ ∀ i ∈ (List.range k).map g, i < n := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  simp only [List.length_range, List.getElem_range, List.mem_map, List.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun a b _ y x => h1 a b x y, fun i ⟨a, x, e⟩ => e ▸ h2 a x⟩,
    fun ⟨h1, h2⟩ => ⟨fun a b x y => h1 a b (by omega) y x, fun a x => h2 _ ⟨a, x, rfl⟩⟩⟩
theorem _root_.Threshold.JCode.j_set.spec (inp : Vec) (t n rest : Nat) (b : Bnd inp 256) (hr : rest < 2 ^ 32) :
    j_set.Does O [t, n, rest] [inp] fun r _ => r = bit (SetIs inp.toList t n rest) := by
  have g : inp.toList.getD 67 0 = rd inp 67 := getD_toList
  have l : inp.toList.length = inp.size := length_toList'
  have b67 := b 67
  vc_start; vc
  · vc_for ok = bit (Rise (fun k => rd inp (68 + k)) n k) ∧ low = if k = 0 then 0 else rd inp (68 + (k - 1)) + 1
    · exact ⟨(bit_pos ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩).symm, rfl⟩
    · obtain ⟨i1, i2⟩ := inv
      have := b (68 + k)
      have := bit_le (p := Rise (fun k => rd inp (68 + k)) n k)
      vc
      refine ⟨?_, by simp [*]⟩
      subst_vars
      rw [bit_and', bit_and']
      exact bit_congr rise_succ.symm
    · vc
      rw [inv.1]
      refine bit_congr ?_
      rw [SetIs, g, l, setOf_eq (by omega), rise_iff]
      exact ⟨fun h => ⟨by omega, by omega, by omega, h⟩, fun h => h.2.2.2⟩
  · exact (bit_neg fun c => by rw [SetIs, g, l] at c; omega).symm
  · exact (bit_neg fun c => by rw [SetIs, g, l] at c; omega).symm
theorem setIs_iff {c : Moulin.Com} (h : c.Fit) (l : Bytes) (rest : Nat) :
    SetIs l (max c.T (2 * c.f + 1)) c.N rest ↔ SetOk c l ∧ (l.drop (68 + (setOf l).length)).length = rest := by
  have e : (setOf l).length = min (l.getD 67 0) (l.length - 68) := by rw [Moulin.setOf, List.length_take, List.length_drop]
  simp only [SetIs, SetOk, Moulin.Com.least, List.length_drop]
  exact ⟨fun ⟨a, b, c, d, f⟩ => ⟨⟨d, f, by omega, by omega⟩, by omega⟩, fun ⟨⟨a, b, c, d⟩, f⟩ => ⟨by omega, by omega, by omega, a, b⟩⟩
theorem idx_nodup {L : List Nat} (nd : L.Nodup) {k me : Nat} (hk : k < L.length) (e : L.getD k 0 = me) : me ∈ L ∧ L.idxOf me = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at e
  subst e
  exact ⟨List.getElem_mem hk, nd.idxOf_getElem k hk⟩
theorem _root_.Threshold.JCode.j_partySlot.spec (hd set : Vec) (n me : Nat) (hs : hd.size = 608) (b : Bnd hd 256) (bs : Bnd set 256) (hn : set.size ≤ 128 ∧ n ≤ 128)
    (nd : (set.toList ++ (List.range n).map (128 + ·)).Nodup) :
    j_partySlot.Does O [n, me] [hd, set] fun r out => let L := set.toList ++ (List.range n).map (128 + ·)
      (out 0).size = 608 ∧ Bnd (out 0) 256 ∧ Has (out 0) 16 L ∧ (∀ k, k < 16 ∨ 272 ≤ k → rd (out 0) k = rd hd k) ∧
      r = if me ∈ L then L.idxOf me else 256 := by
  generalize hL : set.toList ++ (List.range n).map (128 + ·) = L at nd ⊢
  have ln : L.length = set.size + n := by rw [← hL]; simp
  have g1 : ∀ k, k < set.size → L.getD k 0 = rd set k := fun k hk => by
    rw [← hL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hk), ← List.getD_eq_getElem?_getD, getD_toList]
  have g2 : ∀ k, k < n → L.getD (set.size + k) 0 = 128 + k := fun k hk => by
    rw [← hL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp [hk]
  obtain ⟨A, hA⟩ : ∃ A, A = rd hd := ⟨_, rfl⟩
  rw [← hA]
  vc_start; vc
  vc_for Bnd hd 256 ∧ (∀ x, x < k → rd hd (16 + x) = L.getD x 0) ∧ (∀ x, x < 16 ∨ 272 ≤ x → rd hd x = A x) ∧
    ((pos = 256 ∧ ∀ x, x < k → L.getD x 0 ≠ me) ∨ (pos < k ∧ L.getD pos 0 = me))
  · exact ⟨b, nofun, fun _ _ => by rw [hA], .inl ⟨rfl, nofun⟩⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have := bs k
    have := g1 k hi_k
    vc_step 1
    have key : Bnd (wr hd (16 + k) (rd set k)) 256 ∧ (∀ x, x < k + 1 → rd (wr hd (16 + k) (rd set k)) (16 + x) = L.getD x 0) ∧
        ∀ x, x < 16 ∨ 272 ≤ x → rd (wr hd (16 + k) (rd set k)) x = A x :=
      ⟨i1.wr (by omega), fun x hx => by rw [rd_wr]; split; (obtain rfl : x = k := by omega); omega; exact i2 x (by omega),
        fun x hx => by rw [rd_wr_ne (by omega)]; exact i3 x hx⟩
    vc_split
    · vc
      exact ⟨key.1, key.2.1, key.2.2, .inr ⟨by omega, by subst_vars; omega⟩⟩
    · vc
      exact ⟨key.1, key.2.1, key.2.2, i4.imp (fun c => ⟨c.1, fun x hx => by
        by_cases e : x = k
        · subst e; omega
        · exact c.2 x (by omega)⟩) fun c => ⟨by omega, c.2⟩⟩
  · obtain ⟨j1, j2, j3, j4⟩ := inv
    vc
    vc_for Bnd hd 256 ∧ (∀ x, x < set.size + k → rd hd (16 + x) = L.getD x 0) ∧ (∀ x, x < 16 ∨ 272 ≤ x → rd hd x = A x) ∧
      ((pos = 256 ∧ ∀ x, x < set.size + k → L.getD x 0 ≠ me) ∨ (pos < set.size + k ∧ L.getD pos 0 = me))
    · exact ⟨j1, j2, j3, j4⟩
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      have := g2 k hi_k
      vc_step 1
      have key : Bnd (wr hd (16 + set.size + k) (128 + k)) 256 ∧
          (∀ x, x < set.size + (k + 1) → rd (wr hd (16 + set.size + k) (128 + k)) (16 + x) = L.getD x 0) ∧
          ∀ x, x < 16 ∨ 272 ≤ x → rd (wr hd (16 + set.size + k) (128 + k)) x = A x :=
        ⟨i1.wr (by omega), fun x hx => by rw [rd_wr]; split; (obtain rfl : x = set.size + k := by omega); omega; exact i2 x (by omega),
          fun x hx => by rw [rd_wr_ne (by omega)]; exact i3 x hx⟩
      vc_split
      · vc
        exact ⟨key.1, key.2.1, key.2.2, .inr ⟨by omega, by subst_vars; omega⟩⟩
      · vc
        exact ⟨key.1, key.2.1, key.2.2, i4.imp (fun c => ⟨c.1, fun x hx => by
          by_cases e : x = set.size + k
          · subst e; omega
          · exact c.2 x (by omega)⟩) fun c => ⟨by omega, c.2⟩⟩
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      vc
      refine ⟨by omega, i1, has_iff.2 ⟨by omega, fun x hx => i2 x (by omega)⟩, i3, ?_⟩
      rcases i4 with c | c
      · rw [if_neg fun m => ?_]; exact c.1
        obtain ⟨x, hx, e⟩ := List.getElem_of_mem m
        exact c.2 x (by omega) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; exact e)
      · have := idx_nodup nd (by omega) c.2
        rw [if_pos this.1, this.2]
theorem _root_.Threshold.JCode.j_params.spec (hd : Vec) (kind me f g k kap s n pos : Nat) (hs : hd.size = 608) (b : Bnd hd 256)
    (h : kind < 256 ∧ me < 256 ∧ f < 256 ∧ g < 256 ∧ k < 256 ∧ kap < 256 ∧ s < 256 ∧ n < 256 ∧ pos < 256) :
    j_params.Does O [kind, me, f, g, k, kap, s, n, pos] [hd] fun _ out => (out 0).size = 608 ∧ Bnd (out 0) 256 ∧
      (rd (out 0) 1 = kind ∧ rd (out 0) 2 = me ∧ rd (out 0) 3 = f ∧ rd (out 0) 4 = g ∧ rd (out 0) 5 = k ∧ rd (out 0) 6 = kap ∧ rd (out 0) 7 = s ∧
        rd (out 0) 8 = n ∧ rd (out 0) 9 = 1 ∧ rd (out 0) 10 = pos) ∧ ∀ x, 11 ≤ x → rd (out 0) x = rd hd x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  vc_start; vc
  refine ⟨by simp only [size_wr, hs], ?_, by simp only [rd_wr, size_wr, hs]; simp, fun x hx => ?_⟩
  · exact (((((((((b.wr h1).wr h2).wr h3).wr h4).wr h5).wr h6).wr h7).wr h8).wr (by decide)).wr h9
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega),
      rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
end Threshold.JPf
