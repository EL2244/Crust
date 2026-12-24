import MoulinProg.ORowsA
import MoulinProg.ORowsB
/-! Corrections at a party. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {G : PartySlot} {w : Sec} {a a' m m' x b b' : Vec} {q d s n : Nat}
/-- The columns of s hold the values of keys and own key polynomials; after the call they hold own points and corrections. -/
def Owns (G : PartySlot) (w : Sec) (q s n : Nat) (a : Vec) : Prop := ∀ c, Col s (10 * n) c →
  rd a c = (xiAt w q c).val ∧ ∀ u k, G.peers[u]? = some k → rd a (60 * (u + 1) + c) = (ownAt w q k c).val
structure Rested (G : PartySlot) (w : Sec) (q d s n : Nat) (a m a' m' : Vec) : Prop where
  ba : a'.size = 7680 ∧ Bnd a' 16291530649
  bm : m'.size = 60 ∧ Bnd m' 16291530649
  ka : ∀ u, u < 7680 → ¬ Col s (10 * n) (u % 60) → rd a' u = rd a u
  km : ∀ c, c < 60 → ¬ Col s (10 * n) c → rd m' c = rd m c
  new : ∀ c, Col s (10 * n) c → rd m' c = (curve G w q d c G.i).val ∧
    ∀ u k, G.peers[u]? = some k → d ≤ u → rd a' (60 * (u + 1) + c) = (curve G w q d c k - ownAt w q k c).val
theorem partySlot_pt {k : Place} (h : k.val < 128) : (ptP k).val = k.val + 1 := by
  show (nat (k.val % 128 + 1) : FP).val = _
  rw [Nat.mod_eq_of_lt h]; exact val_nat (show _ < 16291530649 by omega)
theorem partySlot_rests {y g : Nat} (hG : G.peers.Nodup ∧ ∀ k ∈ G.peers, k.val < 128) (hi : G.i.val < 128 ∧ y = G.i.val + 1)
    (hg : g = G.peers.length ∧ d ≤ g ∧ g < 128) (hs : s ≤ 10) (hn : n ≤ 3)
    (hx : x.size = 128 ∧ rd x 0 = 0 ∧ ∀ u k, G.peers[u]? = some k → rd x (u + 1) = k.val + 1)
    (ha : a.size = 7680 ∧ Bnd a 16291530649) (hm : m.size = 60 ∧ Bnd m 16291530649) (h0 : Owns G w q s n a) :
    j_rests.Does O [y, g, d, s, n] [a, m, x] fun _ out => Rested G w q d s n a m (out 0) (out 1) := by
  obtain ⟨g0, g1, g2⟩ := hg
  obtain ⟨H, hH⟩ : ∃ H : List (Option Place), H = none :: G.peers.map some := ⟨_, rfl⟩
  have h1 : H[0]! = none := by rw [hH]; rfl
  have h2 : ∀ u k, G.peers[u]? = some k → H[u + 1]! = some k := fun u k e => by
    rw [hH, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, e]; rfl
  have h3 : ∀ u, u < g → ∃ k, G.peers[u]? = some k := fun u e => ⟨_, List.getElem?_eq_getElem (g0 ▸ e)⟩
  have dp : Distinct ptP G.peers := distinct_pt Md.P hG.1 (.inl hG.2)
  have D : Distinct ptO H := by
    rw [hH]
    show ((none :: G.peers.map some).map ptO).Nodup
    rw [List.map_cons, List.map_map, List.nodup_cons]
    refine ⟨fun e => ?_, dp⟩
    obtain ⟨k, -, e⟩ := List.mem_map.1 e
    exact placePt_ne (by decide) k e
  have cv : ∀ c k, interp ptO (H.take (d + 1)) (fun j : Option Place => j.elim (xiAt w q c) (ownAt w q · c)) (ptP k) = curve G w q d c k := fun c k => by
    rw [hH, List.take_succ_cons, ← List.map_take]; rfl
  have lt : ∀ c, Col s (10 * n) c → c < 60 := fun c e => by unfold Col at e; omega
  rw [hi.2, ← partySlot_pt hi.1]
  refine (rests_spec O (v := fun j c => j.elim (xiAt w q c) (ownAt w q · c)) D (by rw [hH, List.length_cons, List.length_map, g0]) ⟨g1, g2⟩ hs hn
    ⟨hx.1, fun c hc => ?_⟩ (IsV.of_bnd ha.1 ha.2) (IsV.of_bnd hm.1 hm.2) fun c z hc hz => ?_).mono fun _ out r => ?_
  · cases c with
    | zero => rw [h1, hx.2.1]; rfl
    | succ u =>
      obtain ⟨k, e⟩ := h3 u (by omega)
      rw [h2 u k e, hx.2.2 u k e]; exact (partySlot_pt (hG.2 k (List.mem_of_getElem? e))).symm
  · cases c with
    | zero => rw [h1, Nat.mul_zero, Nat.zero_add, (h0 z hz).1, nat_val]; rfl
    | succ u =>
      obtain ⟨k, e⟩ := h3 u (by omega)
      rw [h2 u k e, (h0 z hz).2 u k e, nat_val]; rfl
  obtain ⟨r1, r2⟩ := r
  refine ⟨⟨r1.size, r1.bnd⟩, ⟨r2.size, r2.bnd⟩, fun u hu e => ?_, fun c hc e => ?_, fun c e => ⟨?_, fun u k eu du => ?_⟩⟩
  · rw [r1.get hu, if_neg fun z => e z.2.2]; exact val_nat (ha.2 u)
  · rw [r2.get hc, if_neg e]; exact val_nat (hm.2 c)
  · rw [r2.get (lt c e), if_pos e, ← cv]
  · have l := lt c e
    have lu : u < g := g0 ▸ (List.getElem?_eq_some_iff.1 eu).1
    rw [r1.get (by omega), show (60 * (u + 1) + c) / 60 = u + 1 by omega, show (60 * (u + 1) + c) % 60 = c by omega,
      if_pos ⟨by omega, by omega, e⟩, h2 u k eu, (h0 c e).2 u k eu, nat_val, ← cv]; rfl
theorem Rested.owns (r : Rested G w q d 0 n a m a' m') (hg : G.peers.length < 128) (hn : n ≤ 3) (h : Owns G w q 10 n a) : Owns G w q 10 n a' := fun c e => by
  have z : c < 60 ∧ ¬ Col 0 (10 * n) c := by unfold Col at e ⊢; omega
  refine ⟨(r.ka c (by omega) (by rw [Nat.mod_eq_of_lt z.1]; exact z.2)).trans (h c e).1, fun u k eu => ?_⟩
  have lu := (List.getElem?_eq_some_iff.1 eu).1
  exact (r.ka _ (by omega) (by rw [show (60 * (u + 1) + c) % 60 = c by omega]; exact z.2)).trans ((h c e).2 u k eu)
theorem laid_of {a₂ m₂ : Vec} {j g : Nat} (r : Rested G w q G.f 0 n a m a' m') (r' : Rested G w q (2 * G.f) 10 n a' m' a₂ m₂)
    (hg : g = G.peers.length ∧ g < 128) (hj : j < n ∧ n ≤ 3) (sb : b.size = 7680)
    (hb : ∀ u k, G.peers[u]? = some k → ∀ z, z < 60 → rd b (60 * u + z) = (farAt w q k z).val) :
    RowsLaid G w q j a₂ (splice (splice b (60 * g) m') (60 * g) m₂) := by
  have s1 := r.bm.1
  have s2 := r'.bm.1
  obtain ⟨rfl, g2⟩ := hg
  have c0 : ∀ e, e < 10 → Col 0 (10 * n) (20 * j + e) ∧ ¬ Col 10 (10 * n) (20 * j + e) ∧ Col 10 (10 * n) (20 * j + 10 + e) := fun e he => by
    unfold Col; omega
  rw [splice_splice_same (by omega)]
  refine ⟨fun u k e eu he => ?_, fun e he => ⟨?_, ?_⟩, fun u k e eu he => ⟨fun l => ?_, fun l => (r'.new _ (c0 e he).2.2).2 u k eu l⟩⟩
  · have lu := (List.getElem?_eq_some_iff.1 eu).1
    rw [rd_splice_out (by omega), hb u k eu _ (by omega)]
  · rw [rd_splice_add (by omega) (by omega), r'.km _ (by omega) (c0 e he).2.1, (r.new _ (c0 e he).1).1]
  · rw [rd_splice_add (by omega) (by omega), (r'.new _ (c0 e he).2.2).1]
  · have lu := (List.getElem?_eq_some_iff.1 eu).1
    rw [r'.ka _ (by omega) (by rw [show (60 * (u + 1) + (20 * j + e)) % 60 = 20 * j + e by omega]; exact (c0 e he).2.1), (r.new _ (c0 e he).1).2 u k eu l]
theorem pieces_fold (g : Nat → Bytes) (h : 1 ≤ n ∧ n ≤ 3) : ∃ F : Nat → Bytes, F 0 = [] ∧ (∀ j, j < n → F (j + 1) = F j ++ g j) ∧
    (∀ j, n ≤ j → F (j + 1) = F j) ∧ F 3 = g 0 ++ (tab (n - 1) fun j => g (j + 1)).flatten := by
  refine ⟨fun k => (tab (min k n) g).flatten, by simp [tab], fun j hj => ?_, fun j hj => ?_, ?_⟩
  · show (tab (min (j + 1) n) g).flatten = (tab (min j n) g).flatten ++ g j
    rw [show min (j + 1) n = j + 1 by omega, show min j n = j by omega]; simp [tab, List.range_succ]
  · show (tab (min (j + 1) n) g).flatten = (tab (min j n) g).flatten
    rw [show min (j + 1) n = min j n by omega]
  · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp [tab, List.range_succ]
/-- 64 zero bytes and t are written at y, and then covered. -/
theorem under_head {t : Vec} {y l z : Nat} (hs : y + (64 + l) ≤ a.size) (ht : t.size = l) (hz : z = 64) :
    (slice (splice (splice a y (Lang.zeros z)) (y + 64) t) y (64 + l)).toList = List.replicate 64 0 ++ t.toList ∧
      ∀ u : Vec, u.size = 64 + l → splice (splice (splice a y (Lang.zeros z)) (y + 64) t) y u = splice a y u := by
  subst hz
  refine ⟨?_, fun u hu => vec_ext (by simp only [size_splice]) fun k _ => ?_⟩
  · rw [toList_slice_add, slice_splice_out (by omega), slice_splice_same size_zeros (by omega), toList_zeros,
      slice_splice_same ht (by rw [size_splice]; omega)]
  · by_cases c : y ≤ k ∧ k < y + (64 + l)
    · rw [rd_splice_in c.1 (by omega) (by simp only [size_splice]; omega), rd_splice_in c.1 (by omega) (by omega)]
    · rw [rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by rw [size_zeros]; omega), rd_splice_out (by omega)]
theorem tab_own (l : List FP) : tab l.length (l.getD · 0) = l := by
  apply List.ext_getElem (by rw [tab_len])
  intro i _ h
  simp [tab, h]
end Threshold.JPf
