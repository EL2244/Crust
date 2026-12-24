import MoulinProg.KDealC
/-! Contract: round 2. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kCat {a : Vec} {T : Nat → Bytes} {pos : Nat → Nat} {n : Nat} (h0 : pos 0 ≤ a.size) (hs : ∀ k, k < n → pos (k + 1) = pos k + (T k).length)
    (h : ∀ k, k < n → Has a (pos k) (T k)) : Has a (pos 0) ((List.range n).flatMap T) ∧ pos n = pos 0 + ((List.range n).flatMap T).length := by
  induction n with
  | zero => exact ⟨⟨h0, by simp [cut]⟩, rfl⟩
  | succ n ih =>
    obtain ⟨a1, a2⟩ := ih (fun k hk => hs k (by omega)) fun k hk => h k (by omega)
    rw [flatMap_range_succ, Has.append, ← a2, List.length_append, hs n (by omega)]
    exact ⟨⟨a1, h n (by omega)⟩, by omega⟩
theorem kIds {l : List Place} (hl : l.Pairwise (· < ·)) {T : Place → Bytes} (h : ∀ j, j ∉ l → T j = []) :
    ids.flatMap T = (List.range l.length).flatMap fun k => T l[k]! := by
  have a : ∀ m : List Place, m.flatMap T = (m.filter (· ∈ l)).flatMap T := fun m => by
    induction m with
    | nil => rfl
    | cons j m ih => by_cases e : j ∈ l <;> simp [List.filter_cons, e, ih, h]
  have b : ids.filter (· ∈ l) = l := by
    have n1 : ids.Pairwise (· < ·) := List.pairwise_lt_finRange 256
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun x y _ _ h1 h2 => absurd h1 (Fin.lt_asymm h2)) (n1.filter _) hl ?_
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange 256).filter _) (hl.imp fun {a b} x e => by subst e; exact absurd x (Fin.lt_irrefl _))).2 fun x => ?_
    simp [ids]
  rw [a, b]
  conv => lhs; rw [show l = (List.range l.length).map fun k => l[k]! from List.ext_getElem (by simp) fun k h1 _ => by simp [h1]]
  rw [List.flatMap_map]
section
variable (R : Par) (i : Place)
/-- The length of a piece in each modulus, the length of all pieces for position k, and their place. -/
def kLP (kept : Bool) : Nat := lenP (ndeal (R.cntP kept) R.wd)
def kLQ (kept : Bool) : Nat := 3 * ndeal (R.cntQ kept) R.wd
noncomputable def kBit (kept : Bool) (k : Nat) : Nat := bit (R.Sends kept i R.places[k]!)
noncomputable def kPos (o k : Nat) : Nat := o + Num.sumN k fun k => kBit R i false k * (kLP R false + kLQ R false) + kBit R i true k * (kLP R true + kLQ R true)
end
theorem kPos_succ (R : Par) (i : Place) (o k : Nat) : kPos R i o (k + 1) = kPos R i o k +
    (kBit R i false k * kLP R false + kBit R i false k * kLQ R false + kBit R i true k * kLP R true + kBit R i true k * kLQ R true) := by
  unfold kPos; rw [sumN_succ, Nat.mul_add, Nat.mul_add]; omega
theorem kPos_mono (R : Par) (i : Place) (o : Nat) {k k' : Nat} (h : k ≤ k') : kPos R i o k ≤ kPos R i o k' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [kPos_succ]; omega
theorem kSum_filter {l : List Place} (Q : Place → Prop) [DecidablePred Q] (n : Nat) (h : n ≤ l.length) :
    Num.sumN n (fun k => bit (Q l[k]!)) = ((l.take n).filter Q).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem h, List.filter_append, List.length_append, getElem!_pos l n h]
    by_cases e : Q l[n] <;> simp [bit, e]
theorem kSum_mul (n c : Nat) (f : Nat → Nat) : Num.sumN n (fun k => f k * c) = Num.sumN n f * c := by
  induction n with
  | zero => simp [Num.sumN]
  | succ n ih => rw [sumN_succ, sumN_succ, ih, Nat.add_mul]
theorem kSum_add (n : Nat) (f g : Nat → Nat) : Num.sumN n (fun k => f k + g k) = Num.sumN n f + Num.sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, sumN_succ, sumN_succ, ih]; omega
section
variable {R : Par} {i : Place} {hd : Vec} (up : ¬ R.pk) (ok : R.Ok) (hh : Params R i hd)
include up ok
theorem kCount (kept : Bool) : Num.sumN R.places.length (kBit R i kept) ≤ (if kept then R.places.length else R.D.length) - R.f - 1 := by
  have G := geo up ok; have nm := G.num kept; have ln := G.len
  unfold kBit
  rw [kSum_filter (fun j => R.Sends kept i j) _ (Nat.le_refl _), List.take_length]
  have key : ∀ l : List Place, l.Nodup → (∀ a ∈ l, R.Sends kept i a) → l.length ≤ (if kept then R.places.length else R.D.length) - R.f - 1 := by
    intro l h1 h2
    rcases l with _ | ⟨x, l⟩
    · exact Nat.zero_le _
    obtain ⟨s1, s2, s3, -⟩ := G.seeded_facts kept (h2 x List.mem_cons_self).1
    have := List.Nodup.length_le_of_subset (l₂ := R.recv kept) (List.nodup_append.2 ⟨h1, s2, fun a ha b hb e => (h2 a ha).2.2.2 (e ▸ hb)⟩)
      fun a ha => (List.mem_append.1 ha).elim (fun h => (h2 a h).2.1) fun h => s1 h
    rw [List.length_append, s3] at this
    generalize (x :: l).length = z at this ⊢
    by_cases k : R.kind = .reshare <;> cases kept <;> simp [Par.recv, Par.deg, k] at this ⊢
    · rw [ln.2.2.2.2.2.2.2.2 k]; omega
    · omega
    · omega
    · omega
  exact key _ (G.nodup.filter _) fun a ha => of_decide_eq_true (List.mem_filter.1 ha).2
theorem kPos_le (o : Nat) : kPos R i o R.places.length ≤ o + mxK R := by
  unfold kPos mxK
  rw [kSum_add, kSum_mul, kSum_mul]
  have a := Nat.mul_le_mul (kCount (i := i) up ok false) (show kLP R false + kLQ R false ≤ 6 * ndeal (R.cntP false) R.wd + 3 * ndeal (R.cntQ false) R.wd by
    unfold kLP kLQ lenP; omega)
  have b := Nat.mul_le_mul (kCount (i := i) up ok true) (show kLP R true + kLQ R true ≤ 6 * ndeal (R.cntP true) R.wd + 3 * ndeal (R.cntQ true) R.wd by
    unfold kLP kLQ lenP; omega)
  simp only [Bool.false_eq_true, if_false, if_true] at a b
  omega
include hh
theorem dealOff_spec {off g0 g1 d : Vec} {o : Nat} (h : off.size = 1024) (h0 : IsGeo R false g0) (h1 : IsGeo R true g1) (hd' : IsD R d) (ho : o < 2 ^ 41) :
    j_dealOff.Does O [o] [off, hd, g0, g1, d] fun r out => (out 0).size = 1024 ∧ r = kPos R i o R.places.length ∧ ∀ k, k < R.places.length →
      rd (out 0) (4 * k) = kPos R i o k ∧ rd (out 0) (4 * k + 1) = kPos R i o k + kBit R i false k * kLP R false ∧
      rd (out 0) (4 * k + 2) = kPos R i o k + kBit R i false k * kLP R false + kBit R i false k * kLQ R false ∧
      rd (out 0) (4 * k + 3) = kPos R i o k + kBit R i false k * kLP R false + kBit R i false k * kLQ R false + kBit R i true k * kLP R true := by
  have G := geo up ok; have ln := G.len; have cn := counts up ok; have pl := places_small up ok hh; have pe := kPos_le (i := i) up ok o
  obtain ⟨-, -, -, -, -, -, e7, e8, -⟩ := hh.par
  have sz := hh.size; have bh := hh.bnd; obtain ⟨p1, p2⟩ := hh.pos
  obtain ⟨g7, -, gw, -⟩ := h0.get
  have g7' := h1.get.1
  obtain ⟨ds, -, -, -, -, -, -, -, -, -, -, -, -, d12, d13, d14, d15, -⟩ := hd'.all
  have w : 2 ≤ R.wd := by omega
  have a1 := ndeal_le (c := R.cntP false) w; have a2 := ndeal_le (c := R.cntP true) w
  have a3 := ndeal_le (c := R.cntQ false) w; have a4 := ndeal_le (c := R.cntQ true) w
  have q1 : (rd d 12 + rd g0 1 - 1) / rd g0 1 = ndeal (R.cntP false) R.wd := by rw [d12, gw]; rfl
  have q2 : (rd d 13 + rd g0 1 - 1) / rd g0 1 = ndeal (R.cntP true) R.wd := by rw [d13, gw]; rfl
  have q3 : (rd d 14 + rd g0 1 - 1) / rd g0 1 = ndeal (R.cntQ false) R.wd := by rw [d14, gw]; rfl
  have q4 : (rd d 15 + rd g0 1 - 1) / rd g0 1 = ndeal (R.cntQ true) R.wd := by rw [d15, gw]; rfl
  have sd : ∀ kept g k, IsGeo R kept g → k < R.places.length → j_sends.Does O [rd hd 10, k] [g] fun r _ => r = kBit R i kept k := fun kept g k hg h =>
    (sends_spec O up ok hh hg p1 h).mono fun r _ e => by rw [e, p2]; rfl
  generalize eP : kPos R i o = pos at pe
  have ps := fun k => kPos_succ R i o k
  have pm := fun k k' (h : k ≤ k') => kPos_mono R i o h
  rw [eP] at ps pm
  have p0 : pos 0 = o := by rw [← eP]; rfl
  vc_start
  vc_step 1
  vc_for r = pos k ∧ ∀ u, u < k → rd off (4 * u) = pos u ∧ rd off (4 * u + 1) = pos u + kBit R i false u * kLP R false ∧
      rd off (4 * u + 2) = pos u + kBit R i false u * kLP R false + kBit R i false u * kLQ R false ∧
      rd off (4 * u + 3) = pos u + kBit R i false u * kLP R false + kBit R i false u * kLQ R false + kBit R i true u * kLP R true
  · exact ⟨by omega, nofun⟩
  · have b1 := ps k; have b2 := pm (k + 1) R.places.length (by omega)
    vc_call (sd false _ k h0 (by omega))
    vc_call (sd true _ k h1 (by omega))
    have ba : kBit R i false k ≤ 1 := bit_le
    have bb : kBit R i true k ≤ 1 := bit_le
    vc
    rw [q1, show lenZ 16291530649 = lenP from funext lenZ_P] at h_j_bytes_0
    rw [q2, show lenZ 16291530649 = lenP from funext lenZ_P] at h_j_bytes
    rw [h_j_bytes_0.1, h_j_sends_0] at hr_0
    rw [q3, h_j_sends_0, Nat.mul_assoc] at hr_1
    rw [h_j_bytes.1, h_j_sends] at hr_2
    rw [q4, h_j_sends, Nat.mul_assoc] at hr
    unfold kLP kLQ at *
    refine ⟨by omega, fun u hu => ?_⟩
    simp only [rd_wr, size_wr, sz_off]
    by_cases z : u = k
    · subst z
      refine ⟨?_, ?_, ?_, ?_⟩ <;> repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      all_goals omega
    · obtain ⟨c1, c2, c3, c4⟩ := inv.2 u (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] <;> assumption
  · vc
    exact ⟨by omega, by rw [inv.1]; congr 1; omega, fun k hk => inv.2 k (by omega)⟩
end
end Threshold.JPf
