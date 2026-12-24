import HelpedWhiteout.Proof.BookShareInv
/-! # Under either rule of an operator, the dealt batches in the order of age are dealt in turn -/
noncomputable section
namespace HelpedWhiteout.Book.Share
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {l : List (Event n D ι X Y)} {b b' : Batch n D ι}

/-- The latest time at which an honest maker drew the nonce that the batch lists for it. -/
def age (B : Board n) (l : List (Event n D ι X Y)) (b : Batch n D ι) : ℕ :=
  {h ∈ range l.length | ∃ i ∈ b.M \ B.C, At l h (.hello i (b.nonce i))}.sup id
/-- Each Deal has `m` makers, and the party drew the nonce that it lists. -/
def Formed (B : Board n) (l : List (Event n D ι X Y)) : Prop :=
  ∀ j b sv o, .dealt j b sv o ∈ l → #b.M = B.m ∧ .hello j (b.nonce j) ∈ l

theorem le_age {i : Fin n} {h : ℕ} (hi : i ∈ b.M \ B.C) (hh : At l h (.hello i (b.nonce i))) : h ≤ age B l b :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hh.lt, i, hi, hh⟩)
theorem age_lt (hT : Times l) (hF : Formed B l) {t j sv o} (ht : At l t (.dealt j b sv o)) : age B l b < t := by
  obtain ⟨u, hu⟩ := at_of_mem (hF j b sv o ht.mem).2
  have h0 : (⊥ : ℕ) < t := (Nat.zero_le u).trans_lt (hT.before t j b sv o u j ht hu)
  refine (Finset.sup_lt_iff h0).mpr fun h hh => ?_
  obtain ⟨-, i, -, hi⟩ := mem_filter.mp hh
  exact hT.before t j b sv o h i ht hi
/-- A party deals the older batch first. -/
theorem deal_lt (hT : Times l) (hF : Formed B l) {t t' j sv sv' o'} (hj : j ∈ b.M \ B.C) (hne : b ≠ b')
    (hle : age B l b ≤ age B l b') (ht : At l t (.dealt j b sv false)) (ht' : At l t' (.dealt j b' sv' o')) : t < t' := by
  rcases lt_trichotomy t t' with h | rfl | h
  · exact h
  · cases ht.eq ht'
    exact absurd rfl hne
  · obtain ⟨u, hu, -, hd⟩ := hT.newer t j b sv ht
    have h₁ := hd t' h b' sv' o' ht'
    have h₂ := age_lt hT hF ht'
    have h₃ := le_age hj hu
    omega
theorem finite_dealt (B : Board n) (l : List (Event n D ι X Y)) : {b | Dealt B l b}.Finite := by
  refine (List.finite_toSet (l.filterMap fun e => match e with | .dealt _ b _ _ => some b | _ => none)).subset ?_
  rintro b ⟨⟨j, hj⟩, h⟩
  obtain ⟨sv, o, h⟩ := h j hj
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩
/-- Two dealt batches share more than `g` honest makers. -/
theorem shared (hF : Formed B l) {g : ℕ} (hC : #B.C ≤ B.f) (hg : n + B.f + g < 2 * B.m) (hb : Dealt B l b) (hb' : Dealt B l b') :
    g < #((b.M ∩ b'.M) \ B.C) := by
  have hm : ∀ c, Dealt B l c → #c.M = B.m := fun c ⟨⟨j, hj⟩, h⟩ => by
    obtain ⟨sv, o, h⟩ := h j hj
    exact (hF j c sv o h).1
  have h₁ := card_union_add_card_inter b.M b'.M
  have h₂ : #(b.M ∪ b'.M) ≤ n := by simpa using card_le_univ (b.M ∪ b'.M)
  have h₃ := le_card_sdiff B.C (b.M ∩ b'.M)
  have h₄ := hm b hb
  have h₅ := hm b' hb'
  omega
theorem left {j : Fin n} (h : j ∈ (b.M ∩ b'.M) \ B.C) : j ∈ b.M \ B.C :=
  mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
theorem right {j : Fin n} (h : j ∈ (b.M ∩ b'.M) \ B.C) : j ∈ b'.M \ B.C :=
  mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).2, (mem_sdiff.mp h).2⟩

theorem turn_of_steady (hT : Times l) (hF : Formed B l) {g : ℕ} (hS : Steady B l g) (hb : Dealt B l b) (hb' : Dealt B l b')
    (hg : g < #((b.M ∩ b'.M) \ B.C)) (hne : b ≠ b') (hle : age B l b ≤ age B l b') : InTurn l b b' := by
  obtain ⟨j, hj, hr⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hS hg)
  have hr : .restore j ∉ l := fun h => hr (mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2, h⟩)
  obtain ⟨sv, o, h⟩ := hb.2 j (left hj)
  obtain ⟨sv', o', h'⟩ := hb'.2 j (right hj)
  obtain ⟨t, ht⟩ := at_of_mem h
  obtain ⟨t', ht'⟩ := at_of_mem h'
  obtain rfl : o = false := by
    cases o
    · rfl
    · exact absurd (hT.aged t j b sv ht) hr
  rcases hT.line t t' j b sv _ b' sv' o' ht ht' (deal_lt hT hF (left hj) hne hle ht ht') with ⟨r, h₁, -⟩ | h₁
  · exact absurd h₁.mem hr
  · exact ⟨j, sv, _, sv', o', h, h', h₁⟩

theorem turn_of_recovers (hT : Times l) (hF : Formed B l) {g : ℕ} (hR : Recovers B l g) (hb : Dealt B l b) (hb' : Dealt B l b')
    (hg : g < #((b.M ∩ b'.M) \ B.C)) (hne : b ≠ b') (hle : age B l b ≤ age B l b')
    (hn : ∀ c, Dealt B l c → age B l c ≤ age B l b ∨ age B l b' ≤ age B l c) : InTurn l b b' := by
  by_contra hno
  have hr : ∀ j ∈ (b.M ∩ b'.M) \ B.C, ∃ r, At l r (.restore j) ∧ age B l b < r ∧ r < age B l b' := fun j hj => by
    obtain ⟨sv, o, h⟩ := hb.2 j (left hj)
    obtain ⟨sv', o', h'⟩ := hb'.2 j (right hj)
    obtain ⟨t, ht⟩ := at_of_mem h
    obtain ⟨t', ht'⟩ := at_of_mem h'
    obtain rfl := hR.2 _ _ _ _ h
    obtain rfl := hR.2 _ _ _ _ h'
    rcases hT.line t t' j b sv _ b' sv' _ ht ht' (deal_lt hT hF (left hj) hne hle ht ht') with ⟨r, h₁, h₂, h₃⟩ | h₁
    · obtain ⟨u, hu, h₄, -⟩ := hT.newer t' j b' sv' ht'
      exact ⟨r, h₁, (age_lt hT hF ht).trans h₂, (h₄ r h₃ h₁).trans_le (le_age (right hj) hu)⟩
    · exact absurd ⟨j, sv, _, sv', _, h, h', h₁⟩ hno
  choose! r hr using hr
  obtain ⟨k, hk, hmax⟩ := exists_max_image _ r (card_pos.mp ((Nat.zero_le g).trans_lt hg))
  obtain ⟨u, l₀, hl, hl₀⟩ := (hr k hk).1.split
  have hlen : (Event.restore k :: l₀).length = r k + 1 := by simp [hl₀]
  generalize Event.restore k :: l₀ = l' at hl hlen
  subst hl
  refine absurd (hR.1 l' (List.suffix_append _ _)) (not_le.mpr (hg.trans_le (card_le_card fun j hj => ?_)))
  obtain ⟨h₁, h₂, -⟩ := hr j hj
  have h₃ := hmax j hj
  obtain ⟨l₁, l₂, rfl, h₄⟩ := (h₁.below.resolve_right fun h => by omega).split
  refine mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2, l₁, l₂, rfl, ?_⟩
  rintro ⟨c, hc, hjc, hx⟩
  have hjc : j ∈ c.M \ B.C := mem_sdiff.mpr ⟨hjc, (mem_sdiff.mp hj).2⟩
  obtain ⟨v, hv, hx⟩ := at_above (.restore j :: l₂) hx
  have h₅ := le_age hjc (hx.append u)
  obtain ⟨sv, o, hd⟩ := hc.2 j hjc
  obtain ⟨t, ht⟩ := at_of_mem hd
  have h₆ := age_lt hT hF (ht.append u)
  have h₇ := ht.lt
  have h₈ := (hr k hk).2.2
  have hc' : Dealt B (u ++ (l₁ ++ .restore j :: l₂)) c :=
    ⟨hc.1, fun i hi => (hc.2 i hi).imp fun _ h => h.imp fun _ h => List.mem_append_right _ h⟩
  have h₉ := hn c hc'
  rw [List.length_cons] at hv
  omega
end HelpedWhiteout.Book.Share

namespace HelpedWhiteout.Book
theorem shares_of (h : Facts) : Shares all := by
  intro n D ι X Y B hB s hs ⟨g, hg, hop⟩
  have hT := (Share.timed hs).toTimes
  have hF : Share.Formed B s.log := fun j b sv o hd =>
    have := (h n D ι X Y B s hs).dealt j b sv o hd
    ⟨this.2.2.1.1, this.2.2.2.2.1⟩
  refine Share.chain_of_age (Share.finite_dealt B s.log) (Share.age B s.log) _ fun b hb b' hb' hne hle hn => ?_
  have hc := Share.shared hF hB.1 hg hb hb'
  exact hop.elim (fun hS => Share.turn_of_steady hT hF hS hb hb' hc hne hle)
    fun hR => Share.turn_of_recovers hT hF hR hb hb' hc hne hle hn
end HelpedWhiteout.Book
