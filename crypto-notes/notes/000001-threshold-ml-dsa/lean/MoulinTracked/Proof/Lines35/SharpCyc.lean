import MoulinTracked.Proof.Lines35.LibNamesAsA
import MoulinTracked.Proof.Lines35.LibNamesL2B
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

abbrev Cyc (ι : Type) (XS : ℕ) := (ι × ι × ι × ι) × (Fin XS × Fin XS × Fin XS × Fin XS)

def Closed (G : PLines ι Pt XS) (t : Cyc ι XS) : Prop :=
  t.1.2.2.2 ≠ t.1.1 ∧ t.1.1 ≠ t.1.2.1 ∧ t.1.2.1 ≠ t.1.2.2.1 ∧ t.1.2.2.1 ≠ t.1.2.2.2 ∧
  G.pt t.1.2.2.2 t.2.1 = G.pt t.1.1 t.2.1 ∧ G.pt t.1.1 t.2.2.1 = G.pt t.1.2.1 t.2.2.1 ∧
  G.pt t.1.2.1 t.2.2.2.1 = G.pt t.1.2.2.1 t.2.2.2.1 ∧ G.pt t.1.2.2.1 t.2.2.2.2 = G.pt t.1.2.2.2 t.2.2.2.2

structure Reads (G : PLines ι Pt XS) (t : Cyc ι XS) (S : Names.Sub ι XS) : Prop where
  closed : Closed G t
  ac : t.1.1 ≠ t.1.2.2.1
  bd : t.1.2.1 ≠ t.1.2.2.2
  wx : t.2.1 ≠ t.2.2.1
  xy : t.2.2.1 ≠ t.2.2.2.1
  yz : t.2.2.2.1 ≠ t.2.2.2.2
  zw : t.2.2.2.2 ≠ t.2.1
  lns : lns S = {t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2}
  sa : S t.1.1 = {t.2.1, t.2.2.1}
  sb : S t.1.2.1 = {t.2.2.1, t.2.2.2.1}
  sc : S t.1.2.2.1 = {t.2.2.2.1, t.2.2.2.2}
  sd : S t.1.2.2.2 = {t.2.2.2.2, t.2.1}

variable {G : PLines ι Pt XS} {D : ℕ} {S : Names.Sub ι XS}

lemma mem_lns {b : ι} {x : Fin XS} (h : x ∈ S b) : b ∈ lns S := mem_filter.2 ⟨mem_univ _, x, h⟩

lemma edges_ge (hG : Geo8 G D) (hS : EvenS G S) (h2 : ∀ a ∈ lns S, Even (S a).card) {a : ι} (ha : a ∈ lns S) :
    (S a).card + 2 * ((lns S).erase a).card ≤ (inc S).card ∧ 3 * (S a).card + 2 ≤ (inc S).card := by
  have h1 := lines_ge hG hS h2 ha
  have h3 : 2 * ((lns S).erase a).card ≤ ∑ b ∈ (lns S).erase a, (S b).card := by
    rw [card_eq_sum_ones, mul_sum]
    refine sum_le_sum fun b hb => ?_
    have hb' := (mem_erase.1 hb).2
    have := card_pos.2 (mem_filter.1 hb').2
    obtain ⟨j, hj⟩ := h2 b hb'
    omega
  rw [card_inc, ← add_sum_erase _ _ ha]
  omega

lemma next_pos {T : Finset (Fin XS)} (h : T.card = 2) {x : Fin XS} (hx : x ∈ T) : ∃ y, x ≠ y ∧ T = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 h
  rcases mem_insert.1 hx with rfl | hx
  · exact ⟨v, huv, rfl⟩
  · obtain rfl := mem_singleton.1 hx
    exact ⟨u, huv.symm, pair_comm _ _⟩

theorem exists_reads (hG : Geo8 G D) (hS : EvenS G S) (h2 : ∀ a ∈ lns S, Even (S a).card) (h8 : (inc S).card = 8)
    {a : ι} {w : Fin XS} (hw : w ∈ S a) : ∃ t : Cyc ι XS, t.1.1 = a ∧ t.2.1 = w ∧ Reads G t S := by
  have two : ∀ {b x}, x ∈ S b → (S b).card = 2 := fun {b x} h => by
    have := (edges_ge hG hS h2 (mem_lns h)).2
    have := card_pos.2 ⟨x, h⟩
    obtain ⟨j, hj⟩ := h2 b (mem_lns h)
    omega
  have four : (lns S).card = 4 := by
    have e : ∑ b ∈ lns S, (S b).card = ∑ _b ∈ lns S, 2 := sum_congr rfl fun b hb => by
      obtain ⟨x, hx⟩ := (mem_filter.1 hb).2; exact two hx
    rw [← card_inc, h8, sum_const, smul_eq_mul] at e
    omega
  obtain ⟨x, wx, sa⟩ := next_pos (two hw) hw
  obtain ⟨b, ba, xb, pb⟩ := other_line hG hS (show x ∈ S a by simp [sa])
  obtain ⟨y, xy, sb⟩ := next_pos (two xb) xb
  obtain ⟨c, cb, yc, pc⟩ := other_line hG hS (show y ∈ S b by simp [sb])
  obtain ⟨z, yz, sc⟩ := next_pos (two yc) yc
  obtain ⟨d, dc, zd, pd⟩ := other_line hG hS (show z ∈ S c by simp [sc])
  obtain ⟨v, zv, sd⟩ := next_pos (two zd) zd
  obtain ⟨e, ed, ve, pe⟩ := other_line hG hS (show v ∈ S d by simp [sd])
  have ca : c ≠ a := fun h => ba (hG.once b a x y xy pb (h ▸ pc.symm))
  have db : d ≠ b := fun h => cb (hG.once c b y z yz pc (h ▸ pd.symm))
  have da : d ≠ a := fun h => xy (hG.tri a b c x y z ba.symm cb.symm ca.symm pb.symm pc.symm (h ▸ pd.symm))
  have hl : lns S = {a, b, c, d} := by
    refine (eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [mem_lns hw, mem_lns xb, mem_lns yc, mem_lns zd]
    · rw [four, card_insert_of_notMem (by simp [ba.symm, ca.symm, da.symm]),
        card_insert_of_notMem (by simp [cb.symm, db.symm]), card_pair dc.symm]
  have ea : e = a := by
    have := mem_lns ve
    rw [hl] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h | h
    · exact h
    · exact absurd (hG.tri b c d y z v cb.symm dc.symm db.symm pc.symm pd.symm (h ▸ pe.symm)) yz
    · exact absurd (hG.once d c z v zv pd (h ▸ pe.symm)) dc
    · exact absurd h ed
  subst ea
  have vw : v = w := by
    rw [sa] at ve
    rcases mem_insert.1 ve with h | h
    · exact h
    · obtain rfl := mem_singleton.1 h
      exact absurd (hG.tri b c d y z v cb.symm dc.symm db.symm pc.symm pd.symm (pe.symm.trans pb.symm)) yz
  subst vw
  exact ⟨((e, b, c, d), v, x, y, z), rfl, rfl,
    ⟨⟨da, ba.symm, cb.symm, dc.symm, pe.symm, pb.symm, pc.symm, pd.symm⟩, ca.symm, db.symm, wx, xy, yz, zv, hl, sa, sb,
      sc, sd⟩⟩

lemma Reads.unique {t : Cyc ι XS} {S S' : Names.Sub ι XS} (h : Reads G t S) (h' : Reads G t S') : S = S' := by
  funext u
  by_cases hu : u ∈ Names.lns S
  · rw [h.lns] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [h.sa.trans h'.sa.symm, h.sb.trans h'.sb.symm, h.sc.trans h'.sc.symm, h.sd.trans h'.sd.symm]
  · rw [S_empty hu, S_empty (show u ∉ Names.lns S' by rw [h'.lns, ← h.lns]; exact hu)]

theorem sum_cycles (hG : Geo8 G D) (Φ : Names.Sub ι XS → ℝ) (Ψ : Cyc ι XS → ℝ) (hΨ : ∀ t, 0 ≤ Ψ t)
    (hodd : ∀ S, (∃ a, Odd (S a).card) → Φ S = 0) (h : ∀ t S, Reads G t S → Φ S ≤ Ψ t) :
    8 * ∑ S ∈ univ.filter (fun S : Names.Sub ι XS => EvenS G S ∧ (inc S).card = 8), Φ S ≤
      ∑ t ∈ univ.filter (Closed G), Ψ t := by
  set F := univ.filter fun S : Names.Sub ι XS => EvenS G S ∧ (inc S).card = 8 ∧ ∀ a, Even (S a).card with hF
  have e1 : ∑ S ∈ univ.filter (fun S : Names.Sub ι XS => EvenS G S ∧ (inc S).card = 8), Φ S = ∑ S ∈ F, Φ S := by
    refine (sum_subset (fun S hS => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.1, (mem_filter.1 hS).2.2.1⟩)
      fun S hS hn => hodd S ?_).symm
    by_contra hc
    exact hn (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.1, (mem_filter.1 hS).2.2,
      fun a => Nat.not_odd_iff_even.1 fun ho => hc ⟨a, ho⟩⟩)
  have e2 : 8 * ∑ S ∈ F, Φ S = ∑ p ∈ F.sigma (fun S => inc S), Φ p.1 := by
    rw [sum_sigma, mul_sum]
    exact sum_congr rfl fun S hS => by simp [(mem_filter.1 hS).2.2.1]
  have ex : ∀ p ∈ F.sigma (fun S => inc S), ∃ t : Cyc ι XS, t.1.1 = p.2.1 ∧ t.2.1 = p.2.2 ∧ Reads G t p.1 :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := mem_sigma.1 hp
      obtain ⟨a1, a2, a3⟩ := (mem_filter.1 h1).2
      exact exists_reads hG a1 (fun a _ => a3 a) a2 (mem_inc.1 h2)
  choose f f1 f2 f3 using ex
  rw [e1, e2, ← sum_attach]
  refine (sum_le_sum fun p _ => h _ _ (f3 p.1 p.2)).trans ?_
  rw [← sum_image (s := (F.sigma fun S => inc S).attach) (g := fun p => f p.1 p.2) (f := Ψ) ?_]
  · refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => hΨ t
    obtain ⟨p, -, rfl⟩ := mem_image.1 ht
    exact mem_filter.2 ⟨mem_univ _, (f3 p.1 p.2).closed⟩
  · rintro ⟨⟨S, a, w⟩, hp⟩ - ⟨⟨S', a', w'⟩, hp'⟩ - he
    have he : f _ hp = f _ hp' := he
    obtain rfl : S = S' := (f3 _ hp).unique (he ▸ f3 _ hp')
    obtain rfl : a = a' := (f1 _ hp).symm.trans ((congrArg (fun t => t.1.1) he).trans (f1 _ hp'))
    obtain rfl : w = w' := (f2 _ hp).symm.trans ((congrArg (fun t => t.2.1) he).trans (f2 _ hp'))
    rfl

end MoulinTracked.Proof.Lines35.Sharp
