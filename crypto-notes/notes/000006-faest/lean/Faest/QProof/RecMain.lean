import Faest.QProof.RecEnd
import Faest.QProof.Run
/-! The induction over the program. -/
namespace Faest
namespace Rc
open Prog
variable {m d : Nat} {L : List Query} {tags : List Tag} {P : Fn m → Cache m → Prop} {n : Nat} {δ r : Tag → Rat}
  {r0 : Rat}

noncomputable def Val (L : List Query) (p : QProg (FRO m) m d Bool) (g : PState m d) : Rat :=
  E0 L fun H => p.erase.run H (g H) b2r
def cost (tags : List Tag) (r : Tag → Rat) (r0 : Rat) (nt : Tag → Nat) : Rat := lsum tags (fun t => nt t * r t) + r0
def fee (tags : List Tag) (r : Tag → Rat) (b : Tag → Bool) : Rat := lsum tags fun t => if b t then r t else 0

theorem b2r_range (b : Bool) : 0 ≤ b2r b ∧ b2r b ≤ 1 := by cases b <;> simp [b2r] <;> decide
theorem cost_pos (hr : ∀ t ∈ tags, 0 < r t) (h0 : 0 < r0) (nt) : r0 ≤ cost tags r r0 nt := by
  have _ := h0
  have := lsum_nonneg (l := tags) (f := fun t => (nt t : Rat) * r t) fun t ht =>
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (hr t ht))
  unfold cost; grind
theorem cost_step {nt : Tag → Nat} {b : Tag → Bool} (h : ∀ t ∈ tags, b t = true → 1 ≤ nt t) :
    cost tags r r0 nt = cost tags r r0 (fun t => if b t then nt t - 1 else nt t) + fee tags r b := by
  have : lsum tags (fun t => nt t * r t) = lsum tags fun t =>
      ((if b t then nt t - 1 else nt t : Nat) : Rat) * r t + if b t then r t else 0 :=
    lsum_congr fun t ht => by
      split
      · rename_i e
        obtain ⟨k, hk⟩ : ∃ k, nt t = k + 1 := ⟨nt t - 1, by have := h t ht e; omega⟩
        rw [hk, Nat.add_sub_cancel]; push_cast; grind
      · grind
  unfold cost fee; rw [this, lsum_add]; grind
theorem fee_ge (hr : ∀ t ∈ tags, 0 < r t) {b : Tag → Bool} {t} (ht : t ∈ tags) (e : b t = true) :
    r t ≤ fee tags r b := by
  have := le_lsum_of_mem (l := tags) (f := fun t => if b t then r t else 0)
    (fun t ht => by have := hr t ht; split <;> grind) ht
  simpa [e, fee] using this
theorem fee_nonneg (hr : ∀ t ∈ tags, 0 < r t) (b : Tag → Bool) : 0 ≤ fee tags r b :=
  lsum_nonneg fun t ht => by have := hr t ht; split <;> grind

theorem tri_step (hr : ∀ t ∈ tags, 0 < r t) (h0 : 0 < r0) {nt : Tag → Nat} {b : Tag → Bool}
    (h : ∀ t ∈ tags, b t = true → 1 ≤ nt t) {x y z N : Rat} (hN : 0 ≤ N)
    (h1 : Tri x y (cost tags r r0 fun t => if b t then nt t - 1 else nt t) N)
    (h2 : y ≤ z ∨ (0 < fee tags r b ∧ Tri y z (fee tags r b) N)) : Tri x z (cost tags r r0 nt) N := by
  have c := cost_pos hr h0 fun t => if b t then nt t - 1 else nt t
  have f := fee_nonneg hr b
  rw [cost_step h]
  rcases h2 with h2 | ⟨p, h2⟩
  · exact h1.mono Rat.le_refl h2 ⟨by grind, by grind⟩ ⟨hN, Rat.le_refl⟩
  · exact h1.trans h2 (by grind) p hN

theorem dedupe (l : List Query) : ∃ R : List Query, R.Nodup ∧ R.length ≤ l.length ∧ ∀ a, a ∈ R ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨R, a, b, c⟩ := ih
    by_cases e : x ∈ R
    · exact ⟨R, a, by simp; omega, fun y => by have := c x; have := c y; grind⟩
    · exact ⟨x :: R, List.nodup_cons.2 ⟨e, a⟩, by simpa, fun y => by simp [c]⟩

theorem run_zero (H : Fn m) (p : QProg (RO m) m d Bool) {ψ : QState d} (h : ∀ w, ψ w = 0) : p.run H ψ b2r = 0 := by
  have q := run_QF H p b2r_range
  have a := q.le ψ
  rw [qnorm_eq, lsum_congr (g := fun _ => 0) fun w _ => by rw [h]; simp, lsum_zero] at a
  exact Rat.le_antisymm a (q.nonneg ψ)

theorem val_query (q : Query × Bool) (k : BitVec m → QProg (FRO m) m d Bool) (g : PState m d) :
    Val L (.query q k) g = lsum Enum.elems fun y => Val L (k y) (app vc q.1 y g) := by
  unfold Val E0
  rw [← Es_lsum]
  refine Es_congr fun H => ?_
  show (k (H q.1)).erase.run H (g H) b2r = _
  rw [lsum_congr (g := fun y => ind (y = H q.1) * (k (H q.1)).erase.run H (g H) b2r) fun y _ => ?_, lsum_mul_right,
    lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]
  by_cases e : y = H q.1
  · subst e; rw [ind_true rfl, Rat.one_mul]; congr 1; funext w; simp [app, vc]
  · rw [ind_false e, Rat.zero_mul]; exact run_zero _ _ fun w => by simp [app, vc, Ne.symm e]

def Leaf (P : Fn m → Cache m → Prop) (H : Fn m) (b : Bool) (c : Cache m) (ign : List Query) : Prop :=
  b = true → P H (c.filter fun e => e.1 ∉ ign)

theorem gate_ne {U : Fin d → Fin d → Rat} {ψ : QState d} {i} (h : applyGate U ψ i ≠ 0) : ∃ w, ψ w ≠ 0 :=
  Classical.byContradiction fun k => h (by
    rw [applyGate, sumFin_eq, lsum_congr (g := fun _ => 0) fun w _ => by
      rw [show ψ w = 0 from Classical.byContradiction fun z => k ⟨w, z⟩]; simp, lsum_zero])

theorem cut_eq (b : Fin d → Bool) (v) (g : PState m d) : (fun H => cut b v (g H)) = keep (b · = v) g := rfl

theorem main (hL : L.Nodup) (hP : RecP tags P n δ) (hr : ∀ t ∈ tags, 0 < r t ∧ 5 * δ t ≤ r t * r t)
    (hr0 : 0 < r0 ∧ (n : Rat) / 2 ^ m ≤ r0 * r0) (p : QProg (FRO m) m d Bool) :
    ∀ (c : Cache m) (ign : List Query) (nt : Tag → Nat) (t k : Nat) (g : PState m d), p.erase.Within L →
    (∀ τ ∈ tags, p.AtMost (fun q : Query × Bool => !q.2 && q.1.tag = τ) (·.tag = τ) (nt τ)) →
    p.AtMost (fun q : Query × Bool => q.1.tag ∈ tags) (·.tag ∈ tags) k → t + k ≤ n →
    Pot L (L.filter (·.tag ∈ tags)) (dg t) g ≤ 0 → (c.filter (·.1.tag ∈ tags)).length ≤ t → (∀ e ∈ c, e.1 ∈ L) →
    (∀ H w, g H w ≠ 0 → (∀ e ∈ c, H e.1 = e.2) ∧ p.AllLogF H c ign (Leaf P H)) →
    Tri (Val L p g) (Pot L (L.filter (·.tag ∈ tags)) (om P ign) g) (cost tags r r0 nt) (NL L g) := by
  have hn : (L.filter (·.tag ∈ tags)).Nodup := hL.filter _
  have mem : ∀ y, y ∈ L.filter (·.tag ∈ tags) ↔ y ∈ L ∧ y.tag ∈ tags := fun y => by simp
  have hT := fun y => (mem y).1
  have rp := fun t ht => (hr t ht).1
  have pn : ∀ ign (g : PState m d), 0 ≤ Pot L (L.filter (·.tag ∈ tags)) (om P ign) g :=
    fun _ g => Pot_nonneg (fun _ _ => ind_nonneg _) g
  have dn : ∀ t (g : PState m d), 0 ≤ Pot L (L.filter (·.tag ∈ tags)) (dg t) g :=
    fun _ g => Pot_nonneg (fun _ _ => ind_nonneg _) g
  generalize L.filter (·.tag ∈ tags) = LT at *
  induction p with
  | pure b =>
    intro c ign nt t k g _ _ _ htk _ hc hcL hs
    have cp := cost_pos rp hr0.1 nt
    cases b with
    | false =>
      have : Val L (.pure false) g = 0 := (Es_congr (g := fun _ => 0) fun H => Rat.zero_mul _).trans (Es_const ..)
      rw [this]
      exact Tri.of_le (Rat.add_nonneg (pn _ _) (Rat.mul_nonneg (sq_pos _) (NL_nonneg g))) (pn _ _) (NL_nonneg g)
    | true =>
      obtain ⟨R, r1, r2, r3⟩ := dedupe (((c.filter (·.1.tag ∈ tags)).filter (·.1 ∉ ign)).map (·.1))
      have r4 : ∀ a, a ∈ R ↔ ∃ e ∈ c, e.1 = a ∧ a.tag ∈ tags ∧ a ∉ ign := fun a => by
        rw [r3]; simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]; grind
      have ⟨y, hy⟩ : ∃ y : Fn m, ∀ H w, g H w ≠ 0 → ∀ e ∈ c, y e.1 = e.2 := by
        by_cases z : ∃ H w, g H w ≠ 0
        · obtain ⟨H, w, z⟩ := z; exact ⟨H, fun _ _ _ => (hs H w z).1⟩
        · exact ⟨fun _ => 0, fun H w k => (z ⟨H, w, k⟩).elim⟩
      refine (end_tri hP hn hT r1 (ign := ign) (fun x hx => ?_) ?_ hr0.2 y fun H w z => ⟨fun x hx => ?_, ?_⟩).mono
        Rat.le_refl Rat.le_refl ⟨Rat.le_of_lt hr0.1, cp⟩ ⟨NL_nonneg g, Rat.le_refl⟩
      · obtain ⟨e, a, rfl, b, b'⟩ := (r4 x).1 hx; exact ⟨(mem _).2 ⟨hcL e a, b⟩, b'⟩
      · have := List.length_filter_le (fun e : Query × BitVec m => decide (e.1 ∉ ign)) (c.filter (·.1.tag ∈ tags))
        rw [List.length_map] at r2; omega
      · obtain ⟨e, a, rfl, _⟩ := (r4 x).1 hx; rw [(hs H w z).1 e a, hy H w z e a]
      · refine hP.mono H _ _ (fun e he ht => ?_) ((hs H w z).2 rfl)
        have ⟨a, b⟩ := List.mem_filter.1 he
        exact mem_recd.2 ⟨(r4 _).2 ⟨e, a, rfl, ht, by simpa using b⟩, (hy H w z e a).symm⟩
  | unif j κ ih =>
    intro c ign nt t k g w a1 a2 htk hd hc hcL hs
    have := Tri.avg fun i => ih i c ign nt t k g (w i) (fun τ h => a1 τ h i) (a2 i) htk hd hc hcL
      fun H w z => ⟨(hs H w z).1, (hs H w z).2 i⟩
    rw [avg_const, avg_const] at this
    rwa [show Val L (.unif j κ) g = avg fun i => Val L (κ i) g from Es_avg ..]
  | gate U sh κ ih =>
    intro c ign nt t k g w a1 a2 htk hd hc hcL hs
    have le : ∀ ω : Fn m → Rat, (∀ H, 0 ≤ ω H) → ∀ g, Wt L ω (gateP U g) ≤ Wt L ω g := fun ω h g =>
      Es_mono fun H => Rat.mul_le_mul_of_nonneg_left (sh _) (h H)
    have cp := cost_pos rp hr0.1 nt
    exact (ih c ign nt t k (gateP U g) w a1 a2 htk
      (Rat.le_trans (Pot_op_le (comm_gate _ U) (fun S => le _ fun _ => ind_nonneg _) g) hd) hc hcL
      fun H w z => let ⟨w', z'⟩ := gate_ne z; hs H w' z').mono Rat.le_refl
      (Pot_op_le (comm_gate _ U) (fun S => le _ fun _ => ind_nonneg _) g) ⟨by grind, Rat.le_refl⟩
      ⟨NL_nonneg _, le _ (fun _ => by decide) g⟩
  | measure b κ ih =>
    intro c ign nt t k g w a1 a2 htk hd hc hcL hs
    have nd : [true, false].Nodup := by decide
    have hb : ∀ w, b w ∈ [true, false] := fun w => by cases b w <;> simp
    have pe := fun ω => Pot_fam_eq (L := L) (LT := LT) (l := [true, false]) (U := fun v => keep (b · = v))
      (fun _ => comm_keep _ _) (fun ω g => Wt_keep nd b hb ω g) ω g
    have := Tri.lsum (l := [true, false]) fun v hv => ih v c ign nt t k (keep (b · = v) g) (w v)
      (fun τ h => a1 τ h v) (a2 v) htk
      (Rat.le_trans (le_lsum_of_mem (f := fun v => Pot L LT (dg t) (keep (b · = v) g)) (fun _ _ => dn _ _) hv)
        (pe _ ▸ hd)) hc hcL
      fun H w z => have z' : g H w ≠ 0 := fun e => z (by simp [keep, e]); ⟨(hs H w z').1, (hs H w z').2 v⟩
    rw [pe, show lsum [true, false] (fun v => NL L (keep (b · = v) g)) = NL L g from Wt_keep nd b hb _ g] at this
    refine this.mono ?_ Rat.le_refl ⟨by have := cost_pos rp hr0.1 nt; grind, Rat.le_refl⟩ ⟨NL_nonneg _, Rat.le_refl⟩
    simp only [lsum_cons, lsum_nil, Rat.add_zero, Val, E0, ← Es_add]
    exact Rat.le_refl
  | query q κ ih =>
    intro c ign nt t k g w a1 a2 htk hd hc hcL hs
    obtain ⟨x, f⟩ := q
    have ⟨wx, w⟩ : x ∈ L ∧ ∀ y, (κ y).erase.Within L := w
    let b : Tag → Bool := fun τ => !f && x.tag = τ
    have b1 : ∀ τ ∈ tags, (b τ = true → 1 ≤ nt τ) ∧ ∀ y, (κ y).AtMost (fun q : Query × Bool => !q.2 && q.1.tag = τ)
        (·.tag = τ) (if b τ then nt τ - 1 else nt τ) := fun τ h => by
      have := a1 τ h
      simp only [QProg.AtMost] at this
      by_cases e : b τ = true
      · rw [ite_eq_left e] at this ⊢; exact ⟨fun _ => this.1, this.2⟩
      · rw [ite_eq_right e] at this ⊢; exact ⟨fun k => (e k).elim, this⟩
    have ⟨t', k', c1, c2, c3, c4⟩ : ∃ t' k', t' + k' ≤ n ∧
        (∀ y, (κ y).AtMost (fun q : Query × Bool => q.1.tag ∈ tags) (·.tag ∈ tags) k') ∧
        lsum Enum.elems (fun y => Pot L LT (dg t') (app vc x y g)) ≤ 0 ∧
        t + (if x.tag ∈ tags then 1 else 0) ≤ t' := by
      simp only [QProg.AtMost, decide_eq_true_eq] at a2
      by_cases e : x.tag ∈ tags
      · rw [ite_eq_left e] at a2
        exact ⟨t + 1, k - 1, by omega, a2.2, Rat.le_trans (deg_any iso_vc hn wx t g) hd, by simp [e]⟩
      · rw [ite_eq_right e] at a2
        exact ⟨t, k, htk, a2, by rw [pot_out iso_vc fun h => e (hT _ h).2]; exact hd, by simp [e]⟩
    have sup : ∀ y H w, app vc x y g H w ≠ 0 → H x = y ∧ g H w ≠ 0 := fun y H w z => by
      simp only [app, vc] at z; split at z
      · exact ⟨‹_›, z⟩
      · exact (z rfl).elim
    have dy := fun y => Rat.le_trans (le_lsum_of_mem (f := fun y => Pot L LT (dg t') (app vc x y g))
      (fun _ _ => dn _ _) (Enum.complete y)) c3
    have nn : lsum Enum.elems (fun y => NL L (app vc x y g)) = NL L g := iso_vc.wt ..
    rw [val_query]
    cases f with
    | true =>
      have := Tri.lsum (l := Enum.elems) fun y _ => ih y c (x :: ign) _ t' k' (app vc x y g) (w y)
        (fun τ h => (b1 τ h).2 y) (c2 y) c1 (dy y) (by omega) hcL fun H w z => by
          obtain ⟨rfl, z'⟩ := sup y H w z; exact hs H w z'
      rw [nn] at this
      refine tri_step rp hr0.1 (fun τ h => (b1 τ h).1) (NL_nonneg g) this (.inl ?_)
      refine Rat.le_trans ?_ (Pot_mono (ω := om P (x :: ign)) (fun S H => om_le hP (fun _ a b =>
        ⟨a, fun k => b (List.mem_cons_of_mem _ k)⟩) H) g)
      by_cases e : x ∈ LT
      · exact pot_ign hP iso_vc hn e wx (hT _ e).2 List.mem_cons_self g
      · rw [pot_out iso_vc e]; exact Rat.le_refl
    | false =>
      have := Tri.lsum (l := Enum.elems) fun y _ => ih y ((x, y) :: c) ign _ t' k' (app vc x y g) (w y)
        (fun τ h => (b1 τ h).2 y) (c2 y) c1 (dy y)
        (by rw [List.filter_cons]; split <;> simp_all <;> omega)
        (fun e he => by rcases List.mem_cons.1 he with rfl | he; exact wx; exact hcL e he) fun H w z => by
          obtain ⟨rfl, z'⟩ := sup y H w z
          exact ⟨fun e he => by rcases List.mem_cons.1 he with rfl | he; rfl; exact (hs H w z').1 e he, (hs H w z').2⟩
      rw [nn] at this
      refine tri_step rp hr0.1 (fun τ h => (b1 τ h).1) (NL_nonneg g) this ?_
      by_cases e : x ∈ LT
      · by_cases i : x ∈ ign
        · exact .inl (pot_ign hP iso_vc hn e wx (hT _ e).2 i g)
        · have ht := (hT _ e).2
          have fe := fee_ge rp (b := b) ht (by simp [b])
          have := rp _ ht
          exact .inr ⟨by grind, (pot_tri hP iso_vc hn hT e i (hr _ ht).2 (by omega) hd).mono Rat.le_refl Rat.le_refl
            ⟨by grind, fe⟩ ⟨NL_nonneg g, Rat.le_refl⟩⟩
      · exact .inl (by rw [pot_out iso_vc e]; exact Rat.le_refl)
  | qquery x put hk κ ih =>
    intro c ign nt t k g w a1 a2 htk hd hc hcL hs
    have ⟨wx, w⟩ : (∀ w, x w ∈ L) ∧ κ.erase.Within L := w
    have iso := iso_vq fun y w => (hk y w).2
    let U : PState m d := fun H w => g H (put (H (x w)) w)
    let B : Query → PState m d := fun z => keep (x · = z) g
    have key : ∀ z, keep (x · = z) U = app (vq put) z () (B z) := fun z => by
      funext H w
      simp only [keep, app, vq, B, U, (hk _ w).1]
      split
      · rename_i e; rw [e]
      · rfl
    have pe := fun ω (g : PState m d) => Pot_fam_eq (L := L) (LT := LT) (l := L) (U := fun z => keep (x · = z))
      (fun _ => comm_keep _ _) (fun ω g => Wt_keep hL x wx ω g) ω g
    have one : ∀ f : Unit → Rat, lsum [()] f = f () := fun f => by simp
    have pU : ∀ ω, Pot L LT ω U = lsum L fun z => lsum [()] fun j => Pot L LT ω (app (vq put) z j (B z)) :=
      fun ω => by rw [← pe]; simp only [key, one]
    have nB : lsum L (fun z => NL L (B z)) = NL L g := Wt_keep hL x wx _ g
    have nU : NL L U = NL L g := by
      rw [← nB, NL, ← Wt_keep hL x wx]
      refine lsum_congr fun z _ => ?_
      rw [key, NL, ← iso.wt L _ z (B z), one]
    have idle : ∀ z, (∀ w, x w ≠ z) → app (vq put) z () (B z) = B z := fun z h => by
      funext H w; simp only [keep, app, vq, B, ite_eq_right (h _)]
    have same : ∀ ω, (∀ w, (x w).tag ∉ tags) → Pot L LT ω U = Pot L LT ω g := fun ω h => by
      rw [pU, ← pe]
      refine lsum_congr fun z _ => ?_
      by_cases e : z ∈ LT
      · rw [one, idle z fun w k => h w (k ▸ (hT _ e).2)]
      · exact pot_out iso e ..
    let b : Tag → Bool := fun τ => (List.finRange d).any fun w => (x w).tag = τ
    have b1 : ∀ τ ∈ tags, (b τ = true → 1 ≤ nt τ) ∧ κ.AtMost (fun q : Query × Bool => !q.2 && q.1.tag = τ)
        (·.tag = τ) (if b τ then nt τ - 1 else nt τ) := fun τ h => by
      have := a1 τ h
      simp only [QProg.AtMost] at this
      by_cases e : b τ = true
      · rw [ite_eq_left e] at this ⊢; exact ⟨fun _ => this.1, this.2⟩
      · rw [ite_eq_right e] at this ⊢; exact ⟨fun k => (e k).elim, this⟩
    have ⟨t', k', c1, c2, c3, c4⟩ : ∃ t' k', t' + k' ≤ n ∧
        κ.AtMost (fun q : Query × Bool => q.1.tag ∈ tags) (·.tag ∈ tags) k' ∧ Pot L LT (dg t') U ≤ 0 ∧ t ≤ t' := by
      simp only [QProg.AtMost] at a2
      split at a2
      · refine ⟨t + 1, k - 1, by omega, a2.2, ?_, by omega⟩
        rw [pU]
        exact Rat.le_trans (lsum_mono fun z hz => deg_any iso hn hz t (B z)) (pe _ g ▸ hd)
      · rename_i e
        exact ⟨t, k, htk, a2, by rw [same _ fun w h => e (by simpa using ⟨w, h⟩)]; exact hd, Nat.le_refl _⟩
    have := ih c ign _ t' k' U w (fun τ h => (b1 τ h).2) c2 c1 c3 (by omega) hcL fun H w z => hs H _ z
    rw [nU] at this
    refine tri_step rp hr0.1 (fun τ h => (b1 τ h).1) (NL_nonneg g) this ?_
    by_cases e : ∃ w, (x w).tag ∈ tags
    · obtain ⟨w0, e⟩ := e
      have f0 := fee_ge rp (b := b) e (by simp [b])
      have := rp _ e
      refine .inr ⟨by grind, ?_⟩
      rw [pU, ← pe, ← nB]
      refine Tri.lsum fun z hz => ?_
      have easy : ∀ {a}, a ≤ Pot L LT (om P ign) (B z) → Tri a (Pot L LT (om P ign) (B z)) (fee tags r b) (NL L (B z)) :=
        fun h => Tri.of_le (by have := Rat.mul_nonneg (sq_pos (fee tags r b)) (NL_nonneg (L := L) (B z)); grind)
          (pn _ _) (NL_nonneg _)
      by_cases e : z ∈ LT
      · by_cases i : z ∈ ign
        · exact easy (pot_ign hP iso hn e hz (hT _ e).2 i _)
        · by_cases u : ∃ w, x w = z
          · obtain ⟨w1, u⟩ := u
            have ht := (hT _ e).2
            have fe := fee_ge rp (b := b) ht (by simpa [b] using ⟨w1, by rw [u]⟩)
            have := rp _ ht
            exact (pot_tri hP iso hn hT e i (hr _ ht).2 (t := t) (by omega)
              (Rat.le_trans (le_lsum_of_mem (f := fun z => Pot L LT (dg t) (B z)) (fun _ _ => dn _ _) hz)
                (pe _ g ▸ hd))).mono Rat.le_refl Rat.le_refl ⟨by grind, fe⟩ ⟨NL_nonneg _, Rat.le_refl⟩
          · exact easy (by rw [one, idle z fun w k => u ⟨w, k⟩]; exact Rat.le_refl)
      · exact easy (by rw [pot_out iso e]; exact Rat.le_refl)
    · exact .inl (by rw [same _ fun w h => e ⟨w, h⟩]; exact Rat.le_refl)

/-- A state that does not depend on the oracle has only the empty component. -/
theorem pot_init {LT : List Query} {ω : List Query → Fn m → Rat} (h : ∀ H, ω [] H = 0) (ψ : QState d) :
    Pot L LT ω (fun _ => ψ) = 0 := by
  have z : ∀ (G : Form m d), (∀ S, G S (fun _ _ => 0) = 0) → sp LT G (fun _ => ψ) = G [] fun _ => ψ := by
    induction LT with
    | nil => exact fun _ _ => rfl
    | cons x ws ih =>
      intro G hG
      have a : ∀ χ : QState d, PA x (fun _ : Fn m => χ) = fun _ => χ := fun χ => by funext H w; simp [PA]
      have b : ∀ χ : QState d, PB x (fun _ : Fn m => χ) = fun _ _ => 0 := fun χ => by
        funext H w; simp only [PB, a, psub, qsub]; grind
      rw [sp, ih _ fun S => by simp only [tr, a fun _ => 0, b fun _ => 0, hG]; grind]
      simp only [tr, a, b, hG]; grind
  unfold Pot
  rw [z _ fun S => ?_]
  · exact (Es_congr (g := fun _ => 0) fun H => by rw [h]; simp).trans (Es_const ..)
  · refine (Es_congr (g := fun _ => 0) fun H => ?_).trans (Es_const ..)
    rw [qnorm_eq, lsum_congr (g := fun _ => 0) fun w _ => by simp, lsum_zero]; simp

end Rc
end Faest
