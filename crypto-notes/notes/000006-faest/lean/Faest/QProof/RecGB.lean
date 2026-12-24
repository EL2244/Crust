import Faest.QProof.RecGA
/-! The induction over the program, with programmed points. -/
namespace Faest
namespace Rc
open Prog
variable {m d : Nat} {L : List Query} {tags : List Tag} {P : Fn m → Cache m → Prop} {n nb : Nat} {δ r : Tag → Rat}
  {r0 : Rat}

noncomputable def ValG (L : List Query) (p : QProg (FRO m) m d Bool) (g : PState m d) : Rat :=
  E0 L fun H => p.eraseG.run H (g H) b2r
def gam (tags : List Tag) (δ : Tag → Rat) (gt : Tag → Nat) : Rat := lsum tags fun t => gt t * δ t

theorem sum_le_ite (b : Tag → Bool) (nt : Tag → Nat) (l : List Tag) :
    (l.map fun t => if b t then nt t - 1 else nt t).sum ≤ (l.map nt).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; split <;> omega

theorem lift_x {y z f N X : Rat} (hX : 0 ≤ X) (h : y ≤ z ∨ (0 < f ∧ Tri y z f N)) :
    y + X ≤ z + X ∨ (0 < f ∧ Tri (y + X) (z + X) f N) :=
  h.imp (fun h => by grind) fun h => ⟨h.1, by
    have := h.2.add (Tri.refl (c := f) hX Rat.le_refl); rwa [Rat.add_zero] at this⟩

theorem valG_query (x : Query) (k : BitVec m → QProg (FRO m) m d Bool) (g : PState m d) :
    ValG L (.query (x, false) k) g = lsum Enum.elems fun y => ValG L (k y) (app vc x y g) := by
  unfold ValG E0
  rw [← Es_lsum]
  refine Es_congr fun H => ?_
  show (k (H x)).eraseG.run H (g H) b2r = _
  rw [lsum_congr (g := fun y => ind (y = H x) * (k (H x)).eraseG.run H (g H) b2r) fun y _ => ?_, lsum_mul_right,
    lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]
  by_cases e : y = H x
  · subst e; rw [ind_true rfl, Rat.one_mul]; congr 1; funext w; simp [app, vc]
  · rw [ind_false e, Rat.zero_mul]; exact run_zero _ _ fun w => by simp [app, vc, Ne.symm e]

theorem valG_ghost (x : Query) (k : BitVec m → QProg (FRO m) m d Bool) (g : PState m d) :
    ValG L (.query (x, true) k) g = avg fun a => ValG L (k a) g := by
  unfold ValG E0
  rw [← Es_avg]
  refine Es_congr fun H => ?_
  show QProg.runK H ((QProg.ofProg (bits m)).bind fun a => (k a).eraseG) (g H) _ = _
  rw [runK_bind, runK_ofProg, ev_bits]; rfl

theorem within_ghost {k : BitVec m → QProg (RO m) m d Bool}
    (h : ((QProg.ofProg (bits m)).bind k).Within L) (a) : (k a).Within L := by
  have := h ⟨a.toNat, by have := a.isLt; omega⟩
  simpa [QProg.ofProg, QProg.bind] using this

def LeafG (P : Fn m → Cache m → Prop) (H : Fn m) (b : Bool) (c E : Cache m) : Prop := b = true → P H (eff E c)

theorem mainG (hL : L.Nodup) (hP : RecP tags P n δ) (hδ : ∀ t, 0 ≤ δ t)
    (hr : ∀ t ∈ tags, 0 < r t ∧ 5 * δ t ≤ r t * r t)
    (hr0 : 0 < r0 ∧ (nb : Rat) / 2 ^ m ≤ r0 * r0) (p : QProg (FRO m) m d Bool) :
    ∀ (c E : Cache m) (nt gt : Tag → Nat) (t : Nat) (g : PState m d), p.eraseG.Within L →
    (∀ τ ∈ tags, p.AtMost (fun q : Query × Bool => !q.2 && q.1.tag = τ) (·.tag = τ) (nt τ)) →
    (∀ τ ∈ tags, p.AtMost (fun q : Query × Bool => q.2 && q.1.tag = τ) (fun _ => false) (gt τ)) →
    p.AtMost (fun q : Query × Bool => q.2 && !decide (q.1.tag ∈ tags)) (fun _ => false) 0 →
    t + (tags.map nt).sum ≤ nb → (∀ e ∈ E, e.1.tag ∈ tags) → E.length + (tags.map gt).sum + nb ≤ n →
    Pot L (L.filter (·.tag ∈ tags)) (dg t) g ≤ 0 → (c.filter (·.1.tag ∈ tags)).length ≤ t → (∀ e ∈ c, e.1 ∈ L) →
    (∀ H w, g H w ≠ 0 → (∀ e ∈ c, H e.1 = e.2) ∧ p.AllLogG H c E (LeafG P H)) →
    Tri (ValG L p g) (Pot L (L.filter (·.tag ∈ tags)) (om (PE P E) []) g + gam tags δ gt * NL L g)
      (cost tags r r0 nt) (NL L g) := by
  have hn : (L.filter (·.tag ∈ tags)).Nodup := hL.filter _
  have mem : ∀ y, y ∈ L.filter (·.tag ∈ tags) ↔ y ∈ L ∧ y.tag ∈ tags := fun y => by simp
  have hT := fun y => (mem y).1
  have rp := fun t ht => (hr t ht).1
  have pn : ∀ E (g : PState m d), 0 ≤ Pot L (L.filter (·.tag ∈ tags)) (om (PE P E) []) g :=
    fun _ g => Pot_nonneg (fun _ _ => ind_nonneg _) g
  have dn : ∀ t (g : PState m d), 0 ≤ Pot L (L.filter (·.tag ∈ tags)) (dg t) g :=
    fun _ g => Pot_nonneg (fun _ _ => ind_nonneg _) g
  have G0 : ∀ gt, 0 ≤ gam tags δ gt := fun gt => lsum_nonneg fun t _ => Rat.mul_nonneg Rat.natCast_nonneg (hδ t)
  have X0 : ∀ gt (g : PState m d), 0 ≤ gam tags δ gt * NL L g := fun gt g => Rat.mul_nonneg (G0 gt) (NL_nonneg g)
  generalize L.filter (·.tag ∈ tags) = LT at *
  induction p with
  | pure b =>
    intro c E nt gt t g _ _ _ _ htk hE hEn _ hc hcL hs
    have hQ := recP_PE hP hδ hE (nb := nb) (by omega)
    have cp := cost_pos rp hr0.1 nt
    have px := Rat.add_nonneg (pn E g) (X0 gt g)
    cases b with
    | false =>
      have : ValG L (.pure false) g = 0 := (Es_congr (g := fun _ => 0) fun H => Rat.zero_mul _).trans (Es_const ..)
      rw [this]
      exact Tri.of_le (Rat.add_nonneg px (Rat.mul_nonneg (sq_pos _) (NL_nonneg g))) px (NL_nonneg g)
    | true =>
      obtain ⟨R, r1, r2, r3⟩ := dedupe ((c.filter (·.1.tag ∈ tags)).map (·.1))
      have r4 : ∀ a, a ∈ R ↔ ∃ e ∈ c, e.1 = a ∧ a.tag ∈ tags := fun a => by
        rw [r3]; simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]; grind
      have ⟨y, hy⟩ : ∃ y : Fn m, ∀ H w, g H w ≠ 0 → ∀ e ∈ c, y e.1 = e.2 := by
        by_cases z : ∃ H w, g H w ≠ 0
        · obtain ⟨H, w, z⟩ := z; exact ⟨H, fun _ _ _ => (hs H w z).1⟩
        · exact ⟨fun _ => 0, fun H w k => (z ⟨H, w, k⟩).elim⟩
      refine (end_tri0 hQ hn hT r1 (ign := []) (fun x hx => ?_) ?_ hr0.2 y fun H w z => ⟨fun x hx => ?_, ?_⟩).mono
        Rat.le_refl (by have := X0 gt g; grind) ⟨Rat.le_of_lt hr0.1, cp⟩ ⟨NL_nonneg g, Rat.le_refl⟩
      · obtain ⟨e, a, rfl, b⟩ := (r4 x).1 hx; exact ⟨(mem _).2 ⟨hcL e a, b⟩, List.not_mem_nil⟩
      · rw [List.length_map] at r2; omega
      · obtain ⟨e, a, rfl, _⟩ := (r4 x).1 hx; rw [(hs H w z).1 e a, hy H w z e a]
      · refine hQ.mono H c _ (fun e a ht => ?_) ((hs H w z).2 rfl)
        exact mem_recd.2 ⟨(r4 _).2 ⟨e, a, rfl, ht⟩, (hy H w z e a).symm⟩
  | unif j κ ih =>
    intro c E nt gt t g w a1 a2 a3 htk hE hEn hd hc hcL hs
    have := Tri.avg fun i => ih i c E nt gt t g (w i) (fun τ h => a1 τ h i) (fun τ h => a2 τ h i) (a3 i) htk hE hEn
      hd hc hcL fun H w z => ⟨(hs H w z).1, (hs H w z).2 i⟩
    rw [avg_const, avg_const] at this
    rwa [show ValG L (.unif j κ) g = avg fun i => ValG L (κ i) g from Es_avg ..]
  | gate U sh κ ih =>
    intro c E nt gt t g w a1 a2 a3 htk hE hEn hd hc hcL hs
    have le : ∀ ω : Fn m → Rat, (∀ H, 0 ≤ ω H) → ∀ g, Wt L ω (gateP U g) ≤ Wt L ω g := fun ω h g =>
      Es_mono fun H => Rat.mul_le_mul_of_nonneg_left (sh _) (h H)
    have cp := cost_pos rp hr0.1 nt
    have l1 : NL L (gateP U g) ≤ NL L g := le _ (fun _ => by decide) g
    have l2 := Rat.mul_le_mul_of_nonneg_left l1 (G0 gt)
    have l3 : Pot L LT (om (PE P E) []) (gateP U g) ≤ Pot L LT (om (PE P E) []) g :=
      Pot_op_le (comm_gate _ U) (fun S => le _ fun _ => ind_nonneg _) g
    exact (ih c E nt gt t (gateP U g) w a1 a2 a3 htk hE hEn
      (Rat.le_trans (Pot_op_le (comm_gate _ U) (fun S => le _ fun _ => ind_nonneg _) g) hd) hc hcL
      fun H w z => let ⟨w', z'⟩ := gate_ne z; hs H w' z').mono Rat.le_refl
      (by grind) ⟨by grind, Rat.le_refl⟩ ⟨NL_nonneg _, l1⟩
  | measure b κ ih =>
    intro c E nt gt t g w a1 a2 a3 htk hE hEn hd hc hcL hs
    have nd : [true, false].Nodup := by decide
    have hb : ∀ w, b w ∈ [true, false] := fun w => by cases b w <;> simp
    have pe := fun ω => Pot_fam_eq (L := L) (LT := LT) (l := [true, false]) (U := fun v => keep (b · = v))
      (fun _ => comm_keep _ _) (fun ω g => Wt_keep nd b hb ω g) ω g
    have := Tri.lsum (l := [true, false]) fun v hv => ih v c E nt gt t (keep (b · = v) g) (w v)
      (fun τ h => a1 τ h v) (fun τ h => a2 τ h v) (a3 v) htk hE hEn
      (Rat.le_trans (le_lsum_of_mem (f := fun v => Pot L LT (dg t) (keep (b · = v) g)) (fun _ _ => dn _ _) hv)
        (pe _ ▸ hd)) hc hcL
      fun H w z => have z' : g H w ≠ 0 := fun e => z (by simp [keep, e]); ⟨(hs H w z').1, (hs H w z').2 v⟩
    rw [lsum_add, lsum_mul_left, pe,
      show lsum [true, false] (fun v => NL L (keep (b · = v) g)) = NL L g from Wt_keep nd b hb _ g] at this
    refine this.mono ?_ Rat.le_refl ⟨by have := cost_pos rp hr0.1 nt; grind, Rat.le_refl⟩ ⟨NL_nonneg _, Rat.le_refl⟩
    simp only [lsum_cons, lsum_nil, Rat.add_zero, ValG, E0, ← Es_add]
    exact Rat.le_refl
  | query q κ ih =>
    intro c E nt gt t g w a1 a2 a3 htk hE hEn hd hc hcL hs
    have hQ := recP_PE hP hδ hE (nb := nb) (by omega)
    obtain ⟨x, f⟩ := q
    let b : Tag → Bool := fun τ => x.tag = τ
    cases f with
    | true =>
      have ht : x.tag ∈ tags := Classical.byContradiction fun k => by
        simp [QProg.AtMost, k] at a3
      have a3' : ∀ y, (κ y).AtMost (fun q : Query × Bool => q.2 && !decide (q.1.tag ∈ tags)) (fun _ => false) 0 := by
        simpa [QProg.AtMost, ht] using a3
      have b1 : ∀ τ ∈ tags, (b τ = true → 1 ≤ gt τ) ∧ ∀ y, (κ y).AtMost (fun q : Query × Bool => q.2 && q.1.tag = τ)
          (fun _ => false) (if b τ then gt τ - 1 else gt τ) := fun τ h => by
        have := a2 τ h
        simp only [QProg.AtMost, Bool.true_and] at this
        by_cases e : b τ = true
        · rw [ite_eq_left e] at this ⊢; exact ⟨fun _ => this.1, this.2⟩
        · rw [ite_eq_right e] at this ⊢; exact ⟨fun k => (e k).elim, this⟩
      have sp1 := sum_pred (b := b) ht (by simp [b]) (fun τ h => (b1 τ h).1) (Nat.le_refl _)
      have := Tri.avg fun a => ih a c ((x, a) :: E) nt _ t g (within_ghost w a)
        (fun τ h => by have := a1 τ h; simp only [QProg.AtMost, Bool.not_true, Bool.false_and] at this; exact this a)
        (fun τ h => (b1 τ h).2 a) (a3' a) htk
        (fun e he => by rcases List.mem_cons.1 he with rfl | he; exact ht; exact hE e he)
        (by simp only [List.length_cons]; omega) hd hc hcL fun H w z => ⟨(hs H w z).1, (hs H w z).2 a⟩
      rw [avg_add, avg_const, avg_const] at this
      rw [valG_ghost]
      refine this.right ?_
      have k := pot_ghost hP hδ hn hT hE (t := t) (by omega) ht hd
      have cs := cost_step (r := δ) (r0 := 0) (fun τ h => (b1 τ h).1)
      have fe : δ x.tag ≤ fee tags δ b := by
        have := le_lsum_of_mem (l := tags) (f := fun t => if b t then δ t else 0)
          (fun t _ => by have := hδ t; split <;> grind) ht
        simpa [b, fee] using this
      have := Rat.mul_le_mul_of_nonneg_right fe (NL_nonneg (L := L) g)
      unfold cost at cs; unfold gam
      rw [Rat.add_zero, Rat.add_zero] at cs
      rw [cs]; grind
    | false =>
      have ⟨wx, w⟩ : x ∈ L ∧ ∀ y, (κ y).eraseG.Within L := w
      have b1 : ∀ τ ∈ tags, (b τ = true → 1 ≤ nt τ) ∧ ∀ y, (κ y).AtMost (fun q : Query × Bool => !q.2 && q.1.tag = τ)
          (·.tag = τ) (if b τ then nt τ - 1 else nt τ) := fun τ h => by
        have := a1 τ h
        simp only [QProg.AtMost, Bool.not_false, Bool.true_and] at this
        by_cases e : b τ = true
        · rw [ite_eq_left e] at this ⊢; exact ⟨fun _ => this.1, this.2⟩
        · rw [ite_eq_right e] at this ⊢; exact ⟨fun k => (e k).elim, this⟩
      have ⟨t', c1, c3, c4⟩ : ∃ t', t' + (tags.map fun τ => if b τ then nt τ - 1 else nt τ).sum ≤ nb ∧
          lsum Enum.elems (fun y => Pot L LT (dg t') (app vc x y g)) ≤ 0 ∧
          t + (if x.tag ∈ tags then 1 else 0) ≤ t' := by
        by_cases e : x.tag ∈ tags
        · have := sum_pred (b := b) e (by simp [b]) (fun τ h => (b1 τ h).1) (Nat.le_refl _)
          exact ⟨t + 1, by omega, Rat.le_trans (deg_any iso_vc hn wx t g) hd, by simp [e]⟩
        · have := sum_le_ite b nt tags
          exact ⟨t, by omega, by rw [pot_out iso_vc fun h => e (hT _ h).2]; exact hd, by simp [e]⟩
      have sup : ∀ y H w, app vc x y g H w ≠ 0 → H x = y ∧ g H w ≠ 0 := fun y H w z => by
        simp only [app, vc] at z; split at z
        · exact ⟨‹_›, z⟩
        · exact (z rfl).elim
      have dy := fun y => Rat.le_trans (le_lsum_of_mem (f := fun y => Pot L LT (dg t') (app vc x y g))
        (fun _ _ => dn _ _) (Enum.complete y)) c3
      have nn : lsum Enum.elems (fun y => NL L (app vc x y g)) = NL L g := iso_vc.wt ..
      rw [valG_query]
      have := Tri.lsum (l := Enum.elems) fun y _ => ih y ((x, y) :: c) E _ gt t' (app vc x y g) (w y)
        (fun τ h => (b1 τ h).2 y)
        (fun τ h => by have := a2 τ h; simp only [QProg.AtMost, Bool.false_and] at this; exact this y)
        (by simp only [QProg.AtMost, Bool.false_and] at a3; exact a3 y) c1 hE hEn (dy y)
        (by rw [List.filter_cons]; split <;> simp_all <;> omega)
        (fun e he => by rcases List.mem_cons.1 he with rfl | he; exact wx; exact hcL e he) fun H w z => by
          obtain ⟨rfl, z'⟩ := sup y H w z
          exact ⟨fun e he => by rcases List.mem_cons.1 he with rfl | he; rfl; exact (hs H w z').1 e he, (hs H w z').2⟩
      rw [lsum_add, lsum_mul_left, nn] at this
      refine tri_step rp hr0.1 (fun τ h => (b1 τ h).1) (NL_nonneg g) this (lift_x (X0 gt g) ?_)
      by_cases e : x ∈ LT
      · have ht := (hT _ e).2
        have fe := fee_ge rp (b := b) ht (by simp [b])
        have := rp _ ht
        exact .inr ⟨by grind, (pot_tri0 hQ iso_vc hn hT e List.not_mem_nil (hr _ ht).2 (by omega) hd).mono
          Rat.le_refl Rat.le_refl ⟨by grind, fe⟩ ⟨NL_nonneg g, Rat.le_refl⟩⟩
      · exact .inl (by rw [pot_out iso_vc e]; exact Rat.le_refl)
  | qquery x put hk κ ih =>
    intro c E nt gt t g w a1 a2 a3 htk hE hEn hd hc hcL hs
    have hQ := recP_PE hP hδ hE (nb := nb) (by omega)
    have ⟨wx, w⟩ : (∀ w, x w ∈ L) ∧ κ.eraseG.Within L := w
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
    have ⟨t', c1, c3, c4⟩ : ∃ t', t' + (tags.map fun τ => if b τ then nt τ - 1 else nt τ).sum ≤ nb ∧
        Pot L LT (dg t') U ≤ 0 ∧ t ≤ t' := by
      by_cases e : ∃ w, (x w).tag ∈ tags
      · obtain ⟨w0, e⟩ := e
        have := sum_pred (b := b) e (by simp [b]) (fun τ h => (b1 τ h).1) (Nat.le_refl _)
        refine ⟨t + 1, by omega, ?_, by omega⟩
        rw [pU]
        exact Rat.le_trans (lsum_mono fun z hz => deg_any iso hn hz t (B z)) (pe _ g ▸ hd)
      · have := sum_le_ite b nt tags
        exact ⟨t, by omega, by rw [same _ fun w h => e ⟨w, h⟩]; exact hd, Nat.le_refl _⟩
    have := ih c E _ gt t' U w (fun τ h => (b1 τ h).2) (fun τ h => by simpa [QProg.AtMost] using a2 τ h)
      (by simpa [QProg.AtMost] using a3) c1 hE hEn c3 (by omega) hcL fun H w z => hs H _ z
    rw [nU] at this
    refine tri_step rp hr0.1 (fun τ h => (b1 τ h).1) (NL_nonneg g) this (lift_x (X0 gt g) ?_)
    by_cases e : ∃ w, (x w).tag ∈ tags
    · obtain ⟨w0, e⟩ := e
      have f0 := fee_ge rp (b := b) e (by simp [b])
      have := rp _ e
      refine .inr ⟨by grind, ?_⟩
      rw [pU, ← pe, ← nB]
      refine Tri.lsum fun z hz => ?_
      have easy : ∀ {a}, a ≤ Pot L LT (om (PE P E) []) (B z) → Tri a (Pot L LT (om (PE P E) []) (B z)) (fee tags r b) (NL L (B z)) :=
        fun h => Tri.of_le (by have := Rat.mul_nonneg (sq_pos (fee tags r b)) (NL_nonneg (L := L) (B z)); grind)
          (pn _ _) (NL_nonneg _)
      by_cases e : z ∈ LT
      · by_cases u : ∃ w, x w = z
        · obtain ⟨w1, u⟩ := u
          have ht := (hT _ e).2
          have fe := fee_ge rp (b := b) ht (by simpa [b] using ⟨w1, by rw [u]⟩)
          have := rp _ ht
          exact (pot_tri0 hQ iso hn hT e List.not_mem_nil (hr _ ht).2 (t := t) (by omega)
            (Rat.le_trans (le_lsum_of_mem (f := fun z => Pot L LT (dg t) (B z)) (fun _ _ => dn _ _) hz)
              (pe _ g ▸ hd))).mono Rat.le_refl Rat.le_refl ⟨by grind, fe⟩ ⟨NL_nonneg _, Rat.le_refl⟩
        · exact easy (by rw [one, idle z fun w k => u ⟨w, k⟩]; exact Rat.le_refl)
      · exact easy (by rw [pot_out iso e]; exact Rat.le_refl)
    · exact .inl (by rw [same _ fun w h => e ⟨w, h⟩]; exact Rat.le_refl)


end Rc
end Faest
