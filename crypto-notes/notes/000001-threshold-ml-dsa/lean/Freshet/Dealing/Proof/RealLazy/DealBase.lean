import Freshet.Dealing.Proof.RealLazy.DealCoins
/-! # The tables during an honest deal

While the real dealer reads its points and the eager dealer draws, the two tables grow, agree at shared points, and change
at unshared points only where the deal has written (`Mid`). A point that is pending once the deal is sent (`Pend`) and that
the own table already holds makes the eager state bad after the deal; otherwise the point is fresh in the real table. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β : Type} {A : Mat} {W : Fin G.U → Party G → Rec G} {T : Tb G} {t : ET G} {κ : Fin G.U}
  {l : Party G}
/-- A property of each step's result that survives growth holds for all steps of `each` at its end. -/
theorem mem_each_grows {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {n : ℕ} {f : Fin n → Prog Z V α}
    {K : Fin n → α → Tab V → Prop} (mono : ∀ i v T T', K i v T → Grows T T' → K i v T')
    (hf : ∀ i T, ∀ r ∈ (lawWith (ro ν) (f i) T).support, K i r.1 r.2) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) (each n f) T).support, ∀ i, K i (r.1 i) r.2 := by
  induction n generalizing T with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr i
    rw [each_succ] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact mono _ _ _ _ (hf 0 T x hx) (grows_run _ _ y hy)
    · exact ih (f := fun i => f i.succ) (K := fun i => K i.succ) (fun i => mono i.succ) (fun i => hf i.succ) _ y hy i
theorem mem_read {z : Point G} {T : Tb G} {r : z.Ans × Tb G} (hr : r ∈ (lawWith orc (read z) T).support) :
    r.2 z = some r.1 := by
  unfold read at hr; rw [lawWith_call] at hr
  rw [(mem_ro _ hr).1, update_self]
theorem law_read_fresh {z : Point G} {T : Tb G} (h : T z = none) :
    lawWith orc (read z) T = (Point.law z).map fun v => (v, update T z (some v)) := by
  unfold read; rw [lawWith_call]; exact ro_none _ h

/-- The hidden points of dealer `l` in session `κ`. -/
def Hid (κ : Fin G.U) (l : Party G) : Point G → Prop
  | .coins κ' i => κ' = κ ∧ i = l
  | .draw e _ => e.1 = κ ∧ e.2.1 = l
  | .list κ' i _ _ => κ' = κ ∧ i = l
  | _ => False
/-- The two tables during the deal, where the real dealer has written the points of `S`. -/
structure Mid (T : Tb G) (t : ET G) (κ : Fin G.U) (l : Party G) (S : Point G → Prop) (T1 T1' : Tb G) : Prop where
  g1 : Grows T T1
  g2 : Grows t.2 T1'
  sh : ∀ z : Point G, z.unshared = false → T1 z = T1' z
  k1 : ∀ z : Point G, z.unshared = true → ¬ S z → T1 z = T z
  k2 : ∀ z : Point G, z.unshared = true → ¬ Hid κ l z → T1' z = t.2 z
variable {S : Point G → Prop} {T1 T1' : Tb G}
/-- Writes at fresh points make a table grow. -/
theorem grows_of_fresh {n : ℕ} {P : Fin n → Prop} {z : Fin n → Point G} {T1 F : Tb G} (fresh : ∀ b, P b → T1 (z b) = none)
    (hF : ∀ y, (∀ b, P b → y ≠ z b) → F y = T1 y) : Grows T1 F := fun y v e => by
  rw [hF y fun b hb ey => by subst ey; rw [fresh b hb] at e; cases e]; exact e
/-- The real dealer writes fresh unshared points. -/
theorem Mid.left (h : Mid T t κ l S T1 T1') {n : ℕ} {P : Fin n → Prop} {z : Fin n → Point G} {F : Tb G}
    (fresh : ∀ b, P b → T1 (z b) = none) (un : ∀ b, P b → (z b).unshared = true)
    (hF : ∀ y, (∀ b, P b → y ≠ z b) → F y = T1 y) : Mid T t κ l (fun y => S y ∨ ∃ b, P b ∧ y = z b) F T1' :=
  ⟨h.g1.trans (grows_of_fresh fresh hF), h.g2,
    fun y hy => (hF y fun b hb e => by rw [e, un b hb] at hy; cases hy).trans (h.sh y hy),
    fun y hy hn => (hF y fun b hb e => hn (Or.inr ⟨b, hb, e⟩)).trans (h.k1 y hy fun s => hn (Or.inl s)), h.k2⟩
/-- The eager dealer reads fresh hidden points. -/
theorem Mid.right (h : Mid T t κ l S T1 T1') {n : ℕ} {P : Fin n → Prop} {z : Fin n → Point G} {F : Tb G}
    (fresh : ∀ b, P b → T1' (z b) = none) (un : ∀ b, P b → (z b).unshared = true) (hid : ∀ b, P b → Hid κ l (z b))
    (hF : ∀ y, (∀ b, P b → y ≠ z b) → F y = T1' y) : Mid T t κ l S T1 F :=
  ⟨h.g1, h.g2.trans (grows_of_fresh fresh hF),
    fun y hy => (h.sh y hy).trans (hF y fun b hb e => by rw [e, un b hb] at hy; cases hy).symm, h.k1,
    fun y hy hn => (hF y fun b hb e => hn (e ▸ hid b hb)).trans (h.k2 y hy hn)⟩
/-- Both read shared points. -/
theorem Mid.shared (h : Mid T t κ l S T1 T1') {p : O G α} (hp : p.Calls Point.unshared 0) :
    Cp (fun r r' => r.1 = r'.1 ∧ Mid T t κ l S r.2 r'.2 ∧ Grows T1 r.2 ∧ Grows T1' r'.2 ∧
      ∀ z : Point G, z.unshared = true → r'.2 z = T1' z) (lawWith orc p T1) (lawWith orc p T1') :=
  (shared_run hp h.sh).imp fun _ _ ⟨e, hsh, ⟨g1, k1⟩, g2, k2⟩ =>
    ⟨e, ⟨h.g1.trans g1, h.g2.trans g2, hsh, fun z hz hn => (k1 z hz).trans (h.k1 z hz hn),
      fun z hz hn => (k2 z hz).trans (h.k2 z hz hn)⟩, g1, g2, k2⟩

/-! ## Points pending after the deal -/
/-- The point is pending once dealer `l` has sent, whatever it sent. -/
def Pend (t : ET G) (κ : Fin G.U) (l : Party G) (T' : Tb G) (z : Point G) : Prop :=
  ∀ snt, Pending (afterDeal t.1 κ l snt, T') z
theorem Pend.mono {T' T'' : Tb G} {z : Point G} (h : Pend t κ l T' z) (hg : Grows T' T'') : Pend t κ l T'' z :=
  fun snt => (h snt).mono (t := (_, T')) (t' := (_, T'')) hg rfl rfl rfl rfl
theorem afterDeal_sent (st : LState G) (snt : Sent G) : (afterDeal st κ l snt).sent κ l = some snt := by
  simp [afterDeal]
theorem afterDeal_sent_ne (st : LState G) (snt : Sent G) {κ' i} (h : ¬ (κ' = κ ∧ i = l)) :
    (afterDeal st κ l snt).sent κ' i = st.sent κ' i := by
  show update st.sent κ (update (st.sent κ) l (some snt)) κ' i = _
  by_cases e : κ' = κ
  · subst e; rw [update_self, update_of_ne fun e => h ⟨rfl, e⟩]
  · rw [update_of_ne e]
theorem afterDeal_sent_mono (st : LState G) (snt : Sent G) {κ' i} (h : st.sent κ' i ≠ none) :
    (afterDeal st κ l snt).sent κ' i ≠ none := by
  by_cases e : κ' = κ ∧ i = l
  · obtain ⟨rfl, rfl⟩ := e; rw [afterDeal_sent]; simp
  · rwa [afterDeal_sent_ne st snt e]
theorem Pending.afterDeal {T' : Tb G} {z : Point G} (h : Pending t z) (hg : Grows t.2 T') : Pend t κ l T' z := fun snt => by
  cases z with
  | commit e op => obtain ⟨κ', i, b⟩ := e; obtain ⟨h1, h2, h3, y, h4, h5⟩ := h
                   exact ⟨h1, afterDeal_sent_mono _ _ h2, h3, y, hg _ _ h4, h5⟩
  | draw e σ => obtain ⟨κ', i, b⟩ := e; obtain ⟨h1, h2, h3, h4⟩ := h
                exact ⟨h1, afterDeal_sent_mono _ _ h2, h3, hg _ _ h4⟩
  | list κ' i m b => obtain ⟨h1, h2, h3, h4, h0, h5⟩ := h
                     exact ⟨h1, afterDeal_sent_mono _ _ h2, h3, h4, h0, hg _ _ h5⟩
  | root κ' i j s x m => obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h1, h2, afterDeal_sent_mono _ _ h3, hg _ _ h4⟩
  | _ => exact h.elim
section Pends
variable (U : Unused T t κ l) (hl : l ∉ G.C) {T' : Tb G}
include U hl
theorem pend_draw {b σ} (h : T' (.list κ l 0 b) = some σ) : Pend t κ l T' (.draw (κ, l, b) σ) := fun snt =>
  ⟨hl, by show (afterDeal t.1 κ l snt).sent κ l ≠ none; rw [afterDeal_sent]; simp, U.seeds b, h⟩
theorem pend_commit {b y} (h : T' (.draw (κ, l, b) 0) = some y) : Pend t κ l T' (.commit (κ, l, b) y.2) := fun snt =>
  ⟨hl, by show (afterDeal t.1 κ l snt).sent κ l ≠ none; rw [afterDeal_sent]; simp, U.lots b, y, h, rfl⟩
theorem pend_list {b : Lot G} {m} (hb : ¬ b.val < G.ks) (h : ∀ h0 : 0 < G.Λ, T' (.list κ l 1 ⟨0, h0⟩) = some m) :
    Pend t κ l T' (.list κ l m b) := fun snt =>
  ⟨hl, by show (afterDeal t.1 κ l snt).sent κ l ≠ none; rw [afterDeal_sent]; simp, hb, U.masters, b.pos, h _⟩
theorem pend_root {j s x m} (hj : j ∉ G.C) (h : T' (.salt κ l j) = some s) : Pend t κ l T' (.root κ l j s x m) := fun snt =>
  ⟨hl, hj, by show (afterDeal t.1 κ l snt).sent κ l ≠ none; rw [afterDeal_sent]; simp, h⟩
end Pends
/-- The goal of the deal's coupling. -/
def Goal (A : Mat) (W : Fin G.U → Party G → Rec G) (t : ET G) (κ : Fin G.U) (l : Party G) (r r' : Sent G × Tb G) : Prop :=
  Bad (afterDeal t.1 κ l r'.1, r'.2) ∨
    ∃ ρ : Rec G, ρ.snt = r'.1 ∧ RelE A (update W κ (update (W κ) l ρ)) r.2 (afterDeal t.1 κ l r'.1, r'.2)
/-- **A pending point that the own table holds** makes the eager state bad after the deal, whatever follows. -/
theorem goal_of_held (h : RelE A W T t) {z : Point G} {T' : Tb G} (hz : Pend t κ l T' z) (ho : t.1.own z ≠ none)
    (q : PMF (Sent G × Tb G)) (p : O G (Sent G)) : Cp (Goal A W t κ l) q (lawWith orc p T') :=
  Coupled.of_forall _ fun r hr _ => Or.inl ⟨h.pre, Or.inr ⟨z, hz.mono (grows_run _ _ r hr) r.1, ho⟩⟩
/-- **A point of the dealer that the own table does not hold is fresh** in the real table, until the deal writes it. -/
theorem fresh_of_unheld (h : RelE A W T t) (M : Mid T t κ l S T1 T1') {z : Point G} (hz : z.Own) (hS : ¬ S z)
    (hp : ¬ Pending t z) (ho : t.1.own z = none) : T1 z = none :=
  (M.k1 z (unshared_of_own hz) hS).trans ((h.own z hz hp).trans ho)

/-- **The end of the deal.** -/
theorem relE_afterDeal (h : RelE A W T t) (hl : l ∉ G.C) (hs : t.1.sent κ l = none) (M : Mid T t κ l S T1 T1')
    (hS : ∀ z, S z → z = .coins κ l ∨ Pend t κ l T1' z) (ρ : Rec G) (hR : RealHas A T1 κ l ρ)
    (e1 : ∀ b, T1' (.draw (κ, l, b) 0) = some (ρ.y b)) (e2 : ∀ b, T1' (.list κ l 0 b) = some (ρ.c.seed b).1)
    (e3 : ∀ h : 0 < G.Λ, T1' (.list κ l 1 ⟨0, h⟩) = some ρ.c.master.1)
    (e4 : ∃ c', T1' (.coins κ l) = some c' ∧ ∀ v k, c'.rows v k 0 = ρ.c.rows v k 0) :
    RelE A (update W κ (update (W κ) l ρ)) T1 (afterDeal t.1 κ l ρ.snt, T1') := by
  have U := h.unused κ l hl hs
  have Wne : ∀ κ' i, ¬ (κ' = κ ∧ i = l) → update W κ (update (W κ) l ρ) κ' i = W κ' i := fun κ' i e => by
    by_cases e1 : κ' = κ
    · subst e1; rw [update_self, update_of_ne fun e2 => e ⟨rfl, e2⟩]
    · rw [update_of_ne e1]
  refine ⟨h.pre, M.sh, fun z hz hp => ?_, fun κ' i snt e => ?_, fun κ' i hi e => ?_⟩
  · have n1 : ¬ S z := fun s => (hS z s).elim (fun e => by subst e; exact hz) fun p => hp (p _)
    rw [M.k1 z (unshared_of_own hz) n1]
    exact h.own z hz fun p => hp (p.afterDeal M.g2 _)
  · by_cases ei : κ' = κ ∧ i = l
    · obtain ⟨rfl, rfl⟩ := ei
      have e' : (afterDeal t.1 κ' i ρ.snt).sent κ' i = some snt := e
      rw [afterDeal_sent] at e'
      rw [update_self, update_self]
      refine ⟨hl, (Option.some.inj e').symm, hR, e1, e2, e3, e4, fun b y hy => ?_, fun b σ hy => ?_, fun m hy => ?_,
        fun r hy => ?_⟩
      · exact absurd (hy.symm.trans (U.lots b)) (by simp)
      · exact absurd (hy.symm.trans (U.seeds b)) (by simp)
      · exact absurd (hy.symm.trans U.masters) (by simp)
      · exact absurd (hy.symm.trans U.drawnRows) (by simp)
    · have e' : (afterDeal t.1 κ l ρ.snt).sent κ' i = some snt := e
      rw [afterDeal_sent_ne _ _ ei] at e'
      obtain ⟨d1, d2, d3, d4⟩ := h.dealt κ' i snt e'
      rw [Wne κ' i ei]
      exact ⟨d1, d2, d3.mono M.g1, fun b => M.g2 _ _ (d4.lot b), fun b => M.g2 _ _ (d4.seed b),
        fun h0 => M.g2 _ _ (d4.master h0), d4.rows.imp fun _ hc => ⟨M.g2 _ _ hc.1, hc.2⟩, d4.lots, d4.seeds, d4.masters,
        d4.drawnRows⟩
  · have ei : ¬ (κ' = κ ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      have e' : (afterDeal t.1 κ' i ρ.snt).sent κ' i = none := e
      rw [afterDeal_sent] at e'; cases e'
    have e' : (afterDeal t.1 κ l ρ.snt).sent κ' i = none := e
    rw [afterDeal_sent_ne _ _ ei] at e'
    have V := h.unused κ' i hi e'
    refine ⟨(M.k1 (.coins κ' i) rfl fun s => (hS _ s).elim (fun e => ei ?_) fun p => p ρ.snt).trans V.coins,
      fun b => (M.k2 (.draw (κ', i, b) 0) (unshared_of_own trivial) ei).trans (V.lot b),
      fun b => (M.k2 (.list κ' i 0 b) (unshared_of_own trivial) ei).trans (V.seed b),
      fun b => (M.k2 (.list κ' i 1 b) (unshared_of_own trivial) ei).trans (V.master b),
      (M.k2 (.coins κ' i) rfl ei).trans V.rows,
      V.lots, V.seeds, V.masters, V.drawnRows⟩
    cases e; exact ⟨rfl, rfl⟩
end Freshet.Dealing.RealLazy
