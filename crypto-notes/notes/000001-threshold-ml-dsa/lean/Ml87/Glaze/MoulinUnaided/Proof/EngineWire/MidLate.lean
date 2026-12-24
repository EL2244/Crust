import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidOps
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Plant
-- A copy of `MoulinUnaided.Proof.EngineWire.MidLate`, cut to what is used here, with no constant changed.
/-! # A late opening, on both sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits}
attribute [local irreducible] Tosses.opening plant matrix Common.each PMF.uniformOfFintype PMF.map PMF.bind PMF.pure ZMod

def slotOf (L : Limits) (w : World G) (n : Name G) (i : Party G) : ℕ :=
  (earlier ((looks w).take ((n.2 i).elim id id)) + 1) % (L.tries + 1)
/-- The state after the opening `r` with the value `v`. -/
def Opened (L : Limits) (u : St K Γ) (n : Name G) (e : Echo) (i : Party G) (d : Digest G) (c : Piece × Γ.W) (v : Coins G × Coin)
    (f : List (Digest G × Coin)) (cr : Tossed G) (r : Piece) (u' : St K Γ) : Prop :=
  ∃ z T m, u' = { u with toss := z, rows := T, w := { u.w with fours := f }, cr := cr } ∧
    (r, z) ∈ (Tosses.opening (P := Γ.plan) (n, e) i d c v m u.toss).support ∧ (∀ p y, u.rows p = some y → T p = some y) ∧
    (∀ p, T p ≠ none → u.rows p ≠ none ∨ e = .two ∧ ∃ j ∈ n.1.new, p = row (slotOf L u.w n i) j) ∧
    (e = .two → ∀ j ∈ n.1.new, T (row (slotOf L u.w n i) j) = some (nth m (G.point j - 1)))
variable {u : St K Γ} {n : Name G} {e : Echo} {i : Party G} {d : Digest G} {c : Piece × Γ.W}
theorem row_inj (hG : G.Ok) {t : Task G} {a} {i j : Party G} (hi : i ∈ t.new) (hj : j ∈ t.new) (e : row a i = row a j) : i = j := by
  unfold Task.new at hi hj
  rcases e' : t.to with _ | h <;> rw [e'] at hi hj
  · cases hi
  · have := hG.1 i; have := hG.1 j; have := (Prod.mk.inj (Prod.mk.inj e).2).1
    exact point_inj hG hi hj (by omega)
theorem late_tail (hG : G.Ok) (hP : Plants) (fresh : e = .two → ∀ j ∈ n.1.new, u.rows (row (slotOf L u.w n i) j) = none) (v f cr) :
    Cp (V := K.V) (Post ρ fun a b u' => a = b ∧ Opened L u n e i d c v f cr a u')
      (sample Γ.plan.ν >>= fun m => (fun r => (r.1, (u.left ρ).1, { (u.left ρ).2 with toss := r.2 })) <$>
        sample (Tosses.opening (P := Γ.plan) (n, e) i d c v m u.toss))
      (sample Γ.plan.ν >>= fun m : Matrices => sample (if e = .two then plant (slotOf L u.w n i) (n.1.new.sort (· ≤ ·)) m u.rows
        else .pure (m, u.rows)) >>= fun y => (fun r => (r.1, ({ u.w with fours := f }, u.k, cr), { (u.right ρ).2.1 with toss := r.2 }, y.2)) <$>
          sample (Tosses.opening (P := Γ.plan) (n, e) i d c v y.1 u.toss)) := by
  refine Cp.two _ _ _ (fun _ y => y.1) (fun g => ?_) fun m y hy => Cp.sample _ fun r hr =>
    ⟨{ u with toss := r.2, rows := y.2, w := { u.w with fours := f }, cr := cr }, rfl, rfl, rfl, _, _, y.1, rfl, hr, ?_⟩
  · split_ifs with h
    · exact (hP G _ _ _ ((sort_nodup ..).map_on fun i hi j hj e => row_inj hG ((mem_sort _).1 hi) ((mem_sort _).1 hj) e) (fun j hj => fresh h j ((mem_sort _).1 hj)) g).symm
    · simp only [mean_pure]
  · split_ifs at hy with h
    · obtain ⟨h1, h2, g, h3, h4⟩ := mem_plant hy
      refine ⟨h1, fun p hp => ?_, fun _ j hj => ?_⟩
      · by_cases k : ∃ j ∈ n.1.new, p = row (slotOf L u.w n i) j
        · exact .inr ⟨h, k⟩
        · exact .inl (by rwa [h2 p fun j a b => k ⟨j, (mem_sort _).1 a, b⟩] at hp)
      · rw [h3 j ((mem_sort _).2 hj), h4]
        unfold Task.new at hj ⊢
        rcases e' : n.1.to with _ | h <;> rw [e'] at hj
        · cases hj
        · exact congrArg some (nth_written hG g hj).symm
    · cases (PMF.mem_support_pure_iff ..).1 hy
      exact ⟨fun _ _ => id, fun _ => .inl, fun c => absurd c h⟩
theorem Cp.left3 {Z α β γ δ ε η : Type} {V : Z → Type} {Rel : α → β → Prop} {p' : Prog Z V β} (μ : PMF γ) (ν : PMF δ) (o : γ → δ → PMF ε)
    (k : ε → η) {f : η → α} (h : Cp Rel (Common.sample μ >>= fun v => Common.sample ν >>= fun m => (fun r => f (k r)) <$> Common.sample (o v m)) p') :
    Cp Rel (f <$> Common.sample ((μ.bind fun v => ν.bind fun m => o v m).map k)) p' := fun σ g T F F' hF => le_of_eq_of_le (by
  simp only [lawWith_map, lawWith_sample, lawWith_sample_seq, mean_map, mean_bind]) (h σ g T F F' hF)
theorem late_left {δ : Type} {Rel} {p' : Prog K.Z K.V δ} (hv : u.toss.vowed ((n, e), i) = some (c, none))
    (h : Cp Rel (sample Γ.plan.μ >>= fun v => sample Γ.plan.ν >>= fun m =>
      (fun r => (r.1, (u.left ρ).1, { (u.left ρ).2 with toss := r.2 })) <$>
        sample (Tosses.opening (P := Γ.plan) (n, e) i d c v m u.toss)) p') :
    Cp Rel ((prim (.toss (.reveal (n, e) i d))).serve (mid ρ s (K.after ρ.lay)) (u.left ρ)) p' := by
  rw [serve_prim]
  have : Tosses.host false (.reveal (n, e) i d) u.toss = Γ.plan.μ.bind fun v => Γ.plan.ν.bind fun m =>
    Tosses.opening (P := Γ.plan) (n, e) i d c v m u.toss := by simp only [Tosses.host, hv]
  show Cp _ (_ <$> sample (PMF.map _ (Tosses.host false (.reveal (n, e) i d) u.toss))) _
  rw [this]
  exact Cp.left3 (V := K.V) _ _ _ _ h
theorem late_right (hv : u.toss.vowed ((n, e), i) = some (c, none)) :
    (prim (.toss (.reveal (n, e) i d))).serve (hyb ρ s L (K.after ρ.lay)) (u.right ρ) = late ρ s L (K.after ρ.lay) n e i d c (u.right ρ) := by
  rw [serve_prim, hyb_reveal, show (u.right ρ).2.1.toss.vowed ((n, e), i) = some (c, none) from hv]
/-- The network shows no value. -/
theorem late_none (hG : G.Ok) (hP : Plants) (hv : u.toss.vowed ((n, e), i) = some (c, none)) (he : e = .four)
    (hn : ¬ ∀ j ∈ d.1.new \ G.C, (u.w.tag .four d j).isSome) :
    Tri ρ s L u (prim (.toss (.reveal (n, e) i d))) (prim (.toss (.reveal (n, e) i d)))
      fun a b u' => a = b ∧ ∃ v, Opened L u n e i d c v u.w.fours u.cr a u' := by
  subst he
  unfold Tri; rw [late_right hv]
  refine late_left hv ?_
  have : Engine.Shared.answer (F := K.face) ρ (fun _ => s) (real ρ s) (.coin .four d) u.w = pure (none, u.w) :=
    (if_neg fun h => h.1 rfl).trans (if_neg fun h => hn h.2.1)
  unfold late
  erw [this]
  exact Cp.same _ fun v _ => (late_tail hG hP (fun h => by cases h) v _ _).mono fun _ _ ⟨u', a, b, q, o⟩ => ⟨u', a, b, q, v, o⟩
/-- The network draws toss 4. -/
theorem late_four (hG : G.Ok) (hP : Plants) (hv : u.toss.vowed ((n, e), i) = some (c, none)) (he : e = .four)
    (hn : (d.1.new \ G.C).Nonempty ∧ (∀ j ∈ d.1.new \ G.C, (u.w.tag .four d j).isSome) ∧ u.w.NearTagged .one d.rid)
    (hl : u.w.fours.lookup d.near = none) (hR : u.cr.length < G.R) :
    Tri ρ s L u (prim (.toss (.reveal (n, e) i d))) (prim (.toss (.reveal (n, e) i d)))
      fun a b u' => a = b ∧ ∃ v y, Opened L u n e i d c v ((d.near, v.2) :: u.w.fours) (y :: u.cr) a u' := by
  subst he
  unfold Tri; rw [late_right hv]
  refine late_left hv ?_
  have : (ofCoins (Engine.Shared.answer (F := K.face) ρ (fun _ => s) (real ρ s) (.coin .four d) u.w)).serve (K.after ρ.lay).around (u.k, u.cr) =
      sample (unif Coin) >>= fun g => pure ((some (u.w.coin .four d, g), { u.w with fours := (d.near, g) :: u.w.fours }),
        u.k, (d.1.to.getD 0, 0, g) :: u.cr) := by
    rw [show Engine.Shared.answer (F := K.face) ρ (fun _ => s) (real ρ s) (.coin .four d) u.w = _ from
      (if_neg fun h => h.1 rfl).trans ((if_pos ⟨hn.1, hn.2.1, fun _ => hn.2.2⟩).trans (if_pos rfl)), World.four, hl]
    show (K.functionality ρ.lay (.inr (none, .toss _ _)) (u.k, u.cr)).bind _ = _
    rw [Rest.functionality, if_pos hR]; rfl
  have h2 : late ρ s L (K.after ρ.lay) n .four i d c (u.right ρ) = sample (unif Coin) >>= fun g => sample Γ.plan.μ >>= fun v =>
      sample Γ.plan.ν >>= fun m : Matrices => sample (if Echo.four = .two then plant (slotOf L u.w n i) (n.1.new.sort (· ≤ ·)) m u.rows
        else .pure (m, u.rows)) >>= fun y => (fun r => (r.1, ({ u.w with fours := (d.near, g) :: u.w.fours }, u.k,
          (d.1.to.getD 0, 0, g) :: u.cr), { (u.right ρ).2.1 with toss := r.2 }, y.2)) <$>
          sample (Tosses.opening (P := Γ.plan) (n, .four) i d c (mix .four (some (u.w.coin .four d, g)) v) y.1 u.toss) := by
    unfold late
    erw [this, LawfulMonad.bind_assoc]
  have h3 : ∀ g v, mix .four (some (u.w.coin .four d, g)) v = (v.1, g) := fun _ _ => if_pos rfl
  rw [h2]; simp only [h3]
  refine Cp.two _ _ (fun _ => Γ.plan.μ) (fun g v => (v.1, g)) (fun g => ?_) fun g v _ => ?_
  · simp only [mean_unif_prod, mean_const]; exact mean_comm ..
  · refine (late_tail hG hP (fun h => by cases h) (v.1, g) _ _).mono ?_
    rintro _ _ ⟨u', a, b, q, o⟩
    exact ⟨u', a, b, q, (v.1, g), _, o⟩
/-- The value of toss 1, 2 or 3 is the fresh draw of `i₀`. -/
theorem late_lead (hG : G.Ok) (hP : Plants) {U : Coins G → St K Γ} (hU : ∀ x, (U x).left ρ = (U (0, 0, 1, 0)).left ρ)
    (hv : ∀ x, (U x).toss.vowed ((n, e), i) = some (c, none)) (he : ∀ x, Engine.Shared.Early (U x).w e d)
    (hc : ∀ x, (U x).w.coin e d = x) (fresh : ∀ x, e = .two → ∀ j ∈ n.1.new, (U x).rows (row (slotOf L (U x).w n i) j) = none) :
    TriS ρ s L U (prim (.toss (.reveal (n, e) i d))) (prim (.toss (.reveal (n, e) i d)))
      fun a b u' => a = b ∧ ∃ v, Opened L (U v.1) n e i d c v (U v.1).w.fours (U v.1).cr a u' := by
  unfold TriS
  refine late_left (hv _) ?_
  have : ∀ x, (prim (.toss (.reveal (n, e) i d))).serve (hyb ρ s L (K.after ρ.lay)) ((U x).right ρ) = sample Γ.plan.μ >>= fun v =>
      sample Γ.plan.ν >>= fun m : Matrices => sample (if e = .two then plant (slotOf L (U x).w n i) (n.1.new.sort (· ≤ ·)) m (U x).rows
        else .pure (m, (U x).rows)) >>= fun y => (fun r => (r.1, ((U x).w, (U x).k, (U x).cr), { ((U x).right ρ).2.1 with toss := r.2 }, y.2)) <$>
          sample (Tosses.opening (P := Γ.plan) (n, e) i d c (x, v.2) y.1 (U x).toss) := fun x => by
    rw [late_right (hv x)]
    unfold late
    erw [show Engine.Shared.answer (F := K.face) ρ (fun _ => s) (real ρ s) (.coin e d) (U x).w = _ from if_pos (he x)]
    rw [hc]
    have (v : Coins G × Coin) : mix e (some (x, 0)) v = (x, v.2) := if_neg (he x).1
    simp only [← this]; rfl
  simp only [this]
  refine Cp.two _ _ (fun _ => Γ.plan.μ) (fun x v => (x, v.2)) (fun g => ?_) fun x v _ => ?_
  · simp only [mean_unif_prod, mean_const]
  · have t : (U (0, 0, 1, 0)).toss = (U x).toss := (congrArg (·.2.toss) (hU x)).symm
    rw [← hU x, t]
    exact (late_tail hG hP (fresh x) (x, v.2) _ _).mono fun _ _ ⟨u', a, b, q, o⟩ => ⟨u', a, b, q, (x, v.2), o⟩
end MoulinUnaided.EngineWire
