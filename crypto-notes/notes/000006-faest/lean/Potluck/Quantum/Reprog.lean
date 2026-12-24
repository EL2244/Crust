import Potluck.Quantum.Grind
/-! The reprogramming lemma (`lem:q-reprog`(b) of the paper), with the weights as the one-qubit test measures them. -/
namespace Faest.Quantum
open Prog hiding pure bind
open Single (sigOf)
variable {d : Nat} {α : Type} {C : Ctx}

def seen (s : Live C) (H : Fn C.P.M) : Fn C.P.M := ovr (s.prog.lookup ·) H

theorem ev_askOver (ov) (H : Fn C.P.M) (q f) : (askOver C ov q).ev H f = f (ovr ov H q) := by
  unfold askOver ovr; cases ov q <;> rfl

def blk (ps : List C.Presig) (j : Nat) (q : Query) : Bool := (ps[j]?.map fun p => block C p.pub.ch2 p.a q).getD false

theorem blk_tag {ps : List C.Presig} {j q} (h : blk ps j q = true) : q.tag = .H23 ∧ j < ps.length := by
  unfold blk at h
  cases e : ps[j]? with
  | none => simp [e] at h
  | some p => rw [e] at h; exact ⟨block_tag h, (List.getElem?_eq_some_iff.1 e).1⟩

structure Setup (C : Ctx) (α : Type) where
  pk : PK C.P
  ps : List C.Presig
  g : α → C.Signed → Fn C.P.M → Rat
  g01 : ∀ a s H, 0 ≤ g a s H ∧ g a s H ≤ 1
  BL : Nat → List Query
  sub : ∀ j, ∀ q ∈ BL j, blk ps j q = true
  pts : ∀ j p, ps[j]? = some p → ∀ mu c, pt p.pub.ch2 p.a mu c ∈ BL j
  disj : ∀ i j q, blk ps i q = true → blk ps j q = true → i = j

def hits (B : Query → Bool) : C.PreQ → Bool | .ro x => B x | _ => false

namespace Setup
variable (X : Setup C α) (w : Bool)

abbrev hd := oracles C X.pk (X.ps.map (session C w))

noncomputable def V (p : QProg C.PreSig C.P.M d α) (s : Live C) (H : Fn C.P.M) (χ : QState d) : Rat :=
  (p.simulate (X.hd w) (fun s q => s.prog.lookup q) s).runK H χ fun r χ => X.g r.1 r.2.signed (seen r.2 H) * qnorm χ

noncomputable def T (j : Nat) (H H' : Fn C.P.M) : QProg C.PreSig C.P.M d α → Live C → QState d → QState d → Rat
  | .pure _, _, _, _ => 0
  | .unif _ k, s, u, v => avg fun i => T j H H' (k i) s u v
  | .query q k, s, u, v => if finishes C j s.count q then 144 / 625 * dist2 u v
      else if hits (blk X.ps j) q then 9 / 25 * qnorm u + 16 / 25 * qnorm v
      else (X.hd w q s).ev H fun r => T j H H' (k r.1) r.2 u v
  | .gate U _ k, s, u, v => T j H H' k s (applyGate U u) (applyGate U v)
  | .measure b k, s, u, v => T j H H' (k true) s (cut b true u) (cut b true v) + T j H H' (k false) s (cut b false u) (cut b false v)
  | .qquery x put _ k, s, u, v => T j H H' k s (answer (seen s H) x put u) (answer (seen s H') x put v)

theorem T_nonneg (j H H') (p : QProg C.PreSig C.P.M d α) (s u v) : 0 ≤ X.T w j H H' p s u v := by
  induction p generalizing s u v with
  | pure a => exact Rat.le_refl
  | unif n k ih => exact avg_nonneg fun _ => ih ..
  | query q k ih =>
    have := qnorm_nonneg u; have := qnorm_nonneg v; have : 0 ≤ dist2 u v := qnorm_nonneg _
    simp only [T]; split
    · clear ih; grind
    split
    · clear ih; grind
    · exact ev_nonneg _ _ fun _ => ih ..
  | gate U h k ih => exact ih ..
  | measure b k ih => exact Rat.add_nonneg (ih ..) (ih ..)
  | qquery x put h k ih => exact ih ..

variable (κ : Rat) (o : Fn C.P.M → Fn C.P.M)

noncomputable def Wj (j : Nat) (p : QProg C.PreSig C.P.M d α) (s : Live C) (ψ : PState C.P.M d) (H : Fn C.P.M) : Rat :=
  Es (X.BL j) (fun H' => X.T w j (o H) (o H') p s (ψ H) (ψ H')) H

noncomputable def Y (p : QProg C.PreSig C.P.M d α) (s : Live C) (ψ φ : PState C.P.M d) (H : Fn C.P.M) : Rat :=
  κ * X.V w p s (o H) (ψ H) + 4 * dist2 (ψ H) (φ H)
    + 625 / 72 * lsum (List.range X.ps.length) fun j => ind (j ∉ s.used) * X.Wj w o j p s ψ H

variable (s : Live C) (ψ φ : PState C.P.M d) (H : Fn C.P.M)

theorem Y_pure (a : α) : X.Y w κ o (.pure a) s ψ φ H =
    κ * (X.g a s.signed (seen s (o H)) * qnorm (ψ H)) + 4 * dist2 (ψ H) (φ H) := by
  simp only [Y, Wj, T, Es_const, Rat.mul_zero, lsum_zero, Rat.add_zero]; rfl

theorem Y_unif (n k) : X.Y w κ o (.unif n k) s ψ φ H = avg fun i => X.Y w κ o (k i) s ψ φ H := by
  simp only [Y, Wj, T, Es_avg, avg_add, avg_mul_left, avg_const, avg_lsum]; rfl

theorem Y_gate (U h k) : X.Y w κ o k s (fun H => applyGate U (ψ H)) (fun H => applyGate U (φ H)) H ≤
    X.Y w κ o (.gate U h k) s ψ φ H :=
  Rat.add_le_add_right.2 (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (dist_gate h _ _) (by decide)))

theorem Y_measure (b k) : X.Y w κ o (.measure b k) s ψ φ H =
    X.Y w κ o (k true) s (fun H => cut b true (ψ H)) (fun H => cut b true (φ H)) H +
    X.Y w κ o (k false) s (fun H => cut b false (ψ H)) (fun H => cut b false (φ H)) H := by
  simp only [Y, V, Wj, T, runK_sim_measure, Es_add, Rat.mul_add, lsum_add, ← dist_cut b (ψ H)]; grind

theorem Y_qquery (x put h k) : X.Y w κ o (.qquery x put h k) s ψ φ H =
    X.Y w κ o k s (fun H => answer (seen s (o H)) x put (ψ H)) (fun H => answer (seen s (o H)) x put (φ H)) H := by
  simp only [Y]; rw [dist_answer h]; rfl

theorem Y_query (q k) (φ' : PState C.P.M d) {U} (hU : All (fun r => r.2.used = U) (X.hd w q s))
    (h : ∀ j < X.ps.length, j ∉ U → finishes C j s.count q = false ∧ hits (blk X.ps j) q = false) :
    X.Y w κ o (.query q k) s ψ φ H = (X.hd w q s).ev (o H) (fun r => X.Y w κ o (k r.1) r.2 ψ φ' H)
      + 4 * (dist2 (ψ H) (φ H) - dist2 (ψ H) (φ' H))
      + 625 / 72 * lsum (List.range X.ps.length) fun j => (ind (j ∉ s.used) - ind (j ∉ U)) * X.Wj w o j (.query q k) s ψ H := by
  have e : lsum (List.range X.ps.length) (fun j => ind (j ∉ s.used) * X.Wj w o j (.query q k) s ψ H) =
      lsum (List.range X.ps.length) (fun j => (X.hd w q s).ev (o H) fun r => ind (j ∉ r.2.used) * X.Wj w o j (k r.1) r.2 ψ H) +
      lsum (List.range X.ps.length) fun j => (ind (j ∉ s.used) - ind (j ∉ U)) * X.Wj w o j (.query q k) s ψ H := by
    rw [← lsum_add]
    refine lsum_congr fun j hj => ?_
    rw [ev_congr_on hU (g := fun r => ind (j ∉ U) * X.Wj w o j (k r.1) r.2 ψ H) (fun r e => by rw [e]), ev_mul_left]
    by_cases hu : j ∉ U
    · have := h j (List.mem_range.1 hj) hu
      simp only [Wj, T, this.1, this.2, Bool.false_eq_true, ite_false, Es_ev]; clear h hU; grind
    · rw [ind_false hu]; clear h hU; grind
  simp only [Y, ev_add, ev_mul_left, ev_const, ev_lsum, e, V, runK_sim_query]; clear e h hU; grind

theorem Y_plain (q k) (hU : All (fun r => r.2.used = s.used) (X.hd w q s))
    (h : ∀ j < X.ps.length, j ∉ s.used → finishes C j s.count q = false ∧ hits (blk X.ps j) q = false) :
    X.Y w κ o (.query q k) s ψ φ H = (X.hd w q s).ev (o H) (fun r => X.Y w κ o (k r.1) r.2 ψ φ H) := by
  rw [Y_query X w κ o s ψ φ H q k φ hU h]
  simp only [Rat.sub_self, Rat.zero_mul, lsum_zero, Rat.mul_zero, Rat.add_zero]

theorem Y_hit (hκ : -1 ≤ κ) {x j} (hj : j ∉ s.used) (hx : blk X.ps j x = true) (k) :
    0 ≤ X.Y w κ o (.query (.ro x) k) s ψ φ H := by
  have h1 := le_lsum_of_mem (l := List.range X.ps.length) (f := fun j => ind (j ∉ s.used) * X.Wj w o j (.query (.ro x) k) s ψ H)
    (fun j _ => Rat.mul_nonneg (ind_nonneg _) (Es_nonneg fun _ => X.T_nonneg ..)) (List.mem_range.2 (blk_tag hx).2)
  have h2 : 9 / 25 * qnorm (ψ H) ≤ X.Wj w o j (.query (.ro x) k) s ψ H := by
    rw [← Es_const (X.BL j) (9 / 25 * _) H]
    refine Es_mono fun G => ?_
    have := qnorm_nonneg (ψ G)
    simp only [T, finishes, hits, hx, Bool.false_eq_true, ite_false, ite_true]; clear h1; grind
  have h3 : 0 ≤ X.V w (.query (.ro x) k) s (o H) (ψ H) :=
    runK_nonneg _ _ (fun _ _ => Rat.mul_nonneg (X.g01 ..).1 (qnorm_nonneg _)) _
  have h4 : X.V w (.query (.ro x) k) s (o H) (ψ H) ≤ 1 * qnorm (ψ H) :=
    runK_le_mul _ _ (by decide) (fun _ _ => Rat.mul_le_mul_of_nonneg_right (X.g01 ..).2 (qnorm_nonneg _)) _
  have := Rat.mul_le_mul_of_nonneg_right hκ h3
  have : 0 ≤ dist2 (ψ H) (φ H) := qnorm_nonneg _
  simp only [ind_true hj] at h1
  unfold Y; grind

def after (s : Live C) (j : Nat) (msg : Bits) (r : Option (Signature C.P) × Cache C.P.M) : Live C :=
  { s with used := j :: s.used, signed := (msg, r.1) :: s.signed, prog := r.2 ++ s.prog }

theorem hd_fin {s : Live C} {j p} (h : j < s.count ∧ j ∉ s.used) (hp : X.ps[j]? = some p) (msg) : X.hd w (.fin j msg) s =
    (C.digest X.pk msg).bind fun mu => ((session C w p).fin mu).bind fun r => .pure (some (p.a, r.1), after s j msg r) := by
  simp only [hd, oracles, ite_eq_left h, List.getElem?_map, hp, Option.map_some]; rfl

theorem hd_refuse {s : Live C} {j} (h : ¬ ((j < s.count ∧ j ∉ s.used) ∧ j < X.ps.length)) (msg) :
    X.hd w (.fin j msg) s = .pure (none, s) := by
  have : (if j < s.count ∧ j ∉ s.used then (X.ps.map (session C w))[j]? else none) = none := by grind
  simp only [hd, oracles, this]

theorem Y_visit {j p} (h : j < s.count ∧ j ∉ s.used) (hp : X.ps[j]? = some p) (msg k) {L} (hL : ∀ q ∈ X.BL j, q ∈ L) :
    Es L (fun H => (X.hd w (.fin j msg) s).ev (o H) fun r => X.Y w κ o (k r.1) r.2 ψ (PiS (X.BL j) φ) H) H ≤
      Es L (X.Y w κ o (.query (.fin j msg) k) s ψ φ) H := by
  rw [← Es_tower hL, ← Es_tower hL (X.Y w κ o _ s ψ φ)]
  refine Es_mono fun G => ?_
  have e : ∀ F : Nat → Rat, lsum (List.range X.ps.length) (fun i => (ind (i ∉ s.used) - ind (i ∉ j :: s.used)) * F i) = F j := fun F => by
    have := lsum_ite_eq (List.nodup_range (n := X.ps.length)) j F
    rw [ite_eq_left (List.mem_range.2 (List.getElem?_eq_some_iff.1 hp).1)] at this
    rw [← this]
    refine lsum_congr fun i _ => ?_
    by_cases e : j = i
    · subst e; rw [ind_true h.2, ind_false (by simp), ite_eq_left rfl]; grind
    · rw [ind_congr (q := i ∉ j :: s.used) (by grind), ite_eq_right e]; grind
  rw [Es_congr fun H => Y_query X w κ o s ψ φ H (.fin j msg) k (PiS (X.BL j) φ) (U := j :: s.used)
    (by rw [hd_fin X w h hp]; simp only [all_bind]; exact all_of_forall (fun _ => all_of_forall (fun _ => rfl) _) _)
    (fun i _ hi => ⟨by simp only [finishes]; grind, rfl⟩)]
  have := project_le (X.BL j) ψ φ G
  simp only [e, Wj, T, finishes, h.1, and_self, decide_true, ite_true, Es_add, Es_mul_left, Es_sub]
  clear e; grind

theorem Y_shift (p) {ov : Query → Option C.Ans} (h : ∀ j, j ∉ s.used → ∀ q ∈ X.BL j, ov q = none) :
    X.Y w κ o p s ψ φ (ovr ov H) =
      X.Y w κ (fun H => o (ovr ov H)) p s (fun H => ψ (ovr ov H)) (fun H => φ (ovr ov H)) H := by
  unfold Y; congr 2
  refine lsum_congr fun j _ => ?_
  by_cases hj : j ∉ s.used
  · unfold Wj; rw [Es_ovr (h j hj)]
  · simp only [ind_false hj, Rat.zero_mul]

def Open (used : List Nat) (q : Query) : Prop := ∃ j, j ∉ used ∧ q ∈ X.BL j

def Inv (s : Live C) : Prop := ∀ q, (∀ j ∈ s.used, blk X.ps j q = false) → s.prog.lookup q = none

abbrev bare (s : Live C) : Live C := { s with prog := [] }

theorem ev_session_true (p : C.Presig) (mu) (H H0 : Fn C.P.M) (f) : ((session C true p).fin mu).ev H f =
    (C.sampleUntil (2 ^ 32)).ev H0 fun l => f (sigOf C (tokenOf C p l) mu, tbl p.pub.ch2 p.a mu 0 l) := by
  unfold session; generalize 2 ^ 32 = n
  simp only [ite_true, ev_bind]
  exact ev_coins (sample_noQ _ n) _ _ _

theorem ev_session_false (p : C.Presig) (mu) (H : Fn C.P.M) (f) : ((session C false p).fin mu).ev H f =
    (C.finish p mu).ev H fun σ => f (σ, []) := by
  simp only [session, Bool.false_eq_true, ite_false, ev_bind, ev_pure]

theorem main (p : QProg C.PreSig C.P.M d α) (hs : X.Inv s) (ψ0 ψ1 φ : PState C.P.M d) :
    Pos (X.Open s.used) fun H => X.Y false (-1) (seen s) p (bare s) ψ0 φ H + X.Y true 2 id p s ψ1 φ H := by
  induction p generalizing s ψ0 ψ1 φ with
  | pure a =>
    refine fun L _ _ => Es_nonneg fun H => ?_
    rw [Y_pure, Y_pure]
    show 0 ≤ -1 * (X.g a s.signed (seen s H) * _) + _ + (2 * (X.g a s.signed (seen s H) * _) + _)
    have h : qnorm (ψ0 H) ≤ 2 * qnorm (ψ1 H) + 4 * (dist2 (ψ0 H) (φ H) + dist2 (ψ1 H) (φ H)) := by
      simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add]
      refine lsum_mono fun i _ => ?_
      have := sq_pos (ψ0 H i - 2 * ψ1 H i); have := sq_pos (ψ0 H i + ψ1 H i - 2 * φ H i)
      simp only [qsub]; grind
    have g := X.g01 a s.signed (seen s H)
    have := Rat.mul_le_mul_of_nonneg_left h g.1
    have := Rat.mul_le_mul_of_nonneg_right g.2 (show 0 ≤ dist2 (ψ0 H) (φ H) + dist2 (ψ1 H) (φ H) from
      Rat.add_nonneg (qnorm_nonneg _) (qnorm_nonneg _))
    grind
  | unif n k ih =>
    intro L hL H
    simp only [Y_unif, ← avg_add, Es_avg]
    exact avg_nonneg fun i => ih i s hs _ _ _ L hL H
  | gate U h k ih =>
    exact (ih s hs _ _ _).mono fun H => Rat.le_trans (Rat.add_le_add_right.2 (Y_gate ..)) (Rat.add_le_add_left.2 (Y_gate ..))
  | measure b k ih =>
    intro L hL H
    have := fun r => ih r s hs (fun H => cut b r (ψ0 H)) (fun H => cut b r (ψ1 H)) (fun H => cut b r (φ H)) L hL H
    refine Rat.le_trans (Rat.add_nonneg (this true) (this false)) ?_
    rw [← Es_add]; clear ih this
    exact Es_mono fun H => by simp only [Y_measure]; grind
  | qquery x put h k ih => simp only [Y_qquery]; exact ih s hs _ _ _
  | query q k ih =>
    have plain := fun (h0 : ∀ w, All (fun r => r.2.used = s.used) (X.hd w q s) ∧ All (fun r => r.2.used = s.used) (X.hd w q (bare s))) h H =>
      congr (congrArg (· + ·) (Y_plain X false (-1) (seen s) (bare s) ψ0 φ H q k (h0 _).2 h)) (Y_plain X true 2 id s ψ1 φ H q k (h0 _).1 h)
    cases q with
    | sign msg rho => rw [funext (plain (fun _ => ⟨rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl⟩)]; exact ih none s hs _ _ _
    | pre =>
      rw [funext (plain (fun _ => ⟨rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl⟩)]
      simp only [hd, oracles, ev_pure, List.getElem?_map, Option.map_map]
      exact ih _ { s with count := s.count + 1 } hs _ _ _
    | ro x =>
      by_cases hx : ∃ j, j ∉ s.used ∧ blk X.ps j x = true
      · obtain ⟨j, hj, hx⟩ := hx
        exact fun L _ _ => Es_nonneg fun H => Rat.add_nonneg (Y_hit X false (-1) (seen s) (bare s) ψ0 φ H (by decide) hj hx k)
          (Y_hit X true 2 id s ψ1 φ H (by decide) hj hx k)
      rw [funext (plain (fun _ => ⟨all_bind.2 (all_of_forall (fun _ => rfl) _), all_bind.2 (all_of_forall (fun _ => rfl) _)⟩)
        fun j _ hj => ⟨rfl, Bool.eq_false_iff.2 fun h => hx ⟨j, hj, h⟩⟩)]
      simp only [hd, oracles, ev_bind, ev_askOver, ev_pure]
      exact Pos.fix (x := x) (fun ⟨j, hj, h⟩ => hx ⟨j, hj, X.sub j x h⟩) fun y => ih ((s.prog.lookup x).getD y) s hs ψ0 ψ1 φ
    | fin j msg =>
      by_cases h : ¬ ((j < s.count ∧ j ∉ s.used) ∧ j < X.ps.length)
      · rw [funext (plain (fun w => by rw [hd_refuse X w h, hd_refuse X w (s := bare s) h]; exact ⟨rfl, rfl⟩)
          fun i _ _ => ⟨by simp only [finishes]; clear plain ih; grind, rfl⟩), hd_refuse X _ h, hd_refuse X _ (s := bare s) h]
        exact ih none s hs _ _ _
      clear plain
      obtain ⟨h, hj⟩ := Classical.not_not.1 h
      obtain ⟨p, hp⟩ : ∃ p, X.ps[j]? = some p := ⟨_, List.getElem?_eq_getElem hj⟩
      have free : ∀ q ∈ X.BL j, s.prog.lookup q = none := fun q hq =>
        hs q fun i hi => Bool.eq_false_iff.2 fun b => h.2 (X.disj _ _ _ b (X.sub j q hq) ▸ hi)
      have hmu : ∀ H, seen s H ⟨.H20, C.z0 X.pk msg⟩ = H ⟨.H20, C.z0 X.pk msg⟩ := fun H => by
        simp only [seen, ovr]; rw [hs ⟨.H20, C.z0 X.pk msg⟩ fun i _ => Bool.eq_false_iff.2 fun b => nomatch (blk_tag b).1]; rfl
      have key : ∀ mu, Pos (X.Open s.used) fun H =>
          ((session C false p).fin mu).ev (seen s H) (fun r => X.Y false (-1) (seen s) (k (some (p.a, r.1))) (after (bare s) j msg r) ψ0 (PiS (X.BL j) φ) H) +
          ((session C true p).fin mu).ev H fun r => X.Y true 2 id (k (some (p.a, r.1))) (after s j msg r) ψ1 (PiS (X.BL j) φ) H := by
        intro mu L hL H0
        have hpt := X.pts j p hp mu
        have e : ∀ H f, (C.finish p mu).ev (seen s H) f = (C.finish p mu).ev H f := fun H f =>
          ev_agree (V := (· ∉ X.BL j)) (finish_avoids p mu fun c => by simpa using hpt c)
            (fun q hq => by simp only [seen, ovr]; rw [free q (by simpa using hq)]; rfl) f
        rw [Es_add]
        simp only [ev_session_false, e]
        rw [Es_congr fun H => ev_session_true p mu H H0 _, Es_ev, finish_resample p mu (fun c => hL _ ⟨j, h.2, hpt c⟩), ← ev_add]
        refine ev_nonneg _ _ fun l => ?_
        have out : ∀ q, q ∉ X.BL j → (tbl p.pub.ch2 p.a mu 0 l).lookup q = none := fun q hq =>
          tbl_lookup _ _ _ fun c e => hq (e ▸ hpt c)
        generalize tbl p.pub.ch2 p.a mu 0 l = t at out ⊢
        generalize sigOf C (tokenOf C p l) mu = σ
        have inv : X.Inv (after s j msg (σ, t)) := fun q hq => by
          simp only [after, List.lookup_append]
          rw [hs q fun i hi => hq i (List.mem_cons_of_mem _ hi), out q fun b => by
            have := hq j List.mem_cons_self; rw [X.sub j q b] at this; cases this]; rfl
        refine Rat.le_trans (ih (some (p.a, σ)) _ inv (fun H => ψ0 (ovr (t.lookup ·) H)) ψ1 (PiS (X.BL j) φ) L
          (fun q ⟨i, hi, hq⟩ => hL q ⟨i, fun b => hi (List.mem_cons_of_mem _ b), hq⟩) H0) ?_
        rw [Es_add]
        refine Rat.add_le_add_right.2 (Es_mono fun H => ?_)
        rw [Y_shift _ _ _ _ (after (bare s) j msg (σ, [])) _ _ _ _ fun i hi q hq => out q fun b =>
          hi (X.disj _ _ _ (X.sub j q b) (X.sub i q hq) ▸ List.mem_cons_self)]
        have e1 : (fun H => seen s (ovr (t.lookup ·) H)) = seen (after s j msg (σ, t)) := by
          funext H q
          simp only [seen, ovr, after, List.lookup_append]
          by_cases b : q ∈ X.BL j
          · simp [free q b]
          · simp [out q b]
        have e2 : (fun H => PiS (X.BL j) φ (ovr (t.lookup ·) H)) = PiS (X.BL j) φ := by
          funext H i; exact Es_inv _ fun q hq => by simp only [ovr, out q hq]; rfl
        rw [e1, e2]; exact Rat.le_refl
      intro L hL H0
      have hB : ∀ q ∈ X.BL j, q ∈ L := fun q hq => hL q ⟨j, h.2, hq⟩
      rw [Es_add]
      refine Rat.le_trans ?_ (Rat.le_trans (Rat.add_le_add_right.2 (Y_visit X false _ _ (bare s) ψ0 φ H0 h hp msg k hB))
        (Rat.add_le_add_left.2 (Y_visit X true _ _ s ψ1 φ H0 h hp msg k hB)))
      rw [← Es_add, hd_fin X _ h hp, hd_fin X _ (s := bare s) h hp]
      simp only [ev_bind, Ctx.digest, Ctx.ev_hash, ev_pure, hmu]
      exact Pos.fix (x := ⟨.H20, C.z0 X.pk msg⟩) (fun ⟨i, _, b⟩ => nomatch (blk_tag (X.sub i _ b)).1)
        (fun y => key (y.setWidth _)) L hL H0

end Setup
end Faest.Quantum
