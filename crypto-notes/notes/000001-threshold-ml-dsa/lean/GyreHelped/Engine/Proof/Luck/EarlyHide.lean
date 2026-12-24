import GyreHelped.Engine.Proof.Luck.EarlyKeyCert
import GyreHelped.Engine.Proof.Luck.EarlyDeal
import GyreHelped.Engine.Proof.Luck.EarlyStep
import GyreHelped.Engine.Proof.Luck.Early
import GyreHelped.Engine.Proof.Deal.Batch
/-! # A coin is hidden before it opens

`CoinHidden`. For a view `W` after whose echo a coin opens, each `Δ` of the field of coins gives polynomials that vanish at the
corrupt helpers and have the coordinates of `Δ` at their lanes. The shift of `W` (`sign_cert`, `key_cert`) moves the coin's
sharings by them, and a move of the streams between honest helpers realizes it (`rshift`). While no honest helper has gone past
`W`, the game reads the same on the moved table (`answer_congr`). The honest helpers' points fix the polynomials, so a list is
the true opening under one `Δ` at most. -/
noncomputable section
namespace GyreHelped.Engine.Luck.Hide
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {α : Type}

/-! ## The move of the table -/

/-- Streams among helpers, as streams among parties. -/
def roleLift (δ : Deal.Streams p.M) : Role p → Role p → ℕ → Fq
  | .inl i, .inl j => δ i j
  | _, _ => 0
/-- The table that holds `δ k` at take `k` of the dealing `d` of run `r`, and zero elsewhere. -/
def tableMove (r : Run p) (d : Dealing p) (δ : ℕ → Deal.Streams p.M) : Table p L :=
  (fun z => if z.1 = r ∧ z.2.1 = d then roleLift (δ z.2.2.1) z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 else 0, 0, 0)
theorem stream_move {r : Run p} {d : Dealing p} {δ : ℕ → Deal.Streams p.M} (hfew : ∀ k, 8 ≤ k → δ k = 0)
    (hfar : ∀ k i j x, p.len ≤ x → δ k i j x = 0) (hbad : ∀ k i j, i ∈ p.Ch ∨ j ∈ p.Ch → δ k i j = 0) (ω : Table p L)
    (x : Proc p κ) (d' : Dealing p) (k : ℕ) :
    x.stream (ω + tableMove r d δ) d' k = x.stream ω d' k + if x.run = r ∧ d' = d then roleLift (δ k) else 0 := by
  funext a b y
  have bad (hab : a.Bad ∨ b.Bad) : (if x.run = r ∧ d' = d then roleLift (δ k) else 0) a b y = 0 := by
    split_ifs
    · rcases a with i | i <;> rcases b with j | j <;> first | rfl | exact congrFun (hbad k i j hab) y
    · rfl
  simp only [Proc.stream, Pi.add_apply]
  by_cases h1 : b = x.party ∧ a.Bad
  · rw [if_pos h1, if_pos h1, bad (.inl h1.2), add_zero]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : a = x.party ∧ b.Bad
  · rw [if_pos h2, if_pos h2, bad (.inr h2.2), add_zero]
  rw [if_neg h2, if_neg h2]
  unfold Table.streams
  by_cases h3 : x.run = r ∧ d' = d
  · rw [if_pos h3]
    split_ifs with h4
    · simp [tableMove, h3]
    · have : roleLift (δ k) a b y = 0 := by
        rcases a with i | i <;> rcases b with j | j <;> try rfl
        by_cases h8 : k < 8
        · exact hfar k i j y (by omega)
        · simp [roleLift, hfew k (by omega)]
      rw [this, add_zero]
  · rw [if_neg h3]
    split_ifs with h4
    · simp [tableMove, h3]
    · simp

/-- The geometry of a batch with `κ` lanes. -/
abbrev geoOf (p : Setup) (κ : ℕ) : Geometry := ⟨p.M, p.h, κ⟩
/-- What a process holds of random sharings at a view, by take. -/
def heldTape (ω : Table p L) (x : Proc p κ) (d : Dealing p) (V : List (Input κ)) : ℕ → ℕ → Fq := fun k => (x.held ω d V k).1
/-- The polynomials with the coordinates of `Δ` at their lanes and zero at the corrupt helpers. -/
def lifted (p : Setup) (κ : ℕ) (Δ : Ext Fq) (e : ℕ) : Fq[X] := Deal.lift p.Ch fun s : Fin κ => coordAt Δ (e * κ + s)
/-- The polynomials of degree at most `d` that are zero at the corrupt helpers. -/
def quiet (p : Setup) (d : ℕ) : Submodule Fq Fq[X] where
  carrier := {P | P.natDegree ≤ d ∧ ∀ j ∈ p.Ch, P.eval (helperPt j) = 0}
  add_mem' ha hb := ⟨(natDegree_add_le _ _).trans (max_le ha.1 hb.1), fun j hj => by rw [eval_add, ha.2 j hj, hb.2 j hj, add_zero]⟩
  zero_mem' := ⟨by simp, fun _ _ => eval_zero⟩
  smul_mem' c P hP := ⟨(natDegree_smul_le _ _).trans hP.1, fun j hj => by rw [eval_smul, hP.2 j hj, smul_zero]⟩
theorem exists_dealt {U : List (Input κ)} {k : ℕ} (h : k < dealsIn U) : ∃ V, V ++ [.dealt] <+: U ∧ dealsIn V = k := by
  induction U using List.reverseRecOn with
  | nil => simp [dealsIn] at h
  | append_singleton U i ih =>
    by_cases hk : k < dealsIn U
    · obtain ⟨V, h1, h2⟩ := ih hk
      exact ⟨V, h1.trans (List.prefix_append _ _), h2⟩
    · rw [dealsIn_snoc] at h
      cases i <;> simp at h <;> first | omega | exact ⟨U, List.prefix_rfl, by omega⟩
theorem Cert.live {σ : Shift} {W V : List (Input κ)} {x : Fq} {Φ : (ℕ → ℕ → Fq) → Plan κ Fq α} (h : Cert σ W x Φ) (hV : V <+: W)
    (τ : ℕ → ℕ → Fq) (a : α) : (Φ τ).run V ≠ .pass a ∧ (Φ τ).run V ≠ .echo (.pass a) := by
  obtain ⟨d, k, e⟩ := h.opens τ
  obtain ⟨U, rfl⟩ := hV
  rw [List.append_assoc, Plan.run_append] at e
  constructor <;> intro e' <;> rw [e'] at e
  · cases U <;> simp only [List.nil_append, List.cons_append, pass_run_cons] at e <;> cases e
  · match U, e with
    | [], e => cases e
    | i :: U, e =>
      obtain rfl := inv_echo (ne_of_eq_of_ne e (by simp))
      rw [List.cons_append, Plan.run_cons, Plan.after] at e
      cases U <;> simp only [List.nil_append, List.cons_append, pass_run_cons] at e <;> cases e

/-- A shift for the view `W`, with the dealers `D`. -/
structure Ready (p : Setup) (σ : Shift) (W : List (Input κ)) (D : Finset (Fin p.M)) : Prop where
  (setup : p.Ok) (geo : (geoOf p κ).Ok) (few : (geoOf p κ).D₀ < #p.honest) (ok : σ.Ok W) (card : #D = p.M - p.h)
  (honest : ∀ i ∈ D, i ∉ p.Ch)
/-- The move of the table for `Δ`. -/
def moveOf (κ : ℕ) (σ : Shift) (D : Finset (Fin p.M)) (r : Run p) (d : Dealing p) (Δ : Ext Fq) : Table p L :=
  tableMove r d fun k => rshift (geoOf p κ) p.Ch D (σ.mv (lifted p κ Δ) k)

namespace Ready
variable {σ : Shift} {W : List (Input κ)} {D : Finset (Fin p.M)} (h : Ready p σ W D) (r : Run p) (d : Dealing p) (Δ : Ext Fq)
  (ω : Table p L)
include h
theorem fair (k : ℕ) : Fair (geoOf p κ) p.Ch D (σ.mv (lifted p κ Δ) k) (σ.B k) := by
  have hq (e : ℕ) : lifted p κ Δ e ∈ quiet p (geoOf p κ).D₀ :=
    ⟨(Deal.natDegree_lift (Deal.hM h.geo) (Deal.hκ h.geo) _ _).trans (by
      have := h.setup.2.2.2.2.1; simp only [Geometry.D₀]; omega),
      fun j hj => Deal.lift_eval_helper (Deal.hM h.geo) (Deal.hκ h.geo) _ _ hj⟩
  exact ⟨h.geo, h.card, h.honest, fun x => (h.ok.span _ _ hq k x).1, fun x => (h.ok.span _ _ hq k x).2, h.ok.small _ k⟩
theorem rshift_zero {k : ℕ} (hk : σ.B k = 0) : rshift (geoOf p κ) p.Ch D (σ.mv (lifted p κ Δ) k) = 0 := by
  have e : σ.mv (lifted p κ Δ) k = fun _ => 0 := funext fun x => h.ok.small _ k x (by omega)
  funext i j x
  simp [rshift, e, Deal.comb]
theorem stream {κ' : ℕ} (x : Proc p κ') (d' : Dealing p) (k : ℕ) : x.stream (ω + moveOf κ σ D r d Δ) d' k =
    x.stream ω d' k + if x.run = r ∧ d' = d then roleLift (rshift (geoOf p κ) p.Ch D (σ.mv (lifted p κ Δ) k)) else 0 :=
  stream_move (fun k hk => h.rshift_zero Δ (h.ok.few k hk))
    (fun k i j _ hx => (h.fair Δ k).far (h.ok.bound k) i j (h.setup.2.2.2.2.2.2.2.2.2.trans hx))
    (fun _ _ _ hb => funext (rshift_bad hb)) ω x d' k
theorem stream_other {κ' : ℕ} (x : Proc p κ') {d' : Dealing p} (hx : ¬ (x.run = r ∧ d' = d)) :
    x.stream (ω + moveOf κ σ D r d Δ) d' = x.stream ω d' := funext fun k => by rw [h.stream, if_neg hx, add_zero]
theorem stream_zero {κ' : ℕ} (x : Proc p κ') (d' : Dealing p) : x.stream (ω + moveOf κ σ D r d Δ) d' 0 = x.stream ω d' 0 := by
  have : roleLift (p := p) 0 = 0 := by funext a b; cases a <;> cases b <;> rfl
  rw [h.stream, h.rshift_zero Δ h.ok.first, this, ite_self, add_zero]
theorem streams (x : Proc p κ) (hx : x.run = r) (k : ℕ) : x.streams (ω + moveOf κ σ D r d Δ) d k =
    x.streams ω d k + rshift (geoOf p κ) p.Ch D (σ.mv (lifted p κ Δ) k) := by
  funext i j
  unfold Proc.streams
  rw [h.stream, if_pos ⟨hx, rfl⟩]
  rfl
theorem heldTape_eq {x : Proc p κ} {j : Fin p.M} (hj : x.party = .inl j) (hx : x.run = r) (V : List (Input κ)) :
    heldTape (ω + moveOf κ σ D r d Δ) x d V = heldTape ω x d V + cut V (σ.mv (lifted p κ Δ)) (helperPt j) := by
  funext k i
  simp only [heldTape, Proc.held, hj, cut, Pi.add_apply]
  split_ifs
  · rw [h.streams r d Δ ω x hx]
    exact (h.fair Δ k).tape_eq _ _ j i
  · simp

/-- **A member of the batch reads the same on the moved table**, while its view begins `W`. -/
theorem member {x : Proc p κ} {j : Fin p.M} (hj : x.party = .inl j) (hx : x.run = r) (hW : x.view <+: W) (hc : Counted x)
    {Φ : List (Input κ) → (ℕ → ℕ → Fq) → Plan κ Fq α} (hΦ : ∀ V, Cert σ W (helperPt j) (Φ V))
    (hD : Dealt (fun V => (Φ V (heldTape ω x d V)).run V) x) :
    (∀ V, V <+: x.view → Twin ((Φ V (heldTape (ω + moveOf κ σ D r d Δ) x d V)).run V) ((Φ V (heldTape ω x d V)).run V)) ∧
    (fun k => (x.held (ω + moveOf κ σ D r d Δ) d x.view k).2) = (fun k => (x.held ω d x.view k).2) ∧
    ∀ m n c, (Φ x.view (heldTape ω x d x.view)).run x.view = .deal m n c → ∀ nm j', Deal.sent (geoOf p κ) ⟨m, n⟩
      (Proc.streams (ω + moveOf κ σ D r d Δ) { x with dealNamed := x.dealNamed ++ [nm] } d x.dealNamed.length) j j' =
      Deal.sent (geoOf p κ) ⟨m, n⟩ (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } d x.dealNamed.length) j j' := by
  obtain ⟨hd1, hd2⟩ := hc.deals (by rw [hj]; rfl)
  refine ⟨fun V hV => ?_, funext fun k => ?_, fun m n c e nm j' => ?_⟩
  · have hV' := hV.trans hW
    refine ⟨?_, fun a => iff_of_false ((hΦ V).live hV' _ a).1 ((hΦ V).live hV' _ a).1,
      fun a => iff_of_false ((hΦ V).live hV' _ a).2 ((hΦ V).live hV' _ a).2⟩
    rw [h.heldTape_eq r d Δ ω hj hx]
    exact (hΦ V).same _ _ V hV'
  · simp only [Proc.held, hj]
    split_ifs with hk
    · obtain ⟨V, hV, rfl⟩ := exists_dealt (U := x.view) (k := k) (hd2 ▸ hk.trans_le hc.counts)
      obtain ⟨m, n, c, e, e'⟩ := hD V hV
      rw [h.streams r d Δ ω x hx]
      refine (h.fair Δ _).covers_eq ?_ _ _ j
      rw [List.getD_eq_getElem?_getD, e']
      exact (hΦ V).deals _ V m n c (((List.prefix_append _ _).trans hV).trans hW) e
    · rfl
  · rw [h.streams r d Δ ω { x with dealNamed := x.dealNamed ++ [nm] } hx]
    exact (h.fair Δ _).sent_eq (hd1 ▸ (hΦ _).deals _ _ m n c hW e) _ j j'

/-- **At most one `Δ` makes a list the true opening.** -/
theorem one {ps : List Fq[X]} {Δ' : Ext Fq} (hall : ∀ b, b ∉ p.Ch → ∃ (β : Type) (y : Proc p κ)
      (Φ : (ℕ → ℕ → Fq) → Plan κ Fq β), y.party = .inl b ∧ y.run = r ∧ Cert σ W (helperPt b) Φ ∧ ∀ Δ₁ ∈ ({Δ, Δ'} : Set (Ext Fq)),
      ∃ v k, (Φ (heldTape (ω + moveOf κ σ D r d Δ₁) y d (W ++ [.echoed]))).run (W ++ [.echoed]) = .list v k ∧
        ∀ i < v.length, (ps.getD i 0).eval (helperPt b) = (v.getD i (0, 0)).1) : Δ = Δ' := by
  have hκ := h.geo.1
  have e (i : ℕ) (hi : i < σ.m) : lifted p κ Δ i = lifted p κ Δ' i := by
    have deg (Δ₁ : Ext Fq) : (lifted p κ Δ₁ i).natDegree < #p.honest := by
      have := (h.fair Δ₁ σ.k₀).deg (σ.i + i)
      rw [h.ok.own _ i hi] at this
      exact this.trans_lt h.few
    refine (honestPoly_eval_self h.setup (deg Δ)).symm.trans (honestPoly_eq h.setup (deg Δ') fun b hb => ?_)
    obtain ⟨β, y, Φ, hy, hr, hΦ, hv⟩ := hall b hb
    have val (Δ₁) (h₁ : Δ₁ ∈ ({Δ, Δ'} : Set (Ext Fq))) : (ps.getD i 0).eval (helperPt b) =
        heldTape ω y d (W ++ [.echoed]) σ.k₀ (σ.i + i) + (lifted p κ Δ₁ i).eval (helperPt b) := by
      obtain ⟨v, k, e1, e2⟩ := hv Δ₁ h₁
      obtain ⟨d', k', e3⟩ := hΦ.opens (heldTape (ω + moveOf κ σ D r d Δ₁) y d (W ++ [.echoed]))
      obtain ⟨rfl, -⟩ := Plan.list.inj (e1.symm.trans e3)
      rw [e2 i (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
        h.heldTape_eq r d Δ₁ ω hy hr, Pi.add_apply, Pi.add_apply, cut,
        if_pos (h.ok.took.trans_le (takesIn_mono (List.prefix_append _ _))), h.ok.own _ i hi]
    exact add_left_cancel ((val Δ' (by simp)).symm.trans (val Δ (by simp)))
  funext t
  have ht : t.val / κ < σ.m := Nat.div_lt_of_lt_mul (by have := h.ok.many; have := t.2; rw [mul_comm]; omega)
  have := congrArg (Polynomial.eval (lanePt (⟨t.val % κ, Nat.mod_lt _ hκ⟩ : Fin κ))) (e _ ht)
  simpa only [lifted, Deal.lift_eval_lane (Deal.hM h.geo) (Deal.hκ h.geo), Nat.div_add_mod', coordAt, dif_pos t.2] using this
end Ready

section Procs
variable {E : Rho → Mat} {sl : Key.Slots L} {ω' ω : Table p L}
theorem held_congr {x : Proc p κ} {d : Dealing p} (h : x.stream ω' d = x.stream ω d) : x.held ω' d = x.held ω d := by
  funext V k
  unfold Proc.held Proc.streams
  rw [h]
theorem forms_congr (hk : ω'.2 = ω.2) {x : Proc p 1} (h : x.stream ω' (.inr ()) 0 = x.stream ω (.inr ()) 0) :
    x.forms sl ω' = x.forms sl ω := by
  have e : dealtValues sl ω' = dealtValues sl ω := by
    funext r a
    unfold dealtValues Table.blind Table.key
    rw [hk]
  funext V
  unfold Proc.forms
  rw [h, e]
theorem signAt_eq {x : Proc p p.κ} {j : Fin p.M} {ns : Fin p.M → Nonce p} (hj : x.party = .inl j) (hn : x.nonces = some ns)
    (ω : Table p L) (V : List (Input p.κ)) : x.signAt E ω V =
      (signOf p.toGeometry (pubAt j) x.task.val (E x.pk.1) (heldTape ω x (.inl (x.task, ns)) V)).run V := by
  unfold Proc.signAt Proc.signPlan
  rw [hj, hn]
  rfl
theorem keyAt_eq {x : Proc p 1} {j : Fin p.M} (hj : x.party = .inl j) (ω : Table p L) (V : List (Input 1)) :
    x.keyAt E sl ω V =
      (keyOfTapes sl p.N p.M p.h E (pubAt j) (x.forms sl ω V) p.levels (heldTape ω x (.inr ()) V)).run V := by
  unfold Proc.keyAt Proc.keyPlan
  rw [hj]
  rfl
theorem sign_other {x : Proc p p.κ} {j : Fin p.M} {ns : Fin p.M → Nonce p} (hj : x.party = .inl j) (hn : x.nonces = some ns)
    (h : ∀ y : Proc p p.κ, y.run = x.run → y.stream ω' (.inl (x.task, ns)) = y.stream ω (.inl (x.task, ns))) :
    Twin (x.signAt E ω' x.view) (x.signAt E ω x.view) ∧
    (fun k => (x.held ω' (.inl (x.task, ns)) x.view k).2) = (fun k => (x.held ω (.inl (x.task, ns)) x.view k).2) ∧
    ∀ r m k, x.signAt E ω x.view = .deal r m k → ∀ nm j', Deal.sent p.toGeometry ⟨r, m⟩
      (Proc.streams ω' { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) x.dealNamed.length) j j' =
      Deal.sent p.toGeometry ⟨r, m⟩
        (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) x.dealNamed.length) j j' := by
  refine ⟨?_, by rw [held_congr (h x rfl)], fun r m k _ nm j' => ?_⟩
  · rw [signAt_eq hj hn, signAt_eq hj hn]
    unfold heldTape
    rw [held_congr (h x rfl)]
    exact Twin.refl _
  · unfold Proc.streams
    rw [h { x with dealNamed := x.dealNamed ++ [nm] } rfl]
theorem key_other (hk : ω'.2 = ω.2) {x : Proc p 1} {j : Fin p.M} (hj : x.party = .inl j)
    (h : ∀ y : Proc p 1, y.run = x.run → y.stream ω' (.inr ()) = y.stream ω (.inr ())) :
    (∀ V, V <+: x.view → Twin (x.keyAt E sl ω' V) (x.keyAt E sl ω V)) ∧
    (fun k => (x.held ω' (.inr ()) x.view k).2) = (fun k => (x.held ω (.inr ()) x.view k).2) ∧
    ∀ r m k, x.keyAt E sl ω x.view = .deal r m k → ∀ nm j', Deal.sent (Key.geo p.M p.h) ⟨r, m⟩
      (Proc.streams ω' { x with dealNamed := x.dealNamed ++ [nm] } (.inr ()) x.dealNamed.length) j j' =
      Deal.sent (Key.geo p.M p.h) ⟨r, m⟩
        (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inr ()) x.dealNamed.length) j j' := by
  refine ⟨fun V _ => ?_, by rw [held_congr (h x rfl)], fun r m k _ nm j' => ?_⟩
  · rw [keyAt_eq hj, keyAt_eq hj]
    unfold heldTape
    rw [held_congr (h x rfl), forms_congr hk (congrFun (h x rfl) 0)]
    exact Twin.refl _
  · unfold Proc.streams
    rw [h { x with dealNamed := x.dealNamed ++ [nm] } rfl]
theorem accepted_view {H : Bytes → Out} {s : State p L} (hs : Reached H E sl ω s) (i r rc) (h : (i, r, rc) ∈ s.accepted) (a x)
    (hx : s.keyProc (.inl a) r = some x) : rc.view <+: x.view := by
  have hb := Engine.Reached.basic hs
  have ha : a ∉ p.Ch := by
    have := ((Engine.Reached.core hs).keyProc hx).honest
    rwa [(keyProc_mem hx).2.1] at this
  obtain ⟨y, hy, hv, -⟩ := (hb.said a _ (hb.accepted i r rc h a ha)).2
  rwa [Option.some.inj (hx.symm.trans hy)]
theorem exists_dealers (hp : p.Ok) : ∃ D : Finset (Fin p.M), #D = p.M - p.h ∧ ∀ i ∈ D, i ∉ p.Ch := by
  obtain ⟨D, h1, h2⟩ := exists_subset_card_eq (s := univ \ p.Ch) (n := p.M - p.h)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; have := hp.2.2.2.2.1; omega)
  exact ⟨D, h2, fun i hi => (mem_sdiff.1 (h1 hi)).2⟩
end Procs

section Hidden
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L}
theorem moveOf_keys (κ : ℕ) (σ : Shift) (D : Finset (Fin p.M)) (r : Run p) (d : Dealing p) (Δ : Ext Fq) (ω : Table p L) :
    (ω + moveOf κ σ D r d Δ).2 = ω.2 := add_zero ω.2

theorem sign_hidden (hp : p.Ok) (rid : Rid p) (W : List (Input p.κ)) : ∃ θ : Ext Fq → Table p L ≃ Table p L,
    (∀ Δ ω s mv, Reached H E sl ω s → Reached H E sl (θ Δ ω) s → s.Before rid W →
      answer (Q := Empty) (R := fun _ => Unit) H E sl (θ Δ ω) mv s = answer H E sl ω mv s) ∧
    ∀ ω s ps, (∀ Δ, Reached H E sl (θ Δ ω) s) → (∀ b, b ∉ p.Ch → (b, Said.echo rid W) ∈ s.said) →
      {Δ | ∀ b y, b ∉ p.Ch → s.member rid b = some y → OpensCoin b (y.signAt E (θ Δ ω)) W ps}.Subsingleton := by
  by_cases hc : ∃ ps pub A τ t k, (signOf p.toGeometry pub rid.task.val A τ).run (W ++ [.echoed, .listed ps]) = .coin t k
  swap
  · refine ⟨fun _ => .refl _, fun _ _ _ _ _ _ _ => rfl, fun ω s ps hr hs Δ hΔ => (hc ?_).elim⟩
    obtain ⟨b, hb⟩ := Setup.Ok.exists_honest hp
    obtain ⟨y, hy, -⟩ := ((Engine.Reached.basic (hr Δ)).said b _ (hs b hb)).2
    obtain ⟨-, h1, h2, -, h4⟩ := member_iff.1 hy
    obtain ⟨⟨t, k, e⟩, -⟩ := hΔ b y hb hy
    rw [signAt_eq h1 h2] at e
    rw [← h4]
    exact ⟨ps, _, _, _, t, k, e⟩
  obtain ⟨ps₀, pub₀, A₀, τ₀, hc⟩ := hc
  obtain ⟨σ, hσ, cert⟩ := sign_cert p.toGeometry hp.1.1 _ hc
  obtain ⟨D, hD, hD'⟩ := exists_dealers hp
  have h : Ready p σ W D := ⟨hp, hp.1, hp.D₀_lt_honest, hσ, hD, hD'⟩
  refine ⟨fun Δ => Equiv.addRight (moveOf p.κ σ D rid.run (.inl (rid.task, rid.nonces)) Δ), fun Δ ω s mv hs _ hB => ?_,
    fun ω s ps hr hs Δ hΔ Δ' hΔ' => h.one rid.run (.inl (rid.task, rid.nonces)) Δ ω (ps := ps) fun b hb => ?_⟩
  · have hcore := Engine.Reached.core hs
    refine Reads.answer_congr ⟨moveOf_keys _ _ _ _ _ _ _, fun x => h.stream_zero _ _ Δ ω x _, fun n x j ns hx hj hn => ?_,
      fun x _ j hj => key_other (moveOf_keys _ _ _ _ _ _ _) hj fun y _ => h.stream_other _ _ Δ ω y (by simp),
      accepted_view hs⟩ mv
    by_cases hm : x.run = rid.run ∧ (.inl (x.task, ns) : Dealing p) = .inl (rid.task, rid.nonces)
    swap
    · exact sign_other hj hn fun y hy => h.stream_other _ _ Δ ω y (hy ▸ hm)
    obtain ⟨r, t, ns'⟩ := rid
    obtain ⟨rfl, e⟩ := hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj e)
    obtain ⟨j', h1, h2, -, h4, -⟩ := (hcore.batch n x hx).own
    obtain rfl : j' = j := Sum.inl.inj (h1.symm.trans hj)
    have hmem : s.member ⟨x.run, x.task, ns⟩ j' = some x := member_iff.2 ⟨by rw [h4 ns hn]; exact hx, hj, hn, rfl, rfl⟩
    obtain ⟨m1, m2, m3⟩ := h.member x.run (.inl (x.task, ns)) Δ ω hj rfl (hB j' x h2 hmem) (hcore.batch n x hx).counted
      (Φ := fun _ => signOf p.toGeometry (pubAt j') x.task.val (E x.pk.1)) (fun _ => cert _ _ _) fun V hV => by
        obtain ⟨r, m, k, e1, e2⟩ := (reached_dealt hs).1 n x hx V hV
        obtain ⟨k₀, e₀, -⟩ := Plan.map_eq_deal e1
        exact ⟨r, m, k₀, (signAt_eq hj hn ω V).symm.trans e₀, e2⟩
    rw [signAt_eq hj hn, signAt_eq hj hn]
    exact ⟨m1 _ List.prefix_rfl, m2, m3⟩
  · obtain ⟨y, hy, -⟩ := ((Engine.Reached.basic (hr Δ)).said b _ (hs b hb)).2
    obtain ⟨-, h1, h2, h3, h4⟩ := member_iff.1 hy
    obtain ⟨r, t, ns⟩ := rid
    dsimp only at h2 h3 h4
    subst h3 h4
    refine ⟨_, y, _, h1, rfl, cert (pubAt b) (E y.pk.1) _, fun Δ₁ h₁ => ?_⟩
    rw [← signAt_eq h1 h2]
    rcases h₁ with rfl | rfl
    exacts [(hΔ b y hb hy).2, (hΔ' b y hb hy).2]

theorem key_hidden (hp : p.Ok) (r : Run p) (W : List (Input 1)) : ∃ θ : Ext Fq → Table p L ≃ Table p L,
    (∀ Δ ω s mv, Reached H E sl ω s → Reached H E sl (θ Δ ω) s → s.KeyBefore r W →
      answer (Q := Empty) (R := fun _ => Unit) H E sl (θ Δ ω) mv s = answer H E sl ω mv s) ∧
    ∀ ω s ps, (∀ Δ, Reached H E sl (θ Δ ω) s) → (∀ b, b ∉ p.Ch → (b, Said.keyEcho r W) ∈ s.said) →
      {Δ | ∀ b y, b ∉ p.Ch → s.keyProc (.inl b) r = some y → OpensCoin b (y.keyAt E sl (θ Δ ω)) W ps}.Subsingleton := by
  by_cases hc : ∃ ps pub F τ t k,
    (keyOfTapes (S := Fq) sl p.N p.M p.h E pub F p.levels τ).run (W ++ [.echoed, .listed ps]) = .coin t k
  swap
  · refine ⟨fun _ => .refl _, fun _ _ _ _ _ _ _ => rfl, fun ω s ps hr hs Δ hΔ => (hc ?_).elim⟩
    obtain ⟨b, hb⟩ := Setup.Ok.exists_honest hp
    obtain ⟨y, hy, -⟩ := ((Engine.Reached.basic (hr Δ)).said b _ (hs b hb)).2
    obtain ⟨⟨t, k, e⟩, -⟩ := hΔ b y hb hy
    rw [keyAt_eq (keyProc_mem hy).2.1] at e
    exact ⟨ps, _, _, _, t, k, e⟩
  obtain ⟨ps₀, pub₀, F₀, τ₀, hc⟩ := hc
  obtain ⟨σ, hσ, cert⟩ := key_cert sl p.N p.M p.h p.levels E hc
  obtain ⟨D, hD, hD'⟩ := exists_dealers hp
  have hg : (geoOf p 1).Ok := by
    obtain ⟨⟨h1, -, h3, h4⟩, -⟩ := hp
    simp only [Geometry.D₀] at h3
    exact ⟨le_rfl, by simp, by simp only [Geometry.D₀]; omega, h4⟩
  have h : Ready p σ W D := ⟨hp, hg, hp.h_lt_honest, hσ, hD, hD'⟩
  refine ⟨fun Δ => Equiv.addRight (moveOf 1 σ D r (.inr ()) Δ), fun Δ ω s mv hs _ hB => ?_,
    fun ω s ps hr hs Δ hΔ Δ' hΔ' => h.one r (.inr ()) Δ ω (ps := ps) fun b hb => ?_⟩
  · have hcore := Engine.Reached.core hs
    refine Reads.answer_congr ⟨moveOf_keys _ _ _ _ _ _ _, fun x => h.stream_zero _ _ Δ ω x _,
      fun n x j ns _ hj hn => sign_other hj hn fun y _ => h.stream_other _ _ Δ ω y (by simp), fun x hx j hj => ?_,
      accepted_view hs⟩ mv
    by_cases hm : x.run = r
    swap
    · exact key_other (moveOf_keys _ _ _ _ _ _ _) hj fun y hy => h.stream_other _ _ Δ ω y fun e => hm (hy ▸ e.1)
    subst hm
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    have hk := hcore.key x hx
    have hj' : j ∉ p.Ch := by have := hk.honest; rwa [hj] at this
    have hf := forms_congr (sl := sl) (moveOf_keys 1 σ D x.run (.inr ()) Δ ω) (h.stream_zero x.run (.inr ()) Δ ω x (.inr ()))
    obtain ⟨m1, m2, m3⟩ := h.member x.run (.inr ()) Δ ω hj rfl (hB j x hj' (hj ▸ find_of_uniq hcore.uniq hn)) hk.counted
      (Φ := fun V => keyOfTapes sl p.N p.M p.h E (pubAt j) (x.forms sl ω V) p.levels) (fun _ => cert _ _ _) fun V hV => by
        obtain ⟨r, m, k, e1, e2⟩ := (reached_dealt hs).2 n x hn V hV
        exact ⟨r, m, k, (keyAt_eq hj ω V).symm.trans e1, e2⟩
    simp only [keyAt_eq hj, Equiv.coe_addRight, hf]
    exact ⟨m1, m2, m3⟩
  · obtain ⟨y, hy, -⟩ := ((Engine.Reached.basic (hr Δ)).said b _ (hs b hb)).2
    obtain ⟨-, h1, h2⟩ := keyProc_mem hy
    refine ⟨_, y, _, h1, h2, cert (pubAt b) (y.forms sl ω (W ++ [.echoed])) _, fun Δ₁ h₁ => ?_⟩
    rw [← forms_congr (moveOf_keys 1 σ D r (.inr ()) Δ₁ ω) (h.stream_zero r (.inr ()) Δ₁ ω y (.inr ())), ← keyAt_eq h1]
    rcases h₁ with rfl | rfl
    exacts [(hΔ b y hb hy).2, (hΔ' b y hb hy).2]
end Hidden

/-- **A coin is hidden before it opens.** -/
theorem coinHidden : CoinHidden := fun _ _ _ _ _ hp => ⟨sign_hidden hp, key_hidden hp⟩
end GyreHelped.Engine.Luck.Hide

namespace GyreHelped.Engine.Luck
/-- **Early calls.** The adversary's calls of the coin hash before a coin is armed hit an armed input with chance at most
`Q_c/q^16`. -/
theorem earlyBound : EarlyBound := earlyBound_of Hide.coinHidden
end GyreHelped.Engine.Luck
