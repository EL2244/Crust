import Potluck.Quantum.SignWorld
import Potluck.Quantum.SignReprogWeight
/-! Programming the last challenge of ordinary signatures (`lem:q-reprog`, `lem:q-sign`). -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single (sigOf)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat}

/-- The inputs of `H₂³` that begin with `b`. -/
def starts (b : C.Ch2) (q : Query) : Bool := q.tag = .H23 && (toBits b).isPrefixOf q.inp

theorem starts_tag {b : C.Ch2} {q} (h : starts b q = true) : q.tag = .H23 := by
  simp only [starts, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem starts_inj (q) (a b : C.Ch2) (h : starts a q = true) (h' : starts b q = true) : a = b := by
  simp only [starts, Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h h'
  obtain ⟨r, h⟩ := h.2; obtain ⟨r', h'⟩ := h'.2
  exact (toBits_append_inj (h.trans h'.symm)).1

theorem starts_pt (b : C.Ch2) (a mu c) : starts b (pt b a mu c) = true := by
  simp only [starts, pt, decide_true, Bool.true_and, List.isPrefixOf_iff_prefix, Ctx.z3', List.append_assoc]
  exact List.prefix_append ..

/-- Only the blocks in `bl` are overwritten. -/
def Only (bl : List C.Ch2) (s : Live C) : Prop := ∀ q, (∀ b ∈ bl, starts b q = false) → s.prog.lookup q = none

theorem Only.off {bl} {s : Live C} (h : Only bl s) (H : Fn C.P.M) {q : Query} (e : q.tag ≠ .H23) : seen s H q = H q := by
  simp only [seen, ovr]; rw [h q fun b _ => Bool.eq_false_iff.2 fun x => e (starts_tag x)]; rfl

theorem Only.write {bl bl'} {s s' : Live C} (h : Only bl s) {b a mu l} (e : s'.prog = tbl b a mu 0 l ++ s.prog) (hb : b ∈ bl')
    (sub : ∀ x ∈ bl, x ∈ bl') : Only bl' s' := fun q hq => by
  rw [e, List.lookup_append, h q fun x hx => hq x (sub x hx), tbl_lookup _ _ _ fun c e => by
    have := hq b hb; rw [← e, starts_pt] at this; cases this]; rfl

theorem fresh_off (k : C.Key) (pk) {H G : Fn C.P.M} (h : ∀ q : Query, q.tag ≠ .H23 → H q = G q) (f) :
    (C.freshPresig k pk).ev H f = (C.freshPresig k pk).ev G f :=
  ev_agree (V := hasTag .H23) ((Count.fresh_count .H23 k pk).mono (by simp [Count.costPre, tg])) (fun q e => h q (by simpa using e)) f

def signed (s : Live C) (msg : Bits) (r : Option (Signature C.P) × Cache C.P.M) : Live C :=
  { s with signed := (msg, r.1) :: s.signed, prog := r.2 ++ s.prog }

variable (strong : Bool) (k : C.Key) (pk : PK C.P) (ps : List C.Presig)

noncomputable def value (w : Bool) (B : Run C d) (s : Live C) (H : Fn C.P.M) (ψ : QState d) : Rat :=
  (worldOn strong pk (lazySigner k pk w) (ps.map (session C true)) B s).run H ψ b2r

variable {w : Bool} {s : Live C} {H : Fn C.P.M} {ψ : QState d}

theorem value_qf (w) (B : Run C d) (s H) : QF (value strong k pk ps w B s H) := run_QF _ _ b2r_range

theorem value_query (q f) : value strong k pk ps w (.query q f) s H ψ =
    (serve pk (lazySigner k pk w) (ps.map (session C true)) q s).ev H fun r => value strong k pk ps w (f r.1) r.2 H ψ := by
  simp only [value, worldOn, run_bind, runK_sim_query]

theorem ev_sign' (w msg ρ) (s : Live C) (H : Fn C.P.M) (F) : (serve pk (lazySigner k pk w) (ps.map (session C true)) (.sign msg ρ) s).ev H F =
    (C.freshPresig k pk).ev (seen s H) fun p => ((session C w p).fin (muOf pk (seen s H) msg)).ev (seen s H) fun r =>
      F (r.1, signed s msg r) := by
  simp only [serve, ev_bind, ev_pure]
  rw [ev_lift (ev_askOver _ H)]
  simp only [lazySigner, ev_bind, ev_digest]; rfl

theorem ev_fin' (w j msg) (s : Live C) (H H0 : Fn C.P.M) (F) : (serve pk (lazySigner k pk w) (ps.map (session C true)) (.fin j msg) s).ev H F =
    (if j < s.count ∧ j ∉ s.used then ps[j]? else none).elim (F (none, s)) fun p => (C.sampleUntil (2 ^ 32)).ev H0 fun l =>
      F (some (p.a, sigOf C (tokenOf C p l) (muOf pk H msg)),
        Setup.after s j msg (sigOf C (tokenOf C p l) (muOf pk H msg), tbl p.pub.ch2 p.a (muOf pk H msg) 0 l)) := by
  simp only [serve, oracles, List.getElem?_map]
  by_cases h : j < s.count ∧ j ∉ s.used
  · simp only [ite_eq_left h]
    cases ps[j]? with
    | none => rfl
    | some p => simp only [Option.map_some, Option.elim, ev_bind, ev_digest, ev_pure, Setup.ev_session_true p _ H H0]; rfl
  · simp only [ite_eq_right h]; rfl

/-- The game depends on the oracle only as it is seen. -/
theorem value_seen (B : Run C d) {s t : Live C} {H G : Fn C.P.M} {bl bl'} (hs : Only bl s) (ht : Only bl' t)
    (hb : ∀ p ∈ ps, p.pub.ch2 ∈ bl ∧ p.pub.ch2 ∈ bl') (e : { s with prog := [] } = { t with prog := [] }) (v : seen s H = seen t G) :
    value strong k pk ps w B s H ψ = value strong k pk ps w B t G ψ := by
  simp only [value, worldOn, run_bind]
  refine runK_sim_congr (fun s t : Live C => (∃ bl bl', Only bl s ∧ Only bl' t ∧ ∀ p ∈ ps, p.pub.ch2 ∈ bl ∧ p.pub.ch2 ∈ bl') ∧
    ({ s with prog := [] } : Live C) = { t with prog := [] } ∧ seen s H = seen t G) (fun _ _ r => r.2.2) ?_ ?_ B ⟨⟨_, _, hs, ht, hb⟩, e, v⟩ ψ
  · rintro q ⟨c, u, sg, pr⟩ ⟨c', u', sg', pr'⟩ ⟨⟨bl, bl', hs, ht, hb⟩, e, v⟩ F F' hF
    obtain ⟨rfl, rfl, rfl, -⟩ := Live.mk.inj e
    have app : ∀ x : Cache C.P.M, ovr ((x ++ pr).lookup ·) H = ovr ((x ++ pr').lookup ·) G := fun x => funext fun q => by
      have := congrFun v q
      simp only [seen, ovr, List.lookup_append] at this ⊢
      cases x.lookup q <;> simp [this]
    cases q with
    | ro x => simp only [serve, oracles, ev_bind, ev_askOver, ev_pure]; rw [show ovr _ H x = ovr _ G x from congrFun v x]
              exact hF _ _ _ ⟨⟨_, _, hs, ht, hb⟩, rfl, v⟩
    | pre => exact hF _ _ _ ⟨⟨_, _, hs, ht, hb⟩, rfl, v⟩
    | fin j msg =>
      rw [ev_fin' (H0 := H), ev_fin' (H0 := H), show muOf pk G msg = muOf pk H msg by
        simp only [muOf]; rw [← hs.off H (by simp), ← ht.off G (by simp), v]]
      dsimp only
      cases h : (if j < c ∧ j ∉ u then ps[j]? else none) with
      | none => exact hF _ _ _ ⟨⟨_, _, hs, ht, hb⟩, rfl, v⟩
      | some p =>
        have m := hb p (List.mem_of_getElem? (Option.ite_none_right_eq_some.1 h).2)
        simp only [Option.elim]
        refine congrArg _ (funext fun l => ?_)
        exact hF _ _ _ ⟨⟨_, _, hs.write rfl m.1 fun _ => id, ht.write rfl m.2 fun _ => id, hb⟩, rfl, app _⟩
    | sign msg ρ =>
      rw [ev_sign', ev_sign', v]
      refine congrArg _ (funext fun p => ?_)
      cases w
      · simp only [Setup.ev_session_false]
        exact congrArg _ (funext fun σ => hF _ _ _ ⟨⟨_, _, hs, ht, hb⟩, rfl, v⟩)
      · simp only [Setup.ev_session_true p _ _ H]
        exact congrArg _ (funext fun l => hF _ _ _ ⟨⟨p.pub.ch2 :: bl, p.pub.ch2 :: bl', hs.write rfl (.head _) fun _ => .tail _,
          ht.write rfl (.head _) fun _ => .tail _, fun x hx => ⟨.tail _ (hb x hx).1, .tail _ (hb x hx).2⟩⟩, rfl, app _⟩)
  · rintro a s t χ ⟨-, e, v⟩
    simp only [run_ofProg, wins, ev_bind, ev_pure]
    rw [ev_lift (ev_askOver _ H), ev_lift (ev_askOver _ G), show s.signed = t.signed from (Live.mk.inj e).2.2.1]
    exact congrArg (fun o => Prog.ev o _ _ * _) v

/-! ### The potential -/

section
variable (LT : List Query) (H0 : Fn C.P.M) (γ c : Rat)

/-- The probability that a new presignature falls into one of the blocks, by the union bound. -/
noncomputable def into (bl : List C.Ch2) : Rat := lsum bl fun b => (C.freshPresig k pk).ev H0 fun p => ind (p.pub.ch2 = b)

noncomputable def pot (R : Nat) (U : Rat) (ψ0 ψ1 φ : PState C.P.M d) : Rat :=
  66 * (gap LT H0 ψ0 φ + gap LT H0 ψ1 φ) + 66 * R * γ * (nrm LT H0 ψ0 + nrm LT H0 ψ1) + R * (U + R * c) * nrm LT H0 ψ0

theorem into_nonneg (bl) : 0 ≤ into k pk H0 bl := lsum_nonneg fun _ _ => ev_nonneg _ _ fun _ => ind_nonneg _

variable {γ c}

theorem pot_mono (hγ : 0 ≤ γ) (hc : 0 ≤ c) (R : Nat) {U} (hU : 0 ≤ U) {ψ0 ψ1 φ χ0 χ1 φ' : PState C.P.M d}
    (h0 : gap LT H0 ψ0 φ ≤ gap LT H0 χ0 φ') (h1 : gap LT H0 ψ1 φ ≤ gap LT H0 χ1 φ') (n0 : nrm LT H0 ψ0 ≤ nrm LT H0 χ0)
    (n1 : nrm LT H0 ψ1 ≤ nrm LT H0 χ1) : pot LT H0 γ c R U ψ0 ψ1 φ ≤ pot LT H0 γ c R U χ0 χ1 φ' := by
  have r : (0 : Rat) ≤ R := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left n0 (Rat.mul_nonneg r hγ)
  have := Rat.mul_le_mul_of_nonneg_left n1 (Rat.mul_nonneg r hγ)
  have := Rat.mul_le_mul_of_nonneg_left n0 (Rat.mul_nonneg r (Rat.add_nonneg hU (Rat.mul_nonneg r hc)))
  unfold pot; grind

theorem step_arith {R γ c U g0 g1 n0 n1 w0 w1 u v1 a : Rat} (r : 0 ≤ R) (hc : 0 ≤ c) (z : 0 ≤ n0) (h0 : w0 ≤ γ * n0) (h1 : w1 ≤ γ * n1)
    (hu : u ≤ U) (h : a ≤ 33 / 32 * v1 + (66 * (g0 + w0 + (g1 + w1)) + 66 * R * γ * (n0 + n1) + R * (c + U + R * c) * n0) + u * n0) :
    a ≤ 33 / 32 * v1 + (66 * (g0 + g1) + 66 * (R + 1) * γ * (n0 + n1) + (R + 1) * (U + (R + 1) * c) * n0) := by
  have := Rat.mul_le_mul_of_nonneg_right hu z
  have := Rat.mul_nonneg hc z
  have := Rat.mul_nonneg r (Rat.mul_nonneg hc z)
  grind

theorem end_arith (x y u : Rat) : x * x ≤ 33 / 32 * (y * y) + 66 * ((x - u) * (x - u) + (y - u) * (y - u)) := by
  have := sq_pos (32 * x - 33 * y); have := sq_pos (x + y - 2 * u); grind

theorem end_arith' {g x y a b : Rat} (g0 : 0 ≤ g) (g1 : g ≤ 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : x ≤ 33 / 32 * y + 66 * (a + b)) :
    g * x ≤ 33 / 32 * (g * y) + 66 * (a + b) := by
  have := Rat.mul_le_mul_of_nonneg_left h g0
  have := Rat.mul_le_mul_of_nonneg_right g1 (Rat.add_nonneg a0 b0)
  grind

variable {LT} (hn : LT.Nodup) (hT : ∀ x ∈ LT, x.tag = .H23) (hL : ∀ (b : C.Ch2) a mu i, pt b a mu i ∈ LT)
include hL

/-- One signature whose block is new. -/
theorem visit {bl} {s : Live C} (hs : Only bl s) (hb : ∀ p ∈ ps, p.pub.ch2 ∈ bl) (msg) {p : C.Presig} (hp : p.pub.ch2 ∉ bl) (mu)
    (f : Option (Signature C.P) → Run C d) (R : Nat) (U : Rat) (ψ0 ψ1 φ : PState C.P.M d)
    (ih : ∀ σ t ov, Only (p.pub.ch2 :: bl) t → Es LT (fun H => value strong k pk ps false (f σ) t H (ψ0 (ovr ov H))) H0 ≤
      33 / 32 * Es LT (fun H => value strong k pk ps true (f σ) t H (ψ1 H)) H0 +
        pot LT H0 γ c R U (fun H => ψ0 (ovr ov H)) ψ1 (PiS (LT.filter (starts p.pub.ch2)) φ)) :
    Es LT (fun H => ((session C false p).fin mu).ev (seen s H) fun r => value strong k pk ps false (f r.1) (signed s msg r) H (ψ0 H)) H0 ≤
      33 / 32 * Es LT (fun H => ((session C true p).fin mu).ev (seen s H) fun r =>
        value strong k pk ps true (f r.1) (signed s msg r) H (ψ1 H)) H0 +
      pot LT H0 γ c R U ψ0 ψ1 (PiS (LT.filter (starts p.pub.ch2)) φ) := by
  have free : ∀ q, starts p.pub.ch2 q = true → s.prog.lookup q = none := fun q h =>
    hs q fun b m => Bool.eq_false_iff.2 fun e => hp (starts_inj q _ _ e h ▸ m)
  have e : ∀ H g, (C.finish p mu).ev (seen s H) g = (C.finish p mu).ev H g := fun H g =>
    ev_agree (V := fun q => !starts p.pub.ch2 q) (finish_avoids p mu fun c => by simp [starts_pt])
      (fun q hq => by simp only [seen, ovr]; rw [free q (by simpa using hq)]; rfl) g
  have back : ∀ g : Fn C.P.M → Rat, Es LT g H0 = (C.sampleUntil (2 ^ 32)).ev H0 fun l =>
      Es LT (fun H => g (ovr ((tbl p.pub.ch2 p.a mu 0 l).lookup ·) H)) H0 := fun g => by
    rw [← finish_resample p mu (hL _ _ _) H0 fun _ => g]; simp only [ev_const]
  have out : ∀ l q, starts p.pub.ch2 q = false → (tbl p.pub.ch2 p.a mu 0 l).lookup q = none := fun l q hq =>
    tbl_lookup _ _ _ fun c e => by rw [← e, starts_pt] at hq; cases hq
  simp only [Setup.ev_session_false, e]
  rw [Es_congr fun H => Setup.ev_session_true p mu (seen s H) H0 _, Es_ev, finish_resample p mu (hL _ _ _)]
  unfold pot
  rw [gap, back fun H => dist2 (ψ0 H) _, nrm, back fun H => qnorm (ψ0 H)]
  generalize hS : C.sampleUntil (S := C.O) (2 ^ 32) = S
  rw [← ev_const H0 S (gap ..), ← ev_const H0 S (nrm ..)]
  simp only [← ev_add, ← ev_mul_left]
  refine ev_mono _ _ fun l => ?_
  have o := out l
  have w : Only (p.pub.ch2 :: bl) (signed s msg (sigOf C (tokenOf C p l) mu, tbl p.pub.ch2 p.a mu 0 l)) :=
    hs.write rfl (.head _) fun _ => .tail _
  have inL : ∀ q, q ∉ LT → (tbl p.pub.ch2 p.a mu 0 l).lookup q = none := fun q hq => tbl_lookup _ _ _ fun c e => hq (e ▸ hL ..)
  generalize tbl p.pub.ch2 p.a mu 0 l = t at o w inL ⊢
  generalize sigOf C (tokenOf C p l) mu = σ at w ⊢
  have i := ih σ _ (t.lookup ·) w
  have e2 : ∀ H, PiS (LT.filter (starts p.pub.ch2)) φ (ovr (t.lookup ·) H) = PiS (LT.filter (starts p.pub.ch2)) φ H := fun H => by
    funext i
    refine Es_inv _ fun q hq => ?_
    by_cases m : q ∈ LT
    · simp only [ovr, o q (Bool.eq_false_iff.2 fun b => hq (List.mem_filter.2 ⟨m, b⟩))]; rfl
    · simp only [ovr, inL q m]; rfl
  simp only [e2]
  refine Rat.le_trans (Std.le_of_eq (Es_congr fun H => ?_)) i
  refine value_seen strong k pk ps _ (bl := bl) hs w (fun x hx => ⟨hb x hx, .tail _ (hb x hx)⟩) rfl (funext fun q => ?_)
  simp only [seen, ovr, signed, List.lookup_append, List.nil_append]
  cases b : starts p.pub.ch2 q
  · simp [o q b]
  · simp [free q b]

include hn hT

theorem potential {q : Nat} {e : Rat} (he : 0 < e)
    (hc : c = (C.freshPresig k pk).ev H0 fun p => (C.freshPresig k pk).ev H0 fun p' => ind (p'.pub.ch2 = p.pub.ch2))
    (hγ : γ = (c / e + e * q) / 2) (B : Run C d) {n R t : Nat} (hB : B.AtMost (Ctx.PreQ.isRO .H23) (·.tag = .H23) n)
    (hR : B.AtMost Ctx.PreQ.isSign (fun _ => false) R) (ht : t + n ≤ q) {bl} {s : Live C} (hs : Only bl s) (hb : ∀ p ∈ ps, p.pub.ch2 ∈ bl)
    {ψ0 ψ1 : PState C.P.M d} (d0 : DegS LT t ψ0) (d1 : DegS LT t ψ1) (φ) :
    Es LT (fun H => value strong k pk ps false B s H (ψ0 H)) H0 ≤
      33 / 32 * Es LT (fun H => value strong k pk ps true B s H (ψ1 H)) H0 + pot LT H0 γ c R (into k pk H0 bl) ψ0 ψ1 φ := by
  have c0 : 0 ≤ c := hc ▸ ev_nonneg _ _ fun _ => ev_nonneg _ _ fun _ => ind_nonneg _
  have γ0 : 0 ≤ γ := by
    have := Rat.mul_nonneg c0 (Rat.le_of_lt (Rat.inv_pos.2 he))
    have := Rat.mul_nonneg (Rat.le_of_lt he) (Rat.natCast_nonneg (a := q))
    rw [hγ, Rat.div_def c]; clear hc hγ; grind
  have off : ∀ {H : Fn C.P.M}, Same LT H0 H → ∀ x : Query, x.tag ≠ .H23 → H x = H0 x := fun h x e => h x fun m => e (hT x m)
  have reads : ∀ (s : Live C) (x : Query), Free (fun q => q ∈ LT ∧ q ∉ if x.tag = .H23 then [x] else []) fun H => seen s H x :=
    fun s x H H' a => by
      simp only [seen, ovr]; rw [a x fun m => m.2 (by simp [hT x m.1])]
  induction B generalizing n R t bl s ψ0 ψ1 φ with
  | pure a =>
    have z := Rat.mul_nonneg (Rat.natCast_nonneg (a := R)) γ0
    have := Rat.mul_nonneg z (nrm_nonneg LT H0 ψ0)
    have := Rat.mul_nonneg z (nrm_nonneg LT H0 ψ1)
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := R)) (Rat.add_nonneg (into_nonneg k pk H0 bl)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := R)) c0))) (nrm_nonneg LT H0 ψ0)
    suffices Es LT (fun H => value strong k pk ps false (.pure a) s H (ψ0 H)) H0 ≤
      33 / 32 * Es LT (fun H => value strong k pk ps true (.pure a) s H (ψ1 H)) H0 + 66 * (gap LT H0 ψ0 φ + gap LT H0 ψ1 φ) by
      unfold pot; clear hc hγ; grind
    simp only [gap, ← Es_mul_left, ← Es_add]
    refine Es_mono fun H => ?_
    have h : qnorm (ψ0 H) ≤ 33 / 32 * qnorm (ψ1 H) + 66 * (dist2 (ψ0 H) (φ H) + dist2 (ψ1 H) (φ H)) := by
      simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add]
      refine lsum_mono fun i _ => ?_
      exact end_arith ..
    simp only [value, worldOn, QProg.simulate, QProg.pure_bind, run_ofProg]
    exact end_arith' (ev_nonneg _ _ fun b => (b2r_range b).1) (ev_le _ _ fun b => (b2r_range b).2) (qnorm_nonneg _) (qnorm_nonneg _) h
  | unif j f ih =>
    have e : ∀ w H ψ, value strong k pk ps w (.unif j f) s H ψ = avg fun i => value strong k pk ps w (f i) s H ψ := fun _ _ _ => rfl
    simp only [e, Es_avg]
    rw [← avg_mul_left, ← avg_const (α := Fin (j + 1)) (pot ..), ← avg_add]
    exact avg_mono fun i => ih i (hB i) (hR i) ht hs hb d0 d1 φ
  | gate U h f ih =>
    exact Rat.le_trans (ih hB hR ht hs hb (d0.gate U) (d1.gate U) fun H => applyGate U (φ H)) (Rat.add_le_add_left.2
      (pot_mono LT H0 γ0 c0 R (into_nonneg ..) (Es_mono fun _ => dist_gate h _ _) (Es_mono fun _ => dist_gate h _ _)
        (Es_mono fun _ => h _) (Es_mono fun _ => h _)))
  | measure b f ih =>
    have e : ∀ w H ψ, value strong k pk ps w (.measure b f) s H ψ =
      value strong k pk ps w (f true) s H (cut b true ψ) + value strong k pk ps w (f false) s H (cut b false ψ) := fun _ _ _ => rfl
    have i := fun r => ih r (hB r) (hR r) ht hs hb (d0.cut b r) (d1.cut b r) fun H => cut b r (φ H)
    have i1 := i true; have i0 := i false
    simp only [e, pot, gap, nrm, ← dist_cut b (ψ0 _), ← dist_cut b (ψ1 _), ← qnorm_cut b (ψ0 _), ← qnorm_cut b (ψ1 _), Es_add] at i1 i0 ⊢
    clear i e ih hc hγ off reads; grind
  | qquery x put hk f ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hB
    simp only [QProg.atMost_qquery, QProg.touches_false] at hR
    have dg : ∀ {ψ : PState C.P.M d}, DegS LT t ψ → DegS LT (t + if QProg.touches (·.tag = .H23) x then 1 else 0)
        fun H => answer (seen s H) x put (ψ H) := fun h => h.put put (fun w H => seen s H (x w)) _ (fun w => by
      split <;> rename_i e1
      · rw [ite_eq_left (show QProg.touches (·.tag = .H23) x = true from List.any_eq_true.2 ⟨w, List.mem_finRange w, by simpa using e1⟩)]; exact Nat.le_refl _
      · exact Nat.zero_le _) fun w => reads s (x w)
    refine Rat.le_trans (ih b hR.2 (by split at b <;> rename_i e1 <;> simp only [e1, ite_true, ite_false, Bool.false_eq_true]
                                       · have := a e1; omega
                                       · omega) hs hb (dg d0) (dg d1) fun H => answer (seen s H) x put (φ H)) ?_
    simp only [pot, gap, nrm, dist_answer hk, show ∀ G (u : QState d), qnorm (answer G x put u) = qnorm u from fun G u => qnorm_put hk G u]
    exact Rat.le_refl
  | query x f ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hB
    obtain ⟨a', b'⟩ := QProg.atMost_query.1 hR
    simp only [value_query]
    cases x with
    | pre => exact ih _ (b _) (b' _) ht (s := { s with count := s.count + 1 }) hs hb d0 d1 φ
    | ro x =>
      have e : ∀ w (ψ : PState C.P.M d) H, ((serve pk (lazySigner k pk w) (ps.map (session C true)) (.ro x) s).ev H fun r =>
          value strong k pk ps w (f r.1) r.2 H (ψ H)) =
          lsum Enum.elems fun y : C.Ans => value strong k pk ps w (f y) s H (onto (fun H => seen s H x) y ψ H) := fun w ψ H => by
        simp only [serve, oracles, ev_bind, ev_askOver, ev_pure]
        exact QF.split (K := fun y : C.Ans => value strong k pk ps w (f y) s H) (fun _ => value_qf ..) _ _
      simp only [e, pot, Es_lsum]
      rw [← gap_onto H0 (fun H => seen s H x) ψ0, ← gap_onto H0 (fun H => seen s H x) ψ1, ← nrm_onto H0 (fun H => seen s H x) ψ0,
        ← nrm_onto H0 (fun H => seen s H x) ψ1]
      simp only [← lsum_add, ← lsum_mul_left]
      refine lsum_mono fun y _ => ih y (b y) (b' y) ?_ hs hb (d0.onto (reads s x) y) (d1.onto (reads s x) y) _
      by_cases e1 : x.tag = .H23
      · have := a (by simp [Ctx.PreQ.isRO, e1]); simp [Ctx.PreQ.isRO, e1]; omega
      · simp [Ctx.PreQ.isRO, e1]; omega
    | fin j msg =>
      have e : ∀ w (ψ : PState C.P.M d), Es LT (fun H => (serve pk (lazySigner k pk w) (ps.map (session C true)) (.fin j msg) s).ev H
          fun r => value strong k pk ps w (f r.1) r.2 H (ψ H)) H0 = _ := fun w ψ => Es_congr_on fun H h => by
        rw [ev_fin' (H0 := H0), show muOf pk H msg = muOf pk H0 msg by simp only [muOf]; rw [off h _ (by simp)]]
      rw [e, e]
      cases h : (if j < s.count ∧ j ∉ s.used then ps[j]? else none) with
      | none => exact ih _ (b _) (b' _) ht hs hb d0 d1 φ
      | some p =>
        simp only [Option.elim, Es_ev]
        generalize C.sampleUntil (S := C.O) (2 ^ 32) = S
        rw [← ev_mul_left, ← ev_const H0 S (pot ..), ← ev_add]
        exact ev_mono _ _ fun l => ih _ (b _) (b' _) ht
          (hs.write rfl (hb p (List.mem_of_getElem? (Option.ite_none_right_eq_some.1 h).2)) fun _ => id) hb d0 d1 φ
    | sign msg ρ =>
      obtain ⟨R, rfl⟩ : ∃ j, R = j + 1 := ⟨R - 1, by have := a' rfl; omega⟩
      have e : ∀ w (ψ : PState C.P.M d), Es LT (fun H => (serve pk (lazySigner k pk w) (ps.map (session C true)) (.sign msg ρ) s).ev H
          fun r => value strong k pk ps w (f r.1) r.2 H (ψ H)) H0 = (C.freshPresig k pk).ev H0 fun p =>
            Es LT (fun H => ((session C w p).fin (muOf pk H0 msg)).ev (seen s H) fun r =>
              value strong k pk ps w (f r.1) (signed s msg r) H (ψ H)) H0 := fun w ψ => by
        rw [← Es_ev]
        refine Es_congr_on fun H h => ?_
        have o : ∀ x : Query, x.tag ≠ .H23 → seen s H x = H0 x := fun x e => (hs.off H e).trans (off h x e)
        rw [ev_sign', fresh_off k pk o, show muOf pk (seen s H) msg = muOf pk H0 msg by simp only [muOf]; rw [o _ (by simp)]]
      rw [e, e]
      have sub : ∀ b : C.Ch2, ∀ x ∈ LT.filter (starts b), x ∈ LT := fun _ _ h => (List.mem_filter.1 h).1
      have wt := fun {ψ : PState C.P.M d} (h : DegS LT t ψ) => weight_avg H0 hn starts starts_inj (h.mono (t' := q) (by omega)) H0
        (C.freshPresig k pk) (·.pub.ch2) he
      rw [← hc, ← hγ] at wt
      have hu : (C.freshPresig k pk).ev H0 (fun p => ind (p.pub.ch2 ∈ bl)) ≤ into k pk H0 bl := by
        rw [into, ← ev_lsum]
        exact ev_mono _ _ fun p => Rat.le_trans (ind_mono fun h => ⟨_, h, rfl⟩) (ind_exists_le bl (p.pub.ch2 = ·))
      rw [pot, Rat.natCast_add]
      refine step_arith Rat.natCast_nonneg c0 (nrm_nonneg ..) (wt d0) (wt d1) hu ?_
      have one : ∀ p : C.Presig, Es LT (fun H => ((session C false p).fin (muOf pk H0 msg)).ev (seen s H) fun r =>
          value strong k pk ps false (f r.1) (signed s msg r) H (ψ0 H)) H0 ≤
          33 / 32 * Es LT (fun H => ((session C true p).fin (muOf pk H0 msg)).ev (seen s H) fun r =>
            value strong k pk ps true (f r.1) (signed s msg r) H (ψ1 H)) H0 +
          (66 * (gap LT H0 ψ0 φ + gap LT H0 ψ0 (PiS (LT.filter (starts p.pub.ch2)) ψ0) +
            (gap LT H0 ψ1 φ + gap LT H0 ψ1 (PiS (LT.filter (starts p.pub.ch2)) ψ1))) + 66 * R * γ * (nrm LT H0 ψ0 + nrm LT H0 ψ1) +
            R * (into k pk H0 (p.pub.ch2 :: bl) + R * c) * nrm LT H0 ψ0) + ind (p.pub.ch2 ∈ bl) * nrm LT H0 ψ0 := fun p => by
        have g0 := gap_project H0 (sub p.pub.ch2) ψ0 φ
        have g1 := gap_project H0 (sub p.pub.ch2) ψ1 φ
        have ar : ∀ {a v x y z g0 g1 g0' g1' : Rat}, g0 ≤ g0' → g1 ≤ g1' → a ≤ v + (66 * (g0 + g1) + x + y) + z →
          a ≤ v + (66 * (g0' + g1') + x + y) + z := by intros; grind
        refine ar g0 g1 ?_
        by_cases m : p.pub.ch2 ∈ bl
        · rw [ind_true m, Rat.one_mul]
          refine Rat.le_trans (Es_mono fun H => ev_le _ _ fun r => (value_qf ..).le _) ?_
          have up : ∀ {n v x : Rat}, 0 ≤ v → 0 ≤ x → n ≤ 33 / 32 * v + x + n := by intros; grind
          refine up (Es_nonneg fun H => ev_nonneg _ _ fun r => (value_qf ..).nonneg _) (Rat.le_trans ?_
            (pot_mono LT H0 γ0 c0 R (into_nonneg ..) (ψ0 := fun _ _ => 0) (ψ1 := fun _ _ => 0) (φ := fun _ _ => 0) ?_ ?_ ?_ ?_))
          all_goals simp only [pot, gap, nrm, dist_self, qnorm_zero, Es_const, Rat.add_zero, Rat.mul_zero, Rat.le_refl]
          all_goals exact Es_nonneg fun _ => qnorm_nonneg _
        · rw [ind_false m, Rat.zero_mul, Rat.add_zero]
          exact visit strong k pk ps H0 hL hs hb msg m _ f R _ ψ0 ψ1 φ fun σ t ov o =>
            ih σ (b σ) (b' σ) ht o (fun x hx => .tail _ (hb x hx)) (deg_ovr d0 ov) d1 _
      refine Rat.le_trans (ev_mono _ _ one) (Std.le_of_eq ?_)
      simp only [ev_add, ev_mul_left, ev_mul_right, ev_const, into, lsum_cons, ← hc]
end

theorem draws_into (H : Fn C.P.M) (P : Prog C.O C.Presig) (n : Nat) (f : C.Ch2 → Rat) :
    draws H P n (fun l => lsum (l.map (·.pub.ch2)) f) = n * P.ev H fun p => f p.pub.ch2 := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    rw [← ev_vec_draws] at ih
    simp only [draws, ← ev_vec_draws, List.map_cons, lsum_cons, ev_add, ev_const, ih, Rat.natCast_add]; grind

variable {B : Run C d} {q qs qp : Nat}

noncomputable def clashAt (H : Fn C.P.M) : Rat :=
  (C.freshPresig k pk).ev H fun p => (C.freshPresig k pk).ev H fun p' => ind (p'.pub.ch2 = p.pub.ch2)

theorem start_arith {s p x y z n : Rat} (hs : 0 ≤ s) (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hn : n ≤ 1) :
    66 * (0 + 0) + 66 * s * ((x * z + y) / 2) * (n + n) + s * (p * x + s * x) * n ≤ 66 * s * y + (66 * s * z + s * (p + s)) * x := by
  have := Rat.mul_le_mul_of_nonneg_left hn (Rat.mul_nonneg hs (Rat.add_nonneg (Rat.mul_nonneg hx hz) hy))
  have := Rat.mul_le_mul_of_nonneg_left hn (Rat.mul_nonneg hs (Rat.mul_nonneg (Rat.add_nonneg hp hs) hx))
  grind

theorem fixed_hop (hB : Bnd B q qs qp) {e : Rat} (he : 0 < e) {LT : List Query} (hn : LT.Nodup) (T : ∀ x ∈ LT, x.tag = .H23)
    (hL : ∀ (b : C.Ch2) a mu i, pt b a mu i ∈ LT) (H0) :
    Es LT (fun H => (world strong k pk (lazySigner k pk false) qp B).run H (qinit d) b2r) H0 ≤
      33 / 32 * Es LT (fun H => (world strong k pk (lazySigner k pk true) qp B).run H (qinit d) b2r) H0 +
        (66 * qs * (e * q) + (66 * qs * e⁻¹ + qs * (qp + qs)) * clashAt k pk H0) := by
  have split : ∀ w, Es LT (fun H => (world strong k pk (lazySigner k pk w) qp B).run H (qinit d) b2r) H0 =
      (vec (C.freshPresig k pk) qp).ev H0 fun v => Es LT (fun H => value strong k pk v.toList w B {} H (qinit d)) H0 := fun w => by
    rw [← Es_ev]
    refine Es_congr_on fun H h => (runK_ofProg_bind ..).trans ?_
    exact ev_agree (V := hasTag .H23) ((atMost_vec (Count.fresh_count .H23 k pk) qp).mono (by simp [Count.costPre, tg]))
      (fun x e => h x fun m => by simp [T x m] at e) _
  rw [split, split]
  have hc := clashAt.eq_1 k pk H0
  have h := fun (l : List C.Presig) => potential (d := d) strong k pk l H0 hn T hL he hc rfl B (t := 0) (hB.1 .H23) hB.2.1
    (Nat.le_of_eq (Nat.zero_add q)) (bl := l.map (·.pub.ch2)) (s := {}) (fun _ _ => List.lookup_nil) (fun p h => List.mem_map_of_mem h)
    (DegS.const (qinit d)) (DegS.const (qinit d)) fun _ => qinit d
  refine Rat.le_trans (ev_mono _ _ fun v => h v.toList) ?_
  simp only [pot, gap, nrm, dist_self, Es_const, ev_add, ev_mul_left, ev_mul_right, ev_const, into]
  rw [ev_vec_draws H0 _ qp fun l : List C.Presig => lsum (l.map (·.pub.ch2)) fun b => (C.freshPresig k pk).ev H0 fun p => ind (p.pub.ch2 = b),
    draws_into, ← hc, Rat.div_def _ e]
  have c0 : 0 ≤ clashAt k pk H0 := ev_nonneg _ _ fun _ => ev_nonneg _ _ fun _ => ind_nonneg _
  exact Rat.add_le_add_left.2 (start_arith Rat.natCast_nonneg Rat.natCast_nonneg c0
    (Rat.mul_nonneg (Rat.le_of_lt he) Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.2 he)) (qnorm_init_le d))

theorem clash_avg : ∃ N, ∀ L, Covers L N → Es (L.filter fun q => !decide (q.tag = .H23)) (clashAt k pk) (fun _ => 0) = blockClash k pk := by
  obtain ⟨N, hN⟩ := exists_within (QProg.ofProg ((C.freshPresig k pk).bind fun p => (C.freshPresig k pk).bind fun p' =>
    .pure (p.pub.ch2 == p'.pub.ch2)) : QProg C.O C.P.M 0 Bool)
  refine ⟨N, fun L hL => ?_⟩
  rw [blockClash, probROM_eq_Es (within_ofProg.1 (hN L hL)), E0, Es_filter L (·.tag = .H23)]
  refine Es_congr fun H0 => Eq.trans (Es_const ..).symm (Es_congr_on fun H h => ?_)
  have off : ∀ x : Query, x.tag ≠ .H23 → H x = H0 x := fun x e => h x fun m => e (by simpa using (List.mem_filter.1 m).2)
  simp only [clashAt, ev_bind, ev_pure, fresh_off k pk off, b2r_eq, beq_iff_eq]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => ind_congr eq_comm))

theorem reprog_hop (hB : Bnd B q qs qp) {c e : Rat} (hc : blockClash k pk ≤ c) (he : 0 < e) :
    probQROM (world strong k pk (lazySigner k pk false) qp B) ≤ 33 / 32 * probQROM (world strong k pk (lazySigner k pk true) qp B) +
      66 * qs * (c / e + e * q) + qs * ((qp + qs : Nat) * c) := by
  obtain ⟨N, hN⟩ := clash_avg k pk
  obtain ⟨L, nd, hL, w0, w1⟩ := exists_list (world strong k pk (lazySigner k pk false) qp B) (world strong k pk (lazySigner k pk true) qp B)
    (N + (12 * C.P.lam + 96))
  rw [← hN L (hL.mono (by omega))] at hc
  rw [probQROM_eq w0, probQROM_eq w1, E0, E0, Es_filter L (·.tag = .H23), Es_filter L (·.tag = .H23) fun H => QProg.run _ _ _ _]
  refine Rat.le_trans (Es_mono (fixed_hop strong k pk hB he (nd.filter _) (fun x h => by simpa using (List.mem_filter.1 h).2)
    fun b a mu i => List.mem_filter.2 ⟨hL _ (by simp [pt, Ctx.z3']; omega), rfl⟩)) ?_
  rw [Es_add, Es_add, Es_mul_left, Es_const, Es_mul_left, Rat.natCast_add, Rat.div_def _ e]
  have ar : ∀ {v s p x c y z : Rat}, 0 ≤ s → 0 ≤ p → 0 ≤ z → x ≤ c →
      v + (66 * s * y + (66 * s * z + s * (p + s)) * x) ≤ v + 66 * s * (c * z + y) + s * ((p + s) * c) := by
    clear hc hN w0 w1 hL
    intro v s p x c y z hs hp hz h
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg hs hz)
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg hs (Rat.add_nonneg hp hs))
    grind
  exact ar Rat.natCast_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 he)) hc

end Faest.Quantum.Sign
