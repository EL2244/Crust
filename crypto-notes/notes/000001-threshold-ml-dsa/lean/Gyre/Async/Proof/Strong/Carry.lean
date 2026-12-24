import Gyre.Async.Proof.Keys.All
import Gyre.Async.Proof.Strong.Base
import Gyre.Async.Proof.Strong.Reduce
open Gyre.Async.Base Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game.Sg.Sign Gyre.Async.Game Gyre.Async.Coupling.Tell Classical
open Gyre.Async.Strong (mark Forged Gave Shows Fresh shows_iff gives_iff pre_d)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {σ σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

theorem ready_map (h : OnRun E ω ω' σ σf msf Δ) {s r pub rd} (hp : (E.c ω).Prescribed .none σ s (.w r) pub)
    (hrd : E.p.ready ω.H (E.p.keyAt E.u s) s ((E.c ω).shape .none s 1 pub.deal) pub.vals r = some rd) :
    (preOf ω.H (keyOf E ω' (Game.origin s)) (ω'.t (Game.origin s) (attemptNo s r))).2.1 =
      .ret (some (Ready.map (Sc.ev (Base.scal E.p.toSetup (trueW (E.c ω) s pub.deal))) rd)) := by
  have hs := sign_of_attempt hp (r := r) rfl
  have hc := signAt E ω hs
  rw [(h.signKey hp hs).1] at hc hrd
  generalize keyOf E ω' (Game.origin s) = k at hc hrd ⊢
  obtain ⟨-, hst, hpr, -⟩ := Sg.Sign.prescribed hc hp hs rfl rfl
  obtain ⟨-, z, hz, he⟩ := preOf_true ω.H k _ ((E.c ω).shape .none s 1 pub.deal)
    (Sc.ev_one (Base.scal E.p.toSetup (trueW (E.c ω) s pub.deal))) r
  rw [Sg.ready_true_of (hpr (by simp [Step.attemptNo])) hst, hz] at hrd
  obtain rfl : z = some rd := hrd
  rw [preOf_congr _ _ (h.signTape hp hs hst)]
  rw [Option.map_some] at he
  rw [he]

attribute [local irreducible] finish gives prepare Strong.sigH stepsOn PrH preOf keyOf
  Setup.ready Setup.keyAt attemptNo Game.origin in
theorem gave_of (h : OnRun E ω ω' σ σf msf Δ) (hf : Follows E ω ω' σ ms m g) {s r pub f}
    (hu : σ.Had (.used s (.w r) 1 pub))
    (hshow : Shows ω.H m (keyOf E ω' (Game.origin s)) (attemptNo s r) (E.p.enc (pub.msg.getD 0)) f) :
    Gave E.p E.u ω.H (E.c ω) σ (keyOf E ω' (Game.origin s)) f := by
  have hp := (presOn h hu (.inl ⟨r, rfl⟩)).2
  have hs := sign_of_attempt hp (r := r) rfl
  obtain ⟨hkey, hk⟩ := h.signKey hp hs
  obtain ⟨rd, hrd⟩ := live_of_presc hp (r := r) rfl
  have he := ready_map h hp hrd
  obtain ⟨msg, -, hmsg, -⟩ := prescribed_msg hp
  have hd := Output.presc_deals hp
  have hfin := (hf.fin s r pub msg hu hmsg).1
  have hpre := (hf.pre s (h.signJoined hp) hs r (ready_sign h hu).1).1
  rw [h.link.hash] at hfin hpre
  have hl := finOf_length he (ω'.β (Game.origin s)).s1 (E.p.enc msg)
  have hw : (E.c ω).wires .none s pub ((E.c ω).truePt s 0) = trueW (E.c ω) s pub.deal := by
    unfold trueW Ctx.wires
    rw [hd]
  have hs1 : (Sc.ev (Base.scal E.p.toSetup (trueW (E.c ω) s pub.deal)) : Sv → Fq) ∘ keyS1 = (ω'.β (Game.origin s)).s1 :=
    funext fun c => by
      rw [Function.comp_apply, keyS1, Sc.ev_coord, Base.scal, hk, vec, sc_alg, nth]
      exact dif_pos c.2
  refine ⟨s, r, pub, rd, mem_used.2 ⟨1, hu⟩, hkey, by rw [shape_of hd, ← hkey]; exact hrd, ?_⟩
  rw [shows_iff, hfin, hpre, pre_d he, hmsg, Option.getD_some, List.getD_append _ _ _ _ (by omega),
    List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at hshow
  rw [finOf_ret he] at hshow
  dsimp only
  rw [hw, hmsg, Option.getD_some]
  change PrH _ (_ <$> gives _ _ _ _ _ (finish _ _
    ((Sc.ev (Base.scal E.p.toSetup (trueW (E.c ω) s pub.deal)) : Sv → Fq) ∘ keyS1) _ _)) = 1
  rw [hs1]
  exact (gives_iff _ _ _ _ _ _ _ _ _ _).2 hshow

variable [Fintype L]
theorem carry (hE : E.Fit) (hp : Base.Plain a) (hF : Fine E ω a n)
    (hL : Linked E ω ω' (realAt E ω a n).st (made E ω a n) Δ) (h : RealEnd E a n ω) : SimMark E a n ω' := by
  obtain ⟨f, h1, y, hy, hv, hout⟩ := h
  have hR := rel_all hE hp hF hL n le_rfl
  have hlog := log_began hE hp hF hL n le_rfl
  obtain ⟨l, e⟩ := simL_proj (E := E) (ω := ω') (a := a) n
  have on : OnRun E ω ω' (realAt E ω a n).st (realAt E ω a n).st (made E ω a n) Δ :=
    ⟨hE, inside hE n, inside hE n, Below.refl _, hF.luck, hL⟩
  unfold SimMark
  rw [e] at hlog ⊢
  refine ⟨f, hR.prog.trans h1, ?_⟩
  have hf := hR.follows
  dsimp only at hlog ⊢
  generalize (simAt E ω' a n).st.1 = m at hf ⊢
  generalize (simAt E ω' a n).st.2 = g at hf
  obtain ⟨s, pub, k, e1, -⟩ := keysIn_true on hy
  have hκ : Game.origin s ∈ g.order := (hf.keys.2.2 _).2 ⟨s, pub, k, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hκ
  have hcap := cap_keys on hf.keys.2.1 fun κ z => (hf.keys.2.2 κ).1 z
  have hlt : j < E.p.NG := (List.getElem?_eq_some_iff.1 hj).1.trans_le hcap
  have hk : E.u.key (m.ω (Game.origin s)) (m.t (Game.origin s)) = keyOf E ω' (Game.origin s) := by
    rw [(hf.known _ hκ).1, (hf.known _ hκ).2]
    rfl
  have fresh : ∃ j < E.p.NG, Fresh E.u ω'.H m l f j := by
    refine ⟨j, hlt, Game.origin s, by rw [hf.keys.1, hj], ?_⟩
    dsimp only
    rw [hk, hL.hash, ← e1]
    refine ⟨hv, fun i msg hm hs => hout ?_⟩
    obtain ⟨s', r, pub', k', z⟩ := hlog _ hm
    obtain ⟨z1, z2, z3⟩ : Game.origin s = Game.origin s' ∧ i = attemptNo s' r ∧ msg = E.p.enc (pub'.msg.getD 0) := by
      simpa only [Prod.mk.injEq] using z
    rw [e1, z1, z2, z3] at hs
    rw [e1, z1]
    exact gave_of on hf k' hs
  unfold mark
  simp only [dif_pos fresh, List.replicate_succ, ne_eq, reduceCtorEq, not_false_eq_true]

theorem staged (hE : E.Fit) (hp : Base.Plain a) {q b : ℕ} (hq : a.Calls (fun x => !(x matches .old (.act _))) q)
    (hb : a.Calls (· matches .old (.act _)) b) (hS : Enough E I a) (hC : Covers E I a) (n : ℕ) :
    mass I (RealEnd E a n) ≤ mass I (SimMark E a n) +
      (q / 2 ^ 256 + (91 * (q + b) * E.p.eps : ℕ) / ((Common.q ^ 16 : ℕ) : ENNReal)) := by
  refine (mass_split _ (fun ω => RealEnd E a n ω ∧ (E.c ω).NoLuck (realAt E ω a n).st) _ fun ω h =>
    (Classical.em _).imp (fun hn => ⟨h, hn⟩) id).trans ?_
  rw [← add_assoc]
  have split : mass I (fun ω => RealEnd E a n ω ∧ (E.c ω).NoLuck (realAt E ω a n).st) ≤
      mass I (fun ω => RealEnd E a n ω ∧ Fine E ω a n) +
        ∑ j ∈ Finset.range n, mass I fun ω => Fine E ω a j ∧ ∃ x ∈ (realAt E ω a j).head, Hid E ω x := by
    refine (mass_split _ _ _ fun ω h => ?_).trans (add_le_add le_rfl (mass_exists n _))
    by_cases hc : ∃ j < n, ∃ x ∈ (realAt E ω a j).head, Hid E ω x
    · right
      have hj := Nat.find_spec hc
      refine ⟨Nat.find hc, hj.1, ⟨(below hj.1.le).noLuck' h.2, fun i hi x hx hh => ?_⟩, hj.2⟩
      exact Nat.find_min hc hi ⟨lt_trans hi hj.1, x, hx, hh⟩
    · left
      simp only [not_exists, not_and] at hc
      exact ⟨h.1, h.2, fun j hj x hx hh => hc j hj x hx hh⟩
  refine add_le_add (split.trans (add_le_add ?_
    (le_trans (Finset.sum_le_sum fun j _ => ?_) (guess_sum (I := I) hE hp hq n)))) (luck_le hE hp hC hq hb n)
  · obtain ⟨Φ, hi, hΦ⟩ := exists_map hE hp hS n
    refine mass_le Φ (hi.mono fun _ h => h.2) fun ω h => ?_
    obtain ⟨Δ, hL⟩ := hΦ ω h.2
    exact carry hE hp h.2 hL h.1
  · obtain ⟨Φ, hi, hΦ⟩ := exists_map hE hp hS j
    refine mass_le Φ (hi.mono fun _ h => h.1) fun ω h => ?_
    obtain ⟨Δ, hL⟩ := hΦ ω h.1
    exact hit_guess hS hL (rel_all hE hp h.1 hL j le_rfl) h.2

theorem engine (p : Game.Setup L) (H Ex) (𝒜 : Adv L) (q b : ℕ) (hp : p.Ok) (h𝒜 : Bounded 𝒜 q b) :
    ∀ᶠ S in Filter.atTop, Coin.Pr (Strong.undigested p H Ex 𝒜 S) ≤ PrH H (do
      let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (Strong.marker p H S 𝒜) Strong.marked B) +
        (p.luck q b + q / 2 ^ 256) := by
  have h0 : ((Common.q ^ 16 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by decide))
  have h1 : ((q : ENNReal) / 2 ^ 256) ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  refine (reduce H 𝒜 p Ex hp h𝒜 (q / 2 ^ 256 + (91 * (q + b) * p.eps : ℕ) / ((Common.q ^ 16 : ℕ) : ENNReal))
    (ENNReal.add_ne_top.2 ⟨h1, ENNReal.div_ne_top (ENNReal.natCast_ne_top _) h0⟩)
    fun E I a e hE hp hq hb hS hC => e ▸ staged hE hp hq hb hS hC _).mono fun S h => ?_
  rw [ENNReal.toReal_add h1 (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) h0)] at h
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h
  unfold Setup.luck
  rw [← Nat.cast_pow]
  linarith
end Gyre.Async.Coupling.Strong
