import Frm.DlMacBlank
import Frm.DlGen
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
open Frm.Dl (plain Born Fair Agree agree_shift)
variable {Pt R K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O]

/-- What party i holds of a value x, from the keys κ, the coins d.1 of the sharing and the values β = d.2 (by prover, then
verifier): its rows, the MAC values β + κ · row toward each verifier, and the values β toward each prover. -/
noncomputable def held (S : Par Pt R K) (κ : Keys Pt K) (x : X) (d : Deal Pt R X) (i : Pt) : Hold Pt R X :=
  (plain S x d.1 i, fun j k t => if k ∈ S.rows i then d.2 i j k t + Mod.smul (κ j i t) (S.row 0 x d.1 k) else 0, fun j => d.2 j i)
abbrev Deals (Pt R X : Type) := Nat → Option (Deal Pt R X)
/-- The keys of a corrupt party, and what it holds of a record. -/
abbrev Peek (Pt R K X : Type) := Option ((Pt → Nat → K) × Option (Hold Pt R X))
/-- Coins of the sharing with distribution U, and values β with distribution V. -/
def dealLaw (U : Dist (Nat → X)) (V : Dist (Pt → Tri Pt R X)) : Dist (Deal Pt R X) := U.bind fun ρ => V.map fun β => (ρ, β)
variable {ini : Dist σ} {hon : Step σ (Pt × Nat) (Option (Pb × X))} {adv : Step σ A C}
noncomputable def oH (S : Par Pt R K) (hon : Step σ (Pt × Nat) (Option (Pb × X))) :
    Step (σ × Keys Pt K × Deals Pt R X) (YH Pt) (YB Pt R K Pb X)
  | t, .inl q => (hon t.1 q).map fun r => (.inl (r.1.bind fun z => (t.2.2 q.2).map fun d => (z.1, held S t.2.1 z.2 d q.1)), (r.2, t.2))
  | t, .inr j => .pure (.inr (t.2.1 j), t)
noncomputable def oA (S : Par Pt R K) (cor : Pt → Bool) (D : Nat → Dist (Deal Pt R X)) (Z : Born ini hon adv) :
    Step (σ × Keys Pt K × Deals Pt R X) ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C)
  | t, .inl (g, j) => .pure (.inl (if cor j then
      some (t.2.1 j, (t.2.2 g).bind fun d => (Z.val t.1 g).map fun x => held S t.2.1 x d j) else none), t)
  | t, .inr a => (adv t.1 a).bind fun r => match Z.born a r.1 with
    | some g => if t.2.2 g = none then (D g).map fun d => (.inr r.1, (r.2, t.2.1, put t.2.2 g (some d))) else .pure (.inr r.1, (r.2, t.2))
    | none => .pure (.inr r.1, (r.2, t.2))
/-- **The dealer of shares and MACs.** It draws the keys of all parties from Ω at the start, and the coins and values β of record g
from D g when the record is created. Only the view of a party reads cor, and gives none to an honest one. -/
@[reducible] noncomputable def dealerAt (S : Par Pt R K) (cor : Pt → Bool) (Ω : Dist (Keys Pt K)) (D : Nat → Dist (Deal Pt R X))
    (Z : Born ini hon adv) : Res (YH Pt) (YB Pt R K Pb X) ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C) :=
  ⟨σ × Keys Pt K × Deals Pt R X, Ω.bind fun κ => ini.map fun s => (s, κ, fun _ => none), oH S hon, oA S cor D Z⟩
/-- The dealer with one distribution for all records. -/
@[reducible] noncomputable def dealer (S : Par Pt R K) (cor : Pt → Bool) (Ω : Dist (Keys Pt K)) (D : Dist (Deal Pt R X))
    (Z : Born ini hon adv) : Res (YH Pt) (YB Pt R K Pb X) ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C) := dealerAt S cor Ω (fun _ => D) Z

/-- What a corrupt party holds, from the choices in the dealing. -/
noncomputable def seen (S : Par Pt R K) (cor : Pt → Bool) (a : Keys Pt K) (d : Deal Pt R X) (j : Pt) : Hold Pt R X :=
  ((hold S cor d a a 0 j).1, (hold S cor d a a 0 j).2.1, fun i => d.2 i j)
/-- The state: keys a of corrupt parties, whether they have been set, and the choices for the records. -/
noncomputable def oS (S : Par Pt R K) (cor : Pt → Bool) (D : Nat → Dist (Deal Pt R X)) (born : A → C → Option Nat)
    (t : Keys Pt K × Bool × Deals Pt R X) : (Nat × Pt) ⊕ A →
      Prog (DN Pt R K X ⊕ A) (View Pt R K X ⊕ C) ((Peek Pt R K X ⊕ C) × (Keys Pt K × Bool × Deals Pt R X))
  | .inl (g, j) => .ret (.inl (if cor j then some (t.1 j, (t.2.2 g).map fun d => seen S cor t.1 d j) else none), t)
  | .inr a => .ask (.inr a) fun c => match c with
    | .inr c => (match born a c with
      | some g => if t.2.2 g = none then .coin (D g) fun d => .ask (.inl (.set g 0 d)) fun _ =>
          if t.2.1 then .ret (.inr c, (t.1, true, put t.2.2 g (some d)))
          else .ask (.inl (.keys t.1)) fun _ => .ret (.inr c, (t.1, true, put t.2.2 g (some d)))
        else .ret (.inr c, t)
      | none => .ret (.inr c, t))
    | _ => Prog.fail
/-- The simulator draws keys from Ω and choices from D, and sets them in the dealing when a record is created. -/
noncomputable def dealSimAt (S : Par Pt R K) (cor : Pt → Bool) (Ω : Dist (Keys Pt K)) (D : Nat → Dist (Deal Pt R X))
    (born : A → C → Option Nat) : Simu ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C) (DN Pt R K X ⊕ A) (View Pt R K X ⊕ C) :=
  ⟨Option (Keys Pt K × Bool × Deals Pt R X), none, drawStep (oS S cor D born) (Ω.map fun a => (a, false, fun _ => none))⟩
noncomputable def dealSim (S : Par Pt R K) (cor : Pt → Bool) (Ω : Dist (Keys Pt K)) (D : Dist (Deal Pt R X))
    (born : A → C → Option Nat) : Simu ((Nat × Pt) ⊕ A) (Peek Pt R K X ⊕ C) (DN Pt R K X ⊕ A) (View Pt R K X ⊕ C) :=
  dealSimAt S cor Ω (fun _ => D) born

def pick (p : Pt → Bool) (a ω : Keys Pt K) : Keys Pt K := fun j => if p j then a j else ω j
/-- The keys of different verifiers are independent, and have lam coordinates. -/
structure Indep (Ω : Dist (Keys Pt K)) (lam : Nat) : Prop where
  split : ∀ p G, Ω.E G = Ω.E fun a => Ω.E fun ω => G (pick p a ω)
  short : ∀ ω, Ω.Supp ω → ∀ j i t, lam ≤ t → ω j i t = 0
/-- A shift in the first lam coordinates keeps the distribution of the values β. -/
def FlatB (K : Type) [CommRing K] [Mod K X] (V : Dist (Pt → Tri Pt R X)) (lam : Nat) : Prop :=
  ∀ a : Pt → Tri Pt R X, (∀ i j k t, lam ≤ t → a i j k t = 0) → ∀ G, V.E G = V.E fun β => G fun i j k t => β i j k t + a i j k t

/-- The dealer's coins d for the value x give the same holdings as the choice d' in the dealing. -/
def Match (S : Par Pt R K) (cor : Pt → Bool) (ω : Keys Pt K) (x : X) (d d' : Deal Pt R X) : Prop :=
  Agree S x d.1 d'.1 ∧ ∀ i j k t, d.2 i j k t = d'.2 i j k t + if cor j then 0 else Mod.smul (-ω j i t) (full S 0 d'.1 x k)
variable {S : Par Pt R K} {cor : Pt → Bool} {a ω : Keys Pt K} {lam : Nat}
theorem Match.honest (hc : ∀ i, S.com i = 0) {x : X} {d d'} (h : Match S cor ω x d d') {i} (hi : cor i = false) :
    held S (pick cor a ω) x d i = hold S cor d' a ω x i := by
  refine Prod.ext (h.1.share hc i) (Prod.ext (funext fun j => funext fun k => funext fun t => ?_)
    (funext fun j => funext fun k => funext fun t => ?_))
  · simp only [held, hold, h.2, h.1 k, hc, pick]
    split
    · split
      · rw [madd_zero]; rfl
      · show _ + Mod.smul _ (full S 0 d'.1 x k) = _
        rw [Mod.add_assoc (K := K), ← Mod.add_smul, show -ω j i t + ω j i t = 0 by grind, Mod.zero_smul, madd_zero]
    · rfl
  · simp only [held, hold, h.2, hi, hc, Bool.false_eq_true, if_false]
theorem Match.corrupt (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) {x : X} {d d'} (h : Match S cor ω x d d') {i} (hi : cor i = true) :
    held S (pick cor a ω) x d i = seen S cor a d' i := by
  refine Prod.ext (h.1.peek hc hS hi 0) (Prod.ext (funext fun j => funext fun k => funext fun t => ?_)
    (funext fun j => funext fun k => funext fun t => ?_))
  · simp only [held, seen, hold, h.2, h.1 k, hc, pick]
    split
    · rename_i m
      have z := hS i hi k m
      rw [hc] at z
      split
      · simp only [madd_zero (K := K), full, z, Mod.zero_smul]
      · show _ + Mod.smul _ (full S 0 d'.1 x k) = _
        rw [Mod.add_assoc (K := K), ← Mod.add_smul, show -ω j i t + ω j i t = 0 by grind, Mod.zero_smul, madd_zero]
    · rfl
  · simp only [held, seen, h.2, hi, if_true, madd_zero (K := K)]
theorem deal_turn {U : Dist (Nat → X)} {V : Dist (Pt → Tri Pt R X)} (hU : Fair S U) (hV : FlatB K V lam)
    (hω : ∀ j i t, lam ≤ t → ω j i t = 0) (x : X) (f f' : Deal Pt R X → Rat) (h : ∀ d d', Match S cor ω x d d' → f d ≤ f' d') :
    (dealLaw U V).E f ≤ (dealLaw U V).E f' := by
  simp only [dealLaw, E_bind, E_map]
  rw [hU x]
  refine E_mono _ fun ρ => ?_
  rw [hV (fun i j k t => if cor j then 0 else Mod.smul (-ω j i t) (full S 0 ρ x k)) fun i j k t ht => by
    rw [hω j i t ht, show -(0 : K) = 0 by grind, Mod.zero_smul, ite_self]]
  exact E_mono _ fun β => h _ _ ⟨agree_shift S x ρ, fun _ _ _ _ => rfl⟩
/-- If record g is created with the value x, the dealer's draw from D g can be matched with a choice in the dealing from D g. -/
def Turns (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (D : Nat → Dist (Deal Pt R X)) (Z : Born ini hon adv) : Prop :=
  ∀ s a r g x, (adv s a).Supp r → Z.born a r.1 = some g → Z.val r.2 g = some x → ∀ ω : Keys Pt K, (∀ j i t, lam ≤ t → ω j i t = 0) →
    ∀ f f' : Deal Pt R X → Rat, (∀ d d', Match S cor ω x d d' → f d ≤ f' d') → (D g).E f ≤ (D g).E f'

structure RelM (S : Par Pt R K) (cor : Pt → Bool) (Z : Born ini hon adv) (a ω : Keys Pt K) (s : σ) (co : Deals Pt R X) (b : Bool)
    (co' : Deals Pt R X) (c : Cache Pb X) (v : Fix Pt R K X) : Prop where
  cache : ∀ g z, c g = some z → Z.entry s g = some z
  unset : ∀ g, co' g = none → co g = none ∧ v.1 (g, 0) = none
  set : ∀ g d', co' g = some d' → b = true ∧ ∃ x d, Z.val s g = some x ∧ co g = some d ∧ v.1 (g, 0) = some d' ∧ Match S cor ω x d d'
  keys : v.2 = if b then some a else none
  live : ∀ g, Z.Live s g → co' g ≠ none
  ok : Z.Ok s
variable (Y : Src Pt Pb X A C) {Z : Born Y.init Y.hon Y.adv} {x0 : X} {Ω : Dist (Keys Pt K)} {v0 : Fix Pt R K X}

theorem deal_hon (hc : ∀ i, S.com i = 0) {s co b co' c v} (h : RelM S cor Z a ω s co b co' c v) (q) (f f')
    (hf : ∀ y c', RelM S cor Z a ω s co b co' c' v → f (y, (s, pick cor a ω, co)) ≤ f' (y, ((ω, c', v), s))) :
    (wst cor (oH S Y.hon) (s, pick cor a ω, co) q).E f ≤ (wst cor (dH S cor x0 Ω v0 Y) ((ω, c, v), s) q).E f' := by
  rcases q with ⟨i, g⟩ | j
  · obtain ⟨o, e, ho⟩ := Z.read s i g h.ok
    simp only [wst, oH, dH, dealM, read1, E_map, Prog.run, E_bind, e, E_pure]
    cases o with
    | none => simp only [Option.bind_none, Prog.run, E_pure]; exact hf _ _ h
    | some y =>
      obtain ⟨ez, lv⟩ := ho y rfl
      obtain ⟨d', hd⟩ := Option.ne_none_iff_exists'.1 (h.live g lv)
      obtain ⟨rfl, x, d, e1, e2, e3, e4⟩ := h.set g d' hd
      obtain rfl : y.2 = x := Option.some.inj ((Z.link s g y ez).symm.trans e1)
      have k : c.keep g y g = some y := by
        by_cases x : (c g).isSome
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 x
          rw [keep_ext c g y g x, hw]; exact ((h.cache g w hw).symm.trans ez)
        · exact keep_new y x
      have ky : v.keys = a := by unfold Fix.keys; rw [h.keys]; rfl
      have at' : v.at (g, 0) = d' := by unfold Fix.at; rw [e3]; rfl
      have fx : v.fix (g, 0) = v := by
        unfold Fix.fix; rw [at', ky, ← e3, put_id]; exact Prod.ext rfl h.keys.symm
      have w : wipe1 K (cor i) (some (y.1, held S (pick cor a ω) y.2 d i)) = wipe1 K (cor i) (some (y.1, hold S cor d' a ω y.2 i)) := by
        cases hi : cor i with
        | false => rw [e4.honest hc hi]
        | true => rfl
      simp only [Prog.run, E_pure, k, Option.map_some, Option.bind_some, e2, hc, fx, at', ky, wipe, Cache.val, Option.getD_some, w]
      refine hf _ _ ⟨fun g' w e => ?_, h.unset, h.set, h.keys, h.live, h.ok⟩
      by_cases x : g' = g
      · subst x; rw [k] at e; exact ez.trans e
      · exact h.cache g' w ((keep_ne c y x).symm.trans e)
  · simp only [wst, oH, dH, dealM, E_map, E_pure, wipe]
    have : (if cor j = true then (fun _ _ => 0) else pick cor a ω j) = if cor j = true then (fun _ _ => 0) else ω j := by
      unfold pick; split <;> rfl
    rw [this]; exact hf _ _ h

theorem deal_adv (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) {D : Nat → Dist (Deal Pt R X)} (hD : Turns S cor lam D Z)
    (hω : ∀ j i t, lam ≤ t → ω j i t = 0) {s co b co' c v} (h : RelM S cor Z a ω s co b co' c v) (q) (f f')
    (hf : ∀ y s₁ co₁ b₁ co₁' v₁, RelM S cor Z a ω s₁ co₁ b₁ co₁' c v₁ →
      f (y, (s₁, pick cor a ω, co₁)) ≤ f' (y, ((a, b₁, co₁'), ((ω, c, v₁), s₁)))) :
    (oA S cor D Z (s, pick cor a ω, co) q).E f ≤
      (wrap (oS S cor D Z.born) (dA S cor x0 Ω v0 Y) ((a, b, co'), ((ω, c, v), s)) q).E f' := by
  rcases q with ⟨g, j⟩ | q
  · have y : (if cor j = true then some (pick cor a ω j, (co g).bind fun d => (Z.val s g).map fun x => held S (pick cor a ω) x d j)
        else none) = if cor j = true then some (a j, (co' g).map fun d => seen S cor a d j) else none := by
      split
      · rename_i hj
        rw [show pick cor a ω j = a j from if_pos hj]
        cases e : co' g with
        | none => rw [(h.unset g e).1]; rfl
        | some d' =>
          obtain ⟨-, x, d, e1, e2, -, e4⟩ := h.set g d' e
          simp only [e1, e2, Option.bind_some, Option.map_some, e4.corrupt hc hS hj]
      · rfl
    simp only [oA, oS, wrap, E_map, Prog.run, E_pure, y]; exact hf _ _ _ _ _ _ h
  · simp only [oA, oS, wrap, dA_pass, E_map, Prog.run, E_bind]
    refine E_mono_supp fun r hr => ?_
    have mv : (∀ g, Z.born q r.1 = some g → co' g ≠ none) → RelM S cor Z a ω r.2 co b co' c v := fun k =>
      ⟨fun g z e => Z.keep s q r g z hr (h.cache g z e), h.unset, fun g d' m => by
        obtain ⟨e0, z, d, e1, e2⟩ := h.set g d' m; exact ⟨e0, z, d, Z.stay s q r g z hr e1, e2⟩, h.keys,
        fun g x => (Z.live s q r g hr x).elim (h.live g) (k g), Z.okS s q r hr h.ok⟩
    cases e : Z.born q r.1 with
    | none => simp only [Prog.run, E_pure]; exact hf _ _ _ _ _ _ (mv fun g x => by rw [e] at x; cases x)
    | some g =>
      by_cases m : co' g = none
      · have u := h.unset g m
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (Z.fixed s q r g hr e)
        simp only [u.1, m, if_true, Prog.run, E_map, E_bind, dA_set, u.2, E_pure]
        refine hD s q r g z hr e ez ω hω _ _ fun d d' M => ?_
        have nw : RelM S cor Z a ω r.2 (put co g (some d)) true (put co' g (some d')) c (put v.1 (g, 0) (some d'), some a) := by
          refine ⟨fun g z e => Z.keep s q r g z hr (h.cache g z e), fun g' k => ?_, fun g' p' k => ?_, rfl, fun g' x => ?_,
            Z.okS s q r hr h.ok⟩
          · have ne : g' ≠ g := fun e => by rw [e, put_self] at k; cases k
            have := h.unset g' ((put_ne _ _ ne).symm.trans k)
            exact ⟨(put_ne _ _ ne).trans this.1, (put_ne _ _ fun e => ne (congrArg Prod.fst e)).trans this.2⟩
          · by_cases x : g' = g
            · subst x; rw [put_self] at k; cases k; exact ⟨rfl, z, d, ez, put_self .., put_self .., M⟩
            · obtain ⟨-, y, p, e1, e2, e3, e4⟩ := h.set g' p' ((put_ne _ _ x).symm.trans k)
              exact ⟨rfl, y, p, Z.stay s q r g' y hr e1, (put_ne _ _ x).trans e2,
                (put_ne _ _ fun w => x (congrArg Prod.fst w)).trans e3, e4⟩
          · by_cases w : g' = g
            · rw [w, put_self]; nofun
            · rw [put_ne _ _ w]
              exact (Z.live s q r g' hr x).elim (h.live g') fun w' => by rw [e] at w'; cases w'; exact absurd rfl w
        have k := h.keys
        cases b with
        | true => simp only [if_true, Prog.run, E_pure] at k ⊢; rw [k]; exact hf _ _ _ _ _ _ nw
        | false =>
          simp only [Bool.false_eq_true, if_false] at k
          simp only [Bool.false_eq_true, if_false, Prog.run, dA_keys, k, if_true, E_bind, E_pure]; exact hf _ _ _ _ _ _ nw
      · obtain ⟨d', hd⟩ := Option.ne_none_iff_exists'.1 m
        obtain ⟨-, _, _, -, e2, -⟩ := h.set g d' hd
        have m' : ¬ co g = none := by rw [e2]; nofun
        simp only [m, m', if_false, Prog.run, E_pure]
        exact hf _ _ _ _ _ _ (mv fun g' x => by rw [e] at x; cases x; exact m)

theorem draw_le {H B A' C' τ W : Type} (D : Dist W) (ini : W → Dist σ) (hon : Step σ H B) (adv : Step σ A' C') (t : W → τ)
    (step : τ → A' → Prog A C (C' × τ)) (I : Res H B A C) (h : ∀ w, Realizes 0 ⟨σ, ini w, hon, adv⟩ ⟨τ, t w, step⟩ I) :
    Realizes 0 ⟨σ, D.bind ini, hon, adv⟩ ⟨Option τ, none, drawStep step (D.map t)⟩ I := fun α T g hg => by
  have e : ∀ {τ : Type} (t : τ) (step : τ → A' → Prog A C (C' × τ)), (T.out ((⟨τ, t, step⟩ : Simu _ _ _ _).on I).sys).E g =
      I.init.E fun s => (T.run (simSys step I.hon I.adv) (t, s)).E fun r => g r.1 := fun t step => by
    rw [E_out, sys_two]; exact E_map _ _ _
  rw [e, Rat.add_zero, E_out, sys_two]
  refine Rat.le_trans (le_of_eq' (E_bind _ _ _)) (Rat.le_trans (E_mono D fun w => ?_) (Rat.le_trans (le_of_eq' (E_comm D I.init
    fun w s => (T.run (simSys step I.hon I.adv) (t w, s)).E fun r => g r.1)) (E_mono _ fun s => ?_)))
  · have := h w α T g hg
    rwa [e, Rat.add_zero, E_out, sys_two] at this
  · have := before_draw step (D.map t) I.hon I.adv T s g fun x => (hg x).1
    rwa [E_map] at this

/-- **The dealer realizes the dealing with MACs**, for one committee, at the interface of the honest parties. -/
theorem dealerAt_deals (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (hΩ : Indep Ω lam)
    {D : Nat → Dist (Deal Pt R X)} (hD : Turns S cor lam D Z) :
    Realizes 0 (blank cor (dealerAt S cor Ω D Z)) (dealSimAt S cor Ω D Z.born)
      (blank cor (dealM S cor x0 Ω (fun _ => none, none) Y)) := by
  let ini : Keys Pt K → Dist (Y.σ × Keys Pt K × Deals Pt R X) := fun a => Ω.bind fun ω => Y.init.map fun s => (s, pick cor a ω, fun _ => none)
  refine Le.zero_trans (R' := ⟨_, Ω.bind ini, wst cor (oH S Y.hon), oA S cor D Z⟩)
    (Le.of_map id (fun G => ?_) (fun _ _ _ => rfl) fun _ _ _ => rfl) (draw_le Ω ini _ _ _ _ _ fun a => ?_)
  · show (Ω.bind ini).E G = (Ω.bind fun κ => Y.init.map fun s => (s, κ, fun _ => none)).E G
    simp only [ini, E_bind, E_map]
    exact (hΩ.split cor fun κ => Y.init.E fun s => G (s, κ, fun _ => none)).symm
  refine Le.of_sim (R := ⟨_, ini a, wst cor (oH S Y.hon), oA S cor D Z⟩)
    (R' := (⟨_, (a, false, fun _ => none), oS S cor D Z.born⟩ : Simu _ _ _ _).on
      (blank cor (dealM S cor x0 Ω (fun _ => none, none) Y)))
    (fun t u => t.1 = u.2.2 ∧ u.1.1 = a ∧ t.2.1 = pick cor a u.2.1.1 ∧ (∀ j i t, lam ≤ t → u.2.1.1 j i t = 0) ∧
      RelM S cor Z a u.2.1.1 t.1 t.2.2 u.1.2.1 u.1.2.2 u.2.1.2.1 u.2.1.2.2) (fun f f' hf _ => ?_) (fun t u q h f f' hf _ => ?_)
    fun t u q h f f' hf _ => ?_
  · refine Rat.le_trans ?_ (le_of_eq' ((E_map _ _ _).trans (E_bind _ _ _)).symm)
    simp only [ini, E_bind, E_map]
    rw [E_comm]
    refine E_mono_supp fun s hs => Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm)
    exact E_mono_supp fun ω hω => hf _ _ ⟨rfl, rfl, rfl, hΩ.short ω hω, nofun, fun _ _ => ⟨rfl, rfl⟩, nofun, rfl,
      fun g x => absurd x (Z.start s g hs), Z.ok0 s hs⟩
  · obtain ⟨s, κ, co⟩ := t
    obtain ⟨⟨a', b, co'⟩, ⟨ω, c, v⟩, s'⟩ := u
    obtain ⟨rfl, rfl, rfl, hω, h⟩ : s = s' ∧ a' = a ∧ κ = pick cor a ω ∧ _ := h
    exact Rat.le_trans (deal_hon (x0 := x0) (Ω := Ω) (v0 := (fun _ => none, none)) Y hc h q f (fun r => f' (r.1, ((a', b, co'), r.2)))
      fun y c' r => hf y _ _ ⟨rfl, rfl, rfl, hω, r⟩) (le_of_eq' (E_map _ _ _).symm)
  · obtain ⟨s, κ, co⟩ := t
    obtain ⟨⟨a', b, co'⟩, ⟨ω, c, v⟩, s'⟩ := u
    obtain ⟨rfl, rfl, rfl, hω, h⟩ : s = s' ∧ a' = a ∧ κ = pick cor a ω ∧ _ := h
    exact deal_adv (x0 := x0) (Ω := Ω) (v0 := (fun _ => none, none)) Y hc hS hD hω h q f f' fun y _ _ _ _ _ r => hf y _ _ ⟨rfl, rfl, rfl, hω, r⟩
theorem dealer_deals (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (hΩ : Indep Ω lam) {U : Dist (Nat → X)}
    {V : Dist (Pt → Tri Pt R X)} (hU : Fair S U) (hV : FlatB K V lam) :
    Realizes 0 (blank cor (dealer S cor Ω (dealLaw U V) Z)) (dealSim S cor Ω (dealLaw U V) Z.born)
      (blank cor (dealM S cor x0 Ω (fun _ => none, none) Y)) :=
  dealerAt_deals Y Z hc hS hΩ fun _ _ _ _ x _ _ _ _ hω => deal_turn hU hV hω x
/-- **MAC openings on the dealer with a distribution for each record realize F_open.** -/
theorem mac_dealerAt (S : Par Pt R K) (B : BoxPar Pt X O) (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0) (hS : S.Hides B.cor)
    (hL : Linear K B) (hF : Free K O) (hΩ : Indep Ω lam) {ε : Rat} (hG : Guess Ω lam ε) (hε : 0 ≤ ε) {D : Nat → Dist (Deal Pt R X)}
    (hD : Turns S B.cor lam D Z) (n : Nat) (hQ : Sets S B.Q) :
    Realizes (n * ε) (engine (L := L) S B lam n (dealerAt S B.cor Ω D Z))
      ((((dealSimAt S B.cor Ω D Z.born).left _ _).right _ _).comp (sim S B.cor lam n (fun _ => none, none) A C)) ((box B).on Y) := by
  have : Realizes 0 (engineV (L := L) S B lam n (fun _ => True) (dealerAt S B.cor Ω D Z))
      (((dealSimAt S B.cor Ω D Z.born).left _ _).right _ _)
      (engineV S B lam n (fun _ => True) (dealM S B.cor B.x0 Ω (fun _ => none, none) Y)) :=
    (engineV_blank S B lam _ n _).1.zero_trans (Le.trans0 (((dealerAt_deals Y Z hc hS hΩ hD).parL _).under _)
      (Le.simu _ (engineV_blank S B lam _ n _).2))
  rw [engineV_all, engineV_all] at this
  exact (this.trans (mac_realizes S B hS hQ hL hF hG hε n _ Y)).mono (le_of_eq' (Rat.zero_add _))

section layer
variable (S : Par Pt R K) (B : BoxPar Pt X O) (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0) (hS : S.Hides B.cor)
  (hL : Linear K B) (hF : Free K O) (hΩ : Indep Ω lam) {ε : Rat} (hG : Guess Ω lam ε) (hε : 0 ≤ ε) {U : Dist (Nat → X)}
  {V : Dist (Pt → Tri Pt R X)} (hU : Fair S U) (hV : FlatB K V lam) (n : Nat)
include hc hS hΩ hU hV
theorem on_dealer (P : Req Pt L X O → Prop) : Realizes 0 (engineV S B lam n P (dealer S B.cor Ω (dealLaw U V) Z))
    (((dealSim S B.cor Ω (dealLaw U V) Z.born).left _ _).right _ _)
    (engineV S B lam n P (dealM S B.cor B.x0 Ω (fun _ => none, none) Y)) :=
  (engineV_blank S B lam P n _).1.zero_trans (Le.trans0 (((dealer_deals Y Z hc hS hΩ hU hV).parL _).under _)
    (Le.simu _ (engineV_blank S B lam P n _).2))
include hL hF hG hε
/-- **MAC openings on the dealer realize F_open**, if the rows of each set in B.Q determine the secret. -/
theorem mac_dealer (hQ : Sets S B.Q) : Realizes (n * ε) (engine (L := L) S B lam n (dealer S B.cor Ω (dealLaw U V) Z))
    ((((dealSim S B.cor Ω (dealLaw U V) Z.born).left _ _).right _ _).comp (sim S B.cor lam n (fun _ => none, none) A C))
    ((box B).on Y) := by
  have := on_dealer (L := L) Y S B Z hc hS hΩ hU hV n fun _ => True
  rw [engineV_all, engineV_all] at this
  exact (this.trans (mac_realizes S B hS hQ hL hF hG hε n _ Y)).mono (le_of_eq' (Rat.zero_add _))
/-- **The same with unchecked opening shares** for the requests outside P. -/
theorem mixed_dealer (P : Req Pt L X O → Prop) (hQ : ∀ r, P r → S.Quorum (fun _ => false) (· = r.W)) :
    Realizes (n * ε) (engineV S B lam n P (dealer S B.cor Ω (dealLaw U V) Z))
      ((((dealSim S B.cor Ω (dealLaw U V) Z.born).left _ _).right _ _).comp (simV S B.cor lam n P (fun _ => none, none) A C))
      ((box B).on Y) :=
  ((on_dealer Y S B Z hc hS hΩ hU hV n P).trans (mixed_realizes S B P hS hQ hL hF hG hε n _ Y)).mono (le_of_eq' (Rat.zero_add _))
end layer

end Frm.Mac
