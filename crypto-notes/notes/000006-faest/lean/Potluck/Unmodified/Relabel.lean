import Potluck.Spec.UnmodifiedROM
import Potluck.Unmodified.Hybrid
import Faest.Proof.Jam
/-! Uniform coins for the runs are `H₃` at a `ρ` that nobody else uses, until the forger hashes a valid key. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {α : Type} (k : C.Key) (pk : PK C.P)

def point (mu : C.Mu) (ρ : C.Key) : Query := ⟨.H3, C.zH3 pk.x k mu ρ⟩

theorem point_inj {mu mu' ρ ρ'} (h : point k pk mu ρ = point k pk mu' ρ') : mu = mu' ∧ ρ = ρ' :=
  (zH3_inj (Query.mk.inj h).2).2

theorem ofNat_inj {n i j : Nat} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (h : BitVec.ofNat n i = BitVec.ofNat n j) : i = j := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- The caches agree, up to the renaming of `ρ` by `U`. -/
structure Same (U : List (Option C.Key)) (c c' : Cache C.P.M) : Prop where
  off : ∀ q, (∀ mu ρ, q ≠ point k pk mu ρ) → c.lookup q = c'.lookup q
  on : ∀ mu ρ, c.lookup (point k pk mu ρ) =
    if some ρ ∈ U then c'.lookup (point k pk mu (.ofNat _ (U.idxOf (some ρ)))) else none
  fresh : ∀ mu j, U.length ≤ j → j < 2 ^ C.P.lam → c'.lookup (point k pk mu (.ofNat _ j)) = none

variable {k pk} {U : List (Option C.Key)} {c c' : Cache C.P.M}

theorem Same.push (h : Same k pk U c c') (hU : U.length < 2 ^ C.P.lam) (x) : Same k pk (U ++ [x]) c c' := by
  refine ⟨h.off, fun mu ρ => ?_, fun mu j hj => h.fresh mu j (by simp at hj; omega)⟩
  rw [h.on, List.idxOf_append]
  by_cases e : some ρ ∈ U
  · simp [e]
  · rw [ite_eq_right e, ite_eq_right e]
    split
    · next m =>
      obtain rfl : some ρ = x := by simpa [e] using m
      rw [List.idxOf_cons_self, Nat.zero_add, h.fresh mu _ (Nat.le_refl _) hU]
    · rfl

theorem Same.ask (h : Same k pk U c c') {q} (hq : ∀ mu ρ, q ≠ point k pk mu ρ) {F G}
    (hF : ∀ a d d', Same k pk U d d' → F (a, d) ≤ G (a, d')) :
    wp (ask (S := C.O) q) c F ≤ wp (ask (S := C.O) q) c' G := by
  cases e : c.lookup q with
  | some a => rw [wp_ask_hit e, wp_ask_hit ((h.off q hq).symm.trans e)]; exact hF _ _ _ h
  | none =>
    rw [wp_ask_miss e, wp_ask_miss ((h.off q hq).symm.trans e)]
    refine avg_mono fun a => hF _ _ _ ⟨fun x hx => ?_, fun mu ρ => ?_, fun mu j h1 h2 => ?_⟩
    · simp only [List.lookup_cons, h.off x hx]
    · simp only [lookup_cons_ne (hq _ _).symm, h.on]
    · rw [lookup_cons_ne (hq _ _).symm, h.fresh mu j h1 h2]

theorem Same.quiet {p : Prog C.O α} (hp : p.AtMost (hasTag .H3) 0) (h : Same k pk U c c') {F G}
    (hF : ∀ a d d', Same k pk U d d' → F (a, d) ≤ G (a, d')) : wp p c F ≤ wp p c' G := by
  induction p generalizing c c' with
  | pure a => exact hF _ _ _ h
  | unif n g ih => rw [wp_unif, wp_unif]; exact avg_mono fun i => ih i (hp i) h
  | query q g ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hp
    have e : ¬ hasTag .H3 q = true := fun e => by cases h1 e
    change wp ((Prog.ask (S := C.O) q).bind g) c _ ≤ wp ((Prog.ask (S := C.O) q).bind g) c' _
    rw [wp_bind, wp_bind]
    exact h.ask (by rintro mu ρ rfl; exact e rfl) fun a d d' hd => ih a (by simpa [e] using h2 a) hd

theorem Same.owner (h : Same k pk U c c') (hU : U.length ≤ 2 ^ C.P.lam) {ρ} (hρ : some ρ ∈ U) (mu) {F G}
    (hF : ∀ a d d', Same k pk U d d' → F (a, d) ≤ G (a, d')) :
    wp (Prog.ask (S := C.O) (point k pk mu ρ)) c F ≤
      wp (Prog.ask (S := C.O) (point k pk mu (.ofNat _ (U.idxOf (some ρ))))) c' G := by
  have o := h.on mu ρ
  rw [ite_eq_left hρ] at o
  have lt {x} (hx : x ∈ U) : U.idxOf x < U.length := List.idxOf_lt_length_iff.2 hx
  cases e : c.lookup (point k pk mu ρ) with
  | some a => rw [wp_ask_hit e, wp_ask_hit (o.symm.trans e)]; exact hF _ _ _ h
  | none =>
    rw [wp_ask_miss e, wp_ask_miss (o.symm.trans e)]
    refine avg_mono fun a => hF _ _ _ ⟨fun x hx => ?_, fun mu' ρ' => ?_, fun mu' j h1 h2 => ?_⟩
    · rw [lookup_cons_ne (hx _ _), lookup_cons_ne (hx _ _), h.off x hx]
    · by_cases s : mu' = mu ∧ ρ' = ρ
      · rw [s.1, s.2, ite_eq_left hρ, lookup_cons_self, lookup_cons_self]
      · rw [lookup_cons_ne fun x => s (point_inj k pk x), h.on]
        split
        · next m =>
          refine (lookup_cons_ne (fun x => s ⟨(point_inj k pk x).1, ?_⟩) _ _).symm
          have i := ofNat_inj (by have := lt m; omega) (by have := lt hρ; omega) (point_inj k pk x).2
          have a1 := List.getElem_idxOf (lt m)
          have a2 := List.getElem_idxOf (lt hρ)
          simp only [i] at a1
          exact Option.some.inj (a1.symm.trans a2)
        · rfl
    · rw [lookup_cons_ne, h.fresh mu' j h1 h2]
      intro x
      have := ofNat_inj h2 (by have := lt hρ; omega) (point_inj k pk x).2
      have := lt hρ
      omega

theorem Same.run (h : Same k pk U c c') (hU : U.length < 2 ^ C.P.lam) (mu) {F : C.Ans → Rat} {G}
    (hF : ∀ a d', Same k pk (U ++ [none]) c d' → F a ≤ G (a, d')) :
    avg F ≤ wp (Prog.ask (S := C.O) (point k pk mu (.ofNat _ U.length))) c' G := by
  rw [wp_ask_miss (h.fresh mu _ (Nat.le_refl _) hU)]
  refine avg_mono fun a => hF _ _ ⟨fun x hx => ?_, fun mu' ρ => ?_, fun mu' j h1 h2 => ?_⟩
  · rw [lookup_cons_ne (hx _ _), h.off x hx]
  · rw [h.on, List.idxOf_append]
    by_cases e : some ρ ∈ U
    · have := List.idxOf_lt_length_iff.2 e
      rw [ite_eq_left e, ite_eq_left e, ite_eq_left (List.mem_append_left _ e), lookup_cons_ne]
      intro x
      have := ofNat_inj (by omega) hU (point_inj k pk x).2
      omega
    · rw [ite_eq_right e, ite_eq_right (by simpa using e)]
  · simp only [List.length_append, List.length_singleton] at h1
    rw [lookup_cons_ne, h.fresh mu' j (by omega) h2]
    intro x
    have := ofNat_inj h2 hU (point_inj k pk x).2
    omega

theorem quiet_grind (ch2 : C.Ch2) (a : List C.K) (fuel ctr : Nat) : (C.grind ch2 a fuel ctr).AtMost (hasTag .H3) 0 := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [grind]
    refine zero_then (atMost_hash ..) fun _ => ?_
    split
    · trivial
    · exact ih _

theorem quiet_signWith (k pk mu t) : (signWith C k pk mu t).AtMost (hasTag .H3) 0 := by
  unfold signWith
  generalize 2 ^ 32 = fuel
  simp only [bind_eq, pure_eq]
  refine zero_then (atMost_hash ..) fun _ => zero_then (atMost_uhash _) fun _ => zero_then (atMost_hashComs _) fun _ =>
    zero_then ?_ fun _ => zero_then (atMost_hash ..) fun _ => zero_then (atMost_hash ..) fun _ => (quiet_grind ..).map _
  exact atMost_mapList (n := 0) fun _ _ => zero_then (atMost_hash ..) fun _ => (atMost_hash ..).map _

/-! ## The two ways to answer the simulator -/

variable (k pk)
attribute [local irreducible] Ctx.sign signWith

abbrev Both (C : Ctx) := Book C × List (Bits × Option (Signature C.P))

def ideal : Handler (SimSig C) C.O Log := fun q l =>
  (record C (fun q => Prog.ask (S := PrfSig C) (.ro q)) (prfSign C k pk) q l).lift (world C false)

def real : Handler (SimSig C) C.O (Both C) := comp (relabel C pk) (C.realOracles k pk)

def after (s : Both C) (msg : Bits) (x : Option C.Key) (σ : Option (Signature C.P)) : Both C :=
  ({ s.1 with calls := s.1.calls ++ [x], log := (msg, σ.map Signature.toBits) :: s.1.log }, (msg, σ) :: s.2)

theorem ideal_ro (q l) : ideal k pk (.ro q) l = (Prog.ask (S := C.O) q).bind fun a => .pure (a, l) := rfl

theorem ideal_run (msg l) : ideal k pk (.sign true msg) l = (C.digest pk msg).bind fun mu => (bits _).bind fun t =>
    (signWith C k pk mu t).bind fun o => .pure (o.2.map Signature.toBits, (msg, o.2.map Signature.toBits) :: l) := by
  have e (x) : lift (α := Coins C) (world C false) (Prog.ask (S := PrfSig C) (.prf x)) = bits _ :=
    lift_ask (S := PrfSig C) (world C false) (.prf x)
  simp only [ideal, record, prfSign, bind_eq, pure_eq, lift_bind, lift_inPrf, e, lift_pure, bind_assoc', pure_bind']

theorem ideal_owner (msg l) : ideal k pk (.sign false msg) l = (bits _).bind fun ρ => (C.sign k pk msg ρ).bind fun σ =>
    .pure (σ.map Signature.toBits, (msg, σ.map Signature.toBits) :: l) := by
  simp only [ideal, record, prfSign, signBits, pickRho, bind_eq, pure_eq, lift_bind, lift_inPrf, lift_pure, bind_assoc', pure_bind',
    Bool.false_eq_true, ite_false]

theorem real_ro (q s) : real k pk (.ro q) s = (Prog.ask (S := C.O) q).bind fun a =>
    .pure (a, ({ s.1 with key := s.1.key.or (keyIn C pk q) }, s.2)) := rfl

theorem ask_sign {β} (msg ρ s) (g : Option (Signature C.P) × _ → Prog C.O β) :
    ((Prog.ask (S := C.AdvSig) (.sign msg ρ)).simulate (C.realOracles k pk) s).bind g =
      (C.sign k pk msg ρ).bind fun σ => g (σ, (msg, σ) :: s) :=
  (congrArg (·.bind g) (simulate_ask (S := C.AdvSig) _ (.sign msg ρ) s)).trans (bind_assoc' ..)

theorem real_run (msg s) : real k pk (.sign true msg) s = (C.sign k pk msg (.ofNat _ s.1.calls.length)).bind fun σ =>
    .pure (σ.map Signature.toBits, after s msg none σ) := by
  simp only [real, comp, relabel, bind_eq, pure_eq, ite_true, pure_bind', simulate_bind, simulate_pure, bind_assoc', after]
  exact ask_sign ..

theorem real_owner (msg s) : real k pk (.sign false msg) s = (bits _).bind fun ρ =>
    (C.sign k pk msg (.ofNat _ (s.1.calls.idxOf (some ρ)))).bind fun σ => .pure (σ.map Signature.toBits, after s msg (some ρ) σ) := by
  simp only [real, comp, relabel, map_eq_pure_bind, bind_eq, pure_eq, Bool.false_eq_true, ite_false, pure_bind', simulate_bind,
    simulate_pure, simulate_bits, bind_assoc', after]
  exact congrArg (Prog.bind _) (funext fun _ => ask_sign ..)

/-- The reduction's log is the game's, and its key is valid. -/
def Kept (s : Both C) : Prop := s.1.log = encSigned s.2 ∧ ∀ k', s.1.key = some k' → C.validKey pk k' = true

def Found (s : Both C) : Prop := Kept pk s ∧ s.1.key ≠ none

variable {k pk}

theorem Kept.ro {s : Both C} (h : Kept pk s) (q) : Kept pk ({ s.1 with key := s.1.key.or (keyIn C pk q) }, s.2) := by
  refine ⟨h.1, fun k' e => ?_⟩
  rcases Option.or_eq_some_iff.1 e with e | ⟨_, e⟩
  · exact h.2 k' e
  · simp only [keyIn] at e
    split at e
    · next v => cases e; exact v.2
    · cases e

theorem Kept.after {s : Both C} (h : Kept pk s) (msg x σ) : Kept pk (after s msg x σ) :=
  ⟨congrArg (List.cons _) h.1, h.2⟩

theorem found_stays (S : Prog (SimSig C) α) {s} (h : Found pk s) : All (fun r => Found pk r.2) (S.simulate (real k pk) s) := by
  refine all_simulate (fun q s h => ?_) S h
  rcases q with q | ⟨_ | _, msg⟩
  · rw [real_ro]
    exact all_bind.2 (all_of_forall (fun _ => ⟨h.1.ro q, fun e => h.2 (Option.or_eq_none_iff.1 e).1⟩) _)
  · rw [real_owner]
    exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => ⟨h.1.after .., h.2⟩) _)) _)
  · rw [real_run]
    exact all_bind.2 (all_of_forall (fun _ => ⟨h.1.after .., h.2⟩) _)

theorem keyIn_point (hk : C.validKey pk k = true) (mu ρ) : keyIn C pk (point k pk mu ρ) = some k := by
  have e : ofBits C.P.lam ((point k pk mu ρ).inp.drop (C.skPrefix pk.x).length) = k := by
    simp only [point, zH3, List.append_assoc, List.drop_left, ofBits_toBits_append]
  simp only [keyIn, e, hk, and_true]
  exact ite_eq_left rfl

theorem wp_hash3 (mu ρ n) (c : Cache C.P.M) (f) : wp (C.hash .H3 (C.zH3 pk.x k mu ρ) n) c f =
    wp (Prog.ask (S := C.O) (point k pk mu ρ)) c fun r => f (r.1.setWidth n, r.2) := by
  rw [Ctx.hash, wp_bind]; rfl

theorem until_found (hP : ParamsOK C.P) (hk : C.validKey pk k = true) {F : (α × Log) × Cache C.P.M → Rat} {G : (α × Both C) × Cache C.P.M → Rat}
    (h1 : ∀ r, F r ≤ 1) (hb : ∀ r, Found pk r.1.2 → 1 ≤ G r)
    (hg : ∀ x s d d', Kept pk s → s.1.key = none → Same k pk s.1.calls d d' → F ((x, s.1.log), d) ≤ G ((x, s), d'))
    (S : Prog (SimSig C) α) {n} (hS : S.AtMost (counted true) n) {s : Both C} (hs : Kept pk s) (h : Same k pk s.1.calls c c')
    (hn : s.1.calls.length + n ≤ 2 ^ C.P.lam) :
    wp (S.simulate (ideal k pk) s.1.log) c F ≤ wp (S.simulate (real k pk) s) c' G := by
  have bad (S : Prog (SimSig C) α) (s : Both C) (hs : Found pk s) (c') : 1 ≤ wp (S.simulate (real k pk) s) c' G :=
    le_expect_on ((found_stays S hs).simulate _ _) hb
  induction S generalizing s n c c' with
  | pure a =>
    by_cases e : s.1.key = none
    · exact hg _ _ _ _ hs e h
    · exact Rat.le_trans (h1 _) (hb _ ⟨hs, e⟩)
  | unif m g ih => simp only [simulate_unif, wp_unif]; exact avg_mono fun i => ih i (hS i) hs h hn
  | query q g ih =>
    obtain ⟨one, rest⟩ := atMost_query.1 hS
    simp only [simulate_query, wp_bind]
    rcases q with q | ⟨_ | _, msg⟩
    · simp only [ideal_ro, real_ro, wp_bind, wp_pure]
      by_cases e : ∀ mu ρ, q ≠ point k pk mu ρ
      · exact h.ask e fun a d d' hd => ih a (s := ({ s.1 with key := s.1.key.or (keyIn C pk q) }, s.2)) (rest a) (hs.ro q) hd hn
      · obtain ⟨mu, ρ, rfl⟩ : ∃ mu ρ, q = point k pk mu ρ := by simpa using e
        refine Rat.le_trans (wp_le _ _ fun _ => wp_le _ _ h1) ?_
        rw [← wp_const (Prog.ask (S := C.O) (point k pk mu ρ)) c' 1]
        exact wp_mono _ _ fun r => bad _ _ ⟨hs.ro _, by simp [keyIn_point hk]⟩ _
    · have := one rfl
      simp only [ideal_owner, real_owner, sign_eq, wp_bind, wp_pure, wp_bits, wp_hash3]
      refine avg_mono fun ρ => ?_
      have i : s.1.calls.idxOf (some ρ) = (s.1.calls ++ [some ρ]).idxOf (some ρ) := by
        rw [List.idxOf_append]; split
        · rfl
        · next m => rw [List.idxOf_cons_self, Nat.zero_add, List.idxOf_eq_length m]
      rw [i]
      refine (h.push (by omega) (some ρ)).quiet (atMost_hash ..) fun mu d d' hd => ?_
      refine hd.owner (by simp; omega) (by simp) mu fun a d d' hd => hd.quiet (quiet_signWith ..) fun o d d' hd => ?_
      exact ih _ (s := after s msg (some ρ) o.2) (rest _) (hs.after ..) hd (by simp [after, counted]; omega)
    · have := one rfl
      simp only [ideal_run, real_run, sign_eq, wp_bind, wp_pure, wp_bits, wp_hash3]
      refine h.quiet (atMost_hash ..) fun mu d d' hd => ?_
      rw [← Reg.setWidth (m := C.P.M) (n := C.P.lam + 128) (by unfold Params.M; have := hP.lam_ge; omega)]
      refine hd.run (by omega) mu fun a d' hd => hd.quiet (quiet_signWith ..) fun o d d' hd => ?_
      exact ih _ (s := after s msg none o.2) (rest _) (hs.after ..) hd (by simp [after, counted]; omega)

/-! ## The end of the game -/

def wins (strong : Bool) (out : Bits × Signature C.P) (l : List (Bits × Option (Signature C.P))) : Bool :=
  if strong then !l.contains (out.1, some out.2) else !(l.map (·.1)).contains out.1

def cma (C : Ctx) (strong : Bool) (B : C.Forger) : Prog C.O Bool :=
  C.keyGen.bind fun kp => ((B kp.2).simulate (C.realOracles kp.1 kp.2) []).bind fun r =>
    (C.verify kp.2 r.1.1 r.1.2).bind fun ok => .pure (ok && wins strong r.1 r.2)

theorem cma_adv (strong) (B : C.Forger) : probROM (cma C strong B) = if strong then C.advSUF B else C.advEUF B := by
  cases strong <;> rfl

theorem sim_local (p : Prog C.O α) (s) :
    (p.lift (S := C.O) fun q => Prog.ask (S := C.AdvSig) (.ro q)).simulate (C.realOracles k pk) s = p.bind fun o => .pure (o, s) := by
  induction p with
  | pure a => rfl
  | unif n g ih => simp only [lift_unif, simulate_unif, unif_bind, ih]
  | query q g ih =>
    show Prog.query q _ = Prog.query q _
    congr 1; funext r; exact ih r

theorem longer {β} (l : List (Bits × β)) : false :: l.flatMap (·.1) ∉ l.map (·.1) := by
  intro h
  obtain ⟨e, he, h⟩ := List.mem_map.1 h
  have := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := (·.1)) he)).length_le
  rw [h, ← List.flatMap_def, List.length_cons] at this
  omega

noncomputable def score (strong : Bool) (r : ((Bits × Signature C.P) × List (Bits × Option (Signature C.P))) × Cache C.P.M) : Rat :=
  wp (C.verify pk r.1.1.1 r.1.1.2) r.2 fun v => ind ((v.1 && wins strong r.1.1 r.1.2) = true) + ind (C.Jammed (10 * C.P.lam + 64) v.2)

theorem score_nonneg (strong r) : 0 ≤ score (pk := pk) strong r :=
  wp_nonneg _ _ fun _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)

theorem found_wins (hC : C.OK) (strong out) {s : Both C} (h : Found pk s) (c) :
    1 ≤ wp ((conclude C pk out s.1).simulate (C.realOracles k pk) s.2) c (score (pk := pk) strong) := by
  obtain ⟨k', e⟩ := Option.ne_none_iff_exists'.1 h.2
  have new : false :: s.1.log.flatMap (·.1) ∉ s.2.map (·.1) := by
    have := longer s.1.log
    rwa [show s.1.log.map (·.1) = s.2.map (·.1) by rw [h.1.1, encSigned, List.map_map]; rfl] at this
  simp only [conclude, e, bind_eq, pure_eq, simulate_bind, sim_local, simulate_pure, wp_bind, wp_pure]
  generalize false :: s.1.log.flatMap (·.1) = msg at new
  refine le_expect_on ((sign_then_verify hC (h.1.2 k' e) msg 0 c).and (run_evalIn (noCoin_sign k' pk msg 0) c)) ?_
  rintro ⟨_ | σ, d⟩ ⟨ok, ev⟩
  · refine le_expect_on (run_suffix _ d) fun v hv => ?_
    rw [ind_true ((jammed_of_sign ev).ext hv.2)]
    have := ind_nonneg ((v.1 && wins strong (msg, (none : Option (Signature C.P)).getD (.read _ [])) s.2) = true)
    grind
  · have w : wins strong (msg, σ) s.2 = true := by
      cases strong
      · simpa [wins] using new
      · simpa [wins] using fun m => new (List.mem_map.2 ⟨_, m, rfl⟩)
    simp only [score, Option.getD_some, wp_of_evalIn (ok σ rfl), w, Bool.and_self, ind_true]
    have := ind_nonneg (C.Jammed (10 * C.P.lam + 64) d)
    grind

theorem le_add_ind (x : Rat) (p : Prop) : x ≤ x + ind p := by have := ind_nonneg p; grind

theorem same_wins (strong out) {s : Both C} (hs : Kept pk s) (e : s.1.key = none) (h : Same k pk U c c') :
    wp (forged C strong pk (pick out s.1.log) s.1.log) c (fun r => ind (r.1 = true)) ≤
      wp ((conclude C pk out s.1).simulate (C.realOracles k pk) s.2) c' (score (pk := pk) strong) := by
  simp only [conclude, e, forged, bind_eq, pure_eq, simulate_pure, wp_bind, wp_pure]
  generalize pick out s.1.log = o
  obtain ⟨m, l⟩ := o
  cases hp : Signature.parse C.P l with
  | none =>
    simp only [verifyBits, hp, wp_pure]
    rw [ind_false (by simp)]; exact score_nonneg ..
  | some σ =>
    obtain rfl := Signature.parse_eq_some.1 hp
    simp only [verifyBits, hp, Signature.read_toBits, score]
    refine h.quiet ((atMost_verify ..).mono (by simp [costVerify, costBody, costRec, tg])) fun a d d' _ => ?_
    refine Rat.le_trans (ind_mono fun w => ?_) (le_add_ind _ _)
    rw [hs.1] at w
    simp only [Bool.and_eq_true] at w ⊢
    refine ⟨w.1, ?_⟩
    have w := w.2
    cases strong
    · simpa [wins, encSigned] using w
    · simp only [wins, ite_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at w ⊢
      exact fun hm => w (List.mem_map.2 ⟨_, hm, rfl⟩)

theorem couple_at (hC : C.OK) (hk : C.validKey pk k = true) (strong) {S : Prog (SimSig C) (Bits × List Bits)} {n}
    (hS : S.AtMost (counted true) n) (hn : n ≤ 2 ^ C.P.lam) :
    (wp (S.simulate (ideal k pk) []) [] fun r => wp (forged C strong pk (pick r.1.1 r.1.2) r.1.2) r.2 fun r => ind (r.1 = true)) ≤
      wp (S.simulate (real k pk) ({}, [])) [] fun r =>
        wp ((conclude C pk r.1.1 r.1.2.1).simulate (C.realOracles k pk) r.1.2.2) r.2 (score (pk := pk) strong) := by
  refine until_found hC.params hk (s := ({}, [])) (fun _ => wp_le _ _ fun _ => ind_le_one _) (fun r h => ?_)
    (fun x s d d' hs e h => ?_) S hS ⟨rfl, nofun⟩ ⟨fun _ _ => rfl, fun _ _ => (ite_eq_right List.not_mem_nil).symm, fun _ _ _ _ => rfl⟩
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hn)
  · exact found_wins hC strong _ h _
  · exact same_wins strong x hs e h

theorem couple {G : Group} (corrupt : List G.Party) (hC : G.C.OK) (strong : Bool) (A : Forger G) {qs}
    (hA : ∀ pk x, (A pk x).AtMost Call.isRunOrSign qs) (hq : qs ≤ 2 ^ G.C.P.lam) :
    probROM ((experiment corrupt strong A).lift (world G.C false)) ≤
      (if strong then G.C.advSUF (romReduction corrupt A) else G.C.advEUF (romReduction corrupt A))
        + 2 ^ (10 * G.C.P.lam + 64) * (1 - G.C.padm) ^ 2 ^ 32 := by
  rw [← cma_adv]
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (wp_jammed (cma G.C strong (romReduction corrupt A)) _))
  rw [probROM_eq, probROM_eq, ← wp_add]
  simp only [experiment, cma, romReduction, bind_eq, lift_bind, lift_inPrf, lift_simulate, simulate_bind, simulate_simulate,
    wp_bind, wp_pure, wp_keyGen]
  refine expect_mono_on keyGen_valid fun kp hk => ?_
  have := couple_at hC hk strong (simulated_count corrupt true (fun _ => rfl) (fun _ _ _ => rfl) hA kp.2) hq
  unfold ideal real score at this
  exact this

end Faest.Unmodified
