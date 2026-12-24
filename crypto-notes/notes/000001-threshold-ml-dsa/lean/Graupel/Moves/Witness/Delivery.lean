import Graupel.Adaptive.Keys.Proof.Ranged
import Graupel.Moves.Witness.DeliveryRun
/-! # The last committee signs, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold Graupel.Proof
open Graupel.Control (Sure May sure_map sure_bind sure_all sure_skip sure_each chance_pos)
open Graupel.Adaptive.After.Control (Keyed)
open Graupel.Live (Record Lucky random_le fixed_le fixed_one fixed_zero)
open Graupel.Reshare.AfterKeygen (dealing)
open Graupel.Reshare.AfterKeygen.Control (offsets)
open Graupel.Reshare.Control (Rings Matched Opened shares inner sure_rings)
open Graupel.Tamper (above mm bm)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type} {g : (z : Query kem.CT) → z.Ans}
  {C : Finset (Seat L)} {c : S.Choice} {d : Change} {l : List (Leg L)} {t : Task} {I : Finset Attempt} {msg : Bytes}
set_option maxRecDepth 100000

/-! ## Keys on which a phase misses its plaintext -/
section
open Graupel.Proof.Actual Graupel.Proof.Two Graupel.Proof.Two.Actual Graupel.Reshare.Range Real
theorem exact_short {T N} {κ : Keys} (h : Two.Actual.Drawn κ.below) (light : ∀ k, ∑ i, κ.g k i ^ 2 ≤ 729) (short : Short κ) (right : E.Right κ) :
    Two.Up.Setup.Exact (Graupel.setup E T N ∅) κ.below :=
  Tamper.exact_short h short.2.2.2.1 light (fun r => Adaptive.After.centred_short (short.2.2.2.2.2 r))
    (fun j => ⟨(right.promises j).cert, (right.promises j).const⟩) right.products
/-- Some draw and change pass the test on errors, and a phase misses its plaintext. -/
def Inexact (S : Source) (E : Evaluator) (T N : ℕ) (κ : Keys) : Prop := ∃ c, ∃ y ∈ (S.draw c κ).support, ∃ d : Change,
  Short (d.moved (withParts κ y)) ∧ ¬ Two.Up.Setup.Exact (Graupel.setup E T N ∅) (d.moved (withParts κ y)).below
attribute [local irreducible] Tamper.Short
theorem inexact_rare {T N ε} (pos : 0 ≤ ε) (right : Adaptive.After.Right S E ε) :
    keyGenDist.toOuterMeasure {κ | Inexact S E T N κ} ≤ .ofReal (ε + 2 ^ (-193 : ℝ)) := by
  have up (B : Keys → Prop) : keyGenDist.toOuterMeasure {κ | B κ} = Range.chance (Two.Actual.keys engine) fun κ => B (above κ) := by
    rw [← keyGenLaw_below, Range.chance, PMF.toOuterMeasure_map_apply]; rfl
  have none : Range.chance rowsOk.noise (fun _ => False) = 0 := by simp [Range.chance]
  rw [Adaptive.After.Right, up] at right
  rw [up]
  refine (keys_le (F := fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729) (G := fun _ => False) fun κ h ⟨c, y, m, d, pass, bad⟩ => ?_).trans
    ((add_le_add right (add_le_add (lanes_long.trans (two_le (b := -193) (by norm_num))) none.le)).trans ?_)
  · by_contra! no
    exact bad (exact_short h no.2.1 pass (no.1 c y m d pass))
  · rw [add_zero, ← ENNReal.ofReal_add pos (by positivity)]
end

/-! ## The two runs side by side -/
attribute [local irreducible] rings Tamper.Short
instance (z : Query kem.CT) : Countable z.Ans := by
  rcases z with z | ⟨_, x⟩
  · exact inferInstanceAs (Countable z.Ans)
  cases x <;> first | infer_instance | (rename_i d _; cases d <;> infer_instance)
variable (C c d) in
/-- The set-up, the choice and the change, and then q on the listed keys, the changed keys and the state at the change. -/
def after (q : Rings L kem → Keys → Conf F → Prog (Query kem.CT) Query.Ans β) : Prog (Query kem.CT) Query.Ans β :=
  closed (rings L kem) >>= fun k => hashes keyGen >>= fun κ => sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a => sample (S.draw c κ) >>= fun z =>
    q k (d.moved (withParts κ z)) (changed F d (withParts κ z).table (shares κ a) (fell C.toList (opening F k κ (shares κ a))))
theorem played_after {test} (p : Given L kem → Player F α) (win : Keys → α → Conf F → Prog (Query kem.CT) Query.Ans β) :
    (played F S test (around F S C c d p) >>= fun r => win r.2.κ r.1 r.2.g) =
      after C c d fun k κ w => (p (κ.table, k.1)).serve (model F).answer w >>= fun u => win κ u.1 u.2 := by
  have e : (dealing L).via (fun z => call (R := Query.Ans) (.inl (.inl z))) = hashes keyGen >>= fun κ => sample (unif _) >>= fun a =>
      (pure (κ, shares κ a) : Prog (Query kem.CT) Query.Ans _) := via_bind ..
  have drop (κ) (q : Player F α) (w) := serve_abs (h := noting test κ) (h' := (model F).answer) Prod.fst
    (fun _ _ => (mm ..).trans (id_map' _)) q (w, [], [])
  simp only [played_game, game, e, after, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, bm]
  iterate 4 refine bind_congr fun _ => ?_
  exact Eq.symm ((congrArg (· >>= _) (drop _ _ _).symm).trans (bm ..))
theorem luck_eq : luck F S C c d l t I msg = (Env.random Query.law).Pr (after C c d fun k κ w =>
    (movedFirst F d l t I msg (κ.table, k.1)).serve (model F).answer w >>= fun u =>
      (fun ok => Short κ ∧ ∃ a, ok a) <$> each 56 fun a => luckyAt F κ u.1 a t (stop l) u.2) :=
  congrArg (Env.random Query.law).Pr (played_after (movedFirst F d l t I msg) fun κ x w => (fun ok => Short κ ∧ ∃ a, ok a) <$> each 56 fun a => luckyAt F κ x a t (stop l) w)
theorem delivery_eq : delivery F S C c d l t I msg = (Env.random Query.law).Pr (after C c d fun k κ w =>
    (movedFirst F d l t I msg (κ.table, k.1)).serve (model F).answer w >>= fun u =>
      (lifted F (Reshare.Control.carried F (stop l) (Live.lastRound F.base _ _ κ.table.pk t u.1))).serve (model F).answer u.2 >>= fun r =>
        hashes ((fun ok => ∃ a, ok a) <$> each 56 fun a => (r.1 a).elim (pure False) (accepts (fun x => call (Oracle.H x)) 55 κ.table.pk msg))) := by
  refine congrArg (Env.random Query.law).Pr ((played_after (fun y => movedFirst F d l t I msg y >>= fun x => lifted F
    (Reshare.Control.carried F (stop l) (Live.lastRound F.base _ _ y.1.pk t x))) fun κ (σ : ByAttempt Sig) _ => hashes ((fun ok => ∃ a, ok a) <$> each 56 fun a =>
    (σ a).elim (pure False) (accepts (fun x => call (Oracle.H x)) 55 κ.table.pk msg))).trans ?_)
  simp only [serve_seq, LawfulMonad.bind_assoc]
theorem sure_luck {κ x w} : Sure g ((fun ok => Short κ ∧ ∃ a, ok a) <$> each 56 fun a => luckyAt F κ x a t (stop l) w)
    (· ↔ Short κ ∧ ∃ a, Lucky (under F g).base (inner (oraOf g)) κ t x (signers F _ (stop l) w) a) :=
  sure_map.2 ((sure_each fun a => sure_luckyAt x a).mono fun _ u => and_congr_right fun _ => exists_congr u)
theorem sure_matched (h : Opened kem) : Sure g (closed (rings L kem)) Matched := by
  have := Sure.via (g' := g) (r := fun z => call (R := Query.Ans) (.inl z)) (fun _ => rfl) (sure_rings (L := L) (g := oraOf g) h)
  rwa [via_via, show (fun x : Empty => _) = _ from funext (·.elim)] at this
theorem sure_keyed : Sure g (hashes keyGen) Keyed :=
  Sure.via (g := fun z => g (.inl (.inl z))) (fun _ => rfl) fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨hs, rfl⟩
theorem plays_movedFirst {k κ a b w} (h : Changed C d k κ a w) (sized : Sized L) (m : Matched k) (aligned : d.shares = offsets L b)
    (short : Short (d.moved κ)) (path : Path C 0 l) (len : l.length ≤ 512) (few : ∀ r, Visits l r → #{j | (r, j) ∈ fallen C l} < L.t r)
    (signs : Signs C l t I) : Plays g (movedFirst F d l t I msg ((d.moved κ).table, k.1)) w (Opened' g (d.moved κ) (stop l) t I msg) :=
  Plays.bind (Sure.and (plays_toured h sized m aligned short path len few) (plays_sound h.sound)) fun _ ⟨⟨_, u⟩, sound⟩ =>
    plays_first (κ := d.moved κ) (y := ((d.moved κ).table, k.1)) u sound (by omega) sized signs.1 (fun i v => have o := signs.2.1 i v
      ⟨o.1, fun x => o.2 (mem_union_left _ x), o.2⟩) signs.2.2.1 signs.2.2.2
theorem delivers : Delivers := fun E L kem F S C c d _ l sized opened aligned path len few t I msg ε signs pos alike premise => by
  have right : Adaptive.After.Right S E ε := by
    rcases premise with ⟨rfl, h⟩ | ⟨rfl, h⟩
    exacts [Adaptive.After.premises.1 E ε h, Adaptive.After.premises.2 E ε h]
  let bad := Inexact S E (L.t (stop l)) (L.n (stop l))
  let keys : Prog (Query kem.CT) Query.Ans Prop := closed (rings L kem) >>= fun _ => hashes keyGen >>= fun κ => pure (bad κ)
  have one : luck F S C c d l t I msg ≤ delivery F S C c d l t I msg + (Env.random Query.law).Pr keys := by
    rw [luck_eq, delivery_eq]
    refine random_le _ fun g => fixed_le ((sure_matched opened).mono fun k m => fixed_le (sure_keyed.mono fun κ key => ?_))
    by_cases no : bad κ
    · rw [fixed_one (p := pure (bad κ)) no]; exact (PMF.coe_le_one ..).trans le_add_self
    have drop {γ : Type} {p : Prog (Query kem.CT) Query.Ans γ} {f f' : γ → Prog (Query kem.CT) Query.Ans Prop} {x}
        (h : Sure g p fun a => fixed g (f a) True ≤ fixed g (f' a) True) : fixed g (p >>= f) True ≤ fixed g (p >>= f') True + x :=
      (fixed_le (f'' := fun _ => pure False) (h.mono fun _ u => u.trans le_self_add)).trans
        (add_le_add le_rfl ((fixed_zero (sure_skip fun _ => id)).trans_le zero_le))
    refine drop (sure_all _ fun a => (drop (x := 0) fun z mz => ?_).trans_eq (add_zero _))
    by_cases short : Short (d.moved (withParts κ z))
    swap; · exact (fixed_zero (sure_skip fun _ => sure_luck.mono fun _ u v => short (u.1 v).1)).trans_le zero_le
    refine (drop (x := 0) (Sure.mono (plays_movedFirst (changed_fell C d k κ z a) sized m aligned short path len few signs)
      fun ⟨x, w⟩ u => ?_)).trans_eq (add_zero _)
    by_cases luck : ∃ a, Lucky (under F g).base (inner (oraOf g)) (d.moved (withParts κ z)) t x (signers F _ (stop l) w) a
    swap; · exact (fixed_zero (sure_luck.mono fun _ u v => luck (u.1 v).2)).trans_le zero_le
    obtain ⟨_, luck⟩ := luck
    exact (PMF.coe_le_one ..).trans_eq (fixed_one (sure_bind.2 (plays_last u sized signs.1 (fun i v => (signs.2.1 i v).1)
      (not_not.1 fun n => no ⟨c, z, mz, d, short, n⟩) alike key.2 luck))).symm
  have two : (Env.random Query.law).Pr keys ≤ ε + 2 ^ (-193 : ℝ) := by
    have skip {γ : Type} (p : Closed γ) (q : Prog (Query kem.CT) Query.Ans Prop) (t) :
        lazy Query.law (closed p >>= fun _ => q) t = lazy Query.law q t := by
      induction p with
      | ret => rfl
      | draw d _ ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_const ..)
      | ask e => exact e.elim
    have e : lazy Query.law (hashes (kem := kem) keyGen) (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Query.law
      (fun z => .inl (.inl z)) (fun _ v => v) keyGen (fun _ _ e => Sum.inl.inj (Sum.inl.inj e)) fun _ => PMF.map_id _
    rw [Env.Pr, Graupel.Out.law_random, skip, bind_pure_comp, lazy_map, e, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (MeasureTheory.measure_mono (t := {κ | bad κ}) fun _ => of_eq_true)
      (inexact_rare pos right))
  linarith

/-! ## An example -/
section
open Graupel.Live Graupel.Proof.Plan.Wit
attribute [local semireducible] Tamper.Short
/-- The dealer can draw the key 0 with the seed of the example, short seed values and no errors. -/
theorem short_keys (o) : ∃ κ, May (Live.answers o) keyGen (· = κ) ∧ κ.table.ρ = 0 ∧ κ.table.A = 0 ∧ κ.table.t = 0 ∧ κ.s = 0 ∧
    κ.Γ = 0 ∧ seedOf κ.sk = seed ∧ Short κ ∧ ∀ T N, Two.Up.Setup.Exact (Graupel.setup inClear T N ∅) κ.below := by
  obtain ⟨S, hS⟩ := (partsOf sparseTernary).support_nonempty
  obtain ⟨v, hv⟩ := Rows.slots_held.2.2.1 S seed
  have char : ((769 : ℤ) : FieldP2) = 0 := QuadraticAlgebra.ext
    ((QuadraticAlgebra.re_intCast _).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 dvd_rfl)) (QuadraticAlgebra.im_intCast _)
  let x : SkSecret := (S, fun b a k => v b a k % 769)
  have slot (j t) (w : Parts) : slotValue j t (fun a k => w a k % 769) = slotValue j t w := by
    simp only [slotValue, partsValue, zsmul_eq_mul, Int.emod_def, Int.cast_sub, Int.cast_mul, char, zero_mul, sub_zero]
  have key : seedOf x = seed := Eq.trans (funext₃ fun b r a => congrArg FieldP2.toSlot (slot ..)) hv
  have hx : x ∈ rowsSk.secret.support := (PMF.mem_support_bind_iff ..).2 ⟨S, hS, (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ =>
    mem_each fun _ => mem_each fun _ => Actual.Wit.gauss_mem (by norm_num) _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  have law : 0 ∈ (coefficientsOf (gauss 4.53)).support := mem_each fun _ => Actual.Wit.gauss_mem (by norm_num) _
  have rows (l : List Row) : (fun _ => RingSk.reduce _ (RingSk.element 0)) ∈ (rowErrors l).support :=
    (PMF.mem_support_map_iff ..).2 ⟨0, mem_each fun i => by
      unfold Row.error; split
      exacts [(PMF.mem_support_pure_iff ..).2 rfl, mem_each fun _ => law], rfl⟩
  have ok : ((fun _ => RingSk.reduce _ (RingSk.element 0), ringElement 0, fun _ => ringElement 0, fun _ => LockRing.element 0) : rowsOk.R) ∈
      rowsOk.noise.support := (PMF.mem_support_bind_iff ..).2 ⟨_, rows _, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_bind_iff ..).2
    ⟨0, law, (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ => (PMF.mem_support_map_iff ..).2 ⟨0, law, rfl⟩, (PMF.mem_support_bind_iff ..).2
      ⟨_, mem_each fun _ => (PMF.mem_support_map_iff ..).2 ⟨0, law, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  have hD : 0 ∈ Lock.secrets.support := mem_each fun _ => Two.Actual.Wit.lane_mem fun _ => .inl rfl
  have hy : 0 ∈ rowsOk.secret.support := mem_each fun _ => Two.Actual.Wit.trit_mem (.inl rfl)
  have may := may_keyGen (Live.answers o) 0 0 zero_keyed zero_rounded hD hx hy ((PMF.mem_support_map_iff ..).2 ⟨_, rows _, rfl⟩)
    ((PMF.mem_support_map_iff ..).2 ⟨_, ok, rfl⟩)
  generalize hκ : Keys.mk .. = κ at may
  have short : Short κ := by
    have back {R : Type} [CommRing R] (a e m : R) : -a + e + m + a - m = e := by ring
    have none (l) : Tamper.ShortRows l fun _ => RingSk.reduce _ (RingSk.element 0) := fun _ => ⟨0, by simp [Tamper.NormLe], fun _ => rfl, rfl⟩
    subst hκ
    unfold Tamper.Short
    dsimp only
    rw [back, back]
    refine ⟨none _, fun b => (sum_le_card_nsmul _ _ (15360 * 769 ^ 2) fun i _ => (sum_le_card_nsmul _ _ (769 ^ 2) fun k _ => ?_).trans
      (by simp)).trans (by simp), none _, ⟨0, by simp, rfl⟩, fun _ => ⟨0, by simp, rfl⟩, fun _ => ⟨0, by simp, rfl⟩⟩
    exact pow_le_pow_left₀ (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num)).le 2
  subst hκ
  exact ⟨_, may, rfl, rfl, (congrArg₂ (· + ·) (Live.app_zero _) Live.modq_zero).trans (add_zero _), rfl, rfl, key, short, fun _ _ =>
    exact_short ⟨zero_keyed, hD, hy⟩ (fun _ => by simp) short (inClear_right key rfl rfl)⟩
end
theorem delivered : Delivered := by
  obtain ⟨o, ho⟩ := Sign.cok_chal.1
  obtain ⟨κ, draw, eρ, eA, et, es, eΓ, seeded, short, exact⟩ := short_keys o
  let toy : Kem := ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  have opened : Opened toy := fun _ _ _ => rfl
  refine ⟨Live.inClear, toy, ?_, Live.inClear_alike, opened, fun L => ⟨⟨0, fun _ x => x.dist.support_nonempty.some⟩,
    fun C d b l t I msg sized still aligned path len few signs => ?_⟩⟩
  · refine le_trans (MeasureTheory.measure_mono (t := (fun κ : Keys => κ.table.ρ) ⁻¹' {0}) fun κ ⟨d, _, bad⟩ => by_contra fun ne =>
      bad ⟨fun _ _ p => (ne p.1).elim, fun _ _ _ _ p => (ne p.1).elim, fun _ _ _ _ _ _ p => (ne p.1).elim⟩) ?_
    rw [← PMF.toOuterMeasure_map_apply, Live.rho_law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      Real.rpow_neg zero_le_two, ENNReal.ofReal_inv_of_pos (by positivity), show (256 : ℝ) = (256 : ℕ) by norm_num, Real.rpow_natCast,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show 256 ^ 32 = 2 ^ 256 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat]
  generalize hF : Prims.mk .. = F
  let g : (z : Query toy.CT) → z.Ans
    | .inl (.inl z) => Live.answers o z
    | .inr (k, .base x) => (Live.silentPrimitives Live.inClear).prf k x
    | z => z.law.support_nonempty.some
  have full (z) : g z ∈ (Query.law z).support := by
    rcases z with (z | z) | ⟨_, x | _ | _ | _ | _ | _ | _ | _⟩
    any_goals exact Set.Nonempty.some_mem _
    · exact Graupel.Control.law_full (Live.answers o) z
    · rcases x with ⟨_, _, _ | _, _⟩ | _ | ⟨_, _, _ | _, _⟩ <;> exact PMF.mem_support_uniformOfFintype _
  have same : (under F g).base = Live.silentPrimitives Live.inClear := by subst hF; rfl
  have scene {G hd T N} (e : G = Live.silentPrimitives Live.inClear) (s : Live.Scene Live.inClear) (hκ : s.κ = κ) (hα : s.α = Live.streams)
      (formed : s.Formed (Live.named G hd) T N) : s.Accepted ∧ s.Quiet G ∧ s.Fits G := by
    subst e hκ
    obtain ⟨b, K, p⟩ := formed.secrets
    refine ⟨?_, Live.quiet s, Live.fits (T := T) (N := N) { s with p := fun j => { s.p j with handle := 0 } } ⟨⟨b, K, fun j m =>
      congrArg (fun p : Secrets => { p with handle := 0 }) (p j m)⟩, formed.many, formed.inside, formed.wide, formed.w⟩ (fun k m => by simp [Live.inClear]) (fun _ _ => rfl) eA et es⟩
    rw [Live.Scene.Accepted, seeded, hα, es, eΓ, Live.generate_eq]
    exact Live.accepts_plain ..
  obtain ⟨a, inside⟩ := signs.2.2.1
  have path' {f : Keys → Record × Conf F → Prog (Query toy.CT) Query.Ans Prop} (last : ∀ x w, Opened' g κ (stop l) t I msg (x, w) →
      Lucky (under F g).base (inner (oraOf g)) κ t x (signers F _ (stop l) w) a → Sure g (f κ (x, w)) id) :
      May g (after (S := dealer) C () d fun k κ w => (movedFirst F d l t I msg (κ.table, k.1)).serve (model F).answer w >>= f κ) id := by
    obtain ⟨k, m, rings⟩ := (sure_matched (L := L) (g := g) opened).may.exists
    refine rings.next ((Reshare.Control.May.via (a := Live.answers o) (fun _ => by exact rfl) draw).next ⟨0, PMF.mem_support_uniformOfFintype _, _,
      (PMF.mem_support_pure_iff ..).2 rfl, ?_⟩)
    refine Sure.may (p := Prog.serve _ _ _ >>= f (d.moved (withParts κ (Adaptive.After.parts κ)))) (sure_bind.2 ?_)
    have run := plays_movedFirst (g := g) (msg := msg) (changed_fell (F := F) C d k κ (Adaptive.After.parts κ) 0) sized m aligned
      ((still _).symm ▸ short) path len few signs
    rw [still] at run ⊢
    refine Sure.mono run fun ⟨x, w⟩ u => last x w u ?_
    obtain ⟨-, name, b, K, log, -, ⟨⟨id, fails⟩, -⟩ | ⟨view, kept, told⟩⟩ := u
    · exact (fails ⟨eρ, rfl⟩).elim
    obtain ⟨blk, s, -, ⟨id, eb⟩, made, picks⟩ := told.made a inside
    obtain ⟨y, pick⟩ : ∃ y, x.picks a = some y := by
      refine Option.isSome_iff_exists.1 ?_
      rw [show x.picks a = _ from picks, Option.isSome_map, Live.offsetOf, Option.isSome_map]
      exact Live.firstGood_some (ho ▸ Sign.cok_chal : GoodChallenge (sampleInBall o))
    obtain ⟨v', value⟩ : ∃ v', x.values a = some v' := ⟨_, by rw [told.values a, pick, Option.map_some]⟩
    obtain ⟨ks, hk⟩ : ∃ ks : Party → Graupel.Kept _, ∀ j ∈ t.signers, kept j a = some (ks j) ∧ (ks j).block = Live.inClear.eval κ.table Live.streams :=
      ⟨_, fun j m => ⟨made j m, eb⟩⟩
    obtain ⟨formed, -⟩ := told.scene' (v' := v') (α := Live.streams) signs.1 (fun j m => ⟨(signs.2.1 j m).1, notMem_empty _⟩) pick hk
    refine ⟨y, pick, v', value, ks, Live.streams, view, fun j m => ⟨(hk j m).2, _, told.run j m, ?_⟩, ?_⟩
    · dsimp only
      rw [(hk j m).1, pick]; rfl
    exact scene same _ rfl rfl formed
  obtain ⟨_, rfl, key⟩ := Live.May.meets draw (Live.sure_key (g := Live.answers o))
  exact ⟨luck_eq ▸ chance_pos _ full (path' fun _ _ _ u => sure_luck.mono fun _ v => v.2 ⟨short, a, u⟩), delivery_eq ▸ chance_pos _ full
    (path' fun _ _ h u => sure_bind.2 (plays_last h sized signs.1 (fun i v => (signs.2.1 i v).1) (exact ..) Live.inClear_alike key u))⟩
end Graupel.Reshare.Moves.Control
