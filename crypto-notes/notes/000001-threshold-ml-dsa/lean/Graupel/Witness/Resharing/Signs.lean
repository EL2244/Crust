import Graupel.Witness.Resharing.After
import Graupel.Witness.Resharing.Lift
import Graupel.Witness.Resharing.Named
open Common Graupel.Proof
/-! # Graupel across resharing: a committee with corrupt members signs after a move -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
open Graupel.Live (Record firstRounds lastRound lucky Lucky Told Failed dealtBy random_le fixed_le fixed_one fixed_zero)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans} {α β : Type}

attribute [local irreducible] rings Model.game

/-! ## The shares after a move -/
theorem low_coefficients {M : Type} [AddCommGroup M] [Module ZQ M] {T : ℕ} {f : ZQ → M} (h : Low T f) (pos : 0 < T) (most : T ≤ 128) :
    ∃ a : Fin (T - 1) → M, ∀ x, f x = f 0 + ∑ k, x ^ (k.val + 1) • a k := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  let S : Finset Party := {j | j.val < T + 1}
  let P (j : Party) : Polynomial ZQ := ∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (point k)) * Polynomial.C (Ring.inverse (point j - point k))
  have card : #S = T + 1 := card_first most
  have form (x : ZQ) : f x = ∑ i ∈ range (T + 1), x ^ i • ∑ j ∈ S, (P j).coeff i • f (point j) := by
    rw [← h S card.ge x]
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j m => ?_
    have deg : (P j).natDegree < T + 1 := (Polynomial.natDegree_prod_le ..).trans_lt ((sum_le_card_nsmul _ _ 1 fun k _ =>
      (Polynomial.natDegree_mul_C_le ..).trans (Polynomial.natDegree_X_sub_C_le _)).trans_lt (by
        rw [card_erase_of_mem m, smul_eq_mul]; omega))
    rw [← sum_smul, show basis point S x j = (P j).eval x by
      simp only [P, basis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C],
      Polynomial.eval_eq_sum_range' deg]
    simp only [mul_comm]
  refine ⟨fun k => ∑ j ∈ S, (P j).coeff (k.val + 1) • f (point j), fun x => ?_⟩
  have zero := form 0
  rw [sum_range_succ', sum_eq_zero fun i _ => by rw [zero_pow (Nat.succ_ne_zero i), zero_smul], zero_add, pow_zero] at zero
  rw [form x, sum_range_succ', pow_zero, ← zero, add_comm, sum_range]
  rfl
variable {S : Finset Party} {r : L.Place} {t : Task} {I : Finset Attempt} {msg : Bytes}
/-- After the move, the honest signers of committee r stand as the parties of a dealer's sharing of the same key. -/
theorem plays_movedFirst (h : Moved C S r t I) {k κ a} (m : Matched k) (short : Short κ ∨ ∀ z, g (.inr z) = fun _ _ => 128) :
    Plays g (movedFirst F C S r t I msg ((κ.table, k.1), shown C (start F C k κ a).state)) (start F C k κ a) fun y =>
      ∃ x a K v, let D := dealtBy (Live.named F.base (F.hash x)) (L.t r) (L.n r) κ a K
        Beside r t.signers 128 v y.2 ∧ v.state = (signersAt F r y.2).state ∧ (Failed (inner g) D t v ∨
          ∃ view kept, Told F.base (L.t r) (L.n r) (inner g) (C := ∅) D t I msg y.1 v view kept) := by
  obtain ⟨h, most, many, good, any, has⟩ := h
  refine Plays.bind (Sure.and (plays_movingL h m 0 fun s m => by simp [shown, m]) movingL_later) ?_
  rintro ⟨_, w⟩ ⟨⟨sh, u, e⟩, free⟩
  let s : Scene F := ⟨k, κ, a, S, r, u⟩
  have hold i (m : i ∈ t.signers) := e.holds h short most i (good i m).1 (good i m).2
  obtain ⟨b, poly⟩ := low_coefficients ((s.total_low' h).map (LinearMap.fst ZQ _ _)) (h.pos r) ((h.fits.2 r).2.1.trans (h.fits.2 r).2.2)
  let held (i : Party) := (w.state (r, i)).2.1.held
  let K (p : Party × Party) : Key := if p.1 ≠ p.2 ∧ p.2.val < L.n r then
    F.prf (s.key (newNo p.1) (newNo p.2)) (.stored s.rid p.1 p.2) else held p.1 p.2
  have keys i (mi : i ∈ t.signers) : (fun j => K (min i j, max i j)) = held i := funext fun j => by
    have lt := (good i mi).1
    rcases lt_trichotomy i j with l | rfl | l
    · simp only [K, min_eq_left l.le, max_eq_right l.le]
      split_ifs with c
      · exact Eq.symm (((hold i mi).2.2.2.2 j l.ne' c.2).trans (by rw [min_eq_left l.le, max_eq_right l.le]))
      · rfl
    · simp [K]
    · simp only [K, min_eq_right l.le, max_eq_left l.le]
      rw [if_pos ⟨l.ne, lt⟩, Scene.key_symm m fun e => l.ne (by simpa only [party_new] using congrArg Number.party e)]
      exact Eq.symm (((hold i mi).2.2.2.2 j l.ne (lt_trans l lt)).trans (by rw [min_eq_right l.le, max_eq_left l.le]))
  let D := dealtBy (Live.named F.base (s.name (marked (·.val < L.n r) fun j => s.list g (point j)))) (L.t r) (L.n r) κ b K
  have beside : Beside r t.signers (768 + 128) (D.start F.base ∅) w := by
    refine ⟨fun i mi => ⟨_, (hold i mi).2.1, ?_, (hold i mi).2.2.1, (hold i mi).2.2.2.1, rfl, rfl⟩,
      fun i mi => ⟨by simp [Dealt.start, Log.Corrupt], (sh.corrupt _).not.2 (good i mi).2⟩,
      fun i _ run => iff_of_false (fun ⟨_, _, _, z⟩ => by simp [Dealt.start] at z) fun ⟨x, z⟩ => free _ _ x z,
      ⟨by simp [Dealt.start], by have := sh.short; dsimp only at this; omega⟩, (congrArg (·.1) sh.pub).symm⟩
    have share := poly (point i)
    rw [show (LinearMap.fst ZQ _ _) (s.total 0) = ringElement κ.ok from congrArg Prod.fst (s.total_zeroL h)] at share
    show D.state E _ _ i = lowered (held i) _
    rw [← keys i mi, show (s.total (point i)).1 = _ from share]
    rfl
  refine Sure.mono (plays_carried (tame_first ..) beside (Live.plays_first D (by simpa using h.pos r) many
    (fun j mj => ⟨(good j mj).1, notMem_empty _⟩) any has)) ?_
  rintro ⟨rec, w'⟩ ⟨v, b', z⟩
  have same j (mj : j ∈ t.signers) : (signersAt F r w').state j = v.state j := by
    obtain ⟨st, hd, e, -⟩ := b'.state j mj
    rw [e]; show Option.elim _ _ _ = _; rw [hd]; rfl
  refine ⟨_, b, K, ⟨v.log, (signersAt F r w').state, v.shared⟩, ⟨fun j mj => same j mj ▸ b'.state j mj, b'.clean, b'.started,
    b'.short, b'.pub⟩, rfl, z.imp (fun f => ⟨f.1, fun j mj => same j mj ▸ f.2 j mj⟩) fun ⟨view, kept, z⟩ => ⟨view, kept, z.shape,
      fun j mj => same j mj ▸ z.secrets j mj, fun j mj => same j mj ▸ z.alive j mj, fun j mj => same j mj ▸ z.run j mj,
      z.values, z.out, z.made⟩⟩
/-- A lucky attempt gives a signature that the verifier accepts. -/
theorem plays_lastAfter (h : Moved C S r t I) {κ hd a K v rec view kept b} {w : Conf F} (near : Beside r t.signers 128 v w)
    (state : v.state = (signersAt F r w).state) (told : Told F.base (L.t r) (L.n r) (inner g) (C := ∅)
      (dealtBy (Live.named F.base hd) (L.t r) (L.n r) κ a K) t I msg rec v view kept)
    (exact : Two.Up.Setup.Exact (Graupel.setup E (L.t r) (L.n r) ∅) κ.below) (alike : E.Alike)
    (key : κ.table.t = _root_.Common.image κ.table.A κ.s) (luck : Lucky F.base (inner g) κ t rec (signersAt F r w) b) :
    Plays g (carried F r (lastRound F.base _ _ κ.table.pk t rec)) w fun z => Sure g (deliveredAt F msg z.1 z.2) id := by
  obtain ⟨h, -, many, good, -⟩ := h
  obtain ⟨log, _, shared⟩ := v
  obtain rfl := state
  refine Sure.mono (plays_carried (m := 0) (tame_last ..) near (Live.plays_last' told (by simpa using h.pos r) (h.fits.2 r).2.2 many
    (fun j mj => ⟨(good j mj).1, notMem_empty _⟩) exact alike key luck)) ?_
  rintro ⟨σ, w'⟩ ⟨v', b', z⟩
  unfold deliveredAt
  rw [← b'.pub]
  exact Sure.via (fun _ => rfl) z
theorem sure_luck (κ rec) (w : Conf F) : Sure g (((fun ok => ∃ a, ok a) <$> each 56 (lucky F.base _ _ κ t rec
    (signersAt F r w))).via fun z => call (Sum.inl z)) (· ↔ ∃ a, Lucky F.base (inner g) κ t rec (signersAt F r w) a) :=
  Sure.via (fun _ => rfl) (Live.sure_some κ rec _)
theorem delivery_eq : deliveryAfter F C S r t I msg = (Env.random Oracles.dist).Pr (openingAfter F C S r t I msg >>= fun y =>
    (carried F r (lastRound F.base _ _ y.1.table.pk t y.2.1)).serve (model F).answer y.2.2 >>= fun z => deliveredAt F msg z.1 z.2) := by
  have serve {α β : Type} (p : Player F α) (f : α → Player F β) (w) : (p >>= f).serve (model F).answer w =
      p.serve (model F).answer w >>= fun r => (f r.1).serve (model F).answer r.2 := Law.serve_bind ..
  rw [deliveryAfter, Model.adv, game_eq]
  unfold rest
  simp only [openingAfter, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind, serve]
theorem sure_keyed : Sure g dealer fun κ => κ.table.t = _root_.Common.image κ.table.A κ.s := Sure.via (g := inner g) (fun _ => rfl) Live.sure_key
theorem dealer_law (B : Keys → Prop) : (Env.random Oracles.dist).Pr ((rings L kem).via (·.elim) >>= fun _ => dealer >>= fun κ =>
    pure (B κ)) = (keyGenDist.map B True).toReal := by
  have skip {γ : Type} (p : Closed γ) (q : Prog Oracles Oracles.Ans Prop) (t) :
      lazy Oracles.dist (p.via (·.elim) >>= fun _ => q) t = lazy Oracles.dist q t := by
    induction p with
    | ret => rfl
    | draw d _ ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_const ..)
    | ask e => exact e.elim
  have e : lazy Oracles.dist dealer (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Oracles.dist
    Sum.inl (fun _ v => v) keyGen Sum.inl_injective fun _ => PMF.map_id _
  rw [Env.Pr, Out.law_random, skip, bind_pure_comp, lazy_map, e]
theorem deliversAfter : DeliversAfter := fun E L kem F C S r t I msg ε opened h pos right alike => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 ((h.1.pos r).trans_le h.2.2.1)
  let inexact (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (Graupel.setup E (L.t r) (L.n r) ∅) κ.below
  let after (B : Keys → Prop) : Prog Oracles Oracles.Ans Prop := (rings L kem).via (·.elim) >>= fun _ => dealer >>= fun κ => pure (B κ)
  have one : luckAfter F C S r t I msg ≤ deliveryAfter F C S r t I msg +
      (Env.random Oracles.dist).Pr (after fun κ => inexact κ ∨ ¬ Short κ) := by
    rw [luckAfter, delivery_eq]
    refine random_le _ fun g => ?_
    simp only [openingAfter, LawfulMonad.bind_assoc]
    refine fixed_le ((sure_rings opened).mono fun k m => fixed_le (sure_keyed.mono fun κ key => ?_))
    by_cases bad : inexact κ ∨ ¬ Short κ
    · rw [fixed_one (p := pure (inexact κ ∨ ¬ Short κ)) bad]; exact (PMF.coe_le_one ..).trans le_add_self
    obtain ⟨exact, short⟩ := not_or.1 bad
    refine (fixed_le (f'' := fun _ => pure False) (sure_all _ fun a => ?_)).trans (add_le_add le_rfl
      ((fixed_zero (sure_skip fun _ => id)).trans_le zero_le))
    refine (fixed_le (f'' := fun _ => pure False) (sure_map.2 (Sure.mono (plays_movedFirst h m (.inl (not_not.1 short))) ?_))).trans
      (add_le_add le_rfl ((fixed_zero (sure_skip fun _ => id)).trans_le zero_le))
    rintro ⟨rec, w⟩ ⟨x, b, K, v, near, state, z⟩
    by_cases luck : ∃ a, Lucky F.base (inner g) κ t rec (signersAt F r w) a
    swap
    · rw [fixed_zero ((sure_luck κ rec w).mono fun _ u v => luck (u.1 v))]; exact zero_le
    obtain ⟨b, luck⟩ := luck
    rcases z with failed | ⟨view, kept, told⟩
    · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
      obtain ⟨_, run, -⟩ := (live j₀ m₀).2
      cases (state ▸ run).symm.trans (failed.2 j₀ m₀).2.1
    · rw [fixed_one (sure_bind.2 (plays_lastAfter h near state told (not_not.1 exact) alike key luck))]
      exact (PMF.coe_le_one ..).trans le_self_add
  have two : (Env.random Oracles.dist).Pr (after fun κ => inexact κ ∨ ¬ Short κ) ≤
      (Env.random Oracles.dist).Pr (after inexact) + (Env.random Oracles.dist).Pr (after fun κ => ¬ Short κ) := by
    refine random_le _ fun g => fixed_le (sure_all _ fun _ => fixed_le (sure_all _ fun κ => ?_))
    by_cases a : inexact κ
    · rw [fixed_one (p := pure (inexact κ)) a]; exact (PMF.coe_le_one ..).trans le_self_add
    by_cases b : Short κ
    · exact (fixed_zero (p := pure (inexact κ ∨ ¬ Short κ)) fun u => u.elim a (· b)).trans_le zero_le
    · rw [fixed_one (p := pure (¬ Short κ)) b]; exact (PMF.coe_le_one ..).trans le_add_self
  have three : (Env.random Oracles.dist).Pr (after inexact) ≤ ε + 2 ^ (-193 : ℝ) := (dealer_law _).trans_le
    (ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _))
      (Live.inexact_le (h.1.fits.2 r).2.1 (h.1.fits.2 r).2.2 (by simpa using h.1.pos r) pos right))
  have four := long_le (L := L) (kem := kem) E
  linarith

/-! ## An example -/
theorem May.via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {a : (z : Z) → V z} {a' : (z : Z') → V' z} {p : Prog Z V α} {P}
    {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, May a' (r z) (· = a z)) (h : May a p P) : May a' (p.via r) P := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact May.next (p := r z) (hr z) (ih _ h)
theorem example_after : ∃ (E : Evaluator) (prf : Key → (x : PrfInput) → x.Ans) (κ : Keys) (g : (z : Oracle) → z.Ans) (α : Streams),
    E.Correct (2 ^ (-256 : ℝ)) ∧ E.Alike ∧ May g keyGen (· = κ) ∧ (∀ id, g (.streams id) = α) ∧ E.passes (E.eval κ.table α) ∧
    (∀ x, GoodChallenge (sampleInBall (g (.H x)))) ∧ (∀ T N C, Two.Up.Setup.Exact (Graupel.setup E T N C) κ.below) ∧
    ∀ T N (s : Live.Scene E), s.κ = κ → s.α = α → s.Formed ⟨fun _ => 0, prf⟩ T N →
      s.Accepted ∧ s.Quiet ⟨fun _ => 0, prf⟩ ∧ s.Fits ⟨fun _ => 0, prf⟩ := by
  obtain ⟨o, ho⟩ := Sign.cok_chal.1
  obtain ⟨κ, may, eρ, eA, et, es, eΓ, key, exact⟩ := Live.example_keys o
  refine ⟨Live.inClear, (Live.silentPrimitives Live.inClear).prf, κ, Live.answers o, Live.streams, Live.inClear_correct, Live.inClear_alike, may,
    fun _ => rfl, ⟨eρ, rfl⟩, fun _ => (ho ▸ Sign.cok_chal : GoodChallenge (sampleInBall o)), exact, fun T N s hκ hα formed => ?_⟩
  subst hκ
  refine ⟨?_, Live.quiet s, Live.fits s formed (fun k m => by simp [Live.inClear]) (fun _ _ => rfl) eA et es⟩
  rw [Live.Scene.Accepted, key, hα, es, eΓ, Live.generate_eq]
  exact Live.accepts_plain ..
theorem deliveredAfter : DeliveredAfter := by
  obtain ⟨E, prf, κ, g₀, α, right, alike, draw, streams, passes, hashes, exact, scene⟩ := example_after
  let toy : Kem := ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  have opened : Opened toy := fun _ _ _ => rfl
  refine ⟨E, toy, right, alike, opened, fun L => ?_⟩
  let F : Prims E L toy.CT := ⟨fun _ => 0, fun k x => match x with
    | .base x => prf k x
    | .pair .. | .tag _ | .point .. | .capsule .. | .coinKey .. | .stored .. | .draw _ _ .nonce _ | .draw _ _ .blinds _
    | .draw _ _ .bytes _ => 0⟩
  refine ⟨F, fun C S r t I msg h => ?_⟩
  let g : (z : Oracles) → z.Ans | .inl z => g₀ z | .inr _ => fun _ _ => 128
  have full (z) : g z ∈ (Oracles.dist z).support := by
    rcases z with z | z
    exacts [law_full g₀ z, PMF.mem_support_uniformOfFintype _]
  have same : Live.named F.base 0 = ⟨fun _ => 0, prf⟩ := congrArg (Primitives.mk · _) (funext fun x => by cases x <;> rfl)
  obtain ⟨a, inside⟩ := h.2.2.2.2.1
  have good j (mj : j ∈ t.signers) : j.val < L.n r ∧ j ∉ (∅ : Finset Party) := ⟨(h.2.2.2.1 j mj).1, notMem_empty _⟩
  have path {f : Keys × Record × Conf F → Prog Oracles Oracles.Ans Prop} (last : ∀ rec w b K v view kept,
      Beside r t.signers 128 v w → v.state = (signersAt F r w).state → Told F.base (L.t r) (L.n r) (inner g) (C := ∅)
        (dealtBy (Live.named F.base 0) (L.t r) (L.n r) κ b K) t I msg rec v view kept → κ.table.t = _root_.Common.image κ.table.A κ.s →
      Lucky F.base (inner g) κ t rec (signersAt F r w) a → Sure g (f (κ, rec, w)) id) :
      May g (openingAfter F C S r t I msg >>= f) id := by
    obtain ⟨k, m, rings⟩ := (sure_rings (L := L) (g := g) opened).may.exists
    have dealt : May g dealer (· = κ) := May.via (a := g₀) (fun _ => rfl) draw
    obtain ⟨_, rfl, key⟩ := Live.May.meets dealt sure_keyed
    simp only [openingAfter, LawfulMonad.bind_assoc]
    refine rings.next (dealt.next ⟨0, PMF.mem_support_uniformOfFintype _, Sure.may ((sure_bind (p := _ <$> Prog.serve _ _ _)).2
      (sure_map.2 (Sure.mono (plays_movedFirst h m (.inr fun _ => rfl)) ?_)))⟩)
    rintro ⟨rec, w⟩ ⟨x, b, K, ⟨log, _, shared⟩, near, rfl, ⟨⟨id, fails⟩, -⟩ | ⟨view, kept, told⟩⟩
    · exact (fails (streams id ▸ passes :)).elim
    refine last rec w b K _ view kept near rfl told key ?_
    obtain ⟨blk, u, -, ⟨id, eb⟩, made, picks⟩ := told.made a inside
    rw [show inner g (.streams id) = α from streams id] at eb
    obtain ⟨y, pick⟩ : ∃ y, rec.picks a = some y := by
      refine Option.isSome_iff_exists.1 ?_
      rw [show rec.picks a = _ from picks, Option.isSome_map, Live.offsetOf, Option.isSome_map]
      exact Live.firstGood_some (hashes _)
    obtain ⟨v', value⟩ : ∃ v', rec.values a = some v' := ⟨_, by rw [told.values a, pick, Option.map_some]⟩
    obtain ⟨formed, -, -, -⟩ := told.scene' (v' := v') (α := α) h.2.2.1 good pick fun j m => ⟨made j m, eb⟩
    refine ⟨y, pick, v', value, _, α, view, fun j m => ⟨eb, _, told.run j m, ?_⟩, scene _ _ _ rfl rfl (same ▸ formed)⟩
    dsimp only
    rw [made j m, pick]
    rfl
  exact ⟨chance_pos _ full (path fun rec w _ _ _ _ _ _ _ _ _ l => (sure_luck κ rec w).mono fun _ u => u.2 ⟨a, l⟩),
    delivery_eq ▸ chance_pos _ full (path fun rec w _ _ _ _ _ near state told key l =>
      sure_bind.2 (plays_lastAfter h near state told (exact ..) alike key l))⟩
theorem metAfter : MetAfter := by
  let L : Line := ⟨1, fun r => if r = 0 then 2 else 3, fun r => if r = 0 then 3 else 5⟩
  have one : bad (L := L) {(1, 3), (1, 4)} 1 = {3, 4} := by
    ext j
    simp only [bad, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, u⟩ => u.imp (·.2) (·.2), fun u => ⟨1, rfl, u.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)⟩⟩
  have zero : bad (L := L) {(1, 3), (1, 4)} 0 = ∅ := filter_eq_empty_iff.2 fun j _ ⟨p, e, u⟩ => by
    obtain rfl : p = 0 := Fin.ext e
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at u
    exact absurd (u.elim (·.1) (·.1)) (by decide)
  refine ⟨L, {(1, 3), (1, 4)}, {0, 1}, 1, ⟨{0, 1, 2}, 0⟩, {0}, ⟨⟨⟨by rw [zero]; decide, fun r => ?_⟩, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, singleton_nonempty _, fun a m => mem_singleton.1 m ▸ (by decide : 0 < 7 * (0 + 1))⟩,
    by decide, ?_⟩
  · simp only [L]; split_ifs <;> omega
  · show #{j ∈ bad (L := L) {(1, 3), (1, 4)} 1 | _} + 1 = _
    rw [one]; decide
end Graupel.Reshare.Control
