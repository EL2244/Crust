import Graupel.Adaptive.Keys.Witness.Claims
/-! # The controls of the game in three stages: one more corruption, and shares that are named whole -/
noncomputable section
namespace Graupel.Adaptive.After.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Adaptive.Control (fallen mem_fallen corrupt_fall can_real falls_few few_falls few_asks sure_asks sure_valid oraOf)
open Graupel.Tamper (mm mb bm away)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type} {g : (z : Query) → z.Ans} {M : Model (scheme F T N)}

/-- On keys that pass the test, the opening key gives s1. -/
theorem read_short {κ : Keys} (key : κ.s ∈ testedKey.support) (h : Short κ) : readKey κ.table (ringElement κ.ok) = modq κ.s.1 := by
  obtain ⟨v, hv, ev⟩ := h.2.2.2.1
  have row : κ.table.bodiesOk.2.1 + κ.table.halvesOk.2.1 * ringElement κ.ok -
      (ringElement (Graupel.padded κ.s.1) * roundedQuotient q + 0 + 0 * ringElement κ.ok) = ringElement v := ev
  have sum : κ.table.bodiesOk.2.1 + κ.table.halvesOk.2.1 * ringElement κ.ok = ringElement (v + (roundedQuotient q : ℤ) • Graupel.padded κ.s.1) := by
    rw [Proof.Bind.red_add, Proof.Bind.red_smul, Int.cast_natCast]; linear_combination row
  funext i
  have s := size_le_iff.1 (key_short key).1 i; have u := abs_le.1 (Tamper.Search.coef_of_sq (by norm_num) hv (i.castLE (by decide)))
  have D : 90000 < (roundedQuotient q : ℤ) ∧ 2000 * (roundedQuotient q : ℤ) < Q := by decide +kernel
  simp only [readKey, sum, Proof.Actual.coef_red, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Graupel.padded, Fin.val_castLE, i.2, dif_pos, Fin.eta]
  generalize (roundedQuotient q : ℤ) = d at D
  have s1 : -900 ≤ κ.s.1 i ∧ κ.s.1 i ≤ 900 := by omega
  rw [(ZMod.valMinAbs_spec _ (v (i.castLE (by decide)) + d * κ.s.1 i)).2 ⟨rfl, by constructor <;> nlinarith⟩,
    show 2 * (v (i.castLE (by decide)) + d * κ.s.1 i) + d = 2 * v (i.castLE (by decide)) + d + 2 * d * κ.s.1 i by ring,
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]; rfl
attribute [local irreducible] Tamper.Short
/-- With the opening key the signature is valid, and no request excuses it. -/
theorem sure_signs {κ : Keys} (key : Keyed κ) (h : Short κ) {C msg} {w : Conf F T N} (o : Only C w) (pub : w.log.pub = κ.table)
    (still : M.mobile = False) (fit : ∀ B ⊆ C, M.tolerates (committee T N) B) :
    Sure g ((signWith F T N κ.table msg (some (ringElement κ.ok))).serve M.answer w) fun u => Sure g (M.unapproved 0 u.1 u.2) (· ↔ True) := by
  rw [signWith, Option.elim_some, read_short key.1 h]
  refine sure_serve_bind.2 ((sure_asks (P := fun σ => Sure (oraOf g) (accepts (fun x => call (Oracle.H x)) 55 κ.table.pk msg σ) id)
    ((Reuse.sure_signZero _).mono fun _ e => e ▸ Reuse.signedZero_accepted key.opens) _).mono ?_)
  rintro ⟨σ, w'⟩ ⟨valid, e⟩
  obtain rfl : w = w' := e.symm
  refine (sure_pure (g := g) (a := (_, w))).2 ?_
  refine sure_valid (M := M) (level := 0) (P := (· ↔ True)) (Q := fun w => M.New w w.Approved false 0)
    (Sure.mono valid fun _ v => (iff_true _).mpr ?_)
  refine ⟨⟨v, .inl (by rw [pub]; rfl), fun k l => ?_⟩, fun k l => ?_⟩
  · obtain rfl : k = ⟨κ.table.pk, committee T N⟩ := by
      cases l with
      | first => rfl
      | next _ s => obtain ⟨_, _, _, _, _, _, s⟩ := s; exact (o.idle _ _ _ s).elim
    refine fit _ fun c m => (o.2.1 c).1 ?_
    simpa [Model.Honest, Log.Party, scheme, still] using (mem_filter.1 m).2
  · rintro ⟨_, -, _, -, _, -, _, s⟩; exact o.idle _ _ _ s
theorem keyed_moved {κ : Keys} (h : Keyed κ) (d : Change) (z) : Keyed (d.moved (withParts κ z)) := h
theorem few_signWith (t msg y) : Law.Calls Move.isOracle (signWith F T N t msg y) 4 ∧ Law.Calls (!Move.isOracle ·) (signWith F T N t msg y) 0 := by
  have : Law.Calls (fun _ => true) (y.elim (pure Reuse.void) fun y => Reuse.signZero t.pk msg (readKey t y)) 4 := by
    cases y
    exacts [trivial, ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩]
  exact ⟨Law.calls_map.2 (few_asks this).1, Law.calls_map.2 (few_asks this).2⟩
theorem steals : Steals := fun S E F T N C C' c d msg apart one size => by
  intro A
  have none (test new) : chance S F T N test new A = 0 := by
    unfold chance; rw [answer_eq]
    refine (around_chance _ _ _ C c d _ (fun l => (model F T N).forged 4 (new l)) False fun g κ a K z r _ e _ => ?_).trans (if_neg id)
    have early := falls_few (g := g) C.toList (first F T N κ a K) (by
      rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => List.not_mem_nil (mem_fallen.1 m)]; exact one)
    rw [e] at early
    refine sure_serve_bind.2 ((falls_few C'.toList (changed F T N d (withParts κ z) r.2) early.1).mono fun r' u => ?_)
    rw [if_neg fun all => (card_le_card (s := C ∪ C') fun j m => (mem_union.1 m).elim
      (fun m => u.2.1 (early.2.2 j (by simpa [shown] using all.1 j m))) fun m => u.2.2 j (all.2 j m)).not_gt
      (by rw [card_union_of_disjoint apart, size]; exact u.1)]
    exact fun l => sure_valid (Reuse.void_rejected.mono fun _ v => (iff_false _).mpr fun c => v c.1.1)
  refine ⟨?_, fun _ => none .., fun _ => none .., ?_⟩
  · unfold unasked; rw [varied_eq]
    refine (around_chance _ _ _ C c d _ (fun _ => (loose F T N).unapproved 0) True fun g κ a K z r key e ok => ?_).trans (if_pos trivial)
    obtain ⟨o, st, got⟩ := early_falls (M := loose F T N) (b := T) (fun _ _ => id) (by omega) e
    refine sure_serve_bind.2 ((Only.falls (M := loose F T N) (b := T) (fun _ _ => id) (w := changed F T N d (withParts κ z) r.2) o apart
      size.le).mono fun r' ⟨o', _, pub, got'⟩ => ?_)
    have room : #(C ∪ C') = T := by rwa [card_union_of_disjoint apart]
    rw [if_pos ⟨fun j m => by rw [shown, got j m]; rfl, fun j m => by rw [got' j m]; rfl⟩,
      sum_congr rfl (g := fun j => lagrange (C ∪ C') j • shares T (ringElement κ.ok) a j) fun j m => congrArg _ ?_,
      show ∑ j ∈ C ∪ C', lagrange (C ∪ C') j • shares T (ringElement κ.ok) a j = ringElement κ.ok from lagrange_shares one _ a room.ge]
    · exact (sure_signs (keyed_moved key d z) ok o' pub rfl fun B sub => (card_le_card sub).trans room.le).mono fun _ u _ => u
    · split_ifs with u
      · rw [shown, got j u]; rfl
      · rw [got' j ((mem_union.1 m).resolve_left u)]
        simp only [changed, st]
        exact add_sub_cancel_right ..
  · rw [show T + 2 = #C + #C' + 2 by omega]
    refine few_around fun t r => ?_
    rw [← length_toList]; exact few_falls (m := 0) _ fun _ => few_signWith ..
theorem away_unit {C : Finset Party} {j} (h : j ∉ C) : IsUnit (away C j) := by
  refine IsUnit.prod_iff.2 fun i m => ?_
  have e : 1 - Ring.inverse (point i) * point j = Ring.inverse (point i) * (point i - point j) := by
    rw [mul_sub, Ring.inverse_mul_cancel _ (point_unit i)]
  exact (show IsUnit (1 - Ring.inverse (point i) * point j) from e ▸ (point_unit i).ringInverse.mul (gap_unit fun q => h (q ▸ m)))
theorem whole : Whole := fun S E F T N C j c d msg out few => by
  unfold unasked; rw [varied_eq]
  refine (around_chance _ _ _ C c d _ (fun _ => (model F T N).unapproved 0) True fun g κ a K z r key e ok => ?_).trans (if_pos trivial)
  obtain ⟨o, -, -⟩ := early_falls can_real (by omega) e
  have o₁ : Only C (wholly F T N d (withParts κ z) r.2) := o
  refine sure_move (sure_fall ⟨can_real _ _ (by rw [o₁.fallen]; omega), fun u => out ((o₁.2.1 j).1 u)⟩ ?_)
  have share : Ring.inverse (away C j) • (((wholly F T N d (withParts κ z) r.2).state j : History E).1.secrets.share - d.shares j) =
      ringElement κ.ok := by
    show _ • (away (fallen r.2.log) j • ringElement κ.ok + d.shares j - d.shares j) = _
    rw [o.fallen, add_sub_cancel_right, smul_smul, Ring.inverse_mul_cancel _ (away_unit out), one_smul]
  refine (congrArg (fun y => Sure g ((signWith F T N _ msg y).serve _ _) _) (congrArg some share)).mpr ?_
  refine (sure_signs (C := insert j C) (keyed_moved key d z) ok ⟨fun e m => ?_, fun i => ?_, ?_⟩ rfl rfl fun B sub => ?_).mono fun _ u _ => u
  · exact (List.mem_cons.1 m).elim (⟨j, ·⟩) (o₁.1 e)
  · rw [corrupt_fall, mem_insert, o₁.2.1]
  · rw [card_insert_of_notMem out]; exact Nat.succ_le_succ o₁.2.2
  · exact (card_le_card sub).trans_lt (by rwa [card_insert_of_notMem out])
/-- A request that excuses a message at the opening was approved by a party. -/
theorem approved_le {w : Log (scheme F T N)} {f : Forgery types} (fit : (model F T N).Protects w false f.origin)
    (new : (model F T N).New w w.Approved false 0 f) : (model F T N).Protects w true f.origin ∧ Unsigned F T N .opened w f := by
  let M := model F T N
  have some {k} {P : Party → Prop} (l : M.Reach w false f.origin k) (h : M.Enough w k P) : ∃ c ∈ k.com.parties, P c := by
    by_contra n
    exact (h.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right fun u =>
      u.resolve_left fun p => n ⟨c, (mem_filter.1 m).1, p⟩))).not_gt (fit.2 k l)
  have reach {k} (l : M.Reach w true f.origin k) : M.Reach w false f.origin k := by
    induction l with
    | first => exact .first
    | next _ s ih => exact .next ih (s.imp fun _ => some ih)
  have line {k} (l : M.Line w true f.origin k) : M.Line w false f.origin k ∧ M.Reach w false f.origin k := by
    induction l with
    | first => exact ⟨.first, .first⟩
    | next _ s m u ih => exact ⟨.next ih.1 (s.imp fun _ => some ih.2) m u, .next ih.2 (s.imp fun _ => some ih.2)⟩
  refine ⟨⟨fit.1, fun k l => fit.2 k (reach l)⟩, fun y k l ⟨r, a, enough, _⟩ => new k (line l).1 ⟨r, a, ?_⟩⟩
  obtain ⟨c, m, i, u, run, s, -⟩ := some (line l).2 enough
  exact ⟨c, m, i, u, run, s⟩
theorem unrecorded (test) (p : Player S F T N α) : ∀ s : Play F T N, p.serve (varied S F T N (model F T N) (changed F T N)) { s with record := [] } =
    (fun r => (r.1, { r.2 with record := [] })) <$> p.serve (answer S F T N test) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    rintro ⟨a, b, κ, w, l⟩
    refine Eq.trans ?_ (mb ..).symm
    rcases x with (x | d) | c
    · cases b
      · refine (bm ..).trans (Eq.symm ((bm ..).trans ?_))
        cases x <;> exact bind_congr fun r => (ih r.1 ⟨a, false, κ, r.2, l⟩).symm
      · refine (bm ..).trans (Eq.symm ((bm ..).trans ?_))
        exact bind_congr fun r => (ih r.1 ⟨a, true, κ, r.2, _⟩).symm
    · cases a <;> cases b <;> exact ih _ ⟨_, _, _, _, l⟩
    · cases a
      exacts [congrArg (Prog.draw _) (funext fun z => ih _ ⟨true, b, _, w, l⟩), ih _ ⟨true, b, κ, w, l⟩]
theorem weaker : Weaker := fun S E F T N A => by
  let p := opening F T N >>= fun y => (A y.1).serve (answer S F T N fun _ _ _ _ _ => True) ⟨false, false, y.2.1, y.2.2, []⟩ >>= fun r =>
    (·, r) <$> (scheme F T N).verify r.2.g.log.pub r.1.origin.key r.1.msg r.1.sig
  let form (level) (Q : Log (scheme F T N) → Forgery types → Prop) (x : Prop × Forgery types × Play F T N) := x.2.2.changed ∧ Short x.2.2.κ ∧
    (x.1 ∧ (model F T N).Protects x.2.2.g.log (strictAt level) x.2.1.origin) ∧ Q x.2.2.g.log x.2.1
  have a : forge S F T N .opened A = (Env.random Query.law).Pr (form 4 (Unsigned F T N .opened) <$> p) := by
    unfold forge chance
    refine congrArg (Env.random Query.law).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => (mb ..).trans (bind_congr fun r => ?_))))
    simp only [Model.forged, Model.valid, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, form]
  have b : unasked S F T N (model F T N) (changed F T N) A =
      (Env.random Query.law).Pr (form 0 (fun w => (model F T N).New w w.Approved false 0) <$> p) := by
    unfold unasked
    refine congrArg (Env.random Query.law).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => (mb ..).trans (Eq.trans (bind_congr fun r => ?_)
      ((congrArg (· >>= _) (unrecorded (fun _ _ _ _ _ => True) (A y.1) ⟨false, false, y.2.1, y.2.2, []⟩)).trans (bm ..)).symm))))
    simp only [Model.unapproved, Model.forged, Model.valid, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, form]
  rw [a, b]
  exact Env.pr_mono_map _ _ fun _ _ => .imp_right (.imp_right fun ⟨⟨v, fit⟩, new⟩ => ⟨⟨v, (approved_le fit new).1⟩, (approved_le fit new).2⟩)
end Graupel.Adaptive.After.Control
