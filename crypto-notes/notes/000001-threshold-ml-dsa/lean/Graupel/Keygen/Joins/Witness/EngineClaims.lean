import Graupel.Keygen.Joins.Witness.EngineRun
/-! # Over ideal channels: an honest run hands on true values, a win follows, and a false list gives a false key -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Relay
open Classical Finset Function Common _root_.Graupel.Keygen.Joins Whole.Relay Early
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open _root_.Graupel.Keygen.Whole.Joins.Control (Player asks deliver under winning asMoves)
open _root_.Graupel.Keygen.Joins.Control (Closer closes key_eq true_sum sum_single moved_ne set_with)
open Whole.Control (Tests Sizes rate honestly falseList cut)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {T N : ℕ} {C : Finset Party} {D α : Type} {F : After D α} {o : D} {tests : Tests}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z} {d : Drawn} {f : Party → Draw} {x : Party → Party → Point}
  {K : Party × Party → Key} {P : Public}

/-! ## From fixed answers to a chance -/
theorem answer_eq : (under T N C F (Whole.Relay.own T N C)).answer = (host T N C (fun _ => True) F).answer := by
  funext x u
  obtain ⟨s, g, l, k⟩ := u
  rcases x with x | z | ⟨i, r, d⟩ <;> rfl
theorem same : Control.Same := fun T N C _ _ F => congrArg (fun a => { host T N C (fun _ => True) F with answer := a }) answer_eq
theorem nu_eq : (under T N C F tests).ν = dist := funext fun z => by cases z <;> rfl
theorem trial_ge (A : Unit → Player F α) {test}
    (h : ∀ d ∈ Drawn.law.support, ∀ f x K P g, P.coin = d.coin → d.made.bit = 1 → Sizes T N C d.made f P → Gives g P →
      Sure g ((A ()).serve (answers T N C F tests d.whole) (false, Early.opening f x K, firstRest F)) fun r => test d.made r.2.2) :
    rate T N C (·.bit = 1) ≤ (under T N C F tests).trial N C A test := by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1 (le_of_le_of_eq ?_ (Trials.trial_eq _ N C _ test).symm)
  refine (core (Q := (·.bit = 1)) id Drawn.coin (fun _ => rfl) (fun d f x K => (fun r : _ × State F => test d.made r.2.2) <$> (A ()).serve
    (answers T N C F tests d.whole) (false, Early.opening f x K, firstRest F)) fun d hd f x K P g e a b c =>
      sure_map.2 (h d hd f x K P g e a b c)).trans_eq (congrArg _ (funext fun d => ?_))
  rw [nu_eq]
  symm
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem chance_ge (A : Unit → Player F α)
    (h : ∀ d ∈ Drawn.law.support, ∀ f x K P g, P.coin = d.coin → d.made.bit = 1 → Sizes T N C d.made f P → Gives g P →
      Sure g ((A ()).serve (answers T N C F (Whole.Relay.own T N C) d.whole) (false, Early.opening f x K, firstRest F))
        fun r => Sure g ((host T N C (fun _ => True) F).last r.1 r.2.2) id) :
    rate T N C (·.bit = 1) ≤ forge T N C (fun _ => True) F A := by
  refine le_of_le_of_eq ?_ (congrArg (fun a => Host.chance N C { host T N C (fun _ => True) F with answer := a } A) answer_eq)
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1
    (le_of_le_of_eq ?_ (Trials.chance_eq (under T N C F (Whole.Relay.own T N C)) N C A).symm)
  refine (core (Q := (·.bit = 1)) id Drawn.coin (fun _ => rfl) (fun d f x K => (A ()).serve
    (answers T N C F (Whole.Relay.own T N C) d.whole) (false, Early.opening f x K, firstRest F) >>= fun r => (host T N C (fun _ => True) F).last r.1 r.2.2)
      fun d hd f x K P g e a b c => sure_bind.2 (h d hd f x K P g e a b c)).trans_eq (congrArg _ (funext fun d => ?_))
  rw [nu_eq]
  symm
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rfl

/-! ## Counts -/
section
open Rates
variable {c : Call F ⊕ Names → Bool} {a b : ℕ}
theorem relay_calls (name : ∀ σ, (c (.inr σ)).toNat ≤ a) (step : ∀ x, (c (.inl (.inr (.inr x)))).toNat ≤ a)
    (ask : ∀ z, (c (.inl (.inr (.inl z)))).toNat ≤ b) (edit) : (Control.relay C F o edit).Calls c (1281 * a + 6 * b) := by
  have one (ι v r) : (deliver F o ι v r).Calls c (128 * a + b * cost ι) := by
    unfold deliver
    refine Prog.Calls.bind (Prog.Calls.each fun i => ⟨step (i, r i, o), fun _ => trivial⟩) fun _ => ?_
    exact Prog.Calls.bind (b := 0) (Prog.Calls.via (o := fun _ => true) (fun z => (Prog.Calls.call _).mono ((ask z).trans (mul_one b).ge))
      (take_calls ..)) fun _ => Prog.Calls.pure ..
  unfold Control.relay
  refine (((Prog.Calls.call _).mono (name _)).bind fun _ => (one 22 ..).bind fun _ => (one 23 ..).bind fun _ =>
    (one 24 ..).bind fun _ => (one 25 ..).bind fun _ => (one 26 ..).bind fun _ => (one 27 ..).bind fun _ =>
    (one 28 ..).bind fun _ => (one 29 ..).bind fun _ => (one 30 ..).bind fun _ => (one 31 ..).map).mono ?_
  simp [cost]; omega
end
theorem relay_oracle (edit) : (Control.relay C F o edit).Calls (isOracle F) 6 :=
  relay_calls (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) _
theorem relay_other (edit) : (Control.relay C F o edit).Calls (!isOracle F ·) 1281 :=
  relay_calls (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) _

/-! ## The claims -/
theorem sure_own (fit : Whole.Relay.Fit T N C) (e : P.coin = d.coin) (h : Sizes T N C d.made f P) (gives : Gives g P) (bit : d.made.bit = 1) :
    let ρ := plain d f x K P 0 fun _ J => J
    Sure g ((Control.relay C F o honestly).serve (answers T N C F (Whole.Relay.own T N C) d.whole) (false, Early.opening f x K, firstRest F)) fun y =>
      y.1 = ρ.v31 T N C ∧ y.2.2.1.stored.isSome ∧ ∃ l f, y.2.2.2.2.2 = l.foldr F.store F.init ∧
        Lists N C (ρ.v31 T N C).table f (ρ.share T N C) 128 l ∧ ∀ j ∈ honest N C, f j = some (ρ.share T N C j) := by
  intro ρ
  exact sure_relay (ρ := ρ) fit gives (edits_honestly e) fun ι low high s mid j hj => passes (ρ := ρ) h
    (Path.k4_true (ρ := ρ) fit h (fun _ _ => rfl) fun _ => sum_eq_zero fun _ _ => mul_zero _) mid hj low high (fun _ => bit)
    (fun _ => lists_plain (ρ := ρ) fit h (keeps_same (ρ := ρ) fun _ _ => rfl) rfl rfl hj) fun _ => Path.check_all (ρ := ρ) fit (fun _ _ => rfl) e
theorem ledger_fold {test} (l : List (Stored D)) : l.foldr (ledger test).store (ledger test).init = l := List.foldr_cons_nil
theorem hands : Control.Hands := fun T N C D o h1 h2 h3 h4 => by
  have fit : Whole.Relay.Fit T N C := ⟨h1, h2, h3, h4⟩
  refine ⟨⟨(relay_oracle _).map.law, (relay_other _).map.law⟩, le_of_le_of_eq (trial_ge (tests := Whole.Relay.own T N C) _
    fun d _ f x K P g e b h gives => sure_serve_bind.2 ((sure_own fit e h gives b).mono ?_))
    (congrArg (fun a => Host.trial { host T N C (fun _ => True) _ with answer := a } N C _ _) answer_eq)⟩
  rintro y ⟨-, -, l, r, held, ⟨la, lb⟩, rec⟩
  let ρ := plain d f x K P 0 fun _ J => J
  show Keygen.Joins.Control.Handed T N C d.made y.2.2.2.2.2
  rw [held, ledger_fold]
  refine ⟨fun i m => lb i m i.isLt, fun z m => ?_⟩
  obtain ⟨t, e, id, share⟩ := la z m
  refine ⟨?_, by rw [e, rec _ id, share], fun j m => by rw [e, rec j m]; rfl, fun many => ?_⟩
  · rw [t]; exact (t_true (ρ := ρ) h).trans (add_zero _)
  · rw [e]
    exact (key_eq many rec).trans (congrArg _ (true_sum (Nat.zero_lt_of_lt h3) many
      (Path.true_shares (ρ := ρ) fit (Path.opened_ok (ρ := ρ) h) rfl fun _ _ => rfl)))
theorem sure_closing {u : State F} {w} {p : Closer F} (st : u.2.1.stored.isSome)
    (h : Sure (fun z => g (.inl z)) (p.serve (closes F) u.2.2.2.2) fun r => Sure (fun z => g (.inl z)) (F.last r.1 r.2) id) :
    Sure g ((p.via (asMoves F)).serve (answers T N C F tests w) u) fun r => Sure g ((host T N C (fun _ => True) F).last r.1 r.2.2) id := by
  induction p generalizing u with
  | ret a => exact sure_map.2 (Sure.via (g := fun z => g (.inl z)) (fun _ => rfl) (Sure.mono h fun _ v => ⟨st, v⟩))
  | draw q k ih => exact fun b m => ih b st (h b m)
  | ask x k ih =>
    rcases x with x | z
    · obtain ⟨b, s, f, o, c⟩ := u
      exact sure_bind.2 (sure_map.2 (sure_map.2 (Sure.via (g := fun z => g (.inl z)) (fun _ => rfl)
        ((sure_bind.1 h).mono fun y v => ih y.1 (u := (b, s, f, o, y.2)) st v))))
    · exact ih _ st h
theorem won : Control.Won := fun T N C D o h1 h2 h3 h4 α F p k m sure few => by
  have fit : Whole.Relay.Fit T N C := ⟨h1, h2, h3, h4⟩
  refine ⟨⟨Hop.calls_le (relay_oracle _).law (fun v => Hop.calls_via (k := 1) (few v.table).1 fun x => ?_) (by omega),
    Hop.calls_le (relay_other _).law (fun v => Hop.calls_via (k := 1) (few v.table).2 fun x => ?_) (by omega)⟩,
    chance_ge _ fun d hd f x K P g e b h gives => sure_serve_bind.2 ((sure_own fit e h gives b).mono ?_)⟩
  iterate 2 cases x <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
  rintro y ⟨v, st, l, r, held, ⟨la, lb⟩, -⟩
  refine sure_closing st ?_
  rw [held, v]
  exact sure.closes (opens_at hd h) (List.ne_nil_of_mem (lb _ fit.lead_mem (Fin.isLt _)).choose_spec.1) (fun y m => (la y m).1) _
theorem share_moved (a : Vec 60 ZQ) (p y : Point) (i j : Party) : (coefficientElement fun k => a k + (p + if i = j then y else 0).1 k) =
    (coefficientElement fun k => a k + (p + 0).1 k) + Pi.single (M := fun _ => RQ) j (coefficientElement y.1) i := by
  split_ifs with c
  · rw [c, Pi.single_eq_same, ← map_add, add_zero]
    exact congrArg _ (funext fun k => (add_assoc ..).symm)
  · rw [Pi.single_eq_of_ne c]; exact (add_zero _).symm
theorem element_ne {y : Vec 60 ZQ} (h : y ≠ 0) : coefficientElement y ≠ 0 := fun c => h <| by
  have back (v) : coefficients (coefficientElement v) = v := by
    rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  rw [← back y, c, map_zero]
theorem share_free (ρ : Path) (e : Party → Point) (i) : ({ ρ with e := e } : Path).share T N C i =
    coefficientElement fun k => (ρ.v24 T N C).opened (.ok k) + (ρ.point T N C i + e i).1 k := by
  unfold Path.share View.opened; rfl
/-- The run on a false list stores shares that are true but for the added value at party j. -/
theorem sure_false {test} (fit : Whole.Relay.Fit T N C) {j} (hj' : j ∈ honest N C) (y : Point) (e : P.coin = d.coin) (b : d.made.bit = 1)
    (h : Sizes T N C d.made f P) (gives : Gives g P) :
    Sure g ((Control.relay C (ledger test) o (falseList j y)).serve (answers T N C _ (cut T N C 29 fun _ _ _ v' => v'.K5 T N) d.whole)
      (false, Early.opening f x K, firstRest _)) fun z => ∃ t r, ∃ X : Party → RQ, TrueShares T d.made (honest N C) X ∧
        let X' i := X i + Pi.single (M := fun _ => RQ) j (coefficientElement y.1) i
        Lists N C t r X' 128 z.2.2.2.2.2 ∧ ∀ i ∈ honest N C, r i = some (X' i) := by
  let ρ := Whole.Relay.shifted d f x K P j y
  refine (sure_relay (ρ := ρ) fit gives ?_ fun ι low high s mid i hi => ?_).mono ?_
  · constructor <;> intros <;> first | rfl | (simp only [falseList, ρ, e, add_zero])
  · unfold cut; split_ifs with n
    · subst n
      refine Path.k5 (ρ := ρ) fit (Path.joined_shares (ρ := ρ) fit h (keeps_same (ρ := ρ) fun _ _ => rfl)) fun k lt => ?_
      show update (ρ.listed T N C) j (ρ.listed T N C j - (ρ.v29 T N C).list y) k = _
      unfold Path.listed
      by_cases c : k = j
      · subst c
        dsimp only [ρ]
        rw [update_self, if_neg (mem_honest.1 hj').2, if_pos lt, if_pos rfl, list_add, add_sub_cancel_right]
      · dsimp only [ρ]
        rw [update_of_ne c, if_pos lt, if_neg c, add_zero, ite_self]
    · exact passes (ρ := ρ) h (Path.k4_true (ρ := ρ) fit h (fun _ _ => rfl) fun _ => sum_eq_zero fun _ _ => mul_zero _) mid hi low high (fun _ => b)
        (fun c => absurd c n) fun _ => Path.check_all (ρ := ρ) fit (fun _ _ => rfl) e
  rintro z ⟨-, -, l, r, held, lists, rec⟩
  let ρ' : Path := { ρ with e := 0 }
  have moved : ρ.share T N C = fun i => ρ'.share T N C i + Pi.single (M := fun _ => RQ) j (coefficientElement y.1) i := funext fun i => by
    rw [share_free ρ ρ.e i, share_free ρ 0 i]
    generalize ρ.point T N C i = p, ρ.v24 T N C = v
    exact share_moved _ p y i j
  rw [moved] at lists rec
  exact ⟨_, r, ρ'.share T N C, Path.true_shares (ρ := ρ') fit (Path.opened_ok (ρ := ρ') h) rfl fun _ _ => rfl,
    (held.trans (ledger_fold l)).symm ▸ lists, rec⟩
theorem noOwnList : Control.NoOwnList := fun T N C D o h1 h2 h3 h4 many j hj y ne => by
  have hj' := Sharing.least_subset hj
  refine trial_ge _ fun d _ f x K P g e b h gives => sure_serve_bind.2 ((sure_false ⟨h1, h2, h3, h4⟩ hj' y e b h gives).mono ?_)
  rintro z ⟨t, r, X, true, ⟨la, lb⟩, rec⟩
  refine ⟨List.ne_nil_of_mem (lb j hj' j.isLt).choose_spec.1, fun w m => ⟨_, (la w m).2.1 ▸ key_eq many rec, ?_⟩⟩
  exact ((sum_single (M := RQ) hj X _).trans (congrArg (· + lagrange (least T N C) j • coefficientElement y.1)
    (true_sum (Nat.zero_lt_of_lt h3) many true))).trans_ne (moved_ne (M := RQ) (element_ne ne))
theorem noSharing : Control.NoSharing := fun T N C D o h1 h2 h3 h4 more j hj y ne => by
  refine trial_ge _ fun d _ f x K P g e b h gives => sure_serve_bind.2 ((sure_false ⟨h1, h2, h3, h4⟩ hj y e b h gives).mono ?_)
  rintro z ⟨t, r, X, true, ⟨la, lb⟩, -⟩
  have pos := Nat.zero_lt_of_lt h3
  obtain ⟨U, sub, m, size⟩ := set_with pos more.le hj
  obtain ⟨V, sub', size'⟩ := exists_subset_card_eq (s := (honest N C).erase j) (n := T) (by rw [card_erase_of_mem hj]; omega)
  have sub'' := sub'.trans (erase_subset ..)
  refine ⟨fun i => X i + Pi.single (M := fun _ => RQ) j (coefficientElement y.1) i, U, V, size, size', fun i n => ?_, ?_⟩
  · obtain ⟨w, a, rfl⟩ := lb i ((mem_union.1 n).elim (sub ·) (sub'' ·)) i.isLt
    exact ⟨w, a, rfl, (la w a).2.2.2⟩
  · have low : ∑ i ∈ V, lagrange V i • (X i + Pi.single (M := fun _ => RQ) j (coefficientElement y.1) i) = ringElement d.made.ok :=
      (sum_congr rfl fun i n => by rw [Pi.single_eq_of_ne (ne_of_mem_erase (sub' n)), add_zero]).trans (Sharing.opening_of pos true V sub'' size')
    exact (((sum_single (M := RQ) m X _).trans (congrArg (· + lagrange U j • coefficientElement y.1)
      (Sharing.opening_of pos true U sub size))).trans_ne (moved_ne (M := RQ) (element_ne ne))).trans_eq low.symm
end Graupel.Keygen.Whole.Joins.Relay
