import Graupel.Keygen.Joins.Witness.Release
import Graupel.Turns.Request.Witness.Claims
/-! # The two counts after key generation differ on one path -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold Whole Whole.Relay Whole.Joins.Relay
open Graupel.Control (Dealt Conf Player ReadUnder notingUnder Causing StepsOf sure_bind sure_map sure_serve_bind)
open Graupel.Release (Entry)
open Whole.Control (rate Sizes honestly)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {D α β : Type} {g : (z : Oracle) → z.Ans}

theorem mean_ne_zero {γ : Type} {p : PMF γ} {f : γ → ℝ≥0∞} {a} (m : a ∈ p.support) (h : f a ≠ 0) : mean p f ≠ 0 := fun e =>
  mul_ne_zero m h (ENNReal.tsum_eq_zero.1 e a)
/-- One path on which each value of the hash gives a good challenge. -/
theorem pos_at {G : After D α} {Q : Made → Prop} (A : Unit → Whole.Joins.Control.Player G α) (pos : 0 < rate T N C Q)
    (h : ∀ d ∈ Drawn.law.support, ∀ f x K P g, P.coin = d.coin → Q d.made → Sizes T N C d.made f P → Gives g P →
      (∀ y, GoodChallenge (sampleInBall (g (.inl (.H y))))) →
      Graupel.Control.Sure g ((A ()).serve (answers T N C G (Whole.Relay.own T N C) d.whole) (false, Early.opening f x K, Whole.Joins.firstRest G))
        fun r => Graupel.Control.Sure g ((Whole.Joins.host T N C (fun _ => True) G).last r.1 r.2.2) id) :
    0 < Whole.Joins.forge T N C (fun _ => True) G A := by
  have m : True ∈ PMF.support _ := (PMF.mem_support_iff _ _).2 (ENNReal.toReal_pos_iff.1 pos).1.ne'
  simp only [bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at m
  obtain ⟨κ, mκ, f, mf, ω, -, A₀, -, hv, -, bits, -, wt, -, fc, -, e⟩ := m
  obtain ⟨q, sz⟩ := of_eq_true e.symm
  obtain ⟨o, lucky⟩ : ∃ o : Out, GoodChallenge (sampleInBall o) :=
    Proof.Sign.cok_chal.1.elim fun o ho => ⟨o, by rw [← ho]; exact Proof.Sign.cok_chal⟩
  let g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z := fun
    | .inl (.H _) => o | .inl (.expandA _) => A₀ | .inl (.halvesSk _) => hv.1 | .inl (.halvesOk _) => hv.2
    | .inl z => z.dist.support_nonempty.some | .inr (.projection _) => bits | .inr (.claims _) => wt | .inr (.forms _) => fc
  let d : Whole.Drawn := ⟨κ, 0, ω, 0, 0⟩
  have md : d ∈ Drawn.law.support := Rates.mem_bind mκ (Rates.mem_bind (Rates.mem_unif _) (Rates.mem_bind (Rates.mem_unif _)
    (Rates.mem_bind (Rates.mem_unif _) (Rates.mem_bind (Rates.mem_unif _) (Rates.mem_pure _)))))
  have sure := sure_bind.2 (h d md f 0 0 ⟨ω, A₀, hv, bits, wt, fc⟩ g rfl q sz ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun _ => lucky)
  have full (z) : g z ∈ ((Whole.Joins.Control.under T N C G (Whole.Relay.own T N C)).ν z).support := by
    rcases z with z | z
    · exact Graupel.Control.law_full (fun z => g (.inl z)) z
    · cases z <;> exact Rates.mem_unif _
  refine lt_of_lt_of_eq ?_ (congrArg (fun a => Host.chance N C { Whole.Joins.host T N C (fun _ => True) G with answer := a } A) answer_eq)
  refine ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 ?_)
  refine (Trials.chance_eq (Whole.Joins.Control.under T N C G (Whole.Relay.own T N C)) N C A).trans_ne (mean_ne_zero md ?_)
  obtain ⟨r, mr, u⟩ := Graupel.Control.may_random (P := id) _ full (p := (Whole.Joins.Control.under T N C G (Whole.Relay.own T N C)).init >>= fun y =>
    (A y.1).serve (Early.known N C _ d.whole) (false, y.2) >>= fun r => (Whole.Joins.Control.under T N C G (Whole.Relay.own T N C)).last r.1 r.2.2)
    ⟨f, mf, 0, Rates.mem_unif _, 0, Rates.mem_unif _, sure.may⟩ (fun _ => none) nofun
  exact mean_ne_zero mr (by rw [show ind r.1 = 1 from if_pos u]; exact one_ne_zero)

/-! ## Both records -/
theorem sure_shadow {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → Prog Oracle Oracle.Ans (R x × σ)} {h' : (x : Q) → τ → Prog Oracle Oracle.Ans (R x × τ)}
    (π : σ → τ) (e : ∀ x s, h' x (π s) = (fun r => (r.1, π r.2)) <$> h x s) (p : Prog Q R β) {s P}
    (u : Graupel.Control.Sure g (p.serve h' (π s)) P) : Graupel.Control.Sure g (p.serve h s) fun r => P (r.1, π r.2) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b m => ih b (u b m)
  | ask x k ih =>
    have := sure_bind.1 u
    rw [e] at this
    exact sure_bind.2 ((sure_map.1 this).mono fun r v => ih r.1 v)
variable {p : Prop → Prop → Prop}
/-- The state of the game at answered attempts. -/
def second (s : (twoRecords (D := D) F T N C p).S) : (counted F T N C .answered D).S := ((s.1.1.1, s.1.1.2.1, s.2), s.1.2)
theorem first_answer (last) (x s) : closes (ended F T N C D .released (β := β) last) x (Prod.fst s) =
    (fun r => (r.1, r.2.1)) <$> closes (twoRecords (D := D) F T N C p) x s := by
  rcases x with (⟨i, run, x⟩ | z) | z
  · dsimp only [closes]
    rw [Functor.map_map]; exact (id_map _).symm
  · exact z.elim
  · rfl
theorem second_answer (last) (x s) : closes (ended F T N C D .answered (β := β) last) x (second s) =
    (fun r => (r.1, second r.2)) <$> closes (twoRecords (D := D) F T N C p) x s := by
  obtain ⟨⟨⟨u, w, l⟩, t⟩, l'⟩ := s
  rcases x with (⟨i, run, x⟩ | z) | z
  · dsimp only [closes, second, counted, Form.later, Later.over, Form.signing]
    split_ifs
    · simp only [via_map, serve_map, Functor.map_map]; rfl
    · simp only [via_pure, serve_pure, map_pure]
      rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  · exact z.elim
  · rfl
theorem both_stores (l : List (Stored D)) : let s := l.foldr (twoRecords (D := D) F T N C p).store (twoRecords F T N C p).init
    s.1 = l.foldr (counted F T N C .released D).store (counted F T N C .released D).init ∧
      second s = l.foldr (counted F T N C .answered D).store (counted F T N C .answered D).init := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons y l ih => exact ⟨congrArg ((counted F T N C .released D).store y) ih.1, (congrArg ((counted F T N C .answered D).store y) ih.2 :)⟩
theorem moved_eq : moved (D := D) F T N C .answered = moved (D := D) F T N C .released := funext fun x => by cases x <;> rfl
theorem both_sure {q : Player F T N β} {l : List (Stored D)} {last last' P P'}
    (one : Graupel.Control.Sure g ((q.via (moved (D := D) F T N C .released)).serve (closes (ended F T N C D .released (β := α) last))
      (l.foldr (counted F T N C .released D).store (counted F T N C .released D).init)) P)
    (two : Graupel.Control.Sure g ((q.via (moved (D := D) F T N C .answered)).serve (closes (ended F T N C D .answered (β := α) last'))
      (l.foldr (counted F T N C .answered D).store (counted F T N C .answered D).init)) P') :
    Graupel.Control.Sure g ((q.via (moved (D := D) F T N C .released)).serve (closes (twoRecords F T N C p))
      (l.foldr (twoRecords (D := D) F T N C p).store (twoRecords F T N C p).init)) fun r => P (r.1, r.2.1) ∧ P' (r.1, second r.2) := by
  rw [← (both_stores (p := p) l).1] at one
  rw [← (both_stores (p := p) l).2, moved_eq] at two
  exact (sure_shadow (h := closes (twoRecords (D := D) F T N C p)) Prod.fst (first_answer last) _ one).and
    (sure_shadow (h := closes (twoRecords (D := D) F T N C p)) (h' := closes (ended F T N C D .answered last')) second (second_answer last') _ two)

theorem separates : Separates := fun E F T N C t I msg few many good any has most inner pass x y fixed v' D d => by
  have sub : t.signers ⊆ honest N C := fun j m => mem_filter.2 ⟨mem_univ _, good j m⟩
  have enough := many.trans (card_le_card sub)
  have fit : Whole.Relay.Fit T N C := ⟨Graupel.Control.room_of many good, most, few, inner⟩
  let run (pk : PK) : Player F T N (ByAttempt Pick × Forgery types) :=
    Graupel.Control.stopped F T N (fun _ => v') pk t I msg t.signers >>= fun p => (p, ·) <$> Graupel.Control.breaker F T N pk msg
  have moves (pk) : Causing (StepsOf t.signers) (run pk) :=
    (Graupel.Control.among_stopped _ pk).then fun _ => (Graupel.Control.within_asks _).over fun _ => trivial
  have main (p : Prop → Prop → Prop) (Q : Made → Prop) (V : Prop → Prop) (hp : ∀ w w', V w → ¬ w' → p w w') (pos : 0 < rate T N C fun κ => κ.bit = 1 ∧ Q κ)
      (h : ∀ κ f g (Δ : Dealt), Q κ → f.key T N C = some (ringElement κ.ok) → (∃ s, Graupel.Control.Opens Δ.table.pk s) →
        ReadUnder (Count.released.test T N C f) (carrying 0) g (run Δ.table.pk) (Δ.start F C) [] fun r =>
          Graupel.Control.Sure g (Release.goal F T N r.2.2 r.1.2 r.2.1) fun w => (∃ a, (r.1.1 a).isSome) → V w) :
      0 < Whole.Joins.forge T N C (fun _ => True) (twoRecords (D := D) F T N C p)
        (Whole.Joins.Control.winning C _ d fun table => (run table.pk).via (moved (D := D) F T N C .released)) := by
    refine pos_at _ pos fun d₀ hd f x₀ K P g e q sz gives lucky => sure_serve_bind.2 ?_
    let ρ := Whole.Relay.plain d₀ f x₀ K P 0 fun _ J => J
    refine (sure_relays (ρ := ρ) fit gives (edits_honestly e) fun ι low high s mid j hj => passes (ρ := ρ) sz
      (Path.k4_true (ρ := ρ) fit sz (fun _ _ => rfl) fun _ => sum_eq_zero fun _ _ => mul_zero _) mid hj low high (fun _ => q.1)
      (fun _ => lists_plain (ρ := ρ) fit sz (keeps_same (ρ := ρ) fun _ _ => rfl) rfl rfl hj)
      fun _ => Path.check_all (ρ := ρ) fit (fun _ _ => rfl) e).mono ?_
    rintro z ⟨v, st, l, r, y₀, held, full, rec⟩
    refine sure_closing st ?_
    rw [held, v]
    let Δ := asDealt N C (ρ.v31 T N C).table (ρ.share T N C) y₀ ρ.K
    have key := (key_eq enough rec).trans (congrArg _ (true_sum (Nat.zero_lt_of_lt fit.few) enough
      (Path.true_shares (ρ := ρ) fit (Path.opened_ok (ρ := ρ) sz) rfl fun _ _ => rfl)))
    have opens : ∃ s, Graupel.Control.Opens Δ.table.pk s := ⟨_, opens_at hd sz⟩
    have picks : ReadUnder (Count.released.test T N C r) (carrying 0) (fun z => g (.inl z)) (run Δ.table.pk) (Δ.start F C) [] fun r =>
        ∃ a, (r.1.1 a).isSome := by
      refine (Graupel.Control.Plays.readUnder (D := Δ) (OnRequest.plays_picks (g := fun z => g (.inl z)) Δ (fun _ => pass ..) few many good any has
        (fun y => by with_reducible exact lucky y) _)
        .start).bind fun z u => Graupel.Control.ReadUnder.map (Graupel.Control.sure_all _ fun _ => ?_)
      exact any.imp fun a m => u.1 a m
    have one := sure_beside (last := fun _ _ => pure True) sub (moves _) (beside_start (c := .released) full ⟨_, fit.lead_mem⟩)
      ((h d₀.made r _ Δ q.2 key opens).and picks)
    have two := sure_beside (last := fun _ _ => pure True) sub (moves _) (beside_start (c := .answered) full ⟨_, fit.lead_mem⟩)
      (Graupel.Control.read_open (g := fun z => g (.inl z)) Δ (fun _ => pass ..) few many good any has fixed fun _ _ _ => trivial)
    refine (both_sure (p := p) one two).mono ?_
    rintro z ⟨⟨u, ⟨a, pick⟩, b⟩, u', a', b'⟩
    refine sure_bind.2 ((sure_last b a).mono fun w hw => sure_bind.2 ?_)
    have : Release.goal F T N z.2.2 z.1.2 z.2.1.1.2.1 = Release.goal F T N u'.2 z.1.2 u'.1 := by
      have e := b'.2.2.2.2.2; have log := b'.2.2.2.1
      dsimp only [second] at e log
      rw [e]; unfold Release.goal Model.forged; rw [log]
    rw [this]
    exact a'.mono fun w' hw' => ⟨b.2.2.1, pick, hp _ _ (hw pick) (hw' pick)⟩
  refine ⟨fun pos => main _ _ id (fun _ _ a b => ⟨a, b⟩) pos fun κ f g Δ q key opens => ?_,
    fun pos => main _ _ Not (fun _ _ a b => ⟨a, b⟩) pos fun κ f g Δ q key _ =>
      Graupel.Control.read_open Δ (fun _ => pass ..) few many good any has fixed fun _ _ _ => (test_iff fixed key ..).2 q⟩
  have := Graupel.Control.read_shut (F := F) (C := C) (g := g) (κ := carrying 0) (msg := msg) Δ (fun _ => pass ..) few many good any has
    (fun _ _ _ u => q ((test_iff fixed key ..).1 u)) opens
  refine sure_serve_bind.2 ((sure_serve_bind.1 this).mono fun _ u => ?_)
  exact Graupel.Control.ReadUnder.map (Graupel.Control.Sure.mono u fun _ v => v.mono fun _ a _ => a)
theorem release : Ordered ∧ Separates ∧ Decides ∧ Met := ⟨ordered, separates, decides, met⟩
end Graupel.Keygen.Joins.Control
