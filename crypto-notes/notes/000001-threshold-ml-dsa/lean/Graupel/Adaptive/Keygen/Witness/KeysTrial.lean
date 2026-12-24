import Graupel.Adaptive.Keygen.Witness.KeysBase
import Graupel.Keygen.Whole.Witness.Runs
import Graupel.Keygen.Whole.Proof.Laws.Chains
import Graupel.Adaptive.Whole.Witness.Controls
/-! # Key generation under adaptive corruption: from fixed answers to chances, and a signature after the run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Made Draw View Stream Coin Public)
open Graupel.Keygen.Whole.Planting (withCoins early)
open Graupel.Keygen.Whole.Control (rate Sizes)
open Graupel.Keygen.Whole.Relay (Gives rated sizes_free)
open Graupel.Control (Sure sure_bind sure_map sure_pure sure_random Opens)
open Graupel.Adaptive.Control (loose oraOf sure_valid)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group Keygen.Whole.Group.read Keygen.Whole.phi
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {tests : Tests} {M : Model (scheme F T N)} {α : Type}

/-! ## The six answers on the coins, drawn first -/
abbrev askLaw : (z : Ask) → PMF z.Ans := laws Query.law Stream.dist
/-- The table that holds these answers. -/
def sown (P : Public) : Tab Ask.Ans :=
  update (update (update (update (update (update (fun _ => none) (.inl (.inl (.expandA P.table.ρ))) (some P.A))
    (.inl (.inl (.halvesSk P.table.seed))) (some P.halves.1)) (.inl (.inl (.halvesOk P.table.seed))) (some P.halves.2))
    (.inr (.projection (P.coin 1))) (some P.bits)) (.inr (.claims (P.coin 2))) (some P.weights)) (.inr (.forms (P.coin 3))) (some P.factors)
theorem mean_sown (p : Code α) (ω : Fin 4 → Coin) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro askLaw) p fun _ => none) (fun r => φ r.1) =
      mean Keygen.Whole.Planting.answers fun y => mean (lawWith (ro askLaw) p (sown (withCoins ω y))) fun r => φ r.1 := by
  simp only [Keygen.Whole.Planting.answers, mean_bind', mean_pure']
  refine (early askLaw (.inl (.inl (.expandA ((ω 0).bytes 10)))) p _ rfl φ).trans (congrArg _ (funext fun A => ?_))
  refine Eq.trans ?_ (mean_unif_prod _).symm
  refine (early askLaw (.inl (.inl (.halvesSk ((ω 0).bytes 12)))) p _ (by simp) φ).trans (congrArg _ (funext fun a => ?_))
  refine (early askLaw (.inl (.inl (.halvesOk ((ω 0).bytes 12)))) p _ (by simp) φ).trans (congrArg _ (funext fun a' => ?_))
  refine (early askLaw (.inr (.projection (ω 1))) p _ (by simp) φ).trans (congrArg _ (funext fun b => ?_))
  refine (early askLaw (.inr (.claims (ω 2))) p _ (by simp) φ).trans (congrArg _ (funext fun w => ?_))
  exact early askLaw (.inr (.forms (ω 3))) p _ (by simp) φ
theorem gives_sown {P : Public} {g : (z : Ask) → z.Ans} (h : ∀ z, ∀ v ∈ sown P z, g z = v) : Gives (still g) P := by
  constructor <;> apply h <;> simp [sown, update_of_ne]

/-! ## The coins of the draws -/
theorem mean_tape (D : Tape) (G : (Party → Draw) → ℝ≥0∞) :
    mean (indep fun _ : Party => D.law) (fun ω => G (D.read ∘ ω)) = mean (indep fun _ => Draw.law) G := by
  rw [← D.fits, Keygen.Whole.Samplers.indep_eq, Keygen.Whole.Samplers.indep_eq, Subgaussian.pi_map, mean_map]
  rfl
theorem read_mem {ω : Party → D.Ω} (h : ω ∈ (indep fun _ : Party => D.law).support) (i) : D.read (ω i) ∈ Draw.law.support :=
  D.fits ▸ (PMF.mem_support_map_iff ..).2 ⟨_, Keygen.Whole.Samplers.mem_indep h i, rfl⟩
/-- A run that surely passes the test, whenever both bits are 1 and the sizes pass, passes it at the static rate. -/
theorem trial_ge (p : Player T N D F α) (test : Made → α → Stand T N D F → Code Prop)
    (h : ∀ d ∈ Keygen.Whole.Drawn.law.support, ∀ u (ω : Party → D.Ω), (∀ i, D.read (ω i) ∈ Draw.law.support) → ∀ x K (P : Public),
      P.coin = d.coin → d.made.bit = 1 → Sizes T N ∅ d.made (D.read ∘ ω) P → ∀ g : (z : Ask) → z.Ans, Gives (still g) P →
      Sure g (p.serve (answers T N D F tests M d u) (false, ω, Run.start (D.read ∘ ω) x K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, []))
        fun r => Sure g (test d.made r.1 r.2.2) id) : rate T N ∅ (·.bit = 1) ≤ trial T N D F tests M p test := by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1 ?_
  rw [Env.ofReal_pr, Env.law_true]
  refine le_trans (le_of_eq (b := mean Keygen.Whole.Drawn.law fun d => mean (indep fun _ => Draw.law) fun f =>
    mean Keygen.Whole.Planting.answers fun y => ind (d.made.bit = 1 ∧ Sizes T N ∅ d.made f (withCoins d.coin y))) ?_) ?_
  · rw [show rate T N ∅ (·.bit = 1) = rated fun κ f P => κ.bit = 1 ∧ Sizes T N ∅ κ f P from rfl, rated,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
    simp only [Keygen.Whole.Drawn.law, Keygen.Whole.Planting.answers, withCoins, mean_bind', mean_pure', mean_const]
    exact congrArg _ (funext fun _ => mean_comm ..)
  refine le_trans ?_ (Eq.ge (mean_pure ..))
  refine le_trans ?_ (mean_bind ..).ge
  refine mean_mono _ fun d hd => le_trans ?_ (mean_bind ..).ge
  refine le_mean _ fun u _ => le_trans ?_ (mean_bind ..).ge
  rw [← mean_tape D]
  refine mean_mono _ fun ω hω => le_trans ?_ (mean_bind ..).ge
  refine le_mean _ fun x _ => le_trans ?_ (mean_bind ..).ge
  refine le_mean _ fun K _ => le_trans ?_ (mean_sown (p.serve (answers T N D F tests M d u)
    (false, ω, Run.start (D.read ∘ ω) x K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, []) >>= fun r => test d.made r.1 r.2.2) d.coin ind).ge
  refine mean_mono _ fun y _ => le_mean _ fun r m => ind_mono fun c => ?_
  exact sure_random askLaw _ _ (fun g e => sure_bind.2 (h d hd u ω (read_mem hω) x K _ rfl c.1 c.2 g (gives_sown e))) r m

/-! ## A signature after the run -/
variable {g : (z : Ask) → z.Ans} {d : Keygen.Whole.Drawn} {u : Party → Held}
/-- Calls of oracles and streams leave the state alone. -/
theorem sure_asks {p : Keygen.Whole.Code α} {P : α → Prop} (h : Sure (still g) p P) (s : Bool × Stand T N D F) :
    Sure g ((asks T N D F p).serve (answers T N D F tests M d u) s) fun y => P y.1 ∧ y.2 = s := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih =>
    rcases z with z | z
    exacts [sure_bind.2 (sure_map.2 (Keygen.Whole.Relay.sure_pos trivial (ih _ h))), ih _ h]
/-- The log holds falls alone. -/
def Quiet (w : Log (scheme F T N)) : Prop := ∀ e ∈ w.events, ∃ i, e = .corrupt i
theorem Quiet.idle {w : Log (scheme F T N)} (h : Quiet w) (i run c) : ¬ w.Started i run c :=
  fun ⟨_, _, m⟩ => let ⟨_, e⟩ := h _ m; nomatch e
/-- The answers of the oracles of signing. -/
def onSigning (g : (z : Ask) → z.Ans) (z : Query) : z.Ans := g (.inl z)
theorem sure_query {p : Prog Query Query.Ans α} {P} (h : Sure (onSigning g) p P) : Sure g (onQuery p) P := h.via fun _ => rfl
theorem bad_le {M : Model (scheme F T N)} (fixed : ¬ M.mobile) {w : Config (scheme F T N)} (k : Threshold.Holding types) :
    #{c ∈ k.com.parties | ¬ M.Honest w.log k c} ≤ #(fallen T N F w) := card_le_card fun c m => by
  have : w.log.Corrupt c := by simpa [Model.Honest, Log.Party, scheme, fixed] using (mem_filter.1 m).2
  exact mem_filter.2 ⟨mem_univ _, this⟩
theorem line_same {w : Log (scheme F T N)} (quiet : Quiet w) {b k k'} (l : M.Line w b k k') : k' = k := by
  cases l with
  | first => rfl
  | next _ _ _ s => obtain ⟨_, -, _, _, s, -⟩ := s; exact (quiet.idle _ _ _ s).elim
variable {w : Config (scheme F T N)} {pk : PK} {msg : Bytes} {σ : Sig}
/-- With fewer than T falls and no step, a valid signature counts at each count. -/
theorem sure_counts (quiet : Quiet w.log) (pub : w.log.pub.pk = pk) (few : #(fallen T N F w) < T) (c : Count) (l)
    (valid : Sure (oraOf (onSigning g)) (accepts (fun x => call (Oracle.H x)) 55 pk msg σ) id) :
    Sure g (onQuery ((model F T N).forged 4 (c.new T N F l) ⟨⟨pk, committee T N⟩, msg, σ⟩ w)) id := by
  have short {P : Party → Prop} (no : ∀ c, ¬ P c) : ¬ (model F T N).Enough w.log ⟨pk, committee T N⟩ P := fun enough =>
    (few.trans_le (enough.trans (le_trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (·.resolve_left (no c))))
      (bad_le (M := model F T N) id _)))).false
  have new {did} (no : ∀ c r, ¬ did c r) : (model F T N).New w.log did true 4 ⟨⟨pk, committee T N⟩, msg, σ⟩ := fun k u => by
    rw [line_same quiet u]; rintro ⟨r, -, enough, -⟩; exact short (no · r) enough
  refine sure_query (sure_valid (valid.mono fun _ v => ⟨⟨v, .inl (pub ▸ rfl), fun k u => ?_⟩, ?_⟩))
  · obtain rfl : k = ⟨pk, committee T N⟩ := by
      induction u with
      | first => rfl
      | next _ s ih => obtain ⟨_, s⟩ := s; exact (short (fun _ ⟨_, _, _, s⟩ => quiet.idle _ _ _ s) (ih ▸ s)).elim
    exact (bad_le (M := model F T N) id _).trans_lt few
  · cases c
    · exact fun _ => new fun _ _ ⟨_, _, _, s, _⟩ => quiet.idle _ _ _ s
    · exact fun _ => new fun _ _ ⟨_, _, _, _, s, _⟩ => quiet.idle _ _ _ s
    · exact fun _ _ => new fun _ _ ⟨_, _, s, _⟩ => quiet.idle _ _ _ s
/-- With at most T falls and no step, a valid signature is one that nobody asked for. -/
theorem sure_unasked (quiet : Quiet w.log) (pub : w.log.pub.pk = pk) (few : #(fallen T N F w) ≤ T)
    (valid : Sure (oraOf (onSigning g)) (accepts (fun x => call (Oracle.H x)) 55 pk msg σ) id) :
    Sure g (onQuery ((loose F T N).unapproved 0 ⟨⟨pk, committee T N⟩, msg, σ⟩ w)) id := by
  refine sure_query (sure_valid (M := loose F T N) (level := 0) (P := id) (Q := fun w => (loose F T N).New w w.Approved false 0)
    (valid.mono fun _ v => ⟨⟨v, .inl (pub ▸ rfl), fun k u => ?_⟩, fun k u => ?_⟩))
  · obtain rfl : k = ⟨pk, committee T N⟩ := by
      cases u with
      | first => rfl
      | next _ s => obtain ⟨_, _, _, _, _, _, s⟩ := s; exact (quiet.idle _ _ _ s).elim
    exact (bad_le (M := loose F T N) id _).trans few
  · rintro ⟨_, -, _, -, _, -, _, s⟩; exact quiet.idle _ _ _ s
/-- The signature with the nonce 0 keeps the state, and it passes the goals. -/
theorem sure_sign {s : Vec 5 Fq} (u₀ : Bool × Stand T N D F) (quiet : Quiet u₀.2.2.2.1.log) (pub : u₀.2.2.2.1.log.pub.pk = pk)
    (stored : u₀.2.2.1.handle.isSome) (opens : Opens pk s) (msg : Bytes) :
    Sure g (((⟨⟨pk, committee T N⟩, msg, ·⟩) <$> asks T N D F (Keygen.Whole.onOracle (Reuse.signZero pk msg s))).serve
      (answers T N D F tests M d u) u₀) fun r : Forgery types × _ => r.2 = u₀ ∧
        (#(fallen T N F u₀.2.2.2.1) < T → ∀ loads c, Sure g ((host T N loads D F c).last r.1 r.2.2) id) ∧
        (#(fallen T N F u₀.2.2.2.1) ≤ T → ∀ κ, Sure g (unasked T N D F (loose F T N) κ r.1 r.2.2) id) := by
  rw [serve_map]
  refine sure_map.2 ((sure_asks (P := fun σ => Sure (oraOf (onSigning g)) (accepts (fun x => call (Oracle.H x)) 55 pk msg σ) id)
    (Sure.via (g := oraOf (onSigning g)) (g' := still g) (r := fun z => call (Sum.inl z)) (fun _ => rfl) ((Reuse.sure_signZero _).mono fun _ e => e ▸ Reuse.signedZero_accepted opens)) u₀).mono ?_)
  rintro ⟨σ, _⟩ ⟨valid, rfl⟩
  exact ⟨rfl, fun few _ c => sure_map.2 ((sure_counts quiet pub few c _ valid).mono fun _ v => ⟨stored, v⟩),
    fun few _ => sure_map.2 ((sure_unasked quiet pub few valid).mono fun _ v => ⟨stored, v⟩)⟩
end Graupel.Adaptive.Keygen.Control
