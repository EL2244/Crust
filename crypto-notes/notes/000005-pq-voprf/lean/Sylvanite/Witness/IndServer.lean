import Sylvanite.Witness.ClientGames
import Sylvanite.Proof.Math.Live.EndFinal
import Sylvanite.Proof.Math.Final.LazyCosts
import Sylvanite.Proof.Math.Final.Strings.Laws
import Sylvanite.Spec.Lemmas.Math.Leak.Results
import Sylvanite.Proof.Headline
import Sylvanite.Proof.HeadlineLeak
import Sylvanite.Spec.Leak.Extra
import Sylvanite.Proof.Math.Tokens.SuiteLaws
/-!
An honest server inside the adversary of the games on client programs. It makes its key and its responses with hash calls,
within small counts, and in every suite a session with it fails with probability at most 2^-78.
-/
open ENNReal
namespace Sylvanite.Ind.Server
open Final Final.Model Final.Scheme Bridge
open _root_.Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
set_option exponentiation.threshold 512
variable {Q : Type} {R : Q → Type} {Leak Leak' K α : Type} {H : ∀ q, R q}

/-- KeyGen on a fresh seed: the secret key, the public key and its reference. -/
noncomputable def make (T : Scheme Q R Leak) : Comp Q R (Option (T.SK × Bytes × Bytes)) := do
  let seed ← coin T.seed
  (fun o => o.2.map fun k => (k.1, k.2, T.ref k.1)) <$> T.keyGen seed

/-- BlindEvaluate. -/
def reply (T : Scheme Q R Leak) (t : Bytes) (k : T.SK) (req : Bytes) : Comp Q R Bytes := (·.2.getD []) <$> T.blindEval k t req

section
variable (S : Scheme Q R Leak) (mk : Comp Q R (Option (K × Bytes × Bytes))) (ans : K → Bytes → Comp Q R Bytes)

/-- The last step of a session: Finalize gives `n` outputs. -/
def closes (n : ℕ) (st : S.St) (p : Bytes) : Comp Q R Bool := (·.1.2.any (·.length = n)) <$> S.finalize st p

def blinds (a : Bytes → Comp Q R Bytes) (t : Bytes) (x : List Bytes) (ck : S.CK) : Comp Q R Bool := do
  let o ← S.blind ck t x
  o.2.elim (pure false) fun o => a o.1 >>= closes S x.length o.2

def loads (pk r : Bytes) (k : S.CK → Comp Q R Bool) : Comp Q R Bool := do
  let o ← S.validate pk (some r)
  (o.2.filter (S.cref · = r)).elim (pure false) k

/-- A client of `S` accepts the key that `mk` makes, sends a request and accepts the response of `ans`, with one output for each
input. -/
def session (t : Bytes) (x : List Bytes) : Comp Q R Bool := do
  let o ← mk
  o.elim (pure false) fun k => loads S k.2.1 k.2.2 (blinds S (ans k.1) t x)
end

/-! ### Sums of failures -/

theorem bind_le {c : Comp Q R α} {k a b d : α → Comp Q R Bool}
    (h : ∀ x, (k x).eval H false ≤ (a x).eval H false + (b x).eval H false + (d x).eval H false) :
    (c >>= k).eval H false ≤ (c >>= a).eval H false + (c >>= b).eval H false + (c >>= d).eval H false := by
  simp only [eval_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _

/-- A step that belongs to one session. -/
theorem step_le {c : Comp Q R α} {k a : α → Comp Q R Bool} {e : ℝ≥0∞}
    (h : ∀ x, (k x).eval H false ≤ (a x).eval H false + e) : (c >>= k).eval H false ≤ (c >>= a).eval H false + e := by
  have : e = ∑' x, c.eval H x * e := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [this]
  simp only [eval_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _

theorem step_le' {c : Comp Q R α} {k a : α → Comp Q R Bool} {e : ℝ≥0∞}
    (h : ∀ x, (k x).eval H false ≤ e + (a x).eval H false) : (c >>= k).eval H false ≤ e + (c >>= a).eval H false := by
  rw [add_comm]; exact step_le fun x => (h x).trans_eq (add_comm ..)

theorem skip_le {c : Comp Q R α} {k : α → Comp Q R Bool} {e : ℝ≥0∞}
    (h : ∀ x, (k x).eval H false ≤ e) : (c >>= k).eval H false ≤ e := by
  simpa using step_le (H := H) (c := c) (k := k) (a := fun _ => pure true) (e := e) fun x => (h x).trans le_add_self

theorem lost (c : Comp Q R Bool) (e) : c.eval H false ≤ (pure false : Comp Q R Bool).eval H false + e :=
  (PMF.coe_le_one ..).trans (by simp)

theorem mono {c : Comp Q R α} {k a : α → Comp Q R Bool} (h : ∀ x ∈ (c.eval H).support, (k x).eval H false ≤ (a x).eval H false) :
    (c >>= k).eval H false ≤ (c >>= a).eval H false := by
  simp only [eval_bind, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases m : x ∈ (c.eval H).support
  · exact mul_le_mul_right (h x m) _
  · simp [(PMF.apply_eq_zero_iff ..).2 m]

section
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The random oracle, classical or quantum, as programs that only ask classical queries see it. -/
def Random (M : Model Q R) : Prop := ∀ c : Comp Q R Bool, M.run (hon c) = (rom Q R).run (hon c)

theorem apply_eq (p : PMF Bool) (z) : p z = Pr p (· = z) := by simp [Pr, PMF.toOuterMeasure_apply_singleton]

theorem random_rom : Random (rom Q R) := fun _ => rfl

theorem random_qrom (Y) : Random (qrom R Y) := fun c => PMF.ext fun z => by
  rw [apply_eq, apply_eq, (Average.rom (Q := Q) (R := R)).avg]
  refine ((Average.rom.extend ..).avg _ _).trans ?_
  exact MeasureTheory.lintegral_congr fun ω => congrArg (Pr · _) ((at_run_hon ..).trans (at_run_hon ..).symm)

theorem Random.le {M : Model Q R} (h : Random M) {c a b d : Comp Q R Bool}
    (l : ∀ H, c.eval H false ≤ a.eval H false + b.eval H false + d.eval H false) :
    M.run (hon c) false ≤ (rom Q R).run (hon a) false + (rom Q R).run (hon b) false + (rom Q R).run (hon d) false := by
  let A := Average.rom (Q := Q) (R := R)
  simp only [h c, apply_eq, A.avg] at l ⊢
  rw [← MeasureTheory.lintegral_add_left (A.meas ..), ← MeasureTheory.lintegral_add_right _ (A.meas ..)]
  exact MeasureTheory.lintegral_mono fun ω => by simpa only [at_run_hon] using l _
end

theorem one_le {p : PMF Bool} {ε} (h : p false ≤ ε) : 1 - ε ≤ p true := by
  have := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at this
  exact tsub_le_iff_right.2 (this.ge.trans (add_le_add le_rfl h))

/-! ### A session fails no more often than an honest run -/

theorem session_congr (S : Scheme Q R Leak) {mk mk' : Comp Q R (Option (K × Bytes × Bytes))} {ans ans' : K → Bytes → Comp Q R Bytes}
    (h : mk.eval H = mk'.eval H) (h' : ∀ k r, (ans k r).eval H = (ans' k r).eval H) (t x) :
    (session S mk ans t x).eval H = (session S mk' ans' t x).eval H := by
  simp only [session, loads, blinds, eval_bind, h]
  congr 1; funext o
  rcases o with _ | k; · rfl
  simp only [Option.elim, eval_bind]
  congr 1; funext o
  rcases o.2.filter _ with _ | ck; · rfl
  simp only [blinds, eval_bind]
  congr 1; funext o
  rcases o.2 with _ | o; · rfl
  simp only [Option.elim, eval_bind, h']

theorem mapM_length {ι} (c : ι → Comp Q R α) (l : List ι) : ∀ v ∈ ((l.mapM c).eval H).support, v.length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, eval_bind, PMF.mem_support_bind_iff]
    rintro v ⟨x, -, w, hw, e⟩
    obtain rfl : v = x :: w := by simpa using e
    simp [ih w hw]

theorem session_le (S : Scheme Q R Leak) {ok t x} (o : ok t x)
    (pin : ∀ pk r l ck, (l, some ck) ∈ ((S.validate pk (some r)).eval H).support → S.cref ck = r) :
    (session S (make S) (reply S t) t x).eval H false ≤ (S.honest ok fun _ _ => pure (t, x)).eval H false := by
  simp only [session, make, Scheme.honest, bind_assoc, bind_map_left]
  refine mono fun seed _ => mono ?_
  rintro ⟨l, _ | ⟨sk, pk⟩⟩ -
  · exact le_rfl
  simp only [Option.map_some, Option.elim, pure_bind, if_pos o, loads, Scheme.checked, Scheme.session, Scheme.request, bind_assoc]
  refine mono ?_
  rintro ⟨l, _ | ck⟩ m
  · exact le_rfl
  simp only [Option.filter, pin _ _ _ _ m, decide_true, if_true, blinds, bind_map_left]
  refine mono ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩ -
  · exact le_rfl
  simp only [Option.elim, reply, bind_map_left, bind_assoc]
  refine mono ?_
  rintro ⟨l, _ | p⟩ -
  · simpa using lost (H := H) _ 0
  simp only [Option.getD_some, closes, map_eq_pure_bind, bind_assoc]
  refine mono ?_
  rintro ⟨⟨l, _ | ys⟩, st⟩ -
  · exact le_rfl
  by_cases e : ys.length = x.length
  · simp [e]
  · simp only [pure_bind]
    refine (PMF.coe_le_one ..).trans (ge_of_eq ?_)
    rw [PMF.apply_eq_one_iff]
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun b m => ?_⟩
    simp only [eval_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨v, hv, m⟩ := m
    have := mapM_length _ _ v hv
    obtain rfl : b = _ := by simpa using m
    exact decide_eq_false fun z => e (by simpa [z] using this)

theorem via {β γ δ} {c : Comp Q R α} {c' : Comp Q R β} {u : α → γ} {v : β → γ} (h : (u <$> c).eval H = (v <$> c').eval H)
    (K : γ → Comp Q R δ) {k : α → Comp Q R δ} (e : ∀ a, (k a).eval H = (K (u a)).eval H) :
    (c >>= k).eval H = (c' >>= fun a => K (v a)).eval H := by
  rw [← bind_map_left v c' K, eval_bind _ (v <$> c'), ← h, ← eval_bind, bind_map_left, eval_bind, eval_bind, funext e]

/-- Clients that return the same results. -/
theorem session_same {S : Scheme Q R Leak} {S' : Scheme Q R Leak'} (g : S'.CK → S.CK) (f : S'.St → S.St)
    (hc : ∀ k, S.cref (g k) = S'.cref k)
    (hv : ∀ pk r, ((·.2.map g) <$> S'.validate pk r).eval H = (Prod.snd <$> S.validate pk r).eval H)
    (hb : ∀ k t x, ((·.2.map (Prod.map id f)) <$> S'.blind k t x).eval H = (Prod.snd <$> S.blind (g k) t x).eval H)
    (hf : ∀ st p, ((·.1.2) <$> S'.finalize st p).eval H = ((·.1.2) <$> S.finalize (f st) p).eval H)
    (mk : Comp Q R (Option (K × Bytes × Bytes))) (ans t x) : (session S' mk ans t x).eval H = (session S mk ans t x).eval H := by
  simp only [session, eval_bind]
  congr 1; funext o
  rcases o with _ | k; · rfl
  refine via (hv ..) (fun o => (o.filter (S.cref · = k.2.2)).elim (pure false) (blinds S (ans k.1) t x)) ?_
  rintro ⟨l, _ | ck⟩; · rfl
  simp only [Option.map_some, Option.filter, hc]
  split; swap; · rfl
  refine via (hb ..) (fun o => o.elim (pure false) fun o => ans k.1 o.1 >>= closes S x.length o.2) ?_
  rintro ⟨l, _ | o⟩; · rfl
  simp only [Option.map_some, Option.elim, eval_bind]
  congr 1; funext p
  have := congrArg (PMF.map (·.any (·.length = x.length))) (hf o.2 p)
  simp only [← eval_map, Functor.map_map] at this
  exact this

theorem completed_snd (E : View → Comp Q R (Leak → Leak')) (v) (c : Comp Q R (Leak × α)) :
    (Prod.snd <$> completed E v c).eval H = (Prod.snd <$> c).eval H := by
  simp only [completed, map_bind, Functor.map_map, eval_bind, eval_map]
  congr 1; funext r
  exact PMF.bind_const ..

theorem session_addLeak (S : Scheme Q R Leak) (E : View → Comp Q R (Leak → Leak')) (mk : Comp Q R (Option (K × Bytes × Bytes))) (ans t x) :
    (session (S.addLeak E) mk ans t x).eval H = (session S mk ans t x).eval H := by
  refine session_same (S := S) (S' := S.addLeak E) id Prod.fst (fun _ => rfl) (fun _ _ => ?_) (fun _ t x => ?_) (fun st p => ?_) ..
  · simpa only [Option.map_id, id] using completed_snd E ..
  · refine Eq.trans ?_ (completed_snd E (.blind t.length (x.map List.length)) _)
    rw [Functor.map_map]; congr 2; funext ⟨_, o⟩; cases o <;> rfl
  · simpa only [← eval_map, Functor.map_map] using congrArg (PMF.map Prod.fst)
      (completed_snd (H := H) E (.finalize st.2 p) ((fun o => (o.1.1, o.1.2, o.2)) <$> S.finalize st.1 p))

theorem session_results {P} {C : Consts P} {N W Good β} {Y : Parties C N Sylvanite.Leak.Shown} {Y' : Parties C N ℕ}
    (r : Sylvanite.Leak.SameResults Y Y')
    (mk : Comp Bytes (RB Bytes Block) (Option (K × Bytes × Bytes))) (ans t x O) :
    (session (scheme W Y Good β) mk ans t x).eval O = (session (scheme W Y' Good β) mk ans t x).eval O := by
  have low {α γ δ} {c : (C.seeding N).M α} {c' : (C.seeding N).M γ} {u : α → δ} {v : γ → δ} (e : u <$> c = v <$> c') {ε} (w : δ → ε) :
      (fun a => w (u a)) <$> (liftR c : Comp (TQ C N) (TR C N) _).subst β.lower =
        (fun a => w (v a)) <$> (liftR c' : Comp (TQ C N) (TR C N) _).subst β.lower := by
    simpa only [liftR, subst_map, Functor.map_map] using congrArg (fun c => w <$> (liftR c : Comp (TQ C N) (TR C N) _).subst β.lower) e
  refine session_same (S := scheme W Y' Good β) (S' := scheme W Y Good β) id id (fun _ => rfl) (fun pk z => congrArg _ ?_)
    (fun k t x => congrArg _ ?_) (fun st p => congrArg _ ?_) ..
  · simp only [scheme, Final.typed, subst_map, Functor.map_map, Option.map_id, id]
    exact low (r.validate pk) (Option.filter _)
  · simp only [scheme, Final.typed, subst_map, subst_bind, map_bind, Functor.map_map, Prod.map_id, Option.map_id, id]
    congr 1; funext rnd
    exact low ((r.blind k t x rnd).trans (id_map _).symm) fun o => o.2.map (Prod.map id some)
  · cases st; · rfl
    simp only [scheme, Final.typed, subst_map, Functor.map_map, id]
    exact low (r.finalize _ p) (Option.map _)

/-! ### The suites -/

variable (s : SuiteId)

/-- The server of the suite, in the form that hashes only the strings that it reads. -/
noncomputable abbrev keys := make s.D.lazySpec
noncomputable abbrev answers := reply s.D.lazySpec

theorem keys_cost : (keys s).QBound (2 ^ 41) := (Cost.coin ..).bind' (fun _ => ((s.lazy_costs _).keyGen _).map _) (m := 2 ^ 41) (n := 0) le_rfl
theorem answers_cost (t k r) : (answers s t k r).QBound (2 ^ 23) := ((s.lazy_costs _).blindEval ..).map _

theorem spec_le {t x} (o : Allowed s.P.nMain s.tagged t x) (O) : (session s.D.spec (keys s) (answers s t) t x).eval O false ≤
    (s.D.spec.honest (Allowed s.P.nMain s.tagged) fun _ _ => pure (t, x)).eval O false := by
  have k (z) : (s.D.lazySpec.keyGen z).eval O = (s.D.spec.keyGen z).eval O :=
    ((s.clientLaws.reads' O).keyGen z).trans ((s.clientLaws.reads O).keyGen z).symm
  have e (k r) : (s.D.lazySpec.blindEval k t r).eval O = (s.D.spec.blindEval k t r).eval O :=
    ((s.clientLaws.reads' O).blindEval ..).trans ((s.clientLaws.reads O).blindEval ..).symm
  refine le_of_eq_of_le (congrArg (· false) (session_congr _ (mk' := make s.D.spec) (ans' := reply s.D.spec t)
    ((eval_bind ..).trans ((congrArg _ (funext fun z => (eval_map ..).trans ((congrArg _ (k z)).trans (eval_map ..).symm))).trans (eval_bind ..).symm))
    (fun _ _ => (eval_map ..).trans ((congrArg _ (e ..)).trans (eval_map ..).symm)) ..))
    (session_le _ o ((show Tok.Laws s.D.spec (2 ^ 31) from Tok.plain_laws (T := s.setting) s.clientLaws).validate O))

theorem session_specL (mk : Comp Bytes (RB Bytes Block) (Option (K × Bytes × Bytes))) (ans t x O) :
    (session s.D.specL mk ans t x).eval O = (session s.D.spec mk ans t x).eval O :=
  session_results (Sylvanite.Leak.parties_results s.leakCores.ok _) ..

/-- An honest run on inputs of the lengths that the suite allows. -/
theorem honest_small {t x} : Rom.run (hon (s.D.spec.honest (Allowed s.P.nMain s.tagged) fun _ _ => pure (t, x))) false ≤ 1 / 2 ^ 78 := by
  refine (s.apiLive (q := 0) (T := 2 ^ 42) (fun _ _ => .pure ..) le_rfl).trans ?_
  simp only [← one_div]
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one]
  cases s <;> norm_num [SuiteId.runBits, SuiteId.blindBits, SuiteId.tagBits]

/-- A run that fails only if one of three sessions with the server fails. -/
theorem small {M : Model Bytes (RB Bytes Block)} (h : Random M) {S : Scheme Bytes (RB Bytes Block) Leak} {t x y c}
    (e : ∀ x O, (session S (keys s) (answers s t) t x).eval O = (session s.D.spec (keys s) (answers s t) t x).eval O)
    (hx : Allowed s.P.nMain s.tagged t x) (hy : Allowed s.P.nMain s.tagged t y)
    (l : ∀ O, c.eval O false ≤ (session S (keys s) (answers s t) t x).eval O false + (session S (keys s) (answers s t) t y).eval O false +
      (session S (keys s) (answers s t) t x).eval O false) : 1 - 1 / 2 ^ 76 ≤ M.run (hon c) true := by
  refine one_le ((h.le fun O => (l O).trans ?_).trans ((add_le_add (add_le_add (honest_small s (t := t) (x := x))
    (honest_small s (t := t) (x := y))) (honest_small s (t := t) (x := x))).trans ?_))
  · simp only [e]; exact add_le_add (add_le_add (spec_le s hx O) (spec_le s hy O)) (spec_le s hx O)
  · rw [← toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [toReal_add, toReal_div, toReal_pow, toReal_ofNat, toReal_one]
    norm_num

/-- Two different lists of inputs with equal lengths are allowed in every suite. -/
theorem inputs : ∃ x y, x ≠ y ∧ x.map List.length = y.map List.length ∧ Allowed s.P.nMain s.tagged [] x ∧ Allowed s.P.nMain s.tagged [] y :=
  ⟨.replicate s.P.nMain [0], .replicate s.P.nMain [1], by cases s <;> decide, by simp, ⟨by simp, fun _ => rfl, by simp, by simp⟩,
    ⟨by simp, fun _ => rfl, by simp, by simp⟩⟩

end Sylvanite.Ind.Server
