import SeedEngine.Specified.Proof.HopsEndsLow
import Common.Tools.OracleTable
import Common.Tools.StatDistBind
/-! Code that reads the tuple on short streams only may be given the tuple, at the chance that a short stream is drawn. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β : Type}
variable {C : Finset G.Sets} {F : S.short.Fn} {short : Finset G.Tail} {now : Bool} {g : S.long.Streams}
  {d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg}

theorem hopsTuples_blind {D : HopsRun S α} (h : HopsRunBlind short D) (t : HopsShelf S) :
    D.serve (hopsBelow C F now (· ∈ short) g d) t = D.serve (hopsBelow C F now (fun _ => True) g d) t := by
  induction D generalizing t with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) t)
  | ask c f ih =>
    have rest (e : hopsBelow C F now (· ∈ short) g d c t = hopsBelow C F now (fun _ => True) g d c t)
        (hf : ∀ a, HopsRunBlind short (f a)) : (Prog.ask c f).serve (hopsBelow C F now (· ∈ short) g d) t =
        (Prog.ask c f).serve (hopsBelow C F now (fun _ => True) g d) t := by
      simp only [Prog.serve, e, fun a t => ih a (hf a) t]
    rcases c with z | z | (z | u) | n | ⟨a, x⟩
    case code.inl =>
      refine congrArg (Prog.ask z) (funext fun a => ?_)
      show (f (hopsDrop (· ∈ short) z a)).serve _ t = (f (hopsDrop (fun _ => True) z a)).serve _ t
      rw [hopsDrop_true, (h a).1]
      exact ih a (h a).2 t
    all_goals exact rest rfl h

variable (short) in
/-- The answer holds a short stream. -/
def hopsTuplesShort : (z : G.Hash) → Hash.Ans G z → Prop
  | .chain .., a => a.2.2 ∈ short
  | .coin .., a => a.2 ∈ short
  | _, _ => False

variable (short) in
/-- The table holds a short stream. -/
def hopsTuplesBad (T : Tab (Hash.Ans G)) : Prop := ∃ z v, T z = some v ∧ hopsTuplesShort short z v

/-- The calls whose answers hold a stream. -/
def hopsTuplesMark : G.Hash → Bool
  | .chain .. | .coin .. => true
  | _ => false

theorem hopsTuples_stay {T : Tab (Hash.Ans G)} (h : hopsTuplesBad short T) (z : G.Hash) :
    ∀ r ∈ (ro (Hash.law G) z T).support, hopsTuplesBad short r.2 := fun r hr => by
  obtain ⟨y, v, e, s⟩ := h
  obtain ⟨a, b⟩ := mem_ro _ hr
  refine ⟨y, v, ?_, s⟩
  by_cases c : y = z
  · subst c; rw [a, update_self, b v e]
  · rw [a, update_of_ne c, e]

theorem hopsTuples_rare (z : G.Hash) : mean (Hash.law G z) (fun v => ind (hopsTuplesShort short z v)) ≤
    (hopsTuplesMark z).toNat * ((#short : ℝ≥0∞) / Fintype.card G.Tail) := by
  have one : mean (unif G.Tail) (fun t => ind (t ∈ short)) ≤ (#short : ℝ≥0∞) / Fintype.card G.Tail :=
    mean_unif_set (short : Set G.Tail) #short (Set.encard_coe_eq_coe_finsetCard short).le
  cases z with
  | name x => exact (mean_le _ fun _ _ => (ind_neg id).le).trans zero_le
  | link g j i h b => exact (mean_le _ fun _ _ => (ind_neg id).le).trans zero_le
  | chain r g e =>
    simp only [Hash.law, hopsTuplesShort, hopsTuplesMark, mean_unif_prod, mean_const, Bool.toNat_true, Nat.cast_one, one_mul]
    exact one
  | coin rid b o =>
    simp only [Hash.law, hopsTuplesShort, hopsTuplesMark, mean_unif_prod, mean_const, Bool.toNat_true, Nat.cast_one, one_mul]
    exact one

theorem hopsTuples_chance {p : Prog G.Hash (Hash.Ans G) α} {n : ℕ} (hp : p.Calls hopsTuplesMark n) :
    mean (lawWith (ro (Hash.law G)) p fun _ => none) (fun r => ind (hopsTuplesBad short r.2)) ≤
      n * ((#short : ℝ≥0∞) / Fintype.card G.Tail) := by
  refine (mean_lawWith_le_calls (Ψ := fun T => ind (hopsTuplesBad short T)) (Inv := fun _ _ => True) (c := fun _ => false)
    (δ := (#short : ℝ≥0∞) / Fintype.card G.Tail)
    (fun _ _ _ _ _ _ _ => trivial) (fun z T _ _ _ => ?_) hp.law (Prog.Calls.none p 0).law trivial).trans ?_
  · cases e : T z with
    | some v => rw [ro_some _ e, mean_pure]; exact le_self_add
    | none =>
      rw [ro_none _ e, mean_map]
      refine le_trans (mean_mono _ fun v _ => ?_) ((mean_add _ (fun _ => ind (hopsTuplesBad short T))
        fun v => ind (hopsTuplesShort short z v)).trans_le ?_)
      · refine le_trans (ind_mono ?_) (ind_or_le _ _)
        rintro ⟨y, w, a, s⟩
        by_cases c : y = z
        · subst c
          obtain rfl := Option.some.inj ((update_self y (some v) T).symm.trans a)
          exact .inr s
        · exact .inl ⟨y, w, (update_of_ne c ..).symm.trans a, s⟩
      · rw [mean_const]
        exact add_le_add_right (hopsTuples_rare z) _
  · rw [ind_neg (p := hopsTuplesBad short fun _ => none) (fun ⟨_, _, e, _⟩ => nomatch e), zero_add]

theorem hopsTuples_every {Q : Type} {R : Q → Type} {o : Q → Bool} : ∀ (n : ℕ) {γ : Fin n → Type} {f : (i : Fin n) → Prog Q R (γ i)},
    (∀ i, (f i).Calls o 0) → (Keyed.every n f).Calls o 0
  | 0, _, _, _ => trivial
  | n + 1, _, _, h => Prog.Calls.bind (a := 0) (b := 0) (h 0) fun _ =>
      Prog.Calls.bind (a := 0) (b := 0) (hopsTuples_every n fun i => h i.succ) fun _ => trivial

/-- The call asks for no page. -/
def hopsTuplesNoPage : Y.Raw → Bool
  | .inr (.page ..) => false
  | _ => true

theorem hopsTuples_shelve (o : G.Hash → Bool) (z : Y.Raw) (s : Shelf Y) : (shelve d z s).Calls o (1 * (hopsTuplesNoPage z).toNat) := by
  rcases z with x | (_ | _ | _ | _ | _ | ⟨b, z⟩)
  case inr.page => trivial
  case inr.salt =>
    refine .map ?_
    unfold Keyed.fetch
    split
    exacts [trivial, .map (.sample _ _)]
  all_goals exact .map (.call_one _)

theorem hopsTuples_expand (z : G.Hash) : (Y.expand z).Calls hopsTuplesNoPage 1 := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  case coin.false =>
    refine Prog.Calls.bind (a := 1) (b := 0) (.call_one _) fun κ => .map (hopsTuples_every _ fun k => ?_)
    refine Prog.Calls.mono (a := _ * 0) (Prog.Calls.each fun p => ?_) (Nat.mul_zero _).le
    exact And.intro le_rfl fun _ => trivial
  all_goals exact And.intro le_rfl fun _ => trivial

theorem hopsTuples_calls (keep : G.Tail → Prop) {D : HopsRun S α} {n : ℕ} (h : D.Calls HopsCore.hashes n) (t : HopsShelf S) :
    (D.serve (hopsBelow C F now keep g d) t).Calls hopsTuplesMark n := by
  refine (Prog.Calls.serve (k := 1) (fun c t => ?_) h t).mono (one_mul _).le
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  · exact .map ((hopsTuples_shelve _ z _).mono (by cases hopsTuplesNoPage z <;> simp [HopsCore.hashes]))
  · exact .map (Prog.Calls.serve (hopsTuples_shelve _) (hopsTuples_expand z) _)
  · refine .map ((Prog.Calls.call z).mono ?_)
    cases z <;> simp [hopsTuplesMark, HopsCore.hashes, hopsTails]
  all_goals trivial

theorem hopsTuples_agree (c : HopsCore S) (s : HopsShelf S × Tab (Hash.Ans G)) (r : c.Ans × HopsShelf S × Tab (Hash.Ans G))
    (hr : ¬ hopsTuplesBad short r.2.2) :
    under (ro (Hash.law G)) (hopsBelow C F now (fun _ => False) g d) c s r =
      under (ro (Hash.law G)) (hopsBelow C F now (· ∈ short) g d) c s r := by
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  case code.inl =>
    simp only [under, hopsBelow, ← mean_ind_eq, mean_map, mean_lawWith_map, lawWith_call]
    refine mean_congr _ fun a ha => ?_
    by_cases e : a.2 = r.2.2
    · have n : ¬ hopsTuplesShort short z a.1 := fun s => hr ⟨z, a.1, by rw [← e, (mem_ro _ ha).1, update_self], s⟩
      have : hopsDrop (fun _ => False) z a.1 = hopsDrop (· ∈ short) z a.1 := by
        cases z <;> first | rfl | exact (if_neg id).trans (if_neg n).symm
      rw [this]
    · rw [ind_neg fun k => e (congrArg (·.2.2) k), ind_neg fun k => e (congrArg (·.2.2) k)]
  all_goals rfl

theorem hopsTuples_run {D : HopsRun S α} {n : ℕ} (h : D.Calls HopsCore.hashes n) (b : HopsRunBlind short D) (t : HopsShelf S)
    {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    mean (G.oracle.law (Prod.fst <$> D.serve (hopsBelow C F now (fun _ => False) g d) t)) φ ≤
      mean (G.oracle.law (Prod.fst <$> D.serve (hopsBelow C F now (fun _ => True) g d) t)) φ +
        n * ((#short : ℝ≥0∞) / Fintype.card G.Tail) := by
  have law (keep : G.Tail → Prop) : mean (G.oracle.law (Prod.fst <$> D.serve (hopsBelow C F now keep g d) t)) φ =
      mean (lawWith (under (ro (Hash.law G)) (hopsBelow C F now keep g d)) D (t, fun _ => none)) fun r => φ r.1 := by
    rw [Env.mean_law]
    refine (mean_pure ..).trans ((mean_lawWith_map ..).trans ?_)
    exact mean_lawWith_serve (ro (Hash.law G)) _ D t (fun _ => none) fun r => φ r.1.1
  rw [← hopsTuples_blind b, law, law]
  refine (mean_lawWith_until_bad (Bad := fun s : HopsShelf S × Tab (Hash.Ans G) => hopsTuplesBad short s.2)
    (fun c s _ r hr => hopsTuples_agree c s r hr) (fun c s hs r hr => ?_) D _ fun _ => hφ _).trans (add_le_add_right ?_ _)
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_inv (Inv := hopsTuplesBad short) (fun z T hT => hopsTuples_stay hT z) _ hs x hx
  · exact (mean_lawWith_serve (ro (Hash.law G)) _ D t (fun _ => none) fun r => ind (hopsTuplesBad short r.2)).symm.trans_le
      (hopsTuples_chance (hopsTuples_calls _ h t))

theorem hopsTuples : HopsTuples := by
  intro G _ Y S C F short η hη α D T h b
  have c : (0 : ℝ) < Fintype.card G.Tail := by exact_mod_cast Fintype.card_pos
  have pos : 0 ≤ η := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hη) c
  refine statDist_bind_right _ fun ω _ => statDist_bind_right _ fun g _ => ?_
  refine (statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ hφ => (hopsTuples_run h b _ hφ).trans (add_le_add_right ?_ _))
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card G.Tail), ← ENNReal.ofReal_div_of_pos c]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ c).2 hη)

end SeedEngine.Specified.Proof
