import Sylvanite.Proof.Math.Final.ZeroTyped
import Sylvanite.Proof.Math.Final.Via
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! `ZeroCore` for Sylvanite, through a single typed claim. -/
open PMF ENNReal
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Model _root_.Sylvanite.Comp Privacy

theorem may_every_false {Q : Type} {R : Q → Type} {H : ∀ q, R q} {l : List (Comp Q R Bool)}
    (h : May H (every l) false) : ∃ c ∈ l, May H c false := by
  induction l with
  | nil => simp [May] at h
  | cons c l ih =>
    simp only [May, every_cons, eval_bind, eval_pure, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨b, hb, r, hr, e⟩ := h
    cases b
    · exact ⟨c, by simp, hb⟩
    · obtain rfl : r = false := by simpa using e.symm
      obtain ⟨d, hd, h⟩ := ih hr
      exact ⟨d, by simp [hd], h⟩

theorem eval_liftR {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (H : ∀ q, SumR R R' q) {α}
    (c : Comp Q' R' α) : (liftR c).eval H = c.eval fun q => H (.inr q) :=
  eval_subst_of _ _ _ (fun _ => rfl) c

section
variable {S : Suite} (Z : Seeding S) (Good : S.P.PkWit → Prop)

/-- The first claim that holds. -/
noncomputable def firstZero : List S.ZeroClaim → Z.M (Option S.ZeroClaim)
  | [] => .pure none
  | c :: l => Z.lift (S.zeroJudge Good c) >>= fun b => if b then .pure (some c) else firstZero l

variable {Z Good}
theorem qb_judge (c : S.ZeroClaim) : (Z.lift (S.zeroJudge Good c)).QBound 6 := by
  simp only [lift, zeroJudge, subst_bind]
  exact (Cost.ask _).bind (m := 5) fun _ => Cost.bind (n := 3) (m := 2)
    ((Cost.ask _).bind (m := 2) fun _ => (Cost.ask _).bind (m := 1) fun _ => Cost.ask _) fun _ =>
    (Cost.ask _).bind (m := 1) fun _ => (Cost.ask _).bind (m := 0) fun _ => .pure _ _

theorem qb_firstZero (l : List S.ZeroClaim) : (firstZero Z Good l).QBound (6 * l.length) := by
  induction l with
  | nil => exact .pure _ _
  | cons c l ih =>
    refine (qb_judge c).bind' (m := 6 * l.length) (fun b => ?_) (by simp; omega)
    cases b
    exacts [ih, .pure _ _]

/-- The claim holds under `H`. -/
def Holds (Good : S.P.PkWit → Prop) (H : ∀ q, S.R q) (c : S.ZeroClaim) : Prop :=
  S.IsZero (S.keyOf Good ⟨c.1.1.mat, (S.H.toA (H (.inl (.expA c.1.1.seed)))).getD 0⟩)
    (H (.inl (.ht (H (.inl (.kid c.1.1 c.1.2))) c.2.1)))
    (H (.inl (.h1 (H (.inl (.kid c.1.1 c.1.2))) c.2.1 c.2.2)))

open Classical in
theorem val_judge (H : ∀ q, Z.R q) (c : S.ZeroClaim) :
    (Z.lift (S.zeroJudge Good c)).val H = some (decide (Holds Good (induced H) c)) := by
  rw [val_lift]; rfl

theorem val_firstZero (H : ∀ q, Z.R q) {l : List S.ZeroClaim}
    (h : ∃ c ∈ l, Holds Good (induced H) c) :
    ∃ c, (firstZero Z Good l).val H = some (some c) ∧ Holds Good (induced H) c := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    by_cases e : Holds Good (induced H) c
    · exact ⟨c, by rw [firstZero, val_bind, val_judge]; simp [e], e⟩
    · obtain ⟨d, hd, k⟩ := ih (by simpa [e] using h)
      exact ⟨d, by rw [firstZero, val_bind, val_judge]; simpa [e] using hd, k⟩
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  {Leak : Type} (Y : Parties C N Leak) (Good : P.PkWit → Prop) {M : Model (TQ C N) (TR C N)}

/-- The typed claims that the strings encode. -/
noncomputable def zeroClaims (cs : List ((Bytes × Bytes) × List (Bytes × Bytes))) :
    List (C.suite N).ZeroClaim :=
  cs.flatMap fun c => c.2.filterMap fun tx =>
    (partialInv W.pk (cut c.1.1)).bind fun k => (partialInv W.tag tx.1).bind fun t =>
      (partialInv W.input tx.2).map fun x => (k, t, x)

theorem length_zeroClaims (cs) : (zeroClaims W cs).length ≤ (cs.map (·.2.length)).sum := by
  rw [zeroClaims, List.length_flatMap]
  exact List.sum_le_sum fun _ _ => List.length_filterMap_le ..

/-- Names one claim that holds, if there is one among at most `n` points. -/
noncomputable def zeroPick (n : ℕ)
    (A : M.Adv Empty Empty.elim (List ((Bytes × Bytes) × List (Bytes × Bytes)))) :
    M.Prog (Option (C.suite N).ZeroClaim) :=
  serve (σ := Unit) (fun q => q.elim) A () >>= fun o => Model.hon
    (if (o.1.map (·.2.length)).sum ≤ n then liftR (firstZero _ Good (zeroClaims W o.1)) else .pure none)

/-- The single-shot game: `B` names a key, a tag and an input. -/
noncomputable def zeroGame (B : M.Prog (Option (C.suite N).ZeroClaim)) : M.Prog Bool :=
  B >>= fun o => Model.hon (liftR (o.elim (.pure false) fun c =>
    (C.seeding N).lift ((C.suite N).zeroJudge Good c)))

theorem cost_zeroPick {n qH} {A : M.Adv Empty Empty.elim _} (h : Model.Hashes A qH) :
    (zeroPick W Good n A).Cost (Sum.elim M.cost fun _ => 1) (qH + 6 * n) := by
  refine (cost_serve (w := fun _ => 0) (m := 0) (fun q => q.elim) h (Calls.zero A) ()).bind
    fun o => cost_hon ?_
  split_ifs with e
  · exact Cost.liftR ((qb_firstZero _).mono (by have := length_zeroClaims W o.1; omega))
  · exact .pure _ _

/-- What the step needs of the parties and of `permit` under `H`. -/
structure ZeroLaws (L : (typed W Y Good).Last) (H : ∀ q, TR C N q) : Prop where
  det : ∀ st A π, (N.pk.verify st A π).Det
  validate : ∀ pk o, May (fun q => H (.inr q)) (Y.validate pk) o →
    May (fun q => H (.inr q)) ((C.seeding N).wValidate W (cut pk)) o.2
  permit : ∀ kid tag x l, May H (L.permit (kref C kid) tag (List.length x)) (l, true) →
    x ∈ Set.range W.input ∧ ∃ t, partialInv W.tag tag = some t ∧
      ((C.suite N).H.toH (H (.inr (.inl (.inl (.ht kid t)))))).isSome

variable {W Y Good}

theorem val_wValidate (hd : ∀ st A π, (N.pk.verify st A π).Det) (H : ∀ q, (C.seeding N).R q) (pk) :
    ∃ o, ((C.seeding N).wValidate W pk).val H = some o ∧ ∀ ck, o = some ck →
      ∃ k, partialInv W.pk pk = some k ∧ ck.kid = induced H (.inl (.kid k.1 k.2)) ∧
        ck.K = ⟨k.1.mat, ((C.suite N).H.toA (induced H (.inl (.expA k.1.seed)))).getD 0⟩ := by
  unfold wValidate
  rcases partialInv W.pk pk with _ | k
  · exact ⟨none, rfl, by simp⟩
  simp only [val_lift, checkKey, val_bind, val_hash, Option.bind_some]
  rcases e : (C.suite N).H.toA (induced H (.inl (.expA k.1.seed))) with _ | A
  · exact ⟨none, rfl, by simp⟩
  obtain ⟨b, hb⟩ := (hd k.1 A k.2).eval_pure (H := fun q => induced H (.inr (.inr q)))
  have hv := (hd k.1 A k.2).val_of_eval hb
  simp only [checkKeyWith, val_bind, val_liftPk]
  erw [hv]
  cases b
  · exact ⟨none, rfl, by simp⟩
  · exact ⟨_, rfl, by rintro _ ⟨rfl⟩; exact ⟨k, rfl, rfl, by simp [e]⟩⟩

theorem holds_of_undefined {L : (typed W Y Good).Last} {H} (h : ZeroLaws W Y Good L H) {cs c}
    (hc : c ∈ cs) (hu : May H ((typed W Y Good).undefined L c) true) :
    ∃ d ∈ zeroClaims W cs, Holds Good (induced fun q => H (.inr q)) d := by
  obtain ⟨o, ho, hk⟩ := val_wValidate (W := W) h.det (fun q => H (.inr q)) (cut c.1.1)
  have ho' := eval_of_val ho
  simp only [May, Scheme.undefined, eval_bind, mem_support_bind_iff] at hu
  obtain ⟨⟨l, _ | ck⟩, hv, hu⟩ := hu
  · simp at hu
  have hv' : o = some ck := by
    simp only [typed, eval_map, eval_liftR] at hv
    obtain ⟨a, ha, e⟩ := (mem_support_map_iff _ _ _).1 hv
    have := h.validate _ _ ha
    rw [May, ho', mem_support_pure_iff] at this
    rw [← this]; exact (Option.filter_eq_some_iff.1 (congrArg Prod.snd e)).1
  obtain ⟨k, e1, e2, e3⟩ := hk ck hv'
  simp only [eval_map, mem_support_map_iff] at hu
  obtain ⟨b, hb, e⟩ := hu
  obtain rfl : b = false := by simpa using e
  obtain ⟨_, hm, hb⟩ := may_every_false hb
  obtain ⟨tx, htx, rfl⟩ := List.mem_map.1 hm
  simp only [May, eval_bind, eval_map, mem_support_bind_iff, mem_support_map_iff] at hb
  obtain ⟨⟨l', ok⟩, hp, y, hy, e⟩ := hb
  obtain ⟨rfl, rfl⟩ : ok = true ∧ y = none := by simpa using e
  obtain ⟨hx, t, ht, hs⟩ := h.permit _ _ _ _ hp
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 fun e => partialInv_none.1 e hx
  refine ⟨(k, t, x), ?_, ?_⟩
  · exact List.mem_flatMap.2 ⟨c, hc, List.mem_filterMap.2 ⟨tx, htx, by simp [e1, ht, hx]⟩⟩
  obtain ⟨hh, hs⟩ := Option.isSome_iff_exists.1 hs
  simp only [typed, eval_liftR, eval_bind, ho', hv', PMF.pure_bind] at hy
  refine ⟨hh, e2 ▸ hs, ?_⟩
  by_contra hn
  obtain ⟨y, hv⟩ : ∃ y, (keyFn W Good ck 1 tx.1 tx.2).val (fun q => H (.inr q)) = some (some y) := by
    simp only [keyFn, ht, hx, val_lift, val_bind, val_hash, Option.bind_some]
    erw [hs]
    simp only [val_bind, val_hash, Option.bind_some]
    rw [if_neg (by rw [e2, e3]; exact hn)]; exact ⟨_, rfl⟩
  erw [eval_of_val hv] at hy
  simp at hy

/-- In every model that averages over functions with the laws, `ZeroCore` follows from the
single-shot game. -/
theorem zero_le_game {L : (typed W Y Good).Last} {ok} (hM : M.Pointwise ok)
    (h : ∀ H, ok H → ZeroLaws W Y Good L H) (A) (u n : ℕ) :
    Pr (M.run (do
      let (cs, _) ← serve (σ := Unit) (fun q => q.elim) A ()
      if cs.length ≤ u ∧ (cs.map (·.2.length)).sum ≤ n then
        Model.hon (every (cs.map fun c => (!·) <$> (typed W Y Good).undefined L c))
      else Pure.pure true)) (· = false)
    ≤ Pr (M.run (zeroGame Good (zeroPick W Good n A))) (· = true) := by
  refine (hM.pr_le (ε := 0) fun H hH τ e t => ?_).trans_eq (add_zero _)
  have e1 : (do
      let (cs, _) ← serve (σ := Unit) (fun q => q.elim) A ()
      if cs.length ≤ u ∧ (cs.map (·.2.length)).sum ≤ n then
        Model.hon (every (cs.map fun c => (!·) <$> (typed W Y Good).undefined L c))
      else Pure.pure true : M.Prog Bool) = serve (σ := Unit) (fun q => q.elim) A () >>= fun o =>
        Model.hon (if o.1.length ≤ u ∧ (o.1.map (·.2.length)).sum ≤ n then
          every (o.1.map fun c => (!·) <$> (typed W Y Good).undefined L c) else .pure true) := by
    congr 1; funext o; dsimp only; split_ifs <;> rfl
  rw [e1, zeroGame, zeroPick, bind_assoc]
  simp only [← hon_bind]
  rw [at_run_bind_hon, at_run_bind_hon, add_zero, pr_bind_ex, pr_bind_ex]
  refine ex_mono _ fun o _ => ?_
  by_cases hb : May H (if o.1.length ≤ u ∧ (o.1.map (·.2.length)).sum ≤ n then
      every (o.1.map fun c => (!·) <$> (typed W Y Good).undefined L c) else .pure true) false
  swap
  · exact (pr_eq_zero (by rintro _ ha rfl; exact hb ha)).le.trans zero_le
  split_ifs at hb with c1
  swap
  · simp [May] at hb
  obtain ⟨_, hm, hb⟩ := may_every_false hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
  simp only [May, eval_map, mem_support_map_iff] at hb
  obtain ⟨b, hb, e'⟩ := hb
  obtain rfl : b = true := by simpa using e'
  obtain ⟨d, hd, k⟩ := val_firstZero _ (holds_of_undefined (h H hH) hc hb)
  rw [if_pos c1.2, eval_bind, eval_liftR, eval_of_val hd, PMF.pure_bind, eval_liftR, Option.elim]
  erw [eval_of_val (val_judge _ d)]
  exact (Pr_le_one _ _).trans (by simp [k])

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {ε₁ εT : ℝ≥0∞}

/-- The single-shot game in the classical random-oracle model. -/
theorem zeroGame_le (hs : (C.suite N).H.Spread ε₁ εT) {B : (romT β).Prog _} {T : ℕ}
    (hB : B.Cost (Sum.elim (romT β).cost fun _ => 1) T) :
    Pr ((romT β).run (zeroGame Good B)) (· = true) ≤ (C.seeding N).zeroErr ε₁ εT (T + 3) := by
  refine le_trans (le_of_eq ?_) (zeroJudge_lift_le (Good := Good) hs
    (fun o : Option _ × β.Tab => o.1) (β.raise_qbound (flat_qbound β hB) ([], [])))
  rw [romT_typed, Pr_map]
  congr 2
  simp only [zeroGame, flat_bind, flat_hon, sim_bind, liftR_raise, _root_.map_bind, Functor.map_map, id_map']

theorem zeroCore {L : (typed W Y Good).Last} {ok} (hM : (romT β).Pointwise ok)
    (h : ∀ H, ok H → ZeroLaws W Y Good L H) (hs : (C.suite N).H.Spread ε₁ εT) :
    (typed W Y Good).ZeroCore (romT β) L
      fun qH _ n => (C.seeding N).zeroErr ε₁ εT (qH + 6 * n + 3) := fun A _ u n hA =>
  (zero_le_game hM h A u n).trans (zeroGame_le β hs (cost_zeroPick W Good hA))

end Sylvanite.Final
