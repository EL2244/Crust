import SeedEngine.Specified.Witness.PassesFixed
/-! # The honest batch among the calls of the specified engine -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting
open SeedEngine.Proof.Honest hiding asks
open Keyed.Proof
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {I : Intake G} {Q σ : Type} {R : Q → Type}
  {p : G.Plan} {wrap : G.H → ℕ → G.Msg → G.Str}

section Code
variable (X p wrap) (run : (c : G.Call) → Prog Q R (Call.Ans G c)) (hash : (z : Y.Raw) → Prog Q R (Y.Ans z)) (known : S.short.Streams)

/-- The values that corrupt holders read under a name, from the answers `known` of the keyed function. The pages under their seeds are calls. -/
def seen (P : G.Program) (rid : G.Dg) : Prog Q R G.Table :=
  (fun v => Answers.table fun
    | .seed _ U => v U
    | u => S.read P u (S.lengthened (Classical.arbitrary _) (.inl u) (known (.inl u)))) <$>
  inTurn (β := Use.Ans G (.seed rid G.plus)) fun U : G.Sets => if ∃ j ∈ G.corrupt, j ∉ U.1 then
    S.read P (.seed rid U) <$> (S.lengthen (.inl (.seed rid U)) (known _)).via hash else pure (Classical.arbitrary _)

/-- **The honest batch.** The coordinator opens the batch, reads the streams of the corrupt holders under its name, and runs the rounds. -/
def batch : Prog Q R (Outcome G) := do
  let x ← (opening p).via run
  let t ← seen hash known p.prog x.2.1
  (finishing X { p with known := t } wrap x).via run
end Code

/-! ## Corrupt targets read their own keys under the name only -/
section Local
variable (hP : p.prog.Shape X) {t t' : G.Table} {rid : G.Dg} (e : ∀ j ∈ G.corrupt, AgreeOn j (fun u => ∀ n U, u = .seed n U → n = rid) t t')
include hP e

theorem sends_congr {ν v f y y'} (hv : v.rid = rid) (hy : ∀ j ∈ G.corrupt, y j = y' j) :
    Plan.sends X { p with known := t } ν v f y = Plan.sends X { p with known := t' } ν v f y' := by
  refine congrArg inTurn (funext fun j => ?_)
  by_cases h : p.Honest j
  · exact (if_pos h).trans (if_pos h).symm
  refine (if_neg h).trans (Eq.trans ?_ (if_neg h).symm)
  by_cases c : j ∈ p.prog.targets
  · have hc : j ∈ G.corrupt := by_contra fun n => h ⟨c, n⟩
    refine (if_pos c).trans (Eq.trans ?_ (if_pos c).symm)
    rw [hy j hc]
    exact congrArg (fun q => Prod.fst <$> hashing q) (send_congr (L := p.live ν j v) hP
      ((e j hc).mono fun u hu n U k => by subst k; exact hu.trans hv) _)
  · exact (if_neg c).trans (if_neg c).symm

theorem rounds_congr {ν} (n : ℕ) {v o a} (hv : v.rid = rid) :
    rounds X { p with known := t } wrap ν n v o a = rounds X { p with known := t' } wrap ν n v o a := by
  induction n generalizing v o a with
  | zero => rfl
  | succ n ih =>
    refine Ends.congr (Ends.via (advance_keeps call p.prog p.lead v _ _) _) fun r hr => ?_
    cases r with
    | none => rfl
    | some v' =>
      have := (hr v' rfl).trans hv
      exact congrArg₂ bind (sends_congr hP e this fun _ _ => rfl) (funext fun _ => ih this)

theorem finishing_congr {ν b} : finishing X { p with known := t } wrap (ν, rid, b) = finishing X { p with known := t' } wrap (ν, rid, b) := by
  refine congrArg₂ bind ?_ (funext fun o => congrArg₂ bind (rounds_congr hP e _ rfl) rfl)
  refine (sends_congr hP e rfl fun j hj => ?_).trans (congrArg (Plan.sends X _ ν _ · _) (funext fun v => ?_))
  · exact congrArg (fun w => p.first j (p.prog.early j w)) (held_congr ((e j hj).mono fun u ⟨_, k⟩ n U k' => by cases k.symm.trans k'; rfl))
  · refine congrArg (β := Prog G.Call (Call.Ans G) G.Sent) (fun m : G.Mac => call (R := Call.Ans G) (Call.join v 1 m (p.first v))) (sum_congr rfl fun j hj => ?_)
    by_cases h : p.Honest j
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans ((e j (by_contra fun n => h ⟨mem_of_mem_erase hj, n⟩) (.join rid j v)
        (has_pair (ne_of_mem_erase hj).symm) nofun).trans (if_neg h).symm)
end Local

omit [G.Chosen] in
theorem lengthened_plain (τ τ' : Y.Book) {u : G.Use} (h : ∀ n U, u ≠ .seed n U) (a : S.short.Ans (.inl u)) :
    S.lengthened τ (.inl u) a = S.lengthened τ' (.inl u) a := by
  have z : (S.reach (.inl u)).keys = 0 := by_contra fun c => let ⟨n, U, e⟩ := S.seeds u c; h n U e
  exact Prod.ext (funext fun k => absurd k.2 (by omega)) rfl

variable {g : (z : Y.Raw) → Y.Ans z} {h : (c : Q) → σ → PMF (R c × σ)} {run : (c : G.Call) → Prog Q R (Call.Ans G c)}
  {hash : (z : Y.Raw) → Prog Q R (Y.Ans z)} {known val : S.short.Streams}

theorem seen_still {u : σ} (still : ∀ z, lawWith h (hash z) u = .pure (g z, u)) (P : G.Program) (rid : G.Dg)
    (hk : ∀ j ∈ G.corrupt, ∀ w, Has j w.key → known (.inl w) = val (.inl w)) : ∀ r ∈ (lawWith h (seen hash known P rid) u).support,
    r.2 = u ∧ ∀ j ∈ G.corrupt, AgreeOn j (fun u => ∀ n U, u = .seed n U → n = rid) r.1 (values g val P).table := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨a, b⟩ := inTurn_support _ (· = u) (fun _ _ => True)
    (fun U v _ => ∀ j ∈ G.corrupt, j ∉ U.1 → v = values g val P (.seed rid U)) (by
      rintro U u rfl - r hr
      have one {x} (hx : x ∈ (lawWith h ((S.lengthen (.inl (.seed rid U)) (known _)).via hash) u).support) :
          x = (S.lengthened (book g) (.inl (.seed rid U)) (known _), u) := by
        rwa [lengthen_still still, PMF.mem_support_pure_iff] at hx
      refine ⟨?_, fun j hj hU => ?_, fun _ _ => ⟨id, fun _ => id⟩⟩ <;> split_ifs at hr with c
      · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
        exact congrArg Prod.snd (one hx)
      · rw [mem_lawWith_pure.1 hr]
      · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
        exact congrArg (S.read P (.seed rid U)) ((congrArg Prod.fst (one hx)).trans 
          (congrArg (S.lengthened (book g) (.inl (.seed rid U))) (hk j hj (.seed rid U) hU)))
      · exact absurd ⟨j, hj, hU⟩ c) rfl (fun _ => trivial) y hy
  refine ⟨a, fun j hj w hw hs => ?_⟩
  simp only [entries_table]
  cases w with
  | seed n U => obtain rfl := hs n U rfl; exact b U j hj hw
  | _ => exact congrArg (S.read P _) ((lengthened_plain _ (book g) (fun _ _ e => by cases e) _).trans (congrArg _ (hk j hj _ hw)))

/-- The batch passes over each host that acts as the honest parties do under a hash whose coins meet no node. -/
theorem batch_all {N : G.Matching} {abs : σ → G.Real} {J : σ → Prop} (ok : G.Ok) (good : p.prog.Good N X) (fits : p.Fits X)
    (hw : Wraps p wrap I) (no : ∀ t a, ¬ p.Refused t a) (A : Acts X I (fun c s => lawWith h (run c) s) abs J p.prog (typed g))
    (still : ∀ s, J s → ∀ z, lawWith h (hash z) s = .pure (g z, s))
    (hk : ∀ j ∈ G.corrupt, ∀ w, Has j w.key → known (.inl w) = val (.inl w))
    (miss : ∀ r d e, ¬ Hits p.prog r (p.prog.coins r (0, (g (.inr (.chain r d e))).2))) {s : σ} (hs : J s)
    (first : abs s = { Real.first (values g val p.prog).table with known := some fun _ => (values g val p.prog).table }) :
    ∀ r ∈ (lawWith h (batch X p wrap run hash known) s).support, ∃ t, p.Passed t r.1.1 r.1.2.1 r.1.2.2 := by
  intro r hr
  let p' : G.Plan := { p with known := (values g val p.prog).table }
  have fits' : p'.Fits X := ⟨fits.parse, fits.fresh, fits.allowed, fits.needs, fits.shared, fits.read, fits.back⟩
  obtain ⟨⟨⟨ν, rid, b⟩, u⟩, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_via] at hx
  obtain ⟨st, wt⟩ := opening_all (p := p') A fits' hs first _ hx
  obtain ⟨⟨t, _⟩, ht, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨rfl, e⟩ := seen_still (still u st.inv) p.prog rid hk _ ht
  dsimp only at hr e
  rw [finishing_congr good.shape e, lawWith_via] at hr
  exact finishing_all (p := p') A ok good fits' hw miss no st wt r hr

/-! ## The chance of a node, and counts -/

theorem hits_rare {η : ℝ} (hη : Suffices X η) {x y} (hx : X.parse x = some y) (hf : y.prog.Fair) (z : Y.Raw) :
    mean (Y.law z) (fun v => ind ((match z, v with
      | .inr (.chain r _ _), v => Hits y.prog r (y.prog.coins r (0, v.2))
      | _, _ => False : Prop))) ≤ (rawChain z).toNat * (y.prog.nodeChance + .ofReal η) := by
  obtain ⟨short, few, same⟩ := hη
  rcases z with _ | ⟨r, d, e⟩ | _ | _ | _ | _ | _
  case inr.chain =>
    simp only [rawChain, Bool.toNat_true, Nat.cast_one, one_mul]
    have a : mean (unif (G.Dg × G.Coins × G.Tail)) (fun a => ind (Hits y.prog r (y.prog.coins r a.2))) ≤ y.prog.nodeChance := by
      cases r with
      | zero => exact ((mean_ind_eq_zero _ _).2 fun _ _ ⟨_, _, _, k, _⟩ => by omega).trans_le zero_le
      | succ n => exact le_self_add.trans ((mean_hits hf n).trans (sum_le_sum fun c _ => by gcongr; exact Nat.sub_le ..))
    have b : mean (unif G.Tail) (fun t => ind (t ∈ (short : Set G.Tail))) ≤ .ofReal η := by
      refine (mean_unif_set _ #short (Set.encard_coe_eq_coe_finsetCard _).le).trans ?_
      have pos : (0 : ℝ) < Fintype.card G.Tail := Nat.cast_pos.2 Fintype.card_pos
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos pos]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ pos).2 few)
    refine le_trans ?_ (add_le_add a b)
    show mean (unif (G.Dg × G.Tail)) _ ≤ _
    simp only [mean_unif_prod, mean_const]
    rw [← mean_const (unif G.Coins) (mean (unif G.Tail) fun t => ind (Hits ..)), ← mean_add_const]
    refine mean_mono _ fun u _ => mean_le_add_bad _ (fun _ => ind_le_one _) fun t _ k => ?_
    exact ind_mono ((same x y hx t k).1 r u ▸ id)
  all_goals exact ((mean_ind_eq_zero _ _).2 fun _ _ => id).trans_le zero_le

theorem rounds_count (hP : p.prog.Shape X) {c : G.Call → Bool} {ν} : ∀ n v o a,
    (rounds X p wrap ν n v o a).Calls c (n * ((Fintype.card G.H + 1) * (2 + Fintype.card G.H * parts G.deep)))
  | 0, _, _, _ => trivial
  | n + 1, v, o, a => by
    refine .bind_le (b := Fintype.card G.H * (2 + Fintype.card G.H * parts G.deep) +
      n * ((Fintype.card G.H + 1) * (2 + Fintype.card G.H * parts G.deep))) (hashing_calls (advance_calls hP ..)) (fun x => ?_) ?_
    · cases x with
      | none => trivial
      | some v' => exact .bind (sends_calls hP (fun _ => .call_one _) _) fun _ => rounds_count hP n _ _ _
    · ring_nf; rfl

omit [G.Chosen] in
theorem pages_count {o : Q → Bool} {b : ℕ} (hh : ∀ κ n, (hash (.inr (.page κ n))).Calls o b) (r : Reach Y.No) (κ) :
    ((Y.pages r κ).via hash).Calls o (b * ∑ i, r.count i) := by
  have ev : ∀ (n : ℕ) {β : Fin n → Type} (f : (i : Fin n) → Prog Q R (β i)) (c : Fin n → ℕ), (∀ i, (f i).Calls o (c i)) →
      (Keyed.every n f).Calls o (∑ i, c i) := by
    intro n
    induction n with
    | zero => intros; trivial
    | succ n ih =>
      intro _ f c h
      rw [Fin.sum_univ_succ]
      exact .bind (h 0) fun _ => .bind (b := 0) (ih _ _ fun i => h i.succ) fun _ => trivial
  rw [Hashing.pages, via_every, mul_comm, sum_mul]
  refine ev _ _ _ fun i => ?_
  rw [via_each]
  exact .each fun n => (via_call ..).symm ▸ hh _ _

/-- The calls of the batch, where a call of the engine counts `a` and a page counts `b`. -/
theorem batch_count (hP : p.prog.Shape X) {o : Q → Bool} {a b m : ℕ} (hr : ∀ c, (run c).Calls o a)
    (hh : ∀ κ n, (hash (.inr (.page κ n))).Calls o b) (hm : b = 0 ∨ ∀ l, ∑ i, (S.reach l).count i ≤ m) :
    (batch X p wrap run hash known).Calls o (a * (p.calls - 1) + b * (Fintype.card G.Sets * m)) := by
  let n := Fintype.card G.H
  have op : (opening p).Calls (fun _ => true) (Fintype.card ((s : G.S) × G.Las s) * 1 + (n * 1 + (1 + n * 1))) := by
    refine .bind (inTurn_calls fun l => ?_) fun _ => .bind (ask_calls _ fun _ => .call_one _) fun _ => .bind (.call_one _) fun _ =>
      .map (ask_calls _ fun _ => .call_one _)
    cases p.lasting l.1 l.2
    exacts [trivial, .call_one _]
  have fi (t x) : (finishing X { p with known := t } wrap x).Calls (fun _ => true) (n * (2 + n * parts G.deep) +
      (p.prog.last * ((n + 1) * (2 + n * parts G.deep)) + (n * 1 + n * 1))) := by
    refine .bind (sends_calls (p := { p with known := t }) hP (fun _ => .call_one _) _) fun _ =>
      .bind (rounds_count (p := { p with known := t }) hP ..) fun y => ?_
    rcases y with ⟨a, _ | z⟩
    · trivial
    · exact .map (.bind (ask_calls _ fun _ => .call_one _) fun _ => ask_calls _ fun _ => .call_one _)
  have se (rid) : (seen hash known p.prog rid).Calls o (Fintype.card G.Sets * (b * m)) := by
    refine .map (.map (.each fun i => .ite (.map ?_) trivial))
    refine Prog.Calls.mono ((via_map ..).symm ▸ (pages_count hh _ _).map) (hm.elim (by simp [·]) fun k => Nat.mul_le_mul_left _ (k _))
  refine .bind_le (.via (fun c => by simpa using hr c) op) (fun x => .bind (se _) fun t => .via (fun c => by simpa using hr c) (fi t x)) ?_
  rw [← add_assoc, add_right_comm, ← mul_add, mul_left_comm (Fintype.card G.Sets)]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt ?_)) _
  unfold Plan.calls
  nlinarith [Nat.zero_le (n * parts G.deep), Nat.zero_le (n * Fintype.card G.Place)]

omit [G.Chosen] in
theorem code_chain {o : Q → Bool} (hh : ∀ z, (hash z).Calls o (rawChain z).toNat) {α : Type} {q : Y.Code α} {n} (hq : q.Calls rawChain n) :
    (q.via hash).Calls o n := (Prog.Calls.via (k := 1) (fun z => (hh z).mono (one_mul _).ge) hq).mono (one_mul _).le

omit [G.Chosen] in
theorem pages_chain (r : Reach Y.No) (κ) : (Y.pages r κ).Calls rawChain 0 := by
  simpa only [via_self, zero_mul] using pages_count (hash := call) (o := rawChain) (b := 0) (fun _ _ => .call _) r κ

omit [G.Chosen] in
theorem lengthen_chain (l : S.short.Label) (a : S.short.Ans l) : (S.lengthen l a).Calls rawChain 0 := by
  cases l <;> exact .map (pages_chain ..)

theorem step_chain {o : Q → Bool} {under : G.H → (l : S.short.Label) → Prog Q R (S.short.Ans l)}
    (hh : ∀ z, (hash z).Calls o (rawChain z).toNat) (hu : ∀ j l, (under j l).Calls o 0) (c : G.Call) (x : G.Real) :
    (step X I S hash under c x).Calls o 1 := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) (taking_chain c x)).mono le_rfl
  rw [one_mul]
  rcases y with z | ⟨j, P, w⟩
  · refine code_chain hh ?_
    rcases z with _ | _ | ⟨_, _ | _, _⟩ | _
    exacts [.call _, .map (.call _), .bind (a := 0) (b := 0) (.call _) fun _ => .map (pages_chain ..), .map (.call _), .call _]
  · exact .map (.bind (a := 0) (b := 0) (hu ..) fun _ => code_chain hh (lengthen_chain ..))

omit [G.Chosen] in
theorem salted_chain {o : Q → Bool} (hh : ∀ z, (hash z).Calls o (rawChain z).toNat) (i z x) : (salted hash i z x).Calls o 0 :=
  .ite (.sample_bind fun b => .bind (a := 0) (b := 0) (hh (.inr (.salt b z))) fun _ => trivial) trivial

variable (p) in
/-- The replies are those of honest code on some streams, and all honest targets have passed with one digest, the public values, their private replies
and points of the outputs. -/
def Done (r : Outcome G) : Prop := ∃ t, p.Passed t r.1 r.2.1 r.2.2

theorem Done.results {r : Outcome G} (h : Done p r) (j) (hj : p.Honest j) : (r.2.2 j).isSome := by
  obtain ⟨_, -, -, _, _, -, out⟩ := h
  rw [out j hj]; rfl

end SeedEngine.Specified.Witness
