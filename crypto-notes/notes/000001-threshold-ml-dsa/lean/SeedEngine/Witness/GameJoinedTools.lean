import SeedEngine.Witness.GameNoLevel
import SeedEngine.Witness.GameNoLast
import SeedEngine.Witness.ProgramRelaid
/-! # Controls in the game: all rules but that on joined products, and runs in which the hash may give a bad value -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

section General
variable {G : Setting} [G.Chosen] {X : G.Profile}

/-! ## All rules but one -/

/-- The program with the weight zero on all rows. -/
def muted (P : G.Program) : G.Program := relaid P P.order P.pair 0 P.blocks

omit [G.Chosen] in
theorem muted_joins (P : G.Program) : (muted P).Joins := fun c o W v s => by
  have z : ∀ a ∈ (muted P).entries c o W v s, a.1 = 0 := fun a ha => by
    obtain ⟨l, -, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
    simp [Program.omega, muted, relaid]
  have sum {L : List ((G.ring c).Λ × (G.ring c).Λ)} (h : ∀ a ∈ L, a.1 = 0) : (L.map fun a => a.1 * a.2).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rw [h a ha, zero_mul]
  rw [sum z, Program.products]
  cases (muted P).joins c s with
  | none => exact sum z
  | some J =>
    refine sum fun a ha => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    simp only [JoinedProduct.on]
    refine sum_eq_zero fun i hi => ?_
    rw [List.getD_eq_getElem _ _ (mem_range.1 hi), z _ (List.getElem_mem _), mul_zero]

/-- All rules but `Shape.joins`. The shape is asked once all weights are zero, and all else is asked of the program itself. -/
structure GoodButJoins (P : G.Program) (M : G.Matching) (X : G.Profile) : Prop where
  shape : (muted P).Shape X
  separates : P.Separates
  meets : P.Meets
  splits : P.Splits M
  ordered : P.Ordered M
  unread : P.Unread M
  cancels : P.Cancels M
  apart : P.Apart M
  gaps : P.Gaps M

/-- **This drops one rule only.** A program meets all rules exactly if it meets these and `Shape.joins`. -/
theorem good_iff_joins {P : G.Program} {M : G.Matching} : P.Good M X ↔ GoodButJoins P M X ∧ P.Joins :=
  ⟨fun g => ⟨{ g with shape := shape_relaid g.shape rfl rfl (.inl rfl) (muted_joins P) }, g.shape.joins⟩,
    fun ⟨g, u⟩ => { g with shape := shape_relaid (P := muted P) (order := P.order) (pair := P.pair) (scale := P.scale)
                             (blocks := P.blocks) g.shape rfl rfl (.inl rfl) u }⟩

/-- The claim `Realizes` without the rule `Shape.joins`. -/
def RealizesUnjoined : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → GoodButJoins y.prog (M y.prog) X ∧ #y.fields ≤ X.width) → 2 ≤ X.width → X.used.Nonempty →
  X.rowed ⊆ X.used → ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((Setting.real X).law A) ((Setting.ideal X M).law A) ≤ bound X N k link

/-! ## Runs in which the hash may give a bad value -/

/-- The calls of the chain. -/
def chains : G.Hash → Bool
  | .chain .. => true
  | _ => false

omit [G.Chosen] in
theorem grow_chains (g : G.Dg) (j : G.H) (part : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) :
    ∀ n, (grow call g j (fun i z => pure (part i z)) n).Calls chains 0
  | 0 => trivial
  | n + 1 => .bind (b := 0) (grow_chains g j part n) fun _ => .bind (a := 0) (b := 0) (.pure _ _) fun _ =>
      .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => .pure _ _

omit [G.Chosen] in
theorem trees_chains (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, (trees call P g m l).Calls chains 0
  | [] => trivial
  | j :: l => .bind (b := 0) (grow_chains g j (fun i _ => m.part j i) _) fun _ => .bind (b := 0) (trees_chains P g m l) fun _ => .pure _ _

omit [G.Chosen] in
theorem send_chains (L : G.Live) (t j y) : (L.send X t j y).Calls chains 0 := by
  unfold Live.send
  dsimp only
  split_ifs
  exacts [.bind (b := 0) (.map (grow_chains _ _ _ _)) fun _ => .pure _ _, trivial, trivial]

omit [G.Chosen] in
theorem advance_chains (P : G.Program) (j v sent e) : (advance call X P j v sent e).Calls chains 1 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind (b := 0) (.call_one _) fun _ => ?_)
  have last (o : G.Expansion) (f : (G.H → ℕ → G.K.Λ) → Option G.View) (m : G.Msg) : (if v.len + 1 = P.tied + 4 then
      trees call P v.now m P.dealers.toList >>= fun z => pure (f z) else pure 0 >>= fun z => pure (f z) :
        Prog G.Hash (Hash.Ans G) _).Calls chains 0 := .ite (.bind (b := 0) (trees_chains ..) fun _ => trivial) trivial
  exact .ite (.bind (a := 0) (b := 0) (.map (.call_zero rfl _)) fun o => last o _ _)
    (.ite (.bind (a := 0) (b := 0) (.map (.call_zero rfl _)) fun o => last o _ _) (last 0 _ _))

/-- The honest parties call the chain at most once for each call. -/
theorem engine_chains (c : G.Call) (s : G.Real) : (engine X c s).Calls chains 1 := by
  cases c with
  | hash z => exact .map (.call_one _)
  | draw i => exact .ite (.map (.sample _ _)) trivial
  | start i x priv =>
    simp only [engine]
    split
    exacts [trivial, .ite (.bind (b := 0) (.call_one _) fun _ => trivial) trivial]
  | join i n y entry =>
    simp only [engine]
    split
    exacts [.ite (.bind (a := 0) (b := 1) (send_chains ..) fun _ => trivial) trivial, trivial]
  | reply i n e entry =>
    simp only [engine]
    split
    · refine .ite (.bind (b := 0) (advance_chains ..) fun a => ?_) trivial
      cases a
      exacts [trivial, .bind (b := 0) (send_chains ..) fun _ => trivial]
    · trivial
  | aside i n p y => simp only [engine]; split <;> trivial
  | verdict i n y =>
    simp only [engine]
    split
    exacts [.ite trivial trivial, trivial]
  | _ => trivial

variable {W : (z : G.Hash) → Hash.Ans G z → Prop}

variable (W) in
/-- The table holds a bad value. -/
def Bad (T : Tb G) : Prop := ∃ z a, T z = some a ∧ W z a

omit [G.Chosen] in
theorem Bad.grows {T T' : Tb G} (h : Bad W T) (g : Grows T T') : Bad W T' := let ⟨z, a, e, w⟩ := h; ⟨z, a, g z a e, w⟩

omit [G.Chosen] in
theorem ends_bad {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {T : Tb G} {Q} (h : Bad W T) (k : ∀ a T', Bad W T' → Q a T') : Ends p T Q := by
  induction p generalizing T with
  | ret a => exact k a T h
  | draw l f ih => exact fun b => ih b h
  | ask z f ih => exact fun a T' _ g => ih a (h.grows g)

theorem runs_bad {α : Type} {eng : Engine G} {p : Prog G.Call (Call.Ans G) α} {s T Q} (h : Bad W T)
    (k : ∀ a s' T', Bad W T' → Q a s' T') : Runs eng p s T Q := by
  induction p generalizing s T with
  | ret a => exact k a s T h
  | draw l f ih => exact fun b => ih b h
  | ask c f ih => exact ends_bad h fun r T' b => ih r.1 b

/-- If only answers of the chain are bad, each with chance at most `ε`, an event that comes on all runs with no bad value fails with
chance at most `n ε` for `n` calls. -/
theorem mostly {A : Prog G.Call (Call.Ans G) Prop} {n : ℕ} {ε : ℝ≥0∞} (hA : A.Calls (fun _ => true) n)
    (only : ∀ z a, W z a → chains z) (rare : ∀ z, mean (Hash.law G z) (fun a => ind (W z a)) ≤ ε)
    (h : ∀ t, Runs (engine X) A (begin t) (fun _ => none) fun a _ T => Bad W T ∨ a) : 1 ≤ (Setting.real X).law A True + n * ε := by
  rw [Env.law_true, ← mean_add_const]
  refine le_mean _ fun u hu => ?_
  obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  refine (mean_ind_add_not _ _).ge.trans (add_le_add le_rfl ?_)
  refine (mean_ind_mono (E' := fun r => Bad W r.2.2) _ fun r hr no => ((h t).support r hr).resolve_right no).trans ?_
  refine (mean_lawWith_le_calls (h := under (ro (Hash.law G)) (engine X)) (Ψ := fun u => ind (Bad W u.2)) (Inv := fun _ _ => True)
    (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun c u _ _ _ => ?_) hA.law (Prog.Calls.none A 0).law trivial).trans
    (by rw [ind_neg (by rintro ⟨_, _, ⟨⟩, _⟩), zero_add])
  rw [under, mean_map]
  refine (mean_lawWith_le_calls (h := ro (Hash.law G)) (Ψ := fun T => ind (Bad W T)) (δ := ε) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun z T _ _ _ => ?_) (engine_chains c u.1).law (Prog.Calls.none _ 0).law trivial).trans_eq (by simp)
  cases e : chains z
  · refine (mean_le _ fun r hr => ind_mono fun ⟨y, a, b, w⟩ => ⟨y, a, ?_, w⟩).trans le_self_add
    rwa [(mem_ro _ hr).1, update_of_ne fun k => by subst k; exact Bool.false_ne_true (e.symm.trans (only _ _ w))] at b
  · have := ro_rare _ rare (call z) (Prog.Calls.call_one z).law T
    rwa [lawWith_call] at this

/-- A reply in a program with no dealer and no list, where a coin that meets a node is bad. -/
theorem ends_reply_bad {s : G.Real} {T : Tb G} {i n e entry L m Q} (hL : s.runs i n = .live L) (hd : L.req.prog.dealers = ∅)
    (lt : L.view.len < L.req.prog.last) (hm : X.read L.req.prog (L.view.len + 1) e = some m)
    (own : ∀ x, L.req.prog.owner x ≠ some i) (test : ∀ r e, L.req.prog.test r e)
    (near : ∀ a c, ∀ k < (L.req.prog.blocks c).length, L.view.len + 1 = L.req.prog.depth + k + 1 →
      Meets (G.ring c).node (L.req.prog.coins (L.view.len + 1) a.2 c).2 → W (.chain (L.view.len + 1) L.view.now e) a)
    (bad : ∀ r T', Bad W T' → Q r T')
    (h : ∀ a T', T' (.chain (L.view.len + 1) L.view.now e) = some a → Grows T T' →
      let o := sending X
        { L with view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }
        (s.table L.req.prog) i entry
      Q (o.1, { s with runs := put s.runs i n (.live o.2) }) T') :
    Ends (engine X (.reply i n e entry) s) T Q := by
  have nl : ¬ L.req.prog.Linked := by simp [Program.Linked, hd]
  simp only [engine, hL, if_pos lt, advance, hm]
  rw [if_neg (fun ⟨x, _, b, _⟩ => own x b)]
  simp only [nl, false_and, if_false, hd, toList_empty, trees, ite_self, test, not_true, and_false, false_or]
  intro a T' k g
  by_cases stop : i ∈ L.req.prog.preparers ∧ ∃ c, ∃ k < (L.req.prog.blocks c).length, L.view.len + 1 = L.req.prog.depth + k + 1 ∧
      Meets (G.ring c).node (L.req.prog.coins (L.view.len + 1) a.2 c).2
  · obtain ⟨_, c, j, b, d, z⟩ := stop
    exact ends_bad ⟨_, a, k, near a c j b d z⟩ bad
  refine ends_bind.2 (ends_pure.2 ?_)
  simp only [if_neg stop]
  show Ends (Live.send X
    { L with view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }
    (s.table L.req.prog) i entry >>= _) T' Q
  rw [send_eq (L := { L with
    view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }) hd]
  exact h a T' k g
end General

end SeedEngine.Witness
