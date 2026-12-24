import SeedEngine.Witness.GameSmall
/-! # Control in the game: the test of the own lists

Holder 1 inputs a private value, and the wire of this input is the output, which holder 1 knows. If a party does not test that
its own list stands in the reply, the coordinator adds 1 to the list. No row reads the input, so all honest parties pass, and
holder 1 holds its private value plus 1. In each use of the functionality it holds the private value itself. -/
noncomputable section
namespace SeedEngine.Witness.OwnLists
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- The program: an input of holder 1, whose wire is given out. -/
abbrev P₀ : G.Program := prog {0, 1, 2} Role.input.get none fun _ => some ⟨inputWire, none, {1}⟩

/-- The profile with this one program. -/
abbrev X₀ : G.Profile := profile fun _ => P₀

/-- The MAC toward `j` in the answer to a start. -/
def mac (a : Option (G.Dg × (G.H → G.Mac))) (j : G.H) : G.Mac := (a.map (·.2 j)).getD 0

/-- The list in a message. -/
def list : G.Sent → Z
  | .round m => m (.prog ())
  | _ => 0

/-- The value of Verdict toward `j` in a message. -/
def toward : G.Sent → G.H → G.Ver
  | .verdict m, j => m j
  | _, _ => 0

/-- The name with the salts of holders 1 and 2. -/
def name (a b : Option G.Dg) : Name := ⟨false, ![default, a.getD default, b.getD default, default], default, default⟩

/-- One call. -/
abbrev ask (c : G.Call) : Prog G.Call (Call.Ans G) (Call.Ans G c) := call c

/-- A batch among holders 0, 1 and 2, with the private value `x` at holder 1. The corrupt holder 0 has streams that are zero. The
coordinator adds messages as it should, but for the list of holder 1, to which it adds 1. -/
def play (x : Z) : Prog G.Call (Call.Ans G) Unit := do
  let _ ← ask (.fix fun _ => zero)
  let a ← ask (.draw 1)
  let b ← ask (.draw 2)
  let m₁ ← ask (.start 1 (name a b) x)
  let m₂ ← ask (.start 2 (name a b) 0)
  let s₁ ← ask (.join 1 1 (mac m₂ 1) fun _ => ())
  let _ ← ask (.join 2 1 (mac m₁ 2) fun _ => ())
  let v₁ ← ask (.reply 1 1 (list s₁ + 1) ())
  let v₂ ← ask (.reply 2 1 (list s₁ + 1) ())
  let _ ← ask (.verdict 1 1 (toward v₂ 1))
  let _ ← ask (.verdict 2 1 (toward v₁ 2))
  pure ()

/-- The event: both honest parties pass, and holder 1 holds `x + 1` as the value of the output. -/
def attack (x : Z) : Prog G.Call (Call.Ans G) Prop := do
  play x
  let r₁ ← ask (.result 1 1)
  let r₂ ← ask (.result 2 1)
  pure (r₂.isSome ∧ ∃ out h, r₁ = some out ∧ out.held () false = some h ∧ h.value = some (x + 1))

/-! ## The variant -/

theorem plain {c : G.Call} {s T Q} (h : Ends (engine X₀ c s) T Q)
    (hc : (match c with | .reply .. => false | _ => true) = true := by rfl) : Ends (noOwnLists G X₀ c s) T Q := by
  cases c <;> first | exact h | cases hc

/-- The state `s'` has the streams of `s` and differs from it at the run of `i` only, which is `R`. -/
structure Next (s s' : G.Real) (i : G.H) (R : G.Run) : Prop where
  table : s'.table = s.table
  own : s'.runs i 1 = R
  other : ∀ j, j ≠ i → s'.runs j 1 = s.runs j 1

theorem next_put (s : G.Real) (i R) {s' : G.Real} (t : s'.table = s.table) {runs} (h : ∀ j, j ≠ i → runs j 1 = s.runs j 1)
    (e : s'.runs = put runs i 1 R) : Next s s' i R :=
  ⟨t, e ▸ put_self .., fun j ne => by rw [e, put_ne _ _ fun k => ne k.1, h j ne]⟩

/-- A run after Join, a reply and the list that was sent or taken. -/
def run (a b : G.Dg) (x : Z) (v : G.View) (sent : G.Msg) : G.Live :=
  ⟨⟨P₀, (name (some a) (some b)).salt, fun _ _ => default⟩, x, fun _ _ => none, 0, 0, v, sent, fun _ => none⟩

/-- The reply that the string `e` holds. -/
def reply (e : Z) : G.Msg := P₀.keep 1 fun | .prog _ => e | _ => 0

variable {s : G.Real} {T : Tb G} {i : G.H} {a b rid : G.Dg} {x : Z}

theorem step_join {y Q tb} (ht : s.table P₀ = tb) (hL : s.runs i 1 = .joining (run a b x ⟨rid, []⟩ 0))
    (hy : y = ∑ j ∈ P₀.targets.erase i, tb.join rid j i)
    (h : ∀ s' m, m = (run a b x ⟨rid, []⟩ 0).message tb i () 0 → Next s s' i (.live (run a b x ⟨rid, []⟩ m)) → Q (.round m, s') T) :
    Ends (noOwnLists G X₀ (.join i 1 y fun _ => ()) s) T Q := by
  subst ht
  refine ends_join (X := X₀) hL rfl hy ?_
  rw [sending, if_pos (by simp [run, last_eq, View.len])]
  exact h _ _ rfl (next_put s i _ rfl (fun _ _ => rfl) rfl)

theorem step_reply {e sent Q} (hL : s.runs i 1 = .live (run a b x ⟨rid, []⟩ sent))
    (h : ∀ d T' s', T' (.chain 1 rid e) = some d → Grows T T' →
      let L := run a b x (View.snoc ⟨rid, []⟩ (reply e) (d.1, d.2.1)) (reply e)
      Next s s' i (.live L) →
        Q (.verdict fun w => if i ∈ P₀.preparers ∧ w ∈ P₀.targets ∧ w ≠ i then L.toward X₀ (s.table P₀) w i else 0, s') T') :
    Ends (noOwnLists G X₀ (.reply i 1 e ()) s) T Q := by
  simp only [noOwnLists, hL]
  refine ends_reply (put_self ..) rfl (fun _ => rfl) (by simp [run, last_eq, View.len]) rfl (fun _ _ _ => rfl) (fun _ _ => trivial)
    fun d T' k g => ?_
  rw [sending, if_neg (by simp [run, last_eq, View.snoc, View.len])]
  exact h d T' _ k g (next_put s i _ rfl (fun j ne => put_ne _ _ fun k => ne k.1) rfl)

theorem step_verdict {y e d Q} (hL : s.runs i 1 = .live (run a b x (View.snoc ⟨rid, []⟩ (reply e) d) (reply e)))
    (hy : y (.odd ()) + (run a b x (View.snoc ⟨rid, []⟩ (reply e) d) (reply e)).toward X₀ (s.table P₀) i i (.odd ()) = 0)
    (h : ∀ s', Next s s' i (.passed rid ((run a b x (View.snoc ⟨rid, []⟩ (reply e) d) (reply e)).result (s.table P₀) i)) →
      Q ((), s') T) :
    Ends (noOwnLists G X₀ (.verdict i 1 y) s) T Q :=
  ends_verdict (X := X₀) hL (by simp [run, last_eq, View.snoc, View.len]) (fun _ k => by cases k)
    (fun c hc => by rw [mem_singleton.1 hc]; exact hy) (h _ (next_put s i _ rfl (fun _ _ => rfl) rfl))

theorem list_eq (t : G.Table) : (run a b x ⟨rid, []⟩ 0).message t 1 () 0 (.prog ()) =
    x - ∑ U : G.Sets, if 1 ∈ U.1 then 0 else t.src rid U := by
  rw [Live.message, if_pos ⟨rfl, rfl⟩]
  simp [run, Program.listed, Program.masked, Program.own, Points.at, without, Live.world]
  exact sum_congr rfl fun U _ => by congr

theorem toward_run (t : G.Table) (x y : Z) (v : G.View) (m : G.Msg) {w : Fin 4} (hw : w ≠ 3) :
    (run a b y v m).toward X₀ (t.mix zero) w 2 (.odd ()) + (run a b x v m).toward X₀ (t.mix zero) w 1 (.odd ()) = 0 := by
  have z : ∀ l, (t.mix zero).verdict v.now w s(l, 0) = 0 := fun l => (verdict_mix t _ w l 0).trans (if_neg fun k => k.2 rfl)
  rw [(toward_eq (L := run a b x v m) (ρ := .input) rfl hw z).1, (toward_eq (L := run a b y v m) (ρ := .input) rfl hw z).2]
  have b0 : ∀ y o W u c, (run a b y v m).req.prog.blinded (.odd ()) o W u c = 0 := fun _ => blinded_zero (ρ := .input) nofun
  rw [b0, b0]
  simp [run]

theorem real (x : Z) (t : G.Table) : Runs (noOwnLists G X₀) (attack x) (begin t) (fun _ => none) fun a _ _ => a := by
  have e1 : P₀.targets.erase 1 = {0, 2} := by decide
  have e2 : P₀.targets.erase 2 = {0, 1} := by decide
  refine Runs.bind (runs_call.2 ?_)
  refine plain ?_
  refine ends_fix (runs_call.2 ?_)
  refine plain ?_
  refine ends_draw (by decide) rfl fun a => runs_call.2 ?_
  refine plain ?_
  refine ends_draw (by decide) rfl fun b => runs_call.2 ?_
  refine plain ?_
  dsimp only [begin]
  refine ends_start rfl (fits (x := name (some a) (some b)) (by decide) _ _ _) fun rid T₁ k₁ _ => runs_call.2 ?_
  refine plain ?_
  dsimp only
  refine ends_start rfl (fits (x := name (some a) (some b)) (by decide) _ _ _) fun rid' T₂ k₂ g₂ => runs_call.2 ?_
  obtain rfl := g₂.eq k₁ k₂
  dsimp only
  refine step_join (a := a) (b := b) (x := x) (rid := rid') (tb := t.mix zero) rfl rfl (by
    rw [e1, sum_pair (by decide)]; simp [mac, Real.table, join_mix]) fun s₁ m₁ hm n₁ => runs_call.2 ?_
  dsimp only
  have t₁ : s₁.table P₀ = t.mix zero := congrFun n₁.table _
  refine step_join (a := a) (b := b) (x := 0) (rid := rid') t₁ (n₁.other 2 (by decide)) (by
    rw [e2, sum_pair (by decide)]; simp [mac, Real.table, join_mix]) fun s₂ m₂ _ n₂ => runs_call.2 ?_
  have t₂ : s₂.table P₀ = t.mix zero := (congrFun n₂.table _).trans t₁
  have o₁ := (n₂.other 1 (by decide)).trans n₁.own
  have he := (congrFun hm (.prog ())).trans (list_eq _)
  clear n₁
  dsimp only [list]
  generalize he' : m₁ (.prog ()) + 1 = e
  refine step_reply o₁ fun d T₃ s₃ k₃ _ n₃ => runs_call.2 ?_
  dsimp only
  refine step_reply ((n₃.other 2 (by decide)).trans n₂.own) fun d' T₄ s₄ k₄ g₄ n₄ => runs_call.2 ?_
  dsimp only
  obtain rfl := g₄.eq k₃ k₄
  have t₃ : s₃.table P₀ = t.mix zero := (congrFun n₃.table _).trans t₂
  have t₄ : s₄.table P₀ = t.mix zero := (congrFun n₄.table _).trans t₃
  refine step_verdict ((n₄.other 1 (by decide)).trans n₃.own) (by
    simp only [toward]; rw [if_pos (by decide), t₃, t₄]; exact toward_run _ _ _ _ _ (by decide)) fun s₅ n₅ => runs_call.2 ?_
  have t₅ : s₅.table P₀ = t.mix zero := (congrFun n₅.table _).trans t₄
  refine step_verdict ((n₅.other 2 (by decide)).trans n₄.own) (by
    simp only [toward]; rw [if_pos (by decide), t₂, t₅, add_comm]; exact toward_run _ _ _ _ _ (by decide)) fun s₆ n₆ => ?_
  refine runs_call.2 (plain (ends_result (runs_call.2 (plain (ends_result (runs_pure.2 ?_))))))
  dsimp only
  rw [n₆.own, n₆.other 1 (by decide), n₅.own, t₄]
  refine ⟨rfl, _, _, rfl, rfl, ?_⟩
  · dsimp only
    rw [if_pos (mem_singleton_self _)]
    refine congrArg some ((wire_none (T := {0, 1, 2}) (ρ := .input) ..).trans ?_)
    have := replies_snoc (T := {0, 1, 2}) (ρ := .input) (a := none) (out := fun _ => some ⟨inputWire, none, {1}⟩) nofun
      (fun _ => P₀) rid' e _ (d'.1, d'.2.1) rfl
    refine (congrArg (_ + ·) this).trans ?_
    rw [← he', he]
    simp [Program.mine, Live.world, run, View.snoc]
    ring

/-! ## The functionality -/

/-- Holder 1 has joined with `x` only, and holds `x` at each pass. -/
def Keeps (x : Z) (s : G.Func) : Prop :=
  (∀ rid B, s.records rid = some B → B.req.prog = P₀ ∧ ∀ y, B.priv 1 = some y → y = x) ∧
  ∀ n out, s.stand 1 n = .passed out → ∀ h, out.held () false = some h → h.value = some x

theorem value_eq {B : G.Record} (hP : B.req.prog = P₀) {t y e} (hy : B.priv 1 = some y) (h : B.Allows t y e) (rid g got pts) :
    ∀ h, (B.result t y rid 1 g got pts).held () false = some h → h.value = some y := by
  obtain ⟨n, ⟨P, salt, source⟩, car, las, priv, named, stage, given, terms, own, spoiled, first⟩ := B
  obtain rfl : P = P₀ := hP
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ stage from h.2.1)
  rintro _ ⟨⟩
  dsimp only
  rw [if_pos (mem_singleton_self _)]
  refine congrArg some ((wire_none (T := {0, 1, 2}) (ρ := .input) ..).trans ?_)
  refine (congrArg (_ + ·) (run_input ..)).trans ?_
  replace hy : priv 1 = some y := hy
  simp [Record.privs, hy]

theorem keeps {s s' : G.Func} {T c r} (hs : Keeps x s) (m : Move X₀ matching s T c r s')
    (hc : ∀ n y, c = .inl (.start 1 n y) → y = x) : Keeps x s' := by
  have record : ∀ rid (B : G.Record), (B.req.prog = P₀ ∧ ∀ y, B.priv 1 = some y → y = x) →
      ∀ rid' B', update s.records rid (some B) rid' = some B' → B'.req.prog = P₀ ∧ ∀ y, B'.priv 1 = some y → y = x :=
    fun rid B k rid' B' e => by
      by_cases n : rid' = rid
      · subst n; rw [update_self] at e; cases e; exact k
      · rw [update_of_ne n] at e; exact hs.1 _ _ e
  have stand : ∀ i n R, (i = 1 → ∀ out, R = .passed out → ∀ h, out.held () false = some h → h.value = some x) →
      ∀ n' out, put s.stand i n R 1 n' = .passed out → ∀ h, out.held () false = some h → h.value = some x :=
    fun i n R k n' out e => by
      rcases put_cases s.stand i n R 1 n' with ⟨a, -, c⟩ | ⟨-, c⟩
      exacts [k a.symm out (c.symm.trans e), hs.2 _ _ (c.symm.trans e)]
  cases m with
  | start i n priv y rid B e _ _ hB _ _ =>
    have k : B.req.prog = P₀ ∧ ∀ y, B.priv 1 = some y → y = x := by
      rcases hB with hB | ⟨-, rfl⟩
      · exact hs.1 _ _ hB
      · obtain rfl := Option.some.inj e; exact ⟨rfl, nofun⟩
    refine ⟨record _ _ ⟨k.1, fun y hy => ?_⟩, stand _ _ _ fun _ _ => nofun⟩
    by_cases o : i = 1
    · subst o
      simp only [update_self, Option.some.injEq] at hy
      exact hy.symm.trans (hc _ _ rfl)
    · exact k.2 y (by simpa only [update_of_ne (Ne.symm o)] using hy)
  | go i n rid B => exact ⟨hs.1, stand _ _ _ fun _ _ => nofun⟩
  | name rid e B hB => exact ⟨record _ _ (hs.1 _ B hB), hs.2⟩
  | enter i n e offset rid r B y z u _ _ hB => exact ⟨record _ _ (hs.1 _ B hB), stand _ _ _ fun _ _ => nofun⟩
  | spoil rid B hB => exact ⟨record _ _ (hs.1 _ B hB), hs.2⟩
  | pass i n g e got pts rid r B y _ hB hy ok =>
    refine ⟨record _ _ (hs.1 _ B hB), stand _ _ _ fun o out k => ?_⟩
    subst o
    cases k
    obtain rfl := (hs.1 _ B hB).2 y hy
    exact value_eq (hs.1 _ B hB).1 hy ok _ _ _ _
  | fail i n o => exact ⟨hs.1, stand _ _ _ fun _ _ => nofun⟩
  | _ => exact hs

theorem ideal (x : Z) (t) : Always X₀ matching (attack x) (first t, fun _ => none) fun a _ => ¬ a := by
  have adv : ∀ {s s'}, Moves X₀ matching s s' → Keeps x s.1 → Keeps x s'.1 :=
    fun h => h.inv fun _ _ _ _ _ k m => keeps k m nofun
  refine Always.bind ((always_inv (J := Keeps x) (o := fun | .start i _ y => decide (i = 1 ∧ y ≠ x) | _ => false)
    (fun c a s s' hc hs st => ?_) ?_ ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩).mono fun _ s hs => ?_)
  · cases c with
    | start i n y =>
      obtain ⟨b, u, m, -, k, -⟩ := st
      refine adv k (keeps hs m fun n' y' e => ?_)
      cases e
      simpa using hc
    | store | draw => exact keeps hs st.1 nofun
    | result | peek => exact st.2 ▸ hs
    | _ => exact adv st hs
  · simp [play, Prog.Calls, call, bind, Prog.bind, pure]
  · rintro r₁ _ ⟨rfl, e₁⟩ r₂ _ - ⟨-, out, h, e, k, v⟩
    have : s.1.stand 1 1 = .passed out := by
      revert e; cases s.1.stand 1 1 <;> simp [outcome]
    simpa [v] using hs.2 _ _ this h k

/-- **The test of the own lists is needed.** -/
theorem control (x : Z) : Wins X₀ matching (noOwnLists G X₀) (attack x) :=
  wins (fun _ => good_input (Subset.refl _) _ fun _ _ e => by cases e; exact ⟨rfl, Subset.refl _⟩) (fun _ => not_linked)
    (by iterate 13 refine ⟨by dsimp only; decide, fun _ => ?_⟩
        trivial) (real x) (ideal x)

/-- The theorem fails for the engine without this test. -/
theorem fails : ¬ RealizesWith noOwnLists := (control 0).not_realizes

end SeedEngine.Witness.OwnLists
