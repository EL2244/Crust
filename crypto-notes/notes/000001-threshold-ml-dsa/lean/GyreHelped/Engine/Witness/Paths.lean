import GyreHelped.Engine.Witness.OwnPoint
import GyreHelped.Engine.Proof.Check.Complete
/-! # Tools for the controls of the check: copies of the check, and paths through a small batch

The controls of the check remove one test at a time. This file writes the check with its parts as arguments (`checkWith`,
`lastWith`, `batchWith`), ties these copies to the check (`check_eq`, `lastOpen_eq`, `batch_eq`), and follows a batch with at
most one product through its single fold. `SoundOf` is the soundness of the check for any plan of a batch, and `not_sound_of` refutes
it from one false result that passes at all coins. -/
noncomputable section
namespace GyreHelped.Engine.Witness.Paths
open Classical Finset Function Common Polynomial OwnPoint

variable {κ : ℕ} {S α : Type}

/-! ## Paths -/

section Goes
variable {ok : List (S × ℕ) → List Fq[X] → Prop} {V : List (Input κ)} {a : α}
theorem goes_list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} {ps : List Fq[X]} (hl : ps.length = v.length)
    (hok : ok v ps) (h : Goes ok (k ps) V a) : Goes ok (.list v k) (.listed ps :: V) a := by
  have e : (Plan.list v k).after (.listed ps) = k ps := by simp [hl]
  refine ⟨⟨fun ps' h' => ⟨v, k, rfl, ?_⟩, e ▸ h.1⟩, (show ((Plan.list v k).after _).run V = _ from e ▸ h.2)⟩
  cases h'
  exact hok
theorem accepts_map {S' : Type} (f : S → S') {ok' : List (S' × ℕ) → List Fq[X] → Prop}
    (hok : ∀ v ps, ok v ps → ok' (v.map (Prod.map f id)) ps) :
    ∀ {c : Plan κ S α} {V : List (Input κ)}, Accepts ok c V → Accepts ok' (c.map f id) V
  | _, [], _ => trivial
  | c, e :: V, h => ⟨fun ps he => by
      obtain ⟨v, k, rfl, h'⟩ := h.1 ps he
      exact ⟨_, _, rfl, hok v ps h'⟩, by rw [Plan.after_map]; exact accepts_map f hok h.2⟩
/-- A path of a plan is a path of the plan read through a map of held values. -/
theorem goes_map {S' : Type} (f : S → S') {ok' : List (S' × ℕ) → List Fq[X] → Prop}
    (hok : ∀ v ps, ok v ps → ok' (v.map (Prod.map f id)) ps) {c : Plan κ S α} (h : Goes ok c V a) :
    Goes ok' (c.map f id) V a := ⟨accepts_map f hok h.1, by rw [Plan.run_map, h.2]; rfl⟩
end Goes

variable [AddCommGroup S] [Module Fq S]

/-! ## The check with its parts as arguments -/

section Copies
variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- The left vector of the joined claim, with the weight `w γ t` on show `t`. -/
def joinU (w : Ext Fq → ℕ → Ext Fq) (γ : Ext Fq) (log : List (Show S × (Fin g.κ → Fq))) : ℕ → Ext S :=
  ((log.mapIdx fun t x => x.1.pairs.map fun p => (w γ t).scale p.1).flatten.getD · 0)
/-- The right vector of the joined claim. -/
def joinV (log : List (Show S × (Fin g.κ → Fq))) : ℕ → Ext S :=
  ((log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten.getD · 0)
/-- The right side of the joined claim. -/
def joinZ (w : Ext Fq → ℕ → Ext Fq) (γ : Ext Fq) (log : List (Show S × (Fin g.κ → Fq))) : Ext S :=
  (log.mapIdx fun t x => (w γ t).scale (pub x.2 - x.1.lin)).sum
/-- The weights of the check: `γ^(t+1)` on show `t`. -/
def powers (γ : Ext Fq) (t : ℕ) : Ext Fq := γ.pow (t + 1)
/-- The check, with the weights `w` of its joining and the plan `tail` that follows on the joined claim. -/
def checkWith (w : Ext Fq → ℕ → Ext Fq) (tail : ℕ → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) (n : ℕ) (τ' : ℕ → S)
    (log : List (Show S × (Fin g.κ → Fq))) : Plan g.κ S α :=
  let pairs := (log.map (·.1.pairs.length)).sum
  if 2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairs then .stop else
  .deal (checkCounts g.κ pairs).1 (checkCounts g.κ pairs).2 <| .echo <| .take <| .echo <| coinPlan g τ' 0 (.coin 0) fun γ =>
    tail pairs (joinU g w γ log) (joinV g log) (joinZ g pub w γ log)
theorem check_eq (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) :
    check g pub n τ τ' log k =
      checkWith g pub powers (folds g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H k) 0 (coinShares g.κ)) n τ' log := rfl

/-- The values of the last opening. -/
def lastList (n : ℕ) (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (δ : Ext Fq) : List (S × ℕ) :=
  (List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn (combine (Ext.read τ' i) τ n δ)).map (·, g.D₀)
/-- The last opening, with the test `test` on its polynomials. -/
def lastWith (test : List Fq[X] → Prop) (n : ℕ) (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α) : Plan g.κ S α :=
  .echo <| .coin .degree fun δ => .list (lastList g n τ τ' i F G H δ) fun ps => if test ps then .echo k else .stop
/-- The test of the check: `f(ρ) g(ρ) = H(ρ)` in each lane. -/
def laneTest (κ : ℕ) (ps : List Fq[X]) : Prop := ∀ s : Fin κ, (laneExt ps 0 s).mul (laneExt ps 16 s) = laneExt ps 32 s
theorem lastOpen_eq (n : ℕ) (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α) :
    lastOpen g n τ τ' i F G H k = lastWith g (laneTest g.κ) n τ τ' i F G H k := by
  unfold lastOpen lastWith laneTest lastList
  exact congrArg _ (congrArg _ (_root_.funext fun _ => congrArg _ (_root_.funext fun _ => by congr)))

/-- A batch whose check after the circuit is `chk`. -/
def batchWith (n nC : ℕ) (chk : α → List (Show S × (Fin g.κ → Fq)) → Plan g.κ S α) (c : Circ g.κ S α) : Plan g.κ S α :=
  if 2 ^ 24 < n + nC then .stop else .deal n nC <| .take (c.plan chk [])
/-- The batch with the weights `w` in its joining and the test `test` in its last opening. -/
def batchBy (w : Ext Fq → ℕ → Ext Fq) (test : List Fq[X] → Prop) (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) : Plan g.κ S α :=
  batchWith g n nC (fun a => checkWith g pub w
    (folds g pub τ' (fun i F G H => lastWith g test n τ τ' i F G H (.pass a)) 0 (coinShares g.κ)) n τ') c
/-- With the check's weights and test, the copy is the batch. -/
theorem batch_eq (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) :
    batch g pub n nC τ τ' c = batchBy g pub powers (laneTest g.κ) n nC τ τ' c := by
  simp only [batch, batchBy, batchWith, check_eq, lastOpen_eq]

/-- The values of a coin's list, from place `i` of the check's tape. -/
def coinList (τ' : ℕ → S) (i : ℕ) : List (S × ℕ) := (List.range (coinShares g.κ)).map fun j => (τ' (i + j), g.D₀)
/-- The values of `H` at the nodes 0, 1 and 2 of a last fold of one chunk, after the lanes `fs` of its kept values. -/
def nodeVals (τ' : ℕ → S) (i : ℕ) (z : Ext S) (fs : List (Fin g.κ → Fq)) (c : ℕ) : Ext S :=
  if c = 1 then z else fun kk => kept pub (τ' (i + 16 * (c / 2) + kk)) (fs.getD (16 * (c / 2) + kk) 0)
end Copies

section Path
variable {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {ok : List (S × ℕ) → List Fq[X] → Prop} {V : List (Input g.κ)} {a : α}

theorem goes_one {n nC : ℕ} {chk : α → List (Show S × (Fin g.κ → Fq)) → Plan g.κ S α} {v : List (Show S)}
    {r : List (Fin g.κ → Fq) → α} {os : List (Fin g.κ → Fq)} (hn : n + nC ≤ 2 ^ 24) (hl : os.length = v.length)
    (h : Goes ok (chk (r os) (v.zip os)) V a) :
    Goes ok (batchWith g n nC chk (.ask v fun o => .ret (r o))) (.dealt :: .taken :: .shown os :: V) a := by
  unfold batchWith
  rw [if_neg (by omega)]
  exact goes_deal (goes_take (goes_show hl h))

theorem goes_checkWith {w : Ext Fq → ℕ → Ext Fq} {tail : ℕ → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α} {n : ℕ}
    {τ' : ℕ → S} {log : List (Show S × (Fin g.κ → Fq))} {ps : List Fq[X]} {γ : Ext Fq} {m : ℕ}
    (hm : (log.map (·.1.pairs.length)).sum = m) (h1 : n + log.length ≤ 2 ^ 24) (h2 : m ≤ 16 ^ 8)
    (hl : ps.length = coinShares g.κ) (hok : ok (coinList g τ' 0) ps)
    (h : Goes ok (tail m (joinU g w γ log) (joinV g log) (joinZ g pub w γ log)) V a) :
    Goes ok (checkWith g pub w tail n τ' log) (.dealt :: .echoed :: .taken :: .echoed :: .listed ps :: .coin γ :: V) a := by
  subst hm
  unfold checkWith
  dsimp only
  rw [if_neg (by omega)]
  exact goes_deal (goes_echo (goes_take (goes_echo (goes_list (by simpa using hl) hok (goes_coin h)))))

theorem folds_one {τ' : ℕ → S} {last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} {f i len : ℕ} (hlen : len ≤ 1)
    {u v : ℕ → Ext S} {z : Ext S} : folds g pub τ' last f i len u v z =
      fold g pub τ' f 1 0 (Ext.read τ' i) (Ext.read τ' (i + 16)) (i + 32) len u v z fun i' _ u' v' z' => last i' (u' 0) (v' 0) z' := by
  rw [folds, if_neg (by omega), max_eq_right hlen]

theorem goes_fold {τ' : ℕ → S} {f i len : ℕ} {A B z : Ext S} {u v : ℕ → Ext S}
    {k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α} {ρ : Ext Fq} {fs : List (Fin g.κ → Fq)}
    {ps : List Fq[X]} (hρ : ¬ IsNode 0 3 ρ) (hfs : fs.length = 32) (hl : ps.length = coinShares g.κ)
    (hok : ok (coinList g τ' (i + 32)) ps)
    (h : Goes ok (k (i + 32 + coinShares g.κ) ρ (fun p => interp 0 2 (fun c => chunk 1 len u A c p) ρ)
      (fun p => interp 0 2 (fun c => chunk 1 len v B c p) ρ) (interp 0 3 (nodeVals g pub τ' i z fs) ρ)) V a) :
    Goes ok (fold g pub τ' f 1 0 A B i len u v z k) (.shown fs :: .echoed :: .listed ps :: .coin ρ :: V) a := by
  have hs : (List.range' 0 (2 * 1 + 1 - 2 * 0)).filter (· ≠ 1) = [0, 2] := by decide
  unfold fold
  dsimp only
  rw [hs]
  refine goes_show (by simp [hfs]) (goes_echo (goes_list (by simpa using hl) hok (goes_coin ?_)))
  rw [if_neg hρ]
  convert h using 2 <;> first | rfl | skip
  unfold interp
  refine sum_congr rfl fun c hc => congrArg _ ?_
  have : c = 0 ∨ c = 1 ∨ c = 2 := by simp at hc; omega
  rcases this with rfl | rfl | rfl <;> simp [nodeVals]

/-- A batch of one round with at most one product, from its start to the plan `last` after its one fold. -/
theorem goes_through {w : Ext Fq → ℕ → Ext Fq} {last : α → ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} {n nC m : ℕ} {τ' : ℕ → S}
    {v : List (Show S)} {r : List (Fin g.κ → Fq) → α} {os fs : List (Fin g.κ → Fq)} {ps₀ ps₁ : List Fq[X]} {γ ρ : Ext Fq}
    (hn : n + nC ≤ 2 ^ 24) (hl : os.length = v.length) (hv : n + v.length ≤ 2 ^ 24)
    (hm : ((v.zip os).map (·.1.pairs.length)).sum = m) (hm1 : m ≤ 1) (hρ : ¬ IsNode 0 3 ρ) (hfs : fs.length = 32)
    (l0 : ps₀.length = coinShares g.κ) (l1 : ps₁.length = coinShares g.κ) (h0 : ok (coinList g τ' 0) ps₀)
    (h1 : ok (coinList g τ' (coinShares g.κ + 32 + 32)) ps₁)
    (h : Goes ok (last (r os) (coinShares g.κ + 32 + 32 + coinShares g.κ)
      (interp 0 2 (fun c => chunk 1 m (joinU g w γ (v.zip os)) (Ext.read τ' (coinShares g.κ)) c 0) ρ)
      (interp 0 2 (fun c => chunk 1 m (joinV g (v.zip os)) (Ext.read τ' (coinShares g.κ + 16)) c 0) ρ)
      (interp 0 3 (nodeVals g pub τ' (coinShares g.κ + 32) (joinZ g pub w γ (v.zip os)) fs) ρ)) V a) :
    Goes ok (batchWith g n nC (fun a => checkWith g pub w (folds g pub τ' (last a) 0 (coinShares g.κ)) n τ')
      (.ask v fun o => .ret (r o))) (.dealt :: .taken :: .shown os :: .dealt :: .echoed :: .taken :: .echoed :: .listed ps₀ ::
        .coin γ :: .shown fs :: .echoed :: .listed ps₁ :: .coin ρ :: V) a := by
  refine goes_one hn hl (goes_checkWith hm (by simp [hl]; omega) (by omega) l0 h0 ?_)
  rw [folds_one hm1]
  exact goes_fold hρ hfs l1 h1 h

theorem goes_lastWith {test : List Fq[X] → Prop} {n i : ℕ} {τ τ' : ℕ → S} {F G H : Ext S} {k : Plan g.κ S α} {δ : Ext Fq}
    {ps : List Fq[X]} (hl : ps.length = 64) (hok : ok (lastList g n τ τ' i F G H δ) ps) (ht : test ps) (h : Goes ok k V a) :
    Goes ok (lastWith g test n τ τ' i F G H k) (.echoed :: .coin δ :: .listed ps :: .echoed :: V) a := by
  unfold lastWith
  refine goes_echo (goes_coin (goes_list (by simp [lastList, hl]) hok ?_))
  rw [if_pos ht]
  exact goes_echo h
end Path

/-! ## Views -/

/-- The inputs up to the joining coin: the lanes `os` of the round of shows and the coin's list `ps`. -/
def toJoin (os : List (Fin κ → Fq)) (ps : List Fq[X]) : List (Input κ) :=
  [.dealt, .taken, .shown os, .dealt, .echoed, .taken, .echoed, .listed ps]
/-- The inputs from the joining coin to the fold's coin. -/
def toFold (fs : List (Fin κ → Fq)) (ps : List Fq[X]) : List (Input κ) := [.shown fs, .echoed, .listed ps]
/-- The inputs up to the last list. -/
def toLast (os : List (Fin κ → Fq)) (ps₀ : List Fq[X]) (γ : Ext Fq) (fs : List (Fin κ → Fq)) (ps₁ : List Fq[X]) (ρ δ : Ext Fq) :
    List (Input κ) := toJoin os ps₀ ++ .coin γ :: (toFold fs ps₁ ++ [.coin ρ, .echoed, .coin δ])

/-- Every polynomial of the list is zero at every lane. -/
def ZeroLanes (κ : ℕ) (ps : List Fq[X]) : Prop := ∀ P ∈ ps, ∀ s : Fin κ, P.eval (lanePt s) = 0
theorem ZeroLanes.laneExt {ps : List Fq[X]} (h : ZeroLanes κ ps) (o : ℕ) (s : Fin κ) : laneExt ps o s = 0 := by
  funext c
  simp only [Engine.laneExt, List.getD_eq_getElem?_getD]
  cases e : ps[o + c]? with
  | none => simp
  | some P => exact h P (List.mem_of_getElem? e) s
theorem ZeroLanes.test {ps : List Fq[X]} (h : ZeroLanes κ ps) : laneTest κ ps := fun s => by
  rw [h.laneExt, h.laneExt, h.laneExt]; funext c; simp [Ext.mul, Ext.act]

/-- **A path through the small batch.** If the test of lists accepts `ps i` for the coin's list at place `i`, and for any last list
some polynomials with zero lanes, then the small batch passes with any lanes `o`, at all coins off the fold's nodes. -/
theorem small_passes {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {ok : List (S × ℕ) → List Fq[X] → Prop} (τ τ' : ℕ → S)
    (ps : ℕ → List Fq[X]) (hl : ∀ i, (ps i).length = coinShares g.κ) (hok : ∀ i, ok (coinList g τ' i) (ps i))
    (hlast : ∀ v : List (S × ℕ), (∀ x ∈ v, x.2 = g.D₀) → ∃ qs, qs.length = v.length ∧ ok v qs ∧ ZeroLanes g.κ qs)
    (o : Fin g.κ → Fq) (γ δ : Ext Fq) {ρ : Ext Fq} (hρ : ¬ IsNode 0 3 ρ) : ∃ qs, Goes ok (small g pub τ τ')
      (toLast [o] (ps 0) γ (List.replicate 32 0) (ps (coinShares g.κ + 32 + 32)) ρ δ ++ [.listed qs, .echoed]) [o] := by
  have key : ∀ i F G H, ∃ qs, Goes ok (lastWith g (laneTest g.κ) 3 τ τ' i F G H (.pass [o]))
      [.echoed, .coin δ, .listed qs, .echoed] [o] := fun i F G H => by
    obtain ⟨qs, h1, h2, h3⟩ := hlast (lastList g 3 τ τ' i F G H δ) (by simp [lastList])
    exact ⟨qs, goes_lastWith (by simpa [lastList] using h1) h2 h3.test goes_pass⟩
  rw [small, batch_eq]
  exact Exists.imp (fun _ h => goes_through (r := id) (m := 1) (by norm_num) rfl (by norm_num) rfl le_rfl hρ (by simp) (hl _) (hl _)
    (hok _) (hok _) h) (key _ _ _ _)

/-! ## Soundness of a plan of a batch -/

/-- The soundness of the check (`Check.Sound`, its result), for the plan `B` of a batch in the clear on lanes. -/
def SoundOf (B : ∀ (g : Geometry) (_n _nC : ℕ) (_τ _τ' : ℕ → Fin g.κ → Fq) {α : Type} (_c : Circ g.κ (Fin g.κ → Fq) α),
    Plan g.κ (Fin g.κ → Fq) α) : Prop :=
  ∀ (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type} (c : Circ g.κ (Fin g.κ → Fq) α),
  ∃ bad : List (Input g.κ) → Finset (Ext Fq), (∀ V, #(bad V) ≤ ((B g n nC τ τ' c).run V).budget (showCount V)) ∧
    ∀ V a, (B g n nC τ τ' c).run V = .pass a → (∀ V₀ ps, V₀ ++ [.listed ps] <+: V → ((B g n nC τ τ' c).run V₀).ListTrue ps) →
      (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) → a = c.run.2
/-- **The twin of every control below.** The batch is sound. -/
theorem batch_sound : SoundOf fun g n nC τ τ' _ c => batch g LinearMap.id n nC τ τ' c := fun g n nC τ τ' _ c =>
  let ⟨bad, h1, h2⟩ := Check.sound g n nC τ τ' c
  ⟨bad, h1, fun V a h3 h4 h5 => (h2 V a h3 h4 h5).1⟩

theorem coins_toLast {os fs : List (Fin κ → Fq)} {ps₀ ps₁ qs : List Fq[X]} {γ ρ δ r : Ext Fq} {V₀ : List (Input κ)}
    (h : V₀ ++ [.coin r] <+: toLast os ps₀ γ fs ps₁ ρ δ ++ [.listed qs, .echoed]) :
    (V₀ = toJoin os ps₀ ∧ r = γ) ∨ (V₀ = toJoin os ps₀ ++ .coin γ :: toFold fs ps₁ ∧ r = ρ) ∨
      (V₀ = toJoin os ps₀ ++ .coin γ :: (toFold fs ps₁ ++ [.coin ρ, .echoed]) ∧ r = δ) := by
  simp only [toLast, toJoin, toFold, List.cons_append, List.nil_append, snoc_prefix_cons, reduceCtorEq, and_false,
    false_or, Input.coin.injEq, List.prefix_nil, List.append_eq_nil_iff, List.cons_ne_self, exists_false, or_false] at h ⊢
  rcases h with ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, ⟨rfl, rfl⟩ |
    ⟨_, rfl, _, rfl, _, rfl, _, rfl, ⟨rfl, rfl⟩ | ⟨_, rfl, _, rfl, rfl, rfl⟩⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

/-- A false result that passes on true lists at all coins off the nodes, after inputs fixed ahead of each coin, refutes
soundness. -/
theorem not_sound_of {B : ∀ (g : Geometry) (_n _nC : ℕ) (_τ _τ' : ℕ → Fin g.κ → Fq) {α : Type}
      (_c : Circ g.κ (Fin g.κ → Fq) α), Plan g.κ (Fin g.κ → Fq) α}
    (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type} (c : Circ g.κ (Fin g.κ → Fq) α) {a : α} (ha : a ≠ c.run.2)
    (os fs : List (Fin g.κ → Fq)) (ps₀ ps₁ : List Fq[X]) (hc : os.length + fs.length ≤ 60)
    (h : ∀ γ ρ δ, ¬ IsNode 0 3 ρ → ∃ qs, Goes LanesOf (B g n nC τ τ' c) (toLast os ps₀ γ fs ps₁ ρ δ ++ [.listed qs, .echoed]) a) :
    ¬ SoundOf B := by
  intro hs
  obtain ⟨bad, hcard, hpass⟩ := hs g n nC τ τ' c
  have hb : ∀ V, showCount V ≤ 60 → #(bad V) ≤ 92 := fun V hV => (hcard V).trans ((budget_le _ _).trans (by omega))
  obtain ⟨γ, hγ⟩ := exists_outside (bad (toJoin os ps₀)) ((hb _ (by simp [showCount, toJoin]; omega)).trans (by omega))
  obtain ⟨ρ, hρ⟩ := exists_outside
    (bad (toJoin os ps₀ ++ .coin γ :: toFold fs ps₁) ∪ (range 3).image fun j : ℕ => Ext.of (j : Fq))
    ((card_union_le _ _).trans (add_le_add (hb _ (by simp [showCount, toJoin, toFold]; omega)) card_image_le) |>.trans (by simp))
  obtain ⟨δ, hδ⟩ := exists_outside (bad (toJoin os ps₀ ++ .coin γ :: (toFold fs ps₁ ++ [.coin ρ, .echoed])))
    ((hb _ (by simp [showCount, toJoin, toFold]; omega)).trans (by omega))
  rw [mem_union, not_or] at hρ
  obtain ⟨qs, hgo⟩ := h γ ρ δ fun ⟨j, hj, e⟩ => hρ.2 (mem_image.2 ⟨j, by simpa using hj, e.symm⟩)
  refine ha (hpass _ _ hgo.2 (fun V₀ ps hV => ?_) fun V₀ r hV => ?_)
  · obtain ⟨v, k, e, hv⟩ := hgo.1.at hV
    rw [e]; exact hv
  · rcases coins_toLast hV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hγ, hρ.1, hδ]
end GyreHelped.Engine.Witness.Paths
