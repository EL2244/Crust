import MoulinHelped.Sealed.Proof.CoreGive
import MoulinHelped.Sealed.Proof.CoreMark
noncomputable section
namespace MoulinHelped.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {i : Party G} {l : Shares G} {a : Proc G} {r : Broadcast G} {handed : Bool → Party G → Vals} {tags : Party G → Mac}
  {sm : Option Mark} {list : Party G → Dig} {s : Mid G} {b : Books D} {σ : Under G}

/-! # A reply of the batch on both sides -/
/-- The two hashes of a reply. -/
abbrev partOf (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sm : Option Mark) : Hashed G := .part handed tags sm
abbrev viewOf (a : Proc G) (r : Broadcast G) (list : Party G → Dig) : Hashed G := .view a.th r (only (taggers a.t a.depth) list)
abbrev heard (g : Fix G) (x : Hashed G) : (Hashed G ⊕ Party G × Source) × Dig := (.inl x, base g (.hash x))
/-- What follows the inner step y. -/
def ends (a : Proc G) (y : Response G) : Word G × Proc G := match y with
  | .complaint j => (.complaint j, { a with live := false })
  | _ => (.nothing, { a with live := false })
def took' (a : Proc G) (th : Dig) (r : Broadcast G) (m : Memory G) : Proc G := { a with th := th, past := r :: a.past, memory := m }
def lastIn (i : Party G) (a : Proc G) : Bool := i ∉ a.t.holders ∧ commits a.memory
def dueTest (a : Proc G) (sm : Option Mark) : Steps G Bool :=
  if a.depth = 1 then pure sm.isNone else sm.elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y)
def afterInner (D : Form G V) (i : Party G) (a : Proc G) (y : Out G) : Steps G (Option (Word G × Proc G)) := match y.1 with
  | .sent m => want (.seeds a.source a.first) >>= fun u => want (.close .view a.th (taggers a.t a.depth) (lastIn i a) (a.bytes i D m u y.2)) >>= fun z =>
      pure (some (.sealed z, { a with live := ¬ lastIn i a }))
  | .complaint j => pure (some (.complaint j, { a with live := false }))
  | _ => a.deposit i D
/-- The process with its term. -/
def termed (a : Proc G) (b : Phase G) (y : Vals) : Proc G := { a with memory.phases := update a.memory.phases 0 (some { b with own := update b.own .part y }) }
theorem pool_none {μ : Memory G} (h : ¬ ready μ) : pool μ = none := by
  unfold ready at h; unfold pool
  rcases e : μ.phases 0 with _ | b
  · rfl
  · rw [e] at h; simp only [Option.any_some, Option.not_isSome_iff_eq_none, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [h]
theorem reply_eq : a.reply i D l r handed tags sm list = want (.hash (partOf handed tags sm)) >>= fun h =>
    if list i ≠ h then pure (some (.nothing, { a with live := false })) else dueTest a sm >>= fun ok =>
    if ¬ ok ∨ r.request.1 ≠ [] then pure (some (.nothing, { a with live := false })) else want (.hash (viewOf a r list)) >>= fun th =>
    a.coins i r.sid >>= fun c => a.inner i D l c a.th th 0 (.inr (.reply r handed tags)) >>= fun y => afterInner D i (took' a th r y.2) y.1 := by
  have e (th : Dig) (y : Out G × Memory G) : afterInner D i (took' a th r y.2) y.1 = (match y.1.1 with
      | .sent b => do
        let last := i ∉ (took' a th r y.2).t.holders ∧ commits (took' a th r y.2).memory
        let z ← want (.close .view th (taggers (took' a th r y.2).t (took' a th r y.2).depth) last ((took' a th r y.2).bytes i D b
          (← want (.seeds (took' a th r y.2).source (took' a th r y.2).first)) y.1.2))
        pure (some (.sealed z, { took' a th r y.2 with live := ¬ last }))
      | .complaint j => (took' a th r y.2).drop (.complaint j)
      | _ => (took' a th r y.2).deposit i D) := by
    unfold afterInner lastIn
    rcases y.1.1 with _ | m | j | _
    · rfl
    · simp only [decide_eq_true_eq]; rfl
    · rfl
    · rfl
  simp only [e]
  unfold Proc.reply dueTest
  refine congrArg _ (funext fun h => ?_)
  dsimp only
  split_ifs <;> rfl
theorem runs_then {p : Steps G α} {x s'} (f : α → Steps G β) (h : lefts g i p s = (x, s')) : lefts g i (p >>= f) s = lefts g i (f x) s' := by
  rw [lefts, runs_bind, show runs g true true true i p s = _ from h]
theorem lefts_hash (x) : lefts g i (want (.hash x)) s = (base g (.hash x), { s with seen := heard g x :: s.seen }) := runs_want ..
/-- The test of the sum over the service. -/
def dueOut (g : Fix G) (s : Mid G) (i : Party G) (a : Proc G) (sm : Option Mark) : Prop :=
  if a.depth = 1 then sm = none else s.formed.lookup (.view, a.th, i) = some (taggers a.t a.depth) ∧ s.Whole .view a.th ((taggers a.t a.depth).erase i) ∧
    sm = some (sum g s.keys .view a.th (taggers a.t a.depth) i)
theorem left_due : lefts g i (dueTest a sm) s = (decide (dueOut g s i a sm), s) := by
  unfold dueTest dueOut; split_ifs
  · cases sm <;> simp
  · cases sm with
    | none => simp
    | some y =>
      refine (runs_want ..).trans ((does_due ..).trans (Prod.ext (decide_eq_decide.2 ?_) rfl))
      simp [mark_at, sum, and_assoc]
theorem left_bad (h : list i ≠ base g (.hash (partOf handed tags sm)) ∨ ¬ dueOut g s i a sm ∨ r.request.1 ≠ []) :
    lefts g i (a.reply i D l r handed tags sm list) s =
      (some (.nothing, { a with live := false }), { s with seen := [heard g (partOf handed tags sm)] ++ s.seen }) := by
  rw [reply_eq, runs_then _ (lefts_hash _)]
  split_ifs with c
  · rfl
  rw [runs_then _ left_due, if_pos (by simpa [c, dueOut, Mid.Whole, Mid.Gave] using h)]; rfl
theorem left_coins (a : Proc G) (salt) : lefts g i (a.coins i salt) s =
    ((if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers g (a.sown i) salt else 0 : Sessions.Coins G), s) := by
  unfold Proc.coins; split_ifs
  · refine (runs_then (x := seeds g (a.sown i)) (s' := s) _ (runs_want ..)).trans ((runs_map ..).trans ?_)
    rw [runs_each (v := dithers g (a.sown i) salt) fun c => (runs_map ..).trans (by rw [(runs_want ..).trans (does_pub ..)]; rfl)]
  · rfl
theorem left_good (own : Owned i a.memory) (h₁ : list i = base g (.hash (partOf handed tags sm))) (h₂ : dueOut g s i a sm) (q : r.request.1 = []) :
    let th := base g (.hash (viewOf a r list))
    let y := Hop.eval (answers (ora g) (streams g s.keys i a.rid) (fun j e => echo g s.keys i j th e)
      fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, a.th, e) ∈ s.made) ∧ y = echo g s.keys j i a.th e))
      (Sessions.step (V := V) D.level i l (if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers g (a.sown i) r.sid else 0) a.memory 0 (.inr (.reply r handed tags)))
    lefts g i (a.reply i D l r handed tags sm list) s = lefts g i (afterInner D i (took' a th r y.2) y.1)
      { s with seen := [heard g (viewOf a r list), heard g (partOf handed tags sm)] ++ s.seen, made := madeBy i th 0 y ++ s.made } := by
  intro th y
  rw [reply_eq, runs_then _ (lefts_hash _), if_neg (not_not.2 h₁), runs_then _ left_due, if_neg (by simpa [q, dueOut, Mid.Whole, Mid.Gave] using h₂),
    runs_then _ (lefts_hash _), runs_then _ (left_coins ..), runs_then _ (lefts_inner a own ..)]
  rfl
theorem left_sent {y : Out G} {m} (e : y.1 = .sent m) : lefts g i (afterInner D i a y) s =
    let z := does g true true true i (.close .view a.th (taggers a.t a.depth) (lastIn i a) (a.bytes i D m (seeds g (a.sown i)) y.2)) s
    (some (.sealed z.1, { a with live := ¬ lastIn i a }), z.2) := by
  simp only [afterInner, e]
  exact (runs_then (x := seeds g (a.sown i)) (s' := s) _ (runs_want ..)).trans (runs_then _ (runs_want ..))
theorem after_ends {y : Out G} (e : ∀ m, y.1 ≠ .sent m) (n : ¬ ready a.memory) : afterInner D i a y = pure (some (ends a y.1)) := by
  unfold afterInner ends Proc.deposit
  rcases y with ⟨_ | m | j | _, _⟩
  · simp only [pool_none n]; rfl
  · exact (e _ rfl).elim
  · rfl
  · simp only [pool_none n]; rfl
theorem after_deposit {y : Out G} (e : y.1 = .quiet) {c p} (pl : pool a.memory = some (c, p)) : afterInner D i a y =
    want (.hash (.deposit a.rid p.maskedKey)) >>= fun v => want (.deposit a.rid v a.t.holders) >>= fun pad =>
    want (.close .view a.th (taggers a.t a.depth) true (a.bytes i D (if i ∈ a.t.signers then {} else
      { sum := depositShare c.transcript.task i p (update c.own .pad pad) }) 0 0)) >>= fun z =>
    pure (some (.sealed z, termed a c (depositShare c.transcript.task i p (update c.own .pad pad)))) := by
  simp only [afterInner, e, Proc.deposit, pl]; rfl
theorem left_deposit {y : Out G} (e : y.1 = .quiet) {c p} (pl : pool a.memory = some (c, p)) : lefts g i (afterInner D i a y) s =
    let d := does g true true true i (.deposit a.rid (base g (.hash (.deposit a.rid p.maskedKey))) a.t.holders) { s with seen := heard g (.deposit a.rid p.maskedKey) :: s.seen }
    let term := depositShare c.transcript.task i p (update c.own .pad d.1)
    let z := does g true true true i (.close .view a.th (taggers a.t a.depth) true (a.bytes i D (if i ∈ a.t.signers then {} else { sum := term }) 0 0)) d.2
    (some (.sealed z.1, termed a c term), z.2) := by
  rw [after_deposit e pl]
  exact (runs_then _ (lefts_hash _)).trans ((runs_then _ (runs_want ..)).trans (runs_then _ (runs_want ..)))
variable (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j))
/-- The test of the sum in the books. -/
def dueIn (g : Fix G) (K : Keys G) (b : Books D) (i : Party G) (a : Proc G) (sm : Option Mark) : Prop :=
  if a.depth = 1 then sm = none else b.Whole .view a.th ((taggers a.t a.depth).erase i) ∧ sm = some (sum g K .view a.th (taggers a.t a.depth) i)
theorem right_hash (x) : rights g ((want (.hash x)).via (b.mock i)) σ = .pure (base g (.hash x), σ) := (rights_then _ (rights_cell ..)).trans (rights_pure ..)
theorem right_sent {y : Out G} {m} (e : y.1 = .sent m) : rights g ((afterInner D i a y).via (b.mock i)) σ =
    .pure (some (.sealed ([], [], []), { a with live := ¬ lastIn i a }), σ) := by
  simp only [afterInner, e]; exact rights_pure ..
theorem right_deposit {y : Out G} (e : y.1 = .quiet) {c p} (pl : pool a.memory = some (c, p)) : rights g ((afterInner D i a y).via (b.mock i)) σ =
    .pure (some (.sealed ([], [], []), termed a c (depositShare c.transcript.task i p (update c.own .pad 0))), σ) := by
  rw [after_deposit e pl, Common.via_bind, rights_then _ (right_hash _)]; exact rights_pure ..
include shown
theorem right_due : rights g ((dueTest a sm).via (b.mock i)) σ = .pure (decide (dueIn g K b i a sm), σ) := by
  unfold dueTest dueIn; split_ifs
  · cases sm <;> simp [rights_pure]
  · cases sm with
    | none => simp [rights_pure]
    | some y =>
      show rights g (b.mock i (.due a.th (taggers a.t a.depth) y) >>= pure) σ = _
      rw [bind_pure, Books.mock]; split_ifs with c
      · rw [rights_map _ (rights_sum shown ..)]; simp [c]
      · simp [c, rights_pure]
theorem right_bad (h : list i ≠ base g (.hash (partOf handed tags sm)) ∨ ¬ dueIn g K b i a sm ∨ r.request.1 ≠ []) :
    rights g ((a.reply i D l r handed tags sm list).via (b.mock i)) σ = .pure (some (.nothing, { a with live := false }), σ) := by
  rw [reply_eq, Common.via_bind, rights_then _ (right_hash _)]
  split_ifs with c
  · exact rights_pure ..
  rw [Common.via_bind, rights_then _ (right_due shown), if_pos (by simpa [c] using h)]; exact rights_pure ..
/-- The coins of a shadow. -/
def blank (a : Proc G) (i : Party G) : Sessions.Coins G := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ _ => ditherAt i 0 else 0
theorem right_good (hi : i ∉ G.corrupt) (h₁ : list i = base g (.hash (partOf handed tags sm))) (h₂ : dueIn g K b i a sm) (q : r.request.1 = []) :
    let th := base g (.hash (viewOf a r list))
    let y := Hop.eval (answers (ora g) 0 (fun _ _ => 0) fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, a.th, e) ∈ b.made) ∧ y = echo g K j i a.th e))
      (Sessions.step (V := V) D.level i l (blank a i) a.memory 0 (.inr (.reply r handed tags)))
    let a' := took' a th r y.2
    rights g ((a.reply i D l r handed tags sm list).via (b.mock i)) σ = rights g ((afterInner D i a' y.1).via (b.mock i)) σ := by
  intro th y a'
  have coins : rights g ((a.coins i r.sid).via (b.mock i)) σ = .pure (blank a i, σ) := by
    unfold Proc.coins blank; split_ifs
    · rw [Common.via_bind]
      refine (rights_then (a := 0) (σ' := σ) _ (rights_pure ..)).trans ?_
      rw [Common.via_map, Common.via_each]
      exact rights_map _ (rights_each (v := fun _ => ditherAt i 0) fun _ => rights_pure ..)
    · exact rights_pure ..
  rw [reply_eq, Common.via_bind, rights_then _ (right_hash _), if_neg (not_not.2 h₁), Common.via_bind, rights_then _ (right_due shown), if_neg (by simp [h₂, q]),
    Common.via_bind, rights_then _ (right_hash _), Common.via_bind, rights_then _ coins, Common.via_bind, rights_then _ (rights_inner hi b shown ..)]
end MoulinHelped.Sealed.Core
