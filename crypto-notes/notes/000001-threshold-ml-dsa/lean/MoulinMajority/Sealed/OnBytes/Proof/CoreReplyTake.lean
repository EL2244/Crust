import MoulinMajority.Sealed.OnBytes.Proof.CoreGive
import MoulinMajority.Sealed.OnBytes.Proof.CoreMark
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {i : Party G} {l : Shares G} {a : Proc G} {r : Broadcast G} {handed : Bool → Party G → Vals} {tags : Party G → Mac}
  {sm : Option Mark} {list : Listing G} {own : Bytes} {s : Mid G} {b : Books D} {σ : Under G}

/-! # A reply of the batch on both sides -/
/-- The two hashes of a reply. -/
abbrev partOf (a : Proc G) (i : Party G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sm : Option Mark) (own : Bytes) : Hashed G :=
  .part handed tags ⟨sm, some a.th, i, own⟩
abbrev viewOf (a : Proc G) (r : Broadcast G) (list : Listing G) : Hashed G := .view a.th r { list with of := only (taggers a.t a.depth) list }
abbrev heard (g : Fix G) (x : Hashed G) : (Hashed G ⊕ Party G × Source) × Dig := (.inl x, base g (.hash x.raw))
theorem part_raw : (partOf a i handed tags sm own).raw = .part own := rfl
/-- What follows the inner step y. -/
def ends (a : Proc G) (y : Response G) : Word G × Proc G := match y with
  | .complaint j => (.complaint j, { a with live := false })
  | _ => if ready a.memory then (.nothing, a) else (.nothing, { a with live := false })
def took' (a : Proc G) (th : Dig) (r : Broadcast G) (m : Memory G) : Proc G := { a with th := th, past := r :: a.past, memory := m }
def lastIn (i : Party G) (a : Proc G) : Bool := i ∉ a.t.signers ∧ commits a.memory
def dueTest (a : Proc G) (sm : Option Mark) : Steps G Bool :=
  if a.depth = 1 then pure sm.isNone else sm.elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y)
def afterInner (D : Form G V) (i : Party G) (a : Proc G) (y : Out G) : Steps G (Option (Word G × Proc G)) := match y.1 with
  | .sent m => want (.seeds a.source a.first) >>= fun u => want (.close .view a.th (taggers a.t a.depth) (lastIn i a) (a.bytes i D m u y.2)) >>= fun z =>
      pure (some (.sealed z, { a with live := ¬ lastIn i a }))
  | y => pure (some (ends a y))
theorem reply_eq : a.reply i D l r handed tags sm list own = want (.hash (partOf a i handed tags sm own)) >>= fun h =>
    if list i ≠ h then pure (some (.nothing, { a with live := false })) else dueTest a sm >>= fun ok =>
    if ¬ ok ∨ r.request.1 ≠ [] then pure (some (.nothing, { a with live := false })) else want (.hash (viewOf a r list)) >>= fun th =>
    a.coins i r.sid >>= fun c => a.inner i D l c a.th th 0 (.inr (.reply r handed tags)) >>= fun y => afterInner D i (took' a th r y.2) y.1 := by
  have e (th : Dig) (y : Out G × Memory G) : afterInner D i (took' a th r y.2) y.1 = (match y.1.1 with
      | .sent b => do
        let last := i ∉ (took' a th r y.2).t.signers ∧ commits (took' a th r y.2).memory
        let z ← want (.close .view th (taggers (took' a th r y.2).t (took' a th r y.2).depth) last ((took' a th r y.2).bytes i D b
          (← want (.seeds (took' a th r y.2).source (took' a th r y.2).first)) y.1.2))
        pure (some (.sealed z, { took' a th r y.2 with live := ¬ last }))
      | .complaint j => (took' a th r y.2).drop (.complaint j)
      | _ => if ready (took' a th r y.2).memory then pure (some (.nothing, took' a th r y.2)) else (took' a th r y.2).drop .nothing) := by
    unfold afterInner ends lastIn
    rcases y.1.1 with _ | m | j | _
    · dsimp only; split_ifs <;> rfl
    · simp only [decide_eq_true_eq]; rfl
    · rfl
    · dsimp only; split_ifs <;> rfl
  simp only [e]
  unfold Proc.reply dueTest
  refine congrArg _ (funext fun h => ?_)
  dsimp only
  split_ifs <;> rfl
theorem runs_then {p : Steps G α} {x s'} (f : α → Steps G β) (h : lefts g i p s = (x, s')) : lefts g i (p >>= f) s = lefts g i (f x) s' := by
  rw [lefts, runs_bind, show runs g true true i p s = _ from h]
theorem lefts_hash (x) : lefts g i (want (.hash x)) s = (base g (.hash x.raw), { s with seen := heard g x :: s.seen }) := runs_want ..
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
theorem left_bad (h : list i ≠ base g (.hash (.part own)) ∨ ¬ dueOut g s i a sm ∨ r.request.1 ≠ []) :
    lefts g i (a.reply i D l r handed tags sm list own) s =
      (some (.nothing, { a with live := false }), { s with seen := [heard g (partOf a i handed tags sm own)] ++ s.seen }) := by
  rw [reply_eq, runs_then _ (lefts_hash _), part_raw]
  split_ifs with c
  · rfl
  rw [runs_then _ left_due, if_pos (by simpa [c, dueOut, Mid.Whole, Mid.Gave] using h)]; rfl
theorem left_coins (a : Proc G) (salt) : lefts g i (a.coins i salt) s =
    ((if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers g (a.sown i) salt else 0 : Sessions.Coins G), s) := by
  unfold Proc.coins; split_ifs
  · refine (runs_then (x := seeds g (a.sown i)) (s' := s) _ (runs_want ..)).trans ((runs_map ..).trans ?_)
    rw [runs_each (v := dithers g (a.sown i) salt) fun c => (runs_map ..).trans (by rw [(runs_want ..).trans (does_pub ..)]; rfl)]
  · rfl
theorem left_good (h₁ : list i = base g (.hash (.part own))) (h₂ : dueOut g s i a sm) (q : r.request.1 = []) :
    let th := base g (.hash (viewOf a r list).raw)
    let y := Hop.eval (answers (ora g) (streams g s.keys i a.rid) (fun _ _ => 0)
      (passing D g s.keys s.made i a.th (faceOf a.memory 0)))
      (Sessions.step (V := V) D.level i l (if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers g (a.sown i) r.sid else 0) a.memory 0 (.inr (.reply r handed tags)))
    lefts g i (a.reply i D l r handed tags sm list own) s = lefts g i (afterInner D i (took' a th r y.2) (retag D g s.keys i th 0 y).1)
      { s with seen := [heard g (viewOf a r list), heard g (partOf a i handed tags sm own)] ++ s.seen, made := madeBy D i th 0 y ++ s.made } := by
  intro th y
  rw [reply_eq, runs_then _ (lefts_hash _), part_raw, if_neg (not_not.2 h₁), runs_then _ left_due, if_neg (by simpa [q, dueOut, Mid.Whole, Mid.Gave] using h₂),
    runs_then _ (lefts_hash _), runs_then _ (left_coins ..), runs_then _ (lefts_inner a ..)]
  rfl
theorem left_sent {y : Out G} {m} (e : y.1 = .sent m) : lefts g i (afterInner D i a y) s =
    let z := does g true true i (.close .view a.th (taggers a.t a.depth) (lastIn i a) (a.bytes i D m (seeds g (a.sown i)) y.2)) s
    (some (.sealed z.1, { a with live := ¬ lastIn i a }), z.2) := by
  simp only [afterInner, e]
  exact (runs_then (x := seeds g (a.sown i)) (s' := s) _ (runs_want ..)).trans (runs_then _ (runs_want ..))
theorem left_ends {y : Out G} (e : ∀ m, y.1 ≠ .sent m) : lefts g i (afterInner D i a y) s = (some (ends a y.1), s) := by
  unfold afterInner; split
  · exact (e _ ‹_›).elim
  · rfl
variable (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j))
/-- The test of the sum in the books. -/
def dueIn (g : Fix G) (K : Keys G) (b : Books D) (i : Party G) (a : Proc G) (sm : Option Mark) : Prop :=
  if a.depth = 1 then sm = none else b.Whole .view a.th ((taggers a.t a.depth).erase i) ∧ sm = some (sum g K .view a.th (taggers a.t a.depth) i)
theorem right_hash (x) : rights g ((want (.hash x)).via (b.mock i)) σ = .pure (base g (.hash x.raw), σ) := (rights_then _ (rights_cell ..)).trans (rights_pure ..)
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
theorem right_bad (h : list i ≠ base g (.hash (.part own)) ∨ ¬ dueIn g K b i a sm ∨ r.request.1 ≠ []) :
    rights g ((a.reply i D l r handed tags sm list own).via (b.mock i)) σ = .pure (some (.nothing, { a with live := false }), σ) := by
  rw [reply_eq, Common.via_bind, rights_then _ (right_hash _), part_raw]
  split_ifs with c
  · exact rights_pure ..
  rw [Common.via_bind, rights_then _ (right_due shown), if_pos (by simpa [c] using h)]; exact rights_pure ..
/-- The coins of a shadow. -/
def blank (a : Proc G) (i : Party G) : Sessions.Coins G := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ _ => ditherAt i 0 else 0
theorem right_good (hi : i ∉ G.corrupt) (h₁ : list i = base g (.hash (.part own))) (h₂ : dueIn g K b i a sm) (q : r.request.1 = []) :
    let th := base g (.hash (viewOf a r list).raw)
    let y := Hop.eval (answers (ora g) 0 (fun _ _ => 0) (passing D g K b.made i a.th (faceOf a.memory 0)))
      (Sessions.step (V := V) D.level i l (blank a i) a.memory 0 (.inr (.reply r handed tags)))
    let a' := took' a th r y.2
    rights g ((a.reply i D l r handed tags sm list own).via (b.mock i)) σ = .pure (some (match y.1.1 with
      | .sent _ => (.sealed ([], [], []), { a' with live := ¬ lastIn i a' })
      | y => ends a' y), σ) := by
  intro th y a'
  have coins : rights g ((a.coins i r.sid).via (b.mock i)) σ = .pure (blank a i, σ) := by
    unfold Proc.coins blank; split_ifs
    · rw [Common.via_bind]
      refine (rights_then (a := 0) (σ' := σ) _ (rights_pure ..)).trans ?_
      rw [Common.via_map, Common.via_each]
      exact rights_map _ (rights_each (v := fun _ => ditherAt i 0) fun _ => rights_pure ..)
    · exact rights_pure ..
  rw [reply_eq, Common.via_bind, rights_then _ (right_hash _), part_raw, if_neg (not_not.2 h₁), Common.via_bind, rights_then _ (right_due shown), if_neg (by simp [h₂, q]),
    Common.via_bind, rights_then _ (right_hash _), Common.via_bind, rights_then _ coins, Common.via_bind, rights_then _ (rights_inner hi b shown ..)]
  show rights g ((afterInner D i a' (y.1.1, 0)).via (b.mock i)) σ = _
  unfold afterInner
  rcases y.1.1 with _ | m | j | _ <;> exact rights_pure ..
end MoulinMajority.Sealed.OnBytes.Core
