import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreFirstC
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (sendP begun)
variable {w w' : Both W} {m : ℕ} {g : Fix G} {K : Keys G} {i j : Party G} {t : Task G} {t₀ : Task G × List Bytes} {o : Origin G} {b : Books W} {σ : Under G} {κ : Ring G} {n₀ : Party G → Dig}

/-! ## The shadows -/
theorem mock_wish (x : Wish G) : rights g ((wish x).via (b.mock i t₀ n₀)) σ = rights g (b.mock i t₀ n₀ x) σ :=
  congrArg (rights g · σ) (show b.mock i t₀ n₀ x >>= pure = _ from bind_pure _)
theorem mock_hash (x : Hashed G) : rights g ((old κ (want (.hash x))).via (b.mock i t₀ n₀)) σ = .pure (base g (.hash x.raw), σ) := (mock_wish ..).trans (rights_cell ..)
theorem mock_context (t pt) : rights g ((contextOf t pt).via (b.mock i t₀ n₀)) σ = .pure (context g t pt, σ) := by
  cases t
  exacts [rights_pure .., rights_pure .., by
    refine (congrArg (rights g · σ) (Hop.via_map ..)).trans (rights_map _ ((mock_wish ..).trans (rights_extra ..)))]
theorem rights_ask (x : Spot G) (σ : Under G) : rights g (aid (.ask x)) σ = .pure (base g x, σ) := PMF.pure_map ..
theorem mock_mapM {f : α → Acts G β} {v : α → β} (l : List α) (h : ∀ a, rights g ((f a).via (b.mock i t₀ n₀)) σ = .pure (v a, σ)) :
    rights g ((l.mapM f).via (b.mock i t₀ n₀)) σ = .pure (l.map v, σ) := by
  induction l with
  | nil => exact rights_pure ..
  | cons a l ih => rw [List.mapM_cons, Common.via_bind, rights_then _ (h a), Common.via_bind, rights_then _ ih]; exact rights_pure ..
theorem rights_deal {r : (x : Need G) → Deeds G x.Ans} {y : Streams G}
    (h : ∀ j, rights g (r (.stream t j true)) σ = .pure ((y j).1, σ) ∧ rights g (r (.stream t j false)) σ = .pure ((y j).2, σ)) :
    rights g ((dealt i t).via r) σ = .pure (opened y t i, σ) := by
  unfold dealt
  rw [Common.via_bind, Common.via_each, rights_then _ (rights_each (v := y) fun j => ?_), Common.via_bind]
  · exact (congrArg (fun p => rights g (p >>= _) σ) (send_plain r y t)).trans (rights_pure ..)
  · rw [Common.via_bind, via_call, rights_then _ (h j).1, Common.via_bind, via_call, rights_then _ (h j).2]; exact rights_pure ..
theorem right_begin {u n pt l nonces rid th} {list : Listing G} (ad : Admits i l t) (ok : list i = base g (.hash (.part [])) ∧ nonces i = n)
    (e₁ : rid = base g (.hash (.rid pt (rowOf t.parties pt nonces).row))) (e₂ : th = base g (.hash (.view rid list.common list.row))) :
    rights g ((old κ (Proc.begin { t := t, source := u, nonce := n, parts := pt } i (formOf W) l nonces list)).via (b.mock i t₀ n₀)) σ =
      .pure (some (.deal (bodyOf (opened 0 t i).1.1) ((places t i).map fun _ => 0) ((partners t i).map fun _ => 0),
        { t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (opened 0 t i).2 }), σ) := by
  have d := rights_deal (g := g) (i := i) (t := t) (σ := σ) (r := fun x => (needs i (formOf W) rid th (faceOf {} 0) x).via fun x => (wish (.old κ x)).via (b.mock i t₀ n₀)) (y := 0)
    fun j => ⟨rights_pure .., rights_pure ..⟩
  have m₁ := mock_mapM (g := g) (i := i) (b := b) (t₀ := t₀) (n₀ := n₀) (σ := σ) (f := fun c => old κ (want (.pub (.bindSeed ((0 : Fin 64 → Dig) c) n i c))))
    (v := fun _ => 0) (places t i) fun _ => rights_pure ..
  have m₂ := mock_mapM (g := g) (i := i) (b := b) (t₀ := t₀) (n₀ := n₀) (σ := σ)
    (f := fun j => old κ (want (.runKey j rid)) >>= fun k => old κ (want (.pub (.bindKey k rid (pairOf i j))))) (v := fun _ => 0) (partners t i) fun _ => rights_pure ..
  unfold Proc.begin
  have d' : rights g ((old κ (Proc.inner { t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th } i (formOf W) l 0 th th 0
      (.inl (.other (.task t))))).via (b.mock i t₀ n₀)) σ = .pure ((((opened 0 t i).1.1, 0), (opened 0 t i).2), σ) := by
    rw [Proc.inner, old_bind, Common.via_bind, begin_deal ad, old, Common.via_via, Common.via_via]
    refine (rights_then _ d).trans ?_
    rw [opened_sent]; dsimp only; rw [if_neg (by rw [opened_echo]; exact notMem_empty _), ← opened_sent]; exact rights_pure ..
  rw [old_bind, Common.via_bind, rights_then _ (mock_hash _), if_neg (by simp [ok.1, ok.2, Hashed.raw]), old_bind, Common.via_bind, rights_then _ (mock_hash _)]
  erw [← e₁]; rw [old_bind, Common.via_bind, rights_then _ (mock_hash _)]
  erw [← e₂]; rw [old_bind, Common.via_bind]
  refine (rights_then _ d').trans ?_
  rw [old_bind, Common.via_bind]
  refine (rights_then (a := 0) _ (rights_pure ..)).trans ?_
  rw [old_bind, old_mapM, Common.via_bind]
  refine (rights_then _ m₁).trans ?_
  rw [old_bind, old_mapM, Common.via_bind]
  simp only [old_bind]
  refine (rights_then _ m₂).trans ?_
  rw [opened_sent]; exact rights_pure ..
variable (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → (b.shown.lookup (pairOf i j)).getD 0 = K.1 (pairOf i j))
include shown
theorem rights_key (hj : j ∈ G.corrupt) (h) : rights g (b.key i j h) σ = .pure (keyAt g K i j h, σ) := by
  cases h with
  | none => rw [keyAt, ← shown i j (.inr hj)]; exact rights_pure ..
  | some h => exact (rights_then _ (rights_extra ..)).trans ((rights_then _ (rights_extra ..)).trans (rights_pure ..))
theorem rights_runKey (hj : j ∈ G.corrupt) (rid) : rights g (b.runKey i κ j rid) σ = .pure (base g (.keyed (keyAt g K i j (κ j)) (.run rid (rising (κ j) κ.new (pairOf i j)))), σ) := by
  rw [Books.runKey, if_pos hj]; exact (rights_then _ (rights_key shown hj _)).trans (rights_cell ..)
theorem right_greet {κ₀ share sent ab nonces cts own} {list : Listing G} (ok : list o.x.i = base g (.hash (.part own)) ∧ nonces o.x.i = o.x.nonce)
    (e₁ : o.x.rid = base g (.hash (.rid o.parts (rowBy o.t o.parts nonces).row))) (e₂ : o.x.th = base g (.hash (.view o.x.rid list.common list.row)))
    (e₃ : o.ring = ringAfter W ab o.x.i o.t (context g o.t o.parts) κ₀ sent cts) (tr : ∀ j ∉ G.corrupt, rights g (b.truth o.x.i j o.deal nonces (o.ring j)) σ = .pure (o.sure j, σ)) :
    rights g ((Seat.greet o.x.i W ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, parts := o.parts }, κ₀, share, sent, ab⟩ nonces cts list own).via (b.mock o.x.i o.deal nonces)) σ =
      .pure (some (.deal (bodyOf (opened (shift g K o) o.t o.x.i).1.1) [] [], ⟨{
        t := o.t, source := o.x.s, nonce := o.x.nonce, parts := o.parts, rid := o.x.rid, first := o.x.th, th := o.x.th, memory := (opened (shift g K o) o.t o.x.i).2 },
        o.ring, share, sent, ab⟩, none), σ) := by
  let c : Seat G := ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, parts := o.parts, rid := o.x.rid, first := o.x.th, th := o.x.th }, o.ring, share, sent, ab⟩
  have one (j out) : rights g (b.mock o.x.i o.deal nonces (.flow j (o.ring j) o.x.rid out o.ring.new)) σ = .pure (if out then (shift g K o j).1 else (shift g K o j).2, σ) := by
    simp only [Books.mock, shift]
    by_cases hj : j ∈ G.corrupt
    · rw [if_pos hj, if_pos hj, rights_then _ (rights_runKey shown hj _), rights_then _ (rights_ask ..), rights_then _ (rights_key shown hj _),
        rights_then _ (rights_extra ..)]
      cases out <;> exact rights_pure ..
    · rw [if_neg hj, if_neg hj, rights_then _ (tr j hj)]
      cases o.sure j <;> cases out <;> first | exact rights_extra .. | exact rights_pure ..
  have d := rights_deal (g := g) (i := o.x.i) (t := o.t) (σ := σ) (r := fun x => (c.needs o.x.i W o.x.th x).via (b.mock o.x.i o.deal nonces)) (y := shift g K o)
    fun j => ⟨(mock_wish ..).trans (one j true), (mock_wish ..).trans (one j false)⟩
  unfold Seat.greet
  rw [Common.via_bind, rights_then _ ((mock_wish ..).trans (rights_cell ..)), if_neg (by simp [ok.1, ok.2]), Common.via_bind, rights_then _ (mock_hash _)]
  erw [← e₁]; rw [Common.via_bind, rights_then _ (mock_hash _)]
  erw [← e₂]
  rw [Common.via_bind, rights_then _ (mock_context ..), Common.via_bind, Common.via_via]
  refine (rights_then _ (show rights g ((dealt o.x.i o.t).via fun x => (Seat.needs o.x.i W { c with ring := ringAfter W ab o.x.i o.t (context g o.t o.parts) κ₀ sent cts } o.x.th x).via
    (b.mock o.x.i o.deal nonces)) σ = .pure (opened (shift g K o) o.t o.x.i, σ) by rw [← e₃]; exact d)).trans ?_
  rw [opened_sent]; refine (rights_pure ..).trans ?_; conv_rhs => rw [e₃]
  rfl
omit shown

/-! ## The state after round 2 -/
theorem opened_form (y : Streams G) (t : Task G) (i : Party G) : ∃ s k, (opened y t i).2 = { batch := some ⟨i, ⟨t, [{}]⟩, ⟨y, 0, 0⟩, [(s, s.body ⟨y, 0, 0⟩)], some k, none⟩ } ∧
    s.echo = ∅ ∧ s.step = .other ∧ ∀ y', (opened y' t i).2 = { batch := some ⟨i, ⟨t, [{}]⟩, ⟨y', 0, 0⟩, [(s, s.body ⟨y', 0, 0⟩)], some k, none⟩ } := by
  obtain ⟨b, k, e⟩ := second_deal t i
  exact ⟨{ body := b }, k, by simp only [opened, e]; rfl, rfl, rfl, fun _ => by simp only [opened, e]; rfl⟩
theorem opened_shade (y y' : Streams G) : Shade (opened y t i).2 (opened y' t i).2 := by
  obtain ⟨s, k, e, -, -, e'⟩ := opened_form y t i
  rw [e, e' y']; exact ⟨.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
theorem opened_facts (y : Streams G) : echoOf (opened y t i).2 = ∅ ∧ ¬ commits (opened y t i).2 ∧ (opened y t i).2.batch.isSome ∧
    ∀ c ∈ (opened y t i).2.batch, c.own.streams = y := by
  obtain ⟨s, k, e, a, b, -⟩ := opened_form y t i
  rw [e]; exact ⟨a, by simp [commits, b], rfl, fun c u => by cases u; rfl⟩
theorem batch_iff : isBatch t ↔ (t matches .batch ..) = true := by cases t <;> rfl
theorem admitted {share} (ok : t.Ok) (mem : i ∈ everyone t) (bt : isBatch t) : Admits i ((keyIn t).toList.map (i, ·, share)) t := by
  cases t with
  | batch S key K =>
    have mi : i ∈ (Task.batch S key K : Task G).parties := by simpa [everyone, Task.receivers] using mem
    exact ⟨ok, rfl, mi, by simp [Sessions.share, State.share, keyIn, mi]⟩
  | _ => cases bt
theorem run_nil (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) : runAt W g K o [] = opened (streams g K o) o.t o.x.i := by
  unfold runAt streams
  split_ifs with c
  · show Hop.eval _ (Sessions.step (V := Unit) _ o.x.i (mine o.recs o.x.i) 0 {} 0 _) = _
    rw [show mine o.recs o.x.i = o.recs by simp [mine, Origin.recs, List.map_map, comp_def], begin_deal (l := o.recs) (admitted ok mem (batch_iff.2 c))]
    exact dealt_eval _
  · simp only [keyRun, dealt_eval]
theorem dealt_nil (kb : ¬ isBatch o.t) : dealtAt W g K o = bodyOf (opened (early g o.x.i o.x.rid) o.t o.x.i).1.1 := by
  refine (if_neg fun c => kb (batch_iff.2 c)).trans ?_; simp only [keyRun, dealt_eval]
theorem deal_add (kb : ¬ isBatch t) (x y : Streams G) :
    bodyOf (opened (x + y) t i).1.1 = { deal := (bodyOf (opened x t i).1.1).deal + (bodyOf (opened y t i).1.1).deal } := by
  obtain ⟨k, e⟩ := party_deal (i := i) kb
  replace e : OnBytes.Core.second t i = _ := e
  simp only [opened, e]
  show ({ deal := fun b => t.plan.entry t i ⟨x + y, 0, 0⟩ b } : Message G) = { deal := fun b => t.plan.entry t i ⟨x, 0, 0⟩ b + t.plan.entry t i ⟨y, 0, 0⟩ b }
  simp only [entry_add t.plan x y 0 0 0 0 0 0]
theorem deal_new (kb : ¬ isBatch t) (new : i ∉ t.parties) (x : Streams G) : (bodyOf (opened x t i).1.1).deal = 0 := by
  obtain ⟨k, e⟩ := party_deal (i := i) kb
  replace e : OnBytes.Core.second t i = _ := e
  simp only [opened, e]
  refine funext fun b => entry_new _ (fun c => new ?_) _ b
  cases t with
  | batch => exact (kb rfl).elim
  | keygen => exact (Finset.mem_sort _).1 (List.mem_of_mem_take c)
  | reshare => exact (Finset.mem_sort _).1 c
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.First
