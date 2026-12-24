import Refine.MoulinMajorityFull.Proof.JoinPlanSpec
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySendCase
import Refine.MoulinMajorityFull.Proof.JoinTakeOrder
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Wired
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} {X : Tables}

variable (X) in
def Gives (p : Prg α) : Prop := ∃ a, ∀ L, EndsP X p L (.ok a) L
theorem gives_pure (a : α) : Gives X (pure a : Prg α) := ⟨a, endsP_pure a⟩
theorem gives_map {p : Prg α} (g : α → β) (h : Gives X p) : Gives X (g <$> p) := let ⟨a, e⟩ := h; ⟨g a, fun L => endsP_map (e L) g⟩
theorem gives_bind {p : Prg α} {g : α → Prg β} (h : Gives X p) (hg : ∀ a, Gives X (g a)) : Gives X (p >>= g) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := hg a; ⟨b, fun L => endsP_bind_ok (e L) (e' L)⟩
theorem gives_mapM {l : List α} {g : α → Prg β} (hg : ∀ a, Gives X (g a)) : Gives X (l.mapM g) :=
  ⟨_, fun L => endsP_mapM_quiet g (fun a => (hg a).choose) l L fun a _ => (hg a).choose_spec⟩
theorem gives_fn (f : Fun) : Gives X (query (.fn f)) := ⟨_, fun L => endsP_query (ends_fn f L)⟩
theorem gives_entry (H : Here G) (b : Message G) (f : MoulinMajority.Field G) : Gives X (H.entry b f) := by
  cases f <;> try exact gives_pure _
  simp only [Here.entry]
  split
  exacts [gives_map _ (gives_mapM fun _ => gives_map _ (gives_fn _)), gives_map _ (gives_mapM fun _ => gives_map _ (gives_fn _)),
    gives_pure _]
theorem gives_message (H : Here G) (b : Message G) : Gives X (H.message b) := by
  refine gives_map _ (gives_mapM fun f => gives_bind (gives_entry H b f) fun x => ?_)
  dsimp only
  split
  iterate 2
    · split
      exacts [gives_pure _, gives_map _ (gives_mapM fun _ => gives_map _ (gives_fn _))]
  exact gives_pure _

def NotFail (e : Next (Except Halt α)) : Prop := ∀ l', e ≠ .done (.error .fail) l'
theorem late_send_ok (K : Kem) (keep sv) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G γ) {rest : Last γ → Run G β}
    {fin out} (hL : EndsL out fin rest) (H : Here G) (L : Line) (hp : L.past = []) :
    NotFail (next X (Run.prog (late K keep sv (.send s k) >>= rest) H) L) := by
  obtain ⟨m, e⟩ := gives_message (X := X) (H.staged s.step) (s.body keep)
  rw [late_send_next X K keep sv s k rest H L hp m (e L).1]
  split
  · obtain ⟨v, H', hrun, -⟩ := hL.2 (.last m) _
    rw [Run.prog, hrun]; nofun
  · nofun
theorem entered_send (H : Here G) (κ : PrepResult G) : ∃ s k, entered H κ = .send s k := by
  unfold entered; split <;> exact ⟨_, _, rfl⟩

theorem tests_ends {l : Link G} {H : Here G} (hS : Same l H.l) (hbare : H.bare = false) (c p : Bytes) (L : Line) :
    EndsR X (lTests c p fun H x bad => pure (H, x, bad)) H L (.error .fail) L ∨
    ∃ x, l.cut c p = some x ∧ EndsR X (lTests c p fun H x bad => pure (H, x, bad)) H L (.ok ((H, x, badOf X l H x), H)) L := by
  have get {e} (h : EndsR X ((fun H : Here G => (do
      let l := H.l
      let some x := cutAt H.bare l c p | lift (halt .fail)
      if let some y := x.listed l.party then lift (need (y.2 = (← lift (H.entry l.last y.1))))
      let bad ← lift (if H.bare then pure ∅ else H.spoiled x)
      pure (H, x, bad) : Run G _)) H) H L e L) : EndsR X (lTests c p fun H x bad => pure (H, x, bad)) H L e L :=
    endsR_bind_ok (endsR_get H L) h
  have sp (x) : EndsR X (lift (if H.bare then pure ∅ else H.spoiled x) >>= fun bad => pure (H, x, bad) : Run G _) H L
      (.ok ((H, x, badOf X l H x), H)) L :=
    endsR_bind_ok (endsR_lift (by rw [hbare]; exact spoiled_ends X l H x hS L)) (endsR_pure ..)
  have ec : cutAt H.bare H.l c p = l.cut c p := by rw [hbare, cutAt_false, cut_eq hS]
  rcases hx : l.cut c p with _ | x
  · exact .inl (get (by simp only [ec, hx]; exact endsR_lift_err (endsP_halt ..)))
  rcases hy : x.listed H.l.party with _ | y
  · exact .inr ⟨x, rfl, get (by simp only [ec, hx, hy]; exact sp x)⟩
  obtain ⟨e, he⟩ := gives_entry (X := X) H H.l.last y.1
  have nd := endsP_need (X := X) (y.2 = e) .fail L
  by_cases hye : y.2 = e
  · rw [if_pos hye] at nd
    exact .inr ⟨x, rfl, get (by simp only [ec, hx, hy]; exact endsR_bind_ok (endsR_lift (he L)) (endsR_bind_ok (endsR_lift nd) (sp x)))⟩
  · rw [if_neg hye] at nd
    exact .inl (get (by simp only [ec, hx, hy]; exact endsR_bind_ok (endsR_lift (he L)) (endsR_bind_err (endsR_lift_err nd))))
theorem take_tests (K : Kem) (c p : Bytes) (g : Broadcast G × (Party G → Vals) → Run G β) : Here.take K c p >>= g =
    (lTests c p fun H x bad => pure (H, x, bad)) >>= fun z => headRest c z.1 z.2.1 z.2.2 >>= fun y => Here.takeTail K y >>= g := by
  rw [take_eq, LawfulMonad.bind_assoc, lTests_bind, lTests_bind]
  simp only [pure_bind]
theorem viewed_of {K : Kem} {c p : Bytes} {g : Broadcast G × (Party G → Vals) → Run G β} {H : Here G} {x bad L}
    (h : EndsR X (lTests c p fun H x bad => pure (H, x, bad)) H L (.ok ((H, x, bad), H)) L) :
    Viewed X (Run.prog (Here.take K c p >>= g) H) L := by
  have hrid : EndsP X (if H.l.n = 0 then hashAt "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes) else pure H.l.sid)
      L (.ok (sidOf X H.l x)) L := by
    unfold sidOf; split_ifs
    · exact endsP_map (endsP_query (ends_fn _ _)) _
    · exact endsP_pure _ _
  refine ⟨[if H.l.n = 0 then sidOf X H.l x else H.l.digest, c], ?_⟩
  rw [take_tests, pointsAsked_run_bind, h.1]
  refine List.mem_append_right _ ?_
  dsimp only
  rw [pointsAsked_run_bind]
  refine List.mem_append_left _ ?_
  unfold headRest
  rw [pointsAsked_run_bind, (endsR_lift (H := H) hrid).1]
  refine List.mem_append_right _ ?_
  dsimp only
  rw [pointsAsked_run_bind]
  exact List.mem_append_left _ (List.mem_cons_self ..)

theorem cut_cs_eq {l : Link G} {c p q x y} (hx : l.cut c p = some x) (hy : l.cut c q = some y) : y = ⟨x.cs, y.ps⟩ := by
  unfold Link.cut at hx hy
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx hy
  obtain ⟨a, e, -, -, rfl⟩ := hx
  obtain ⟨b, e', -, -, rfl⟩ := hy
  obtain rfl := Option.some.inj (e.symm.trans e')
  rfl
theorem received_echo {l l' : Link G} {c p x w A B} (hx : l.cut c p = some x) (hf : l.fields = [.echo w A B]) :
    l'.received x false = if l'.task.slots ≠ 0 then 0 else fun j => if j = l'.party then l'.last.entry j else 0 := by
  funext j
  unfold Link.received
  by_cases hk : l'.task.slots = 0
  · simp only [hk, ne_eq, not_true_eq_false, ↓reduceIte]
    split
    · rfl
    rw [List.find?_eq_none.2]
    · rfl
    intro z hz
    have := (cut_ps_src hx z hz).1
    rw [hf, List.mem_singleton] at this
    simp [this]
  · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte, Pi.zero_apply]
    rw [List.findSome?_eq_none_iff.2]
    · rfl
    intro z hz
    have := (cut_ps_src hx z hz).1
    rw [hf, List.mem_singleton] at this
    obtain ⟨⟨f, i⟩, y⟩ := z
    simp only at this
    subst this
    rfl
theorem echo_fails {K : Kem} {c p q : Bytes} {g : Broadcast G × (Party G → Vals) → Run G β} {l : Link G} {H : Here G} {x L l'}
    (hS : Same l H.l) (hbare : H.bare = false) (hk0 : H.l.task.slots = 0) (h2 : 2 ≤ H.l.n) (h22 : H.l.n ≠ 22) {w A B}
    (hf : H.l.fields = [.echo w A B])
    (hx : l.cut c p = some x) (h : EndsR X (lTests c p fun H x bad => pure (H, x, bad)) H L (.ok ((H, x, badOf X l H x), H)) L)
    (tags : headT2 X c H x ∨ ((H.echo.erase H.l.party).filter (· ∈ badOf X l H x)).min = ⊤)
    (fails : next X (Run.prog (Here.take K c p >>= g) H) L = .done (.error .fail) l') (v l'') :
    next X (Run.prog (Here.take K c q >>= g) H) L ≠ .done (.ok v) l'' := by
  intro e
  rw [take_tests] at e fails
  rw [next_run_bind_ok X h] at fails
  rcases tests_ends (X := X) hS hbare c q L with h' | ⟨y, hy, h'⟩
  · rw [next_run_bind_err X h'] at e; cases e
  rw [next_run_bind_ok X h'] at e
  dsimp only at e fails
  have hf' := hS.fields.trans hf
  have ec : commonL X H y c = commonL X H x c := by rw [cut_cs_eq hx hy]; rfl
  have ek : headLink X c H y = headLink X c H x := by rw [cut_cs_eq hx hy]; rfl
  have el : headList X c H y = headList X c H x := by
    unfold headList; rw [ec, ek, received_echo hx hf', received_echo hy hf']
  have et : headT2 X c H y ↔ headT2 X c H x := by
    show H.lists ∧ headList X c H y _ ≠ _ ↔ H.lists ∧ headList X c H x _ ≠ _
    rw [el]
  by_cases t2 : headT2 X c H y
  · rw [head_err X c H y _ L L .fail _ (headOut_t2 X c H y _ L t2)] at e; cases e
  rcases hm : ((H.echo.erase H.l.party).filter (· ∈ badOf X l H y)).min with _ | j
  swap
  · have := headOut_t4 X c H y _ L j t2 hm
    split at this <;> rw [head_err X c H y _ L _ _ _ this] at e <;> cases e
  rw [head_ok X c H y _ L L _ _ _ (headOut_ok X c H y _ L t2 hm),
    next_run_bind_ok X (tail_late X K _ _ L (hk := by exact hk0) h2 fun a => h22 a.1)] at e
  rw [head_ok X c H x _ L L _ _ _ (headOut_ok X c H x _ L (mt et.2 t2) (tags.resolve_left (mt et.2 t2))),
    next_run_bind_ok X (tail_late X K _ _ L (hk := by exact hk0) h2 fun a => h22 a.1)] at fails
  dsimp only at e fails
  rw [ec, ek, el, fails] at e
  cases e
end Refine.MoulinMajorityFull.Wired
