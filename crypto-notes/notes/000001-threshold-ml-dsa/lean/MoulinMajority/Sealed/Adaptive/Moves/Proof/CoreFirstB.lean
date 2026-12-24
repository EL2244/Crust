import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFirstA
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (sendP begun)
variable {g : Fix G} {i : Party G} {K : Lens G} {κ : Ring G} {rid th : Dig} {b : Books W} {σ : Under G}

abbrev heard (g : Fix G) (x : Hashed G) : (Hashed G ⊕ (Party G × Source) ⊕ Handed G) × Dig := (.inl x, base g (.hash x.raw))
theorem lefts_hash (x s) : lefts W g i (old κ (want (.hash x))) s = (base g (.hash x.raw), { s with seen := heard g x :: s.seen }) := runs_wish ..
theorem lefts_context (t pt s) : lefts W g i (contextOf t pt) s = (context g t pt, s) := by cases t <;> rfl
theorem opened_sent (σ : Streams G) (t : Task G) : (opened σ t i).1.1 = .sent (bodyOf (opened σ t i).1.1) := by
  obtain ⟨b, k, e⟩ := second_deal t i
  simp only [opened, e]; rfl
theorem opened_echo (σ : Streams G) (t : Task G) : (faceOf (opened σ t i).2 0).echo = ∅ := by
  obtain ⟨b, k, e⟩ := second_deal t i
  simp only [opened, e]; rfl
/-- The nonces and the list of a first reply among the parties s, as the hashes read them. -/
abbrev rowOf (s : Finset (Party G)) (pt : List Bytes) (nonces : Party G → Dig) : Nonces G := ⟨only s nonces, pt, (s.sort (· ≤ ·)).map nonces⟩
abbrev rowBy (t : Task G) (pt : List Bytes) (nonces : Party G → Dig) : Nonces G := ⟨only (everyone t) nonces, pt, (placed t (everyone t)).map nonces⟩
abbrev listAmong (s : Finset (Party G)) (list : Listing G) : Listing G := { list with of := only s list }
theorem via_call {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via r = r x :=
  (show r x >>= pure = _ from bind_pure _)
/-- The streams and the deal, over any answers that give the streams y and y'. -/
theorem goes_deal {I} {r : (x : Need G) → Acts G x.Ans} {t : Task G} {y y' : Streams G} {D : Party G → Mid G → Prop}
    (h : ∀ j, Goes g K b σ i I (r (.stream t j true)) (r (.stream t j true)) (y j).1 (y' j).1 (D j) ∧
      Goes g K b σ i I (r (.stream t j false)) (r (.stream t j false)) (y j).2 (y' j).2 fun _ => True)
    (up : ∀ j s s', D j s → Onward s s' → D j s') : Goes g K b σ i I ((dealt i t).via r) ((dealt i t).via r) (opened y t i) (opened y' t i) fun s => ∀ j, D j s := by
  unfold dealt
  rw [Common.via_bind, Common.via_each]
  refine (Goes.bind (Goes.every (v := y) (v' := y') (D := D) (fun j => ?_) up) (Goes.same (fun s _ => ?_) fun c => ?_) fun s s' d u j => up j s s' (d j) u).imp fun _ u => u.1
  · rw [Common.via_bind]
    refine (Goes.bind (c := y j) (c' := y' j) (D' := fun _ => True) (p := (call (Need.stream t j true)).via r) (a := (y j).1) (a' := (y' j).1) (D := D j)
      (by rw [via_call]; exact (h j).1) ?_ (up j)).imp fun _ u => u.1
    rw [Common.via_bind, Common.via_bind]
    exact (Goes.bind (p := (call (Need.stream t j false)).via r) (a := (y j).2) (a' := (y' j).2) (D := fun _ => True) (f := fun v => pure ((y j).1, v))
      (f' := fun v => pure ((y' j).1, v)) (by rw [via_call]; exact (h j).2) (Goes.same (fun _ _ => rfl) fun _ => mocks_pure ..) fun _ _ _ _ => trivial).imp fun _ _ => trivial
  · rw [Common.via_bind]
    exact (congrArg (fun p => lefts W g i (p >>= _) s) (send_plain r y t)).trans rfl
  · rw [Common.via_bind]
    exact (congrArg (fun p => mocks g b i (p >>= _) c σ) (send_plain r y' t)).trans (mocks_pure ..)
theorem begin_deal {l : Shares G} {t : Task G} {level c} (ad : Admits i l t) : Sessions.step (V := Unit) level i l c {} 0 (.inl (.other (.task t))) = dealt i t := by
  show Sessions.begin t i l {} = _
  unfold Sessions.begin dealt
  rw [if_pos ⟨rfl, ad⟩]
  refine congrArg _ (funext fun keys => ?_)
  cases t.plan.party t i <;> rfl

/-! ## The start of a batch -/
section Batch
variable (i κ rid th) (s₁ : Mid G)
/-- From s₁ on, run keys and seeds were read under the identifier and the hash, which served no key run. -/
def Keyed' (s : Mid G) : Prop := ((rid, true) ∉ s₁.kinds ∧ (th, true) ∉ s₁.kinds ∧ (∀ j, Entered s₁.toChest i j (κ j)) ∧ ∀ y ∈ s₁.flows, ∃ r ≠ rid, (r, y.1.1) ∈ s₁.rks) ∧
  ∃ ks ns rs, s = { s₁ with kinds := ks ++ s₁.kinds, names := s₁.names ++ ns, rks := rs ++ s₁.rks } ∧
    (∀ y ∈ ks, y = (rid, false) ∨ y = (th, false)) ∧ ∀ y ∈ ns, ∃ j, y = ((rid, pairOf i j), κ j)
/-- The run key toward j is fixed and logged. -/
def Logged (K : Lens G) (j : Party G) (s : Mid G) : Prop := ((s.names.lookup (rid, pairOf i j)).isSome ∨ Opened s.vault.fallen (pairOf i j)) ∧
  (rid, K.tag i j (κ j) κ.new (.run rid (pairOf i j))) ∈ s.rks
variable {i κ rid th s₁}
theorem Logged.up (j) (s s' : Mid G) (h : Logged i κ rid K j s) (r : Onward s s') : Logged i κ rid K j s' :=
  ⟨h.1.imp (fun u => by rw [r.1.name (.inl u)]; exact u) r.1.open, r.2 h.2⟩
theorem goes_key (nw : κ.new = ∅) (j : Party G) : Goes g K b σ i (Keyed' i κ rid th s₁) (wish (.old κ (.runKey j rid))) (wish (.old κ (.runKey j rid))) (rk g K i κ rid j) 0
    (Logged i κ rid K j) := by
  rintro s k ⟨pre, ks, ns, rs, e, a, c⟩ fn
  have nc : ¬ s.Crossed rid false := fun u => by
    rw [e] at u; exact (List.mem_append.1 u).elim (fun u => by rcases a _ u with u | u <;> cases u) pre.1
  have gr := grows_does (W := W) (g := g) (ideal := true) k.1 k.2.1 (.old κ (.runKey j rid))
  rw [lefts, runs_wish] at fn ⊢
  rw [does_runKey, if_neg fun u => u.2.elim nc (· nw)] at fn gr ⊢
  have set : ((s.listed i κ j rid).names.lookup (rid, pairOf i j)).isSome ∨ Opened (s.listed i κ j rid).vault.fallen (pairOf i j) := by
    unfold Mid.listed; split
    · exact .inr (opened_iff.2 (.inr ((k.1 j).2 ‹_›)))
    · exact .inl (by show ((s.names ++ _).lookup _).isSome; rw [List.lookup_append, Option.isSome_or, List.lookup_cons_self, Option.isSome_some, Bool.or_true])
  have val : rk g K i κ rid j = (s.listed i κ j rid).runAt W g true i j (κ j) rid κ.new :=
    rk_eq.trans (fn.1.tag i j _ _ _ (gr.entered (by rw [e]; exact pre.2.2.1 j)) rfl fun _ _ u => by cases u; exact set)
  refine ⟨_, Prod.ext val.symm rfl, (mocks_wish ..).trans ((rights_pure ..).trans ?_), ⟨pre, ?_⟩, ⟨gr, List.subset_cons_self ..⟩, set, by rw [← rk_eq (g := g), val]; exact .head _⟩
  · unfold Mid.listed; split <;> rfl
  · have a' : ∀ y ∈ (rid, false) :: ks, y = (rid, false) ∨ y = (th, false) := fun y u => (List.mem_cons.1 u).elim .inl (a y)
    unfold Mid.listed; split
    · exact ⟨_, ns, _ :: rs, by rw [e]; rfl, a', c⟩
    · exact ⟨_, ns ++ [_], _ :: rs, by rw [e, ← List.append_assoc]; rfl, a', fun y u => (List.mem_append.1 u).elim (c y) fun u => ⟨j, List.mem_singleton.1 u⟩⟩
theorem goes_stream (nw : κ.new = ∅) (j x y : Party G) : Goes g K b σ i (Keyed' i κ rid th s₁) (wish (.old κ (.runKey j rid)) >>= fun k => wish (.old κ (.pub (.streams k x y))))
    (wish (.old κ (.runKey j rid)) >>= fun k => wish (.old κ (.pub (.streams k x y)))) (base g (.streams (rk g K i κ rid j) (nums none ∅ x y))) 0 (Logged i κ rid K j) := fun s k u fn => by
  have fn' := fn
  rw [lefts, runs_bind, runs_wish (x := .old κ (.pub _)), does_pub] at fn'
  obtain ⟨s', e, e', u', r, d⟩ := goes_key (b := b) (σ := σ) nw j s k u fn'
  rw [show runs W g true true true i _ s = _ from e] at fn'
  refine ⟨s', (lefts_then _ e).trans ((runs_wish ..).trans ((does_pub ..).trans (Prod.ext ((stream_eq ..).trans ?_) rfl))), (mocks_then _ e').trans (rights_pure ..), u', r, d⟩
  obtain ⟨pre, ks, ns, rs, rfl, -⟩ := u'
  rw [streamAt, List.lookup_eq_none_iff.2 fun z m => bne_iff_ne.2 fun q => ?_]; · rfl
  obtain ⟨r, ne, mr⟩ := pre.2.2.2 z m
  exact ne (fn'.2 _ (List.mem_append_right _ mr) _ d.2 (by rw [← q]; exact rk_eq (g := g)))
theorem goes_seeds (u : Source) : Goes g K b σ i (Keyed' i κ rid th s₁) (wish (.old κ (.seeds u th))) (wish (.old κ (.seeds u th))) (cellAt g (.seeds i u th)) 0 fun _ => True := by
  rintro s k ⟨pre, ks, ns, rs, e, a, c⟩ -
  refine ⟨s.note th false, ?_, rights_pure .., ⟨pre, (th, false) :: ks, ns, rs, by rw [e]; rfl, fun y u => (List.mem_cons.1 u).elim .inr (a y), c⟩, .refl s, trivial⟩
  rw [lefts, runs_wish, does_seeds, if_neg fun u => ?_]
  have := u.2; rw [e] at this
  exact (List.mem_append.1 this).elim (fun u => by rcases a _ u with u | u <;> cases u) pre.2.1
end Batch
/-- The inner step on the task is the deal, with no tag. -/
theorem inner_deal (t u n pt) : ∃ f : Out G × Memory G → Steps G (Out G × Memory G), (∀ l, Admits i l t →
    Proc.inner { t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th } i (formOf W) l 0 th th 0 (.inl (.other (.task t))) =
      (dealt i t).via (needs i (formOf W) rid th (faceOf {} 0)) >>= f) ∧ ∀ y, f (opened y t i) = pure (((opened y t i).1.1, 0), (opened y t i).2) :=
  ⟨_, fun _ ad => congrArg (fun p : Code G _ => p.via (needs i (formOf W) rid th (faceOf {} 0)) >>= _) (begin_deal ad), fun y => by
    rw [opened_sent]; dsimp only; rw [if_neg (by rw [opened_echo]; exact notMem_empty _), ← opened_sent]; rfl⟩
/-- The reply to round 1 of a batch, over the service and over the books. -/
theorem both_begin (nw : κ.new = ∅) {t u n pt l l' nonces} {list : Listing G} {s : Mid G} (ad : Admits i l t) (ad' : Admits i l' t)
    (ok : list i = base g (.hash (.part [])) ∧ nonces i = n) (e₁ : rid = base g (.hash (.rid pt (rowOf t.parties pt nonces).row)))
    (e₂ : th = base g (.hash (.view rid list.common list.row))) (k : Calm i s) :
    let s₁ : Mid G := { s with
      seen := heard g (.view rid {} (listAmong t.parties list)) :: heard g (.rid t (rowOf t.parties pt nonces)) :: heard g (.part 0 0 ⟨none, none, i, []⟩) :: s.seen }
    let y := opened (OnBytes.Core.streams (seenBy g K i κ) noKeys i rid) t i; let y' := opened 0 t i
    let p (l) := old κ (Proc.begin { t := t, source := u, nonce := n, parts := pt } i (formOf W) l nonces list)
    Keyed' i κ rid th s₁ s₁ → Fine W g K (lefts W g i (p l) s).2 → ∃ s', Keyed' i κ rid th s₁ s' ∧ Onward s₁ s' ∧ (∀ j, Logged i κ rid K j s') ∧
      lefts W g i (p l) s = (some (.deal (bodyOf y.1.1) ((places t i).map fun c => base g (.bindSeed (cellAt g (.seeds i u th) c) n (G.point i) c))
          ((partners t i).map fun j => base g (.bindKey (rk g K i κ rid j) rid (nums none ∅ (pairOf i j).1 (pairOf i j).2))),
          { t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := y.2 }), s') ∧
      mocks g b i (p l') s.toChest σ = .pure ((some (.deal (bodyOf y'.1.1) ((places t i).map fun _ => 0) ((partners t i).map fun _ => 0),
          { t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := y'.2 }), s'.toChest), σ) := by
  intro s₁ y y' p cl fn
  let I := Keyed' i κ rid th s₁
  let a : Proc G := { t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th }
  let rest (z : Out G × Memory G) : Acts G (Option (Word G × Proc G)) := wish (.old κ (.seeds u th)) >>= fun sd =>
    (places t i).mapM (fun c => (wish (.old κ (.pub (.bindSeed (sd c) n i c))) : Acts G _)) >>= fun x =>
    (partners t i).mapM (fun j => (wish (.old κ (.runKey j rid)) >>= fun k => wish (.old κ (.pub (.bindKey k rid (pairOf i j)))) : Acts G Bind)) >>= fun v =>
    pure (some (match z.1.1 with | .sent m => .deal m x v | _ => .nothing, { a with memory := z.2 }))
  have m₁ := Goes.mapM (g := g) (K := K) (b := b) (σ := σ) (i := i) (I := I) (f := fun c => wish (.old κ (.pub (.bindSeed (cellAt g (.seeds i u th) c) n i c))))
    (f' := fun c => wish (.old κ (.pub (.bindSeed ((0 : Fin 64 → Dig) c) n i c)))) (v := fun c => base g (.bindSeed (cellAt g (.seeds i u th) c) n (G.point i) c)) (v' := fun _ => 0)
    (fun c => Goes.same (fun s _ => (runs_wish ..).trans (does_pub ..)) fun _ => rights_pure ..) (places t i)
  have m₂ := Goes.mapM (g := g) (K := K) (b := b) (σ := σ) (i := i) (I := I)
    (f := fun j => wish (.old κ (.runKey j rid)) >>= fun k => (wish (.old κ (.pub (.bindKey k rid (pairOf i j)))) : Acts G Bind))
    (f' := fun j => wish (.old κ (.runKey j rid)) >>= fun k => (wish (.old κ (.pub (.bindKey k rid (pairOf i j)))) : Acts G Bind))
    (v := fun j => base g (.bindKey (rk g K i κ rid j) rid (nums none ∅ (pairOf i j).1 (pairOf i j).2))) (v' := fun _ => 0) (fun j => ((goes_key nw j).bind
      (f := fun k => (wish (.old κ (.pub (.bindKey k rid (pairOf i j)))) : Acts G Bind)) (f' := fun k => (wish (.old κ (.pub (.bindKey k rid (pairOf i j)))) : Acts G Bind))
      (Goes.same (fun s _ => (runs_wish ..).trans (does_pub ..)) fun _ => rights_pure ..) (Logged.up j)).imp fun _ _ => trivial) (partners t i)
  have m₃ : Goes g K b σ i I (rest y) (rest y') _ _ _ := (goes_seeds u).bind (m₁.bind (m₂.bind (Goes.same (fun _ _ => rfl) fun _ => mocks_pure ..)
    fun _ _ _ _ => trivial) fun _ _ _ _ => trivial) fun _ _ _ _ => trivial
  obtain ⟨f, f₁, f₂⟩ := inner_deal (W := W) (i := i) (rid := rid) (th := th) t u n pt
  have tag (x) : old κ (f (opened x t i)) >>= rest = rest (opened x t i) := by rw [f₂]; rfl
  let r (x : Need G) := old κ (needs i (formOf W) rid th (faceOf {} 0) x)
  have tail := (goes_deal (r := r) (t := t) (y := OnBytes.Core.streams (seenBy g K i κ) noKeys i rid) (y' := 0)
    (fun j => ⟨goes_stream nw j i j, (goes_stream nw j j i).imp fun _ _ => trivial⟩) Logged.up).bind (f := fun z => old κ (f z) >>= rest) (f' := fun z => old κ (f z) >>= rest)
      (by rw [tag, tag]; exact m₃) fun s s' d r j => (d j).up j s s' r
  have mid {l} (ad : Admits i l t) : old κ (a.inner i (formOf W) l 0 th th 0 (.inl (.other (.task t)))) >>= rest = (dealt i t).via r >>= fun z => old κ (f z) >>= rest := by
    rw [f₁ l ad, old_bind, LawfulMonad.bind_assoc, old, Common.via_via]; rfl
  have L : lefts W g i (p l) s = lefts W g i ((dealt i t).via r >>= fun z => old κ (f z) >>= rest) s₁ := by
    simp only [p]; unfold Proc.begin
    rw [← mid ad, old_bind, lefts_then _ (lefts_hash ..), if_neg (by simp [ok.1, ok.2, Hashed.raw]), old_bind, lefts_then _ (lefts_hash ..), old_bind, lefts_then _ (lefts_hash ..)]
    simp only [rest, old_bind, old_mapM]; subst e₁ e₂; rfl
  have R : mocks g b i (p l') s.toChest σ = mocks g b i ((dealt i t).via r >>= fun z => old κ (f z) >>= rest) s₁.toChest σ := by
    simp only [p]; unfold Proc.begin
    rw [← mid ad', old_bind, old_want, mocks_then _ (mocks_hash ..), if_neg (by simp [ok.1, ok.2, Hashed.raw]), old_bind, old_want, mocks_then _ (mocks_hash ..), old_bind, old_want,
      mocks_then _ (mocks_hash ..)]
    simp only [rest, old_bind, old_mapM]; subst e₁ e₂; rfl
  rw [L] at fn ⊢
  obtain ⟨s', x, x', c, ow, d⟩ := tail s₁ k cl fn
  refine ⟨s', c, ow, d.1, x.trans ?_, R.trans (x'.trans ?_)⟩ <;> rw [opened_sent] <;> rfl

/-! ## The start of a key run -/
section Flows
/-- The books read the same streams in a chest with other logs. -/
theorem flow_same {c : Chest G} {j o R x} (f : c.found W i j o = b.chest.found W i j o) (v : c.vault = b.chest.vault) (e₁ : c.opened = b.chest.opened) (e₂ : c.names = b.chest.names)
    (e₃ : c.flows = b.chest.flows) (e₄ : c.lates = b.chest.lates) : b.flow i j o R rid x = Books.flow { b with chest := c } i j o R rid x := by
  have rt : c.route = b.chest.route := route_congr ⟨by rw [v], by rw [v]⟩ e₁
  have own : c.own shelved extra true = b.chest.own shelved extra true := by funext o R u; cases u <;> simp only [Chest.own, e₂]
  have own' : c.ownAt shelved extra true = b.chest.ownAt shelved extra true := by funext o p u; cases u <;> simp only [Chest.ownAt, e₂]
  have late : c.late extra = b.chest.late extra := by funext o rid x n; simp only [Chest.late, e₄]
  have ask : Books.ask { b with chest := c } = b.ask := by unfold Books.ask Chest.ask; simp only [v, rt, own', e₃]; rfl
  simp only [Books.flow, Books.under, Chest.under_eq, Chest.padded_eq, Chest.more, f, own, ask, late, rt]
variable (W i κ rid) (s₁ : Mid G)
/-- From s₁ on, names came into use and were judged under the identifier, which served no batch and no other new parties. -/
def Flowed (s : Mid G) : Prop := ((rid, false) ∉ s₁.kinds ∧ ∀ y ∈ s₁.roles, y.1 = rid → y.2 = κ.new) ∧ Orderly s.toChest ∧
  (∀ j, s.toChest.found W i j (κ j) = s₁.toChest.found W i j (κ j)) ∧ ∃ ks n tt tr os rl rs, s = { s₁ with
      kinds := ks ++ s₁.kinds, named := s₁.named ++ n, ring.tried := s₁.ring.tried ++ tt, truth := s₁.truth ++ tr, offs := os ++ s₁.offs, roles := rl ++ s₁.roles, rks := rs ++ s₁.rks } ∧
    ((∀ y ∈ ks, y = (rid, true)) ∧ ∀ y ∈ rl, y = (rid, κ.new)) ∧ (∀ y ∈ tr, y ∈ s₁.truth ∨ ∃ j ∉ G.corrupt, y = ((rid, pairOf i j), κ j) ∧ s₁.toChest.Hint i j (κ j) rid) ∧
    ∀ y ∈ os, y ∈ s₁.offs ∨ ∃ j ∉ G.corrupt, y = (rid, pairOf i j, κ j) ∧ (¬ s₁.toChest.Hint i j (κ j) rid ∨ ∃ h ≠ κ j, ((rid, pairOf i j), h) ∈ s₁.truth)
/-- The name toward j is in use, and it was judged, or an end has fallen and the run key is logged. -/
def Judged (K : Lens G) (j : Party G) (s : Mid G) : Prop := Entered s.toChest i j (κ j) ∧ s.roles.lookup rid = some κ.new ∧ (s.toChest.Noted i j (κ j) rid ∨
  Opened s.vault.fallen (pairOf i j) ∧ (rid, K.tag i j (κ j) κ.new (.run rid (pairOf i j))) ∈ s.rks)
variable {W i κ rid s₁}
theorem Judged.up (j) (s s' : Mid G) (h : Judged i κ rid K j s) (r : Onward s s') : Judged i κ rid K j s' :=
  ⟨r.1.entered h.1, r.1.roles _ _ h.2.1, h.2.2.imp r.1.noted fun u => ⟨r.1.open u.1, r.2 u.2⟩⟩
theorem goes_flow (ch : ∃ l, s₁.toChest = { b.chest with seen := l }) (st : Stocked (narrow g) s₁.names s₁.vault.fallen σ.2.2.1) (ins : ∀ j, Inside s₁.seen i j (κ j) rid)
    (refs : ∀ x y, Opened s₁.vault.fallen (pairOf x y) → (b.refs.lookup (rid, x, y)).getD 0 = K.ref rid x y) (j : Party G) (out : Bool) :
    let y := K.real i j (κ j) rid; let y' := ((fun j => K.real i j (κ j) rid) - early K i rid : Streams G) j
    Goes g K b σ i (Flowed W i κ rid s₁) (wish (.flow j (κ j) rid out κ.new)) (wish (.flow j (κ j) rid out κ.new)) (if out then y.1 else y.2) (if out then y'.1 else y'.2)
      (Judged i κ rid K j) := by
  rintro y y' s k ⟨nk, od, fd, ks, n, tt, tr, os, rl, rs, e, a₁, a₂, a₃⟩ fn
  have nc : ¬ s.Barred rid κ.new := fun u => by
    rw [e] at u
    exact u.elim (fun u => (List.mem_append.1 u).elim (fun u => by cases a₁.1 _ u) nk.1) fun ⟨y, m, p, q⟩ => q ((List.mem_append.1 m).elim (fun m => by rw [a₁.2 y m]) (nk.2 y · p))
  have gr := grows_does (W := W) (g := g) (ideal := true) k.1 k.2.1 (.flow j (κ j) rid out κ.new)
  have cm := calm_does (W := W) (g := g) (.flow j (κ j) rid out κ.new) k
  have rk := (holds_does (W := W) (g := g) i (.flow j (κ j) rid out κ.new) s).rks
  let c₁ := (s.toChest.enter W i j (κ j)).cast rid κ.new
  have en : Entered c₁ i j (κ j) := entered_enter (W := W) s.toChest i j (κ j)
  have fd' (x) : c₁.found W i x (κ x) = s₁.toChest.found W i x (κ x) := by
    refine Eq.trans (b := (s.toChest.enter W i j (κ j)).found W i x (κ x)) (by cases κ x; exacts [rfl, by rw [found_eq, found_eq]; rfl]) ?_
    by_cases c : j = x
    · subst c; rw [Chest.found_enter, fd]
    · rw [found_other c, fd]
  obtain ⟨n', tt', e₀⟩ := s.toChest.enter_eq W i j (κ j)
  have e' : c₁ = { s.toChest with named := s.named ++ n', ring.tried := s.ring.tried ++ tt', roles := (rid, κ.new) :: s.roles } := by simp only [c₁, e₀]; rfl
  have a₁' : (∀ y ∈ (rid, true) :: ks, y = (rid, true)) ∧ ∀ y ∈ (rid, κ.new) :: rl, y = (rid, κ.new) :=
    ⟨fun y u => (List.mem_cons.1 u).elim id (a₁.1 y), fun y u => (List.mem_cons.1 u).elim id (a₁.2 y)⟩
  have shape : s.entered W i j (κ j) rid κ.new = { s₁ with
      kinds := ((rid, true) :: ks) ++ s₁.kinds, named := s₁.named ++ (n ++ n'), ring.tried := s₁.ring.tried ++ (tt ++ tt'), truth := s₁.truth ++ tr, offs := os ++ s₁.offs
      roles := ((rid, κ.new) :: rl) ++ s₁.roles, rks := rs ++ s₁.rks } := by
    rw [Mid.entered, e₀, e, ← List.append_assoc, ← List.append_assoc]; rfl
  have role : c₁.roles.lookup rid = some κ.new := List.lookup_cons_self
  rw [lefts, runs_wish] at fn ⊢
  rw [does_flow] at fn gr cm rk ⊢
  dsimp only at fn gr cm rk ⊢
  rw [if_neg fun u => nc u.2] at fn gr cm rk ⊢
  by_cases c : j ∈ G.corrupt ∧ ¬ c₁.Noted i j (κ j) rid
  · rw [if_neg fun u => u.2.elim (· c.1) c.2] at fn gr cm rk ⊢
    have op : Opened s.vault.fallen (pairOf i j) := opened_iff.2 (.inr ((k.1 j).2 c.1))
    have op' := gr.open op
    have tag : K.tag i j (κ j) κ.new (.run rid (pairOf i j)) = (s.entered W i j (κ j) rid κ.new).runAt W g true i j (κ j) rid κ.new :=
      fn.1.tag i j (κ j) κ.new (.run rid (pairOf i j)) en rfl fun _ _ u => by cases u; exact .inr op'
    have real : y = _ := fn.1.opened i j (κ j) rid κ.new en op' c.2 role (by rw [shape]; exact ins j) (by rw [tag]; exact .head _)
    obtain ⟨l, ch⟩ := ch
    have op₁ : Opened s₁.vault.fallen (pairOf i j) := by rw [e] at op; exact op
    refine ⟨_, Prod.ext ?_ rfl, (mocks_wish ..).trans ?_, ⟨nk, od.enter, fd', _, _, _, tr, os, _, _ :: rs, by rw [shape]; rfl, a₁', a₂, a₃⟩, ⟨gr, rk⟩, en, role,
      .inr ⟨op', by rw [tag]; exact .head _⟩⟩
    · dsimp only; rw [stream_eq, ← tag, real]; cases out <;> rfl
    · obtain ⟨d, z, u, used⟩ := σ
      simp only [Books.mock]
      rw [if_pos c, flow_same (c := c₁) ((fd' j).trans (by rw [ch]; cases κ j; exacts [rfl, by rw [found_eq, found_eq]; rfl])) (by rw [e', e, ch]) (by rw [e', e, ch]) (by rw [e', e, ch])
        (by rw [e', e, ch]) (by rw [e', e, ch])]
      refine (rights_map _ (fn.1.flow cm.2.2.2 (b := { b with chest := c₁ }) rfl en op' (by rw [shape]; exact st) ..)).trans (congrArg (fun v => PMF.pure ((v, _), _)) ?_)
      simp only [y', Pi.sub_apply, show K.real i j (κ j) rid = _ from real, early]
      cases out
      · exact congrArg _ (refs j i (pair_comm i j ▸ op₁))
      · exact congrArg _ (refs i j op₁)
  have c' : j ∉ G.corrupt ∨ c₁.Noted i j (κ j) rid := by tauto
  rw [if_pos ⟨rfl, c'⟩] at fn gr cm rk ⊢
  have gj := grows_judge (c := c₁) (i := i) (j := j) (o := κ j) (rid := rid)
    (c'.imp_left fun hj u => (opened_iff.1 u).elim (fun v => k.2.1 ((k.1 i).1 (by rw [e'] at v; exact v))) fun v => hj ((k.1 j).1 (by rw [e'] at v; exact v)))
  have noted (t : (c₁.judge i j (κ j) rid).2.truth.lookup (rid, pairOf i j) = some (κ j) ∨
      (rid, pairOf i j, κ j) ∈ (c₁.judge i j (κ j) rid).2.offs) : (c₁.judge i j (κ j) rid).2.Noted i j (κ j) rid :=
    c'.elim (fun hj => cm.2.2.1.noted (fun u => (opened_iff.1 u).elim (fun v => k.2.1 ((cm.1 i).1 v)) fun v => hj ((cm.1 j).1 v)) (gj.entered en) t) gj.noted
  have old {h} (u : ((rid, pairOf i j), h) ∈ s.truth) : h = κ j ∧ (((rid, pairOf i j), h) ∈ s₁.truth ∨ j ∉ G.corrupt ∧ s₁.toChest.Hint i j (κ j) rid) ∨ h ≠ κ j ∧ ((rid, pairOf i j), h) ∈ s₁.truth := by
    rw [e] at u
    rcases (List.mem_append.1 u).elim .inl (a₂ _) with u | ⟨x, hx, u, v⟩
    · exact (Classical.em (h = κ j)).imp (⟨·, .inl u⟩) (⟨·, u⟩)
    · obtain ⟨u₁, rfl⟩ := Prod.mk.inj u; cases pair_inj (Prod.mk.inj u₁).2; exact .inl ⟨rfl, .inr ⟨hx, v⟩⟩
  have keep {tr' os'} (q : (c₁.judge i j (κ j) rid).2 =
      { c₁ with truth := c₁.truth ++ tr', offs := os' ++ c₁.offs })
      (b₂ : ∀ y ∈ tr', y ∈ s₁.truth ∨ ∃ j ∉ G.corrupt, y = ((rid, pairOf i j), κ j) ∧ s₁.toChest.Hint i j (κ j) rid)
      (b₃ : ∀ y ∈ os', y ∈ s₁.offs ∨ ∃ j ∉ G.corrupt, y = (rid, pairOf i j, κ j) ∧ (¬ s₁.toChest.Hint i j (κ j) rid ∨ ∃ h ≠ κ j, ((rid, pairOf i j), h) ∈ s₁.truth)) :
      Flowed W i κ rid s₁ { s.entered W i j (κ j) rid κ.new with toChest := (c₁.judge i j (κ j) rid).2 } := by
    refine ⟨nk, by rw [q]; exact od.enter, fun x => Eq.trans (by rw [q]; cases κ x; exacts [rfl, by rw [found_eq, found_eq]; rfl]) (fd' x),
      _, n ++ n', tt ++ tt', tr ++ tr', os' ++ os, _, rs, ?_, a₁', fun y u => (List.mem_append.1 u).elim (a₂ y) (b₂ y), fun y u => (List.mem_append.1 u).elim (b₃ y) (a₃ y)⟩
    rw [q, shape, e', e]; simp only [List.append_assoc]; rfl
  have tru : c₁.truth = s.truth := by rw [e']
  have off : c₁.offs = s.offs := by rw [e']
  have hint : c₁.Hint i j (κ j) rid ↔ s₁.toChest.Hint i j (κ j) rid := by rw [e', e]; rfl
  have mock : rights g (b.mock i (.flow j (κ j) rid out κ.new) s.toChest) σ = rights g ((·, (c₁.judge i j (κ j) rid).2) <$>
      if (c₁.judge i j (κ j) rid).1 then pure 0 else extra (.off (κ j) rid (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2)) σ := by
    simp only [Books.mock]; rw [if_neg c]
  by_cases t : c₁.truth.lookup (rid, pairOf i j) = some (κ j) ∨ c₁.truth.lookup (rid, pairOf i j) = none ∧
      (rid, pairOf i j, κ j) ∉ c₁.offs ∧ c₁.Hint i j (κ j) rid
  · have q : c₁.judge i j (κ j) rid = (true, _) := if_pos t
    have look : (c₁.judge i j (κ j) rid).2.truth.lookup (rid, pairOf i j) = some (κ j) := by
      rw [q]; show List.lookup _ (_ ++ _) = _; rw [List.lookup_append]
      rcases t with t | t
      · rw [t]; rfl
      · rw [t.1, Option.none_or, List.lookup_cons_self]
    have real : y = _ := fn.1.true i j (κ j) rid (noted (.inl look)) look
    have r₁ := fn.1.ref rid i j (.inl (Option.isSome_of_eq_some look)); have r₂ := fn.1.ref rid j i (.inl (pair_comm i j ▸ Option.isSome_of_eq_some look))
    refine ⟨_, Prod.ext ?_ rfl, (mocks_wish ..).trans (mock.trans ?_), keep (os' := []) (by rw [q]; rfl) (fun y u => ?_) nofun, ⟨gr, rk⟩, gj.entered en, gj.roles _ _ role, .inl (noted (.inl look))⟩
    · refine (if_pos (show (c₁.judge i j (κ j) rid).1 = true by rw [q])).trans ?_; rw [real]; cases out <;> rfl
    · rw [show (c₁.judge i j (κ j) rid).1 = true by rw [q], if_pos rfl]
      refine (rights_pure ..).trans (congrArg (fun v => PMF.pure ((v, _), σ)) ?_)
      simp only [y', Pi.sub_apply, show K.real i j (κ j) rid = _ from real, early, r₁, r₂, sub_self]; cases out <;> rfl
    · cases List.mem_singleton.1 u
      rcases t with t | t
      · exact ((old (tru ▸ OnBytes.Core.lookup_mem t)).resolve_right fun v => v.1 rfl).2.imp_right fun v => ⟨j, v.1, rfl, v.2⟩
      · exact .inr ⟨j, c'.resolve_right fun v => v.1.elim (fun v => by rw [t.1] at v; cases v) t.2.1, rfl, hint.1 t.2.2⟩
  · have q : c₁.judge i j (κ j) rid = (false, _) := if_neg t
    have mem : (rid, pairOf i j, κ j) ∈ (c₁.judge i j (κ j) rid).2.offs := by rw [q]; exact .head _
    have real : y = _ := fn.1.off i j (κ j) rid (noted (.inr mem)) (by dsimp only [Mid.entered]; rw [q]; exact fun v => t (.inl v))
    have r₁ := fn.1.ref rid i j (.inr ⟨_, mem⟩); have r₂ := fn.1.ref rid j i (.inr ⟨_, pair_comm i j ▸ mem⟩)
    refine ⟨_, Prod.ext ?_ rfl, (mocks_wish ..).trans (mock.trans ?_), keep (tr' := []) (os' := [_]) (by rw [q, List.append_nil]; rfl) nofun (fun y u => ?_), ⟨gr, rk⟩,
      gj.entered en, gj.roles _ _ role, .inl (noted (.inr mem))⟩
    · refine (if_neg (show ¬ (c₁.judge i j (κ j) rid).1 = true by rw [q]; exact Bool.false_ne_true)).trans ?_; rw [real]; cases out <;> rfl
    · rw [show (c₁.judge i j (κ j) rid).1 = false by rw [q], if_neg Bool.false_ne_true]
      refine (rights_map _ (rights_off ..)).trans (congrArg (fun v => PMF.pure ((v, _), σ)) ?_)
      simp only [y', Pi.sub_apply, show K.real i j (κ j) rid = _ from real, early, r₁, r₂]; cases out <;> exact (add_sub_cancel_left ..).symm
    · cases List.mem_singleton.1 u
      by_cases m : (rid, pairOf i j, κ j) ∈ s.offs
      · rw [e] at m; exact (List.mem_append.1 m).elim (a₃ _) .inl
      refine .inr ⟨j, c'.resolve_right fun v => v.1.elim (fun v => t (.inl v)) fun v => m (off ▸ v), rfl, ?_⟩
      rcases v : c₁.truth.lookup (rid, pairOf i j) with _ | h
      · exact .inl fun z => t (.inr ⟨v, off ▸ m, hint.2 z⟩)
      · exact .inr ⟨h, (old (tru ▸ OnBytes.Core.lookup_mem v)).resolve_left fun z => t (.inl (z.1 ▸ v))⟩
end Flows
abbrev handed (g : Fix G) (c : Handed G) : (Hashed G ⊕ (Party G × Source) ⊕ Handed G) × Dig := (.inr (.inr c), base g (.hash (.part c.bytes)))
theorem mocks_cts (x c) : mocks g b i (wish (.cts x)) c σ = .pure ((base g (.hash (.part x.bytes)), { c with seen := handed g x :: c.seen }), σ) :=
  (mocks_wish ..).trans (rights_map _ (rights_cell ..))
theorem mocks_context (t pt c) : mocks g b i (contextOf t pt) c σ = .pure ((context g t pt, c), σ) := by
  cases t
  exacts [mocks_pure .., mocks_pure .., (mocks_wish ..).trans (rights_map _ (rights_more _))]
/-- The reply to round 1 of a key run, over the service and over the books. -/
theorem both_greet {t u n pt κ₀ x x' sent nonces cts own} {list : Listing G} {s : Mid G} (ok : list i = base g (.hash (.part own)) ∧ nonces i = n)
    (e₁ : rid = base g (.hash (.rid pt (rowBy t pt nonces).row))) (e₂ : th = base g (.hash (.view rid list.common list.row)))
    (e₃ : κ = ringAfter i t (context g t pt) κ₀ sent cts) (k : Calm i s) (ch : b.chest = s.toChest) (st : Stocked (narrow g) s.names s.vault.fallen σ.2.2.1)
    (refs : ∀ x y, Opened s.vault.fallen (pairOf x y) → (b.refs.lookup (rid, x, y)).getD 0 = K.ref rid x y) :
    let s₁ : Mid G := { s with
      seen := heard g (.view rid {} (listAmong (everyone t) list)) :: heard g (.rid t (rowBy t pt nonces)) :: handed g ⟨only (mates i t) cts, i, t, own⟩ :: s.seen }
    let real : Streams G := fun j => K.real i j (κ j) rid; let y := opened real t i; let y' := opened (real - early K i rid) t i
    let p (x) := Seat.greet W i ⟨{ t := t, source := u, nonce := n, parts := pt }, κ₀, x, sent⟩ nonces cts list own
    (∀ j, Inside s₁.seen i j (κ j) rid) → Flowed W i κ rid s₁ s₁ → Fine W g K (lefts W g i (p x) s).2 → ∃ s', Flowed W i κ rid s₁ s' ∧ Onward s₁ s' ∧ (∀ j, Judged i κ rid K j s') ∧
      lefts W g i (p x) s = (some (.deal (bodyOf y.1.1) [] [],
        ⟨{ t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := y.2 }, κ, x, sent⟩, none), s') ∧
      mocks g b i (p x') s.toChest σ = .pure ((some (.deal (bodyOf y'.1.1) [] [],
        ⟨{ t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := y'.2 }, κ, x', sent⟩, none), s'.toChest), σ) := by
  intro s₁ real y y' p ins ev fn
  let c : Seat G := ⟨{ t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th }, κ, x, sent⟩
  let rest (x) (z : Out G × Memory G) : Acts G (Result G) := pure (some (match z.1.1 with | .sent m => .deal m [] [] | _ => .nothing,
    ⟨{ t := t, source := u, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := z.2 }, κ, x, sent⟩, none))
  have one := goes_flow (g := g) (K := K) (b := b) (σ := σ) (i := i) (κ := κ) (s₁ := s₁) ⟨_, by rw [ch]⟩ st ins refs
  have tail := (goes_deal (r := c.needs W i th) (t := t) (y := real) (y' := real - early K i rid) (fun j => ⟨one j true, (one j false).imp fun _ _ => trivial⟩) Judged.up).bind
    (f := rest x) (f' := rest x') (Goes.same (fun _ _ => rfl) fun _ => mocks_pure ..) fun s s' d r j => (d j).up j s s' r
  have L : lefts W g i (p x) s = lefts W g i ((dealt i t).via (c.needs W i th) >>= rest x) s₁ := by
    simp only [p]; unfold Seat.greet
    rw [lefts_then _ ((runs_wish ..).trans (does_cts ..)), if_neg (by simp [ok.1, ok.2]), lefts_then _ (lefts_hash ..), lefts_then _ (lefts_hash ..), lefts_then _ (lefts_context ..)]
    subst e₁ e₂ e₃; rfl
  have R : mocks g b i (p x') s.toChest σ = mocks g b i ((dealt i t).via (c.needs W i th) >>= rest x') s₁.toChest σ := by
    simp only [p]; unfold Seat.greet
    rw [mocks_then _ (mocks_cts ..), if_neg (by simp [ok.1, ok.2]), old_want, mocks_then _ (mocks_hash ..), old_want, mocks_then _ (mocks_hash ..), mocks_then _ (mocks_context ..)]
    subst e₁ e₂ e₃; rfl
  rw [L] at fn ⊢
  obtain ⟨s', v, v', c, ow, d⟩ := tail s₁ k ev fn
  refine ⟨s', c, ow, d.1, v.trans ?_, R.trans (v'.trans ?_)⟩ <;> rw [opened_sent] <;> rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
