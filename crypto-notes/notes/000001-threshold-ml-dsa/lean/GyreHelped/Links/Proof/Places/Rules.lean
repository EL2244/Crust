import GyreHelped.Links.Proof.Places.Cut
import Common.Tools.Prog
/-! # Code on whole streams and code on cut streams, side by side -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Lazy (Near Few)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {α β γ δ : Type}

/-- The code `c` with its signals cut gives, through `f`, what the code `c'` gives on cut streams. -/
def Cut (f : α → β) (c : Code p L κ α) (c' : Code p L κ β) : Prop := f <$> c.via cutSignal = c'.via cutUse
namespace Cut
theorem pure {f : α → β} {a : α} {b : β} (e : f a = b) : Cut f (Pure.pure a : Code p L κ α) (Pure.pure b) := by
  unfold Cut; rw [← e]; rfl
theorem bind {f : α → β} {g : γ → δ} {c : Code p L κ α} {c' : Code p L κ β} {k : α → Code p L κ γ} {k' : β → Code p L κ δ}
    (h : Cut f c c') (hk : ∀ a, Cut g (k a) (k' (f a))) : Cut g (c >>= k) (c' >>= k') := by
  unfold Cut at *
  rw [via_bind, via_bind, ← h, map_bind, bind_map_left]
  exact bind_congr hk
theorem seq {g : γ → δ} {c c' : Code p L κ α} {k : α → Code p L κ γ} {k' : α → Code p L κ δ}
    (h : Cut id c c') (hk : ∀ a, Cut g (k a) (k' a)) : Cut g (c >>= k) (c' >>= k') := h.bind hk
theorem map {f : α → β} {g : γ → δ} {c : Code p L κ α} {c' : Code p L κ β} {u : α → γ} {u' : β → δ}
    (h : Cut f c c') (e : ∀ a, g (u a) = u' (f a)) : Cut g (u <$> c) (u' <$> c') := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun a => .pure (e a)
theorem ite {f : α → β} {P : Prop} {i i' : Decidable P} {c d : Code p L κ α} {c' d' : Code p L κ β} (h : P → Cut f c c')
    (h' : ¬ P → Cut f d d') : Cut f (@_root_.ite _ P i c d) (@_root_.ite _ P i' c' d') := by
  by_cases e : P
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
theorem each {n : ℕ} {f : α → β} {c : Fin n → Code p L κ α} {c' : Fin n → Code p L κ β} (h : ∀ i, Cut f (c i) (c' i)) :
    Cut (fun v i => f (v i)) (each n c) (each n c') := by
  induction n with
  | zero => exact .pure (funext fun i => i.elim0)
  | succ n ih =>
    exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => .pure (funext fun i => by cases i using Fin.cases <;> rfl)
theorem eachOf {ι : Type} [Fintype ι] {f : α → β} {c : ι → Code p L κ α} {c' : ι → Code p L κ β} (h : ∀ i, Cut f (c i) (c' i)) :
    Cut (fun v i => f (v i)) (eachOf c) (eachOf c') := (each fun _ => h _).map fun _ => rfl
theorem each_id {n : ℕ} {c c' : Fin n → Code p L κ α} (h : ∀ i, Cut id (c i) (c' i)) : Cut id (Common.each n c) (Common.each n c') :=
  each h
theorem eachOf_id {ι : Type} [Fintype ι] {c c' : ι → Code p L κ α} (h : ∀ i, Cut id (c i) (c' i)) :
    Cut id (Links.eachOf c) (Links.eachOf c') := eachOf h
theorem mapM {c c' : β → Code p L κ α} (h : ∀ b, Cut id (c b) (c' b)) (l : List β) : Cut id (l.mapM c) (l.mapM c') := by
  induction l with
  | nil => exact .pure rfl
  | cons b l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h b).seq fun _ => ih.seq fun _ => .pure rfl
theorem links (x : (net p L).Ask κ) : Cut (cutAsk x) (Links.links x) (Links.links x) := by
  unfold Cut Links.links
  rw [via_call, via_call]
  rfl
theorem ask (x : In p L) : Cut id (Links.ask x : Code p L κ _) (Links.ask x) := by
  unfold Cut Links.ask
  rw [via_call, via_call]
  rfl
theorem hash (x : Node p) : Cut id (Links.hash x : Code p L κ _) (Links.hash x) := ask _
theorem tag (r a b z) : Cut id (Links.tag r a b z : Code p L κ _) (Links.tag r a b z) := links _
theorem test (r a S z τ) : Cut id (Links.links (.test r a S z τ) : Code p L κ _) (Links.links (.test r a S z τ)) := links _
theorem nonce (r a x) : Cut id (Links.links (.nonce r a x) : Code p L κ _) (Links.links (.nonce r a x)) := links _
theorem use (r a b out) (y : Value p) (h : ofValue (L := L) y = none) : Cut id (Links.use r a b out y : Code p L κ _) (Links.use r a b out y) := by
  cases y
  case deal => cases h
  case keyDeal => cases h
  all_goals exact links _
theorem tested (r a z τ) : Cut id (Links.tested r a z τ : Code p L κ _) (Links.tested r a z τ) := by
  unfold Links.tested
  refine map (f := id) (each_id fun _ => ?_) fun _ => rfl
  exact .ite (fun _ => .pure rfl) fun _ => test ..
theorem values (n st nm own) : Cut id (signal (.values n st nm own) : Code p L κ _) (signal (.values n st (cutNamed p nm) own)) := by
  unfold Cut signal
  rw [via_call, via_call]
  rfl
theorem moved (n st nm) : Cut id (signal (.moved n st nm) : Code p L κ _) (signal (.moved n st (cutNamed p nm))) := by
  unfold Cut signal
  rw [via_call, via_call]
  rfl
theorem receive (i r y m nm) : Cut id (signal (.receive i r y m nm) : Code p L κ _) (signal (.receive i r y m (cutNamed p nm))) := by
  unfold Cut signal
  rw [via_call, via_call]
  rfl
theorem signal (x : Signal p L) (h : (x matches .values .. | .moved .. | .receive ..) = false) :
    Cut id (Links.signal x : Code p L κ _) (Links.signal x) := by
  unfold Cut Links.signal
  rw [via_call, via_call]
  cases x <;> first | rfl | cases h
theorem digest (H : Bytes → Out) (pk msg) : Cut id (digest (fun x => (Pure.pure (H x) : Code p L κ Out)) pk msg)
    (Common.digest (fun x => (Pure.pure (H x) : Code p L κ Out)) pk msg) := by
  unfold Cut
  rw [via_digest', via_digest']
  exact id_map _
end Cut

theorem cutNamed_zero {ι : Type} : cutNamed p (0 : ι → ℕ → Fq) = 0 := by
  funext a x; simp [cutNamed]
theorem values_zero (n st own) : Cut id (signal (.values n st 0 own) : Code p L κ _) (signal (.values n st 0 own)) := by
  have := Cut.values (κ := κ) (L := L) n st 0 own
  rwa [cutNamed_zero] at this
theorem moved_zero (n st) : Cut id (signal (.moved n st 0) : Code p L κ _) (signal (.moved n st 0)) := by
  have := Cut.moved (κ := κ) (L := L) n st 0
  rwa [cutNamed_zero] at this
theorem stream_cut (v : Fin p.len → Fq) : (fun x => if Near p x then stream v x else 0) = stream (cutVec v) := by
  funext x
  unfold stream cutVec
  split_ifs <;> rfl
theorem getLastD_cut (l : List (Role p → ℕ → Fq)) : (l.map (cutNamed p)).getLastD 0 = cutNamed p (l.getLastD 0) := by
  rw [← cutNamed_zero (p := p), List.getLastD_map, cutNamed_zero]

variable (sees : Role p → Prop)
theorem cut_streams (r rid k a out) : Cut (cutNamed p) (streams sees r rid k a out : Code p L κ _) (streams sees r rid k a out) := by
  unfold streams
  split
  · refine Cut.eachOf (f := fun (f : ℕ → Fq) x => if Near p x then f x else 0) fun b => .ite (fun _ => ?_) fun _ => .pure (by funext x; simp)
    cases rid with
    | none => exact (Cut.links _).map stream_cut
    | some rid => exact (Cut.links _).map stream_cut
  · exact .pure cutNamed_zero
theorem cut_prepare {k : ℕ} (x : Links.Proc p L k) (d : Bool) :
    Cut cutLink (prepare sees x d : Code p L κ _) (prepare sees (cutLink x) d) := by
  unfold prepare
  cases d with
  | false =>
    simp only [Bool.false_eq_true, if_false, cutLink, cutProc, List.length_map]
    exact (cut_streams sees ..).bind fun nm => .pure (by simp only [cutLink, cutProc, List.map_append, List.map_cons, List.map_nil])
  | true =>
    simp only [if_true, cutLink, cutProc, List.length_map, List.map_eq_nil_iff]
    refine (cut_streams sees ..).bind fun nm => .ite (fun _ => ?_) fun _ =>
      .pure (by simp only [cutLink, cutProc, List.map_append, List.map_cons, List.map_nil])
    refine .ite (fun _ => (Cut.use _ _ _ _ _ rfl).seq fun _ => ?_) fun _ => (Cut.pure rfl).seq fun _ => ?_
    all_goals refine .ite (fun _ => (Cut.use _ _ _ _ _ rfl).seq fun _ => ?_) fun _ => (Cut.pure rfl).seq fun _ => ?_
    all_goals exact .pure (by simp only [cutLink, cutProc, List.map_append, List.map_cons, List.map_nil])
theorem cut_pad {Γ : Type} [AddCommGroup Γ] (j S) {read : Fin p.N → Bool → Code p L κ Γ} (hr : ∀ i b, Cut id (read i b) (read i b)) :
    Cut id (pad sees j S read) (pad sees j S read) := by
  unfold pad
  refine Cut.map (f := id) (Cut.each_id fun _ => ?_) fun _ => rfl
  refine .ite (fun _ => .ite (fun _ => hr _ _) fun _ => ?_) fun _ => .pure rfl
  exact Cut.map (f := id) (hr _ _) fun _ => rfl

theorem stepProc_map {k : ℕ} (g : α → β) (n j node echo sent last) (c : Plan k Fq α) (st : Step p) (x : Links.Proc p L k) :
    stepProc (κ := κ) sees n j node echo sent last (c.map id g) st x = stepProc sees n j node echo sent last c st x := by
  have e1 (v : List (Show Fq)) : v.map (Show.map id) = v := by
    induction v with
    | nil => rfl
    | cons a v ih => rw [List.map_cons, ih]; simp [Show.map]
  have e2 (v : List (Fq × ℕ)) : v.map (Prod.map id id) = v := by simp
  cases c <;> simp only [Plan.map, e1, e2] <;> cases st <;> rfl
/-- A step of a plan, on a process and on its cut. -/
theorem cut_step {k : ℕ} (n j node echo) {sent sent' : Links.Proc p L k → Deal.Count → List (List Fq)} (last) (c : Plan k Fq α)
    (st : Step p) (x : Links.Proc p L k) (hs : ∀ a b d, c = .deal a b d → ∀ y, sent y ⟨a, b⟩ = sent' (cutLink y) ⟨a, b⟩)
    (hc : ∀ v d, c = .show v d → ∀ i < v.length, (x.held x.core.view (takesIn x.core.view - 1)).2 (coversUsed x.core.view + i) =
      ((cutLink x).held x.core.view (takesIn x.core.view - 1)).2 (coversUsed x.core.view + i)) :
    Cut (fun r => (r.1, cutLink r.2)) (stepProc (κ := κ) sees n j node echo sent last c st x)
      (stepProc sees n j node echo sent' last c st (cutLink x)) := by
  have next (y : Links.Proc p L k) (i : Input k) : Cut cutLink
      (do let dg ← if i matches .coin _ then pure y.dg else Links.hash (node y.dg i)
          pure { y with core := { y.core with view := x.core.view ++ [i] }, dg } : Code p L κ (Links.Proc p L k))
      (do let dg ← if i matches .coin _ then pure (cutLink y).dg else Links.hash (node (cutLink y).dg i)
          pure { cutLink y with core := { (cutLink y).core with view := x.core.view ++ [i] }, dg }) :=
    .ite (fun _ => (Cut.pure rfl).seq fun _ => .pure rfl) fun _ => (Cut.hash _).seq fun _ => .pure rfl
  have tags (z : Text p) : Cut id
      (eachOf fun b : Role p => if b.isLeft ∧ b ≠ .inl j then tag x.core.run (.inl j) b z else pure 0 : Code p L κ (Role p → Key))
      (eachOf fun b : Role p => if b.isLeft ∧ b ≠ .inl j then tag x.core.run (.inl j) b z else pure 0) :=
    Cut.eachOf_id fun _ => .ite (fun _ => Cut.tag ..) fun _ => .pure rfl
  have moved (y : Links.Proc p L k) : Cut (fun r : Sent p × Links.Proc p L k => (r.1, cutLink r.2))
      ((fun _ => (([], 0), y)) <$> (signal (.moved n st 0) : Code p L κ _)) ((fun _ => (([], 0), cutLink y)) <$> signal (.moved n st 0)) :=
    (moved_zero n st).map fun _ => rfl
  unfold stepProc
  refine .ite (P := x.core.halted = true) (fun _ => .pure rfl) fun _ => ?_
  cases st <;> cases c <;> try exact .pure rfl
  case deal.deal a b d =>
    refine (cut_prepare sees x true).bind fun y => ?_
    rw [← hs a b d rfl y]
    refine Cut.seq (by rw [show (cutLink y).core.dealNamed = y.core.dealNamed.map (cutNamed p) from rfl, getLastD_cut]; exact Cut.values ..)
      fun v => (next { y with core := { y.core with counts := y.core.counts ++ [⟨a, b⟩] } } .dealt).bind fun _ => .pure rfl
  case take.take got d =>
    refine (cut_prepare sees x false).bind fun y =>
      (next { y with core := { y.core with got := y.core.got ++ [got] } } .taken).bind fun z => ?_
    rw [show (cutLink y).core.takeNamed = y.core.takeNamed.map (cutNamed p) from rfl, getLastD_cut]
    exact (Cut.moved ..).map fun _ => rfl
  case send.show v d =>
    have e : (v.mapIdx fun i y => y.value - (x.held x.core.view (takesIn x.core.view - 1)).2 (coversUsed x.core.view + i)) =
        v.mapIdx fun i y => y.value - ((cutLink x).held x.core.view (takesIn x.core.view - 1)).2 (coversUsed x.core.view + i) :=
      List.mapIdx_eq_mapIdx_iff.2 fun i hi => by rw [hc v d rfl i hi]
    dsimp only
    rw [e]
    exact (values_zero ..).map fun _ => rfl
  case shown.show o v d => exact .ite (fun _ => (next x (.shown (o.map lanesOf))).bind moved) fun _ => (Cut.pure (f := cutLink) rfl).bind moved
  case echo.echo d => exact (values_zero ..).seq fun _ => (tags _).seq fun _ => .pure rfl
  case pass.echo τ d =>
    exact .ite (fun _ => (Cut.tested ..).seq fun _ => .ite (fun _ => (next x .echoed).bind moved) fun _ => .pure rfl) fun _ => .pure rfl
  case send.list v d => exact (values_zero ..).map fun _ => rfl
  case lists.list Ls v d =>
    exact (values_zero ..).seq fun _ => .ite (fun _ => (next x (.listed (polysOf p.M v.length Ls))).bind moved)
      fun _ => (Cut.pure (f := cutLink) rfl).bind moved
  case toss.coin t d => exact (Cut.ask _).seq fun r => (next x (.coin r)).bind moved
  case send.sealed v d =>
    exact (values_zero ..).seq fun _ => .ite (fun _ => (tags _).seq fun _ => .pure rfl) fun _ => .pure rfl
  case sealed.sealed Ls τ v d =>
    exact .ite (fun _ => (Cut.tested ..).seq fun _ => .ite (fun _ => (values_zero ..).seq fun _ =>
      .ite (fun _ => (next x (.sealed (polysOf p.M v.length Ls))).bind moved) fun _ => (Cut.pure (f := cutLink) rfl).bind moved)
        fun _ => .pure rfl) fun _ => .pure rfl
end GyreHelped.Links.Places
