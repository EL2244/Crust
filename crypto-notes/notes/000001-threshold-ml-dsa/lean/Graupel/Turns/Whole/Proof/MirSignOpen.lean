import Graupel.Turns.Whole.Proof.MirSignBase
/-! Graupel with tokens: steps R1 and Approve keep the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α β γ δ X : Type} {w w' : Under E Z C} {l : Seen E}

section
variable {s : State E} {r : ℕ} {S rid I msg t view x kept}
theorem step_sign (h : s.run r = .idle) (hb : s.batch rid = some (.ready t view x kept)) : step Z s r (.opening S rid I msg) =
    if Z.Opens S t.signers I kept then
      old (digest shake s.secrets.table.pk msg) >>= fun μ => new (.hash (.request view I S μ)) >>= fun view' =>
      maskKeys s.secrets ⟨view', s.secrets.id, rid, t.signers, S, μ⟩ >>= fun keys =>
      among (t.signers.erase s.secrets.id) (fun j => gateValue s.secrets view' j j) >>= fun others =>
      each 56 (fun a => (if a ∈ I then kept a else none).elim (pure none) fun k =>
        (fun y => some (xor k.opener y)) <$> new (.mask ⟨⟨view', s.secrets.id, rid, t.signers, S, μ⟩, a, keys⟩)) >>= fun masked =>
      pure (.openers view' t.signers masked others, (s.put r (.opened t rid view' μ x fun a => if a ∈ I then kept a else none)).store
        rid (.ready t view x fun a => if a ∈ I then none else kept a))
    else pure (.refused, s) := by simp only [step, h, hb]
theorem thin_sign (g) (h : s.run r = .idle) (hb : s.batch rid = some (.ready t view x kept)) :
    thin (Z := Z) (C := C) F s g r (.opening S rid I msg) =
    if Z.Opens S t.signers I kept then
      own (old (digest shake s.secrets.table.pk msg)) >>= fun μ => own (new (.hash (.request view I S μ))) >>= fun view' =>
      wide (.w1 (g.batch rid) I S msg) >>= fun _ =>
      along (fun a => if a ∈ I then kept a else none) (fun a _ => wide (.opens (g.batch rid) a)) >>= fun o =>
      own (maskKeys s.secrets ⟨view', s.secrets.id, rid, t.signers, S, μ⟩) >>= fun keys =>
      own (among (t.signers.erase s.secrets.id) fun j => gateValue s.secrets view' j j) >>= fun others =>
      own (each 56 fun a => (o a).elim (pure none) fun y =>
        (fun m => some (xor y m)) <$> new (.mask ⟨⟨view', s.secrets.id, rid, t.signers, S, μ⟩, a, keys⟩)) >>= fun masked =>
      pure (.openers view' t.signers masked others, (s.put r (.opened t rid view' μ x fun a =>
        (if a ∈ I then kept a else none).map fun v => { v with opener := (o a).getD 0 })).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a), g)
    else pure (.refused, s, g) := by simp only [thin, h, hb]
theorem step_sign_no (h : s.run r = .idle) (no : ¬ s.Alive rid) : step Z s r (.opening S rid I msg) = pure (.refused, s) := by
  rcases hb : s.batch rid with _ | _ | _ | _ <;> first | exact (no ⟨_, _, _, _, hb⟩).elim | simp only [step, h, hb]
theorem thin_sign_no (g) (h : s.run r = .idle) (no : ¬ s.Alive rid) :
    thin (Z := Z) (C := C) F s g r (.opening S rid I msg) = pure (.refused, s, g) := by
  rcases hb : s.batch rid with _ | _ | _ | _ <;> first | exact (no ⟨_, _, _, _, hb⟩).elim | simp only [thin, h, hb]
theorem step_approval {D} : step Z s r (.approval S rid D msg) = if Z.Approves s.secrets.id S D then
      old (digest shake s.secrets.table.pk msg) >>= fun μ =>
      (fun v => (.approvals v, s)) <$> among D fun j => approvalValue s.secrets rid S μ j j
    else pure (.refused, s) := by cases h : s.run r <;> simp only [step, h]
theorem thin_approval {D} (g) : thin (Z := Z) (C := C) F s g r (.approval S rid D msg) = if Z.Approves s.secrets.id S D then
      own (old (digest shake s.secrets.table.pk msg) >>= fun μ =>
        (fun v => (.approvals v, s, g)) <$> among D fun j => approvalValue s.secrets rid S μ j j)
    else pure (.refused, s, g) := by cases h : s.run r <;> simp only [thin, h]
theorem opens_bare {A} : Z.Opens S A I (fun a => (kept a).map Kept.bare) ↔ Z.Opens S A I (kept : ByAttempt (Kept E)) := by
  simp only [Crew.Sizes.Opens, Option.isSome_map]
end
theorem yields_among {ev : Code E δ → X} {D : Finset Party} {f : Party → Code E Key} {v : Party → Key}
    (h : ∀ j, Yields ev (f j) (v j)) : Yields ev (among D f) fun j => if j ∈ D then some (v j) else none :=
  .each fun j => by split_ifs; exacts [(h j).map _, .pure _]
theorem near_marked (w : Under E Z C) (n j c m) : Near w (w.marked n j c m) n (· ∈ c.tries) := by
  refine ⟨⟨rfl, rfl, fun k ne => ⟨rfl, rfl, update_of_ne ne .., fun _ _ => rfl⟩, rfl, fun _ _ _ _ => rfl⟩, rfl, rfl,
    fun a no => ⟨⟨(congrFun (update_self ..) a).trans ?_, fun _ => rfl⟩, fun _ _ => rfl⟩⟩
  cases w.mem.tries n a <;> first | rfl | exact if_neg no
theorem tries_marked {n j c m a y z} (e : w.mem.tries n a = .fixed y z) (h : a ∈ c.tries) :
    (w.marked n j c m).mem.tries n a = .marked y c m := (congrFun (update_self ..) a).trans (by rw [e]; exact if_pos h)
namespace Ground
variable {G : Ground F Z C} {p : Secrets}
/-- The gate values of the parties of D, the approval values and the keys of the masks, at the tables. -/
def gates (G : Ground F Z C) (p : Secrets) (D : Finset Party) (view : Digest) (towards : Party → Party) : ByParty Key :=
  fun j => if j ∈ D then some (G.kept p j (.inl (.gate (min p.id j) (max p.id j) view (towards j)))) else none
def approvals (G : Ground F Z C) (p : Secrets) (D : Finset Party) (rid : Digest) (S : Finset Party) (μ : Bytes)
    (towards : Party → Party) : ByParty Key :=
  fun j => if j ∈ D then some (G.approval p j ⟨⟨min p.id j, max p.id j, p.handle, towards j⟩, rid, S, μ⟩) else none
def keysOf (G : Ground F Z C) (p : Secrets) (x : Crew.Session) : Key × Key :=
  (Crew.xorAll (G.gates p (x.crew.erase p.id) x.view fun _ => p.id),
    Crew.xorAll (G.approvals p (x.signers \ x.crew) x.rid x.signers x.μ fun _ => p.id))
section
variable {ev : Code E δ → X} (h : G.Masks p ev)
include h
theorem Masks.gates (D view) (towards : Party → Party) :
    Yields ev (among D fun j => gateValue p view j (towards j)) (G.gates p D view towards) :=
  yields_among fun j => h.gate j _ _ view (towards j)
theorem Masks.approvals (D rid S μ) (towards : Party → Party) :
    Yields ev (among D fun j => approvalValue p rid S μ j (towards j)) (G.approvals p D rid S μ towards) :=
  yields_among fun j => h.approval j _
theorem Masks.keys (x) : Yields ev (maskKeys p x) (G.keysOf p x) :=
  (h.gates _ _ fun _ => p.id).bind ((h.approvals _ _ _ _ fun _ => p.id).map _)
theorem Masks.masked (L : ByAttempt β) (f : β → Opener) (x keys) : Yields ev (each 56 fun a => (L a).elim (pure none) fun k =>
    (fun y => some (xor (f k) y)) <$> new (.mask ⟨x, a, keys⟩)) fun a =>
    ((L a).map f).map fun o => xor o (G.ora (.inr ⟨x, a, keys⟩)) :=
  .each fun a => by cases L a; exacts [.pure _, (h.mask _).map _]
end
theorem Sim.last {x : Below (E := E) Z C} {y} {a : α} {P} (e : ∀ Y, G.low.ask x Y w = Y y (G.low.up w')) (h : P a l y w') :
    G.Sim p (Pure.pure a) (Graupel.Turns.Whole.wide x) l w P := fun X Y _ u => by
  rw [val_pure, val_wide, e]; exact u _ _ _ _ h

theorem sign_keeps (G : Ground F Z C) {s : State E} {r : ℕ} (h : s.run r = .idle) (S rid I msg) :
    G.Keeps s r (.opening S rid I msg) := by
  intro i g l w _ hi all mem _
  have h' : (s.bare G.offset).run r = .idle := congrArg Run.bare h
  by_cases al : s.Alive rid
  swap
  · rw [step_sign_no h al, thin_sign_no g h' (mt (bare_alive s rid).1 al)]; exact .pure (.refuse all mem)
  obtain ⟨t, view, x, kept, hb⟩ := id al
  have hb' : (s.bare G.offset).batch rid = some (.ready t view x fun a => (kept a).map Kept.bare) := congrArg (Option.map Batch.bare) hb
  rw [step_sign h hb, thin_sign g h' hb']
  simp only [opens_bare]
  split_ifs with ok
  swap
  · exact .pure (.refuse all mem)
  obtain ⟨takes, within₀, ne, full⟩ := ok
  obtain ⟨st, B, run, bt, reply, rfl, listed, waits⟩ := mem.batches rid _ hb
  obtain rfl := bt.2.1
  have sec : (s.bare G.offset).secrets = { G.secrets i with share := 0 } := by rw [← mem.secrets]; rfl
  rw [mem.secrets, sec]
  refine .left (gives_old fun _ _ => (reads_plain _).digest msg) (.named fun _ => .right (own_old (reads_basic.digest msg))
    (.right (own_named _) ?_))
  set n := g.batch (B.rid (links F Z C)) with hn
  let W : Wide.Tokens.Content (setup E Z C) := ⟨B, x, I, S, G.mu msg⟩
  have fixed (a) (m : a ∈ I) : ∃ v, kept a = some v ∧ ∃ c, G.Waits w i t n a v c :=
    let ⟨v, e⟩ := Option.isSome_iff_exists.1 (full a m); ⟨v, e, waits a v e⟩
  refine .wide (w' := w.marked n i W msg) (Low.val_w1 S msg all.e run ⟨ne, fun a m =>
    let ⟨_, _, _, q⟩ := fixed a m; ⟨_, _, q.1⟩⟩) ?_
  have first := near_marked w n i W msg
  refine .skip (c := each 56 fun _ => Pure.pure ()) (fun _ _ => .each (w := fun _ => ()) fun _ => .pure _)
    ((Sim.tries n (· ∈ I) (fun a _ y u => y = (if a ∈ I then kept a else none).map (·.opener) ∧ ∀ v ∈ (if a ∈ I then kept a else none),
      u.mem.tries n a = .opened (G.attempt i t n a v.block) W ∧ G.Dithered u i t n a v false)
      (fun a _ _ _ _ e q => ⟨q.1, fun v m => ⟨e.1.trans (q.2 v m).1, (q.2 v m).2.keep e⟩⟩) fun a l' u _ near => ?_).bind
      fun _ l' o u ⟨sub, within, done⟩ => ?_)
  · beta_reduce
    by_cases m : a ∈ I
    swap
    · rw [if_neg m, if_neg m]; exact .pure ⟨.refl, rfl, nofun⟩
    obtain ⟨v, e, c, q1, q2, has, k, hk, lot⟩ := fixed a m
    have same := near.same a (not_not.2 rfl)
    rw [if_pos m, if_pos m, e]
    refine .last (Low.val_open (same.1.1.trans (tries_marked q1 m)) hk ((same.2 k hk).trans lot)) ⟨.one (A := (· ∈ I)) m rfl (fun _ _ _ _ => rfl)
      (fun k' no => setAt_ne _ (fun z : k' = k => no (z ▸ hk)) _) (fun U c => ?_) fun _ => .inl, rfl, fun v' z => ?_⟩
    · obtain rfl : B.task = U := Option.some.inj ((congrArg Wide.Tokens.Run.task (near.run.trans run)).symm.trans c)
      rw [bt.task]; exact has_le has
    · cases z; exact ⟨put_self .., by simp only [Dithered, same.1.2]; exact q2⟩
  obtain rfl : o = fun a => (if a ∈ I then kept a else none).map (·.opener) := funext fun a => (done a).1
  refine .left (fun _ _ => (masks_left _).keys _) (.left (fun _ _ => (masks_left _).gates _ _ id)
    (.left (fun _ _ => (masks_left _).masked _ _ _ _) ?_))
  refine .right (gives_own (a := maskKeys (G.secrets i) _) (masks_ans.keys _)) (.right (gives_own
    (a := among _ fun j => gateValue (G.secrets i) _ j (id j)) (masks_ans.gates _ _ id))
    (.right (gives_own (masks_ans.masked _ id _ _)) (.pure ?_)))
  have near := first.trans within.1
  have sub' : l ⊆ l' := List.Subset.trans (List.subset_cons_self ..) sub
  have seat := mem.seat_live al.live
  have wave : G.Waved l' i t (B.rid (links F Z C)) W := ⟨st.2.1, bt.mono sub', reply, sub' listed, sub (List.mem_cons_self ..)⟩
  refine ⟨by simp only [Option.map_id_fun, id], ?_, all.touch near.touch (task_of_seat seat) sub' within.2.2, mem.sign all hb near sub' (fun a v m => ?_)
    (fun r' a _ c m => ?_) id (fun rid' a c => ⟨c.1, ?_⟩) (.inr ⟨⟨_, _, _, _, update_self ..⟩, W,
      wave, rfl, rfl, rfl, fun a v m => ⟨?_, (done a).2 v m⟩⟩),
    all.frame near.touch seat, near.touch.next.le, fun e m => ?_⟩
  · rw [bare_store, bare_put]
    refine congrArg₂ (fun y z => ((s.bare G.offset).put r (.opened t _ _ _ x y)).store _ (.ready t _ x z)) (funext fun a => ?_) (funext fun a => ?_)
    · beta_reduce; split_ifs
      · cases kept a <;> rfl
      · rfl
    · beta_reduce; split_ifs <;> rfl
  · by_cases c : a ∈ I
    · rw [if_pos c] at m; cases m
    · rw [if_neg c] at m; exact ⟨m, c⟩
  · have := full a m; rw [mem.held_not hb c] at this; cases this
  · by_contra no; have := c.2; beta_reduce at this; rw [if_neg (show a ∉ I from no)] at this; cases this
  · beta_reduce at m
    by_cases c : a ∈ I
    · rw [if_pos c] at m; obtain ⟨_, q⟩ := waits a v m; exact q.2.2.1
    · rw [if_neg c] at m; cases m
  · rw [within.2.1] at m
    rcases List.mem_cons.1 m with rfl | m
    exacts [.inr ⟨rfl, t, msg, _, _, rfl, rfl, rfl, bt.mono sub', st.2.2.1, wave, takes, within₀⟩, .inl m]
theorem approval_keeps (G : Ground F Z C) (s : State E) (r : ℕ) (S rid D msg) : G.Keeps s r (.approval S rid D msg) := by
  intro i g l w _ hi all mem _
  have sec : (s.bare G.offset).secrets = { G.secrets i with share := 0 } := by rw [← mem.secrets]; rfl
  rw [step_approval, thin_approval, mem.secrets, sec]
  dsimp only
  split_ifs
  swap
  · exact .pure (.refuse all mem)
  refine .left (gives_old fun _ _ => (reads_plain _).digest msg) (.given (fun _ _ => ((masks_left _).approvals _ _ _ _ id).map _) ?_)
  exact bind_pure (own _) ▸ Sim.right (k := Pure.pure) (gives_own ((yields_old (reads_basic.digest msg)).bind
    ((masks_ans.approvals D rid S _ id).map _))) (.pure (.refuse all mem))
end Ground
end Graupel.Turns.Whole.Mirror
