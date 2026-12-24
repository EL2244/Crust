import Graupel.Proof.Top.MirSignBase
/-! # Graupel: step W1 keeps the relation -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α β γ δ X : Type} {w w' : Under E T N C} {l : Seen E}

theorem yields_forEach {ev : Code E δ → X} {n : ℕ} {L : Fin n → Option β} {f : Fin n → β → Code E γ} {v : Fin n → β → γ}
    (h : ∀ k b, Yields ev (f k b) (v k b)) : Yields ev (forEach L f) fun k => (L k).map (v k) :=
  .each fun k => by cases L k; exacts [.pure _, (h _ _).map _]
section
variable {s : State E} {r : ℕ} {signers rid I msg t view x kept}
theorem step_sign (h : s.run r = .idle) (hb : s.batch rid = some (.ready t view x kept)) : step s r (.sign signers rid I msg) =
    if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then
      digest shake s.secrets.table.pk msg >>= fun μ => hash (.request view I μ) >>= fun view' =>
      gated s.secrets t.signers view' (fun a => (if a ∈ I then kept a else none).map (·.opener)) >>= fun y =>
      pure (.openers view' y.1 y.2, (s.put r (.opened t rid view' μ x fun a => if a ∈ I then kept a else none)).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a))
    else pure (.refused, s) := by simp only [step, h, hb]
theorem thin_sign (g) (h : s.run r = .idle) (hb : s.batch rid = some (.ready t view x kept)) :
    thin (T := T) (N := N) (C := C) F s g r (.sign signers rid I msg) =
    if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then
      own (digest shake s.secrets.table.pk msg) >>= fun μ => own (hash (.request view I μ)) >>= fun view' =>
      wide (.w1 (g.batch rid) I msg) >>= fun _ =>
      along (fun a => if a ∈ I then kept a else none) (fun a _ => wide (.opens (g.batch rid) a)) >>= fun o =>
      own (gated s.secrets t.signers view' o) >>= fun y =>
      pure (.openers view' y.1 y.2, (s.put r (.opened t rid view' μ x fun a => (if a ∈ I then kept a else none).map fun v =>
        { v with opener := (o a).getD 0 })).store rid (.ready t view x fun a => if a ∈ I then none else kept a), g)
    else pure (.refused, s, g) := by simp only [thin, h, hb]
theorem step_sign_no (h : s.run r = .idle) (no : ¬ s.Alive rid) : step s r (.sign signers rid I msg) = pure (.refused, s) := by
  rcases hb : s.batch rid with _ | _ | _ | _ <;> first | exact (no ⟨_, _, _, _, hb⟩).elim | simp only [step, h, hb]
theorem thin_sign_no (g) (h : s.run r = .idle) (no : ¬ s.Alive rid) :
    thin (T := T) (N := N) (C := C) F s g r (.sign signers rid I msg) = pure (.refused, s, g) := by
  rcases hb : s.batch rid with _ | _ | _ | _ <;> first | exact (no ⟨_, _, _, _, hb⟩).elim | simp only [thin, h, hb]
end
theorem near_marked (w : Under E T N C) (n j c m) : Near w (w.marked n j c m) n (· ∈ c.tries) := by
  refine ⟨⟨rfl, rfl, fun k ne => ⟨rfl, rfl, update_of_ne ne .., fun _ _ => rfl⟩, rfl, fun _ _ _ _ => rfl⟩, rfl, rfl,
    fun a no => ⟨⟨(congrFun (update_self ..) a).trans ?_, fun _ => rfl⟩, fun _ _ => rfl⟩⟩
  cases w.mem.tries n a <;> first | rfl | exact if_neg no
theorem tries_marked {n j c m a y z} (e : w.mem.tries n a = .fixed y z) (h : a ∈ c.tries) :
    (w.marked n j c m).mem.tries n a = .marked y c m := (congrFun (update_self ..) a).trans (by rw [e]; exact if_pos h)
namespace Ground
variable {G : Ground F T N C} {p : Secrets}
/-- The masked openers and the gate values, at the tables. -/
def gatedOf (G : Ground F T N C) (p : Secrets) (S : Finset Party) (view : Digest) (r : ByAttempt Opener) :
    ByAttempt Opener × ByParty Key :=
  let value (towards : Party → Party) : ByParty Key := fun j => (if j ∈ S.erase p.id then some () else none).map fun _ =>
    G.ans p (.prf j (.gate (min p.id j) (max p.id j) view (towards j)))
  (fun a => (r a).map fun o => xor o (G.ora (.gate view p.id
    (((List.finRange 128).filterMap (value fun _ => p.id)).foldl xor 0) a)), value id)
theorem Reads.gated {ev : Code E δ → X} (h : G.Reads p ev) (S view r) : Yields ev (Graupel.gated p S view r) (G.gatedOf p S view r) :=
  (yields_forEach fun j _ => h.gate j (min p.id j) (max p.id j) view p.id).bind
    ((yields_forEach fun j _ => h.gate j (min p.id j) (max p.id j) view j).bind
      ((yields_forEach fun a o => (h.oracle (.gate view p.id _ a)).map (xor o)).map _))
theorem Sim.last {x : Below (E := E) T N C} {y} {a : α} {P} (e : ∀ Y, G.low.ask x Y w = Y y (G.low.up w')) (h : P a l y w') :
    G.Sim p (Pure.pure a) (Graupel.wide x) l w P := fun X Y _ u => by
  rw [val_pure, val_wide, e]; exact u _ _ _ _ h

theorem sign_keeps (G : Ground F T N C) {s : State E} {r : ℕ} (h : s.run r = .idle) (signers rid I msg) :
    G.Keeps s r (.sign signers rid I msg) := by
  intro i g l w _ hi all mem _
  have h' : s.bare.run r = .idle := congrArg Run.bare h
  by_cases al : s.Alive rid
  swap
  · rw [step_sign_no h al, thin_sign_no g h' (mt (bare_alive s rid).1 al)]; exact .pure (.refuse all mem)
  obtain ⟨t, view, x, kept, hb⟩ := id al
  have hb' : s.bare.batch rid = some (.ready t view x fun a => (kept a).map Kept.bare) := congrArg (Option.map Batch.bare) hb
  rw [step_sign h hb, thin_sign g h' hb']
  simp only [Option.isSome_map]
  split_ifs with ok
  swap
  · exact .pure (.refuse all mem)
  obtain ⟨rfl, ne, full⟩ := ok
  obtain ⟨st, B, run, bt, reply, rfl, listed, waits⟩ := mem.batches rid _ hb
  obtain rfl := bt.2.1
  have sec : s.bare.secrets = { G.secrets i with share := 0 } := by rw [← mem.secrets]; rfl
  rw [mem.secrets, sec]
  refine .left (fun _ _ => (reads_left _).digest msg) (.hash fun _ => .right (gives_own (reads_ans.digest msg)) (.right (own_hash _) ?_))
  set n := g.batch (B.rid (links F T N C)) with hn
  let W : Wide.Content (setup E T N C) := ⟨B, x, I, G.mu msg⟩
  have fixed (a) (m : a ∈ I) : ∃ v, kept a = some v ∧ ∃ c, G.Waits w i t n a v c :=
    let ⟨v, e⟩ := Option.isSome_iff_exists.1 (full a m); ⟨v, e, waits a v e⟩
  refine .wide (w' := w.marked n i W msg) (Low.val_w1 msg all.e run ⟨ne, fun a m =>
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
    · obtain rfl : B.task = U := Option.some.inj ((congrArg Wide.Run.task (near.run.trans run)).symm.trans c)
      rw [bt.task]; exact has_le has
    · cases z; exact ⟨put_self .., by simp only [Dithered, same.1.2]; exact q2⟩
  obtain rfl : o = fun a => (if a ∈ I then kept a else none).map (·.opener) := funext fun a => (done a).1
  refine .left (fun _ _ => (reads_left _).gated _ _ _) (.right (gives_own (a := gated (G.secrets i) t.signers _ _) (reads_ans.gated _ _ _)) (.pure ?_))
  have near := first.trans within.1
  have sub' : l ⊆ l' := List.Subset.trans (List.subset_cons_self ..) sub
  have seat := mem.seat_live al.live
  refine ⟨rfl, ?_, all.touch near.touch (task_of_seat seat) sub' within.2.2, mem.sign all hb near sub' (fun a v m => ?_)
    (fun r' a _ c m => ?_) id (fun rid' a c => ⟨c.1, ?_⟩) (.inr ⟨⟨_, _, _, _, update_self ..⟩, W,
      ⟨st.2.1, bt.mono sub', reply, sub' listed, sub (List.mem_cons_self ..)⟩, rfl, rfl, rfl, fun a v m => ⟨?_, (done a).2 v m⟩⟩),
    all.frame near.touch seat, near.touch.next.le, fun e m => ?_⟩
  · rw [bare_store, bare_put]
    refine congrArg₂ (fun y z => (s.bare.put r (.opened t _ _ _ x y)).store _ (.ready t _ x z)) (funext fun a => ?_) (funext fun a => ?_)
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
    exacts [.inr ⟨rfl, t, msg, _, _, rfl, rfl, rfl, bt.mono sub', st.2.2.1⟩, .inl m]
end Ground
end Graupel.Mirror
