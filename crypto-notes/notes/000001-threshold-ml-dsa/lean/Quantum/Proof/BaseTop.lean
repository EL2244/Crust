import Quantum.Proof.BaseLaw
import Quantum.Proof.BaseLive
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # UsualCaps, Shadow, Framed, BridgeCounts and Builds -/
noncomputable section
namespace Quantum
open Classical Common Matrix
variable {Q Q' G Z I α β σ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} {S : Regs}

theorem Once.plain {o : Q → Bool} {enc : (x : Q) → R x → β} {f : Prog Q R β} (u : Once o enc f) : Law.Plain o f 1 := by
  obtain ⟨x, hx, rfl⟩ := u
  exact ⟨hx, one_pos, fun _ => trivial⟩
theorem usualCaps : UsualCaps := fun _ _ _ _ _ _ _ _ _ _ u =>
  ⟨u.1, fun i => (u.2 i).mono (fun _ => Once.plain) le_rfl le_rfl le_rfl⟩
/-- The relay's player is alike the shadow of A.under W, for any routines under which the relay keeps its state. -/
theorem run_shadow (A : Attacker I Q R α) (W : Relay R RG) {o ok q d h} (i : I) (hA : (A.tree i).Caps o ok q d h)
    (hok : ∀ f, ok f → Stays W.answer f) : Alike (W.run (A.shadow i)) (aside W.ν ((A.under W).shadow i)) :=
  Alike.aside W.ν (shadow_serve (fun a _ => .ret a) hA hok A.start W.start)
theorem shadow_alike {A : Attacker I Q R α} {W : Relay R RG} {o a j k q d h}
    (hW : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer) (hA : A.Caps o j q d h) :
    (∀ i, Alike (W.run (A.shadow i)) (aside W.ν ((A.under W).shadow i))) ∧
    ∀ i, ((A.under W).tree i).Caps (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · (j * k)) q d 0 :=
  ⟨fun i => run_shadow A W i (hA.2 i) fun _ => stays_plain hW,
    fun i => caps_serve _ (hA.2 i) (fun _ s u => plain_served hW u s) _⟩
/-- The classical steps of a served tree are the host's code on the tree's classical steps. -/
theorem skel_served (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' β) (t : Tree S Q R α) (s : σ) :
    (t.serve h fin s).skel = (t.skel.serve h s).bind fun r => fin r.1 r.2 := by
  induction t generalizing s with
  | ret a => exact (skel_after _ _).trans (bind_ret _)
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih =>
    refine (skel_after _ _).trans ?_
    refine Eq.trans ?_ (Law.bind_assoc (h x s) (fun r => (k r.1).skel.serve h r.2) _).symm
    exact congrArg (Prog.bind (h x s)) (funext fun r => ih r.1 r.2)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o s)
  | layer l f k ih => exact ih s
theorem shadow_holds : Shadow := fun _ _ _ _ _ _ A W _ _ _ _ _ _ _ hW hA =>
  ⟨(shadow_alike hW hA).1, (shadow_alike hW hA).2, fun i => skel_served W.answer _ (A.tree i) W.start⟩
/-- A host that renames each call keeps the counts, where the marks agree and the last step makes no marked call. -/
theorem caps_rename {e : Q → Q'} {m : (x : Q) → R' (e x) → R x} {o : Q → Bool} {o' : Q' → Bool} (ho : ∀ x, o' (e x) = o x)
    {fin : α → Unit → Prog Q' R' β} (hf : ∀ a, Law.Calls o' (fin a ()) 0) {t : Tree S Q R α} {ok ok' q d n}
    (ht : t.Caps o ok q d n) (hok : ∀ f, ok f → ok' (Prod.fst <$> f.serve (fun x _ => .ask (e x) fun r => .ret (m x r, ())) ())) :
    (t.serve (fun x _ => .ask (e x) fun r => .ret (m x r, ())) fin ()).Caps o' ok' q d n := by
  induction t generalizing q d n with
  | ret a => exact caps_after.2 (Law.spends_of_calls (hf a) (Nat.zero_le _) fun _ _ _ => trivial)
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨ho x ▸ ht.1, fun r => ho x ▸ ih _ (ht.2 _)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨fun x => hok _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
theorem pointwise_rename {e : Q → Q'} {m : (x : Q) → R' (e x) → R x} {o : Q → Bool} {o' : Q' → Bool} (ho : ∀ x, o' (e x) = o x) :
    Law.Pointwise o o' 1 fun x (_ : Unit) => (.ask (e x) fun r => .ret (m x r, ()) : Prog Q' R' _) := fun x _ hx =>
  ⟨.ask (e x) fun r => .ret (m x r), ⟨(ho x).trans hx, one_pos, fun _ => trivial⟩, rfl⟩
theorem framed_shadow (A : Attacker I Q R α) : A.framed.shadow () = framed A.shadow :=
  congrArg (Prog.ask (R := Frame.Reply R I) Frame.start) (funext fun _ =>
    (shadow_serve_eq _ (every_true _ fun f => stays_unit f) A.start ()).symm)
/-- Framing keeps the counts for any predicate on routines that passes through the renaming of calls. -/
theorem framed_meets {A : Attacker I Q R α} {o ok ok' q d h} (hA : A.Meets o ok q d h)
    (hok : ∀ f, ok f → ok' (Prod.fst <$> f.serve (R' := Frame.Reply R I)
      (fun x _ => .ask (Frame.call (α := α) x) fun r => .ret (r, ())) ())) : A.framed.Meets (Frame.mark o) ok' q d h :=
  ⟨hA.1, fun _ => ⟨Nat.zero_le _, fun i => caps_rename (R' := Frame.Reply R I) (e := Frame.call) (m := fun _ r => r)
    (o' := Frame.mark o) (fin := fun a _ => .ask (.finish a) .ret) (fun _ => rfl) (fun _ => And.intro le_rfl fun _ => trivial)
    (hA.2 i) hok⟩⟩
theorem framed_holds : Framed := fun I _ _ R A o j _ _ _ => ⟨framed_shadow A, fun hA => framed_meets hA fun _ u =>
  (plain_served (pointwise_rename (R' := Frame.Reply R I) (o' := Frame.mark o) (e := Frame.call)
    (m := fun _ r => r) fun _ => rfl) u ()).mono (Nat.mul_one j).le⟩
theorem plain_fixSide {a : Q → Bool} (g : (z : Z) → V z) {f : Prog (Q ⊕ Z) (Two R V) β} {j : ℕ}
    (u : Law.Plain (Sum.elim a fun _ => true) f j) : Law.Plain a (fixSide g f) j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u.elim
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
    | inr z => exact (ih _ (u.2.2 (g z))).mono (Nat.sub_le ..)
theorem bridgeCounts : BridgeCounts :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ s v hW u => plain_fixSide v (plain_served hW u s), fun _ _ _ _ _ _ _ _ _ _ ht hc => caps_of_skel ht hc⟩
theorem Wrap.Ok.pointwise {K : Keeps R RG} {w : Wrap K I α β} {o a k} (hw : w.Ok o a k) :
    Law.Pointwise o (Sum.elim a fun _ => true) k w.host := fun x s hx => ⟨_, (hw s x hx).2, (hw s x hx).1⟩
theorem same_of_alike {p p' : Prog Q R α} (u : Alike p p') : Same p p' := fun _ h s => u.lawWith_eq h s
/-- The reduction's run is alike the shadow of A.wrap w, for any routines under which its host keeps the state. -/
theorem wrap_alike {K : Keeps R RG} (w : Wrap K I α β) (A : Attacker I Q R α) {p : I → Prog Q R α} {o ok q d h}
    (hA : A.Meets o ok q d h) (hok : ∀ f, ok f → Stays w.host f) (hp : ∀ i, Alike (p i) (A.shadow i)) :
    Alike (w.run p) (aside K.ν ((A.wrap w).shadow ())) := by
  refine Alike.aside K.ν ?_
  refine (congrArg (Alike _) (shadow_after w.first (fun y => (A.tree y.1).serve w.host w.last y.2) A.start)).mpr ?_
  exact Alike.bind_right _ fun y => (Alike.bind_left (Alike.serve_left (hp y.1) _ _) _).trans
    (shadow_serve w.last (hA.2 y.1) hok _ _)
theorem wrap_meets {K : Keeps R RG} (w : Wrap K I α β) {A : Attacker I Q R α} {o ok ok' q d h} (hA : A.Meets o ok q d h)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve w.host s)) : (A.wrap w).Meets (fun _ => false) ok' q d 0 :=
  ⟨hA.1, fun _ => caps_after_none fun y => caps_serve _ (hA.2 y.1) hok _⟩
theorem builds : Builds := fun _ _ _ _ _ _ _ _ w A _ _ _ _ _ _ _ _ hw hA hp =>
  ⟨same_of_alike (wrap_alike w A hA (fun _ => stays_plain hw.pointwise) hp),
    wrap_meets w hA fun _ s u => plain_served hw.pointwise u s,
    (skel_after _ _).trans (congrArg (Prog.bind w.first) (funext fun y => skel_served w.host w.last (A.tree y.1) y.2)),
    fun _ u => wrap_live hw hA hp u⟩
end Quantum
