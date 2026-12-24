import MoulinMajority.Sealed.Identify.Alone
import MoulinMajority.Sealed.Identify.Proof.AlonePads
import MoulinMajority.Sealed.Proof.World
/-! # The layer around one program is the coordinator beside cheaters with a state -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.One
open Classical Function Common Common.Threshold
variable {G : Setup} {V Q Q' α β σ κ : Type} {R : Q → Type} {R' : Q' → Type} {D : Form G V}

theorem rest_top (p : Prog Q R α) : Place.rest p (.top p) = p := by cases p <;> rfl
theorem rest_join (p : Prog Q R α) : ∀ u w, Place.rest p (Place.join p u w) = Place.rest (Place.rest p u) w := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => rintro (_ | y) w; exacts [rfl, ih y.1 y.2 w]
  | ask x k ih => rintro (_ | y) w; exacts [rfl, ih y.1 y.2 w]
theorem bind_via' {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q' R' α) (f : α → Prog Q' R' β) :
    (p >>= f).via g = p.via g >>= fun a => (f a).via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (congrArg (g x >>= ·) (funext ih)).trans (LawfulMonad.bind_assoc ..).symm
theorem serve_via' {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q') → Prog Q'' R'' (R' x)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) :
    ∀ s, (p.serve h s).via g = p.serve (fun x s => (h x s).via g) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact fun s => (bind_via' g (h x s) _).trans (congrArg (_ >>= ·) (funext fun r => ih r.1 r.2))

theorem bm {γ : Type} (f : α → β) (p : Prog Q R α) (g : β → Prog Q R γ) : (f <$> p) >>= g = p >>= fun a => g (f a) := bind_map_left ..
theorem mb {γ : Type} (f : β → γ) (p : Prog Q R α) (g : α → Prog Q R β) : f <$> (p >>= g) = p >>= fun a => f <$> g a := map_bind ..
theorem ba {γ : Type} (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) : (p >>= f) >>= g = p >>= fun a => f a >>= g := LawfulMonad.bind_assoc ..
theorem mv' {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q' R' α) (f : α → β) : (f <$> p).via g = f <$> p.via g := bind_via' g p _
theorem Pads.cast {p p' q q' : Prog Q R α} (h : Pads p' q') (e : p = p') (e' : q = q') : Pads p q := e ▸ e' ▸ h
abbrev Foe (D : Form G V) := Prog (Turn D) Turn.Reply (Answer G)
abbrev Moving (D : Form G V) := Prog (Threshold.Move (layered D)) Threshold.Move.Reply
/-- The cheaters run up to their next answer. -/
def seg (u : Sight G V) : (a : Foe D) → Moving D (Answer G × Place a)
  | .ret y => pure (y, ())
  | .draw q k => .draw q fun b => (fun y => (y.1, some ⟨b, y.2⟩)) <$> seg u (k b)
  | .ask (.inl x) k => forwards call (some u) x >>= fun r => (fun y => (y.1, some ⟨r, y.2⟩)) <$> seg u (k r)
  | .ask (.inr y) _ => pure (y, none)
def later' (u : Sight G V) : Foe D → Foe D | .ask (.inr _) k => k (some u) | a => a
def into (u : Sight G V) : (a : Foe D) → Place (later' u a) → Place a
  | .ask (.inr _) _, w => some ⟨some u, w⟩ | .ask (.inl _) _, w => w | .ret _, w => w | .draw .., w => w
theorem rest_into (u : Sight G V) (a : Foe D) (w) : Place.rest a (into u a w) = Place.rest (later' u a) w := by
  rcases a with _ | _ | ⟨_ | _, _⟩ <;> rfl
variable (A : Rogue D)
abbrev Spot := (z : Start D) × Option ((v : Option (Sight G V)) × Place (A (z, v)))
def cont : Spot A → Sight G V → Foe D
  | ⟨z, none⟩, u => A (z, some u)
  | ⟨_, some y⟩, u => later' u (y.2.rest _)
def onward : (s : Spot A) → (u : Sight G V) → Place (cont A s u) → Spot A
  | ⟨z, none⟩, u, w => ⟨z, some ⟨some u, w⟩⟩
  | ⟨z, some y⟩, u, w => ⟨z, some ⟨y.1, y.2.join _ (into u _ w)⟩⟩
theorem cont_onward (s u w u') : cont A (onward A s u w) u' = later' u' (Place.rest _ w) := by
  rcases s with ⟨z, _ | y⟩
  · rfl
  · exact congrArg (later' u') ((rest_join _ _ _).trans (rest_into u _ w))
theorem seg_apart (u : Sight G V) (a : Foe D) : Law.Calls (fun z => decide (u.1.Holds z)) (seg u a) 0 := by
  induction a with
  | ret y => trivial
  | draw q k ih => exact fun b _ => Law.calls_map.2 (ih b)
  | ask x k ih =>
    cases x with
    | inr y => trivial
    | inl x =>
      rw [seg, forwards]; split_ifs with e
      · obtain ⟨_, ⟨⟩, e⟩ := e
        exact ⟨by simp [e], fun r => Law.calls_map.2 (by simpa using ih r)⟩
      · exact Law.calls_map.2 (ih _)
def cheaters : Cheaters D := ⟨Spot A, fun z => ⟨z, none⟩, fun u s => (fun y => (y.1, onward A s u y.2)) <$> seg u (cont A s u),
  fun u _ => Law.calls_map.2 (seg_apart u _)⟩
theorem act_eq (s u a) (e : cont A s u = a) : ∃ g : Place a → Spot A, (∀ w u', cont A (g w) u' = later' u' (Place.rest a w)) ∧
    (cheaters A).act u s = (fun y => (y.1, g y.2)) <$> seg u a := by
  subst e; exact ⟨onward A s u, cont_onward A s u, rfl⟩

variable (mv : (x : Threshold.Move (layered D)) → Prog Q' R' x.Reply) (salt : Shot G → Prog Q' R' Dig) (H : Start D → CoordCode D κ)
/-- How the coordinator's calls are answered beside cheaters with a state. -/
def beside (B : Cheaters D) : (x : Threshold.Move (layered D) ⊕ Sight G V) → B.σ → Prog Q' R' (Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ)
  | .inl x, s => (·, s) <$> mv x
  | .inr u, s => (B.act u s).via mv >>= fun y => (·, y.2) <$> salting salt u y.1
abbrev Seat := (z : Start D) × Place (H z)
def Seat.rest (s : Seat H) : CoordCode D κ := s.2.rest _
def hosted : (x : Turn D) → Seat H → Prog Q' R' (x.Reply × Seat H)
  | .inl x, s => (·, s) <$> forwards mv (asks s.rest) x
  | .inr a, s => (fun u => (if (asks s.rest).isSome then asks (u.rest _) else none, ⟨s.1, s.2.join _ u⟩)) <$> resume mv salt a s.rest
def ending' (a : Answer G) (q : CoordCode D κ) : Prog Q' R' κ := q.via fun | .inl x => mv x | .inr u => salting salt u a
def leftRun (s : Seat H) (a : Foe D) : Prog Q' R' κ :=
  a.serve (hosted mv salt H) s >>= fun r => ending' mv salt r.1 r.2.rest
variable {H}
theorem hosted_eq (s : Seat H) (q) (e : s.rest = q) : ∃ g : Place q → Seat H, (∀ w, (g w).rest = Place.rest q w) ∧
    ∀ a, hosted mv salt H (.inr a) s = (fun u => (if (asks q).isSome then asks (u.rest _) else none, g u)) <$> resume mv salt a q := by
  subst e; exact ⟨fun u => ⟨s.1, s.2.join _ u⟩, rest_join _ _, fun _ => rfl⟩
theorem left_ask (s : Seat H) (x k) : leftRun mv salt H s (.ask x k) = hosted mv salt H x s >>= fun r => leftRun mv salt H r.2 (k r.1) :=
  LawfulMonad.bind_assoc ..
theorem left_done (y) (a : Foe D) : ∀ s : Seat H, s.rest = .ret y → Pads (leftRun mv salt H s a) (.ret y) := by
  induction a with
  | ret a => intro s e; show Pads (ending' mv salt a s.rest) _; rw [e]; exact .ret y
  | draw q k ih => exact fun s e => .more q fun b => ih b s e
  | ask x k ih =>
    intro s e; rw [left_ask]
    cases x with
    | inl x => rw [hosted, e, forwards, if_neg (by rintro ⟨_, ⟨⟩, _⟩)]; exact ih _ s e
    | inr a => obtain ⟨g, u, w⟩ := hosted_eq mv salt s _ e; rw [w]; exact ih _ _ (u _)
theorem passes_via (u x) : (forwards (D := D) call u x).via mv = forwards mv u x := by
  unfold forwards; split_ifs
  exacts [bind_pure (mv x), rfl]
/-- The coordinator waits for an answer, and the cheaters stand at a. -/
def rightRun (u : Sight G V) (k : Answer G → CoordCode D κ) (a : Foe D) (g : Place a → Spot A) : Prog Q' R' κ :=
  (seg u a).via mv >>= fun y => salting salt u y.1 >>= fun r => Prod.fst <$> (k r).serve (beside mv salt (cheaters A)) (g y.2)
theorem right_inl (x) (k : x.Reply → CoordCode D κ) (s) : Prod.fst <$> (Prog.ask (.inl x) k : CoordCode D κ).serve (beside mv salt (cheaters A)) s =
    mv x >>= fun r => Prod.fst <$> (k r).serve (beside mv salt (cheaters A)) s :=
  (congrArg (Prod.fst <$> ·) (bm (·, s) (mv x) fun r => (k r.1).serve (beside mv salt (cheaters A)) r.2)).trans (mb ..)
theorem right_inr (u) (k : Answer G → CoordCode D κ) (s a) (e : cont A s u = a) : ∃ g : Place a → Spot A, (∀ w u', cont A (g w) u' = later' u' (Place.rest a w)) ∧
    Prod.fst <$> (Prog.ask (.inr u) k : CoordCode D κ).serve (beside mv salt (cheaters A)) s = rightRun A mv salt u k a g := by
  obtain ⟨g, v, w⟩ := act_eq A s u a e
  refine ⟨g, v, ?_⟩
  show Prod.fst <$> (((((cheaters A).act u s).via mv >>= fun y => (·, y.2) <$> salting salt u y.1)) >>= fun r => (k r.1).serve (beside mv salt (cheaters A)) r.2) = _
  rw [w]
  refine (congrArg (fun p => Prod.fst <$> (p >>= _)) ((congrArg (· >>= _) (mv' mv (seg u a) fun y => (y.1, g y.2))).trans (bm ..))).trans ?_
  exact (congrArg (Prod.fst <$> ·) (ba ..)).trans ((mb ..).trans (congrArg _ (funext fun y => (congrArg (Prod.fst <$> ·) (bm ..)).trans (mb ..))))
theorem ended (a : Answer G) (q : CoordCode D κ) : ∀ s, (∀ u, cont A s u = .ret a) → Prod.fst <$> q.serve (beside mv salt (cheaters A)) s = ending' mv salt a q := by
  induction q with
  | ret y => exact fun _ _ => rfl
  | draw p k ih => exact fun s e => congrArg (Prog.draw p) (funext fun b => ih b s e)
  | ask x k ih =>
    intro s e
    cases x with
    | inl x => exact (right_inl A mv salt x k s).trans (congrArg (mv x >>= ·) (funext fun r => ih r s e))
    | inr u =>
      obtain ⟨g, v, w⟩ := right_inr A mv salt u k s _ (e u)
      exact w.trans (congrArg (salting salt u a >>= ·) (funext fun r => ih r _ (v ())))
theorem weave (q : CoordCode D κ) : ∀ (f : Place q → Seat H), (∀ w, (f w).rest = Place.rest q w) → ∀ s (K : Option (Sight G V) → Foe D),
    (∀ u, K (some u) = cont A s u) → Pads (upTo mv q >>= fun w => leftRun mv salt H (f w) (K (asks (Place.rest q w))))
      (Prod.fst <$> q.serve (beside mv salt (cheaters A)) s) := by
  induction q with
  | ret y => exact fun f hf _ _ _ => left_done mv salt y _ _ (hf ())
  | draw p k ih =>
    exact fun f hf s K hK => .draw p fun b => (ih b (fun w => f (some ⟨b, w⟩)) (fun w => hf _) s K hK).cast (bm ..) rfl
  | ask x k ih =>
    intro f hf s K hK
    cases x with
    | inl x =>
      exact (Pads.then (mv x) fun r => (ih r (fun w => f (some ⟨r, w⟩)) (fun w => hf _) s K hK).cast (bm ..) rfl).cast (ba ..) (right_inl A mv salt x k s)
    | inr u =>
      obtain ⟨g, v, w⟩ := right_inr A mv salt u k s _ rfl
      refine Pads.cast (p' := leftRun mv salt H (f none) (cont A s u)) ?_ (hK u ▸ rfl) w
      have e : (f none).rest = .ask (.inr u) k := hf none
      clear w
      generalize f none = t at e
      generalize cont A s u = a at g v
      induction a with
      | ret a =>
        refine Pads.cast (p' := ending' mv salt a (.ask (.inr u) k)) ?_ (e ▸ rfl) rfl
        exact Pads.then (salting salt u a) fun r => (Pads.refl _).cast rfl (ended A mv salt a (k r) _ (v ()))
      | draw p c ih' =>
        exact .draw p fun b => (ih' b (fun w => g (some ⟨b, w⟩)) fun w => v _).cast rfl ((congrArg (· >>= _) (mv' ..)).trans (bm ..))
      | ask x c ih' =>
        cases x with
        | inl x =>
          refine (Pads.then (forwards mv (some u) x) fun r => ih' r (fun w => g (some ⟨r, w⟩)) fun w => v _).cast ?_ ?_
          · refine (left_ask ..).trans ((bm ..).trans ?_); rw [e]; rfl
          · refine (congrArg (· >>= _) (bind_via' ..)).trans ((ba ..).trans ?_)
            rw [passes_via]
            exact congrArg _ (funext fun r => (congrArg (· >>= _) (mv' ..)).trans (bm ..))
        | inr a =>
          obtain ⟨g', u', w'⟩ := hosted_eq mv salt t _ e
          refine (Pads.then (salting salt u a) fun r => ih r (fun w => g' (some ⟨r, w⟩)) (fun w => u' _) (g none) c fun u'' => (v none u'').symm).cast ?_ rfl
          refine (left_ask ..).trans ?_
          rw [w']
          exact (bm ..).trans ((ba ..).trans (congrArg _ (funext fun r => bm ..)))
theorem alone_bind (p : Prog Q R α) (f : α → Prog Q R β) : alone (p >>= f) = alone p >>= fun a => alone (f a) := bind_via' ..
theorem alone_map (p : Prog Q R α) (f : α → β) : alone (f <$> p) = f <$> alone p := mv' ..
theorem alone_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s) : alone (p.serve h s) = p.serve (fun x s => alone (h x s)) s := serve_via' ..
theorem host_eq : (coordinating (D := D) mv salt H).host = fun x s => alone (hosted mv salt H x s) := by
  funext x s
  cases x with
  | inl x => exact (alone_map (forwards mv (asks (Seat.rest H s)) x) (·, s)).symm
  | inr a => rfl
theorem run_eq (z) : (coordinating mv salt H).run A z = upTo mv (H z) >>= fun w => leftRun mv salt H ⟨z, w⟩ (A (z, asks (w.rest _))) := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_alone _ _)
  rw [host_eq, alone_bind]
  refine Eq.trans (b := ((fun u => ((z, asks (u.rest _)), (⟨z, u⟩ : Seat H))) <$> alone (upTo mv (H z))) >>= fun y =>
    (A y.1).serve (fun x s => alone (hosted mv salt H x s)) y.2 >>= fun r => alone (ending' mv salt r.1 r.2.rest)) ?_ ((bm ..).trans (congrArg _ (funext fun w => ?_)))
  · rw [← alone_map]; rfl
  · rw [leftRun, alone_bind, alone_serve]
theorem run_pads (z) : Pads ((coordinating mv salt H).run A z) (Prod.fst <$> (H z).serve (beside mv salt (cheaters A)) ⟨z, none⟩) :=
  run_eq A mv salt z ▸ weave A mv salt _ (fun w => ⟨z, w⟩) (fun _ => rfl) ⟨z, none⟩ (fun v => A (z, v)) fun _ => rfl
end MoulinMajority.Sealed.Identify.One
