import Graupel.Keygen.Joins.Proof.Sides.Passing
import Common.Hops.Proof.LawComp
/-! # The layers above the stores read no table -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Function Common Common.Threshold
open Common (Layer)
open Strong
open AfterKeygen (playing picking Seated seated view)
section
variable {I I' I'' Q Q' Q'' β β' β'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
/-- The layer gives one program on the inputs i and i', for programs that agree on inputs with P. -/
def Same (S : Layer I R β I' R' β') (i i' : I') (P : I → I → Prop) : Prop :=
  ∀ A A' : I → Prog Q R β, (∀ y y', P y y' → A y = A' y') → S.run A i = S.run A' i'
theorem Same.comp {S : Layer I R β I' R' β'} {S' : Layer I' R' β' I'' R'' β''} {i i' P P'} (h' : Same S' i i' P')
    (h : ∀ j j', P' j j' → Same S j j' P) : Same (S.comp S') i i' P := fun A A' e => by
  rw [Hop.composes, Hop.composes]; exact h' _ _ fun j j' p => h j j' p A A' e
theorem along {σ : Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {l : β → σ → Prog Q' R' β'} (φ : σ → σ)
    (step : ∀ x s, h x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (last : ∀ a s, l a (φ s) = l a s) (p : Prog Q R β) (s : σ) :
    (p.serve h (φ s) >>= fun r => l r.1 r.2) = p.serve h s >>= fun r => l r.1 r.2 := by
  induction p generalizing s with
  | ret a => exact last a s
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show ((h x (φ s) >>= fun r => (k r.1).serve h r.2) >>= _) = (h x s >>= fun r => (k r.1).serve h r.2) >>= _
    rw [step, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    exact bind_congr fun r => ih r.1 r.2
theorem ite_along {c : Prop} [Decidable c] {f : β → β'} {p p' : Prog Q R β'} {q q' : Prog Q R β} (a : p = f <$> q) (b : p' = f <$> q') :
    (if c then p else p') = f <$> if c then q else q' := by split_ifs; exacts [a, b]
theorem map_along {δ δ' : Type} {p p' : Prog Q R β} {u : β → β} {f : β → δ} {g : β → δ'} {v : δ' → δ} (e : p' = u <$> p)
    (h : ∀ a, f (u a) = v (g a)) : f <$> p' = v <$> g <$> p := by
  rw [e, Functor.map_map, Functor.map_map]; exact congrArg (· <$> p) (funext h)
/-- The layer answers alike on the states s and φ s. -/
def Along (S : Layer I R β I' R' β') (φ : S.σ → S.σ) : Prop :=
  (∀ x s, S.host x (φ s) = (fun r => (r.1, φ r.2)) <$> S.host x s) ∧ ∀ a s, S.last a (φ s) = S.last a s
variable {S : Layer I R β I' R' β'} {φ : S.σ → S.σ}
theorem Along.wider (h : Along S φ) (D : Type) : Along (Tamper.wider S D) φ :=
  ⟨fun x s => (congrArg (Prog.via _) (h.1 x s)).trans (via_map ..), fun a s => congrArg (Prog.via _) (h.2 a s)⟩
theorem Along.late {D : Type} (h : Along S φ) (o no lost) {move : D → S.σ → _} (m : ∀ d s, move d (φ s) = (fun r => (r.1, φ r.2)) <$> move d s) :
    Along (Tamper.late S o no lost move) fun s => (s.1, φ s.2) := by
  refine ⟨?_, ?_⟩
  · rintro (x | d) s
    · exact ite_along (map_along (h.1 x s.2) fun _ => rfl) rfl
    · exact ite_along rfl (map_along (m d s.2) fun _ => rfl)
  · rintro a ⟨_ | b, s⟩
    · rfl
    · exact congrArg (fun p => (if b then · else lost) <$> p) (h.2 a s)
theorem Along.drawn {D τ ρ : Type} (h : Along S φ) (o no) (first : I'' → _) {move : D → τ → S.σ → Prog _ _ (ρ × _)}
    (m : ∀ d t s, move d t (φ s) = (fun r => (r.1, φ r.2)) <$> move d t s) :
    Along (IdealKeygen.drawn S o no first move) fun s => (s.1, φ s.2) := by
  refine ⟨?_, fun a s => h.2 a s.2⟩
  rintro (x | d) ⟨t, s⟩
  · exact ite_along (map_along (h.1 x s) fun _ => rfl) rfl
  · cases t with
    | none => rfl
    | some t => exact map_along (m d t s) fun _ => rfl
end
variable {E : Evaluator} {L : Line} {kem : Kem} {Z α β : Type} {γ : Key → kem.CT → Z → Key} {F : Prims E L (kem.showing γ).CT}
  (C : Finset (Seat L))

/-! ## Logs -/
def stripped (w : Log (scheme F)) : Log (scheme F) := ⟨(w.pub.1, bare w.pub.2), w.events⟩
section
variable (w : Log (scheme F))
theorem reach_bare : (model F).Reach (stripped w) = (model F).Reach w := by
  funext b h₀ h
  refine propext ⟨fun m => ?_, fun m => ?_⟩ <;> induction m with
  | first => exact .first
  | next _ a ih => exact .next ih a
theorem line_bare : (model F).Line (stripped w) = (model F).Line w := by
  funext b h₀ h
  refine propext ⟨fun m => ?_, fun m => ?_⟩ <;> induction m with
  | first => exact .first
  | next _ a n k ih => exact .next ih a n k
theorem protects_bare : (model F).Protects (stripped w) = (model F).Protects w := by
  funext b h
  simp only [Model.Protects, reach_bare]; rfl
end
def players' (p : Players F) : Players F := { p with log := stripped p.log }
theorem plain_bare (P f) (p : Players F) (l) : Release.verdict F P f (players' p) l = Release.verdict F P f p l := by
  have : Release.Unsigned F l (stripped p.log) f = Release.Unsigned F l p.log f := by
    simp only [Release.Unsigned, Model.New, line_bare]; rfl
  simp only [Release.verdict, players', Model.valid, protects_bare, this]; rfl
theorem points_bare (P f) (p : Players F) (l) : Strong.verdict F P f (players' p) l = Strong.verdict F P f p l := by
  have : picked l (stripped p.log) f.origin f.msg = picked l p.log f.origin f.msg := by
    unfold picked; rw [line_bare]; rfl
  simp only [Strong.verdict, beyond, players', this, protects_bare]; rfl
theorem host_bare (x : Move (scheme F)) (p : Players F) : (players F C fun _ _ => pure ()).host x (players' p) =
    (fun r => (r.1, players' r.2)) <$> (players F C fun _ _ => pure ()).host x p := by
  cases x with
  | oracle z => rfl
  | corrupt i => rfl
  | ideal _ x => exact x.elim
  | step i run x =>
    exact (if_congr (show Allowed F (stripped p.log) i run x ↔ Allowed F p.log i run x from Iff.rfl) rfl rfl).trans
      (ite_along (map_along (id_map _).symm fun _ => rfl) rfl)

/-! ## The players -/
variable (F) in
def seats (s : Σ g, Seated F g) : Σ g, Seated F g := ⟨s.1, ((bare s.2.1.1.1, s.2.1.1.2), s.2.1.2), players' s.2.2.1, s.2.2.2⟩
variable (F) in
/-- The view with no tables. -/
def unseen (y : Given F) : Given F := ((y.1.1, bare y.1.2), fun s => (y.2 s).map fun u => (u.1, u.2.1, bare u.2.2))
section
variable {fin : ∀ g, Forgery (types L (kem.showing γ).EK) → Players (F.naming g) → List (Release.Entry L) → Prog Oracles Oracles.Ans β}
  (h : ∀ g f p l, fin g f (players' p) l = fin g f p l)
include h
theorem along_recording (test) : Along (AfterKeygen.recording F C fin test) (seats F) := by
  refine ⟨fun x ⟨g, s⟩ => ?_, fun a ⟨g, s⟩ => congrArg (Prog.via _) (h g a s.2.1 s.2.2)⟩
  let u (r : x.Reply × Seated F g) : x.Reply × Seated F g := (r.1, ((bare r.2.1.1.1, r.2.1.1.2), r.2.1.2), players' r.2.2.1, r.2.2.2)
  refine map_along (u := u) ?_ fun _ => rfl
  cases x with
  | ideal _ x => exact x.elim
  | oracle z => exact map_along (host_bare (F := F.naming g) C (.oracle z) s.2.1) fun _ => rfl
  | corrupt i => exact map_along (host_bare (F := F.naming g) C (.corrupt i) s.2.1) fun _ => rfl
  | step i r x => exact map_along (host_bare (F := F.naming g) C (.step i r x) s.2.1) fun _ => rfl
theorem along_playing (lost : β) (test) : Along (playing F C fin lost test) fun s => (s.1, s.2.1, seats F s.2.2) :=
  (((along_recording C h test).wider _).late _ _ _ fun _ _ => rfl).drawn _ _ _ fun _ _ _ => rfl
omit h in
theorem first_playing (lost : β) (test) (k : Issued L (kem.showing γ)) : (playing F C fin lost test).first k =
    (fun y => (view F k y.1.table y.2, some (), none, seated F C k y.1 y.2 (AfterKeygen.title none y.1.table))) <$>
      ((AfterKeygen.dealing L).via fun z => call (Sum.inr (Sum.inl z))).via Tamper.widen := by
  refine (Functor.map_map ..).trans ((Functor.map_map ..).trans ((congrArg _ (via_map ..)).trans ((Functor.map_map ..).trans rfl)))
theorem same_playing (lost : β) (test) (k : Issued L (kem.showing γ)) :
    Same (playing F C fin lost test) k (bare k.1, k.2) fun y y' => y.1.2 = k.1 ∧ y' = unseen F y := fun A A' e => by
  have a := along_playing C h lost test
  unfold Layer.run
  rw [first_playing C, first_playing C]
  refine congrArg (aside _) ((bind_map_left ..).trans (Eq.trans (bind_congr fun y => ?_) (bind_map_left ..).symm))
  have v : view F (bare k.1, k.2) y.1.table y.2 = unseen F (view F k y.1.table y.2) :=
    Prod.ext rfl (funext fun s => by
      show (k.2 s).map _ = ((k.2 s).map _).map _
      cases k.2 s <;> rfl)
  dsimp only
  rw [v, ← e _ (unseen F (view F k y.1.table y.2)) ⟨rfl, rfl⟩]
  exact (along _ a.1 a.2 _ (some (), none, seated F C k y.1 y.2 _)).symm
end
theorem same_picking (α : Type) (k k' : Issued L (kem.showing γ)) : Same (picking F C α) k k' fun y y' => y = k ∧ y' = k' :=
  fun _ _ e => congrArg (fun p => aside _ (Prog.serve (picking F C α).host p (fun _ => none) >>= fun r => (picking F C α).last r.1 r.2))
    (e k k' ⟨rfl, rfl⟩)
theorem same_passOn {Q : Type} {R : Q → Type} (last : α → PK → Prog Q R β) (y : Given F) :
    Same (passOn F last) y (unseen F y) fun z z' => z = y ∧ z' = unseen F y :=
  fun _ _ e => congrArg (fun p => aside _ (Prog.serve (passOn F last).host p y.1.1.pk >>= fun r => (passOn F last).last r.1 r.2))
    (e _ _ ⟨rfl, rfl⟩)

/-! ## The claim -/
theorem unseen_twice (y : Given F) : unseen F (unseen F y) = unseen F y :=
  Prod.ext rfl (funext fun s => by
    show ((y.2 s).map _).map _ = (y.2 s).map _
    cases y.2 s <;> rfl)
theorem reads_of {S : Layer (Given F) (AfterKeygen.Reply F) α (Issued L (kem.showing γ)) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool}
    (h : ∀ k : Issued L (kem.showing γ), Same S k (bare k.1, k.2) fun y y' => y.1.2 = k.1 ∧ y' = unseen F y) (A : Asking F α) :
    Reads C (S.run (answered A)) ((passing S).run (blind A)) := fun k => by
  refine Eq.trans ?_ ((passing_via S (fun y : Side L kem Z => pure ((k.1 y.1).2 y.2.1 y.2.2)) (blind A) _).symm.trans
    (congrArg (Prog.via · _) (funext fun y => by rcases y with x | ⟨s, c, z⟩ <;> rfl)))
  refine h (issued C k) _ _ ?_
  rintro y _ ⟨a, rfl⟩
  have b : blind A (unseen F y) = blind A y := congrArg A (unseen_twice y)
  rw [b, answered]
  refine congrArg (Prog.via · _) (funext fun x => ?_)
  rcases x with x | ⟨s, c, z⟩
  · rfl
  · exact congrArg (fun e : Seat L → (kem.showing γ).EK => pure ((e s).2 c z)) a
theorem tables : Tables := fun E L kem Z γ F C => by
  have stores {fin : ∀ g, Forgery (types L (kem.showing γ).EK) → Players (F.naming g) → List (Release.Entry L) → Prog Oracles Oracles.Ans Bool}
      (h : ∀ g f p l, fin g f (players' p) l = fin g f p l) (test) (k : Issued L (kem.showing γ)) :
      Same ((playing F C fin false test).comp (picking F C Bool)) k (bare k.1, k.2) fun y y' => y.1.2 = k.1 ∧ y' = unseen F y :=
    (same_picking C Bool k _).comp (by rintro _ _ ⟨rfl, rfl⟩; exact same_playing C h false test _)
  refine ⟨fun A => reads_of C (fun k => stores (fun _ _ _ _ => plain_bare ..) _ k) A, fun n A => reads_of C (fun k => ?_) A⟩
  refine (stores (fun _ _ _ _ => points_bare ..) _ k).comp ?_
  rintro y _ ⟨a, rfl⟩
  refine (same_passOn _ y).comp ?_
  rintro _ _ ⟨rfl, rfl⟩ A A' e
  exact same_passOn _ _ A A' (by rintro _ _ ⟨rfl, rfl⟩; exact e _ _ ⟨a, rfl⟩)
end Graupel.Reshare.Joins.Sides
