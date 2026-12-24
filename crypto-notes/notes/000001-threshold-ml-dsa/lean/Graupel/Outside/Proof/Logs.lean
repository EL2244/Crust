import Graupel.Outside.Statement.Claim
/-! Logs of two games that read alike -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Function Common Common.Threshold Form

section General
variable {τ : Types} {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}
/-- Two logs on which the notions read the same facts. -/
structure Alike (M : Model S) (M' : Model S') (w : Log S) (w' : Log S') : Prop where
  card : S.card w.pub = S'.card w'.pub
  given : S.given w.pub = S'.given w'.pub
  echo : S.echo = S'.echo
  tolerates : M.tolerates = M'.tolerates
  mobile : M.mobile = M'.mobile
  corrupt : w.Corrupt = w'.Corrupt
  started : w.Started = w'.Started
  noted : w.Noted = w'.Noted
variable {M : Model S} {M' : Model S'} {w : Log S} {w' : Log S'} (h : Alike M M' w w')
theorem Alike.symm (h : Alike M M' w w') : Alike M' M w' w :=
  ⟨h.card.symm, h.given.symm, h.echo.symm, h.tolerates.symm, h.mobile.symm, h.corrupt.symm, h.started.symm, h.noted.symm⟩
theorem Alike.party (h : Alike M M' w w') : w.Party = w'.Party := by funext c P; unfold Log.Party; rw [h.card]
theorem Alike.honest (h : Alike M M' w w') : M.Honest w = M'.Honest w' := by
  funext a c; unfold Model.Honest; rw [h.party, h.corrupt, h.mobile, h.noted]
theorem Alike.enough (h : Alike M M' w w') : M.Enough w = M'.Enough w' := by funext a P; unfold Model.Enough; rw [h.honest]
theorem Alike.fit (h : Alike M M' w w') : M.Fit w = M'.Fit w' := by funext a; unfold Model.Fit; rw [h.honest, h.tolerates]
theorem Alike.born (h : Alike M M' w w') : w.Born = w'.Born := by
  funext a; unfold Log.Born; rw [h.given, h.party, h.started, h.noted]
theorem Alike.agreed (h : Alike M M' w w') : M.Agreed w = M'.Agreed w' := by
  funext s a n; unfold Model.Agreed; rw [h.party, h.started, h.enough]
theorem Alike.reach (h : Alike M M' w w') {s a b} (r : M.Reach w s a b) : M'.Reach w' s a b := by
  induction r with
  | first => exact .first
  | next _ e ih => exact .next ih (h.agreed ▸ e)
theorem Alike.line (h : Alike M M' w w') {s a b} (r : M.Line w s a b) : M'.Line w' s a b := by
  induction r with
  | first => exact .first
  | next _ e m p ih => exact .next ih (h.agreed ▸ e) m (by rw [← h.party, ← h.started, ← h.noted]; exact p)
theorem Alike.protects (h : Alike M M' w w') {s a} (p : M.Protects w s a) : M'.Protects w' s a :=
  ⟨h.born ▸ p.1, fun b r => h.fit ▸ p.2 b (h.symm.reach r)⟩
theorem Alike.released (h : Alike M M' w w') : w.Released = w'.Released := by
  funext y c r; unfold Log.Released; rw [h.party, h.started, h.noted]
theorem Alike.trivial (h : Alike M M' w w') : M.Trivial w = M'.Trivial w' := by
  funext did e a m; unfold Model.Trivial Log.Answered Log.Echoed
  rw [h.honest, h.enough, h.released, h.echo, h.party, h.noted]
theorem Alike.new (h : Alike M M' w w') {did e l f} (n : M.New w did e l f) : M'.New w' did e l f :=
  fun a r => h.trivial ▸ n a (h.symm.line r)
theorem forall₂_left {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {a} (m : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases m
  | cons r _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · exact (ih m).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
end General

variable {Λ : Form} {D : Finset Member} {x : Λ.W.Entries}
/-- B hands on the input without the added fields, or another message where the step fails. -/
def Handed (c : Command types ⊕ Input × Λ.Added) (c' : Command types ⊕ Input) (o : Output) : Prop :=
  c.map id Prod.fst = c' ∨ c.isRight ∧ c'.isRight ∧ (o = .dropped ∨ o = .refused)
def SameEvent : Event (Λ.scheme D) → Event (Graupel.scheme (Λ.named x) Λ.T Λ.N) → Prop
  | .step i r c o n, .step i' r' c' o' n' => i = i' ∧ r = r' ∧ o = o' ∧ n = n' ∧ Handed c c' o
  | .corrupt i, .corrupt i' => i = i'
  | _, _ => False
structure SameLog (w : Log (Λ.scheme D)) (w' : Log (Graupel.scheme (Λ.named x) Λ.T Λ.N)) : Prop where
  (pub : w.pub = w'.pub) (events : List.Forall₂ SameEvent w.events w'.events)
variable {w : Log (Λ.scheme D)} {w' : Log (Graupel.scheme (Λ.named x) Λ.T Λ.N)}
theorem SameLog.add (h : SameLog w w') {i r c c' o n} (e : Handed c c' o) : SameLog (w.add (.step i r c o n)) (w'.add (.step i r c' o n)) :=
  ⟨h.pub, .cons ⟨rfl, rfl, rfl, rfl, e⟩ h.events⟩
theorem SameLog.down (h : SameLog w w') {i r c o n} (m : .step i r c o n ∈ w.events) : ∃ c', .step i r c' o n ∈ w'.events ∧ Handed c c' o := by
  obtain ⟨_ | _, m, e⟩ := forall₂_left h.events m
  · obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e; exact ⟨_, m, e⟩
  · exact e.elim
theorem SameLog.up (h : SameLog w w') {i r c' o n} (m : .step i r c' o n ∈ w'.events) : ∃ c, .step i r c o n ∈ w.events ∧ Handed c c' o := by
  obtain ⟨_ | _, m', e⟩ := forall₂_left h.events.flip m
  · obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e; exact ⟨_, m', e⟩
  · exact e.elim
theorem SameLog.alike (h : SameLog w w') : Alike (Λ.model D) (Graupel.model (Λ.named x) Λ.T Λ.N) w w' := by
  refine ⟨rfl, by rw [h.pub]; rfl, rfl, rfl, rfl, funext fun i => propext ⟨fun m => ?_, fun m => ?_⟩,
    funext₃ fun i r t => propext ⟨fun ⟨o, n, m⟩ => ?_, fun ⟨o, n, m⟩ => ?_⟩,
    funext₃ fun i r y => propext ⟨fun ⟨_, o, n, m, e⟩ => ?_, fun ⟨_, o, n, m, e⟩ => ?_⟩⟩
  · obtain ⟨_ | _, m, e⟩ := forall₂_left h.events m
    exacts [e.elim, (e : _ = _) ▸ m]
  · obtain ⟨_ | _, m, e⟩ := forall₂_left h.events.flip m
    exacts [e.elim, (e : _ = _) ▸ m]
  · obtain ⟨c, m, rfl | e⟩ := h.down m
    exacts [⟨o, n, m⟩, nomatch e.1]
  · obtain ⟨_ | _, m, e | e⟩ := h.up m
    exacts [(Sum.inl.inj e : _ = _) ▸ ⟨o, n, m⟩, (nomatch e.1), (nomatch e), (nomatch e.2.1)]
  · obtain ⟨c, m, -⟩ := h.down m; exact ⟨c, o, n, m, e⟩
  · obtain ⟨c, m, -⟩ := h.up m; exact ⟨c, o, n, m, e⟩
theorem SameLog.blocks (h : SameLog w w') : Λ.started D w = Graupel.blocks (Λ.named x) Λ.T Λ.N w' := by
  obtain ⟨_, l⟩ := w; obtain ⟨_, l'⟩ := w'
  replace h := h.events
  unfold Form.started Graupel.blocks
  dsimp only at h ⊢
  induction h with
  | nil => rfl
  | @cons a b _ _ e _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    congr 1
    rcases a with ⟨i, r, c, o, n⟩ | _ <;> rcases b with ⟨i', r', c', o', n'⟩ | _ <;> try exact e.elim
    · obtain ⟨-, -, -, -, rfl | ⟨e, e', -⟩⟩ := e
      · rcases c with (_ | _ | _ | _ | _ | _) | _ <;> rfl
      · rcases c with _ | _ <;> rcases c' with _ | _ <;> first | rfl | exact absurd e Bool.false_ne_true | exact absurd e' Bool.false_ne_true
    · rfl
theorem SameLog.attempts (h : SameLog w w') : Λ.attempts D w = Graupel.attempts (Λ.named x) Λ.T Λ.N w' := by
  unfold Form.attempts Graupel.attempts; rw [h.alike.started]
theorem SameLog.allows (h : SameLog w w') {i r c c'} (e : Handed c c' .refused) :
    (Λ.model D).allows w i r c ↔ (Graupel.model (Λ.named x) Λ.T Λ.N).allows w' i r c' := by
  have := h.add (i := i) (r := r) (n := []) e
  simp only [Form.model, Graupel.model, this.blocks, this.attempts]
theorem SameLog.finished (h : SameLog w w') : Λ.Finished D w = Graupel.Finished (Λ.named x) Λ.T Λ.N w' := by
  funext y c r
  unfold Form.Finished Graupel.Finished
  rw [h.alike.started, h.alike.noted]
  refine propext (and_congr_right' ⟨fun ⟨run, a, b, _, _, s, n, m, m'⟩ => ?_, fun ⟨run, a, b, s, n, m, m'⟩ => ?_⟩)
  · obtain ⟨_, m, rfl | ⟨-, -, e | e⟩⟩ := h.down m <;> try cases e
    obtain ⟨_, m', rfl | ⟨-, -, e | e⟩⟩ := h.down m' <;> try cases e
    exact ⟨run, a, b, s, n, m, m'⟩
  · obtain ⟨_ | ⟨_, z⟩, m, e | ⟨-, -, e | e⟩⟩ := h.up m <;> cases e
    obtain ⟨_ | ⟨_, z'⟩, m', e | ⟨-, -, e | e⟩⟩ := h.up m' <;> cases e
    exact ⟨run, a, b, z, z', s, n, m, m'⟩
/-- What counts as unsigned in Graupel's game, at each count. -/
def BaseUnsigned : Count → List Release.Entry → Log (Graupel.scheme (Λ.named x) Λ.T Λ.N) → Forgery types → Prop
  | .opened, _, w, f => Graupel.Unsigned (Λ.named x) Λ.T Λ.N .opened w f
  | .answered, _, w, f => Graupel.Unsigned (Λ.named x) Λ.T Λ.N .answered w f
  | .released, l, w, f => ∀ y z, (Graupel.model (Λ.named x) Λ.T Λ.N).New w (Release.Released (Λ.named x) Λ.T Λ.N l w y z) true 4 f
theorem SameLog.unsigned (h : SameLog w w') {l f} : ∀ count, Λ.Unsigned D count l w f → BaseUnsigned count l w' f
  | .opened, n => fun y => h.alike.released ▸ h.alike.new (n y)
  | .answered, n => fun y => h.finished ▸ h.alike.new (n y)
  | .released, n => fun y z => by
    have := h.alike.new (n y z)
    rw [h.finished, h.alike.started] at this; exact this
end Graupel.Outside
