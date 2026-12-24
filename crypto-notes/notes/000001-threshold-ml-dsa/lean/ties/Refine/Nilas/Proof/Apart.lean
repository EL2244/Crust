import Refine.Nilas.Statement.Apart
import Refine.Nilas.Proof.All
import Refine.Nilas.Proof.Game.Frames
import Refine.Nilas.Proof.Game.Draws
import Refine.Nilas.Proof.Seeded.Offer
/-! # The statement of each run of the games is read back from its bytes -/
noncomputable section
namespace Refine.Nilas.Apart
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
open Refine.Nilas.Code hiding finish host

theorem serve_same {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (I : σ → Prop)
    (e : ∀ x s, I s → h x s = h' x s) (k : ∀ x s, I s → Leaves (I ·.2) (h' x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    p.serve h s = p.serve h' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l c ih => exact congrArg (Prog.draw l) (funext fun b => ih b s hs)
  | ask x c ih =>
    show (h x s).bind _ = (h' x s).bind _
    rw [e x s hs]
    have := k x s hs
    generalize h' x s = q at this
    induction q with
    | ret a => exact ih a.1 a.2 this
    | draw l d ih' => exact congrArg (Prog.draw l) (funext fun b => ih' b (this b))
    | ask y d ih' => exact congrArg (Prog.ask y) (funext fun b => ih' b (this b))
theorem leaves_map {Q α β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun b => ih b (h b)
theorem of_value {α : Type} {r : Result α} {x : α} (h : value r = some x) : r = ok x := by
  unfold value at h
  split at h
  · next e => exact e.choose_spec.trans (congrArg ok (Option.some.inj h))
  · cases h

variable (O : Oracles)
/-- The run's offer or opened share holds a run of the model, and an opened share has terms with the dates that Open tests. -/
def Good (r : Run) : Prop := ∃ set P L, GroupIs O r.grp P L set ∧ (∀ x, r.stage = .offer x → ∃ z, HoldsOffer O set P L x z) ∧
  ∀ x, r.stage = .opened x → ∃ z o, HoldsOpened O set P L x z ∧ z.opened = some o ∧
    o.terms.notBefore ≤ o.terms.notAfter ∧ o.terms.notAfter ≤ L.last
def All (s : State) : Prop := ∀ ℓ r, s.runs ℓ = some r → Good O r
variable {O}
theorem Good.late {r r' : Run} (h : Good O r) (g : r'.grp = r.grp) (a : ∀ x, r'.stage ≠ .offer x) (b : ∀ x, r'.stage ≠ .opened x) :
    Good O r' := by
  obtain ⟨set, P, L, hG, -⟩ := h
  exact ⟨set, P, L, g ▸ hG, fun x e => absurd e (a x), fun x e => absurd e (b x)⟩
theorem All.update {s : State} (h : All O s) {r : Run} (g : Good O r) (ℓ ℓ' : ℕ) (r' : Run) (e : update s.runs ℓ (some r) ℓ' = some r') :
    Good O r' := by
  by_cases c : ℓ' = ℓ
  · subst c; rw [update_self] at e; cases e; exact g
  · rw [update_of_ne c] at e; exact h _ _ e
theorem All.onRun {s : State} (h : All O s) (ℓ : ℕ) {f : Run → Option (Said × Run)} (k : ∀ r y, Good O r → f r = some y → Good O y.2) :
    All O (onRun ℓ s f).2 := by
  unfold Code.onRun
  split
  · next r hr =>
    split
    · exact h
    split
    · next y hy => exact h.update (k r y (h _ _ hr) hy) ℓ
    · exact h
  · exact h

/-- The oracles of a call that draws answer as `O` does where the relations read them. -/
def Like (O' O : Oracles) : Prop := O'.domain = O.domain ∧ ∀ set P L, (∀ grp, GroupIs O' grp P L set ↔ GroupIs O grp P L set) ∧
  (∀ x r, HoldsOffer O' set P L x r ↔ HoldsOffer O set P L x r) ∧ ∀ x r, HoldsOpened O' set P L x r ↔ HoldsOpened O set P L x r
theorem like_drawing (seed D) : Like (drawing O seed D) O :=
  ⟨rfl, fun set P L => ⟨groupIs_drawing O seed D set P L, holdsOffer_drawing O seed D set P L, holdsOpened_drawing O seed D set P L⟩⟩
theorem like_streams (d) : Like (Seeded.streams O d) O :=
  ⟨rfl, fun _ _ _ => ⟨fun _ => Seeded.groupIs_streams .., fun _ _ => Seeded.holdsOffer_streams .., fun _ _ => Seeded.holdsOpened_streams ..⟩⟩

variable {X : nilas.Ext} {O' : Oracles}
theorem good_offer (hX : Runs X O') (l : Like O' O) {d lasting p id x i y r}
    (h : @offer X O.domain d lasting p id x i = some (y, some r)) : Good O r := by
  obtain ⟨_ | grp, e, h⟩ := Option.bind_eq_some_iff.1 h
  swap; · cases h
  next grp =>
  obtain ⟨_ | v, e', h⟩ := Option.map_eq_some_iff.1 h
  swap; · cases h
  next v =>
  have g := group_new_spec hX x (arr 32#usize O.domain) ((fixed_arr 32#usize _).trans l.1.symm)
  rw [of_value e, spec_ok] at g
  have hG := g.2.2 (PMF.pure 0) (PMF.pure 0)
  have o := offers O' _ _ _ X grp i (arr 64#usize d.1) (arr 64#usize lasting) p hX hG
  rw [of_value e', spec_ok] at o
  cases h
  refine ⟨_, _, _, ((l.2 ..).1 _).1 hG, fun w c => ?_, nofun⟩
  cases c
  exact ⟨_, ((l.2 ..).2.1 ..).1 o.2.1⟩
theorem good_open (hX : Runs X O) {request : Slice U8} (hs : Code.Short request) (τ) (r y) (g : Good O r)
    (h : @«open» X request τ r = some y) : Good O y.2 := by
  unfold «open» at h
  split at h
  swap; · cases h; exact g
  next x hx =>
  obtain ⟨_ | k, e, rfl⟩ := Option.map_eq_some_iff.1 h
  swap; · exact g.late rfl nofun nofun
  next v =>
  obtain ⟨set, P, L, hG, h1, -⟩ := g
  obtain ⟨z, hz⟩ := h1 x hx
  have big := usize_big
  have o := opens O set P L X r.grp x z request τ hX hG hz (by unfold Code.Short at hs; omega)
  rw [of_value e, spec_ok] at o
  refine ⟨set, P, L, hG, nofun, fun w c => ?_⟩
  cases c
  revert o
  rcases termsOf (bytes request.val) with _ | ⟨τ', n⟩
  · exact nofun
  dsimp only
  split
  · exact nofun
  rcases openOf P.T ((bytes request.val).drop n) with _ | ⟨S, ds, salt, sum⟩
  · exact nofun
  dsimp only
  rcases ev : eval (ans O set P.b) (Nilas.open P S ds salt sum (terms τ) z) with _ | ⟨k | op, z'⟩
  · exact False.elim
  · exact False.elim
  rintro ⟨o, -⟩
  simp only [Nilas.open, eval_ite] at ev
  split_ifs at ev with c1 c2 c3 c4 <;> cases ev
  exact ⟨_, _, o, rfl, c4.1, hz.1.1 ▸ c4.2.1⟩
theorem good_commit (hX : Runs X O') (l : Like O' O) (d) (r y) (g : Good O r) (h : @commit X d r = some y) : Good O y.2 := by
  have kept : ∀ r n d v, (keep r n d v).2.grp = r.grp ∧ (keep r n d v).2.stage = r.stage := by
    rintro r n d (_ | _) <;> exact ⟨rfl, rfl⟩
  unfold commit at h
  split at h
  · next x hx =>
    obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨set, P, L, hG, -, h2⟩ := g
    obtain ⟨z, o, hz, ho, fit⟩ := h2 x hx
    have c := (commits O' set P L).1 X r.grp x z (arr 64#usize d.1) hX (((l.2 ..).1 _).2 hG) (((l.2 ..).2.2 ..).2 hz)
    rw [of_value e, spec_ok] at c
    obtain ⟨-, o', -, c⟩ := c
    refine ⟨set, P, L, by rw [(kept ..).1]; exact hG, fun w c' => ?_, fun w c' => ?_⟩
    · rw [(kept ..).2] at c'; cases c'
    rw [(kept ..).2] at c'
    cases c'
    dsimp only at c
    generalize nonceDraw O' r.grp.row _ _ o'.kid z.made = u at c
    have same : ∀ e z', eval (ans O' set P.b) (Nilas.commit P (aOf O') u.1 u.2 z) = some (e, z') → z'.opened = some o := by
      intro e z' ev
      simp only [Nilas.commit, ho, eval_ite] at ev
      split_ifs at ev <;> cases ev <;> first | rfl | exact ho
    revert c same
    rcases eval (ans O' set P.b) (Nilas.commit P (aOf O') u.1 u.2 z) with _ | ⟨k | w, z'⟩ <;> rcases v.1 with _ | _ <;>
      intro c same <;> try exact c.elim
    · exact ⟨z', o, ((l.2 ..).2.2 ..).1 c.2, same _ _ rfl, fit⟩
    · exact ⟨z', o, ((l.2 ..).2.2 ..).1 c.1, same _ _ rfl, fit⟩
  · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact g.late (kept ..).1 (fun x c => by rw [(kept ..).2] at c; cases c) fun x c => by rw [(kept ..).2] at c; cases c
  · cases h; exact g
theorem good_finish (request rnd) (r y) (g : Good O r) (h : @Code.finish X request rnd r = some y) : Good O y.2 := by
  unfold Code.finish at h
  split at h
  · obtain ⟨_ | _, -, h⟩ := Option.bind_eq_some_iff.1 h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact g.late rfl nofun nofun
    · cases h; exact g.late rfl nofun nofun
  · cases h; exact g
theorem good_reveal (n request ctx M) (r y) (g : Good O r) (h : @reveal X n request ctx M r = some y) : Good O y.2 := by
  unfold reveal at h
  split at h
  · obtain ⟨⟨_ | _, _⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h <;> exact g.late rfl nofun nofun
  · cases h; exact g
theorem good_answer (n request) (r y) (g : Good O r) (h : @answer X n request r = some y) : Good O y.2 := by
  unfold answer at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact g.late rfl nofun nofun
  · cases h; exact g

theorem finish_eq (hX : Runs X O) (request rnd) {r : Run} (g : Good O r) : @finish X request rnd r = @Code.finish X request rnd r := by
  unfold finish Code.finish
  split
  · next x hx =>
    simp only [hx]
    rcases e : value (@party.Opened.finish X x r.grp request) with _ | ⟨y, st⟩ | k
    · rfl
    · obtain ⟨set, P, L, hG, -, h2⟩ := g
      obtain ⟨z, o, hz, ho, fit⟩ := h2 x hx
      simp only [Option.bind_some,
        value_ok ((loads O set P L).2 X r.grp x z o request y st hX hG hz ho fit.1 fit.2 (of_value e))]
      rfl
    · rfl
  · next hx => split <;> first | rfl | exact absurd ‹_› (hx _)

variable {Y : Setting} {X : Oracles → nilas.Ext}
theorem host_eq (hX : Runs (X O) O) (x : Move Y) (s : State) (h : All O s) : host X O x s = Code.host X O x s := by
  cases x <;> try rfl
  next ℓ request =>
  have : ∀ rnd, onRun ℓ s (@finish (X O) request rnd) = onRun ℓ s (@Code.finish (X O) request rnd) := fun rnd => by
    unfold onRun
    split
    · next r hr => rw [finish_eq hX request rnd (h _ _ hr)]
    · rfl
  simp only [host, Code.host, this]
  rfl
theorem host_all (hX : Runs (X O) O) (hD : ∀ seed D, Runs (X (drawing O seed D)) (drawing O seed D)) (x : Move Y) (s : State)
    (h : All O s) : Leaves (All O ·.2) (Code.host X O x s) := by
  cases x with
  | point z => exact fun _ => h
  | offer p x i =>
    simp only [Code.host]
    split
    · split
      · intro seed D
        show All O (Prod.snd _)
        split
        · next e => exact h.update (good_offer (hD seed D) (like_drawing seed D) e) _
        · exact h
        · exact h
      · exact h
    · exact h
  | «open» ℓ request τ =>
    show All O (Prod.snd (ite ..))
    split
    · exact h.onRun ℓ (good_open hX ‹_› τ)
    · exact h
  | commit ℓ => exact fun seed D => h.onRun ℓ (good_commit (hD seed D) (like_drawing seed D) _)
  | finish ℓ request =>
    intro rnd
    have := h.onRun ℓ (good_finish (X := X O) request rnd)
    show All O (Prod.snd _)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | reveal ℓ n request ctx M =>
    have := h.onRun ℓ (good_reveal (X := X O) n request ctx M)
    show All O (Prod.snd _)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | answer ℓ n request => exact h.onRun ℓ (good_answer (X := X O) n request)
  | other p ctx M =>
    simp only [Code.host]
    split
    · split
      · intro rnd
        show All O (Prod.snd _)
        split <;> exact h
      · exact h
    · exact h
  | corrupt p =>
    show All O (Prod.snd _)
    split <;> exact h

theorem same : Same := by
  intro Y C g a ps α
  obtain ⟨hX, hD⟩ := C.runs g a
  refine ⟨fun A => serve_same (All (C.O g a)) (host_eq hX) (host_all hX hD) A _ nofun,
    fun A => serve_same (fun s : Leaky.State => All (C.O g a) s.1) ?_ ?_ A _ nofun,
    fun hS named u A => serve_same (fun s : Seeded.State => All (C.O g a) s.code) ?_ ?_ A _ nofun⟩
  · rintro (x | ℓ) s h
    · simp only [leaky, Leaky.host, host_eq hX x _ h]
    · rfl
  · rintro (x | ℓ) s h
    · exact leaves_map (host_all hX hD x _ h)
    · show All _ (Prod.snd _ : Leaky.State).1
      split <;> exact h
  · rintro (x | _ | _ | _) s h <;> try rfl
    cases x <;> try rfl
    simp only [seeded, Seeded.host, host_eq hX _ _ h]
  · rintro (x | ⟨p, x, i, named'⟩ | ⟨ℓ, seed⟩ | _) s h
    · cases x
      case offer => exact h
      case commit => exact h
      all_goals exact leaves_map (host_all hX hD _ _ h)
    · show All _ (Prod.snd _ : Seeded.State).code
      split
      · dsimp only
        split
        · split
          · next e => exact All.update h (good_offer (hS g a _) (like_streams _) e) _
          · exact h
          · exact h
        · exact h
      · exact h
    · exact All.onRun h ℓ (good_commit (hS g a _) (like_streams _) _)
    · exact h
end Refine.Nilas.Apart
