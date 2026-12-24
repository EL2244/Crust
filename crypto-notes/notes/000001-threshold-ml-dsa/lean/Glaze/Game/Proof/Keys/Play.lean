import Glaze.Game.Witness.KeysRelay
import Glaze.Game.Proof.Keys.PlaySeat
import Glaze.Game.Proof.Keys.Guess
/-! # A relayed session passes the layer -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys.Witness
open Common hiding Vec
open Common.Channels Function Classical MoulinUnaided.Played
open Finset hiding image
open Moulin.Engine (Setup Face After Crs Digest Outputs Top nth)
open OnWire (limits desk)
open MoulinUnaided (EngineWire.Move EngineWire.Small EngineWire.Whole)
open MoulinUnaided.EngineWire (Suite Wider Asking Lines lines constants)
open MoulinUnaided.EngineWire.Played (session crowd)

section
variable {Q α σ τ : Type} {R : Q → Type} {h : Host R σ} {h' : Host R τ} {ok : Q → Prop}
theorem sim_only {I : σ → τ → Prop} (step : ∀ x s r s₁ u, ok x → I s u → h x s r s₁ → ∃ u₁, h' x u r u₁ ∧ I s₁ u₁) {p : Prog Q R α} {a s s'}
    (r : Walk h p s a s') (o : Only ok p) : ∀ u, I s u → ∃ u', Walk h' p u a u' ∧ I s' u' := by
  induction r with
  | ret => exact fun u i => ⟨u, .ret _ _, i⟩
  | draw b hb _ ih => exact fun u i => (ih (o b) u i).imp fun _ m => ⟨.draw b hb m.1, m.2⟩
  | ask y s₁ hy _ ih =>
    intro u i
    obtain ⟨u₁, m, i₁⟩ := step _ _ _ _ u o.1 i hy
    exact (ih (o.2 y) u₁ i₁).imp fun _ k => ⟨.ask y u₁ m k.1, k.2⟩
theorem walk_leaves {P : α → Prop} {p : Prog Q R α} {a s s'} (r : Walk h p s a s') (l : Leaves P p) : P a := by
  induction r with
  | ret => exact l
  | draw b _ _ ih => exact ih (l b)
  | ask y _ _ _ ih => exact ih (l y)
theorem only_mapM {ι : Type} {f : ι → Prog Q R α} : ∀ l : List ι, (∀ i ∈ l, Only ok (f i)) → Only ok (l.mapM f)
  | [], _ => trivial
  | i :: l, a => by
    rw [List.mapM_cons]; exact Guess.bind (a i (by simp)) fun _ => Guess.bind (only_mapM l fun j m => a j (by simp [m])) fun _ => trivial
end

variable {G : Setup} {α β : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] {Ψ : Wider Φ} (Ξ : Widest Ψ)
  (p : Fin G.n → Fin G.n → B32) (ρ : Moulin.Engine.Rules G) (K : After F α) (s : Crs G) (g : (z : K.Z) → K.V z) (v : F.W)
/-- The values of the five oracles on the path. -/
def values : (z : Ora₆ G) → z.Ans F Φ | .group _ | .seed _ => 0 | .matrix .. => 0 | .pair _ => default | .name _ => v
def fixedAll : (x : Asked K) → Two (Streams K Φ) (Ora₆.Ans F Φ) x
  | .inl (.inl z) => g z | .inl (.inr x) => Ξ.F default x.2 | .inr z => values v z
abbrev under₁ := atop (still (fixedAll Ξ K g v)) (below ρ K Ψ s)
abbrev lower (y : F.T) := atop (MoulinUnaided.EngineWire.Played.top (F := F) (fun x => Ψ.F default x.2) (fun _ => True) y) (lines Ψ ρ limits s)
variable {y : F.T} {nxt : List (F.W × Outputs G) → K.σ}
  (ent : ∀ u e l, Walk (still g) (K.enter u e (nxt l)) () (some y, nxt ((u, e) :: l)) ())
theorem walk_left {q : Prog K.Z K.V β} {a} (h : Walk (still g) q () a ()) :
    Walk (still (fixedAll Ξ K g v)) (q.via fun z => .ask (.inl (.inl z)) .ret) () a () :=
  Walk.via (h.mono fun _ _ _ _ e => .ask _ () e (.ret _ _))
include ent in
theorem low {x w r w'} (h : lower (Ψ := Ψ) ρ s y x w r w') : under₁ Ξ ρ K s g v (.inl x) ((w.1, nxt w.2), ()) r ((w'.1, nxt w'.2), ()) := by
  let H : Host (Two K.V fun _ : MoulinUnaided.EngineWire.Handle G × _ => (Φ.Tag × Moulin.Engine.Dealt) × MoulinUnaided.EngineWire.Pad) Unit :=
    still (MoulinUnaided.EngineWire.Played.flatly g Ψ.F)
  obtain ⟨k, m, rfl⟩ := Walk.sim (h := MoulinUnaided.EngineWire.Played.top (F := F) (fun x => Ψ.F default x.2) (fun _ => True) y)
      (h' := atop H (MoulinUnaided.EngineWire.atop K)) (I := fun l u => u = (nxt l, ())) (fun x l r l₁ k i m => by
    subst i
    rcases x with (x | ⟨ex, d⟩ | ⟨u, e⟩) | z
    · exact m.elim
    · exact ⟨_, .draw r m.1 (.ret _ _), by rw [m.2]⟩
    · obtain ⟨rfl, rfl⟩ := m
      exact ⟨_, Walk.via ((ent u e l).mono fun _ _ _ _ e => .ask _ () e (.ret _ _)), rfl⟩
    · obtain ⟨-, rfl, rfl⟩ := m
      exact ⟨_, .ask _ () rfl (.ret _ _), rfl⟩) h _ rfl
  refine Walk.map (fun r : (_ × EngineWire.Whole Φ) × K.σ => (r.1.1, r.1.2, r.2)) (a := ((r, w'.1), nxt w'.2)) (Walk.via (m.serve.mono ?_))
  rintro (z | z) _ _ _ rfl
  · exact .ask _ () rfl (.ret _ _)
  · exact .ask _ () rfl ((Ξ.agrees default z.2).symm ▸ .ret _ _)
theorem walk_ora (z u) : Walk (under₁ Ξ ρ K s g v) (ora z) u (values v z) u := .ask _ u (.ask _ () rfl (.ret _ _)) (.ret _ _)
theorem walk_veil (hC : G.C = ∅) (i d u) : Walk (under₁ Ξ ρ K s g v) (veil Ξ p i d) u (guessed Ξ i d) u :=
  Walk.map List.sum (Walk.mapM _ fun j _ => Walk.map (fun y : Veil => if i < j then y else -y) (by
    rw [if_neg (by simp [hC])]; exact .ask _ u (.ask _ () rfl (.ret _ _)) (.ret _ _)))
def grew : (x : EngineWire.Move F Φ ⊕ EngineWire.Small Φ) → Asking F Φ x → ℕ | .inl (.start ..), true => 1 | _, _ => 0
theorem book_lines (x : EngineWire.Move F Φ ⊕ EngineWire.Small Φ) (w : EngineWire.Whole Φ) :
    Leaves (fun r => r.2.1.runs.length = w.1.runs.length + grew x r.1) (lines Ψ ρ limits s x w) := by
  have serve {Q Q' γ σ : Type} {R : Q → Type} {R' : Q' → Type} {P : γ → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {q : Prog Q R γ}
      (l : Leaves P q) (t) : Leaves (fun r => P r.1) (q.serve h t) := by
    induction q generalizing t with
    | ret => exact l
    | draw _ _ ih => exact fun b => ih b (l b) t
    | ask x k ih =>
      show Leaves _ (h x t >>= _)
      generalize h x t = u
      induction u with
      | ret r => exact ih r.1 (l r.1) r.2
      | draw _ _ i => exact i
      | ask _ _ i => exact i
  have bind {Q γ δ : Type} {R : Q → Type} {P : δ → Prop} (q : Prog Q R γ) {f : γ → Prog Q R δ} (l : ∀ a, Leaves P (f a)) : Leaves P (q >>= f) := by
    induction q with
    | ret a => exact l a
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  have map {Q γ δ : Type} {R : Q → Type} {P : δ → Prop} {f : γ → δ} {q : Prog Q R γ} (l : Leaves (fun a => P (f a)) q) : Leaves P (f <$> q) := by
    induction q with
    | ret a => exact l
    | draw _ _ ih => exact fun b => ih b (l b)
    | ask _ _ ih => exact fun b => ih b (l b)
  refine map (serve (P := fun r : Asking F Φ x × MoulinUnaided.EngineWire.Book Φ => r.2.runs.length = w.1.runs.length + grew x r.1) _ ?_ _)
  rcases x with x | x
  swap; · exact fun _ => rfl
  cases x with
  | start j t => rintro (_ | _); exacts [rfl, List.length_append]
  | begin c ns => rintro (_ | _) <;> exact rfl
  | reply c r held sum tags =>
    simp only [MoulinUnaided.EngineWire.paddingParts, MoulinUnaided.EngineWire.padding]
    split
    · split
      · rw [via_bind]; exact bind _ fun _ _ => rfl
      · exact fun _ => rfl
    · exact fun _ => rfl
  | _ => exact fun _ => rfl
/-- The moves of a batch: starts, or other moves at runs below `n` with the word `v`. -/
def Starts (t : Moulin.Engine.Task G) : EngineWire.Move F Φ ⊕ EngineWire.Small Φ → Prop | .inl (.start _ t') => t' = t | _ => False
def Later (n : ℕ) : EngineWire.Move F Φ ⊕ EngineWire.Small Φ → Prop
  | .inl (.start ..) | .inl (.key ..) => False | .inl (.reply c ..) => c < n | .inl (.pass c u _) => c < n ∧ u = v | _ => True
def Tied (w : EngineWire.Whole Φ × List (F.W × Outputs G)) (u : Notes F × Notes F × (EngineWire.Whole Φ × K.σ) × Unit) : Prop :=
  u.1.views = u.2.1.views ∧ u.1.nonces = u.2.1.nonces ∧ u.2.2 = ((w.1, nxt w.2), ()) ∧ u.1.views.length = w.1.1.runs.length
abbrev upper := atop (atop (under₁ Ξ ρ K s g v) (layer Ξ p)) (unveil Ξ)
include ent in
theorem step_start (hC : G.C = ∅) {S home no k} (x w r w₁ u) (o : Starts ⟨.batch S home no k⟩ x) (i : Tied K (nxt := nxt) w u) (h : lower (Ψ := Ψ) ρ s y x w r w₁) :
    ∃ u₁, upper Ξ p ρ K s g v x u r u₁ ∧ Tied K (nxt := nxt) w₁ u₁ := by
  obtain ⟨b', b, _⟩ := u
  obtain ⟨e₁, e₂, rfl, e₃⟩ := i
  rcases x with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | _ <;> first | exact o.elim | skip
  obtain rfl : t = _ := o
  have len := walk_leaves h (book_lines ρ s _ _)
  refine ⟨(_, _, _), .ask r (_, _) (Walk.bind (a := []) ?_ (Walk.map _ (.ask r _ (low Ξ ρ K s g v ent h) (.ret _ _)))) (.ret _ _), ?_⟩
  · rw [hC, sort_empty]; exact .ret _ _
  · cases r
    · exact ⟨e₁, e₂, rfl, e₃.trans len.symm⟩
    · exact ⟨congrArg (· ++ _) e₁, e₂, rfl, List.length_append.trans ((congrArg (· + 1) e₃).trans len.symm)⟩
include ent in
theorem step_later (hC : G.C = ∅) {n} (x w r w₁ u) (o : Later v n x) (i : Tied K (nxt := nxt) w u ∧ w.1.1.runs.length = n) (h : lower (Ψ := Ψ) ρ s y x w r w₁) :
    ∃ u₁, upper Ξ p ρ K s g v x u r u₁ ∧ Tied K (nxt := nxt) w₁ u₁ ∧ w₁.1.1.runs.length = n := by
  obtain ⟨b', b, _⟩ := u
  obtain ⟨⟨e₁, e₂, rfl, e₃⟩, e₄⟩ := i
  have len := walk_leaves h (book_lines ρ s _ _)
  have go := low Ξ ρ K s g v ent h
  dsimp only at e₁ e₂ e₃
  rcases x with (x | _ | ⟨c, ns⟩ | ⟨c, r', held, sum, tags⟩ | ⟨c, u, tags⟩ | x | _) | x
  · exact ⟨(b', b, (w₁.1, nxt w₁.2), ()), .ask r (b, (w₁.1, nxt w₁.2), ()) (Walk.map _ (.ask r _ go (.ret _ _))) (.ret _ _), ⟨e₁, e₂, rfl, e₃.trans len.symm⟩, len.trans e₄⟩
  · exact o.elim
  · refine ⟨(_, _, _), .ask r (_, _) (Walk.map _ (.ask r _ go (.ret _ _))) (.ret _ _), ?_, len.trans e₄⟩
    cases r
    · exact ⟨e₁, e₂, rfl, e₃.trans len.symm⟩
    · exact ⟨e₁, congrArg (fun f : ℕ → Fin G.n → ℕ ⊕ ℕ => update f c ns) e₂, rfl, e₃.trans len.symm⟩
  · obtain ⟨⟨i, d⟩, e⟩ : ∃ a, b.views[c]? = some a := ⟨_, List.getElem?_eq_getElem (by rw [← e₁, e₃, e₄]; exact o)⟩
    cases r with
    | none =>
      refine ⟨(b', b, _), .ask none (b, (w₁.1, nxt w₁.2), ()) ?_ ?_, ⟨e₁, e₂, rfl, e₃.trans len.symm⟩, len.trans e₄⟩
      · simp only [atop, layer, e]; exact .ask none _ go (.ret _ _)
      · simp only [e₁, e]; exact .ret _ _
    | some m =>
      let d' : Digest G := (d.1, MoulinUnaided.EngineWire.bare { r' with nonces := if d.2 = [] then b.nonces c else r'.nonces } :: d.2)
      refine ⟨({ b' with views := b'.views.set c (i, d') }, { b with views := b.views.set c (i, d') }, _),
        .ask (some { m with body.vals := m.body.vals.mapIdx fun n v => v + nth (guessed Ξ i d') n })
          ({ b with views := b.views.set c (i, d') }, (w₁.1, nxt w₁.2), ()) ?_ ?_,
        ⟨by simp only [e₁], e₂, rfl, by simpa using e₃.trans len.symm⟩, len.trans e₄⟩
      · simp only [atop, layer, e]
        exact .ask (some m) _ go ((walk_veil Ξ p ρ K s g v hC i d' _).bind (.ret _ _))
      · simp only [e₁, e, e₂]
        have : (m.body.vals.mapIdx fun n v => v + nth (guessed Ξ i d') n).mapIdx (fun n v => v - nth (guessed Ξ i d') n) = m.body.vals :=
          List.ext_getElem (by simp) fun _ _ _ => by simp
        erw [this]; exact .ret _ _
  · obtain ⟨⟨i, d⟩, e⟩ : ∃ a, b.views[c]? = some a := ⟨_, List.getElem?_eq_getElem (by rw [← e₁, e₃, e₄]; exact o.1)⟩
    obtain ⟨-, rfl⟩ := o
    refine ⟨(b', if r.isSome then { b with names := u :: b.names, twice := b.twice ∨ u ∈ b.names } else b, _), .ask r (_, _) ?_ (.ret _ _),
      ⟨by cases r <;> exact e₁, by cases r <;> exact e₂, rfl, e₃.trans len.symm⟩, len.trans e₄⟩
    simp only [atop, layer, e]
    exact (walk_ora Ξ ρ K s g u _ _).bind (Walk.map _ (.ask r _ go (.ret _ _)))
  · exact ⟨(b', b, (w₁.1, nxt w₁.2), ()), .ask r (b, (w₁.1, nxt w₁.2), ()) (Walk.map _ (.ask r _ go (.ret _ _))) (.ret _ _), ⟨e₁, e₂, rfl, e₃.trans len.symm⟩, len.trans e₄⟩
  · exact o.elim
  · exact ⟨(b', b, (w₁.1, nxt w₁.2), ()), .ask r (b, (w₁.1, nxt w₁.2), ()) (.ask r _ go (.ret _ _)) (.ret _ _), ⟨e₁, e₂, rfl, e₃.trans len.symm⟩, len.trans e₄⟩
include ent in
/-- The session under the layer. -/
theorem walk_relay (hC : G.C = ∅) {S home no k n w a w' log} (pos : 0 < (crowd (G := G) ⟨.batch S home no k⟩).length) (start : w.1.runs.length = 0)
    (len : w'.1.runs.length = (crowd (G := G) ⟨.batch S home no k⟩).length)
    (h : Walk (MoulinUnaided.EngineWire.Played.top (F := F) (fun x => Ψ.F default x.2) (fun _ => True) y) ((session Ψ ⟨.batch S home no k⟩ 0 s ρ n fun _ => v).serve
      (lines Ψ ρ limits s) w) [] (a, w') log) (b : Notes F) (hb : b.views = [] ∧ b.nonces = fun _ _ => .inr 0) :
    ∃ b', Walk (atop (under₁ Ξ ρ K s g v) (layer Ξ p)) (relay Ξ ⟨.batch S home no k⟩ s ρ n v) (b, (w, nxt []), ()) v (b', (w', nxt log), ()) := by
  obtain ⟨x, w₁, h₁, h₂⟩ := Walk.split (p := MoulinUnaided.EngineWire.Played.turn _ false fun _ j => MoulinUnaided.EngineWire.Played.move (.start j _)) h.unserve
  have turn {γ : Type} {ok} (l) (d : γ) (f : ℕ → Fin G.n → MoulinUnaided.EngineWire.Played.Player F Φ γ) (hf : ∀ c < l.length, ∀ j ∈ l, Only ok (f c j)) :
      Only ok (MoulinUnaided.EngineWire.Played.turn l d f) :=
    Guess.map (only_mapM _ fun x m => hf _ (by simpa using List.snd_lt_add_of_mem_zipIdx m) _ (List.fst_mem_of_mem_zipIdx m))
  have none : MoulinUnaided.EngineWire.Played.bought (G := G) ⟨.batch S home no k⟩ = [] := by rw [MoulinUnaided.EngineWire.Played.bought, hC]; simp
  have fold {γ ι : Type} {ok} {f : γ → ι → MoulinUnaided.EngineWire.Played.Player F Φ γ} (hf : ∀ a i, Only ok (f a i)) (l : List ι) (a) :
      Only ok (l.foldlM f a) := by
    induction l generalizing a with
    | nil => trivial
    | cons i l ih => rw [List.foldlM_cons]; exact Guess.bind (hf a i) ih
  obtain ⟨u₁, m₁, i₁⟩ := sim_only (step_start Ξ p ρ K s g v ent hC) h₁ (turn _ _ _ fun _ _ _ _ => ⟨rfl, fun _ => trivial⟩)
    (⟨[], fun _ _ => .inr 0, [], False⟩, b, (w, nxt []), ()) ⟨hb.1.symm, hb.2.symm, rfl, start.symm⟩
  have rest {q} (h₂ : Walk (lower (Ψ := Ψ) ρ s y) q w₁ a (w', log)) (o₂ : Only (Later v (crowd (G := G) ⟨.batch S home no k⟩).length) q) :
      ∃ b'' b', Walk (upper Ξ p ρ K s g v) q u₁ a (b'', b', (w', nxt log), ()) := by
    obtain ⟨_, -, e⟩ := sim_only (h' := fun _ _ _ _ => True) (I := fun u (_ : Unit) => u.1.1.runs.length = w₁.1.1.runs.length) (fun x u r u₁ _ o i m => by
      refine ⟨(), trivial, ((walk_leaves m (book_lines ρ s _ _)).trans ?_).trans i⟩
      rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact o.elim | rfl) h₂ o₂ () rfl
    obtain ⟨⟨b'', b', _⟩, m₂, ⟨-, -, rfl, -⟩, -⟩ := sim_only (step_later Ξ p ρ K s g v ent hC) h₂ o₂ u₁ ⟨i₁, e.symm.trans len⟩
    exact ⟨b'', b', m₂⟩
  obtain ⟨b'', b', m₂⟩ := rest h₂ (by
    refine Guess.bind (turn _ _ _ fun _ _ _ _ => ⟨trivial, fun _ => trivial⟩) fun _ =>
      Guess.bind (turn _ _ _ fun _ _ _ m => absurd (none ▸ m) List.not_mem_nil) fun _ => Guess.bind (fold (fun z _ => ?_) _ _) fun z => Guess.bind ?_ fun _ => trivial
    · unfold MoulinUnaided.EngineWire.Played.round
      exact Guess.bind (turn _ _ _ fun c l _ _ => ⟨(Nat.zero_add c).trans_lt l, fun _ => trivial⟩) fun _ =>
        Guess.bind (turn _ _ _ fun _ _ _ m => absurd (none ▸ m) List.not_mem_nil) fun _ => trivial
    cases (Moulin.Engine.honest (G := G) _).head?
    exacts [trivial, ⟨⟨pos, rfl⟩, fun _ => trivial⟩])
  refine ⟨b', (m₁.bind m₂).serve.bind ?_⟩
  dsimp only
  cases b''.views[0]?
  exacts [.ret _ _, .ask v _ (Walk.map _ (walk_ora Ξ ρ K s g v _ _)) (.ret _ _)]
omit [Fintype F.W] [Nonempty F.W] in
theorem lines_base (x : F.Q) (o : F.outer x) (w) : lines Ψ ρ limits s (.inl (.base x)) w = .ask (.inl (Top.base x)) fun r => .ret (some r, w) := by
  have gr (h : MoulinUnaided.EngineWire.Held Φ) : MoulinUnaided.EngineWire.ground ρ s (.inl (.inl (.base x))) h =
      .ask (.inl (Top.base x)) fun r => .ret (some r, h) := by
    rw [MoulinUnaided.EngineWire.ground, MoulinUnaided.EngineWire.parties, Moulin.Engine.answer, if_pos o]; rfl
  show _ <$> ((_ <$> ((MoulinUnaided.EngineWire.ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _) = _
  rw [gr]; rfl
/-- A move of the later game passes the layer and the network. -/
theorem walk_base (x : F.Q) (o : F.outer x) {k r k'} (m : Walk (still g) (K.answer x k) () (r, k') ()) (b w) :
    atop (under₁ Ξ ρ K s g v) (layer Ξ p) (.inl (.inl (.base x))) (b, (w, k), ()) (some r) (b, (w, k'), ()) := by
  refine Walk.map _ (.ask (some r) ((w, k'), ()) ?_ (.ret _ _))
  refine Walk.map (fun r : (_ × EngineWire.Whole Φ) × K.σ => (r.1.1, r.1.2, r.2)) (a := ((some r, w), k')) ?_
  rw [lines_base ρ s x o]
  show Walk _ (Prog.via _ (MoulinUnaided.EngineWire.atop K (.inl (.base x)) k >>= _)) _ _ _
  rw [via_bind, MoulinUnaided.EngineWire.atop, via_via]
  exact (walk_left Ξ K g v m).bind (.ret _ _)
attribute [local irreducible] constants play in
/-- A path of the game after the deal gives a positive chance in the real game, from empty tables. -/
theorem real_pos (sup : ∀ z, g z ∈ (K.ν z).support) {A : Caller F Φ α} {pk pair} {x} (hs : Walk (still g) constants () s ()) (hW : s.W = 0)
    (hx : Walk (still g) K.init () x ()) (h : Walk (still (fixedAll Ξ K g v)) (play Ξ (pair x.2) A ρ K s x) () True ()) :
    0 < (Env.random K.ν).Pr (real Ξ A ρ K pk (fun _ _ => none) pair) := by
  let both : (z : K.Z ⊕ Ora₆ G) → Two K.V (Ora₆.Ans F Φ) z | .inl z => g z | .inr z => values v z
  have mem (z : Ora₆ G) : values v z ∈ (Ora₆.law (F := F) (Φ := Φ) z).support := by
    cases z
    case matrix => exact MoulinUnaided.Engine.Witness.Small.matrix_zero
    all_goals exact PMF.mem_support_uniformOfFintype _
  have keep {q : Prog _ (Two K.V (Ora₆.Ans F Φ)) Prop} (m : Walk (still both) q () True ()) :
      Walk (still g) (Prod.fst <$> q.serve (keeps Ora₆.law) fun _ => none) () True () := by
    obtain ⟨u, m, -⟩ := m.sim (h' := atop (still g) (keeps Ora₆.law)) (I := fun _ u => ∀ z a, u.1 z = some a → a = values v z)
      (fun x _ r _ u i e => by
        cases e
        rcases x with z | z
        · exact ⟨u, .ask _ () rfl (.ret _ _), i⟩
        rcases e : u.1 z with _ | a
        · refine ⟨(update u.1 z (some (values v z)), ()), ?_, fun y a e' => ?_⟩
          · simp only [atop, keeps, e]; exact .draw _ (mem z) (.ret _ _)
          · by_cases c : y = z
            · subst c; simpa using e'.symm
            · exact i y a (by simpa [c] using e')
        · refine ⟨u, ?_, i⟩
          simp only [atop, keeps, e, i _ _ e]; exact .ret _ _) (fun _ => none, ()) nofun
    exact m.serve.map Prod.fst
  have every {n : ℕ} (f : Fin n → Fin G.n) : Walk (still both) (each n fun j => .ask (.inr (.matrix 0 (f j))) .ret) () 0 () := by
    induction n with
    | zero => exact (Subsingleton.elim (Fin.elim0 : Fin 0 → MoulinUnaided.EngineWire.Matrix) 0) ▸ .ret _ _
    | succ n ih =>
      rw [each_succ]
      exact .ask 0 () rfl ((ih fun j => f j.succ).bind ((show Fin.cons 0 0 = (0 : Fin (n + 1) → MoulinUnaided.EngineWire.Matrix) by
        funext j; exact Fin.cases rfl (fun _ => rfl) j) ▸ .ret _ _))
  refine Walk.pos sup (hs.bind (hx.bind (keep (.ask 0 () rfl (.ask 0 () rfl ((every id).bind ?_))))))
  rw [← hW]
  refine Walk.via (h.mono ?_)
  rintro ((z | z) | z) _ _ _ rfl <;> exact .ask _ () rfl (.ret _ _)

end Glaze.Game.OnKeys.Witness
