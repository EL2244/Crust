import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Twin
-- A copy of `MoulinUnaided.Proof.EngineWire.Shape`, cut to what is used here, with no constant changed.
/-! # The parties' code has the order of echoes, and it reads only its own parts of a reply -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {β γ : Type} {new : Prop} {Q : Stage → γ → γ → Prop} {σ : Stage} {D : Scene G} {j : Party G}

theorem Twins.end {p p' : Prop} {i : Decidable p} {i' : Decidable p'} {Q : Stage → Unit → Unit → Prop} (h : Q σ () ()) (e : p = p' := by rfl) :
    Twins (G := G) True new Q σ (@_root_.guard _ _ p i) (@_root_.guard _ _ p' i') := by
  subst e
  obtain rfl : i = i' := Subsingleton.elim ..
  cases i
  exacts [.ret trivial, .ret h]
theorem twins_exchange {n : ℕ} {m : Sent G} {f f' : Got G × Scene G → Steps G γ} (a : σ.Ok m.echo) (b : ¬ Opens m.echo)
    (h : ∀ r r' V, Hears True new m.echo r r' →
      Twins True new Q (σ.next m.echo) (f (r, { D with V := V })) (f' (r', { D with V := V }))) :
    Twins True new Q σ (D.exchange j n m >>= f) (D.exchange j n m >>= f') := by
  simp only [Scene.exchange, bind_assoc, pure_bind]
  refine Twins.send a (fun c => b c.2) fun r r' e => ?_
  rw [← e.1]
  exact .guard (h r r' _ e)
theorem twins_tossed {n : ℕ} {m : Sent G} {f f' : Got G × Scene G → Steps G γ} (a : σ.Ok m.echo)
    (h : ∀ r r' V, Hears True new m.echo r r' →
      Twins True new Q (σ.next m.echo) (f (r, { D with V := V })) (f' (r', { D with V := V }))) :
    Twins True new Q σ (toss >>= fun c => D.exchange j n { m with coin := some c } >>= f)
      (toss >>= fun c => D.exchange j n { m with coin := some c } >>= f') := by
  simp only [Scene.exchange, bind_assoc, pure_bind]
  refine Twins.toss (m := m) a (fun _ => rfl) (fun _ => rfl) fun r r' e => ?_
  rw [← e.1]
  exact .guard (h r r' _ e)
theorem twins_opening {e : Echo} {f f' : Coins G → Steps G γ} (a : σ.Ok (some e)) (o : Opens (some e))
    (h : ∀ c, Twins True new Q (σ.next (some e)) (f c) (f' c)) :
    Twins True new Q σ (toss >>= fun c => opening e c >>= f) (toss >>= fun c => opening e c >>= f') :=
  Twin.toss { echo := some e } (fun r => (f r.coin).run) (fun r => (f' r.coin).run) a fun r r' x => by
    rw [← x.2.2.2.2 ⟨trivial, o⟩]; exact h _
/-- The rounds of the program. -/
def Stage.Inner (σ : Stage) : Prop := 2 ≤ σ.n ∧ σ.k ≤ 2 ∧ σ.left = none
theorem Stage.Inner.ok (h : σ.Inner) : σ.Ok none := ⟨⟨nofun, fun e => by have := h.1; omega⟩, nofun, by simp [h.2.2]⟩
theorem Stage.Inner.next (h : σ.Inner) : (σ.next none).Inner := ⟨by have := h.1; simp [Stage.next]; omega, h.2.1, by simp [Stage.next, h.2.2]⟩
theorem twins_shows {v y y'} (hy : j ∈ D.t.new → y = y') (p : Rounds G (Option β)) {say} (hp : p.Lists say) (h seen) (hσ : σ.Inner) :
    Twins True new (fun σ a b => σ.Inner ∧ a = b) σ (D.shows j v y p h seen) (D.shows j v y' p h seen) := by
  induction p generalizing say h seen σ with
  | done b => exact .pure ⟨hσ, rfl⟩
  | step toss s u k ih =>
    obtain ⟨rfl, -, hk⟩ := hp
    have e (i : Decidable (s ∧ j ∈ D.t.new)) : @ite _ _ i (said h.g y') 0 = @ite _ _ i (said h.g y) 0 := by
      split_ifs with c
      exacts [by rw [hy c.2], rfl]
    rw [Scene.shows, Scene.shows, e]
    refine Twins.send (m := ⟨_, none, 0, none⟩) hσ.ok (fun c => absurd c.2 (show ¬ Opens none by simp [Opens])) fun r r' x => ?_
    rw [← x.1, ← x.2.2.1]
    exact .guard (ih _ (hk _) _ _ hσ.next)
/-- What two parties keep. -/
def Keeps (new : Prop) (a b : Kept G) : Prop := { a with given := 0 } = { b with given := 0 } ∧ (new → a.given = b.given)
def Ends (new : Prop) (σ : Stage) (a b : Kept G) : Prop := σ.left = some 0 ∧ Keeps new a b
def Stage.Late (σ : Stage) : Prop := 2 ≤ σ.n ∧ σ.k ≤ 3 ∧ σ.left = none
theorem twins_middle {v y y' lo} {r r' : Got G} {e} (x : Hears True (j ∈ D.t.new) e r r') (hy : j ∈ D.t.new → y = y')
    (hL : ∀ cells g, (D.L.run cells g).Lists D.t.to.isSome) (hσ : σ.Inner) :
    Twins True (j ∈ D.t.new) (fun σ a b => σ.Late ∧ Keeps (j ∈ D.t.new) a.1 b.1 ∧ a.2 = b.2) σ
      (D.middle j v y lo r) (D.middle j v y' lo r') := by
  unfold Scene.middle
  rw [← x.1, ← x.2.2.1]
  refine (twins_shows hy _ (hL ..) _ _ hσ).bind ?_
  rintro σ ⟨_ | out, h, seen⟩ _ ⟨hσ, rfl⟩
  · exact .fail
  refine twins_opening ⟨⟨nofun, fun e => by have := hσ.1; omega⟩, ?_, by simp [hσ.2.2]⟩ (by simp [Opens]) fun c =>
    .pure ⟨⟨by have := hσ.1; simp [Stage.next]; omega, le_rfl, by simp [Stage.next, hσ.2.2]⟩, ⟨rfl, hy⟩, rfl⟩
  rintro _ ⟨⟩
  exact ⟨by have := hσ.2.1; simp [Echo.rank]; omega, nofun, by have := hσ.1; omega⟩
theorem twins_back {F F' : Front G} {x m mw me} (e : { F with kept := F'.kept } = F') (k : Keeps new F.kept F'.kept) (hσ : σ.Late) :
    Twins True new (Ends new) σ (F.back j x m mw me toss) (F'.back j x m mw me toss) := by
  rw [← e]
  unfold Front.back
  refine .guard (.quiet (.family fun _ => .family fun _ => .elt (.interval _)) fun cu =>
    .quiet (.family fun _ => .family fun _ => .elt (.drawn _)) fun ga => ?_)
  refine twins_exchange ⟨⟨nofun, fun e => by have := hσ.1; omega⟩, nofun, by simp [hσ.2.2]⟩ (by simp [Opens]) fun r r' V _ => ?_
  refine twins_opening ⟨⟨nofun, fun e => by have := hσ.1; simp [Stage.next] at e; omega⟩, ?_, by simp [Stage.next, hσ.2.2]⟩
    (by simp [Opens]) fun c => .guard ?_
  · rintro _ ⟨⟩
    exact ⟨by have := hσ.2.1; simp [Echo.rank, Stage.next]; omega, nofun, by simp [Stage.next]⟩
  refine Twins.bind (Q := fun σ _ _ => σ.left = some 0) (.guard ?_) fun σ _ _ h => .pure ⟨h, k⟩
  refine twins_exchange ⟨⟨nofun, fun e => by simp [Stage.next] at e⟩, nofun, by simp [Stage.next]⟩ (by simp [Opens]) fun r r' V _ => ?_
  exact Twins.end (by simp [Stage.next])
theorem twins_party (x) (hL : ∀ cells g, (D.L.run cells g).Lists D.t.to.isSome) :
    Twins True (j ∈ D.t.new) (Ends (j ∈ D.t.new)) ⟨0, 0, none, D.t.to.isSome⟩ (D.party j x) (D.party j x) := by
  refine Twins.bind (Q := fun σ F F' => σ.Late ∧ Keeps (j ∈ D.t.new) F.kept F'.kept ∧ { F with kept := F'.kept } = F') ?_
    fun σ F F' h => .quiet (.secrets ..) fun y => twins_back h.2.2 h.2.1 h.1
  unfold Scene.front
  refine twins_exchange ⟨⟨nofun, nofun⟩, nofun, nofun, nofun⟩ (by simp [Opens]) fun r r' V h1 => ?_
  dsimp only
  rw [← h1.2.1]
  refine .quiet (.family fun _ => .family fun _ => .elt (.drawn _)) fun ga => ?_
  refine twins_tossed (m := ⟨_, some .one, _, none⟩) ⟨by simp [Stage.next], by simp [Stage.next, Echo.rank], by simp [Stage.next]⟩
    fun r2 r2' V2 h2 => .guard ?_
  rw [← h2.2.2.2.2 ⟨trivial, by simp [Opens]⟩]
  refine .quiet .unif fun u => .quiet (.family fun _ => .elt (.drawn _)) fun pm => ?_
  refine Twins.bind (Q := fun σ a b => σ.Inner ∧ (∃ e, Hears True (j ∈ D.t.new) e a.1 b.1) ∧ a.2 = b.2 ∧ a.2.t = D.t ∧ a.2.L = D.L)
    (.guard (twins_exchange ?_ ?_ fun r3 r3' V3 h3 => ?_)) ?_
  · dsimp only; split_ifs with c <;> simp [Stage.Ok, Stage.next, Echo.rank, c]
  · dsimp only; split_ifs <;> simp [Opens]
  · dsimp only
    rw [← h3.1]
    refine .guard (.pure ⟨?_, ⟨_, h3⟩, rfl, rfl, rfl⟩)
    split_ifs <;> simp [Stage.Inner, Stage.next, Echo.rank]
  rintro σ ⟨r3, D3⟩ ⟨r3', _⟩ ⟨hσ, ⟨e, h3⟩, rfl, ht, hl⟩
  dsimp only at ht hl h3 ⊢
  have hb : D3.back j r3' = D3.back j r3 := by funext y; rw [Scene.back, Scene.back, h3.2.1]
  rw [hb, ← h3.1]
  have := fun v => twins_middle (v := v) (D := D3) (j := j) (lo := x.loose)
    (y := r2.given) (y' := r2'.given) (by rw [ht]; exact h3) (by rw [ht]; exact h2.2.2.2.1) (by rw [hl, ht]; exact hL) hσ
  rw [ht] at this
  refine (this _).bind ?_
  rintro σ ⟨k, D4⟩ ⟨k', _⟩ ⟨a, b, rfl⟩
  exact .pure ⟨a, b, rfl⟩
theorem twins_newcomer (c : ℕ) : Twins False True (Ends True) ⟨0, 0, some 9, True⟩ (newcomer j c) (newcomer j c) := by
  unfold newcomer
  refine .send (by simp [Stage.Ok]) (by simp) fun _ _ _ => .send (by simp [Stage.Ok, Stage.next, Echo.rank]) (by simp) fun r2 r2' h2 =>
    .send (by simp [Stage.Ok, Stage.next, Echo.rank]) (by simp) fun r3 r3' h3 => ?_
  rw [← h2.2.2.2.1 trivial, ← h3.2.2.1]
  refine .send (by simp [Stage.Ok, Stage.next]) (by simp) fun r4 r4' h4 => ?_
  rw [← h4.1]
  refine .guard ?_
  iterate 5 refine Twin.send {} _ _ (by simp [Stage.Ok, Stage.next]) (by simp) fun _ _ _ => ?_
  exact .ret ⟨by simp [Stage.next], rfl, fun _ => rfl⟩
theorem shapes : Shapes := fun _ _ _ t _ hρ ht =>
  ⟨fun x => Twin.shape (twins_party x (hρ t ht).lists), fun c => Twin.shape (twins_newcomer c)⟩
theorem nevers : Nevers := fun _ _ _ t _ x hρ ht e =>
  Twin.never (twins_party x (hρ t ht).lists) (by simp [scene, e])
end MoulinUnaided.EngineWire
