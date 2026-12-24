import Graupel.Turns.Whole.Proof.JoinTell
/-! Graupel with tokens, from ideal pads to stored shares: what each step keeps. -/
open Common Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Up.Setup E} {C : Caps} {G : Ground C S} {s s' : Memory S} {w w' : World C S}
  {ℓ ℓ' : State (seals C E)} {W : Content S} {B : Fixed S} {a : At S} {i : Fin 56} {j k : Graupel.Party} {r n : ℕ}
  {U : Task} {L : Listed Dig} {x : Input S} {h₀ : Option (Handle (seals C E))}

section
variable {T : Table E} {ρ : Seeds} {o : Pick} {ls : Ls}
theorem onZ_rank : (a.onZ T W ρ o ls).rank = 7 := by unfold At.onZ; split_ifs <;> rfl
theorem onZ_batch : (a.onZ T W ρ o ls).batch = W.toFixed := by unfold At.onZ; split_ifs <;> rfl
theorem onZ_i : (a.onZ T W ρ o ls).i = a.i := by unfold At.onZ; split_ifs <;> rfl
theorem onZ_hon : (a.onZ T W ρ o ls).hon G.R = W.hon G.R := by rw [Input.hon, onZ_batch]
theorem onZ_same {a' W' ρ' o' ls'} (e : a.onZ T W ρ o ls = At.onZ T a' W' ρ' o' ls') : W = W' ∧ a.i = a'.i := by
  unfold At.onZ at e; split_ifs at e
  exacts [⟨(Input.exact.inj e).1, (Input.exact.inj e).2.2.2⟩, ⟨(Input.z.inj e).1, (Input.z.inj e).2.2.2.1⟩]
theorem formed_onZ {y v} : G.Formed w k r y v (a.onZ T W ρ o ls) ↔ G.Responded w k r y v (a.onZ T W ρ o ls) W ρ ls a.i := by
  unfold At.onZ; split_ifs <;> rfl
end
structure Later (s s' : Memory S) : Prop where
  (holds : ∀ r k B, s.Holds r k B → s'.Holds r k B) (rank : ∀ r i, (s.tries r i).rank ≤ (s'.tries r i).rank) (log : s.log ⊆ s'.log)
  tasks : ∀ r U, (s.run r).task = some U → (s'.run r).task = some U
theorem Later.refl : Later s s := ⟨fun _ _ _ => id, fun _ _ => le_rfl, List.Subset.refl _, fun _ _ => id⟩
theorem Later.logged (m : Later s s') {e} (h : s.Logged e) : s'.Logged e :=
  let ⟨r, a, b⟩ := h; ⟨r, m.holds _ _ _ a, fun i u => (b i u).trans (m.rank ..)⟩
structure Grow (G : Ground C S) (h₀ : Option (Handle (seals C E))) (s s' : Memory S) (w w' : World C S) : Prop
    extends Later s s' where
  (lots : G.Keeps w.lots w'.lots) (asked : w.asked ⊆ w'.asked) (shown : w.shown ⊆ w'.shown)
  sent : ∀ x k y, w.sent x k = some y → w'.sent x k = some y ∧ w'.memo x k = w.memo x k
  content : ∀ B i k W, w.content B i k = some W → w'.content B i k = some W
  still : ∀ h st c, w.lots.stage h = .sealed st c → some h ≠ h₀ →
    w'.lots.stage h = .sealed st c ∧ w'.kept h = w.kept h ∧ w'.body h = w.body h
  has : ∀ U k y, w.Has U k y → w'.Has U k y
theorem Keeps.steers (g : G.Keeps ℓ ℓ') {o} (h : G.Steers ℓ W i o) : G.Steers ℓ' W i o :=
  ⟨fun k m => (g.firm _ _ (h.1 k m)).1, by
    rw [sum_congr rfl fun k m => by rw [g.seen fun b => h.1 k (mem_sdiff.2 ⟨m, b⟩)]]; exact h.2⟩
theorem Keeps.tau (g : G.Keeps ℓ ℓ') (f : ∀ k ∈ U.hon G.R, Firm ℓ (G.coin U k) ((L k).getD 0)) : G.tau ℓ' U L = G.tau ℓ U L := by
  unfold Ground.tau Up.joined
  rw [List.flatMap_congr fun k m => congrArg (List.ofFn ·.1) (g.seen fun b => f k (mem_sdiff.2 ⟨(mem_sort _).1 m, b⟩))]
theorem Steers.same {o o'} (h : G.Steers ℓ W i o) (h' : G.Steers ℓ W i o') : o = o' := h.2.symm.trans h'.2
namespace Grow
variable (g : G.Grow h₀ s s' w w')
include g
theorem all (h : s.All G.R B i n) : s'.All G.R B i n := fun k m => let ⟨r, a, b⟩ := h k m; ⟨r, g.holds _ _ _ a, b.trans (g.rank ..)⟩
theorem some (h : (w.sent x k).isSome) : (w'.sent x k).isSome := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 h; rw [(g.sent _ _ _ e).1]; rfl
theorem shows (h : Shown w W a) : Shown w' W a := ⟨h.1, g.content _ _ _ _ h.2.1, h.2.2.imp fun _ e => (g.sent _ _ _ e).1⟩
theorem full (h : G.Full w W i) : G.Full w' W i := fun k m => g.content _ _ _ _ (h k m)
theorem responded {y v ρ ls} (h : G.Responded w k r y v x W ρ ls i) : G.Responded w' k r y v x W ρ ls i :=
  let ⟨b, o, h1, h2, h3, h4, h5⟩ := h; ⟨b, o, g.shows h1, g.lots.steers h2, h3, h4, g.some h5⟩
theorem formed {y v} (h : G.Formed w k r y v x) : G.Formed w' k r y v x := by
  cases x
  · exact h
  · obtain ⟨b, o, h1, h2, h3⟩ := h; exact ⟨b, o, g.shows h1, g.lots.steers h2, h3⟩
  · obtain ⟨b, o, l, h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨b, o, l, g.shows h1, g.lots.steers h2, h3, h4, h5, g.some h6⟩
  · exact g.responded h
  · exact g.responded h
theorem sends {u} (e : w.sent x k = Option.some (r, u)) (h : G.Sent s w x k r u) : G.Sent s' w' x k r u :=
  ⟨g.asked h.1, h.2.1, g.holds _ _ _ h.2.2.1, h.2.2.2.1.trans (g.rank ..),
    h.2.2.2.2.imp fun _ u => ⟨(g.sent _ _ _ e).2.trans u.1, u.2.imp fun _ u => ⟨g.has _ _ _ u.1, g.formed u.2⟩⟩⟩
theorem fits {h} (m : G.Matches w W i h) : G.Matches w' W i h :=
  ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, g.lots.steers m.2.2.2.2.1,
    fun k u => (m.2.2.2.2.2.1 k u).imp fun _ e => (g.sent _ _ _ e).1, m.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.1,
    fun k u => g.has _ _ _ (m.2.2.2.2.2.2.2.2.1 k u), m.2.2.2.2.2.2.2.2.2⟩
theorem coined (h : G.Coined w r j U L) : G.Coined w' r j U L :=
  ⟨h.1, ⟨h.2.1.1, h.2.1.2.imp (g.has _ _)⟩, g.shown h.2.2.1, let ⟨a, c, y, u, v, e⟩ := h.2.2.2; ⟨a, c, y, u, v, g.lots.opened _ _ _ e⟩⟩
theorem evaluated {tau v} (h : G.Evaluates w U L tau v) : G.Evaluates w' U L tau v :=
  ⟨fun k m => (g.lots.firm _ _ (h.1 k m)).1, h.2.1.trans (g.lots.tau h.1).symm, h.2.2⟩
theorem agreed (h : G.Agreed w U L) : G.Agreed w' U L := ⟨h.1, fun k m => g.shown (h.2 k m)⟩
theorem waiting {c} (h : G.Awaits w a B c) (n : a.handle ≠ h₀) : G.Awaits w' a B c :=
  ⟨h.1, let ⟨x, u, e, v⟩ := h.2; let ⟨e1, e2, e3⟩ := g.still _ _ _ e (u ▸ n); ⟨x, u, e1, e2 ▸ e3 ▸ v⟩⟩
theorem running {R : Run S} (h : G.Running s w r R) (n : ∀ j U c, R = .sealed j U c → handle none r ≠ h₀)
    (f : ∀ j B x, R = .ready j B x → ∀ i a c, s'.tries r i = .fixed a c → s.tries r i = .fixed a c) : G.Running s' w' r R := by
  cases R
  · trivial
  · obtain ⟨h1, h2, x, u, e⟩ := h; exact ⟨h1, ⟨h2.1, h2.2.imp (g.has _ _)⟩, x, u, (g.still _ _ _ e (u ▸ n _ _ _ rfl)).1⟩
  · exact g.coined h
  · exact ⟨g.coined h.1, g.evaluated h.2⟩
  · exact ⟨g.coined h.1, g.evaluated h.2⟩
  · exact ⟨⟨g.coined h.1.1, g.evaluated h.1.2⟩, fun i a c e => h.2 i a c (f _ _ _ rfl i a c e)⟩
theorem trying {y : Try S} (h : G.Trying s w r i y)
    (n : ∀ a B c, a.run = r → a.i = i → G.Awaits w a B c → a.handle ≠ h₀) : G.Trying s' w' r i y := by
  cases y
  · trivial
  · obtain ⟨h1, h2, B, h3, h4⟩ := h; exact ⟨h1, h2, B, g.holds _ _ _ h3, g.waiting h4 (n _ _ _ h1 h2 h4)⟩
  · obtain ⟨h1, h2, h3, ⟨c, h4, h5⟩, h6, h7, h8⟩ := h
    exact ⟨h1, h2, g.holds _ _ _ h3, ⟨c, h4, g.waiting h5 (n _ _ _ h1 h2 h5)⟩, h6, g.log h7, h8⟩
  · exact ⟨h.1, h.2.1, g.shows h.2.2⟩
  · exact ⟨h.1, h.2.1, g.shows h.2.2.1, g.lots.steers h.2.2.2⟩
  · exact ⟨h.1, h.2.1, g.shows h.2.2.1, g.lots.steers h.2.2.2.1, g.some h.2.2.2.2⟩
  · exact ⟨h.1, h.2.1, g.shows h.2.2.1, g.lots.steers h.2.2.2.1, g.some h.2.2.2.2⟩
  · trivial
theorem staged {y} (h : G.Staged s w W i y) (n : ∀ ρ ct, (∀ k ∈ W.hon G.R, (w'.sent (.l W ρ i ct) k).isSome) →
    ∀ k ∈ W.hon G.R, (w.sent (.l W ρ i ct) k).isSome) : G.Staged s' w' W i y := by
  cases y
  exacts [h, ⟨g.fits h.1, fun ρ ct u => h.2 ρ ct (n ρ ct u)⟩, ⟨g.fits h.1, g.all h.2⟩, ⟨g.fits h.1, g.all h.2⟩,
    h.imp g.lots.steers g.all]
theorem opens {τ} (h : τ ∈ Tokens.opened G.N s.log) : τ ∈ Tokens.opened G.N s'.log := let ⟨e, m, u⟩ := h; ⟨e, g.log m, u⟩
theorem signed {mu} (h : G.Signed s mu) : G.Signed s' mu := let ⟨e, m, u, v⟩ := h; ⟨e, g.log m, u, fun j x => g.log (v j x)⟩
theorem source {st} (h : G.Source s w st) : G.Source s' w' st := by
  cases st
  exacts [let ⟨r, U, a, b⟩ := h; ⟨r, U, g.tasks _ _ a, b⟩, let ⟨B, a, b, c⟩ := h; ⟨B, a, g.asked b, c⟩]
theorem contents (h : G.Padded s w) {B i k W} (e : w.content B i k = Option.some W) : (w'.sent (.w B i) k).isSome ∧
    W.toFixed = B ∧ (k, W) ∈ s'.log ∧ ∃ h c y, (W.reply i).2 k = Option.some c ∧ w'.lots.stage h = .opened (.w (B.rid G.N) i k) (c, y) :=
  let ⟨h1, h2, h3, x, c, y, h4, h5⟩ := h.content _ _ _ _ e; ⟨g.some h1, h2, g.log h3, x, c, y, h4, g.lots.opened _ _ _ h5⟩

theorem padded (h : G.Padded s w) (e1 : w'.sent = w.sent) (e2 : w'.memo = w.memo) (e3 : w'.content = w.content) : G.Padded s' w' :=
  ⟨fun x k e => e2 ▸ h.memo x k (e1 ▸ e), fun x k r u e => g.sends (e1 ▸ e) (h.sent x k r u (e1 ▸ e)),
    fun _ _ _ _ e => g.contents h (e3 ▸ e)⟩
theorem reads : ∀ {c}, G.Read s w c → G.Read s' w' c
  | (_, _, .token _), ⟨k, W, a, b, c⟩ => ⟨k, W, g.holds _ _ _ a, g.content _ _ _ _ b,
      c.imp g.full fun c => ⟨c.1.imp fun _ => g.lots.steers, c.2.trans (g.rank ..)⟩⟩
  | (_, _, .noise ..), ⟨k, B, a, b⟩ => ⟨k, B, g.holds _ _ _ a, g.all b⟩
theorem drawn (h : G.Drawn s w) (e : w'.read = w.read) : G.Drawn s' w' := ⟨e ▸ h.once, fun c m => g.reads (h.read c (e ▸ m))⟩
theorem crew (h : G.Crewed w W i) (e : w'.t.crew (W.rid G.N, i) = w.t.crew (W.rid G.N, i)) :
    ∃ tk, w'.t.crew (W.rid G.N, i) = Option.some ⟨W.task.set, W.hon G.R, tk⟩ ∧
      ∀ k ∈ W.hon G.R, ∃ r u, w'.sent (.w W.toFixed i) k = Option.some (r, u) ∧ tk k = G.token r i #W.task.set :=
  let ⟨tk, a, b⟩ := h.1; ⟨tk, e.trans a, fun k m => let ⟨r, u, c, d⟩ := b k m; ⟨r, u, (g.sent _ _ _ c).1, d⟩⟩
theorem crewed (h : G.Crewed w W i) (e : w'.t.crew (W.rid G.N, i) = w.t.crew (W.rid G.N, i))
    (e' : w'.t.cleared (W.rid G.N, i) = w.t.cleared (W.rid G.N, i))
    (n : ∀ (a : At S) ρ o ls k, a.i = i → (w'.sent (a.onZ G.T W ρ o ls) k).isSome → (w.sent (a.onZ G.T W ρ o ls) k).isSome) :
    G.Crewed w' W i := ⟨g.crew h e, fun k a ρ o ls u l v => e' ▸ h.2 k a ρ o ls u l (n _ _ _ _ _ u v)⟩
theorem tests (h : G.Boxed s w) {τ} (m : (τ, k) ∈ w.t.tested) : ∃ (W : Content S) (r : ℕ), τ.1 = W.rid G.N ∧ G.Full w' W τ.2 ∧
    s'.Holds r k W.toFixed ∧ 7 ≤ (s'.tries r τ.2).rank :=
  let ⟨W, r, a, b, c, d⟩ := h.tested τ k m; ⟨W, r, a, g.full b, g.holds _ _ _ c, d.trans (g.rank ..)⟩
theorem begins (h : G.Boxed s w) {τ} (e : w.t.stage τ ≠ .new) :
    ∃ B : Fixed S, τ.1 = B.rid G.N ∧ .w B τ.2 ∈ w'.asked ∧ s'.All G.R B τ.2 3 :=
  let ⟨B, b, c, d⟩ := h.begun τ e; ⟨B, b, g.asked c, g.all d⟩
theorem counted {τ} (h : G.Counted s w τ) : G.Counted s' w' τ :=
  let ⟨a, B, b, c, d⟩ := h; ⟨g.opens a, B, b, g.asked c, g.all d⟩
theorem counts (h : G.Boxed s w) : w.t.used.length ≤ {τ | G.Counted s' w' τ}.ncard :=
  h.count.trans (Set.ncard_le_ncard (fun _ => g.counted) (Set.toFinite _))
theorem uses (h : G.Boxed s w) (e : ∀ U L, G.Agreed w U L → w'.base U L = w.base U L) {u} (m : u ∈ w.t.used) :
    ∃ (B : Fixed S) (i : Fin 56), G.Agreed w' B.task B.seals ∧ i.val / 7 ≤ B.task.nb ∧
      u = (w'.base B.task B.seals + i / 7, position i) ∧ s'.All G.R B i 3 :=
  let ⟨B, i, a, b, c, d⟩ := h.used u m; ⟨B, i, g.agreed a, b, e _ _ a ▸ c, g.all d⟩
theorem boxed' (h : G.Boxed s w) (e : w'.t.steps = w.t.steps) (e2 : w'.t.used = w.t.used) (e3 : w'.t.mus = w.t.mus)
    (e4 : ∀ U L, G.Agreed w U L → w'.base U L = w.base U L) (e5 : ∀ W i, (W.hon G.R).Nonempty → G.Full w' W i → G.Full w W i)
    (e6 : ∀ W ρ i ct, (∀ k ∈ W.hon G.R, (w'.sent (.l W ρ i ct) k).isSome) → ∀ k ∈ W.hon G.R, (w.sent (.l W ρ i ct) k).isSome)
    (e7 : ∀ (a : At S) W ρ o ls k, G.Full w W a.i → (w'.sent (a.onZ G.T W ρ o ls) k).isSome →
      (w.sent (a.onZ G.T W ρ o ls) k).isSome) : G.Boxed s' w' :=
  have e1 : w'.t.stage = w.t.stage := congrArg (·.1) e
  have e8 : w'.t.tested = w.t.tested := congrArg (·.2.2.1) e
  ⟨fun W i n f => e1 ▸ g.staged (h.staged W i n (e5 W i n f)) (e6 W · i), fun _ e => g.begins h (e1 ▸ e),
    fun _ m => g.uses h e4 (e2 ▸ m), e2 ▸ g.counts h, fun mu m => g.signed (h.mus mu (e3 ▸ m)),
    fun W i n f => g.crewed (h.crewed W i n (e5 W i n f)) (congrFun (congrArg (·.2.1) e) _) (congrFun (congrArg (·.2.2.2) e) _)
      fun a _ _ _ _ u => e7 a _ _ _ _ _ (u ▸ e5 W i n f),
    fun _ _ m => g.tests h (e8 ▸ m)⟩
theorem boxed (h : G.Boxed s w) (e : w'.t.steps = w.t.steps) (e2 : w'.t.used = w.t.used) (e3 : w'.t.mus = w.t.mus)
    (e4 : ∀ U L, G.Agreed w U L → w'.base U L = w.base U L) (e5 : ∀ W i, (W.hon G.R).Nonempty → G.Full w' W i → G.Full w W i)
    (e6 : ∀ W ρ i ct, (∀ k ∈ W.hon G.R, (w'.sent (.l W ρ i ct) k).isSome) → ∀ k ∈ W.hon G.R, (w.sent (.l W ρ i ct) k).isSome)
    (e7 : ∀ x k, x.rank = 7 → (w'.sent x k).isSome → (w.sent x k).isSome) : G.Boxed s' w' :=
  g.boxed' h e e2 e3 e4 e5 e6 fun _ _ _ _ _ _ _ => e7 _ _ onZ_rank
end Grow
theorem Sealed.firm (h : G.Sealed s w) (a : G.Agreed w U L) : ∀ k ∈ U.hon G.R, Firm w.lots (G.coin U k) ((L k).getD 0) :=
  fun k m => by obtain ⟨x, c, y, u, e⟩ := h.shown U L k (a.2 k m); rw [u]; exact firm_opened h.apart e
theorem Grow.based (g : G.Grow h₀ s s' w w') (z : G.Sealed s w) (h : G.Based w) (e1 : w'.made = w.made) (e2 : w'.base = w.base)
    (e3 : w'.t.blocks = w.t.blocks) (e4 : ∀ U L, G.Agreed w' U L → G.Agreed w U L) : G.Based w' :=
  ⟨e1 ▸ e3 ▸ h.made, fun U L a b => by rw [e3, e2, g.lots.tau (z.firm (e4 U L a))]; exact h.base U L (e4 U L a) b,
    fun U L U' L' b b' a a' => e2 ▸ h.apart U L U' L' b b' (e4 _ _ a) (e4 _ _ a')⟩
theorem Grow.sealed (g : G.Grow h₀ s s' w w') (z : G.Sealed s w) (a : Apart w'.lots)
    (b : ∀ h st y, w'.lots.stage h = .opened st y → w.lots.stage h = .opened st y ∨ G.Source s' w' st)
    (e : w'.shown = w.shown) : G.Sealed s' w' :=
  ⟨a, fun h st y u => (b h st y u).elim (fun u => g.source (z.honest h st y u)) id,
    fun U L k m => let ⟨h, c, y, u, v⟩ := z.shown U L k (e ▸ m); ⟨h, c, y, u, g.lots.opened _ _ _ v⟩⟩
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
