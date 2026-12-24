import SeedEngine.Setup.Proof.FollowHosts
/-! What moves keep, and what holds off the bad events. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Follow
open Finset Classical Common Setting
open Function hiding eval
variable {G : Setting} {L O : Type}

/-- The state `s'` comes after `s`. -/
structure After (s s' : G.State L) : Prop where
  input : ∀ m y, (s m).input = some y → (s' m).input = some y
  sent : ∀ m u, (s m).sent = some u → (s' m).sent = some u
  stored : ∀ m u, s m = .stored u → s' m = .stored u

theorem After.refl (s : G.State L) : After s s := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
theorem After.update {s : G.State L} {m} {a : G.Run L} (h1 : ∀ y, (s m).input = some y → a.input = some y)
    (h2 : ∀ u, (s m).sent = some u → a.sent = some u) (h3 : ∀ u, s m ≠ .stored u) : After s (update s m a) := by
  refine ⟨fun n y h => ?_, fun n y h => ?_, fun n y h => ?_⟩ <;> by_cases c : n = m
  · subst c; rw [update_self]; exact h1 y h
  · rwa [update_of_ne c]
  · subst c; rw [update_self]; exact h2 y h
  · rwa [update_of_ne c]
  · subst c; exact absurd h (h3 y)
  · rwa [update_of_ne c]

theorem after_move {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) : After s s' := by
  cases h with
  | idle | result | read => exact .refl s
  | start n _ _ _ e | name n _ _ _ e => exact .update (by simp [e, Run.input]) (by simp [e, Run.sent]) (by simp [e])
  | deal n _ _ _ _ e d | echo n _ _ _ e d =>
    subst d; exact .update (by rewrite [e]; exact fun _ h => h) (by simp [e, Run.sent]) (by simp [e])
  | finish n _ _ e =>
    exact .update (by rw [e]; split_ifs <;> exact fun _ h => h) (by rw [e]; split_ifs <;> exact fun _ h => h) (by simp [e])

theorem salt_move {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (f : Fine s) {m y} (k : saltOf (s m) = some y) :
    saltOf (s' m) = some y := by
  have up {n} {b : G.Run L} (e : saltOf b = saltOf (s n)) : saltOf (update s n b m) = some y := by
    by_cases c : m = n
    · subst c; rw [update_self, e, k]
    · rwa [update_of_ne c]
  cases h with
  | idle | result | read => exact k
  | start n _ _ _ e =>
    rwa [update_of_ne]
    rintro rfl
    rw [e] at k; cases k
  | name n salts i τ e =>
    refine up ?_
    simp [e, saltOf, Run.input, naming, (f n i τ (by rw [e]; rfl)).2]
  | deal n _ _ _ _ e d | echo n _ _ _ e d => subst d; exact up (by rw [e]; rfl)
  | finish n _ _ e => exact up (by rw [e]; split_ifs <;> rfl)

theorem After.names {s s' : G.State L} (h : After s s') {x} : x ∈ s.names → x ∈ s'.names :=
  fun ⟨m, i, e⟩ => ⟨m, i, h.input m _ e⟩
theorem After.named2 {s s' : G.State L} (h : After s s') : Named2 s → Named2 s' :=
  fun ⟨p, ⟨a, b⟩, c⟩ => ⟨p, ⟨h.names a, h.names b⟩, c⟩
theorem repeat_move {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (f : Fine s) : Repeat s → Repeat s' :=
  fun ⟨m, m', y, n, a, b⟩ => ⟨m, m', y, n, salt_move h f a, salt_move h f b⟩
theorem unfine_move {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (f : ¬ Fine s) : ¬ Fine s' := fun k => f fun m i τ e =>
  k m i τ ((h.owner m fun d => by rw [d] at e; cases e).trans e)
theorem After.matched {s s' : G.State (G.Link O)} (h : After s s') {r l} : Matched s r l → Matched s' r l :=
  fun ⟨m, u, a, b⟩ => ⟨m, u, h.sent m u a, b⟩

theorem input_of_sent {a : G.Run L} {u} (h : a.sent = some u) : a.input = some (u.party, u.named) := by
  cases a <;> cases h <;> rfl
theorem owner_of_input {a : G.Run L} {i x} (h : a.input = some (i, x)) : owner' a = some (i, x.1) := by
  cases a <;> cases h <;> rfl
theorem salt_of_input {a : G.Run L} {i x} (h : a.input = some (i, x)) : saltOf a = some (i, x.2 i) := by
  cases a <;> cases h <;> rfl

/-- No collision of names and no repeated salt, among runs of honest holders. -/
structure Good (s : G.State L) : Prop where
  fine : Fine s
  names : ¬ Named2 s
  salts : ¬ Repeat s

namespace Good
variable {s : G.State L} (h : Good s)
include h
theorem named {x x'} (a : x ∈ s.names) (b : x' ∈ s.names) (e : G.hashName x = G.hashName x') : x = x' :=
  by_contra fun n => h.names ⟨(x, x'), ⟨a, b⟩, n, e⟩
theorem once {m m' i x} (a : (s m).input = some (i, x)) (b : (s m').input = some (i, x)) : m = m' :=
  by_contra fun n => h.salts ⟨m, m', _, n, salt_of_input a, salt_of_input b⟩
theorem same {m m' u u'} (a : (s m).sent = some u) (b : (s m').sent = some u') (p : u.party = u'.party) (x : u.named = u'.named) :
    u = u' := by
  obtain rfl := h.once (input_of_sent a) (by rw [p, x]; exact input_of_sent b)
  exact Option.some.inj (a.symm.trans b)
theorem party {m u} (a : (s m).sent = some u) : u.party ∉ G.corrupt ∧ u.party ∈ G.holders u.named.1 :=
  h.fine m _ _ (owner_of_input (input_of_sent a))
end Good

theorem sent_of_stored {a : G.Run L} {u} (h : a = .stored u) : a.sent = some u := by rw [h]; rfl
theorem names_of_sent {s : G.State L} {m u} (h : (s m).sent = some u) : u.named ∈ s.names := ⟨m, _, input_of_sent h⟩

theorem find_spec {s : G.State L} {x test m u} (a : (s m).sent = some u) (b : u.named = x) (c : test u.party) :
    ∃ m u, (s m).sent = some u ∧ u.named = x ∧ test u.party ∧ s.find x test = some u := by
  have h : ∃ r, (∃ m, (s m).sent = some r) ∧ r.named = x ∧ test r.party := ⟨u, ⟨m, a⟩, b, c⟩
  obtain ⟨⟨n, e⟩, k⟩ := h.choose_spec
  exact ⟨n, _, e, k.1, k.2, dif_pos h⟩

/-- Each run that has stored was matched by its honest peers. -/
def Echoed (s : G.State (G.Link O)) : Prop := ∀ m r, s m = .stored r → ∀ l ∈ r.peers, l ∉ G.corrupt → Matched s r l

/-- The named values are copies and answers of runs on the input `x`. -/
def Copies (s : G.State (G.Link O)) (x : G.Named) (k : G.S → G.K) (t : G.Streams) : Prop :=
  (∀ U, ∀ j ∈ G.members x.1 U, j ∉ G.corrupt →
    ∃ m u, (s m).sent = some u ∧ u.named = x ∧ u.party ∈ G.members x.1 U ∧ k U = u.keys U) ∧
  ∀ j ∈ G.holders x.1, j ∉ G.corrupt → ∃ m u, (s m).sent = some u ∧ u.named = x ∧ u.party = j ∧
    ∀ l y, t j l y = (u.links l).2 (G.hashName x, s(j, l), .inr y)

theorem Copies.after {s s' : G.State (G.Link O)} {x k t} (c : Copies s x k t) (h : After s s') : Copies s' x k t :=
  ⟨fun U j a b => let ⟨m, u, e, r⟩ := c.1 U j a b; ⟨m, u, h.sent m u e, r⟩,
    fun j a b => let ⟨m, u, e, r⟩ := c.2 j a b; ⟨m, u, h.sent m u e, r⟩⟩

/-- Each honest holder has sent its MACs on the input of a run that has stored. -/
theorem Echoed.all {s : G.State (G.Link O)} (e : Echoed s) {m r} (h : s m = .stored r) {j} (a : j ∈ G.holders r.named.1)
    (b : j ∉ G.corrupt) : ∃ m u, (s m).sent = some u ∧ u.named = r.named ∧ u.party = j := by
  by_cases c : j = r.party
  · exact ⟨m, r, sent_of_stored h, rfl, c.symm⟩
  · obtain ⟨n, u, k, p, x, -⟩ := e m r h j (mem_erase.2 ⟨c, a⟩) b
    exact ⟨n, u, k, x, p⟩

theorem Echoed.copies (ok : G.Ok) {s : G.State (G.Link O)} (e : Echoed s) {m r} (h : s m = .stored r) :
    Copies s r.named (namedKeys s r.named) (namedStreams s r.named) := by
  refine ⟨fun U j a b => ?_, fun j a b => ?_⟩
  · obtain ⟨n, u, k, x, p⟩ := e.all h ((ok _ U).1 a) b
    obtain ⟨n, u, k, x, p, f⟩ := find_spec (test := (· ∈ G.members r.named.1 U)) k x (p ▸ a)
    exact ⟨n, u, k, x, p, by simp [namedKeys, f]⟩
  · obtain ⟨n, u, k, x, p⟩ := e.all h a b
    obtain ⟨n, u, k, x, p, f⟩ := find_spec (test := (· = j)) k x p
    exact ⟨n, u, k, x, p, fun l y => by simp only [namedStreams, f, Option.map_some, Option.getD_some]⟩

/-- A run that has stored holds the named keys. -/
theorem Copies.keys (ok : G.Ok) {s : G.State (G.Link O)} (g : Good s) (e : Echoed s) {m r} (h : s m = .stored r) {k t}
    (c : Copies s r.named k t) {U} (a : r.party ∈ G.members r.named.1 U) : k U = r.keys U := by
  obtain ⟨n, u, b, x, p, d⟩ := c.1 U _ a (g.party (sent_of_stored h)).1
  rw [d]
  by_cases q : u.party = r.party
  · rw [g.same b (sent_of_stored h) q x]
  · obtain ⟨n', u', b', p', x', -, w⟩ := e m r h u.party (mem_erase.2 ⟨q, (ok _ U).1 p⟩) (g.party b).1
    obtain rfl := g.same b b' p'.symm (x.trans x'.symm)
    have := congrFun w U
    simpa [Live.both, common, x, a, p] using this

/-- It was given the named answers. -/
theorem Copies.streams {s : G.State (G.Link O)} (g : Good s) {m r} (h : s m = .stored r) {k t} (c : Copies s r.named k t) (l y) :
    t r.party l y = (r.links l).2 (r.head.name, s(r.party, l), .inr y) := by
  obtain ⟨n, u, b, x, p, d⟩ := c.2 _ (g.party (sent_of_stored h)).2 (g.party (sent_of_stored h)).1
  rw [d, g.same b (sent_of_stored h) p x]; rfl

/-- A run that has stored reads the pair `a` under the name `n` at the origin `o` and the input `x`. -/
def Pin (s : G.State (G.Link O)) (n : G.Dg) (a : Sym2 G.H) (o : O) (x : G.Named) : Prop :=
  ∃ m r l, s m = .stored r ∧ l ∈ r.peers ∧ l ∉ G.corrupt ∧ x = r.named ∧ n = G.hashName x ∧ a = s(r.party, l) ∧ o = (r.links l).1

theorem Pin.name {s : G.State (G.Link O)} {n a o x} (p : Pin s n a o x) : n = G.hashName x :=
  let ⟨_, _, _, _, _, _, _, e, _⟩ := p; e
theorem Pin.after {s s' : G.State (G.Link O)} {n a o x} (p : Pin s n a o x) (h : After s s') : Pin s' n a o x :=
  let ⟨m, r, l, e, k⟩ := p; ⟨m, r, l, h.stored m r e, k⟩
theorem Pin.unique {s : G.State (G.Link O)} (g : Good s) (e : Echoed s) {n a o x o' x'} (p : Pin s n a o x) (p' : Pin s n a o' x') :
    o = o' ∧ x = x' := by
  obtain ⟨m, r, l, h, hl, cl, rfl, rfl, rfl, rfl⟩ := p
  obtain ⟨m', r', l', h', -, -, rfl, hn, ha, rfl⟩ := p'
  have x := g.named (names_of_sent (sent_of_stored h)) (names_of_sent (sent_of_stored h')) hn
  refine ⟨?_, x⟩
  rcases Sym2.eq_iff.1 ha with ⟨a, rfl⟩ | ⟨rfl, b⟩
  · rw [g.same (sent_of_stored h) (sent_of_stored h') a x]
  · obtain ⟨n, u, k, p, y, w, -⟩ := e m r h l hl cl
    rw [← g.same k (sent_of_stored h') (p.trans b) (y.trans x), w]

end SeedEngine.Setup.Proof.Follow
