import ExactSeeds.Prep.Proof.KeyDrawsUser
import ExactSeeds.Prep.Proof.KeyDrawsFront
/-! # The names of the list have reached the round of the seed, and all names with keys were started -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (put User Adv Both Hash Call acts front frontBy simulatorBy)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {L : Reading G} {A : Rho → Mat} {c g : ℕ}
  {K : Link G c g} {when : G.Place → ℕ} {seed : ℕ} {w : Seen G} {S : Finset G.Name} {u : Book G c g × Low G}
  {runs : G.H → ℕ → G.Mirror}

/-- An honest holder has taken replies to all rounds before the round of the seed under the name. -/
def Reached (seed : ℕ) (w : Seen G) (rid : G.Dg) : Prop := ∃ i ∉ G.corrupt, ∃ n, w.name i n = some rid ∧ seed ≤ w.taken i n + 1
/-- The note of the environment fits the ideal step, and each record has an input that was started and hashes to its name. -/
structure Known (w : Seen G) (S : Finset G.Name) (s : G.Func) (T : Tb G) : Prop where
  count : s.count = w.salts
  salt : ∀ i, s.salt i ≠ none → i ∉ G.corrupt
  name : ∀ i n, w.name i n ≠ none → i ∉ G.corrupt ∧ (n < s.count i ∨ n = s.count i ∧ s.salt i = none)
  stand : ∀ i n rid, On (s.stand i n) rid → w.name i n = some rid
  record : ∀ rid R, s.records rid = some R → R.x ∈ S ∧ T (.name R.x) = some rid
theorem known_stays : Stays (Known w S) := fun _ _ _ _ f t h =>
  ⟨f.count.trans h.count, f.salt ▸ h.salt, f.salt ▸ f.count ▸ h.name, fun i n rid o => h.stand i n rid (f.stand i n rid o),
    fun rid R' e => let ⟨R, a, b, _⟩ := f.back rid R' e; b ▸ (h.record rid R a).imp_right (t _ _)⟩
variable (when seed) in
/-- The runs that the simulator of the engine keeps fit the note of the environment. -/
def Mirrors (w : Seen G) (runs : G.H → ℕ → G.Mirror) : Prop := ∀ i n L, runs i n = .joining L ∨ runs i n = .live L →
  w.name i n = some L.view.rid ∧ L.view.len ≤ w.taken i n ∧ L.req.prog.round = when ∧ seed ≤ L.req.prog.last + 1
theorem Mirrors.put {w'} (h : Mirrors when seed w runs) {i n m}
    (old : ∀ j k, ¬ (j = i ∧ k = n) → w'.name j k = w.name j k ∧ w'.taken j k = w.taken j k) (new : ∀ L, m = .joining L ∨ m = .live L →
      w'.name i n = some L.view.rid ∧ L.view.len ≤ w'.taken i n ∧ L.req.prog.round = when ∧ seed ≤ L.req.prog.last + 1) :
    Mirrors when seed w' (put runs i n m) := fun j k L e => by
  rw [put_eq] at e
  split_ifs at e with a
  · exact a.1 ▸ a.2 ▸ new L e
  · rw [(old j k a).1, (old j k a).2]
    exact h j k L e
theorem Mirrors.over (h : Mirrors when seed w runs) (i n) : Mirrors when seed w (Setting.put runs i n .over) :=
  h.put (fun _ _ _ => ⟨rfl, rfl⟩) (by rintro _ (e | e) <;> cases e)
variable (when seed) in
/-- A call that may bring a draw is on a name that has reached the round of the seed. -/
def Allowed (w : Seen G) : G.Adv → Prop
  | .show rid places => (∃ p ∈ places, seed ≤ when p) → Reached seed w rid
  | .judge i n (some _) => ∀ rid, w.name i n = some rid → Reached seed w rid
  | _ => True
theorem allowed_calm (x) (h : Calm x) : Allowed when seed w x := by
  unfold Allowed
  split
  exacts [h.elim, h.elim, trivial]
variable (when seed) in
abbrev Fit (w : Seen G) (S : Finset G.Name) (u : Book G c g × Low G) := Inv when (Reached seed w) (Known w S) u.1 u.2
theorem Fit.to {w' S'} (h : Fit when seed w S u) (a : ∀ n, Reached seed w n → Reached seed w' n)
    (b : Known w' S' u.2.2.1.1 u.2.2.2) : Fit when seed w' S' u :=
  ⟨h.nodup, fun n m => a n (h.good n m), h.seen, h.keyed, h.page, h.record, b⟩
theorem Fit.more (h : Fit when seed w S u) (S') : Fit when seed w (S ∪ S') u := h.to (fun _ => id)
  ⟨h.side.count, h.side.salt, h.side.name, h.side.stand, fun rid R e => (h.side.record rid R e).imp_left (mem_union_left _)⟩
theorem allowed_show (h : Fit when seed w S u) {i n rid r} {P : G.Program} (a : w.name i n = some rid) (b : r ≤ w.taken i n + 1)
    (e : P.round = when) (places) (hp : ∀ p ∈ places, P.round p ≤ r) : Allowed when seed w (.show rid places) :=
  fun ⟨p, m, late⟩ => ⟨i, (h.side.name i n (a.trans_ne nofun)).1, n, a, late.trans ((e ▸ hp p m).trans b)⟩

variable (hK : ∀ P, K.seed P = seed) (hX : ∀ x y, X.parse x = some y → y.prog.round = when ∧ seed ≤ y.prog.last + 1)
include hK in
theorem fit_adv {x} (a : Allowed when seed w x) (h : Fit when seed w S u) :
    ∀ r ∈ (mid X M L A K (.inr x) u).support, Fit when seed w S r.2 := by
  refine mid_adv known_stays hK ?_ h
  unfold Due
  split
  exacts [a, fun rid o => a rid (h.side.stand _ _ _ o), trivial]
include hK in
theorem fit_acts {α : Type} {p : G.Acts α} {P} (a : Walk (Allowed when seed w) p P) (h : Fit when seed w S u) :
    ∀ r ∈ (lawWith (mid X M L A K) (acts p) u).support, P r.1 ∧ Fit when seed w S r.2 :=
  (a.runs (h := fun x => mid X M L A K (.inr x)) (pre := fun _ _ => True) (fun _ _ a i => ⟨trivial, fit_adv hK a i⟩) h).right
    (pre := fun _ _ => True) |>.mem
include hX in
theorem fit_user {x} (h : Fit when seed w S u) {r} (m : r ∈ (mid X M L A K (.inl x) u).support)
    (still : ∀ {s s' T}, Does X s s' T x r.1 → s'.count = s.count ∧ s'.salt = s.salt ∧ s'.stand = s.stand ∧ s'.records = s.records) :
    Fit when seed w S r.2 := by
  obtain ⟨book, l, ⟨s, v⟩, T⟩ := u
  obtain ⟨s', T', e, d, t, j⟩ := mid_user (fun x y e => (hX x y e).1) h m
  obtain ⟨a, b, c, d⟩ := still d
  rw [e]
  exact j (fun _ => id) (known_stays _ _ _ _ (.same a b (fun _ _ _ => c ▸ id) d) t h.side)
include hX in
theorem fit_draw {i} (h : Fit when seed w S u) {r} (m : r ∈ (mid X M L A K (.inl (.draw i)) u).support) :
    Fit when seed (Seen.next (.draw i) r.1 w) S r.2 := by
  obtain ⟨_ | a, u'⟩ := r
  · exact fit_user hX h m id
  obtain ⟨book, l, ⟨s, v⟩, T⟩ := u
  obtain ⟨s', T', e, ⟨bad, count, salt, stand, records⟩, t, j⟩ := mid_user (fun x y e => (hX x y e).1) h m
  have k := h.side
  rw [e]
  refine j (fun _ => id) ⟨by rw [count, k.count]; rfl, fun n e => ?_, fun n o e => ⟨(k.name n o e).1, ?_⟩, stand ▸ k.stand,
    fun rid R e => (k.record rid R (records ▸ e)).imp_right (t _ _)⟩ <;> by_cases b : n = i
  · exact b ▸ bad
  · exact k.salt n (salt n b ▸ e)
  · subst b
    rw [count, update_self]
    exact .inl (Nat.lt_succ_of_le ((k.name n o e).2.elim le_of_lt fun a => a.1.le))
  · rw [count, update_of_ne b, salt n b]
    exact (k.name n o e).2
include hX in
theorem fit_refused {i x p} (h : Fit when seed w S u) {u'} (m : (none, u') ∈ (mid X M L A K (.inl (.start i x p)) u).support) :
    Fit when seed w S u' := by
  obtain ⟨book, l, ⟨s, v⟩, T⟩ := u
  obtain ⟨s', T', e, ⟨count, salt, stand, records⟩, t, j⟩ := mid_user (fun x y e => (hX x y e).1) h m
  have k := h.side
  cases e
  refine j (fun _ => id) ⟨count.trans k.count, fun n e => k.salt n ?_, fun n o e => ⟨(k.name n o e).1, ?_⟩, stand ▸ k.stand,
    fun rid R e => (k.record rid R (records ▸ e)).imp_right (t _ _)⟩
  · exact (salt n).elim (· ▸ e) fun a => (e a.2).elim
  · rw [count]
    exact (k.name n o e).2.imp_right (And.imp_right fun a => (salt n).elim (·.trans a) (·.2))
include hX in
theorem fit_started {i x p rid n} (h : Fit when seed w S u) {u'}
    (m : (some (rid, n), u') ∈ (mid X M L A K (.inl (.start i x p)) u).support) : n = w.salts i ∧ X.parse x ≠ none ∧
      Fit when seed { w with name := put w.name i (w.salts i) (some rid) } (S ∪ {x}) u' := by
  obtain ⟨book, l, ⟨s, v⟩, T⟩ := u
  obtain ⟨s', T', e, ⟨hn, had, hash, count, salt, stand, y, hy, B, q, hx, old, records⟩, t, j⟩ :=
    mid_user (fun x y e => (hX x y e).1) h m
  have k := h.side
  cases e
  dsimp only at hn hash stand old records k
  have hn' : n = w.salts i := hn.trans (congrFun k.count i)
  have free : w.name i n = none := by
    by_contra e
    exact (k.name i n e).2.elim hn.not_lt fun a => had a.2
  have keep {a b z} (e : w.name a b = some z) : put w.name i (w.salts i) (some rid) a b = some z := by
    rw [put_eq, if_neg, e]
    rintro ⟨rfl, rfl⟩
    rw [← hn', free] at e
    cases e
  refine ⟨hn', Option.mem_def.1 hy ▸ nofun, j (fun z ⟨a, bad, b, e, late⟩ => ⟨a, bad, b, keep e, late⟩)
    ⟨count.trans k.count, fun a e => k.salt a fun z => e ?_, fun a b e => ?_, fun a b z o => ?_, fun z R e => ?_⟩⟩
  · rw [salt]
    by_cases v : a = i
    exacts [v ▸ update_self .., (update_of_ne v ..).trans z]
  · dsimp only at e
    rw [put_eq] at e
    rw [count, salt]
    split_ifs at e with v
    · obtain ⟨rfl, rfl⟩ := v
      exact ⟨k.salt _ had, .inr ⟨(congrFun k.count _).symm, update_self ..⟩⟩
    · refine (k.name a b e).imp_right (Or.imp_right (And.imp_right fun z => ?_))
      by_cases v : a = i
      exacts [v ▸ update_self .., (update_of_ne v ..).trans z]
  · rw [stand, put_eq] at o
    split_ifs at o with v
    · obtain ⟨rfl, rfl⟩ := v
      rcases o with o | ⟨_, o⟩ <;> cases o
      exact (put_eq ..).trans (if_pos ⟨rfl, hn'⟩)
    · exact keep (k.stand a b z o)
  · rw [records] at e
    by_cases v : z = rid
    · subst v
      rw [update_self] at e
      cases e
      subst hx
      exact ⟨mem_union_right _ (mem_singleton_self _), hash⟩
    · exact (k.record z R (update_of_ne v _ s.records ▸ e)).imp (mem_union_left _) (t _ _)
end ExactSeeds.Prep.Key.Draws
