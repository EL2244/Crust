import MoulinCores.Witness.Engine.Honest.Meet
import SeedEngine.Proof.PlainRun
import SeedEngine.Proof.Layouts

/-! # An honest batch passes on the functionality -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain
namespace Drive

section Loops
variable {all : Bool} {α β σ Q ι : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s : σ}
/-- A uniform draw: all values serve, and `a₀` serves where one is enough. -/
theorem meet_unif [Fintype α] [Nonempty α] {Φ : α → Prop} (a₀ : α) (h : ∀ a, (all = false → a = a₀) → Φ a) : Meet all (unif α) Φ := by
  cases all
  · exact ⟨a₀, PMF.mem_support_uniformOfFintype _, h a₀ fun _ => rfl⟩
  · exact fun a _ => h a nofun
theorem det_seq {x : Q} {a : R x} {s' : σ} {f : R x → Prog Q R β} {Θ : β × σ → Prop} (e : h x s = .pure (a, s'))
    (k : Meet all (lawWith h (f a) s') Θ) : Meet all (lawWith h (call x >>= f) s) Θ := by
  rwa [lawWith_call_seq, e, PMF.pure_bind]
/-- A loop over the members of a finite set. The invariant reads the set of members that are done. -/
theorem foldSet [DecidableEq ι] {S : Finset ι} {f : β → ι → Prog Q R β} {Inv : Finset ι → β → σ → Prop}
    (step : ∀ D j b s, D ⊆ S → j ∈ S → j ∉ D → Inv D b s → Meet all (lawWith h (f b j) s) fun r => Inv (insert j D) r.1 r.2)
    {b : β} (i : Inv ∅ b s) : Meet all (lawWith h (S.toList.foldlM f b) s) fun r => Inv S r.1 r.2 := by
  have := Meet.foldlM (all := all) (h := h) (f := f) (Inv := fun d => Inv d.toFinset) S.toList [] (fun d j rest b s e i => by
    obtain ⟨a, na, -, m, -⟩ := MoulinCores.Honest.split_toList e
    have e' : (d ++ [j]).toFinset = insert j d.toFinset := by ext; simp [or_comm]
    rw [e']
    exact step _ j b s (fun l hl => (m l).2 (.inl (List.mem_toFinset.1 hl))) a (by simpa using na) i) (b := b) (s := s) (by simpa using i)
  simpa using this
theorem forSet [DecidableEq ι] {S : Finset ι} {f : ι → Prog Q R Unit} {Inv : Finset ι → σ → Prop}
    (step : ∀ D j s, D ⊆ S → j ∈ S → j ∉ D → Inv D s → Meet all (lawWith h (f j) s) fun r => Inv (insert j D) r.2)
    (i : Inv ∅ s) : Meet all (lawWith h (S.toList.forM f) s) fun r => Inv S r.2 := by
  have := Meet.forM (all := all) (h := h) (f := f) (Inv := fun d => Inv d.toFinset) S.toList [] (fun d j rest s e i => by
    obtain ⟨a, na, -, m, -⟩ := MoulinCores.Honest.split_toList e
    have e' : (d ++ [j]).toFinset = insert j d.toFinset := by ext; simp [or_comm]
    rw [e']
    exact step _ j s (fun l hl => (m l).2 (.inl (List.mem_toFinset.1 hl))) a (by simpa using na) i) (s := s) (by simpa using i)
  simpa using this
end Loops
variable {G : Setting} [G.Chosen]

/-! ## The run on values -/
section Values
variable {P : G.Program} {X : G.Profile} {h : G.Hand} {x x' : G.H → G.Priv} {e e' : G.Replies}
theorem run_named {r : ℕ} (he : ∀ p, 1 ≤ P.round p → P.round p ≤ r → e p = e' p) : P.run h x e r = P.run h x e' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    rw [run_succ, run_succ, ih fun p a b => he p a (by omega)]
    split_ifs with a b
    exacts [rfl, he p (by omega) a.le, rfl]
theorem loose_of {p} (h : P.target p ≠ none) : ∃ S φ o, P.role p = .loose S φ o := by
  unfold Program.target at h
  split at h
  exacts [⟨_, _, _, ‹_›⟩, (h rfl).elim]
theorem truth_priv (sh : P.Shape X) (hx : ∀ j ∈ P.preparers, x j = x' j) (p) : P.truth h x e p = P.truth h x' e p := by
  have := (sh.places p).1
  unfold Program.truth
  unfold Program.Fitted at this
  split
  · next j value er => rw [er] at this; rw [hx j this.2]
  all_goals rfl
theorem run_priv (sh : P.Shape X) (hx : ∀ j ∈ P.preparers, x j = x' j) (r : ℕ) : P.run h x e r = P.run h x' e r := by
  induction r with
  | zero => rfl
  | succ r ih => funext p; rw [run_succ, run_succ, ih, truth_priv sh hx]
variable (P) in
/-- The reply of the place is a public value. -/
def Shown (p : G.Place) : Prop := match P.role p with | .opened .. | .sum .. | .note .. => True | _ => False
theorem pub_congr (he : ∀ p, Shown P p → e p = e' p) : P.pub e = P.pub e' := funext fun p => by
  have := he p
  unfold Program.pub
  unfold Shown at this
  split <;> simp_all
theorem shown_round (sh : P.Shape X) {p} (hp : Shown P p) : 1 ≤ P.round p := by
  have := (sh.places p).1
  unfold Program.Fitted at this
  unfold Shown at hp
  split at hp <;> simp_all
theorem pub_before {k : ℕ} (he : ∀ p, Shown P p → P.round p < k → e p = e' p) : P.pub (P.before k e) = P.pub (P.before k e') :=
  pub_congr fun p hp => by
    unfold Program.before
    split_ifs with a
    exacts [he p hp a, rfl]
end Values

/-! ## Single calls -/
section Calls
variable (X : G.Profile) (M : G.Program → G.Matching) (hash : (z : G.Hash) → Hash.Ans G z) (y : G.Read → G.Entry)
/-- The adversary's side, with the entry given before each act. -/
def side (z : G.Adv) (s : G.Func) : PMF (Adv.Ans G z × G.Func) := lawWith (host X M hash) (handOn y z) s
variable {X M hash y} {s : G.Func} {rid : G.Dg} {n : ℕ} {B : G.Record} {j : G.H}
theorem side_go (a : s.stand j n = .joined rid) (b : s.records rid = some B) (c : B.Joined) : side X M hash y (.go j n) s =
    .pure ((), { s with stand := put s.stand j n (.going rid 1), went := put s.went j n (some (B.req.prog, rid)) }) := by
  simp only [side, handOn, pure_bind, lawWith_call, host, adversary, a, b, if_pos c]; rfl
theorem side_name (e) (b : s.records rid = some B) (c : B.Joined ∧ B.stage < B.req.prog.span) : side X M hash y (.name rid e) s =
    .pure ((), s.note rid { B with
      named := fun p => if B.req.prog.round p = B.stage + 1 ∧ B.req.prog.target p = none then e p else B.named p, stage := B.stage + 1 }) := by
  simp only [side, handOn, pure_bind, lawWith_call, host, adversary, b, if_pos c]; rfl
theorem side_show (places) (b : s.records rid = some B) : ∃ a, side X M hash y (.show rid places) s = .pure (a, s) ∧
    ∀ p how, B.Joined → p ∈ places → B.req.prog.round p ≤ B.stage + 1 → B.req.prog.Opens p how → (∃ j x, B.priv j = some x) →
      ∃ x, a p = B.req.prog.truth (B.hand (s.streams B.req.prog rid)) (B.privs x) (B.run (s.streams B.req.prog rid) x) p := by
  refine ⟨_, by simp only [side, handOn, pure_bind, lawWith_call, host, adversary, b]; rfl, fun p how c₁ c₂ c₃ c₄ c₅ => ?_⟩
  exact ⟨_, dif_pos ⟨c₁, c₂, c₃, .inr ⟨how, c₄⟩, c₅⟩⟩
theorem side_enter {r x} (e o) (a : s.stand j n = .going rid r) (b : s.records rid = some B) (c : B.priv j = some x)
    (d : j ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1) : ∃ en, side X M hash y (.enter j n e o) s =
    (unif G.Replies).map fun u =>
      let v := B.enter (s.streams B.req.prog rid) x j r (B.extend j r e) (y (B.req.prog.early j (Program.held j (s.streams B.req.prog rid)))) o u
      (v.1, { s.note rid v.2 with stand := put s.stand j n (.going rid (r + 1)), entry := en }) := by
  refine ⟨put (put s.entry j n (some y)) j n none, ?_⟩
  have e₁ : put s.entry j n (some y) j n = some y := by simp [put]
  simp only [side, handOn, lawWith_call_seq, host, user]
  refine (PMF.pure_bind _ _).trans ?_
  simp only [lawWith_call, host, adversary, a, b, c, e₁, if_pos d]
  rfl
theorem side_judge {r x g e y'} (a : s.stand j n = .going rid r) (b : s.records rid = some B) (c : B.priv j = some x)
    (d : B.Allows (s.streams B.req.prog rid) x e ∧ B.first.elim (s.made g = none) fun a => a.1 = g) (f : (B.first.map (·.2)).getD y' = y') :
    side X M hash y (.judge j n (some (g, e, fun _ => none, y'))) s = .pure ((), { s.note rid { B with first := some (g, y') } with
      stand := put s.stand j n (.passed (B.result (s.streams B.req.prog rid) x rid j g (fun _ => none) y'))
      made := update s.made g (some (B.outputs (s.streams B.req.prog rid) x rid))
      holds := fun l g' => s.holds l g' ∨ (l = j ∧ g' = g) }) := by
  simp only [side, handOn, pure_bind, lawWith_call, host, adversary, a, b, c, if_pos d, f]; rfl
end Calls

/-! ## The invariant -/
theorem put_apply {β : Type} (s : G.H → ℕ → β) (i n b l m) : put s i n b l m = if l = i ∧ m = n then b else s l m := by
  by_cases e : l = i <;> simp [put, e, update_apply]
section Invariant
variable (P : G.Program) (rule : Rule G) (rid g : G.Dg) (n : ℕ) (y : G.Read → G.Entry) (s₀ : G.Func) (B₀ : G.Record) (w : G.H → G.Priv) (zero : Prop)
/-- The values of the batch. -/
abbrev hand : G.Hand := B₀.hand (s₀.streams B₀.req.prog rid)
/-- The run before the round of the place. -/
abbrev prior (e : G.Replies) (p : G.Place) : G.Replies := P.run (hand rid s₀ B₀) w e (P.round p - 1)
/-- The private term of a sender. -/
abbrev secret (e : G.Replies) (p : G.Place) (j : G.H) : (G.kind (G.sort p)).V :=
  P.privately j (P.own j (hand rid s₀ B₀) (w j)) (prior P rid s₀ B₀ w e p) (y (P.early j (Program.held j (s₀.streams B₀.req.prog rid)))) p
/-- The place has the reply of an honest run. -/
def Right (e : G.Replies) (p : G.Place) : Prop :=
  (∀ how, P.Opens p how → e p = P.truth (hand rid s₀ B₀) w (prior P rid s₀ B₀ w e p) p) ∧
  (∀ j value, P.role p = .input j value → j ∈ G.plus.1 → e p = P.truth (hand rid s₀ B₀) w (prior P rid s₀ B₀ w e p) p) ∧
  ∀ S term ws cut b, P.role p = .sum S term ws cut b → ∃ d : G.H → (G.kind (G.sort p)).V,
    e p = rule p (fun j => if j ∈ S then cut (d j) else 0) ∧ (zero → d = 0) ∧
    ∑ j ∈ S, d j = ∑ j ∈ S, secret P rid y s₀ B₀ w e p j + P.summed (hand rid s₀ B₀) (prior P rid s₀ B₀ w e p) p
/-- What no call of the batch changes. -/
structure Base (s : G.Func) (B : G.Record) : Prop where
  record : s.records rid = some B
  kept : B.req = B₀.req ∧ B.car = B₀.car ∧ B.las = B₀.las ∧ B.priv = B₀.priv ∧ ¬ B.spoiled
  same : s.hid = s₀.hid ∧ s.known = s₀.known ∧ s.store = s₀.store ∧ s.count = s₀.count ∧ s.salt = s₀.salt ∧ s.stood = s₀.stood
  others : (∀ r, r ≠ rid → s.records r = s₀.records r) ∧ (∀ j m, m ≠ n → s.stand j m = s₀.stand j m) ∧ ∀ g', g' ≠ g → s.made g' = s₀.made g'
/-- The sender of an input or a note. -/
def Owner (p : G.Place) (j : G.H) : Prop := (∃ v, P.role p = .input j v ∧ j ∈ G.plus.1) ∨ ∃ v, P.role p = .note j v
/-- After `r` rounds with the values `e`, the preparers in `D` have entered the next round with the answers `m`. -/
structure Within (r : ℕ) (e : G.Replies) (D : Finset G.H) (m : G.H → G.Replies) (s : G.Func) (B : G.Record) : Prop where
  base : Base rid g n s₀ B₀ s B
  stage : B.stage = r ∧ B.first = none ∧ s.made g = none
  stand : ∀ j ∈ P.preparers, s.stand j n = .going rid (if j ∈ D then r + 2 else r + 1)
  named : ∀ p, 1 ≤ P.round p → P.round p ≤ r → B.named p = e p
  quiet : ∀ p, P.target p ≠ none → B.named p = 0 ∧ ∀ j, m j p = 0
  right : ∀ p, P.round p ≤ r → Right P rule rid y s₀ B₀ w zero e p
  given : ∀ j ∈ P.preparers, ∀ k, 1 ≤ k → (k ≤ r ∨ k = r + 1 ∧ j ∈ D) →
    ∃ e', B.given j k = some e' ∧ ∀ p, 1 ≤ P.round p → P.round p < k → e' p = e p
  own : ∀ p v, B.own p = some v → ∃ j, Owner P p j ∧ (P.round p ≤ r ∧ e p = v ∨ P.round p = r + 1 ∧ j ∈ D ∧ m j p = v)
  only : ∀ p j, (∃ l, l ≠ j ∧ Owner P p l) ∨ j ∉ D → m j p = 0
  input : ∀ p j value, P.role p = .input j value → j ∈ G.plus.1 → P.round p = r + 1 → j ∈ D →
    m j p = P.truth (hand rid s₀ B₀) w (prior P rid s₀ B₀ w e p) p
  later : ∀ p, r + 1 < P.round p → B.terms p = fun _ => none
  sums : ∀ p S term ws cut b, P.role p = .sum S term ws cut b → P.round p = r + 1 → ∃ d : G.H → (G.kind (G.sort p)).V,
    (∀ j, m j p = if j ∈ S ∧ j ∈ D then cut (d j) else 0) ∧
    (∀ j, B.terms p j = if j ∈ S ∧ j ∈ D then some (secret P rid y s₀ B₀ w e p j, d j) else none) ∧ (zero → d = 0) ∧
    (S ⊆ D → ∑ j ∈ S, d j = ∑ j ∈ S, secret P rid y s₀ B₀ w e p j + P.summed (hand rid s₀ B₀) (prior P rid s₀ B₀ w e p) p)

variable {P rule rid g n y s₀ B₀ w zero} {X : G.Profile} {r : ℕ} {e e' : G.Replies} {D : Finset G.H} {m : G.H → G.Replies} {s : G.Func} {B : G.Record}
theorem Base.streams (h : Base rid g n s₀ B₀ s B) : s.streams B.req.prog rid = s₀.streams B₀.req.prog rid := by
  simp only [Func.streams, h.same.1, h.same.2.1, h.kept.1]
theorem Base.hand_eq (h : Base rid g n s₀ B₀ s B) (t) : B.hand t = B₀.hand t := by
  simp only [Record.hand, h.kept.1, h.kept.2.1, h.kept.2.2.1]
theorem prior_congr {p : G.Place} (he : ∀ p', 1 ≤ P.round p' → P.round p' < P.round p → e p' = e' p') :
    prior P rid s₀ B₀ w e p = prior P rid s₀ B₀ w e' p := run_named fun p' a b => he p' a (by omega)
theorem Right.congr {p : G.Place} (h : Right P rule rid y s₀ B₀ w zero e p) (he : ∀ p', P.round p' ≤ P.round p → e p' = e' p') :
    Right P rule rid y s₀ B₀ w zero e' p := by
  have a : prior P rid s₀ B₀ w e p = prior P rid s₀ B₀ w e' p := prior_congr fun p' _ b => he p' b.le
  unfold Right secret at h ⊢
  rwa [← a, ← he p le_rfl]
/-- On right places the public values are those of the run. -/
theorem shown_eq (sh : P.Shape X) (right : ∀ p, P.round p ≤ r → Right P rule rid y s₀ B₀ w zero e p) {p} (hp : Shown P p) (hr : P.round p ≤ r) :
    e p = P.run (hand rid s₀ B₀) w e r p := by
  have one := shown_round sh hp
  rw [run_eq P _ _ _ one hr]
  split_ifs with f
  · have : ∃ how, P.Opens p how := by
      unfold Shown at hp; unfold Program.Formed at f; unfold Program.Opens
      split at hp <;> simp_all
    obtain ⟨how, o⟩ := this
    rw [(right p hr).1 how o]
    exact truth_congr P (run_before P _ _ _ (by omega) (by omega))
  · rfl
/-- What a preparer holds as it enters round `k` shows the public values of the run. -/
theorem pub_given (sh : P.Shape X) (right : ∀ p, P.round p ≤ r → Right P rule rid y s₀ B₀ w zero e p) {k r' : ℕ} (hk : k ≤ r + 1) (hr : k ≤ r' + 1)
    (he : ∀ p, 1 ≤ P.round p → P.round p < k → e' p = e p) :
    P.pub (P.before k e') = P.pub (P.before k (P.run (hand rid s₀ B₀) w e r')) := by
  rw [run_before P _ _ _ hr hk]
  exact pub_before fun p hp lt => (he p (shown_round sh hp) lt).trans (shown_eq sh right hp (by omega))
theorem owner_round (sh : P.Shape X) {p j} (h : Owner P p j) : 1 ≤ P.round p ∧ j ∈ P.preparers ∧ ¬ P.Formed p := by
  have := (sh.places p).1
  unfold Program.Fitted at this
  unfold Program.Formed
  rcases h with ⟨v, a, b⟩ | ⟨v, a⟩ <;> rw [a] at this ⊢
  exacts [⟨this.1, this.2, not_not.2 b⟩, ⟨this.1, this.2, not_false⟩]
theorem Owner.unique {p j l} (h : Owner P p j) (h' : Owner P p l) : j = l := by
  rcases h with ⟨v, a, -⟩ | ⟨v, a⟩ <;> rcases h' with ⟨v', a', -⟩ | ⟨v', a'⟩ <;> rw [a] at a' <;> cases a' <;> rfl
theorem sum_senders (sh : P.Shape X) {p S term ws cut b} (h : P.role p = .sum S term ws cut b) :
    1 ≤ P.round p ∧ S ⊆ P.preparers ∧ (S = ∅ → ∀ t e, P.summed t e p = 0) := by
  have := (sh.places p).1
  unfold Program.Fitted at this
  rw [h] at this
  refine ⟨this.1, this.2.1, fun z t e => ?_⟩
  have : ws = [] := by_contra fun x => by have := this.2.2.2 x; simp [z] at this
  simp [Program.summed, h, this, Program.linear]

variable {M : G.Program → G.Matching} {hash : (z : G.Hash) → Hash.Ans G z} {all : Bool}
/-- The standing premises. -/
structure Setup (X : G.Profile) (P : G.Program) (B₀ : G.Record) (w : G.H → G.Priv) : Prop where
  clean : G.corrupt = ∅
  shape : P.Shape X
  targets : P.targets = P.preparers
  short : P.tail = 0
  prog : B₀.req.prog = P
  priv : ∀ j ∈ P.preparers, B₀.priv j = some (w j)
theorem Base.prog (h : Base rid g n s₀ B₀ s B) (u : Setup X P B₀ w) : B.req.prog = P := by rw [h.kept.1, u.prog]
theorem Base.priv (h : Base rid g n s₀ B₀ s B) (u : Setup X P B₀ w) {j} (hj : j ∈ P.preparers) : B.priv j = some (w j) := by
  rw [h.kept.2.2.2.1, u.priv j hj]
theorem Base.joined (h : Base rid g n s₀ B₀ s B) (u : Setup X P B₀ w) : B.Joined := fun j hj _ => by
  rw [h.prog u, u.targets] at hj; rw [h.priv u hj]; rfl
theorem Base.privs (h : Base rid g n s₀ B₀ s B) (u : Setup X P B₀ w) (x) : ∀ j ∈ P.preparers, B.privs x j = w j := fun j hj => by
  simp [Record.privs, h.priv u hj]
theorem Within.run (h : Within P rule rid g n y s₀ B₀ w zero r e D m s B) (u : Setup X P B₀ w) (x) :
    B.run (s₀.streams B₀.req.prog rid) x = P.run (hand rid s₀ B₀) w e r := by
  rw [Record.run, h.base.prog u, h.base.hand_eq, h.stage.1, run_priv u.shape (h.base.privs u x), run_named h.named]
end Invariant

/-! ## One entry -/
section Enter
variable {B : G.Record} {t : G.Sets → G.Stream} {x : G.Priv} {j : G.H} {k : ℕ} {e o u : G.Replies} {y : G.Entry} {p : G.Place}
theorem enter_sum {S term ws cut b} (h : B.req.prog.role p = .sum S term ws cut b) :
    let a := B.req.prog.privately j (B.req.prog.own j (B.hand t) x) e y; let d := B.shownTerms t x j k a o u p
    (B.enter t x j k e y o u).1 p = (if B.req.prog.round p = k ∧ j ∈ S then cut d else 0) ∧ (B.enter t x j k e y o u).2.own p = B.own p ∧
    (B.enter t x j k e y o u).2.terms p = if B.req.prog.round p = k ∧ j ∈ S then update (B.terms p) j (some (a p, d)) else B.terms p := by
  simp [Record.enter, h]
theorem enter_input {l value} (h : B.req.prog.role p = .input l value) :
    let c := B.req.prog.round p = k ∧ l = j ∧ j ∈ G.plus.1; let v := B.req.prog.truth (B.hand t) (fun _ => x) e p
    (B.enter t x j k e y o u).1 p = (if c then v else 0) ∧ (B.enter t x j k e y o u).2.own p = if c then some v else B.own p := by
  simp only [Record.enter, h]
  by_cases a : B.req.prog.round p = k <;> by_cases b : l = j ∧ j ∈ G.plus.1 <;> simp [a, b]
theorem enter_note {l value} (h : B.req.prog.role p = .note l value) : let c := B.req.prog.round p = k ∧ l = j
    (B.enter t x j k e y o u).2.own p = (if c then some ((B.enter t x j k e y o u).1 p) else B.own p) ∧ (¬ c → (B.enter t x j k e y o u).1 p = 0) := by
  simp only [Record.enter, h]
  by_cases a : B.req.prog.round p = k <;> by_cases b : l = j <;> simp [a, b]
theorem enter_own (h : ¬ Owner B.req.prog p j ∨ B.req.prog.round p ≠ k) : (B.enter t x j k e y o u).2.own p = B.own p := by
  cases r : B.req.prog.role p with
  | input l v => exact (enter_input r).2.trans (if_neg fun ⟨a, b, c⟩ => h.elim (fun z => z (.inl ⟨v, b ▸ r, c⟩)) fun z => z a)
  | note l v => exact (enter_note r).1.trans (if_neg fun ⟨a, b⟩ => h.elim (fun z => z (.inr ⟨v, b ▸ r⟩)) fun z => z a)
  | _ => simp [Record.enter, r]
theorem enter_owned (h : Owner B.req.prog p j) (a : B.req.prog.round p = k) :
    (B.enter t x j k e y o u).2.own p = some ((B.enter t x j k e y o u).1 p) := by
  rcases h with ⟨v, r, c⟩ | ⟨v, r⟩
  · rw [(enter_input r).1, (enter_input r).2, if_pos ⟨a, rfl, c⟩, if_pos ⟨a, rfl, c⟩]
  · exact (enter_note r).1.trans (if_pos ⟨a, rfl⟩)
theorem enter_other {l} (h : Owner B.req.prog p l) (a : l ≠ j) : (B.enter t x j k e y o u).1 p = 0 := by
  rcases h with ⟨v, r, -⟩ | ⟨v, r⟩
  · exact (enter_input r).1.trans (if_neg fun z => a z.2.1)
  · exact (enter_note r).2 fun z => a z.2
theorem enter_terms (h : B.req.prog.round p ≠ k) : (B.enter t x j k e y o u).2.terms p = B.terms p := by
  cases r : B.req.prog.role p with
  | sum S term ws cut b => exact (enter_sum r).2.2.trans (if_neg fun z => h z.1)
  | _ => simp [Record.enter, r]
end Enter

section Steps
variable {P : G.Program} {rule : Rule G} {rid g : G.Dg} {n : ℕ} {y : G.Read → G.Entry} {s₀ : G.Func} {B₀ : G.Record} {w : G.H → G.Priv}
  {X : G.Profile} {r : ℕ} {e : G.Replies} {D : Finset G.H} {m : G.H → G.Replies} {s : G.Func} {B : G.Record}
  {M : G.Program → G.Matching} {hash : (z : G.Hash) → Hash.Ans G z} {all : Bool}
variable (P rid y s₀ B₀ w all) in
/-- Private terms and wires cancel at each sum place, where this is asked. -/
def Cancel : Prop := all = false → ∀ p S term ws cut b, P.role p = .sum S term ws cut b → ∀ (e : G.H → G.Replies) e',
  ∑ j ∈ S, P.privately j (P.own j (hand rid s₀ B₀) (w j)) (e j) (y (P.early j (Program.held j (s₀.streams B₀.req.prog rid)))) p +
    P.summed (hand rid s₀ B₀) e' p = 0

theorem Within.enter (h : Within P rule rid g n y s₀ B₀ w (all = false) r e D m s B) (u : Setup X P B₀ w) (hz : Cancel P rid y s₀ B₀ w all)
    (hr : r ≤ P.depth) {j} (hj : j ∈ P.preparers) (hD : j ∉ D) : Meet all (side X M hash y (.enter j n e 0) s) fun o =>
      ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) r e (insert j D) (update m j o.1) o.2 B' := by
  have hP := h.base.prog u
  obtain ⟨en, law⟩ := side_enter (X := X) (M := M) (hash := hash) (y := y) e 0 ((h.stand j hj).trans (by rw [if_neg hD])) h.base.record
    (h.base.priv u hj) (by rw [hP, h.stage.1]; exact ⟨hj, by omega, le_rfl⟩)
  rw [law, h.base.streams, hP]
  refine .map (meet_unif 0 fun U hU => ?_)
  set t := s₀.streams B₀.req.prog rid
  set e' := B.extend j (r + 1) e with he'
  set y' := y (P.early j (Program.held j t))
  set v := B.enter t (w j) j (r + 1) e' y' 0 U with hv
  have held (p) (a : 1 ≤ P.round p) (b : P.round p < r + 1) : e' p = e p := by
    rw [he', Record.extend, hP]
    split_ifs with c
    · rfl
    · obtain ⟨e'', x, z⟩ := h.given j hj r (by omega) (.inl le_rfl)
      rw [Nat.add_sub_cancel, x]; exact z p a (by omega)
  have pb (p) (a : P.round p = r + 1) : P.pub (P.before (P.round p) e') = P.pub (P.before (P.round p) (prior P rid s₀ B₀ w e p)) :=
    pub_given u.shape h.right a.le (by omega) fun p' b c => held p' b (a ▸ c)
  refine ⟨v.2, ⟨by simp [Func.note], h.base.kept, h.base.same, fun r' x => ?_, fun l k x => ?_, h.base.others.2.2⟩, h.stage, fun l hl => ?_, h.named,
    fun p z => ⟨(h.quiet p z).1, fun l => ?_⟩,
    h.right, fun l hl k a b => ?_, fun p x z => ?_, fun p l z => ?_, fun p l value a b c d => ?_, fun p a => ?_, fun p S term ws cut b a c => ?_⟩
  · exact (update_of_ne x ..).trans (h.base.others.1 r' x)
  · exact (put_apply ..).trans ((if_neg fun z => x z.2).trans (h.base.others.2.1 l k x))
  · refine (put_apply ..).trans ?_
    by_cases x : l = j
    · simp [x]
    · simp [x, h.stand l hl]
  · by_cases x : l = j
    · obtain ⟨S, φ, o, z⟩ := loose_of z
      rw [x, update_self, hv]
      simp [Record.enter, hP, z]
    · rw [update_of_ne x]; exact (h.quiet p z).2 l
  · rw [show v.2.given l k = put B.given j (r + 1) (some e') l k from rfl, put_apply]
    split_ifs with x
    · exact ⟨_, rfl, fun p c d => held p c (x.2 ▸ d)⟩
    · exact h.given l hl k a (b.imp_right fun z => ⟨z.1, (mem_insert.1 z.2).resolve_left fun f => x ⟨f, z.1⟩⟩)
  · by_cases c : Owner P p j ∧ P.round p = r + 1
    · rw [hv, enter_owned (hP ▸ c.1) (hP ▸ c.2)] at z
      exact ⟨j, c.1, .inr ⟨c.2, mem_insert_self .., (congrFun (update_self ..) p).trans (Option.some.inj z)⟩⟩
    · rw [hv, enter_own (hP ▸ not_and_or.1 c)] at z
      obtain ⟨l, a, b⟩ := h.own p x z
      exact ⟨l, a, b.imp_right fun ⟨b₁, b₂, b₃⟩ => ⟨b₁, mem_insert_of_mem b₂, by rwa [update_of_ne (ne_of_mem_of_not_mem b₂ hD)]⟩⟩
  · by_cases x : l = j
    · subst x
      obtain ⟨l', a, b⟩ := z.resolve_right (not_not.2 (mem_insert_self ..))
      rw [update_self]; exact enter_other (hP ▸ b) a
    · rw [update_of_ne x]; exact h.only p l (z.imp_right fun a b => a (mem_insert_of_mem b))
  · by_cases x : l = j
    · subst x
      rw [update_self, hv, (enter_input (hP ▸ a)).1, hP, if_pos ⟨c, rfl, b⟩, h.base.hand_eq]
      simp only [Program.truth, a, pb p c]; rfl
    · rw [update_of_ne x]; exact h.input p l value a b c ((mem_insert.1 d).resolve_left x)
  · rw [hv, enter_terms (hP ▸ a.ne'), h.later p a]
  · obtain ⟨d, d₁, d₂, d₃, d₄⟩ := h.sums p S term ws cut b a c
    obtain ⟨v₁, -, v₃⟩ := enter_sum (t := t) (x := w j) (j := j) (k := r + 1) (e := e') (o := 0) (u := U) (y := y') (hP ▸ a)
    rw [← hv, hP] at v₁ v₃
    by_cases x : j ∈ S
    swap
    · have iff (l) : l ∈ S ∧ l ∈ insert j D ↔ l ∈ S ∧ l ∈ D := and_congr_right fun z => by simp [ne_of_mem_of_not_mem z x]
      refine ⟨d, fun l => ?_, fun l => by simp only [v₃, x, and_false, if_false, iff, d₂], d₃, fun z => d₄ fun l hl => ((iff l).1 ⟨hl, z hl⟩).2⟩
      by_cases z : l = j
      · subst z; simp [v₁, x]
      · simp only [update_of_ne z, iff, d₁]
    have sec : P.privately j (P.own j (B.hand t) (w j)) e' y' p = secret P rid y s₀ B₀ w e p j := by
      simp only [secret, Program.privately, a, pb p c, h.base.hand_eq]; rfl
    have pr : prior P rid s₀ B₀ w e p = B.run t (w j) := by rw [h.run u, prior, c]; rfl
    generalize hd : B.shownTerms t (w j) j (r + 1) (P.privately j (P.own j (B.hand t) (w j)) e' y') 0 U p = dj at v₁ v₃
    have sen : P.senders (.prog p) = S := by simp only [Program.senders, a]
    have last : (∀ l ∈ S.erase j, (B.terms p l).isSome) ↔ S.erase j ⊆ D := forall₂_congr fun l hl => by
      rw [d₂]; by_cases z : l ∈ D <;> simp [z, mem_of_mem_erase hl]
    have val : dj = if S.erase j ⊆ D then ∑ l ∈ S, secret P rid y s₀ B₀ w e p l + P.summed (hand rid s₀ B₀) (prior P rid s₀ B₀ w e p) p -
        ∑ l ∈ S.erase j, d l else U p := by
      rw [← hd, Record.shownTerms]
      simp only [hP, sen, u.clean, sdiff_empty, c, x, and_self, if_true, last]
      refine if_ctx_congr Iff.rfl (fun z => ?_) fun _ => rfl
      rw [sum_congr rfl fun l hl => by rw [d₂, if_pos ⟨mem_of_mem_erase hl, z hl⟩], sec, ← pr, h.base.hand_eq, ← add_sum_erase S _ x]
      simp only [Option.map_some, Option.getD_some, sum_sub_distrib, Pi.zero_apply]
      abel
    refine ⟨update d j dj, fun l => ?_, fun l => ?_, fun z => ?_, fun z => ?_⟩
    · by_cases z : l = j
      · subst z; simp [v₁, x, c]
      · simp [update_of_ne z, d₁, z]
    · rw [v₃, if_pos ⟨c, x⟩]
      by_cases z : l = j
      · subst z; simp [x, sec]
      · simp [update_of_ne z, d₂, z]
    · rw [val, d₃ z, hU z, hz z p S term ws cut b a]
      simp
    · rw [← add_sum_erase S _ x, update_self, sum_congr rfl fun l hl => update_of_ne (ne_of_mem_erase hl) .., val,
        if_pos (show S.erase j ⊆ D from fun l hl => (mem_insert.1 (z (mem_of_mem_erase hl))).resolve_left (ne_of_mem_erase hl)), sub_add_cancel]

theorem Within.enterAll (h : Within P rule rid g n y s₀ B₀ w (all = false) r e ∅ 0 s B) (u : Setup X P B₀ w) (hz : Cancel P rid y s₀ B₀ w all)
    (hr : r ≤ P.depth) : Meet all (lawWith (side X M hash y) (enterAll P n e) s) fun o =>
      ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) r e P.preparers o.1 o.2 B' :=
  foldSet (Inv := fun D m s => ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) r e D m s B')
    (fun _ _ _ _ _ hj hD ⟨_, i⟩ => .fmap (.call (i.enter u hz hr hj hD))) ⟨B, h⟩

/-- One round. -/
theorem Within.round (h : Within P rule rid g n y s₀ B₀ w (all = false) r e ∅ 0 s B) (u : Setup X P B₀ w) (hz : Cancel P rid y s₀ B₀ w all)
    (hr : r < P.depth) : Meet all (lawWith (side X M hash y) (roundOf P rule rid n e (r + 1)) s) fun o =>
      ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) (r + 1) o.1 ∅ 0 o.2 B' := by
  obtain ⟨a, law, ha⟩ := side_show (X := X) (M := M) (hash := hash) (y := y) {p | P.round p = r + 1} h.base.record
  obtain ⟨j₀, hj₀⟩ : P.preparers.Nonempty := card_pos.1 (by have := u.shape.preparers.2; omega)
  have opened (p how) (o : P.Opens p how) (c : P.round p = r + 1) : a p = P.truth (hand rid s₀ B₀) w (prior P rid s₀ B₀ w e p) p := by
    obtain ⟨x, hx⟩ := ha p how (h.base.joined u) (by simpa using c) (by rw [h.base.prog u, h.stage.1]; exact c.le) (h.base.prog u ▸ o)
      ⟨j₀, _, h.base.priv u hj₀⟩
    rw [hx, h.base.streams, h.run u, h.base.prog u, h.base.hand_eq, truth_priv u.shape (h.base.privs u x), prior, c]; rfl
  refine det_seq law ?_
  refine (h.enterAll u hz hr.le).seq fun ⟨m, s'⟩ ⟨B', i⟩ => ?_
  have hP := i.base.prog u
  suffices key : ∀ e' : G.Replies, (∀ p, P.round p ≠ r + 1 → e' p = e p) → (∀ p how, P.Opens p how → P.round p = r + 1 → e' p = a p) →
      (∀ p S term ws cut b, P.role p = .sum S term ws cut b → P.round p = r + 1 → e' p = rule p (m · p)) →
      (∀ p j, Owner P p j → P.round p = r + 1 → e' p = ∑ l, m l p) → (∀ p, P.target p ≠ none → P.round p = r + 1 → e' p = ∑ l, m l p) →
      Meet all (lawWith (side X M hash y) (call (R := Adv.Ans G) (Adv.name rid e') >>= fun _ => pure e') s') fun o =>
        ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) (r + 1) o.1 ∅ 0 o.2 B' by
    refine key _ (fun p c => if_neg c) (fun p how ⟨S, φ, o⟩ c => by simp only [c, o, if_true]) (fun p S term ws cut b o c => by simp only [c, o, if_true])
      (fun p j o c => ?_) fun p z c => ?_
    · rcases o with ⟨v, o, -⟩ | ⟨v, o⟩ <;> simp only [c, if_true, o]
    · obtain ⟨S, φ, o, z⟩ := loose_of z
      simp only [c, if_true, z]
  intro e' e₁ e₂ e₃ e₄ e₅
  refine det_seq (side_name _ i.base.record ⟨i.base.joined u, by rw [hP, i.stage.1]; exact hr.trans_le P.depth_le_span⟩) (.ret ?_)
  dsimp only
  have old (p) (c : P.round p ≤ r) : e' p = e p := e₁ p (by omega)
  have pr (p) (c : P.round p ≤ r + 1) : prior P rid s₀ B₀ w e' p = prior P rid s₀ B₀ w e p := prior_congr fun p' _ b => old p' (by omega)
  have owned (p j) (o : Owner P p j) (c : P.round p = r + 1) : e' p = m j p :=
    (e₄ p j o c).trans (sum_eq_single j (fun l _ x => i.only p l (.inl ⟨j, x.symm, o⟩)) fun x => absurd (mem_univ j) x)
  refine ⟨{ B' with
      named := fun p => if B'.req.prog.round p = B'.stage + 1 ∧ B'.req.prog.target p = none then e' p else B'.named p, stage := B'.stage + 1 },
    ⟨by simp [Func.note], i.base.kept, i.base.same, fun r' x => (update_of_ne x ..).trans (i.base.others.1 r' x), i.base.others.2⟩,
    ⟨congrArg (· + 1) i.stage.1, i.stage.2⟩, fun j hj => (i.stand j hj).trans (by simp [hj]), fun p b c => ?_,
    fun p z => ⟨(if_neg fun a => z (hP ▸ a.2)).trans (i.quiet p z).1, fun _ => rfl⟩, fun p c => ?_, fun j hj k b c => ?_,
    fun p v z => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ _ z => absurd z (notMem_empty _), fun p c => i.later p (by omega),
    fun p S term ws cut b x c => ⟨0, by simp, fun j => by simp [i.later p (by omega)], fun _ => rfl, fun z => ?_⟩⟩
  · simp only [hP, i.stage.1]
    split_ifs with z
    · rfl
    · by_cases x : P.round p = r + 1
      · have tg : P.target p ≠ none := fun a => z ⟨x, a⟩
        rw [(i.quiet p tg).1, e₅ p tg x, sum_eq_zero fun l _ => (i.quiet p tg).2 l]
      · rw [i.named p b (by omega), old p (by omega)]
  · rcases c.eq_or_lt with c | c
    · refine ⟨fun how o => ?_, fun j value x z => ?_, fun S term ws cut b x => ?_⟩
      · rw [pr p c.le, ← opened p how o c, e₂ p how o c]
      · rw [pr p c.le, owned p j (.inl ⟨value, x, z⟩) c]
        exact i.input p j value x z c (owner_round u.shape (.inl ⟨value, x, z⟩)).2.1
      · obtain ⟨d, d₁, -, d₃, d₄⟩ := i.sums p S term ws cut b x c
        have sub := (sum_senders u.shape x).2.1
        refine ⟨d, ?_, d₃, by simp only [secret, pr p c.le]; exact d₄ sub⟩
        rw [e₃ p S term ws cut b x c]
        exact congrArg _ (funext fun j => (d₁ j).trans (if_congr (and_iff_left_of_imp fun z => sub z) rfl rfl))
    · exact (i.right p (by omega)).congr fun p' z => (old p' (by omega)).symm
  · obtain ⟨e'', x, z⟩ := i.given j hj k b (by simp at c; rcases c.eq_or_lt with c | c; exacts [.inr ⟨c, hj⟩, .inl (by omega)])
    exact ⟨e'', x, fun p c₁ c₂ => (z p c₁ c₂).trans (old p (by simp at c; omega)).symm⟩
  · obtain ⟨j, o, x⟩ := i.own p v z
    refine ⟨j, o, .inl ?_⟩
    rcases x with ⟨x₁, x₂⟩ | ⟨x₁, -, x₂⟩
    exacts [⟨by omega, (old p x₁).trans x₂⟩, ⟨x₁.le, (owned p j o x₁).trans x₂⟩]
  · obtain rfl := subset_empty.1 z
    simp [(sum_senders u.shape x).2.2 rfl]

theorem Within.rounds (h : Within P rule rid g n y s₀ B₀ w (all = false) 0 0 ∅ 0 s B) (u : Setup X P B₀ w) (hz : Cancel P rid y s₀ B₀ w all) :
    Meet all (lawWith (side X M hash y) ((List.range P.depth).foldlM (fun e r => roundOf P rule rid n e (r + 1)) 0) s) fun o =>
      ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) P.depth o.1 ∅ 0 o.2 B' := by
  have := Meet.foldlM (all := all) (h := side X M hash y) (f := fun e r => roundOf P rule rid n e (r + 1))
    (Inv := fun d e s => ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) d.length e ∅ 0 s B') (List.range P.depth) []
    (fun d j rest e s x ⟨_, i⟩ => by
      have l := congrArg List.length x
      have z : j = d.length := by
        have := congrArg (·[d.length]?) x
        simp only [List.nil_append, List.length_range, List.length_append, List.length_cons] at this l
        rw [List.getElem?_range (by omega)] at this
        simpa using this.symm
      subst z
      simpa using i.round u hz (by simp at l; omega)) (b := 0) (s := s) ⟨B, h⟩
  simpa using this

/-- After the last entries the run is true, and a pass is allowed. -/
theorem Within.true (h : Within P rule rid g n y s₀ B₀ w (all = false) P.depth e P.preparers m s B) (u : Setup X P B₀ w) (me : P.Meets)
    (hv : P.Values (hand rid s₀ B₀)) (al : ∀ j ∈ P.preparers, P.allowed j (w j))
    (gap : ∀ e, (∀ j ∈ P.preparers, P.Stands (hand rid s₀ B₀) w e j) → P.Linked → P.gap (hand rid s₀ B₀) e = 0)
    (test : ∀ e, (∀ p, P.Checked p → e p = P.truth (hand rid s₀ B₀) w e p) → (∀ p, P.IsSum (.prog p) → ∃ m, e p = rule p m) →
      ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) e))) :
    let ρ := P.run (hand rid s₀ B₀) w e P.depth
    P.pub e = P.pub ρ ∧ P.TrueRun (hand rid s₀ B₀) w ρ ∧ Summed P rule (hand rid s₀ B₀) w y (all = false) ρ ∧
      ∀ x f, Record.Allows { B with first := f } (s₀.streams B₀.req.prog rid) x e := by
  intro ρ
  have dep (p) : P.round p ≤ P.depth := (u.shape.round_span p).trans_eq (by rw [Program.span, u.short, add_zero])
  have shown {p} (hp : Shown P p) : e p = ρ p := shown_eq u.shape h.right hp (dep p)
  have bef (p) : P.before (P.round p) (prior P rid s₀ B₀ w e p) = P.before (P.round p) ρ := run_before P _ _ _ (by omega) (by have := dep p; omega)
  have fit (p) := (u.shape.places p).1
  have checked (p) (c : P.Checked p) : ρ p = P.truth (hand rid s₀ B₀) w ρ p := by
    have := fit p
    unfold Program.Fitted at this
    refine run_formed P _ _ _ ?_ (dep p) ?_ <;> rcases c with ⟨S, φ, c⟩ | ⟨how, S, φ, c⟩ <;> simp only [c, Program.Formed] at this ⊢
    exacts [this.1, this.1]
  have stands (j) : P.Stands (hand rid s₀ B₀) w ρ j := fun p value c => by
    have := fit p
    simp only [Program.Fitted, c] at this
    by_cases z : j ∈ G.plus.1
    · rw [show ρ p = e p from (run_eq P _ _ _ this.1 (dep p)).trans (if_neg (by simp [Program.Formed, c, z])), (h.right p (dep p)).2.1 j value c z]
      exact truth_congr P (bef p)
    · exact run_formed P _ _ _ this.1 (dep p) (by simpa only [Program.Formed, c] using z)
  have holds (c) : P.Holds (hand rid s₀ B₀) ρ c := fun j φ z => me _ w ρ c j φ hv z (al j (u.shape.claims c j φ z).1) (stands j) j φ z
  have summed : Summed P rule (hand rid s₀ B₀) w y (all = false) ρ := fun p S term ws cut b c => by
    obtain ⟨d, d₁, d₂, d₃⟩ := (h.right p (dep p)).2.2 S term ws cut b c
    refine ⟨d, (shown (by simp only [Shown, c])).symm.trans d₁, d₂, ?_⟩
    rw [d₃, summed_congr P (bef p)]
    simp only [secret, Program.privately, c, bef p]; rfl
  have tests := test ρ checked fun p ⟨p', S, term, ws, cut, b, z, c⟩ => by
    cases z
    obtain ⟨d, d₁, -⟩ := summed p S term ws cut b c
    exact ⟨_, d₁⟩
  refine ⟨pub_congr fun _ => shown, ⟨hv, checked, fun j hj _ => ⟨al j (u.targets ▸ hj), stands j⟩, holds, gap ρ fun j _ => stands j, tests⟩, summed,
    fun x f => ?_⟩
  have run : Record.run { B with first := f } (s₀.streams B₀.req.prog rid) x = ρ := h.run u x
  have hd : Record.hand { B with first := f } (s₀.streams B₀.req.prog rid) = hand rid s₀ B₀ := h.base.hand_eq _
  unfold Record.Allows
  rw [run, hd]
  simp only [h.base.prog u, h.stage.1]
  refine ⟨h.base.kept.2.2.2.2, by simp [Program.span, u.short], pub_congr fun _ => shown, fun j hj _ k a b => ?_, fun p v z => ?_, holds,
    gap ρ fun j _ => stands j, tests⟩
  · obtain ⟨e', x, z⟩ := h.given j hj k a (by rcases b.eq_or_lt with b | b; exacts [.inr ⟨b, hj⟩, .inl (by omega)])
    exact ⟨e', x, pub_given u.shape h.right b b z⟩
  · obtain ⟨j, o, z⟩ := h.own p v z
    obtain ⟨a, -, b⟩ := owner_round u.shape o
    have := dep p
    rw [show ρ p = e p from (run_eq P _ _ _ a this).trans (if_neg b)]
    exact (z.resolve_right (by omega)).2
end Steps
end Drive
open Drive

/-- **An honest batch passes on the functionality.** -/
theorem drives : Drives := by
  intro G _ X M hash P rule rid g n y s₀ B₀ w all clean sh me tg short b h hv al gap test hz
  have u : Setup X P B₀ w := ⟨clean, sh, tg, short, b.record.2, fun j hj => (b.joined j hj).1⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := b.fresh
  have base : Base rid g n s₀ B₀ s₀ B₀ := ⟨b.record.1, ⟨rfl, rfl, rfl, rfl, f₆⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  rw [lawWith_via]
  change Meet all (lawWith (side X M hash y) _ s₀) _
  refine (forSet (Inv := fun D s => Base rid g n s₀ B₀ s B₀ ∧ s.made g = none ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .going rid 1 else .joined rid) (fun D j s _ hj hD ⟨i, i', k⟩ => .call ?_)
    ⟨base, b.digest, fun j hj => (b.joined j hj).2⟩).seq fun ⟨_, s₁⟩ ⟨i, i', k⟩ => ?_
  · rw [side_go ((k j hj).trans (if_neg hD)) i.record (i.joined u)]
    refine .pure ⟨⟨i.record, i.kept, i.same, i.others.1, fun l m x => (put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)),
      i.others.2.2⟩, i', fun l hl => (put_apply ..).trans ?_⟩
    by_cases x : l = j
    · simp [x]
    · simp [x, k l hl]
  have start : Within P rule rid g n y s₀ B₀ w (all = false) 0 0 ∅ 0 s₁ B₀ := by
    refine ⟨i, ⟨f₂, f₇, i'⟩, fun j hj => (k j hj).trans (by simp [hj]), fun _ _ _ => by omega, fun p _ => ⟨congrFun f₁ p, fun _ => rfl⟩, fun p c => ?_, fun _ _ _ _ c => by simp at c; omega,
      by simp [f₅], fun _ _ _ => rfl, fun _ _ _ _ _ _ z => absurd z (notMem_empty _), by simp [f₄],
      fun p S term ws cut b x c => ⟨0, by simp, by simp [f₄], fun _ => rfl, fun z => ?_⟩⟩
    · have := (sh.places p).1
      unfold Program.Fitted at this
      refine ⟨fun how ⟨S, φ, o⟩ => ?_, fun j v o _ => ?_, fun S term ws cut b o => ?_⟩ <;> rw [o] at this <;> omega
    · obtain rfl := subset_empty.1 z
      simp [(sum_senders sh x).2.2 rfl]
  refine (start.rounds u hz).seq fun ⟨e, s₂⟩ ⟨B₂, i₂⟩ => (i₂.enterAll u hz le_rfl).seq fun ⟨m, s₃⟩ ⟨B, i₃⟩ => ?_
  obtain ⟨t₁, t₂, t₃, t₄⟩ := i₃.true u me hv al gap test
  refine (forSet (Inv := fun D s => ∃ f, Base rid g n s₀ B₀ s { B with first := f } ∧ (f = none ∧ s.made g = none ∨ f = some (g, 0)) ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .passed (resultOf P rid h (P.run h w e P.depth) g j) else .going rid (P.depth + 2))
    (fun D j s _ hj hD ⟨f, i, i', k⟩ => .call ?_) ⟨none, i₃.stage.2.1 ▸ i₃.base, .inl ⟨rfl, i₃.stage.2.2⟩, fun j hj => (i₃.stand j hj).trans (by simp [hj])⟩).seq
    fun ⟨_, s₄⟩ ⟨f, i, _, k⟩ => .ret ⟨⟨_, t₁, t₂, t₃, fun j hj => (k j hj).trans (if_pos hj)⟩, i.same, i.others⟩
  rw [side_judge ((k j hj).trans (if_neg hD)) i.record (i.priv u hj) ⟨i.streams ▸ t₄ _ f, by rcases i' with ⟨rfl, x⟩ | rfl; exacts [x, rfl]⟩
    (by rcases i' with ⟨rfl, -⟩ | rfl <;> rfl)]
  refine .pure ⟨some (g, 0), ⟨by simp [Func.note], i.kept, i.same, fun r x => (update_of_ne x ..).trans (i.others.1 r x),
    fun l m x => (put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)), fun g' x => (update_of_ne x ..).trans (i.others.2.2 g' x)⟩,
    .inr rfl, fun l hl => (put_apply ..).trans ?_⟩
  by_cases x : l = j
  · have run : Record.run { B with first := f } (s₀.streams B₀.req.prog rid) (w j) = P.run h w e P.depth := i₃.run u _
    have hd : Record.hand { B with first := f } (s₀.streams B₀.req.prog rid) = h := i₃.base.hand_eq _
    have st : s.streams P rid = s₀.streams B₀.req.prog rid := i₃.base.prog u ▸ i.streams
    simp only [x, and_self, if_true, mem_insert_self, Record.result, st, run, hd, i₃.base.prog u]; rfl
  · simp [x, k l hl]

end MoulinCores.Run.Honest
