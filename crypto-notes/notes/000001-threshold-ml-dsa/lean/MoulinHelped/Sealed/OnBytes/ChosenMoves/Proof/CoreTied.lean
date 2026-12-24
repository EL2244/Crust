import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreRel
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {l l' : Seen G} {n n' : Sends' G} {κ κ' : Ring G} {o o' : Origin G} {v v' v₀ v₀' : Dig} {H H' : Path G} {t' : Task G} {g : Fix G}

theorem Tied.mono (h : Tied W g l n κ o v H) (u : l ⊆ l') (u' : n ⊆ n') : Tied W g l' n' κ o v H := by
  induction h with
  | batch x s a b c d e f => exact .batch x s a b c (u d) (u e) (u f)
  | key x s ct st a b c d e f g k => exact .key x s ct st a b (u c) (u d) (u e) (u f) ⟨g.1.mono u, fun j m => u' (g.2 j m)⟩ k
  | next r h tags sum list v' _ b c ih => exact .next r h tags sum list v' ih (u b) (u c)
theorem Led.mono {rs} (h : Led l v₀ v rs) (u : l ⊆ l') : Led l' v₀ v rs := by
  induction h with
  | first => exact .first
  | next r v' _ b ih => exact .next r v' ih (u b)
theorem Tied.root (h : Tied W g l n κ o v H) : Tied W g l n κ o o.x.th [] := by
  induction h with
  | batch x s a b c d e f => exact .batch x s a b c d e f
  | key x s ct st a b c d e f g k => exact .key x s ct st a b c d e f g k
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
theorem Tied.named (h : Tied W g l n κ o v H) : ∃ (nonces : Nonces G) (list : _), nonces o.x.i = o.x.nonce ∧ (.inl (.rid o.t nonces), o.x.rid) ∈ l ∧
    (.inr (.inl (o.x.i, o.x.s)), o.x.nonce) ∈ l ∧ (.inl (.view o.x.rid {} list), o.x.th) ∈ l := by
  induction h with
  | batch x s a b c d e f => exact ⟨x, s, c.1, e, d, f⟩
  | key x s ct st a b c d e f g k => exact ⟨x, s, b.1, d, c, e⟩
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
theorem Tied.parts (h : Tied W g l n κ o v H) : ∃ nonces : Nonces G, nonces.parts = o.parts ∧ (.inl (.rid o.t nonces), o.x.rid) ∈ l := by
  induction h with
  | batch x s a b c d e f => exact ⟨x, c.2, e⟩
  | key x s ct st a b c d e f g k => exact ⟨x, b.2, d⟩
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
theorem Tied.nil (h : Tied W g l n κ o v []) : v = o.x.th := by cases h <;> rfl
/-- The newest entry of the path holds the present hash. -/
theorem Tied.head {e} (h : Tied W g l n κ o v (e :: H)) : e.2.2 = v := by cases h; rfl
theorem Tied.before (h : Tied W g l n κ o v H) (e) : before o (e :: H) = v := by
  cases H with
  | nil => exact h.nil.symm
  | cons x H => exact h.head
theorem Tied.tail {e} (h : Tied W g l n κ o v (e :: H)) :
    ∃ list, Tied W g l n κ o (Core.before o (e :: H)) H ∧ (.inl (.view (Core.before o (e :: H)) e.1 list), v) ∈ l := by
  cases h with | next r h tags sum list _ a b c => rw [a.before]; exact ⟨list, a, c⟩
theorem Tied.view (h : Tied W g l n κ o v H) : ∃ u r list, (Sum.inl (.view u r list), v) ∈ l := by
  cases h with
  | batch x s a b c d e f => exact ⟨_, _, _, f⟩
  | key x s ct st a b c d e f g k => exact ⟨_, _, _, e⟩
  | next r h tags sum list _ a b c => exact ⟨_, _, _, c⟩
theorem Tied.ne_rid (A : l.Apart) (h : Tied W g l n κ o v H) {nonces} (h' : (.inl (.rid t' nonces), v) ∈ l) : False := by
  obtain ⟨_, _, _, a⟩ := h.view; cases A.eq a h'
theorem Tied.titled (A : l.Apart) (h : Tied W g l n κ o v H) (h' : Tied W g l n κ' o' v' H') (e : o.x.rid = o'.x.rid) : o.parts = o'.parts := by
  obtain ⟨x, a, b⟩ := h.parts; obtain ⟨x', a', b'⟩ := h'.parts
  rw [← e] at b'; rw [← a, ← a', (Hashed.rid.inj (A.eq b b')).2]
/-- One identifier, one party. -/
theorem Tied.rid (A : l.Apart) (h : Tied W g l n κ o v H) (h' : Tied W g l n κ' o' v' H') (e : o.x.rid = o'.x.rid) :
    o.t = o'.t ∧ (o.x.i = o'.x.i → o.x.s = o'.x.s ∧ o.x.nonce = o'.x.nonce) := by
  obtain ⟨x, _, a, b, c, -⟩ := h.named
  obtain ⟨x', _, a', b', c', -⟩ := h'.named
  rw [← e] at b'
  obtain ⟨e₁, e₂⟩ := Hashed.rid.inj (A.eq b b')
  refine ⟨e₁, fun u => ?_⟩
  have nn : o.x.nonce = o'.x.nonce := by rw [← a, ← a', e₂, u]
  exact ⟨(A.source c (nn ▸ c')).2, nn⟩
theorem Tied.both (A : l.Apart) (h : Tied W g l n κ o v H) (h' : Tied W g l n κ' o' v H') :
    o.x.rid = o'.x.rid ∧ o.x.th = o'.x.th ∧ H.map (fun e => (e.1, e.2.2)) = H'.map (fun e => (e.1, e.2.2)) ∧ (o.x.i = o'.x.i → H = H') := by
  induction H generalizing v H' with
  | nil =>
    obtain ⟨_, _, -, c, -, d⟩ := h.named
    rw [← h.nil] at d
    cases H' with
    | nil =>
      obtain ⟨_, _, -, -, -, d'⟩ := h'.named
      exact ⟨(Hashed.view.inj (A.eq d (h'.nil ▸ d'))).1, h.nil.symm.trans h'.nil, rfl, fun _ => rfl⟩
    | cons e H' => obtain ⟨_, a', c'⟩ := h'.tail; exact ((Hashed.view.inj (A.eq d c')).1 ▸ a').ne_rid A c |>.elim
  | cons e H ih =>
    cases H' with
    | nil =>
      obtain ⟨_, a, c⟩ := h.tail
      obtain ⟨_, _, -, c', -, d'⟩ := h'.named
      exact ((Hashed.view.inj (A.eq c (h'.nil ▸ d'))).1 ▸ a).ne_rid A c' |>.elim
    | cons e' H' =>
      cases h with | next r h tags sum list _ a b c =>
      cases h' with | next r' h' tags' sum' list' _ a' b' c' =>
      obtain ⟨rfl, rfl, rfl⟩ := Hashed.view.inj (A.eq c c')
      obtain ⟨e₁, e₂, e₃, e₄⟩ := ih a a'
      refine ⟨e₁, e₂, by simp only [List.map_cons, e₃], fun u => ?_⟩
      rw [← u] at b'
      rw [e₄ u, (A.part b b' rfl rfl).1]
/-- One hash, two parties. -/
theorem Tied.across (A : l.Apart) (h : Tied W g l n κ o v H) (h' : Tied W g l n κ' o' v H') :
    o.t = o'.t ∧ o.x.rid = o'.x.rid ∧ o.x.th = o'.x.th ∧ H.map (·.1) = H'.map (·.1) ∧ H.length = H'.length ∧ Core.before o H = Core.before o' H' := by
  obtain ⟨a, b, c, -⟩ := h.both A h'
  refine ⟨(h.rid A h' a).1, a, b, by simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) c, by simpa using congrArg List.length c, ?_⟩
  rcases H with _ | ⟨e, _ | ⟨x, H⟩⟩ <;> rcases H' with _ | ⟨e', _ | ⟨x', H'⟩⟩ <;> simp_all [Core.before]
/-- One hash, one party: Lemma 1. -/
theorem Tied.same (A : l.Apart) (h : Tied W g l n κ o v H) (h' : Tied W g l n κ' o' v H') (e : o.x.i = o'.x.i) : o.t = o'.t ∧ o.x = o'.x ∧ H = H' := by
  obtain ⟨e₁, e₂, -, e₄⟩ := h.both A h'
  obtain ⟨e₅, e₆⟩ := h.rid A h' e₁
  refine ⟨e₅, ?_, e₄ e⟩
  obtain ⟨a, b⟩ := e₆ e
  rcases o with ⟨_, ⟨⟩, _⟩; rcases o' with ⟨_, ⟨⟩, _⟩; simp_all
/-- The names of the keys too. -/
theorem Tied.ring (A : l.Apart) (F : ∀ a ∈ n, ∀ b ∈ n, a.1 = b.1 → a.2 = b.2) (h : Tied W g l n κ o v H) (h' : Tied W g l n κ o' v H') (e : o.x.i = o'.x.i) :
    o.ring = o'.ring := by
  obtain ⟨et, ex, -⟩ := h.same A h' e
  have ep := h.titled A h' (by rw [ex])
  have a := h.root; have a' := h'.root
  generalize e₁ : o.x.th = w at a; generalize e₂ : o'.x.th = w' at a'
  cases a with
  | batch x s a b =>
    cases a' with
    | batch x' s' a' b' => rw [b, b']
    | key x' s' ct st a' => exact (a' (et ▸ a)).elim
  | key x s ct st a b c d f g₁ k q =>
    cases a' with
    | batch x' s' a' => exact (a (et ▸ a')).elim
    | key x' s' ct' st' a' b' c' d' f' g' k' q' =>
      rw [← ex, ← et, ← ep] at *
      obtain ⟨-, -, rfl⟩ := Hashed.view.inj (A.eq f f')
      have e₀ := k.1.unique A k'.1
      rw [q, q']
      exact ringAfter_congr' e₀ (fun j m => F _ (k.2 j m) _ (k'.2 j m) (by rw [e₀ j])) (congrArg Handed.of (A.cts g₁ g' rfl rfl))
theorem Tied.new (h : Tied W g l n κ o v H) : o.ring.new = κ.new := by
  have a := h.root
  generalize o.x.th = z at a
  cases a with
  | batch _ _ _ c => rw [c]
  | key _ _ _ _ _ _ _ _ _ _ _ c => rw [c]; rfl
theorem Led.lane {th ts m rs} (o : (.inl (.opening th false ts m), v₀) ∈ l) (h : Led l v₀ v rs) : Track l.heard th ts m v₀ rs v := by
  induction h with
  | first => exact .first (mem_heard.2 o)
  | next r v' _ b ih => exact .next ih (mem_heard.2 b)
theorem Led.unique (A : l.Apart) {th th' ts ts' m m' rs rs'} (o : (.inl (.opening th false ts m), v₀) ∈ l) (o' : (.inl (.opening th' false ts' m'), v₀') ∈ l)
    (h : Led l v₀ v rs) (h' : Led l v₀' v rs') : v₀ = v₀' ∧ th = th' ∧ ts = ts' ∧ m = m' ∧ rs = rs' :=
  let ⟨a, b, c, d, e⟩ := (h.lane o).unique A.heard (h'.lane o'); ⟨d, a, b, c, e⟩
theorem Led.same (T : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2) {rs} (h : Led l v₀ v rs) (h' : Led l v₀ v' rs) : v = v' := by
  induction h generalizing v' with
  | first => cases h'; rfl
  | next r w _ b ih => cases h' with | next _ _ a' b' => cases ih a'; exact T _ b _ b' rfl
theorem Led.ne_tied (A : l.Apart) {th f ts m rs} (p : (.inl (.opening th f ts m), v₀) ∈ l) (h : Led l v₀ v rs) (h' : Tied W g l n κ o v H) : False := by
  obtain ⟨_, _, _, a⟩ := h'.view
  cases h with
  | first => cases A.eq a p
  | next _ _ _ b => cases A.eq a b
theorem Summed.mono {Y} (h : Summed l v₀ v Y) (u : l ⊆ l') : Summed l' v₀ v Y := by
  induction h with
  | first => exact .first
  | next s k y w _ b ih => exact .next s k y w ih (u b)
theorem Summed.ctx {th ts m Y} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y) : ∃ c, Ctx l.heard th ts m v₀ c v ∧ Y = c.map (·.2.2) := by
  induction h with
  | first => exact ⟨[], .first (mem_heard.2 o), rfl⟩
  | next s k y w _ b ih => obtain ⟨c, a, e⟩ := ih; exact ⟨(s, k, y) :: c, .next a (mem_heard.2 b), by rw [e]; rfl⟩
theorem Summed.tail {y Y} (h : Summed l v₀ v (y :: Y)) : ∃ u s k, Summed l v₀ u Y ∧ ∃ z, (.inl (.context u s k y z), v) ∈ l := by
  cases h with | next s k _ _ a b => exact ⟨_, s, k, a, _, b⟩
theorem Summed.nil (h : Summed l v₀ v []) : v = v₀ := by cases h; rfl
theorem Summed.unique (A : l.Apart) {th th' ts ts' m m' Y Y'} (o : (.inl (.opening th true ts m), v₀) ∈ l) (o' : (.inl (.opening th' true ts' m'), v₀') ∈ l)
    (h : Summed l v₀ v Y) (h' : Summed l v₀' v Y') : v₀ = v₀' ∧ th = th' ∧ ts = ts' ∧ m = m' ∧ Y = Y' := by
  obtain ⟨c, a, rfl⟩ := h.ctx o; obtain ⟨c', a', rfl⟩ := h'.ctx o'
  obtain ⟨e₁, e₂, e₃, e₄, rfl⟩ := a.unique A.heard a'; exact ⟨e₄, e₁, e₂, e₃, rfl⟩
/-- The context before, the step, the key less its mask and the sum follow from a context. -/
theorem context_eq (A : l.Apart) {u u' s s' k k' y y' z z'} (a : (.inl (.context u s k y z), v) ∈ l) (b : (.inl (.context u' s' k' y' z'), v) ∈ l) :
    u = u' ∧ s = s' ∧ k = k' ∧ y = y' := let ⟨a, b, c, d, _⟩ := Hashed.context.inj (A.eq a b); ⟨a, b, c, d⟩
theorem opening_eq (A : l.Apart) {th th' f f' ts ts' m m'} (a : (.inl (.opening th f ts m), v) ∈ l) (b : (.inl (.opening th' f' ts' m'), v) ∈ l) :
    th = th' ∧ f = f' ∧ ts = ts' ∧ m = m' := Hashed.opening.inj (A.eq a b)
theorem deposit_eq (A : l.Apart) {r r' k k'} (a : (.inl (.deposit r k), v) ∈ l) (b : (.inl (.deposit r' k'), v) ∈ l) : r = r' ∧ k = k' :=
  Hashed.deposit.inj (A.eq a b)
theorem Summed.kind (A : l.Apart) {th ts m Y} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y) {y : Hashed G} (a : (.inl y, v) ∈ l) :
    y = .opening th true ts m ∨ ∃ u s k z z', y = .context u s k z z' := let ⟨_, c, _⟩ := h.ctx o; c.kind A.heard (mem_heard.2 a)
theorem Summed.ne_tied (A : l.Apart) {th ts m Y} (p : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y) (h' : Tied W g l n κ o v H) : False := by
  obtain ⟨_, _, _, a⟩ := h'.view
  obtain e | ⟨_, _, _, _, _, e⟩ := h.kind A p a <;> cases e
theorem Summed.ne_led (A : l.Apart) {th ts m Y th' ts' m' rs} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y)
    (o' : (.inl (.opening th' false ts' m'), v₀') ∈ l) (h' : Led l v₀' v rs) : False := let ⟨_, c, _⟩ := h.ctx o; c.ne_track A.heard (h'.lane o')
theorem Summed.ne_deposit (A : l.Apart) {th ts m Y rid k} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y)
    (a : (.inl (.deposit rid k), v) ∈ l) : False := let ⟨_, c, _⟩ := h.ctx o; c.ne_deposit A.heard (mem_heard.2 a)
theorem True'.fun {g : Fix G} (h : True' g l n) : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2 := fun a ma b mb e => by rw [h.1 a ma, h.1 b mb, e]
theorem True'.sends {g : Fix G} (h : True' g l n) : ∀ a ∈ n, ∀ b ∈ n, a.1 = b.1 → a.2 = b.2 := fun a ma b mb e => by rw [h.2 a ma, h.2 b mb, e]
/-- The identifier and each hash of the path serve the kind of the task. -/
theorem Tied.kind (h : Tied W g l n κ o v H) : Kind l o.x.rid (!isBatch o.t) ∧ Kind l v (!isBatch o.t) := by
  obtain ⟨x, s, -, b, -, d⟩ := h.named
  refine ⟨⟨_, x, rfl, .inl b⟩, _, x, rfl, .inr ⟨o.x.rid, o.x.th, ?_⟩⟩
  induction h with
  | batch | key => exact ⟨[], .first (mem_heard.2 b) (mem_heard.2 d)⟩
  | next r h tags sum list v' _ _ c ih => exact let ⟨p, q⟩ := ih; ⟨_, .next q (mem_heard.2 c)⟩

namespace Both
variable {w : Both W} {j k : Party G}
theorem At.root (a : w.At j o v H) : w.At j o o.x.th [] := let ⟨p, q, r, s, ⟨κ, t, u⟩, f⟩ := a; ⟨p, q, r, s, ⟨κ, t, u.root⟩, f⟩
theorem At.tail {e} (a : w.At j o v (e :: H)) : w.At j o (before o (e :: H)) H ∧ e.2.2 = v ∧ ∃ list, (.inl (.view (before o (e :: H)) e.1 list), v) ∈ w.s.seen :=
  let ⟨p, q, r, s, ⟨κ, t, u⟩, f⟩ := a; let ⟨list, x, y⟩ := u.tail; ⟨⟨p, q, r, s, ⟨κ, t, x⟩, f⟩, u.head, list, y⟩
theorem At.before (a : w.At j o v H) (e) : before o (e :: H) = v := let ⟨_, _, u⟩ := a.2.2.2.2.1; u.before e
theorem At.nil (a : w.At j o v []) : v = o.x.th := let ⟨_, _, u⟩ := a.2.2.2.2.1; u.nil
theorem At.mem (a : w.At j o v H) : o.x.i ∈ everyone o.t := a.1 ▸ a.2.2.2.1
theorem At.new (a : w.At j o v H) : o.ring.new = o.t.receivers := let ⟨_, t, u⟩ := a.2.2.2.2.1; u.new.trans (heldIn_new t)
theorem At.kind (a : w.At j o v H) : Kind w.s.seen o.x.rid (!isBatch o.t) ∧ Kind w.s.seen v (!isBatch o.t) := let ⟨_, _, u⟩ := a.2.2.2.2.1; u.kind
theorem At.named (a : w.At j o v H) : ∃ (nonces : Nonces G) (list : _), nonces j = o.x.nonce ∧ (.inl (.rid o.t nonces), o.x.rid) ∈ w.s.seen ∧
    (.inr (.inl (j, o.x.s)), o.x.nonce) ∈ w.s.seen ∧ (.inl (.view o.x.rid {} list), o.x.th) ∈ w.s.seen := let ⟨_, _, u⟩ := a.2.2.2.2.1; a.1 ▸ u.named
theorem At.ne_rid (A : w.s.seen.Apart) (a : w.At j o v H) {nonces} (h' : (.inl (.rid t' nonces), v) ∈ w.s.seen) : False :=
  let ⟨_, _, u⟩ := a.2.2.2.2.1; u.ne_rid A h'
theorem At.ne_led (A : w.s.seen.Apart) (a : w.At j o v H) {th f ts m rs} (p : (.inl (.opening th f ts m), v₀) ∈ w.s.seen) (h : Led w.s.seen v₀ v rs) : False :=
  let ⟨_, _, u⟩ := a.2.2.2.2.1; h.ne_tied A p u
theorem At.ne_summed (A : w.s.seen.Apart) (a : w.At j o v H) {th ts m Y} (p : (.inl (.opening th true ts m), v₀) ∈ w.s.seen) (h : Summed w.s.seen v₀ v Y) : False :=
  let ⟨_, _, u⟩ := a.2.2.2.2.1; h.ne_tied A p u
theorem At.ne_deposit (A : w.s.seen.Apart) (a : w.At j o v H) {rid k} (p : (.inl (.deposit rid k), v) ∈ w.s.seen) : False :=
  let ⟨_, _, u⟩ := a.2.2.2.2.1; let ⟨_, _, _, b⟩ := u.view; nomatch A.eq b p
/-- One identifier: one task, and for one party one draw and one share. -/
theorem At.rid (A : w.s.seen.Apart) (a : w.At j o v H) (a' : w.At k o' v' H') (e : o.x.rid = o'.x.rid) :
    o.t = o'.t ∧ (j = k → o.x.s = o'.x.s ∧ o.x.nonce = o'.x.nonce ∧ o.share = o'.share ∧ (isBatch o.t → o.ring = o'.ring ∧ o.sure = o'.sure)) := by
  obtain ⟨p, -, -, -, ⟨κ, t, u⟩, f⟩ := a
  obtain ⟨p', -, -, -, ⟨κ', t', u'⟩, f'⟩ := a'
  obtain ⟨e₁, e₂⟩ := u.rid A u' e
  refine ⟨e₁, fun c => ?_⟩
  subst c
  rw [← e₁, ← u.titled A u' e, t] at t'
  obtain ⟨e₃, rfl⟩ := Prod.mk.inj (Option.some.inj t')
  refine ⟨(e₂ (p.trans p'.symm)).1, (e₂ (p.trans p'.symm)).2, e₃, fun b => ⟨?_, funext fun i => ?_⟩⟩
  · have ring {o : Origin G} {v H} (u : Tied W w.g w.s.seen w.s.sends κ o v H) (b : isBatch o.t) : o.ring = κ := by
      have a := u.root
      generalize o.x.th = z at a
      cases a with
      | batch _ _ _ c => exact c
      | key _ _ _ _ c => exact (c (isBatch_iff.symm.trans b)).elim
    rw [ring u b, ring u' (e₁ ▸ b)]
  · have := f i; have := f' i; simp_all
theorem At.across (A : w.s.seen.Apart) (a : w.At j o v H) (a' : w.At k o' v H') :
    o.t = o'.t ∧ o.x.rid = o'.x.rid ∧ o.x.th = o'.x.th ∧ H.map (·.1) = H'.map (·.1) ∧ H.length = H'.length ∧ Core.before o H = Core.before o' H' :=
  let ⟨_, _, u⟩ := a.2.2.2.2.1; let ⟨_, _, u'⟩ := a'.2.2.2.2.1; u.across A u'
/-- One hash, one party. -/
theorem At.same (A : w.s.seen.Apart) (T : True' w.g w.s.seen w.s.sends) (a : w.At j o v H) (a' : w.At j o' v H') : o = o' ∧ H = H' := by
  have sh := (a.rid A a' (a.across A a').2.1).2 rfl
  obtain ⟨p, -, -, -, ⟨κ, t, u⟩, f⟩ := a
  obtain ⟨p', -, -, -, ⟨κ', t', u'⟩, f'⟩ := a'
  obtain ⟨e₁, e₂, e₃⟩ := u.same A u' (p.trans p'.symm)
  have e₀ := u.titled A u' (by rw [e₂])
  rw [← e₁, ← e₀, t] at t'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj t')
  have e₄ := u.ring A T.sends u' (p.trans p'.symm)
  have e₅ : o.sure = o'.sure := funext fun i => by
    have x := f i; have x' := f' i
    rw [← e₁, ← e₂, ← e₄] at x'
    by_cases q : isBatch o.t ∨ i ∈ G.corrupt
    · rw [if_pos q] at x x'; rw [x, x']
    rw [if_neg q] at x x'
    cases c : o.sure i <;> cases c' : o'.sure i <;> simp_all
  refine ⟨?_, e₃⟩
  cases o; cases o'; simp_all
/-- The seeds of a draw on a hash belong to one session. -/
theorem At.sown (A : w.s.seen.Apart) (a : w.At j o o.x.th []) (a' : w.At j o' o'.x.th []) (e : o.x.th = o'.x.th) : o.x = o'.x :=
  let ⟨_, _, u⟩ := a.2.2.2.2.1; let ⟨_, _, u'⟩ := a'.2.2.2.2.1; (u.same A (e ▸ u') (a.1.trans a'.1.symm)).2.1
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
