import Graupel.Moves.Proof.RareCcaFound
/-! # Two states of the stores that differ in the secret of one hidden capsule -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : Table L kem} {w w' : Caps L kem} {v v' : Vault L kem}
  {h : Label L kem.CT} {D : Seat L → kem.DK} {a : Seat L} {u : Under kem.CT} {k k' : Key} {x : PrfIn kem.CT} {l l' n n' : List (Event L kem.CT)}

/-- Two events that differ at most in the key with the name h. -/
def Like (h : Label L kem.CT) (e e' : Event L kem.CT) : Prop := e = e' ∨ (∃ k k' x, e = .used h k x true ∧ e' = .used h k' x true) ∨
  ∃ c k k' a b, h = .capsule c a b ∧ e = .wrapped c k a b true ∧ e' = .wrapped c k' a b true
/-- The same for the capsules that wait at the machine a. -/
def Sents (h : Label L kem.CT) (a : Seat L) (dest : ℕ → Number → Option (Seat L)) (σ σ' : ℕ → Number → Option (kem.CT × Key)) : Prop :=
  ∀ r k, σ r k = none ∧ σ' r k = none ∨ ∃ c K K', σ r k = some (c, K) ∧ σ' r k = some (c, K') ∧ (K = K' ∨ (dest r k).map (.capsule c a ·) = some h)
/-- The same for the stores, where the second state holds the secret keys D. -/
structure Near (h : Label L kem.CT) (D : Seat L → kem.DK) (v v' : Vault L kem) : Prop where
  (keys : v'.keys = v.keys) (fallen : v'.fallen = v.fallen) (dest : v'.dest = v.dest) (link : v'.link = v.link)
  (origin : v'.origin = v.origin) (inner : v'.inner = v.inner) (start : v'.start = fun a => { v.start a with dk := D a })
  (ring : ∀ a, v'.ring a = { v.ring a with dk := D a, sent := (v'.ring a).sent })
  (sent : ∀ a, Sents h a (v.dest a) (v.ring a).sent (v'.ring a).sent) (log : List.Forall₂ (Like h) v.log v'.log)
theorem like_refl (l : List (Event L kem.CT)) : List.Forall₂ (Like h) l l := List.forall₂_same.2 fun _ _ => .inl rfl
theorem like_countP {p : Event L kem.CT → Bool} (a : List.Forall₂ (Like h) l l') (i : ∀ e e', Like h e e' → p e = p e') :
    l'.countP p = l.countP p := by
  induction a with
  | nil => rfl
  | cons b _ ih => simp only [List.countP_cons, ih, i _ _ b]
theorem like_findSome {β : Type} {p p' : Event L kem.CT → Option β} (a : List.Forall₂ (Like h) l l') (i : ∀ e e', Like h e e' → p' e' = p e) :
    l'.findSome? p' = l.findSome? p := by
  induction a with
  | nil => rfl
  | cons b _ ih => simp only [List.findSome?_cons, ih, i _ _ b]
theorem like_aims (a : List.Forall₂ (Like h) l l') (s) : l'.countP (aims s) = l.countP (aims s) := like_countP a (by
  rintro _ _ (rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩) <;> rfl)
theorem like_equal (a : List.Forall₂ (Like h) l l') (c) : l'.countP (equal c) = l.countP (equal c) := like_countP a (by
  rintro _ _ (rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩) <;> rfl)
theorem like_asked (a : List.Forall₂ (Like h) l l') : .asked k x ∈ l' ↔ .asked k x ∈ l := by
  induction a with
  | nil => rfl
  | cons b _ ih => rcases b with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> simp [ih]
theorem like_used (a : List.Forall₂ (Like h) l l') {h' b} : (∃ k, .used h' k x b ∈ l') ↔ ∃ k, .used h' k x b ∈ l := by
  induction a with
  | nil => rfl
  | cons b _ ih => rcases b with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> simp [exists_or, ih]
theorem put_apply {β : Type} (f : ℕ → Number → β) (r k b r' k') : put f r k b r' k' = if r' = r ∧ k' = k then b else f r' k' := by
  by_cases i : r' = r <;> by_cases i' : k' = k <;> simp [put, i, i']
namespace Near
variable (c : Near h D v v')
include c
theorem hidden {h'} : v'.Hidden h' ↔ v.Hidden h' := by simp only [Vault.Hidden, c.fallen]
theorem toward (s) : v'.toward s = v.toward s := by simp only [toward_eq, like_aims c.log]
theorem label : v'.label a u = v.label a u := by
  rcases u with _ | _ | _ | _ | _
  · rfl
  · simp only [Vault.label, c.origin]
  · simp only [Vault.label, c.dest]
  · exact like_findSome c.log (by rintro _ _ (rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩) <;> rfl)
  · simp only [Vault.label, c.link]
theorem keyAt : keyAt (v'.ring a) u = keyAt (v.ring a) u := by rw [c.ring]; cases u <;> rfl
theorem worth (r) : worth g v' k x r = worth g v k x r := by
  have : v'.Inner = v.Inner := funext fun _ => by simp only [Vault.Inner, c.inner]
  rw [Rare.worth, this]; rfl
variable (o : v.Hidden h)
include o
theorem shown : v'.shown k x = v.shown k x := like_findSome c.log (by
  rintro e _ (rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩)
  · simp only [c.hidden]
  · simp [c.hidden, o]
  · rfl)
theorem peek (i : k = k' ∨ v.label a u = some h) : peek g v' a u k' x = peek g v a u k x := by
  rcases i with rfl | i
  · have : v'.Hidden = v.Hidden := funext fun _ => propext c.hidden
    simp only [Rare.peek, aim, c.label, c.shown o, c.worth, this]
  · rw [Rare.peek, Rare.peek, aim_shut i o, aim_shut (c.label.trans i) (c.hidden.2 o), c.worth]; rfl
theorem marks (i : k = k' ∨ v.label a u = some h) : List.Forall₂ (Like h) (marks v a u k x) (marks v' a u k' x) := by
  rcases i with rfl | i
  · simp only [Rare.marks, c.label, c.hidden]; exact like_refl _
  · simp only [Rare.marks, c.label, c.hidden, i, o, if_true]
    split; exacts [.nil, .cons (.inr (.inl ⟨_, _, _, rfl, rfl⟩)) .nil]
theorem look : look g v' a u x = look g v a u x := c.peek o (.inl c.keyAt.symm)
theorem trace : List.Forall₂ (Like h) (trace v a u x) (trace v' a u x) := c.marks o (.inl c.keyAt.symm)
omit o in
theorem after {R R' : Ring kem} {y : KeyCall L kem.CT} (i : List.Forall₂ (Like h) n n') (r : R' = { R with dk := D a, sent := R'.sent })
    (s : Sents h a ((v.after (more v n) a R y).dest a) R.sent R'.sent) : Near h D (v.after (more v n) a R y) (v'.after (more v' n') a R' y) := by
  have ring (b) : update v'.ring a R' b = { update v.ring a R b with dk := D b, sent := (update v'.ring a R' b).sent } := by
    by_cases z : b = a
    · subst z; simpa using r
    · simpa [z] using c.ring b
  have sent {d : Seat L → _} (s : Sents h a (d a) R.sent R'.sent) (z : ∀ b ≠ a, d b = v.dest b) (b) :
      Sents h b (d b) (update v.ring a R b).sent (update v'.ring a R' b).sent := by
    by_cases z' : b = a
    · subst z'; simpa using s
    · simpa [z', z b z'] using c.sent b
  have log := List.rel_append i c.log
  cases y
  case send => exact ⟨c.keys, c.fallen, by simp only [Vault.after, c.dest, c.fallen], c.link, c.origin, c.inner, c.start, ring,
    sent s fun b z => update_of_ne z .., log⟩
  case link r me k tid got =>
    have : (((v'.ring a).sent r k).bind fun y => (v'.dest a r k).map (y.1, ·)) = ((v.ring a).sent r k).bind fun y => (v.dest a r k).map (y.1, ·) := by
      rcases c.sent a r k with ⟨z, z'⟩ | ⟨_, _, _, z, z', -⟩ <;> rw [z, z', c.dest] <;> rfl
    simp only [Vault.after, this] at s ⊢
    split <;> rename_i z <;> simp only [z] at s
    · exact ⟨c.keys, c.fallen, c.dest, by simp only [c.link], c.origin, c.inner, c.start, ring, sent s fun _ _ => rfl, log⟩
    · exact ⟨c.keys, c.fallen, c.dest, c.link, c.origin, c.inner, c.start, ring, sent s fun _ _ => rfl, log⟩
  case keep => exact ⟨c.keys, c.fallen, c.dest, c.link, by simp only [Vault.after, c.origin], c.inner, c.start, ring, sent s fun _ _ => rfl,
    .cons (.inl (by rw [r])) log⟩
  all_goals exact ⟨c.keys, c.fallen, c.dest, c.link, c.origin, c.inner, c.start, ring, sent s fun _ _ => rfl, log⟩
/-- One call on both states, if the capsules that are made and opened differ at most in the key with the name h. -/
theorem turn {x : Door L kem} (fall : ∀ d z, x = .fall d z → (v.start d).dk = D d)
    (send : ∀ a ek r me fresh k tid d, x = .key a ek (.send r me fresh k tid d) →
      let y := capsule g w v a ek me fresh k tid d; let y' := capsule g w' v' a ek me fresh k tid d
      y'.1 = y.1 ∧ (y.2 = y'.2 ∨ h = .capsule y.1 a d ∧ d ∉ v.fallen))
    (link : ∀ a ek r me k tid got y y', x = .key a ek (.link r me k tid got) → (v.ring a).sent r k = some y → (v'.ring a).sent r k = some y' →
      opened w v a r me k tid got y = opened w' v' a r me k tid got y' ∨ v.label a (.got got) = some h) :
    (turn F g w' x v').1 = (turn F g w x v).1 ∧ Near h D (turn F g w x v).2 (turn F g w' x v').2 := by
  rcases x with ⟨a, ek, x⟩ | ⟨k, x⟩ | ⟨d, z⟩ | ⟨rid, b⟩ | keys
  · suffices said g w' v' a ek x = said g w v a ek x ∧ List.Forall₂ (Like h) (logged F g w v a ek x) (logged F g w' v' a ek x) ∧
        ringed F g w' v' a ek x = { ringed F g w v a ek x with dk := D a, sent := (ringed F g w' v' a ek x).sent } ∧
        Sents h a ((v.after (more v (logged F g w v a ek x)) a (ringed F g w v a ek x) x).dest a) (ringed F g w v a ek x).sent
          (ringed F g w' v' a ek x).sent from ⟨this.1, c.after this.2.1 this.2.2.1 this.2.2.2⟩
    rcases x with _ | _ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | ⟨r, rid, handle, share, N⟩
    case send =>
      obtain ⟨i, i'⟩ := send _ _ _ _ _ _ _ _ rfl
      refine ⟨i, .cons ?_ (c.trace o), by rw [ringed, c.ring]; rfl, fun r' k' => ?_⟩
      · rw [i, c.fallen]
        rcases i' with i' | ⟨i', z⟩
        · exact .inl (by rw [i'])
        · rw [decide_eq_true z]; exact .inr (.inr ⟨_, _, _, _, _, i', rfl, rfl⟩)
      · simp only [Vault.after, ringed, update_self, put_apply]
        split
        · exact .inr ⟨(capsule g w v a ek me fresh k tid d).1, (capsule g w v a ek me fresh k tid d).2, (capsule g w' v' a ek me fresh k tid d).2,
            rfl, by rw [← i], i'.imp id fun z => by rw [if_neg z.2, z.1]; rfl⟩
        · exact c.sent a r' k'
    case link =>
      have d : ∀ n R, (v.after (more v n) a R (.link r me k tid got)).dest = v.dest := fun _ _ => by simp only [Vault.after]; split <;> rfl
      rcases c.sent a r k with ⟨z, z'⟩ | ⟨e, K, K', z, z', i⟩
      · simp only [logged, ringed, z, z', d, Option.elim]
        exact ⟨trivial, .nil, c.ring a, c.sent a⟩
      have i' := link _ _ _ _ _ _ _ _ _ rfl z z'
      simp only [logged, ringed, z, z', d, Option.elim]
      refine ⟨trivial, List.rel_append (c.marks o i') (c.marks o i), by rw [c.peek o i, c.peek o i', c.ring], fun r' k' => ?_⟩
      simp only [put_apply]
      split; exacts [.inl ⟨rfl, rfl⟩, c.sent a r' k']
    case keep =>
      have p : pairs g v' a r rid = pairs g v a r rid := funext fun j => by simp only [pairs, c.look o]
      have l : Rare.look g v' a .hk (.coinKey handle (record F a.2 share N (pairs g v' a r rid))) =
        Rare.look g v a .hk (.coinKey handle (record F a.2 share N (pairs g v a r rid))) := by rw [p]; exact c.look o
      refine ⟨rfl, ?_, by simp only [ringed, l, p]; rw [c.ring], c.sent a⟩
      simp only [logged, p]
      refine List.rel_append (c.trace o) ?_
      unfold stored
      induction (List.finRange 128).reverse with
      | nil => exact .nil
      | cons j t ih => exact List.rel_append (by beta_reduce; split; exacts [.nil, c.trace o]) ih
    case test => exact ⟨by simp only [said, c.look o], c.trace o, c.ring a, c.sent a⟩
    all_goals exact ⟨c.look o, c.trace o, c.ring a, c.sent a⟩
  · exact ⟨by simp only [Rare.turn, c.shown o, c.worth], c.keys, c.fallen, c.dest, c.link, c.origin, c.inner, c.start, c.ring, c.sent,
      .cons (.inl rfl) c.log⟩
  · refine ⟨by simp only [Rare.turn, c.start, ← fall d z rfl], c.keys, by simp only [Rare.turn, c.fallen], c.dest, c.link, c.origin, c.inner,
      c.start, c.ring, c.sent, List.rel_append ?_ c.log⟩
    rw [c.origin, c.ring]; exact like_refl _
  · exact ⟨rfl, c.keys, c.fallen, c.dest, c.link, c.origin, by simp only [Rare.turn, Vault.join, c.inner], c.start, c.ring, c.sent, c.log⟩
  · refine ⟨rfl, c.keys, c.fallen, c.dest, c.link, c.origin, c.inner, ?_, fun b => ?_, fun b r k => ?_, c.log⟩ <;>
      dsimp only [Rare.turn] <;> rw [c.start, c.fallen]
    · rfl
    · rfl
    rcases z : (v.start b).sent r k with _ | ⟨e, K⟩; exacts [.inl ⟨z, z⟩, .inr ⟨e, K, K, z, z, .inl rfl⟩]
end Near
end Graupel.Reshare.Moves.Rare.Cca
