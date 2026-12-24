import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Quiet
/-! # From the game over three parts to the game over the tables: the order to begin, and the rounds with pads and tags alone -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message prim among used)
open Graupel.Release (Entry)
open Plays (mem_honest)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {l : List Entry} {i : Party} {o : Order Λ} {n : ℕ}
  {x : Lower Λ} {y : Tables Λ} {V : Vault Λ}

theorem Core.more {n' : ℕ} (c : Core T N h F e P a b k B g n x y) (l : n ≤ n') : Core T N h F e P a b k B g n' x y :=
  { c with size := c.size.trans (by exact_mod_cast l) }
theorem Still.split {α S} {r : α × Store Λ × Lower Λ} {r'} (q : Still S V x y r r') :
    ∃ u x' y', r = (u, V.store, x') ∧ r' = (u, V, y') ∧ Quiet S x x' y y' :=
  ⟨r.1, r.2.2, r'.2.2, by rw [← q.2.1], by rw [q.1, ← q.2.2.1], q.2.2.2⟩
theorem TagsBut.more {X X' t} (c : TagsBut k X t) (l : ∀ z, X z → X' z) : TagsBut k X' t :=
  fun n i j z d u v m => (c n i j z d u v m).imp_left (l _)
/-- A message with no store, after which the layer does no more. -/
theorem ends_sent {m s} (fell : k.fallen = fallen T N F g) (sound : k.Sound N h i o s V)
    (plain : i ≠ h ∨ (k.seats i).round ≠ 30 ∧ s.round ≠ 24) (c : Core T N h F e P a b (sent k i s V) B g n x y) :
    Ends T N h F e P a b k B g l i o n ((some m, none, s), V.store, x) ((some m, none, s), V, y) := by
  have : endR T N h F e k g l i o (some m, none, s) V = pure (some m, sent k i s V, g, l) := by
    rw [endR, if_neg fun c => c.2 sound]
    dsimp only
    split_ifs with c c'
    · rfl
    · exact absurd c' (plain.resolve_left c).1
    · rw [decide_eq_false (plain.resolve_left c).2, Bool.or_false]; rfl
  intro u hu
  rw [this, mem_lawWith_pure] at hu
  subst hu
  exact ⟨rfl, rfl, fell, c⟩
theorem turned_sent {s : Seat Λ} (w : V.store = k.vault.store) (name : s.hist.1 = (k.seats i).hist.1) : Turned k (sent k i s V) i s :=
  ⟨rfl, rfl, rfl, by rw [← w]; rfl, by rw [← w]; rfl, name⟩
/-- The relation after a message in a round in which h neither deals, commits nor opens, and nobody stores. -/
theorem Midway.sent {X s p v G} (c : Midway T N h F e P a b k B g i X n x V y) (heard : Heard N k i p V G) (next : Next (k.seats i) s p v)
    (takes : Keygen.Whole.Order.Takes (part x.1) (k.seats i).view (k.seats i).round (p.reply 0 0 0 0 0) v)
    (r : (k.seats i).round ≠ 31 ∧ (i ≠ h ∨ (k.seats i).round ≠ 23 ∧ (k.seats i).round ≠ 29 ∧ (k.seats i).round ≠ 30))
    (new : ∀ n j j' z d, X (.inl ((n, min j j', max j j'), j', j, .tag z d)) →
      j = i ∧ d = (k.seats i).hist ∨ n = names k j' j ∧ Made (sent k i s V) j' d z) :
    Core T N h F e P a b (sent k i s V) B g n x y := by
  have m : Moved x.1 k (Guard.sent k i s V) i s p v := ⟨turned_sent c.store (by rw [next.hist]), next, rfl, takes⟩
  have rd := next.round; have q := m.range
  refine ⟨c.answers, c.hashes, c.size, m.order c.order c.prints c.mem heard ?_ c.order.base (if_neg r.1).symm, m.tags c.order c.tags new,
    m.prints c.order c.prints (r.2.imp_right (·.2)) (by rw [c.vault]; rfl) rfl rfl, m.turned.cells c.cells (by omega) (by omega)
      (fun n u => ?_) rfl (by rw [c.vault]; rfl) fun _ u => ?_⟩
  · rw [m.said_old (r.2.imp Ne.symm fun u => by omega)]; exact c.order.dealt
  · rw [Upto, m.turned.self] at u; unfold Upto; omega
  · rw [next.dealt, if_neg (r.2.resolve_left (· u)).1]
theorem speak_pad (s : Seat Λ) {ι : ℕ} (r : ι = 23 ∨ ι = 25 ∨ ι = 26 ∨ ι = 27 ∨ ι = 29) : ∃ (f : _ → Message) (u : _), s.speak T N ι =
    (fun w => (f w, { s with round := ι })) <$> prim (.pad s.me ι s.hist u) := by
  rcases r with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
theorem speak_weights (s : Seat Λ) : ∃ (f : _ → _ → Message) (u : _), s.speak T N 28 = prim (.pad s.me 28 s.hist u) >>= fun w =>
    (fun t => (f w t, { s with round := 28 })) <$> Seat.tagsTo N { s with round := 28 } .weights := ⟨_, _, rfl⟩
theorem padded : Speaks fun ι => 24 ≤ ι ∧ ι ≤ 28 := by
  intro Λ T N h loads E F e P a b fit keep _ k i r B g l n x V y p sealed tags z v c heard takes pass
  have sound (s) : k.Sound N h i (.reply p sealed tags) s V := heard.sound (by rw [c.store]) fun u => by omega
  have me := c.order.me i
  let s : Seat Λ := { Seat.after { k.seats i with points := z } (p.cut N) sealed v with round := (k.seats i).round + 1 }
  have next : Next (k.seats i) s (p.cut N) v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun _ => rfl, fun _ => rfl⟩
  have pad (u) := pad_on (T := T) (N := N) (h := h) (e := e) (a := a) (b := b) (C := k.fallen) (B := B.getD k.fallen) (V := V) keep
    s.me ((k.seats i).round + 1) s.hist u c.answers fun z m => c.cells.same z (padding_free m)
  have fin {X x' y'} (c' : Midway T N h F e P a b k B g i X n x' V y') (grow : ∀ z u, x.1 z = some u → x'.1 z = some u) (new) (m) :
      Ends T N h F e P a b k B g l i (.reply p sealed tags) (n + 128) ((some m, none, s), V.store, x') ((some m, none, s), V, y') :=
    ends_sent c.fell (sound s) (.inr ⟨by omega, by show _ + 1 ≠ 24; omega⟩)
      ((c'.sent heard next (One.takes_mono grow takes) ⟨by omega, .inr (by omega)⟩ new).more (Nat.le_add_right ..))
  have one {r : _ × Store Λ × Lower Λ} {r' : _ × Vault Λ × Tables Λ} (q : Still (α := Keygen.Whole.Padded) Padding V x y r r') (m) :
      Ends T N h F e P a b k B g l i (.reply p sealed tags) (n + 128) ((some m, none, s), r.2) ((some m, none, s), r'.2) := by
    obtain ⟨_, w, x'⟩ := r; obtain ⟨_, V', y'⟩ := r'; obtain ⟨-, rfl, rfl, q⟩ := q
    exact fin (c.quiet q (fun _ => padding_free) fun _ _ _ _ _ => False.elim) q.gains.answers.2 (fun _ _ _ _ _ u => .inl u) m
  rw [Keygen.Links.Counts.finish, if_neg (not_not.2 pass), if_neg (by omega), ← c.store]
  refine Coupled.mono (k := 1) (ε := 0) (map_on ?_) (fun _ _ => id) le_rfl zero_le
  by_cases ι : (k.seats i).round = 27
  swap
  · obtain ⟨f, u, eq⟩ := speak_pad (T := T) (N := N) (Seat.after { k.seats i with points := z } (p.cut N) sealed v)
      (ι := (k.seats i).round + 1) (by omega)
    rw [eq]
    exact map_on ((pad u).imp fun _ _ _ _ q => q.1 ▸ one q _)
  obtain ⟨f, u, eq⟩ := speak_weights (T := T) (N := N) (Seat.after { k.seats i with points := z } (p.cut N) sealed v)
  have up : 28 = (k.seats i).round + 1 := by omega
  rw [up] at eq
  rw [eq, ← add_zero 0]
  refine seq_on (pad u) fun _ _ still => ?_
  obtain ⟨u, x', y', rfl, rfl, q⟩ := Still.split still
  have c' := c.quiet q (fun _ => padding_free) fun _ _ _ _ _ => False.elim
  refine map_on ((tags_on s .weights c'.answers fun z m => c'.cells.same z (tagging_free m)).imp fun _ _ _ _ still => ?_)
  obtain ⟨t, x'', y'', rfl, rfl, q'⟩ := Still.split still
  refine fin (X := fun z => Tested k i z ∨ Tagging V s.me .weights s.hist z) (Midway.quiet { c' with tags := c'.tags.more fun _ => .inl } q'
    (fun _ => tagging_free) fun _ _ _ _ _ => .inr) (fun z u m => q'.gains.answers.2 z u (q.gains.answers.2 z u m)) ?_ _
  rintro n j j' z d (u | u)
  · exact .inl u
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u.name
  exact .inr ⟨by rw [c.store]; rfl, s.view, by rw [up, show s.me = i from me]; exact (congrFun (update_self ..) _).trans (update_self ..)⟩
end Graupel.Adaptive.Keygen.Wire.Guard
