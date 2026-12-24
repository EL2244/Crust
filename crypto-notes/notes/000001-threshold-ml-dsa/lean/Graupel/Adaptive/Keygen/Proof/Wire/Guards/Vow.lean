import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Quiet
/-! # From the game over three parts to the game over the tables: the commitment and its opening -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Ring Seat Vow Part Coins Peer Exact Message prim)
open Graupel.Release (Entry)
open MoulinUnaided (shareBits)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k k' : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {l : List Entry} {i : Party} {C B' : Finset Party}
  {n : ℕ} {x x' : Lower Λ} {y y' : Tables Λ} {V V' : Vault Λ} {S X : Secret Λ → Prop}
namespace Vowing

/-! ## The parts of the relation that do not read G -/
variable (T N h F e P a b k B g) in
structure Half (X : Secret Λ → Prop) (x : Lower Λ) (y : Tables Λ) : Prop where
  answers : y.1 = x.1
  order : Orderly N h k B x.1
  tags : TagsBut k X x.2.2.1
  cells : Cells T N h F e P a b k B False g x.2.2.1 x.2.2.2 y.2
theorem half (c : Midway T N h F e P a b k B g i X n x V y) : Half T N h F e P a b k B g X x y := ⟨c.answers, c.order, c.tags, c.cells⟩
theorem Half.gain (c : Half T N h F e P a b k B g X x y) (q : Gains S x x' y y') (s : ∀ z, S z → ¬ Apart N h k B z) :
    Half T N h F e P a b k B g (fun z => X z ∨ S z) x' y' :=
  ⟨q.answers.1, c.order.gain q.answers.2, TagsBut.gain (fun n i j z d u v m => (c.tags n i j z d u v m).imp_left .inl) q
    fun _ _ _ _ _ => .inr, c.cells.gain q s⟩
/-- The states after a message with tags on the value z, in a round after the dealing and before the store. -/
theorem tie_sent {s p v G z msg} (m : Moved x.1 k k' i s p v) (fell : k.fallen = fallen T N F g) (hi : i ∈ honest N k.fallen)
    (c : Half T N h F e P a b k B g (fun c => Tested k i c ∨ Tagging V i z s.hist c) x y) {G' u} (old : Prints N h k B G' u)
    (heard : Heard N k i p V' G) (names : V.store.1.names = k.vault.store.1.names) (made : Made k' i s.hist z)
    (r : 24 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 30) (dealt : k'.dealt = k.dealt) (handle : k'.handle = k.handle)
    (given : k'.vault.given = k.vault.given) (hashes : ∀ z, y.2 (.inl z) = x.2.1.1 z) (size : {z | x.2.1.1 z ≠ none}.encard ≤ n)
    (prints : Prints N h k' B x.2.1.1 x.2.1.2) :
    Tie T N h F e P a b n (endL T N F k B g l i (some msg, none, s) k'.vault.store, x) ((k', g, l), y) := by
  have t := m.turned; have rd := m.next.round
  refine ⟨by simp only [endL, t.seats, t.named, Option.elim_none], t.fallen.trans fell, c.answers, hashes, size,
    m.order c.order old hi heard ?_ (handle ▸ c.order.base) (if_neg (by omega)).symm, m.tags c.order c.tags fun n j j' z' d q => ?_, prints,
    t.cells c.cells (by omega) (by omega) (fun n q => ?_) dealt given fun _ _ => m.next.dealt.trans (if_neg (by omega))⟩
  · rw [dealt, m.said_old (.inr (by omega))]; exact c.order.dealt
  · refine q.imp id fun q => ?_
    obtain ⟨rfl, q', rfl, rfl⟩ := q.name
    exact ⟨q'.trans (by rw [names]; rfl), made⟩
  · rw [Upto, t.self] at q; unfold Upto; omega
theorem finish_speak {s : Seat Λ} {z p sealed v} (ok : Seat.Passes T N loads { s with points := z } v s.round) (r : s.round ≠ 31) :
    Keygen.Links.Counts.finish T N loads s z p sealed v =
      (fun y => (some y.1, none, y.2)) <$> (Seat.after { s with points := z } p sealed v).speak T N (s.round + 1) := by
  rw [Keygen.Links.Counts.finish, if_neg (not_not.2 ok), if_neg r]
theorem speak_vow {s : Seat Λ} (me : s.me = i) : s.speak T N 30 = prim (.vow i s.hist (0, 0, 0, s.view.check s.held)) >>= fun c =>
    (fun t => (({ vow := c, tags := t } : Message), { s with round := 30, vow := c })) <$> Seat.tagsTo N { s with round := 30 } (.vow c) := by
  subst me; rfl
theorem speak_reveal {s : Seat Λ} (me : s.me = i) : s.speak T N 31 = prim (.reveal i) >>= fun r =>
    (fun t => (({ opening := r, tags := t } : Message), { s with round := 31, opening := r })) <$>
      Seat.tagsTo N { s with round := 31 } (.opening r) := by subst me; rfl
theorem end_plain {o m s} (sound : k.Sound N h i o s V) (l' : i ≠ h ∨ (k.seats i).round ≠ 30 ∧ s.round ≠ 24) :
    endR T N h F e k g l i o (some m, none, s) V = pure (some m, sent k i s V, g, l) := by
  rw [endR, if_neg fun c => c.2 sound]
  by_cases c : i ≠ h
  · exact if_pos c
  obtain ⟨l₁, l₂⟩ := l'.resolve_left c
  simp only [if_neg c, if_neg l₁, pure_bind, l₂, decide_false, Bool.or_false]
  rfl

/-- No party has stored while an honest party has not sent its last message. -/
theorem unstored (c : Midway T N h F e P a b k B g i X n x V y) (m : k.said i 31 = none) : B = none :=
  Option.eq_none_iff_forall_ne_some.2 fun B' q => by
    obtain ⟨d, w, -, s, -⟩ := c.prints.stored B' q
    exact nomatch m.symm.trans (s i (mem_honest.2 ⟨(mem_honest.1 c.mem).1, fun l => (mem_honest.1 c.mem).2 (c.order.within B' q l)⟩))

/-! ## The commitment -/
/-- The cells that a commitment of a party other than h reads. -/
def Vowed (h : Party) (z : Secret Λ) : Prop := Padding z ∨ ∃ s j d u, z = .inr (.opening s j d u) ∧ j ≠ h
theorem vowed_free {z : Secret Λ} (m : Vowed h z) : ¬ Apart N h k B z := by
  rcases m with m | ⟨_, _, _, _, rfl, m⟩
  exacts [padding_free m, m]
theorem vowed_tag {n i j z d} (m : Vowed (Λ := Λ) h (.inl (n, j, i, .tag z d))) : X (.inl (n, j, i, .tag z d)) := by
  rcases m with m | ⟨_, _, _, _, m, -⟩
  exacts [m.elim, nomatch m]
theorem vow_other (c : Midway T N h F e P a b k B g i X n x V y) (ne : i ≠ h) (d u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = { V with store := r.2.1 } ∧ r.2.1.1.names = V.store.1.names ∧ r.2.1.2 = V.store.2 ∧
        Midway T N h F e P a b k B g i X (n + 1) r.2.2 V r'.2.2 ∧ ∀ z u, x.1 z = some u → r.2.2.1 z = some u) 1 ((n + 1 : ℕ) / 2 ^ 512)
      (lawWith (storeL T N h e P a b C B') (prim (.vow i d u)) (V.store, x)) (lawWith (storeR N h e P C) (prim (.vow i d u)) (V, y)) := by
  refine call_on (z := .inr (.vow i d u)) ?_
  rw [laying, guarded, if_pos ne, if_pos ne, Vault.real]
  dsimp only
  rw [running_prim, running_prim, Functor.map_map, Ring.answer]
  have more {x y} (c : Midway T N h F e P a b k B g i X n x V y) : Midway T N h F e P a b k B g i X (n + 1) x V y :=
    { c with size := c.size.trans (by exact_mod_cast n.le_succ) }
  refine map_on ?_
  rcases V.store.1.vowed i with _ | w
  swap
  · exact (Coupled.pure ⟨rfl, rfl, rfl, rfl, more c, fun _ _ => id⟩).mono (fun _ _ => id) le_rfl zero_le
  have free {x y} (c : Midway T N h F e P a b k B g i X n x V y) (z) (m : Vowed h z) := c.cells.same z (vowed_free m)
  simp only [via_bind]
  refine (seq_on (inside_same (S := Vowed h) (inside_share _ _ _ _ fun _ _ _ => .inl trivial) c.answers (free c)) fun r r' ⟨e₁, q₁⟩ => ?_).mono
    (fun _ _ => id) le_rfl (zero_add _).le
  have c₁ := c.quiet q₁ (fun _ => vowed_free) fun _ _ _ _ _ => vowed_tag
  rw [← e₁]
  refine (seq_on (inside_same (S := Vowed h) (p := Ring.coins _) (by exact ⟨.inr ⟨_, _, _, _, rfl, ne⟩, fun _ => trivial⟩) c₁.answers (free c₁)) fun r₂ r₂' ⟨e₂, q₂⟩ => ?_).mono
    (fun _ _ => id) le_rfl (zero_add _).le
  have c₂ := c₁.quiet q₂ (fun _ => vowed_free) fun _ _ _ _ _ => vowed_tag
  rw [← e₂]
  refine (bind_on (hash_same (S := fun _ => False) _ c₂.answers c₂.hashes c₂.prints c₂.size) (ε' := 0)
    fun r₃ r₃' ⟨e₃, q₃, a₁, _, _, a₂, a₃⟩ => Coupled.pure ?_).mono (fun _ _ => id) le_rfl (add_zero _).le
  exact ⟨by rw [e₃], by rw [e₃], rfl, rfl, ⟨c.fell, c.mem, c.vault, q₃.answers.1, a₁, a₂, c₂.order.gain q₃.answers.2,
    c₂.tags.gain q₃ fun _ _ _ _ _ => False.elim, a₃, c₂.cells.gain q₃ fun _ => False.elim⟩,
    fun z u m => q₃.answers.2 z u (q₂.gains.answers.2 z u (q₁.gains.answers.2 z u m))⟩
theorem vow_own (o : y.1 = x.1) (s : ∀ z, Padding z → x.2.2.1 z = y.2 (.inr z)) (new : x.2.1.2 h = none) (d) (u : Moulin.F) :
    Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ ∃ t x₁ z, r'.2.1 = { V with pad := t } ∧ Quiet Padding x x₁ y r'.2.2 ∧
        r.2.2 = (x₁.1, (x₁.2.1.1, z), x₁.2.2) ∧ z h = some (Λ.sid d.1, r.1, some (shareBits (u + t)), none))
      (lawWith (storeL T N h e P a b C B') (prim (.vow h d (0, 0, 0, u))) (V.store, x))
      (lawWith (storeR N h e P C) (prim (.vow h d (0, 0, 0, u))) (V, y)) := by
  refine call_on (z := .inr (.vow h d _)) ?_
  rw [laying, guarded, if_neg (not_not.2 rfl), if_neg (not_not.2 rfl)]
  refine (seq_on (ε' := 0) (real_same (S := Padding) (z := .pad h 31 d 0) (.map (inside_share _ _ _ _ fun _ _ _ => trivial)) o s)
    fun r r' ⟨e₁, e₂, q, w⟩ => ?_).mono (fun _ _ => id) le_rfl (zero_add _).le
  have w : r.1.2 = V.store := Prod.ext (w _ (leaves_keep _)).1 (w _ (leaves_keep _)).2
  rw [lawWith_map, show vowing _ = call (R := Piece.Ans Λ) (.inr (.inl (.vow ..))) from rfl, lawWith_call, pieces_vow, lawWith_sample_seq]
  simp only [Keygen.Links.Vows.host, q.gains.vowed, new, PMF.map_comp]
  exact Exact.same fun t _ => Coupled.pure ⟨rfl, w, _, r.2, _, by rw [e₂, w], q, rfl, by rw [← e₁]; exact put_self ..⟩

/-! ## The opening -/
theorem reveal_own {s t u} (old : x.2.1.2 h = some (s, t, some u, none)) :
    Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2 = (V, y) ∧ ∃ G z, r.2.2 = (x.1, (G, z), x.2.2) ∧
        G (s, h, r.1) = some (t.1, t.2 - u) ∧ ∀ c, c ≠ (s, h, r.1) → G c = x.2.1.1 c)
      (lawWith (storeL T N h e P a b C B') (prim (.reveal h)) (V.store, x)) (lawWith (storeR N h e P C) (prim (.reveal h)) (V, y)) := by
  refine call_on (z := .inr (.reveal h)) ?_
  rw [laying, guarded, if_neg (not_not.2 rfl), if_pos rfl, lawWith_map, lawWith_map,
    show vowing _ = call (R := Piece.Ans Λ) (.inr (.inl (.reveal ..))) from rfl, lawWith_call, pieces_vow, lawWith_sample]
  simp only [Keygen.Links.Vows.host, old, PMF.map_comp]
  exact Exact.same_map fun r _ => ⟨rfl, rfl, rfl, _, _, rfl, put_self .., fun _ => put_ne⟩
/-- The search leaves the tables alone, and it reads the value of each entry that the table of G holds. -/
theorem mem_searched {s : Seat Λ} {G : Hashes} (same : ∀ z, y.2 (.inl z) = G z)
    (apart : ∀ d j r r' u u', j ≠ h → G (d, j, r) = some u → G (d, j, r') = some u' → u.1 = u'.1 → r = r') :
    ∀ r ∈ (lawWith tables (searched N h s : Over Λ Ask.Ans _) y).support, r.2 = y ∧ ∀ j z u, Peer N h j →
      G (Λ.sid s.hist.1, j, z) = some u → u.1 = (s.vows j).1 → (partialInv shareBits ((s.vows j).2 - u.2)).getD 0 = r.1 j := by
  intro r m
  rw [searched, Keygen.Links.among] at m
  have := Keygen.Links.each_post (h := tables) (Le := fun t t' => t' = t) (fun _ => rfl) (fun a b => b.trans a) (Pre := fun _ t => t = y)
    (Post := fun j w _ => ∀ z u, Peer N h j → G (Λ.sid s.hist.1, j, z) = some u → u.1 = (s.vows j).1 →
      (partialInv shareBits ((s.vows j).2 - u.2)).getD 0 = w) (fun _ _ _ _ _ => id) (fun j t q r hr => ?_) (fun _ => rfl) r m
  · exact ⟨this.1, this.2⟩
  clear m
  subst q
  split_ifs at hr with l
  swap
  · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, fun _ _ q => absurd q l, fun _ _ => id⟩
  obtain ⟨w, m, rfl⟩ := mem_lawWith_map.1 hr
  rw [note, lawWith_call, tables_note, noting, lawWith_pure, PMF.pure_map, PMF.pure_map, PMF.mem_support_pure_iff] at m
  subst m
  refine ⟨rfl, fun z u _ q q' => ?_, fun _ _ => id⟩
  have ex : ∃ w : Digest × Vow, t.2 (.inl (Λ.sid s.hist.1, j, w.1)) = some w.2 ∧ w.2.1 = (s.vows j).1 := ⟨(z, u), (same _).trans q, q'⟩
  have c := (same _).symm.trans ex.choose_spec.1
  have := apart _ j _ _ _ _ l.2 c q (ex.choose_spec.2.trans q'.symm)
  rw [this, q] at c
  dsimp only
  rw [dif_pos ex, ← Option.some.inj c]; rfl
end Vowing
open Vowing
theorem vows : Speaks (· = 29) := by
  intro Λ T N h loads E F e P a b fit keep point k i r B g l n x V y p sealed tags z v c heard takes ok
  rw [finish_speak ok (by omega), ← c.store]
  generalize hs : Seat.after { k.seats i with points := z } (Part.cut N p) sealed v = s
  have me : s.me = i := by rw [← hs]; exact c.order.me i
  have next (t : Vow) : Next (k.seats i) { s with round := 30, vow := t } (p.cut N) v := by
    subst hs; exact ⟨rfl, by rw [r], rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun q => absurd r q, fun _ => rfl⟩
  have sound (t V') : k.Sound N h i (.reply p sealed tags) t V' := ⟨fun q => by omega, fun q => by omega⟩
  have last {x₁ y₁ V₁ t} {m : _ → Message} (c₁ : Half T N h F e P a b k B g (Tested k i) x₁ y₁) (grow : ∀ z u, x.1 z = some u → x₁.1 z = some u)
      (names : V₁.store.1.names = k.vault.store.1.names) (out : V₁.store.2 = k.vault.store.2) (given : V₁.given = k.vault.given)
      (hashes : ∀ z, y₁.2 (.inl z) = x₁.2.1.1 z) (size : {z | x₁.2.1.1 z ≠ none}.encard ≤ (n + 128 : ℕ))
      (prints : Moved x₁.1 k (sent k i { s with round := 30, vow := t } V₁) i { s with round := 30, vow := t } (p.cut N) v →
        Prints N h (sent k i { s with round := 30, vow := t } V₁) B x₁.2.1.1 x₁.2.1.2) :
      Exact (fun r r' => Ends T N h F e P a b k B g l i (.reply p sealed tags) (n + 128)
          ((some (m r.1), none, { s with round := 30, vow := t }), r.2) ((some (m r'.1), none, { s with round := 30, vow := t }), r'.2))
        (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) (Seat.tagsTo N { s with round := 30 } (.vow t)) (V₁.store, x₁))
        (lawWith (storeR N h e P k.fallen) (Seat.tagsTo N { s with round := 30 } (.vow t)) (V₁, y₁)) := by
    refine (tags_on _ _ c₁.answers fun _ q => c₁.cells.same _ (tagging_free q)).imp ?_
    rintro ⟨t₁, w, x₂⟩ - ⟨t₂, V₂, y₂⟩ - ⟨e₁, e₂, e₃, q⟩ u hu
    dsimp only at e₁ e₂ e₃ q hu ⊢
    subst e₁ e₂ e₃
    rw [end_plain (sound ..) (.inr ⟨by omega, show (30 : ℕ) ≠ 24 by omega⟩), mem_lawWith_pure] at hu
    subst hu
    have mv (o : Answers) (g : ∀ z u, x.1 z = some u → o z = some u) : Moved o k (sent k i { s with round := 30, vow := t } V₂) i
        { s with round := 30, vow := t } (p.cut N) v := ⟨⟨rfl, rfl, rfl, names, out, by rw [(next t).hist]⟩, next t, rfl, One.takes_mono g takes⟩
    have m₂ := mv x₂.1 fun z u m => q.gains.answers.2 z u (grow z u m)
    refine ⟨rfl, tie_sent m₂ c.fell c.mem (V := V₂) (z := .vow t) (me ▸ c₁.gain q.gains fun _ => tagging_free) c.prints heard names
      ⟨⟨_, m₂.said_new⟩, by rw [m₂.turned.self]⟩ (by omega) rfl rfl given (fun z => (q.right z).trans ((hashes z).trans (by rw [q.left])))
      (q.left ▸ size) (q.left ▸ q.gains.vowed ▸ prints (mv _ grow))⟩
  refine map_on ?_
  rw [show (k.seats i).round + 1 = 30 by omega, speak_vow me]
  by_cases ne : i = h
  swap
  · refine (seq_on (ε' := 0) (vow_other c ne _ _) ?_).mono (fun _ _ => id) le_rfl
      ((add_zero _).trans_le (ENNReal.div_le_div_right (by exact_mod_cast (by omega)) _))
    rintro ⟨t, w, x₁⟩ ⟨t', V₁, y₁⟩ ⟨e₁, e₂, names, out, c₁, grow⟩
    dsimp only at e₁ e₂ names out c₁ grow ⊢
    subst e₁
    obtain rfl : w = V₁.store := by rw [e₂]
    refine map_on (last (half c₁) grow (names.trans (by rw [c.store])) (out.trans (by rw [c.store]))
      (by rw [e₂, c.vault]) c₁.hashes (c₁.size.trans (by exact_mod_cast (by omega))) fun m => ?_)
    exact m.prints c₁.order c₁.prints (.inl ne) (by rw [e₂, c.vault]; rfl) rfl rfl
  subst ne
  refine (seq_on (ε' := 0) (vow_own c.answers (fun _ q => c.cells.same _ (padding_free q)) (c.prints.unvowed ⟨by omega, by omega⟩) _ _) ?_).mono
    (fun _ _ => id) le_rfl ((add_zero _).trans_le zero_le)
  rintro ⟨t, w, x₁⟩ ⟨t', V₁, y₁⟩ ⟨e₁, e₂, u, x₀, vw, e₃, q, e₄, e₅⟩
  dsimp only at e₁ e₂ e₃ q e₄ e₅ ⊢
  subst e₁ e₄
  obtain rfl : w = V₁.store := by rw [e₂, e₃]
  have c₁ := c.quiet q (fun _ => padding_free) fun _ _ _ _ _ => False.elim
  refine map_on (last ⟨c₁.answers, c₁.order, c₁.tags, c₁.cells⟩ q.gains.answers.2
    (by rw [e₂, c.store]) (by rw [e₂, c.store]) (by rw [e₃, c.vault]) c₁.hashes (c₁.size.trans (by exact_mod_cast (by omega))) fun m => ?_)
  have low := unstored c (m.unsaid c₁.order (by omega))
  refine ⟨c₁.prints.apart, fun q => ?_, fun q => ?_, fun _ => ?_, by rw [low]; nofun⟩
  · rw [m.said_old (ι := 31) (.inr (show (31 : ℕ) ≠ 30 by omega)), m.unsaid c₁.order (by omega)] at q; cases q
  · have := q.2; rw [m.turned.self] at this; exact absurd this (by dsimp only; omega)
  · rw [m.turned.self, e₃]; exact e₅
theorem reveals : Speaks (· = 30) := by
  intro Λ T N h loads E F e P a b fit keep point k i r B g l n x V y p sealed tags z v c heard takes ok
  rw [finish_speak ok (by omega), ← c.store]
  generalize hs : Seat.after { k.seats i with points := z } (Part.cut N p) sealed v = s
  have me : s.me = i := by rw [← hs]; exact c.order.me i
  have next (t) : Next (k.seats i) { s with round := 31, opening := t } (p.cut N) v := by
    subst hs; exact ⟨rfl, by rw [r], rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun _ => rfl, fun q => absurd r q⟩
  have names : V.store.1.names = k.vault.store.1.names := by rw [c.store]
  have sound (t) : k.Sound N h i (.reply p sealed tags) t V := heard.sound names fun q => by omega
  have mv (t) {k' : Desk Λ} (o : Answers) (g : ∀ z u, x.1 z = some u → o z = some u) (k₁ : k'.seats = update k.seats i { s with round := 31, opening := t })
      (k₂ : k'.fallen = k.fallen) (k₃ : k'.named = k.named) (k₄ : k'.vault = V)
      (k₅ : k'.said = update k.said i (update (k.said i) 31 (s.hist, s.view))) : Moved o k k' i { s with round := 31, opening := t } (p.cut N) v :=
    ⟨⟨k₁, k₂, k₃, by rw [k₄, c.store], by rw [k₄, c.store], by rw [(next t).hist]⟩, next t, k₅, One.takes_mono g takes⟩
  refine (map_on ?_).mono (fun _ _ => id) le_rfl zero_le
  rw [show (k.seats i).round + 1 = 31 by omega, speak_reveal me, ← add_zero 0]
  by_cases ne : i = h
  swap
  · refine seq_on (plain_on (S := fun _ => False) (z := .reveal i) (by rw [laying, if_pos ne]) (by rw [guarded, if_neg ne]) trivial rfl rfl
      c.answers fun _ => False.elim) ?_
    rintro ⟨t, w, x₁⟩ ⟨t', V₁, y₁⟩ ⟨e₁, e₂, e₃, q₁⟩
    dsimp only at e₁ e₂ e₃ q₁ ⊢
    subst e₁ e₂ e₃
    have c₁ := c.quiet q₁ (fun _ => False.elim) fun _ _ _ _ _ => False.elim
    refine map_on ((tags_on _ _ c₁.answers fun _ q => c₁.cells.same _ (tagging_free q)).imp ?_)
    rintro ⟨t₁, w, x₂⟩ - ⟨t₂, V₂, y₂⟩ - ⟨e₁, e₂, e₃, q⟩ u hu
    dsimp only at e₁ e₂ e₃ q hu ⊢
    subst e₁ e₂ e₃
    rw [end_plain (sound _) (.inl ne), mem_lawWith_pure] at hu
    subst hu
    have m := mv t (k' := sent k i { s with round := 31, opening := t } V₂) x₂.1
      (fun z u m => q.gains.answers.2 z u (q₁.gains.answers.2 z u m)) rfl rfl rfl rfl rfl
    have h₂ : Half T N h F e P a b k B g (fun c => Tested k i c ∨ Tagging V₂ i (.opening t) s.hist c) x₂ y₂ :=
      me ▸ (half c₁).gain q.gains fun _ => tagging_free
    exact ⟨rfl, tie_sent m c.fell c.mem h₂ c.prints heard names ⟨⟨_, m.said_new⟩, by rw [m.turned.self]⟩ (by omega) rfl rfl (by rw [c.vault]; rfl)
      (fun z => (q.right z).trans ((c₁.hashes z).trans (by rw [q.left]))) (q.left ▸ c₁.size.trans (by exact_mod_cast (by omega)))
      (q.left ▸ q.gains.vowed ▸ m.prints h₂.order c₁.prints (.inl ne) (by rw [c.vault]; rfl) rfl rfl)⟩
  subst ne
  refine seq_on (reveal_own (c.prints.vowed r)) ?_
  rintro ⟨t, w, x₁⟩ ⟨t', u⟩ ⟨e₁, e₂, e₃, G, vw, e₄, new, old⟩
  dsimp only at e₁ e₂ e₃ e₄ new old ⊢
  subst e₁ e₂ e₃ e₄
  refine map_on ((tags_on (x := (x.1, (G, vw), x.2.2)) _ _ c.answers fun _ q => c.cells.same _ (tagging_free q)).imp ?_)
  rintro ⟨t₁, w, x₂⟩ - ⟨t₂, V₂, y₂⟩ - ⟨e₁, e₂, e₃, q⟩ u hu
  dsimp only at e₁ e₂ e₃ q hu ⊢
  subst e₁ e₂ e₃
  rw [endR, if_neg fun c => c.2 (sound _)] at hu
  simp only [ne_eq, not_true_eq_false, if_false, if_pos r] at hu
  obtain ⟨w, hw, hu⟩ := mem_lawWith_seq.1 hu
  obtain ⟨same, found⟩ := mem_searched (fun z => (q.right z).trans (c.hashes z)) c.prints.apart w hw
  obtain ⟨w', hw', hu⟩ := mem_lawWith_seq.1 hu
  rw [same, opening, note, lawWith_call, tables_write, PMF.mem_support_pure_iff] at hw'
  rw [mem_lawWith_pure.1 hu, hw']
  have name : s.hist.1 = (k.seats i).hist.1 := by rw [← hs]; rfl
  have vow : s.vow = (k.seats i).vow := by rw [← hs]; rfl
  have left : x₂.2.1.1 = G := q.left
  have off {d j z} (l : j ≠ i) : G (d, j, z) = x.2.1.1 (d, j, z) := old _ fun c => l (congrArg (·.2.1) c)
  have m := mv t (k' := { sent k i { s with round := 31, opening := t } V₂ with commits := w.1, dealt := k.dealt || decide ((31 : ℕ) = 24) })
    x₂.1 q.gains.answers.2 rfl rfl rfl rfl rfl
  have h₁ : Half T N i F e P a b k B g (Tested k i) (x.1, (G, vw), x.2.2) y := ⟨c.answers, c.order, c.tags, c.cells⟩
  have h₂ : Half T N i F e P a b k B g (fun c => Tested k i c ∨ Tagging V₂ i (.opening t) s.hist c) x₂ y₂ :=
    me ▸ h₁.gain q.gains fun _ => tagging_free
  have g₃ {u} : Gains (fun _ => False) x₂ x₂ y₂ (y₂.1, update y₂.2 (.inl (Λ.sid s.hist.1, i, t)) u) :=
    ⟨⟨h₂.answers, fun _ _ => id⟩, fun _ => .inl ⟨rfl, put_ne (f := y₂.2) Sum.inr_ne_inl⟩, rfl, rfl⟩
  refine ⟨rfl, tie_sent m c.fell c.mem ⟨h₂.answers, h₂.order, h₂.tags, h₂.cells.gain g₃ fun _ => False.elim⟩ c.prints heard names
    ⟨⟨_, m.said_new⟩, by rw [m.turned.self]⟩ (by omega) (Bool.or_false _) rfl (by rw [c.vault]; rfl) (fun z => ?_) ?_
    ⟨fun d j r r' u u' l a a' => ?_, fun _ j z u l a a' => ?_, fun q => ?_, fun q => ?_, ?_⟩⟩
  · rw [left]
    by_cases u : z = (Λ.sid s.hist.1, i, t)
    · subst u
      refine (put_self y₂.2 ..).trans (Eq.symm ?_)
      rw [name, new, vow, c.vault]
    · exact (put_ne (f := y₂.2) fun c => u (Sum.inl.inj c)).trans ((q.right z).trans ((c.hashes z).trans (old z (name ▸ u)).symm))
  · rw [left]
    refine le_trans (Set.encard_le_encard (t := insert (Λ.sid (k.seats i).hist.1, i, t) {z | x.2.1.1 z ≠ none}) fun z u => ?_)
      ((Set.encard_insert_le ..).trans ((add_le_add_left c.size _).trans (by exact_mod_cast (by omega))))
    by_cases u' : z = (Λ.sid (k.seats i).hist.1, i, t)
    exacts [.inl u', .inr fun c => u ((old z u').trans c)]
  · rw [left, off l] at a a'; exact c.prints.apart d j r r' u u' l a a'
  · rw [m.turned.self] at a a' ⊢
    rw [left, off l.2] at a
    exact found j z u l a a'
  · have := q.2; rw [m.turned.self] at this; exact absurd this (by dsimp only; omega)
  · rw [m.turned.self] at q; exact absurd q (by dsimp only; omega)
  · rw [unstored c (m.unsaid h₂.order (by omega))]; nofun
end Graupel.Adaptive.Keygen.Wire.Guard
