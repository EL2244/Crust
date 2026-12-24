import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Calls
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Vow
/-! # Part (b) on real messages, the points and the commitment of h: the commitment and its opening -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open Graupel.Keygen.Whole.Order (Takes)
open MoulinUnaided (shareBits)
open Wire.Guard (Padding Tagging after_vows leaves_keep inside_share)
open Wire.Guard.Vowing (finish_speak speak_vow speak_reveal Vowed vowed_tag)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k k' : Wire.Desk Λ} {B : Option (Finset Party)} {i : Party} {C : Finset Party} {n : ℕ} {x x' : Ground Λ U} {z z' : Tables Λ U}
  {V V' : Vault Λ} {A X : Secret Λ → Prop}
namespace Vowing

/-! ## The parts of the relation that do not read G -/
variable (h P e k B) in
structure Half (X : Secret Λ → Prop) (x : Ground Λ U) (z : Tables Λ U) : Prop where
  below : z.2 = x.1
  fell : k.fallen = U.fallen x.1.2
  order : Wire.Guard.Orderly N h k B (fixed P x.1)
  tags : TagsBut k X x.2.2.1
  cells : Cells T N h e k x.2.2.1 x.2.2.2 z.1
theorem half (c : Midway h P e k B i X n x V z) : Half h P e k B X x z := ⟨c.below, c.fell, c.order, c.tags, c.cells⟩
theorem Half.gain (c : Half h P e k B X x z) (q : Gains P A x x' z z') (s : ∀ c, A c → ¬ Apart h k c) :
    Half h P e k B (fun c => X c ∨ A c) x' z' :=
  ⟨q.below.1, c.fell.trans q.below.2.2.symm, c.order.gain q.below.2.1, tags_gain (c.tags.more fun _ => .inl) q fun _ _ _ _ _ => .inr,
    c.cells.gain q s⟩
/-- The relation after a message with tags on the value u, in a round after the dealing and before the store. -/
theorem core_sent {s p v G u} (m : Moved (fixed P x.1) k k' i s p v) (hi : i ∈ honest N k.fallen)
    (c : Half h P e k B (fun c => Wire.Guard.Tested k i c ∨ Tagging V i u s.hist c) x z) {G' w} (old : Prints N h k B G' w)
    (heard : Heard N k i p V' G) (names : V.store.1.names = k.vault.store.1.names) (made : Made k' i s.hist u)
    (r : 24 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 30) (dealt : k'.dealt = k.dealt) (handle : k'.handle = k.handle)
    (given : k'.vault.given = k.vault.given) (hashes : ∀ c, z.1 (.inl c) = x.2.1.1 c) (size : {c | x.2.1.1 c ≠ none}.encard ≤ n)
    (prints : Prints N h k' B x.2.1.1 x.2.1.2) : Core h P e k' B n x z := by
  have t := m.turned; have rd := m.next.round
  refine ⟨c.below, t.fallen.trans c.fell, hashes, size,
    m.order c.order old hi heard ?_ (handle ▸ c.order.base) (if_neg (by omega)).symm, m.tags c.order c.tags fun n j j' z' d q => ?_, prints,
    c.cells.turned t dealt given fun _ _ => m.next.dealt.trans (if_neg (by omega))⟩
  · rw [dealt, m.said_old (.inr (by omega))]; exact c.order.dealt
  · refine q.imp id fun q => ?_
    obtain ⟨rfl, q', rfl, rfl⟩ := q.name
    exact ⟨q'.trans (by rw [names]; rfl), made⟩
theorem exacted_late {f} {s : Seat Λ} {m} (l : s.round ≠ 23) (l' : s.round ≠ 24) : exacted T f s m = (s, m) := by
  unfold exacted; split_ifs <;> rfl
theorem left_end {a m s} (sound : k.Sound N h i a s V) (l : s.round ≠ 23) (l' : s.round ≠ 24) :
    (endL P d b e y B (bare k) i a (some m, none, s) V.store : Pieces Λ T N F _) = pure (some m, B, sent (bare k) i s ⟨V.store, 0, 0, 0⟩) := by
  rw [endL, if_neg fun c => c.2 (sound_echoed sound)]
  dsimp only
  rw [exacted_late l l']
/-- A late message with no store, after which the layer does no more. -/
theorem ends_late {a m s} (sound : k.Sound N h i a s V) (l : s.round ≠ 23) (l' : s.round ≠ 24) (plain : i ≠ h ∨ (k.seats i).round ≠ 30)
    (c : Core h P e (sent k i s V) B n x z) : Ends h U P d b o e y S k B i a n ((some m, none, s), V.store, x) ((some m, none, s), V, z) := by
  have : endR h P d b o e y k i a (some m, none, s) V = (pure (some m, sent k i s V) : Lower Λ T N F _) := by
    rw [endR, if_neg fun c => c.2 sound]
    dsimp only
    rw [exacted_late l l']
    by_cases q : i ≠ h
    · exact if_pos q
    simp only [if_neg q, if_neg (plain.resolve_left q), if_neg l, pure_bind, l', decide_false, Bool.or_false]
    rfl
  rw [Ends, this, left_end sound l l']
  exact .pure ⟨rfl, ⟨rfl, c⟩, rfl⟩
/-- No party has stored while an honest party has not sent its last message. -/
theorem unstored (c : Midway h P e k B i X n x V z) (m : k.said i 31 = none) : B = none :=
  Option.eq_none_iff_forall_ne_some.2 fun B' q => by
    obtain ⟨d, w, -, s, -⟩ := c.prints.stored B' q
    exact nomatch m.symm.trans (s i (mem_honest.2 ⟨(mem_honest.1 c.mem).1, fun l => (mem_honest.1 c.mem).2 (c.order.within B' q l)⟩))

/-! ## The commitment -/
theorem vowed_free {c : Secret Λ} (m : Vowed h c) : ¬ Apart h k c := by
  rcases m with m | ⟨_, _, _, _, rfl, m⟩
  exacts [padding_free m, m]
theorem vow_other (keep : Retains U) (c : Midway h P e k B i X n x V z) (ne : i ≠ h) (s u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = { V with store := r.2.1 } ∧ r.2.1.1.names = V.store.1.names ∧ r.2.1.2 = V.store.2 ∧
        Midway h P e k B i X (n + 1) r.2.2 V r'.2.2 ∧ ∀ c u, fixed P x.1 c = some u → fixed P r.2.2.1 c = some u) 1 ((n + 1 : ℕ) / 2 ^ 512)
      (lawWith (storeL h U P o e S C) (prim (.vow i s u)) (V.store, x)) (lawWith (storeR h U P e S C) (prim (.vow i s u)) (V, z)) := by
  refine call_on (c := .inr (.vow i s u)) ?_
  rw [show (laying h P o e C (.inr (.vow i s u)) V.store : Pieces Λ T N F _) = real P C (.vow i s u) V.store from if_pos ne, guarded, if_pos ne,
    real_eq, Vault.real, Wire.Guard.running_prim, Functor.map_map, Ring.answer]
  have more {x z} (c : Midway (U := U) h P e k B i X n x V z) : Midway h P e k B i X (n + 1) x V z :=
    { c with size := c.size.trans (by exact_mod_cast n.le_succ) }
  refine map_on ?_
  rcases V.store.1.vowed i with _ | w
  swap
  · exact (Coupled.pure ⟨rfl, rfl, rfl, rfl, more c, fun _ _ => id⟩).mono (fun _ _ => id) le_rfl zero_le
  have free {x z} (c : Midway (U := U) h P e k B i X n x V z) (w) (m : Vowed h w) := c.cells.same w (vowed_free m)
  simp only [via_bind]
  refine (seq_on (within_same (P := P) (A := Vowed h) keep (inside_within (inside_share _ _ _ _ fun _ _ _ => .inl trivial)) c.below (free c))
    fun r r' ⟨e₁, q₁⟩ => ?_).mono (fun _ _ => id) le_rfl (zero_add _).le
  have c₁ := c.quiet q₁ (fun _ => vowed_free) fun _ _ _ _ _ => vowed_tag
  rw [← e₁]
  refine (seq_on (within_same (P := P) (A := Vowed h) keep (inside_within (p := Ring.coins _) (by exact ⟨.inr ⟨_, _, _, _, rfl, ne⟩, fun _ => trivial⟩))
    c₁.below (free c₁)) fun r₂ r₂' ⟨e₂, q₂⟩ => ?_).mono (fun _ _ => id) le_rfl (zero_add _).le
  have c₂ := c₁.quiet q₂ (fun _ => vowed_free) fun _ _ _ _ _ => vowed_tag
  rw [← e₂]
  refine (bind_on (hash_same (P := P) (A := fun _ => False) _ c₂.below c₂.hashes c₂.prints c₂.size) (ε' := 0)
    fun r₃ r₃' ⟨e₃, q₃, a₁, _, _, a₂, a₃⟩ => Coupled.pure ?_).mono (fun _ _ => id) le_rfl (add_zero _).le
  exact ⟨by rw [e₃], by rw [e₃], rfl, rfl, ⟨c₂.fell.trans q₃.below.2.2.symm, c.mem, c.vault, q₃.below.1, a₁, a₂, c₂.order.gain q₃.below.2.1,
    tags_gain c₂.tags q₃ fun _ _ _ _ _ => False.elim, a₃, c₂.cells.gain q₃ fun _ => False.elim⟩,
    fun w u m => q₃.below.2.1 w u (q₂.gains.below.2.1 w u (q₁.gains.below.2.1 w u m))⟩
theorem vow_own (keep : Retains U) (q : z.2 = x.1) (a : ∀ c, Padding c → x.2.2.1 c = z.1 (.inr c)) (new : x.2.1.2 h = none) (s) (u : Moulin.F) :
    Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ ∃ t x₁ w, r'.2.1 = { V with pad := t } ∧ Quiet P Padding x x₁ z r'.2.2 ∧
        r.2.2 = (x₁.1, (x₁.2.1.1, w), x₁.2.2) ∧ w h = some (Λ.sid s.1, r.1, some (shareBits (u + t)), none))
      (lawWith (storeL h U P o e S C) (prim (.vow h s (0, 0, 0, u))) (V.store, x))
      (lawWith (storeR h U P e S C) (prim (.vow h s (0, 0, 0, u))) (V, z)) := by
  refine call_on (c := .inr (.vow h s _)) ?_
  have l : (laying h P o e C (.inr (.vow h s (0, 0, 0, u))) V.store : Pieces Λ T N F _) = real P C (.pad h 31 s 0) V.store >>= fun r =>
      (·, r.2) <$> vowing (.vow (Λ.sid s.1) h (some (shareBits (((0, 0, 0, u) : Padded) + r.1).2.2.2))) := by
    refine (if_neg (not_not.2 rfl)).trans (congrArg (· >>= _) ?_)
    show real P C (.pad h 31 s (ite _ _ _)) _ = _
    rw [if_neg fun c => by omega]
  rw [l, guarded, if_neg (not_not.2 rfl)]
  refine (seq_on (ε' := 0) (real_same keep (A := Padding) (c := .pad h 31 s 0) (.map (inside_share _ _ _ _ fun _ _ _ => trivial)) q a)
    fun r r' ⟨e₁, e₂, g, w⟩ => ?_).mono (fun _ _ => id) le_rfl (zero_add _).le
  have w : r.1.2 = V.store := Prod.ext (w _ (leaves_keep _)).1 (w _ (leaves_keep _)).2
  rw [lawWith_map, show vowing _ = call (R := Piece.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (.inr (.inl (.vow ..))) from rfl, lawWith_call,
    pieces_vow, lawWith_sample_seq]
  simp only [Keygen.Links.Vows.host, g.gains.vowed, new, PMF.map_comp]
  exact Exact.same fun t _ => Coupled.pure ⟨rfl, w, _, r.2, _, by rw [e₂, w], g, rfl, by rw [← e₁]; exact put_self ..⟩

/-! ## The opening -/
theorem reveal_own {s t u} (old : x.2.1.2 h = some (s, t, some u, none)) :
    Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2 = (V, z) ∧ ∃ G w, r.2.2 = (x.1, (G, w), x.2.2) ∧
        G (s, h, r.1) = some (t.1, t.2 - u) ∧ ∀ c, c ≠ (s, h, r.1) → G c = x.2.1.1 c)
      (lawWith (storeL h U P o e S C) (prim (.reveal h)) (V.store, x)) (lawWith (storeR h U P e S C) (prim (.reveal h)) (V, z)) := by
  refine call_on (c := .inr (.reveal h)) ?_
  rw [show (laying h P o e C (.inr (.reveal h)) V.store : Pieces Λ T N F _) = (·, V.store) <$> vowing (.reveal h 0) from if_neg (not_not.2 rfl),
    guarded, if_pos rfl, lawWith_map, lawWith_map,
    show vowing _ = call (R := Piece.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (.inr (.inl (.reveal ..))) from rfl, lawWith_call, pieces_vow,
    lawWith_sample]
  simp only [Keygen.Links.Vows.host, old, PMF.map_comp]
  exact Exact.same_map fun r _ => ⟨rfl, rfl, rfl, _, _, rfl, put_self .., fun _ => put_ne⟩
/-- The search leaves the tables alone, and it reads the value of each entry that the table of G holds. -/
theorem mem_searched {s : Seat Λ} {G : Hashes} (same : ∀ c, z.1 (.inl c) = G c)
    (apart : ∀ d j r r' u u', j ≠ h → G (d, j, r) = some u → G (d, j, r') = some u' → u.1 = u'.1 → r = r') :
    ∀ r ∈ (lawWith (sheets U) (Wire.searched N h s : Lower Λ T N F _) z).support, r.2 = z ∧ ∀ j w u, Peer N h j →
      G (Λ.sid s.hist.1, j, w) = some u → u.1 = (s.vows j).1 → (partialInv shareBits ((s.vows j).2 - u.2)).getD 0 = r.1 j := by
  intro r m
  rw [Wire.searched, Keygen.Links.among] at m
  have := Keygen.Links.each_post (h := sheets U) (Le := fun t t' => t' = t) (fun _ => rfl) (fun a b => b.trans a) (Pre := fun _ t => t = z)
    (Post := fun j w _ => ∀ v u, Peer N h j → G (Λ.sid s.hist.1, j, v) = some u → u.1 = (s.vows j).1 →
      (partialInv shareBits ((s.vows j).2 - u.2)).getD 0 = w) (fun _ _ _ _ _ => id) (fun j t q r hr => ?_) (fun _ => rfl) r m
  · exact ⟨this.1, this.2⟩
  clear m
  subst q
  split_ifs at hr with l
  swap
  · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, fun _ _ q => absurd q l, fun _ _ => id⟩
  obtain ⟨w, m, rfl⟩ := mem_lawWith_map.1 hr
  rw [note, lawWith_call] at m
  simp only [sheets, under, noting, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at m
  subst m
  refine ⟨rfl, fun v u _ q q' => ?_, fun _ _ => id⟩
  have ex : ∃ w : Digest × Vow, t.1 (.inl (Λ.sid s.hist.1, j, w.1)) = some w.2 ∧ w.2.1 = (s.vows j).1 := ⟨(v, u), (same _).trans q, q'⟩
  have c := (same _).symm.trans ex.choose_spec.1
  have := apart _ j _ _ _ _ l.2 c q (ex.choose_spec.2.trans q'.symm)
  rw [this, q] at c
  dsimp only
  rw [dif_pos ex, ← Option.some.inj c]; rfl
end Vowing
open Vowing
theorem vows : Speaks (· = 29) := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k i r B n x V z p sealed tags g v c heard takes ok _
  rw [finish_speak ok (by omega), ← c.store]
  generalize hs : Seat.after { k.seats i with points := g } (Part.cut N p) sealed v = s
  have me : s.me = i := by rw [← hs]; exact c.order.me i
  have next (t : Vow) : Next (k.seats i) { s with round := 30, vow := t } (p.cut N) v := by
    subst hs; exact ⟨rfl, by rw [r], rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun q => absurd r q, fun _ => rfl⟩
  have sound (t V') : k.Sound N h i (.reply p sealed tags) t V' := ⟨fun q => by omega, fun q => by omega⟩
  have last {x₁ z₁ V₁ t} {m : _ → Message} (c₁ : Half h P e k B (Wire.Guard.Tested k i) x₁ z₁)
      (grow : ∀ w u, fixed P x.1 w = some u → fixed P x₁.1 w = some u)
      (names : V₁.store.1.names = k.vault.store.1.names) (out : V₁.store.2 = k.vault.store.2) (given : V₁.given = k.vault.given)
      (hashes : ∀ w, z₁.1 (.inl w) = x₁.2.1.1 w) (size : {w | x₁.2.1.1 w ≠ none}.encard ≤ (n + 128 : ℕ))
      (prints : Moved (fixed P x₁.1) k (sent k i { s with round := 30, vow := t } V₁) i { s with round := 30, vow := t } (p.cut N) v →
        Prints N h (sent k i { s with round := 30, vow := t } V₁) B x₁.2.1.1 x₁.2.1.2) :
      Exact (fun r r' => Ends h U P d b o e y (standing (y h).2 st) k B i (.reply p sealed tags) (n + 128)
          ((some (m r.1), none, { s with round := 30, vow := t }), r.2) ((some (m r'.1), none, { s with round := 30, vow := t }), r'.2))
        (lawWith (storeL h U P o e (standing (y h).2 st) k.fallen) (Seat.tagsTo N { s with round := 30 } (.vow t)) (V₁.store, x₁))
        (lawWith (storeR h U P e (standing (y h).2 st) k.fallen) (Seat.tagsTo N { s with round := 30 } (.vow t)) (V₁, z₁)) := by
    refine (tags_on keep _ _ c₁.below fun _ q => c₁.cells.same _ (tagging_free q)).imp ?_
    rintro ⟨t₁, w, x₂⟩ - ⟨t₂, V₂, z₂⟩ - ⟨e₁, e₂, e₃, q⟩
    dsimp only at e₁ e₂ e₃ q ⊢
    subst e₁ e₂ e₃
    have mv (a : Answers) (l : ∀ w u, fixed P x.1 w = some u → a w = some u) : Moved a k (sent k i { s with round := 30, vow := t } V₂) i
        { s with round := 30, vow := t } (p.cut N) v := ⟨⟨rfl, rfl, rfl, names, out, by rw [(next t).hist]⟩, next t, rfl, One.takes_mono l takes⟩
    have m₂ := mv (fixed P x₂.1) fun w u m => q.gains.below.2.1 w u (grow w u m)
    exact ends_late (sound ..) (show (30 : ℕ) ≠ 23 by omega) (show (30 : ℕ) ≠ 24 by omega) (.inr (by omega))
      (core_sent m₂ c.mem (V := V₂) (u := .vow t) (me ▸ c₁.gain q.gains fun _ => tagging_free) c.prints heard names
      ⟨⟨_, m₂.said_new⟩, by rw [m₂.turned.self]⟩ (by omega) rfl rfl given (fun w => (q.right w).trans ((hashes w).trans (by rw [q.left])))
      (q.left ▸ size) (q.left ▸ q.gains.vowed ▸ prints (mv _ grow)))
  refine map_on ?_
  rw [show (k.seats i).round + 1 = 30 by omega, speak_vow me]
  by_cases ne : i = h
  swap
  · refine (seq_on (ε' := 0) (vow_other keep c ne _ _) ?_).mono (fun _ _ => id) le_rfl
      ((add_zero _).trans_le (ENNReal.div_le_div_right (by exact_mod_cast (by omega)) _))
    rintro ⟨t, w, x₁⟩ ⟨t', V₁, z₁⟩ ⟨e₁, e₂, names, out, c₁, grow⟩
    dsimp only at e₁ e₂ names out c₁ grow ⊢
    subst e₁
    obtain rfl : w = V₁.store := by rw [e₂]
    refine map_on (last (half c₁) grow (names.trans (by rw [c.store])) (out.trans (by rw [c.store]))
      (by rw [e₂, c.vault]) c₁.hashes (c₁.size.trans (by exact_mod_cast (by omega))) fun m => ?_)
    exact m.prints c₁.order c₁.prints (.inl ne) (by rw [e₂, c.vault]; rfl) rfl rfl
  subst ne
  refine (seq_on (ε' := 0) (vow_own keep c.below (fun _ q => c.cells.same _ (padding_free q)) (c.prints.unvowed ⟨by omega, by omega⟩) _ _) ?_).mono
    (fun _ _ => id) le_rfl ((add_zero _).trans_le zero_le)
  rintro ⟨t, w, x₁⟩ ⟨t', V₁, z₁⟩ ⟨e₁, e₂, u, x₀, vw, e₃, q, e₄, e₅⟩
  dsimp only at e₁ e₂ e₃ q e₄ e₅ ⊢
  subst e₁ e₄
  obtain rfl : w = V₁.store := by rw [e₂, e₃]
  have c₁ := c.quiet q (fun _ => padding_free) fun _ _ _ _ _ => False.elim
  refine map_on (last ⟨c₁.below, c₁.fell, c₁.order, c₁.tags, c₁.cells⟩ q.gains.below.2.1
    (by rw [e₂, c.store]) (by rw [e₂, c.store]) (by rw [e₃, c.vault]) c₁.hashes (c₁.size.trans (by exact_mod_cast (by omega))) fun m => ?_)
  have none := unstored c (m.unsaid c₁.order (by omega))
  refine ⟨c₁.prints.apart, fun q => ?_, fun q => ?_, fun _ => ?_, by rw [none]; nofun⟩
  · rw [m.said_old (ι := 31) (.inr (show (31 : ℕ) ≠ 30 by omega)), m.unsaid c₁.order (by omega)] at q; cases q
  · have := q.2; rw [m.turned.self] at this; exact absurd this (by dsimp only; omega)
  · rw [m.turned.self, e₃]; exact e₅
theorem reveals : Speaks (· = 30) := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k i r B n x V z p sealed tags g v c heard takes ok _
  rw [finish_speak ok (by omega), ← c.store]
  generalize hs : Seat.after { k.seats i with points := g } (Part.cut N p) sealed v = s
  have me : s.me = i := by rw [← hs]; exact c.order.me i
  have next (t) : Next (k.seats i) { s with round := 31, opening := t } (p.cut N) v := by
    subst hs; exact ⟨rfl, by rw [r], rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun _ => rfl, fun q => absurd r q⟩
  have names : V.store.1.names = k.vault.store.1.names := by rw [c.store]
  have sound (t) : k.Sound N h i (.reply p sealed tags) t V := heard.sound names fun q => by omega
  have mv (t) {k' : Wire.Desk Λ} (a : Answers) (l : ∀ w u, fixed P x.1 w = some u → a w = some u)
      (k₁ : k'.seats = update k.seats i { s with round := 31, opening := t }) (k₂ : k'.fallen = k.fallen) (k₃ : k'.named = k.named) (k₄ : k'.vault = V)
      (k₅ : k'.said = update k.said i (update (k.said i) 31 (s.hist, s.view))) : Moved a k k' i { s with round := 31, opening := t } (p.cut N) v :=
    ⟨⟨k₁, k₂, k₃, by rw [k₄, c.store], by rw [k₄, c.store], by rw [(next t).hist]⟩, next t, k₅, One.takes_mono l takes⟩
  refine (map_on ?_).mono (fun _ _ => id) le_rfl zero_le
  rw [show (k.seats i).round + 1 = 31 by omega, speak_reveal me, ← add_zero 0]
  by_cases ne : i = h
  swap
  · refine seq_on (plain_on keep (A := fun _ => False) (c := .reveal i) (if_pos ne) (by rw [guarded, if_neg ne]) trivial rfl rfl
      c.below fun _ => False.elim) ?_
    rintro ⟨t, w, x₁⟩ ⟨t', V₁, z₁⟩ ⟨e₁, e₂, e₃, q₁⟩
    dsimp only at e₁ e₂ e₃ q₁ ⊢
    subst e₁ e₂ e₃
    have c₁ := c.quiet q₁ (fun _ => False.elim) fun _ _ _ _ _ => False.elim
    refine map_on ((tags_on keep _ _ c₁.below fun _ q => c₁.cells.same _ (tagging_free q)).imp ?_)
    rintro ⟨t₁, w, x₂⟩ - ⟨t₂, V₂, z₂⟩ - ⟨e₁, e₂, e₃, q⟩
    dsimp only at e₁ e₂ e₃ q ⊢
    subst e₁ e₂ e₃
    have m := mv t (k' := sent k i { s with round := 31, opening := t } V₂) (fixed P x₂.1)
      (fun w u m => q.gains.below.2.1 w u (q₁.gains.below.2.1 w u m)) rfl rfl rfl rfl rfl
    have h₂ : Half h P e k B (fun c => Wire.Guard.Tested k i c ∨ Tagging V₂ i (.opening t) s.hist c) x₂ z₂ :=
      me ▸ (half c₁).gain q.gains fun _ => tagging_free
    exact ends_late (sound _) (show (31 : ℕ) ≠ 23 by omega) (show (31 : ℕ) ≠ 24 by omega) (.inl ne)
      (core_sent m c.mem h₂ c.prints heard names ⟨⟨_, m.said_new⟩, by rw [m.turned.self]⟩ (by omega) rfl rfl (by rw [c.vault]; rfl)
      (fun w => (q.right w).trans ((c₁.hashes w).trans (by rw [q.left]))) (q.left ▸ c₁.size.trans (by exact_mod_cast (by omega)))
      (q.left ▸ q.gains.vowed ▸ m.prints h₂.order c₁.prints (.inl ne) (by rw [c.vault]; rfl) rfl rfl))
  subst ne
  refine seq_on (reveal_own (c.prints.vowed r)) ?_
  rintro ⟨t, w, x₁⟩ ⟨t', u⟩ ⟨e₁, e₂, e₃, G, vw, e₄, new, old⟩
  dsimp only at e₁ e₂ e₃ e₄ new old ⊢
  subst e₁ e₂ e₃ e₄
  refine map_on ((tags_on keep (x := (x.1, (G, vw), x.2.2)) _ _ c.below fun _ q => c.cells.same _ (tagging_free q)).imp ?_)
  rintro ⟨t₁, w, x₂⟩ - ⟨t₂, V₂, z₂⟩ - ⟨e₁, e₂, e₃, q⟩
  dsimp only at e₁ e₂ e₃ q ⊢
  subst e₁ e₂ e₃
  rw [Ends]
  dsimp only
  rw [left_end (sound _) (show (31 : ℕ) ≠ 23 by omega) (show (31 : ℕ) ≠ 24 by omega)]
  refine Exact.of_support fun a ha u hu => ?_
  rw [mem_lawWith_pure.1 ha]
  rw [endR, if_neg fun c => c.2 (sound _)] at hu
  dsimp only at hu
  rw [exacted_late (show (31 : ℕ) ≠ 23 by omega) (show (31 : ℕ) ≠ 24 by omega)] at hu
  simp only [ne_eq, not_true_eq_false, if_false, if_pos r, Nat.reduceEqDiff] at hu
  obtain ⟨w, hw, hu⟩ := mem_lawWith_seq.1 hu
  obtain ⟨same, found⟩ := mem_searched (fun w => (q.right w).trans (c.hashes w)) c.prints.apart w hw
  obtain ⟨w', hw', hu⟩ := mem_lawWith_seq.1 hu
  rw [same, Wire.opening, note, lawWith_call, sheets_write, PMF.mem_support_pure_iff] at hw'
  rw [mem_lawWith_pure.1 hu, hw']
  have name : s.hist.1 = (k.seats i).hist.1 := by rw [← hs]; rfl
  have vow : s.vow = (k.seats i).vow := by rw [← hs]; rfl
  have left : x₂.2.1.1 = G := q.left
  have off {d j w} (l : j ≠ i) : G (d, j, w) = x.2.1.1 (d, j, w) := old _ fun c => l (congrArg (·.2.1) c)
  have m := mv t (k' := { sent k i { s with round := 31, opening := t } V₂ with commits := w.1, dealt := k.dealt || decide False })
    (fixed P x₂.1) q.gains.below.2.1 rfl rfl rfl rfl rfl
  have h₁ : Half i P e k B (Wire.Guard.Tested k i) (x.1, (G, vw), x.2.2) z := ⟨c.below, c.fell, c.order, c.tags, c.cells⟩
  have h₂ : Half i P e k B (fun c => Wire.Guard.Tested k i c ∨ Tagging V₂ i (.opening t) s.hist c) x₂ z₂ :=
    me ▸ h₁.gain q.gains fun _ => tagging_free
  have g₃ {u} : Gains P (fun _ => False) x₂ x₂ z₂ (update z₂.1 (.inl (Λ.sid s.hist.1, i, t)) u, z₂.2) :=
    ⟨⟨h₂.below, fun _ _ => id, rfl⟩, fun _ => .inl ⟨rfl, put_ne (f := z₂.1) Sum.inr_ne_inl⟩, rfl, rfl⟩
  refine ⟨rfl, ⟨rfl, core_sent m c.mem ⟨h₂.below, h₂.fell, h₂.order, h₂.tags, h₂.cells.gain g₃ fun _ => False.elim⟩ c.prints heard names
    ⟨⟨_, m.said_new⟩, by rw [m.turned.self]⟩ (by omega) (Bool.or_false _) rfl (by rw [c.vault]; rfl) (fun w => ?_) ?_
    ⟨fun d j r r' u u' l a a' => ?_, fun _ j w u l a a' => ?_, fun q => ?_, fun q => ?_, ?_⟩⟩, rfl⟩
  · rw [left]
    by_cases u : w = (Λ.sid s.hist.1, i, t)
    · subst u
      refine (put_self z₂.1 ..).trans (Eq.symm ?_)
      rw [name, new, vow, c.vault]
    · exact (put_ne (f := z₂.1) fun c => u (Sum.inl.inj c)).trans ((q.right w).trans ((c.hashes w).trans (old w (name ▸ u)).symm))
  · rw [left]
    refine le_trans (Set.encard_le_encard (t := insert (Λ.sid (k.seats i).hist.1, i, t) {w | x.2.1.1 w ≠ none}) fun w u => ?_)
      ((Set.encard_insert_le ..).trans ((add_le_add_left c.size _).trans (by exact_mod_cast (by omega))))
    by_cases u' : w = (Λ.sid (k.seats i).hist.1, i, t)
    exacts [.inl u', .inr fun c => u ((old w u').trans c)]
  · rw [left, off l] at a a'; exact c.prints.apart d j r r' u u' l a a'
  · rw [m.turned.self] at a a' ⊢
    rw [left, off l.2] at a
    exact found j w u l a a'
  · have := q.2; rw [m.turned.self] at this; exact absurd this (by dsimp only; omega)
  · rw [m.turned.self] at q; exact absurd q (by dsimp only; omega)
  · rw [unstored c (m.unsaid h₂.order (by omega))]; nofun
end Graupel.Adaptive.Keygen.RoundsBack.Guard
