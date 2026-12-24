import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Calls
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Begin
/-! # Part (b) on real messages, the points and the commitment of h: the order to begin, and the rounds with pads and tags alone -/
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
open Wire.Guard (Padding Tagging linked after_vows speak_pad speak_weights step_begin leaves_keep inside_share)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {i : Party} {n : ℕ} {x x' : Ground Λ U} {z z' : Tables Λ U} {V : Vault Λ}

theorem padded : Speaks fun ι => 24 ≤ ι ∧ ι ≤ 28 := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k i r B n x V z p sealed tags g v c heard takes pass _
  have sound (s) : k.Sound N h i (.reply p sealed tags) s V := heard.sound (by rw [c.store]) fun u => by omega
  have me := c.order.me i
  let s : Seat Λ := { Seat.after { k.seats i with points := g } (p.cut N) sealed v with round := (k.seats i).round + 1 }
  have next : Next (k.seats i) s (p.cut N) v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun _ => rfl, fun _ => rfl⟩
  have pad (u) := pad_on (h := h) (P := P) (o := o) (e := e) (S := standing (y h).2 st) (C := k.fallen) (V := V) keep rfl
    (i := s.me) (ι := (k.seats i).round + 1) (fun m => by omega) s.hist u c.below fun w m => c.cells.same w (padding_free m)
  have fin {X x' z'} (c' : Midway h P e k B i X n x' V z') (grow : ∀ w u, fixed P x.1 w = some u → fixed P x'.1 w = some u)
      (new : ∀ f n j j' u s', X (.inl ((n, min j j', max j j'), j', j, .tag u s')) → j = i ∧ s' = (k.seats i).hist ∨
        n = Wire.Guard.names k j' j ∧ Made (sent k i { s with draw := f } V) j' s' u) (m) :
      Ends h U P d b o e y (standing (y h).2 st) k B i (.reply p sealed tags) (n + 128) ((some m, none, s), V.store, x') ((some m, none, s), V, z') :=
    ends_sent (sound s) (.inr ⟨by omega, by show _ + 1 ≠ 24; omega, by show _ + 1 ≠ 23; omega⟩) fun f =>
      (c'.sent heard (Next.draw next f) (One.takes_mono grow takes) ⟨by omega, .inr (by omega)⟩ (new f)).more (Nat.le_add_right ..)
  have one {r : _ × Store Λ × Ground Λ U} {r' : _ × Vault Λ × Tables Λ U} (q : Still (α := Padded) P Padding V x z r r') (m) :
      Ends h U P d b o e y (standing (y h).2 st) k B i (.reply p sealed tags) (n + 128) ((some m, none, s), r.2) ((some m, none, s), r'.2) := by
    obtain ⟨_, w, x'⟩ := r; obtain ⟨_, V', z'⟩ := r'; obtain ⟨-, rfl, rfl, q⟩ := q
    exact fin (c.quiet q (fun _ => padding_free) fun _ _ _ _ _ => False.elim) q.gains.below.2.1 (fun _ _ _ _ _ _ u => .inl u) m
  rw [Keygen.Links.Counts.finish, if_neg (not_not.2 pass), if_neg (by omega), ← c.store]
  refine Coupled.mono (k := 1) (ε := 0) (map_on ?_) (fun _ _ => id) le_rfl zero_le
  by_cases ι : (k.seats i).round = 27
  swap
  · obtain ⟨f, u, eq⟩ := speak_pad (T := T) (N := N) (Seat.after { k.seats i with points := g } (p.cut N) sealed v)
      (ι := (k.seats i).round + 1) (by omega)
    rw [eq]
    exact map_on ((pad u).imp fun _ _ _ _ q => q.1 ▸ one q _)
  obtain ⟨f, u, eq⟩ := speak_weights (T := T) (N := N) (Seat.after { k.seats i with points := g } (p.cut N) sealed v)
  have up : 28 = (k.seats i).round + 1 := by omega
  rw [up] at eq
  rw [eq, ← add_zero 0]
  refine seq_on (pad u) fun _ _ still => ?_
  obtain ⟨u, x', z', rfl, rfl, q⟩ := Still.split still
  have c' := c.quiet q (fun _ => padding_free) fun _ _ _ _ _ => False.elim
  refine map_on ((tags_on keep s .weights c'.below fun w m => c'.cells.same w (tagging_free m)).imp fun _ _ _ _ still => ?_)
  obtain ⟨t, x'', z'', rfl, rfl, q'⟩ := Still.split still
  refine fin (X := fun w => Wire.Guard.Tested k i w ∨ Tagging V s.me .weights s.hist w) (Midway.quiet { c' with tags := c'.tags.more fun _ => .inl } q'
    (fun _ => tagging_free) fun _ _ _ _ _ => .inr) (fun w u m => q'.gains.below.2.1 w u (q.gains.below.2.1 w u m)) ?_ _
  rintro f n j j' w s' (u | u)
  · exact .inl u
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u.name
  exact .inr ⟨by rw [c.store]; rfl, s.view, by rw [up, show s.me = i from me]; exact (congrFun (update_self ..) _).trans (update_self ..)⟩

/-- The relation once party i has its keys and its history. -/
theorem begun {names keys name} {past : List Λ.Past} {f} (c : Midway h P e k B i (fun _ => False) n x k.vault z) (r : (k.seats i).round = 22) :
    Core h P e (sent k i { k.seats i with hist := (name, past.map .inl), draw := f, round := 23 } (linked k i names keys)) B n x z := by
  set s : Seat Λ := { k.seats i with hist := (name, past.map .inl), draw := f, round := 23 }
  set k' := sent k i s (linked k i names keys)
  have w := c.order; have p := c.prints; have q := c.cells
  have unsaid {j ι} (m : (k.said j ι).isSome) : j ≠ i := by
    rintro rfl
    obtain ⟨u, m⟩ := Option.isSome_iff_exists.1 m
    have := (w.sent j ι u.1 u.2 m).range; omega
  obtain rfl : B = none := Option.eq_none_iff_forall_ne_some.2 fun B' m => by
    obtain ⟨d, u, z, a, -⟩ := p.stored B' m
    refine unsaid (j := i) (ι := 31) ?_ rfl
    rw [a i (mem_honest.2 ⟨(mem_honest.1 c.mem).1, fun l => (mem_honest.1 c.mem).2 (w.within B' m l)⟩)]; rfl
  have self : k'.seats i = s := update_self ..
  have other {j} (n : j ≠ i) : k'.seats j = k.seats j := update_of_ne n ..
  have old {j ι} (n : j ≠ i ∨ ι ≠ 23) : k'.said j ι = k.said j ι := by
    by_cases m : j = i
    exacts [m ▸ (congrFun (update_self ..) ι).trans (update_of_ne (n.resolve_left (· m)) ..), congrFun (update_of_ne m ..) ι]
  have name {j} (n : j ≠ i) : Wire.Guard.names k' j = Wire.Guard.names k j := put_ne (f := k.vault.store.1.names) n
  have off {j m} (u : (k'.seats j).round = m) (l : m ≠ 23) : j ≠ i := by rintro rfl; rw [self] at u; exact l u.symm
  have up (m j) (u : Upto k' m j) : Upto k m j := by
    by_cases l : j = i
    exacts [by subst l; rw [Upto, self] at u; have : s.round = 23 := rfl; unfold Upto; omega, by rwa [Upto, other l] at u]
  have last (j) : (k'.seats j).round = 32 ↔ (k.seats j).round = 32 := by
    by_cases l : j = i
    exacts [by rw [l, self, r]; exact iff_of_false nofun nofun, by rw [other l]]
  have late {j ι} (m : 23 < ι) : k'.said j ι = k.said j ι := old (.inr (by omega))
  have cell (m : k.dealt) (j) : dealCell T N h k' j = dealCell T N h k j := by
    have l := unsaid (w.dealt.1 m)
    rw [dealCell, dealCell, name l, other l]
  refine ⟨c.below, c.fell, c.hashes, c.size, ⟨w.safe, fun j => ?_, fun j => ?_, fun j m => ?_, fun j => ?_, fun j ι d v m => ?_, fun j m => ?_,
    by rw [late (by omega)]; exact w.dealt, w.base, nofun, nofun, fun m j u => w.idle m j ((last j).1 u), fun j j' m u l => ?_⟩,
    fun n j j' z d u v m => ?_, ⟨p.apart, fun m => ?_, fun m => p.unvowed (up _ _ m), fun m => ?_, nofun⟩,
    q.same, q.blind, fun j m => ⟨(q.deals j m).1, fun z u => ((q.deals j m).2 z u).trans ?_⟩, fun m j l => ?_⟩
  · by_cases l : j = i
    exacts [by rw [l, self]; exact w.me i, other l ▸ w.me j]
  · by_cases l : j = i
    exacts [by rw [l, self]; exact .inr ⟨by show 21 ≤ 23; omega, by show 23 ≤ 32; omega⟩, other l ▸ w.range j]
  · have l : j ≠ i := by rintro rfl; have := m.2; rw [self] at this; exact absurd this (by show ¬ 23 ≤ 22; omega)
    exact other l ▸ w.blank j (up _ _ m)
  · show update k.vault.store.2 i _ j ⊆ k.fallen
    rw [update_apply]; split_ifs
    exacts [filter_subset .., w.out j]
  · by_cases l : j = i ∧ ι = 23
    · obtain ⟨rfl, rfl⟩ := l
      cases ((congrFun (update_self ..) 23).trans (update_self ..)).symm.trans m
      refine ⟨⟨le_rfl, by omega, .inr (by rw [self])⟩, by rw [self], ?_, nofun, nofun, nofun⟩
      rw [show s.view = .start from w.blank j ⟨by omega, by omega⟩]; exact .start past
    rw [old (not_and_or.1 l)] at m
    have l := unsaid (j := j) (ι := ι) (by rw [m]; rfl)
    have u := w.sent j ι d v m
    exact ⟨other l ▸ u.range, other l ▸ u.name, u.view, fun m => old (.inl l) ▸ u.back m, other l ▸ u.dealt, other l ▸ u.vows⟩
  · by_cases l : j = i
    · subst l; rw [self]; exact (congrFun (update_self ..) 23).trans (update_self ..)
    · rw [other l] at m ⊢; rw [old (.inl l)]; exact w.now j m
  · rw [late (by omega)] at m ⊢
    have := w.pact j j' m u l
    rw [name (unsaid m), name (unsaid this.1)]; exact this
  · rcases (c.tags n j j' z d u v m).resolve_left id with ⟨m₁, m₂⟩ | m₁
    · have l : j' ≠ i := by
        cases z
        exacts [let ⟨_, m⟩ := m₂; unsaid (by rw [m]; rfl), let ⟨⟨_, m⟩, _⟩ := m₂; unsaid (by rw [m]; rfl),
          let ⟨⟨_, m⟩, _⟩ := m₂; unsaid (by rw [m]; rfl), unsaid m₂]
      refine .inl ⟨by rw [name l]; exact m₁, ?_⟩
      cases z <;> simp only [Made, old (.inl l), other l] <;> exact m₂
    · have l : j ≠ i := by rintro rfl; omega
      exact .inr (other l ▸ m₁)
  · rw [late (by omega)] at m; rw [other (unsaid m)]; exact p.bound m
  · have l := off m nofun; rw [other l] at m ⊢; exact p.vowed m
  · exact if_congr (and_congr_right fun m => by rw [cell m]) rfl rfl
  · rw [cell m, show k'.vault.store.2 h = k.vault.store.2 h from put_ne (f := k.vault.store.2) (unsaid (w.dealt.1 m))]
    exact q.given m j l
theorem speak_first (s : Seat Λ) : s.speak T N 23 = (fun w => (({ padded := used 23 w } : Message), { s with round := 23 })) <$>
    prim (.pad s.me 23 s.hist (Seat.share T { s with round := 23 } 23)) := rfl
theorem used_add (ι) (u v : Padded) : used ι (u + v) = used ι u + used ι v := by
  unfold used
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun f => ?_) (add_zero _).symm))
  · dsimp only [Prod.fst_add]; split_ifs <;> simp
  · dsimp only [Prod.fst_add, Prod.snd_add]; split_ifs <;> simp
  · cases f <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zero] <;> split_ifs <;> simp
/-- The pad of h in round 23, where the real code adds the offset. -/
theorem pad_own (keep : Retains U) (kept : S.keep) {C} (own : i = h) (s u) (q : z.2 = x.1) (a : ∀ c, Padding c → x.2.2.1 c = z.1 (.inr c)) :
    Exact (fun r r' => Still P Padding V x z (r.1 - o, r.2) r') (lawWith (storeL h U P o e S C) (prim (.pad i 23 s u)) (V.store, x))
      (lawWith (storeR h U P e S C) (prim (.pad i 23 s u)) (V, z)) := by
  subst i
  refine call_on (c := .inr (.pad h 23 s u)) ?_
  have l : (laying h P o e C (.inr (.pad h 23 s u)) V.store : Pieces Λ T N F _) = (fun r => (r.1 + o, r.2)) <$> real P C (.pad h 23 s u) V.store := by
    show real P C (.pad h 23 s (ite _ _ _)) V.store = _
    rw [if_pos ⟨rfl, rfl⟩]
    simp only [real_eq, Ring.answer, via_map, Functor.map_map, add_right_comm u o]
    rfl
  rw [l, guarded, if_neg fun c => c.2 kept, lawWith_map, ← PMF.map_id (lawWith (sheets U) ..)]
  refine Coupled.map ((real_same keep (c := .pad h 23 s u) (.map (inside_share _ _ _ _ fun _ _ _ => trivial)) q a).imp fun r _ r' _ ⟨m, m', g, p⟩ => ?_)
  have w : r.1.2 = V.store := Prod.ext (p _ (leaves_keep _)).1 (p _ (leaves_keep _)).2
  exact ⟨(add_sub_cancel_right ..).trans m, w, by rw [id, m', w], g⟩
theorem begins : Begins := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k i B n x z name past names keys c r coins
  have me := c.order.me i
  let V := linked k i names keys
  let S := standing (y h).2 st
  have fin (f) {x z} (c' : ∀ f, Core h P e (sent k i { k.seats i with hist := (name, past.map .inl), draw := f, round := 23 } V) B n x z) :
      Exact (Ends h U P d b o e y S k B i (.begin name past names keys) n)
        (lawWith (storeL h U P o e S k.fallen) ((fun y => (some y.1, none, y.2)) <$>
          Seat.speak T N { k.seats i with hist := (name, past.map .inl), draw := f } 23) (V.store, x))
        (lawWith (storeR h U P e S k.fallen) ((fun y => (some y.1, none, y.2)) <$>
          Seat.speak T N { k.seats i with hist := (name, past.map .inl), draw := f } 23) (V, z)) := by
    have sound (s) : k.Sound N h i (.begin name past names keys) s V := ⟨fun u => by omega, fun u => by omega⟩
    rw [speak_first]
    by_cases own : i = h
    swap
    · refine map_on (map_on ((pad_on keep rfl (fun m => own (me.symm.trans m.1)) _ _ (c' f).below fun w m => (c' f).cells.same w (padding_free m)).imp
        fun _ _ _ _ still => ?_))
      obtain ⟨u, x', z', rfl, rfl, q⟩ := Still.split still
      exact ends_sent (sound _) (.inl own) fun g => (c' g).quiet q (fun _ => padding_free) fun _ _ _ _ _ => id
    subst own
    refine map_on (map_on ((pad_own keep rfl me _ _ (c' f).below fun w m => (c' f).cells.same w (padding_free m)).imp ?_))
    rintro ⟨u, w, x'⟩ - ⟨u', V', z'⟩ - ⟨l₀, l₁, l₂, q⟩
    dsimp only at l₀ l₁ l₂ q ⊢
    subst u' w V'
    rw [Ends, endL, endR, if_neg fun c => c.2 (sound_echoed (sound _)), if_neg fun c => c.2 (sound _)]
    simp only [exacted, if_neg (show ¬ T ≤ (k.seats i).me.val by rw [me]; exact not_le.2 fit.2.2), if_true, ne_eq, not_true_eq_false, if_false, r, Nat.reduceEqDiff, pure_bind, decide_false,
      Bool.or_false]
    refine .pure ⟨congrArg (fun w => some ({ padded := w } : Message)) ?_, ⟨rfl, (c' _).quiet q (fun _ => padding_free) fun _ _ _ _ _ => id⟩, rfl⟩
    rw [add_right_comm (used 23 (u - o)), ← used_add 23 (u - o), sub_add_cancel]
  have start (f) := begun c (names := names) (keys := keys) (name := name) (past := past) (f := f) r
  have link : Exact (fun r r' => r.2 = (V.store, x) ∧ r'.2 = (V, z))
      (lawWith (storeL h U P o e S k.fallen) (prim (.link i names keys)) (k.vault.store, x))
      (lawWith (storeR h U P e S k.fallen) (prim (.link i names keys)) (k.vault, z)) :=
    call_on (c := .inr (.link i names keys)) (Coupled.pure ⟨rfl, rfl⟩)
  rw [step_begin me r]
  refine seq_exact link ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  dsimp only
  split_ifs with up
  swap
  · exact fin _ start
  refine seq_exact (Rel := fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = V ∧ ∀ f, Core h P e (sent k i
    { k.seats i with hist := (name, past.map .inl), draw := f, round := 23 } V) B n r.2.2 r'.2.2) (map_on (call_on (c := .inr (.masks i name)) ?_)) ?_
  swap
  · rintro ⟨f, _, x'⟩ ⟨_, _, z'⟩ ⟨rfl, rfl, rfl, c'⟩
    exact fin f c'
  have left : (laying h P o e k.fallen (.inr (.masks i name)) V.store : Pieces Λ T N F _) =
      (fun u : Coins => (u.1, V.store)) <$> readAt ⟨.inr (.masks name i), none⟩ := rfl
  rw [left, guarded]
  by_cases own : i = h
  · subst own
    rw [if_pos rfl, lawWith_map, law_readAt, pieces_read, Keygen.Links.Plant.planted]
    simp only [coins rfl, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, rfl, start⟩
  · rw [if_neg own]
    have free {c : Secret Λ} (m : c = .inr (.masks name i)) {k : Wire.Desk Λ} : ¬ Apart h k c := m ▸ own
    have right : V.real N (relay T N F P) k.fallen (.inr (.masks i name)) =
        (fun u : Coins => (u.1, V)) <$> note (.read (.inr (.inr (.masks name i)))) := rfl
    rw [right]
    refine map_on ?_
    rw [law_readAt, note, lawWith_call]
    exact (read_same _ c.below (c.cells.same _ (free rfl))).imp fun _ _ _ _ u =>
      ⟨by rw [u.1], rfl, rfl, fun f => (start f).quiet u.2.1 (fun _ m => free m) fun _ _ _ _ _ => nofun⟩
end Graupel.Adaptive.Keygen.RoundsBack.Guard
