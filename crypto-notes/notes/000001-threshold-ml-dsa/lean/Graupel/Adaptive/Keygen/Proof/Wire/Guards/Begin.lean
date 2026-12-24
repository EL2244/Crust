import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Plain
/-! # From the game over three parts to the game over the tables: the order to begin -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message prim among used)
open Plays (mem_honest)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {i : Party} {n : ℕ} {x x' : Lower Λ} {y y' : Tables Λ}

theorem seq_exact {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {H : Hosting R σ} {H' : Hosting R' τ}
    {Rel : α × σ → β × τ → Prop} {S : γ × σ → δ × τ → Prop} {p : Prog Q R α} {q : Prog Q' R' β} {f : α → Prog Q R γ} {g : β → Prog Q' R' δ} {s t}
    (c : Exact Rel (lawWith H p s) (lawWith H' q t)) (k : ∀ x y, Rel x y → Exact S (lawWith H (f x.1) x.2) (lawWith H' (g y.1) y.2)) :
    Exact S (lawWith H (p >>= f) s) (lawWith H' (q >>= g) t) := by simpa only [add_zero] using seq_on c k
theorem law_readAt (c : Read Λ) (x : Lower Λ) : lawWith (pieces T N h e P a b) (readAt c) x = pieces T N h e P a b (.inr (.inr c)) x :=
  lawWith_call ..
theorem Core.quiet {S} (c : Core T N h F e P a b k B g n x y) (q : Quiet S x x' y y') (s : ∀ z, S z → ¬ Apart N h k B z)
    (t : ∀ n i j z d, ¬ S (.inl (n, j, i, .tag z d))) : Core T N h F e P a b k B g n x' y' :=
  ⟨q.gains.answers.1, fun z => (q.right z).trans ((c.hashes z).trans (congrFun q.left z).symm), q.left ▸ c.size,
    c.order.gain q.gains.answers.2, fun n i j z d u v m => ((c.tags.but.gain (X := fun _ => False) q.gains t) n i j z d u v m).resolve_left id,
    q.left ▸ q.gains.vowed ▸ c.prints, c.cells.gain q.gains s⟩
/-- The store after party i has taken its keys. -/
def linked (k : Desk Λ) (i : Party) (names : Party → Λ.KeyName) (keys : Party → Key) : Vault Λ := { k.vault with store :=
  ({ k.vault.store.1 with names := update k.vault.store.1.names i names, keys := update k.vault.store.1.keys i keys },
    update k.vault.store.2 i {j ∈ k.fallen | keys j ≠ 0}) }
/-- The relation once party i has its keys and its history. The tables t and U may differ from those of x in the masks of h. -/
theorem Midway.begun {names keys name} {past : List Λ.Past} {f t U}
    (c : Midway T N h F e P a b k B g i (fun _ => False) n x k.vault y) (r : (k.seats i).round = 22)
    (same : ∀ z, (∀ s, z = .inr (.masks s h) → i ≠ h) → t z = x.2.2.1 z) (used : ∀ n, (n = .masks → i ≠ h) → U n = x.2.2.2 n) :
    Core T N h F e P a b (Guard.sent k i { k.seats i with hist := (name, past.map .inl), draw := f, round := 23 } (linked k i names keys))
      B g n (x.1, x.2.1, t, U) y := by
  set s : Seat Λ := { k.seats i with hist := (name, past.map .inl), draw := f, round := 23 }
  set k' := Guard.sent k i s (linked k i names keys)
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
  have name {j} (n : j ≠ i) : Guard.names k' j = Guard.names k j := put_ne (f := k.vault.store.1.names) n
  have off {j m} (u : (k'.seats j).round = m) (l : m ≠ 23) : j ≠ i := by rintro rfl; rw [self] at u; exact l u.symm
  have up (m j) (u : Upto k' m j) : Upto k m j := by
    by_cases l : j = i
    exacts [by subst l; rw [Upto, self] at u; have : s.round = 23 := rfl; unfold Upto; omega, by rwa [Upto, other l] at u]
  have last (j) : (k'.seats j).round = 32 ↔ (k.seats j).round = 32 := by
    by_cases l : j = i
    exacts [by rw [l, self, r]; exact iff_of_false nofun nofun, by rw [other l]]
  have late {j ι} (m : 23 < ι) : k'.said j ι = k.said j ι := old (.inr (by omega))
  have cell (z) (m : ∀ s, z ≠ .inr (.masks s h)) : t z = x.2.2.1 z := same z fun s l => absurd l (m s)
  have free {n} (m : n ≠ .masks) (u : ¬ x.2.2.2 n) : ¬ U n := (used n fun l => absurd l m) ▸ u
  have keyed (k : Desk Λ) (z) : ¬ Keyed N k none z := fun ⟨_, m, _⟩ => nomatch m
  have apart (z) : Apart N h k' none z ↔ Apart N h k none z := by
    rcases z with z | z
    exacts [or_congr_right (or_congr_right (iff_of_false (keyed _ z) (keyed _ z))), by cases z <;> rfl]
  refine ⟨c.answers, c.hashes, c.size, ⟨w.safe, fun j => ?_, fun j => ?_, fun j m => ?_, fun j => ?_, fun j ι d v m => ?_, fun j m => ?_,
    by rw [late (by omega)]; exact w.dealt, w.base, nofun, nofun, fun m j u => w.idle m j ((last j).1 u), fun j j' m u l => ?_⟩,
    fun n j j' z d u v m => ?_, ⟨p.apart, fun m => ?_, fun m => p.unvowed (up _ _ m), fun m => ?_, nofun⟩,
    fun z m => (same z fun s l => ?_).trans (q.same z (mt (apart z).2 m)), fun z m => q.blind z ((apart z).1 m), fun m => ?_,
    fun m => ⟨free nofun (q.errors (up _ _ m)).1, fun s d => (cell _ fun _ l => by cases l).trans ((q.errors (up _ _ m)).2 s d)⟩,
    fun j m => ⟨fun u => free nofun ((q.coins j m).1 (mt (last j).2 u)), fun d z => (cell _ fun _ l => by cases l).trans (((q.coins j m).2 d z).trans ?_)⟩,
    fun j m => ⟨fun u => free nofun ((q.deals j m).1 u), fun z u => (cell _ fun _ l => by cases l).trans (((q.deals j m).2 z u).trans ?_)⟩, nofun,
    fun z u v => (cell _ fun _ l => by cases l).trans (q.blank z u (keyed _ z)), fun m z => ⟨free nofun (q.fresh m z).1, free nofun (q.fresh m z).2⟩,
    fun j m u => q.secrets j m ((last j).1 u)⟩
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
  · rcases (c.tags n j j' z d u v fun l => m ((cell _ fun _ l => by cases l).trans l)).resolve_left id with ⟨m₁, m₂⟩ | m₁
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
  · exact absurd (l ▸ rfl) m
  · have l : i ≠ h := by rintro rfl; have := m.2; rw [self] at this; exact absurd this (by show ¬ 23 ≤ 22; omega)
    exact ⟨fun u => (q.masks (up _ _ m)).1 ((used .masks fun _ => l) ▸ u), fun s => (same _ fun _ _ => l).trans ((q.masks (up _ _ m)).2 s)⟩
  · refine if_congr ?_ rfl rfl
    by_cases l : j = i
    exacts [iff_of_false (fun u => by rw [l] at u; omega) fun u => by rw [last, l] at u; omega, by rw [other l]]
  · refine if_congr (and_congr_right fun m => ?_) rfl rfl
    have l := unsaid (w.dealt.1 m)
    rw [dealCell, dealCell, name l, other l]
theorem step_begin {s : Seat Λ} (me : s.me = i) (r : s.round = 22) (name past names keys) :
    s.step T N loads (.begin name past names keys) = prim (.link i names keys) >>= fun _ =>
      (if i.val < T then Keygen.Links.masks <$> prim (.masks i name) else pure s.draw) >>= fun f =>
        (fun y => (some y.1, none, y.2)) <$> Seat.speak T N { s with hist := (name, past.map .inl), draw := f } 23 := by
  subst me
  rw [Seat.step, if_neg (not_not.2 r)]
  split_ifs <;> rfl
theorem begins : Begins := by
  intro Λ T N h loads E F e P a b fit keep _ k i B g l n x y name past names keys c r
  have me := c.order.me i
  let V := linked k i names keys
  have fin (f) {x y} (c' : Core T N h F e P a b (sent k i { k.seats i with hist := (name, past.map .inl), draw := f, round := 23 } V) B g n x y) :
      Exact (Ends T N h F e P a b k B g l i (.begin name past names keys) n)
        (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) ((fun y => (some y.1, none, y.2)) <$>
          Seat.speak T N { k.seats i with hist := (name, past.map .inl), draw := f } 23) (V.store, x))
        (lawWith (storeR N h e P k.fallen) ((fun y => (some y.1, none, y.2)) <$>
          Seat.speak T N { k.seats i with hist := (name, past.map .inl), draw := f } 23) (V, y)) := by
    obtain ⟨f', u, eq⟩ := speak_pad (T := T) (N := N) { k.seats i with hist := (name, past.map .inl), draw := f } (ι := 23) (.inl rfl)
    rw [eq]
    refine map_on (map_on ((pad_on keep _ _ _ u c'.answers fun z m => c'.cells.same z (padding_free m)).imp fun _ _ _ _ still => ?_))
    obtain ⟨u, x', y', rfl, rfl, q⟩ := Still.split still
    exact ends_sent c.fell ⟨fun u => by omega, fun u => by omega⟩ (.inr ⟨by omega, nofun⟩)
      (c'.quiet q (fun _ => padding_free) fun _ _ _ _ _ => id)
  have start (f) := c.begun (names := names) (keys := keys) (name := name) (past := past) (f := f) r (fun _ _ => rfl) fun _ _ => rfl
  have link : Exact (fun r r' => r.2 = (V.store, x) ∧ r'.2 = (V, y))
      (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) (prim (.link i names keys)) (k.vault.store, x))
      (lawWith (storeR N h e P k.fallen) (prim (.link i names keys)) (k.vault, y)) :=
    call_on (z := .inr (.link i names keys)) (Coupled.pure ⟨rfl, rfl⟩)
  rw [step_begin me r]
  refine seq_exact link ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  dsimp only
  split_ifs with up
  swap
  · exact fin _ (start _)
  refine seq_exact (Rel := fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = V ∧ Core T N h F e P a b (sent k i
    { k.seats i with hist := (name, past.map .inl), draw := r.1, round := 23 } V) B g n r.2.2 r'.2.2) (map_on (call_on (z := .inr (.masks i name)) ?_)) ?_
  swap
  · rintro ⟨f, _, x'⟩ ⟨_, _, y'⟩ ⟨rfl, rfl, rfl, c'⟩
    exact fin f c'
  rw [laying, guarded]
  by_cases own : i = h
  · subst own
    obtain ⟨u, u'⟩ := c.cells.masks ⟨by omega, by omega⟩
    rw [if_pos rfl, if_pos rfl, lawWith_map, law_readAt, pieces_read, Keygen.Links.Plant.planted]
    simp only [u' name, if_neg u, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, rfl, c.begun r (fun z m => put_ne fun l => m name l rfl) fun n m => put_ne fun l => m l rfl⟩
  · rw [if_neg own, if_neg own]
    have free {z : Secret Λ} (m : z = .inr (.masks name i)) {k : Desk Λ} : ¬ Apart N h k B z := m ▸ own
    have right : V.real N (call (R := Ask.Ans)) k.fallen (.inr (.masks i name)) =
        (fun u : Coins => (u.1, V)) <$> note (.read (.inr (.inr (.masks name i)))) := rfl
    rw [right]
    refine map_on ?_
    rw [law_readAt, note, lawWith_call]
    exact (read_same _ c.answers (c.cells.same _ (free rfl))).imp fun _ _ _ _ u =>
      ⟨by rw [u.1], rfl, rfl, (start _).quiet u.2.1 (fun _ m => free m) fun _ _ _ _ _ => nofun⟩
end Graupel.Adaptive.Keygen.Wire.Guard
