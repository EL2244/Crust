import Pingo.Game.Wire.Frame.Keep
import Pingo.Game.Wire.Tables.Clash

/-! # Pingo: the invariant on names under a change

Each premise asks for a field at a place that the change touches. For a change that does not touch such a place it holds by
`simp`. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {V : Touch Γ → Prop} {s s' : Mir Γ} {L L' : Rec Γ} {h h' : Ghost Γ}

theorem Names.frame (N : Names X.g X.C X.p.key s L h) (c : Change X.C V s L h s' L' h')
    (about : ∀ x, V (.call x) → New s s' x → ∀ y ∈ Ledger.about s'.ledger x, h'.owner y.1 y.2 ≠ none :=
      by intro x v; cases x <;> first | (simp at v; done) | (intro _ _ e; cases e; done) | (revert v; simp [Ledger.about]))
    (started : ∀ pid Y i, V (.start pid Y i) → s'.book.started pid Y i →
      s'.ledger.layout pid = some Y ∧ i ∉ X.C ∧ ∃ j, Y.S j = i ∧ h'.owner pid j ≠ none :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (layout : ∀ pid Y, V (.call (.pool pid Y)) → New s s' (.pool pid Y) →
      (∃ i, s'.book.started pid Y i) ∧ (∃ list, L'.Gave (.pool Y list) pid) ∧ 0 < Y.blocks.val * Y.size :=
      by first | (intro _ _ v; simp at v; done) | simp)
    (owner : ∀ pid j n, V (.owner pid j) → h'.owner pid j = some n → ∃ Y ∈ s'.ledger.layout pid, s'.book.started pid Y (Y.S j) ∧
      ∃ list, L'.Gave (.pool Y list) pid ∧ ⟨.bytes, list j⟩ ∈ L' ∧
        ∀ i n' r, (s'.book.desk i).pool n' = some r → r.stage ≠ .named (list j) :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (passed : ∀ pid Y i, V (.pass pid Y i) → s'.book.passed pid Y i ≠ none → s'.ledger.layout pid = some Y :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (coins : ∀ pid, V (.call (.coins pid)) → ∀ d, ⟨.coins pid, d⟩ ∈ s'.ledger → ⟨.coins pid, d⟩ ∉ s.ledger →
      ∃ Y ∈ s'.ledger.layout pid, d = Ideal.coins ⟨s.truth.tapes, s.truth.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid Y :=
      by first | (intro _ v; simp at v; done) | simp)
    (held : ∀ pid j y, V (.held pid j) → h'.held pid j = some y → ⟨.coins pid, y.2⟩ ∈ s'.ledger :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (listed : ∀ lst pid, V (.call (.list lst pid)) → s.ledger.listed lst = none →
      (s'.book.listed lst ↔ s'.ledger.listed lst ≠ none) ∧ ∀ pid ∈ s'.ledger.listed lst, ∃ m, L'.Gave (.list pid m) lst :=
      by first | (intro _ _ v; simp at v; done) | simp)
    (point : ∀ lst j, V (.call (.point lst j)) → New s s' (.point lst j) → ∀ pid ∈ s'.ledger.listed lst, h'.held pid j ≠ none ∧
      ∀ Y ∈ s'.ledger.layout pid, j ∉ Y.star X.C → s'.book.late pid :=
      by first | (intro _ _ v; simp at v; done) | simp)
    (ready : ∀ pid j tr, V (.ready pid j) → h'.ready pid j = some tr → s'.book.late pid ∧ ∃ lst a y, ∃ Y ∈ s'.ledger.layout pid,
      h'.held pid j = some y ∧ s'.ledger.listed lst = some pid ∧ s'.ledger.Has (.point lst j) ∧ L'.Gave (.turn lst y.1 y.2 a) tr ∧
      Seeds.Passes Γ.places a j (Γ.places.point (tossAt s.truth.tapes Y lst) j) :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (late : ∀ pid, V (.late pid) → s'.book.late pid → ¬ s.book.late pid → s'.book.live pid ≠ none ∨ ∃ j tr lst x d a,
      ∃ Y ∈ s'.ledger.layout pid, h'.ready pid j = some tr ∧ L'.Gave (.turn lst x d a) tr ∧
        a ≠ Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst) :=
      by first | (intro _ v; simp at v; done) | simp)
    (live : ∀ pid tr, V (.live pid) → s'.book.live pid = some tr → s'.book.late pid ∧ ∃ lst j y, ∃ Y ∈ s'.ledger.layout pid,
      j ∉ Y.star X.C ∧ h'.held pid j = some y ∧ s'.ledger.listed lst = some pid ∧ s'.ledger.Has (.point lst j) ∧
      L'.Gave (.turn lst y.1 y.2 (Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst))) tr ∧
      ∀ b < Y.blocks, ∀ k < Y.size, s'.ledger.tossed pid b k ≠ none :=
      by first | (intro _ _ v; simp at v; done) | simp)
    (tossed : ∀ pid b k x, V (.call (.toss pid b k x)) → s.ledger.tossed pid b k = none → ∀ y, s'.ledger.tossed pid b k = some y →
      ∃ tr m, ∃ Y ∈ s'.ledger.layout pid, s'.book.live pid = some tr ∧ L'.Turned tr pid Y m ∧ ∀ p, Y.S p ∈ X.C →
        L'.Has (.other (.twist tr b k (Y.S p))) (y.2 (Y.S p)) ∧ ∀ κ v, (m p).kappa (turnOf p b) = some κ →
          L'.Later fun L'' => L''.Opens Y m pid b k p v → y.1 p = some (κ, v) :=
      by first | (intro _ _ _ _ v; simp at v; done) | simp)
    (commit : ∀ pid b j, V (.call (.commit pid b j)) → (New s s' (.commit pid b j) → h'.ready pid j ≠ none) ∧
      ∀ ct Y, s.ledger.place ct = some (pid, b, Y) → s.book.replied ct j → s'.book.cm pid b j = s.book.cm pid b j :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (content : ∀ ct pid b, V (.call (.content ct pid b)) → s.ledger.place ct = none →
      (s'.book.entered ct ↔ s'.ledger.place ct ≠ none) ∧ ∀ y ∈ s'.ledger.place ct, ∃ tr m mu cm x, L'.Turned tr y.1 y.2.2 m ∧
        L'.Gave (.content tr y.2.1 mu cm x) ct ∧ ⟨.note (List.ofFn cm), ()⟩ ∈ L' :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (bound : ∀ ct j, V (.call (.bind ct j)) → ¬ s.ledger.Has (.bind ct j) → (s'.book.bound ct j ↔ s'.ledger.Has (.bind ct j)) ∧
      (s'.ledger.Has (.bind ct j) → ∀ y ∈ s'.ledger.place ct, ∃ tr mu cm x n r, h'.ready y.1 j = some tr ∧
        L'.Gave (.content tr y.2.1 mu cm x) ct ∧ (s'.book.desk (y.2.2.S j)).approved n = some (univ.map y.2.2.S.toEmbedding, r) ∧
        L'.Digests X.p.key (format r) mu) :=
      by first | (intro _ _ v; simp at v; done) | simp)
    (gated : ∀ ct j i, V (.call (.gate ct j i)) → (s'.book.gated ct j i ↔ s'.ledger.Has (.gate ct j i)) :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (replied : ∀ ct j x, V (.call (.reply ct j x)) → ¬ s.book.replied ct j →
      (s'.book.replied ct j ↔ ∃ x, s'.ledger.Has (.reply ct j x)) ∧ (s'.book.replied ct j → ∀ y ∈ s'.ledger.place ct,
        ∃ tr mu cm x sum, L'.Gave (.content tr y.2.1 mu cm x) ct ∧ L'.Gave (.sum y.1 y.2.1 sum) x ∧
          ∀ a, Γ.seat j y.2.1 a = j → cm a = s'.book.cm y.1 y.2.1 j) :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (opened : ∀ ct j x, V (.call (.opens ct j x)) → ¬ s.book.opened ct j →
      (s'.book.opened ct j ↔ ∃ x, s'.ledger.Has (.opens ct j x)) :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (closed : ∀ ct j x, V (.call (.opens ct j x)) → ∀ y ∈ s'.ledger.place ct,
      (∀ p, y.2.2.S p ∉ X.C → Γ.Active y.2.1 p → s'.book.opened ct p) → (∃ j x, s'.ledger.Has (.opens ct j (some x))) ∨
        ∃ tr mu cm x j a, L'.Gave (.content tr y.2.1 mu cm x) ct ∧
          L'.Later fun L'' => ¬ ∃ sd, L''.Gave (.commit y.1 y.2.1 (y.2.2.S (Γ.seat j y.2.1 a)) sd) (cm a) :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (picks : ∀ ct j z, V (.call (.opens ct j (some z))) → New s s' (.opens ct j (some z)) → ∀ y ∈ s'.ledger.place ct,
      (∀ p, y.2.2.S p ∉ X.C → Γ.Active y.2.1 p → s'.book.opened ct p) ∧ (∃ tr mu cm x sum sd,
        L'.Gave (.content tr y.2.1 mu cm x) ct ∧ L'.Gave (.sum y.1 y.2.1 sum) x ∧
        (∀ a, L'.Gave (.commit y.1 y.2.1 (y.2.2.S (Γ.seat j y.2.1 a)) (sd a)) (cm a)) ∧ s'.book.live y.1 = some tr ∧
        ∀ k < y.2.2.size, s'.truth.pick y.1 y.2.1 k =
          (pickOn X.g X.p.key mu (openedOn X.g y.2.2 j y.1 y.2.1 k sd sum)).map (·.c)) ∧
      ∀ j, y.2.2.S j ∉ X.C → ∃ n r, (s'.book.desk (y.2.2.S j)).approved n = some (univ.map y.2.2.S.toEmbedding, r) ∧
        format r = z.1 :=
      by first | (intro _ _ _ v; simp at v; done) | simp)
    (scored : ∀ pid b k j c, V (.call (.score pid b k j c)) → s.ledger.scored pid b k j = none → ∀ o,
      s'.ledger.scored pid b k j = some (c, o) → ∃ ct tr mu cm x sum sd, ∃ Y ∈ s'.ledger.layout pid,
        s'.ledger.place ct = some (pid, b, Y) ∧ s'.book.opened ct j ∧ L'.Gave (.content tr b mu cm x) ct ∧
        L'.Gave (.sum pid b sum) x ∧ (∀ a, L'.Gave (.commit pid b (Y.S (Γ.seat j b a)) (sd a)) (cm a)) ∧
        (pickOn X.g X.p.key mu (openedOn X.g Y j pid b k sd sum)).map (·.c) = some c :=
      by first | (intro _ _ _ _ _ v; simp at v; done) | simp)
    (viewed : ∀ vw x, V (.call (.view vw x)) → s.ledger.scene vw = none → (s'.book.viewed vw ↔ s'.ledger.scene vw ≠ none) ∧
      ∀ x ∈ s'.ledger.scene vw, ∀ y ∈ s'.ledger.place x.ct, ∃ v tr m, L'.Has (.view v) (vw, x.γ) ∧ v.ct = x.ct ∧ v.k = x.k ∧
        L'.Turned tr y.1 y.2.2 m ∧ (∃ mu cm d, L'.Gave (.content tr y.2.1 mu cm d) x.ct) ∧
        (∃ d ∈ s'.ledger.got (.coins y.1), Γ.row.InWindow (Coin.total (d y.2.1 x.k) univ v.o)) ∧ ∀ p, let z := x.item p
          L'.Reads y.2.2 v p z ∧ (⟨z.κ, z.π.leaf, z.π.later⟩ : Sent).Lengths Γ.row ∧ L'.Opens y.2.2 m y.1 y.2.1 x.k z.p z.π.leaf ∧
          (m z.p).kappa (turnOf z.p y.2.1) = some z.κ ∧
          ∃ w, L'.Has (.other (.twist tr y.2.1 x.k (y.2.2.S z.p))) w ∧ ¬ Γ.tw.void w :=
      by first | (intro _ _ v; simp at v; done) | simp)
    (vals : ∀ ct k j, V (.call (.prove ct k j)) → s.ledger.proved ct j = none → ∀ y, s'.ledger.proved ct j = some (k, y) →
      ∀ z ∈ s'.ledger.place ct, ∃ a ∈ s'.truth.att z.1 z.2.1 k j, a.salt = y.1 ∧
        y.2.1 = maskedLeaf s.truth.tapes z.2.2 z.1 z.2.1 j a :=
      by first | (intro _ _ _ v; simp at v; done) | simp) :
    Names X.g X.C X.p.key s' L' h' := by
  have w := c.legal; have e := c.suffix; have v := c.before; have r := c.record
  have ly {pid Y} (m : s.ledger.layout pid = some Y) := w.layout_later e m
  have pl {ct y} (m : s.ledger.place ct = some y) := w.place_later e m
  have ow {pid j} (m : h.owner pid j ≠ none) : h'.owner pid j ≠ none := ne_none_of (fun _ => once_some (c.owner ..)) m
  have co : ∀ pid d, ⟨.coins pid, d⟩ ∈ s'.ledger → ∃ Y ∈ s'.ledger.layout pid,
      d = Ideal.coins ⟨s.truth.tapes, s.truth.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid Y := fun pid d m => by
    by_cases o : ⟨.coins pid, d⟩ ∈ s.ledger
    · obtain ⟨Y, a, b⟩ := N.coins pid d o; exact ⟨Y, ly a, b⟩
    · exact coins pid (((c.mem m).resolve_left o).resolve_left id) d m o
  have gc {pid d} (m : ⟨.coins pid, d⟩ ∈ s'.ledger) : s'.ledger.got (.coins pid) = some d := by
    obtain ⟨d', q⟩ := Option.isSome_iff_exists.1 (got_isSome.2 ⟨d, m⟩)
    obtain ⟨Y, a, rfl⟩ := co _ _ m; obtain ⟨Y', a', rfl⟩ := co _ _ (got_mem q)
    cases a.symm.trans a'; exact q
  have rp ct j : s'.book.replied ct j ↔ ∃ x, s'.ledger.Has (.reply ct j x) := by
    by_cases o : s.book.replied ct j
    · exact iff_of_true ((c.replied ..).1 o) (((N.replied ct j).1.1 o).imp fun _ => c.has)
    by_cases q : ∃ x, V (.call (.reply ct j x))
    · exact (replied ct j _ q.choose_spec o).1
    · exact iff_of_false (fun m => ((c.replied ..).2 m).elim o q) fun ⟨x, m⟩ =>
        o ((N.replied ct j).1.2 ⟨x, c.old m fun u => q ⟨x, u⟩⟩)
  have op ct j : s'.book.opened ct j ↔ ∃ x, s'.ledger.Has (.opens ct j x) := by
    by_cases o : s.book.opened ct j
    · exact iff_of_true ((c.opened ..).1 o) (((N.opened ct j).1.1 o).imp fun _ => c.has)
    by_cases q : ∃ x, V (.call (.opens ct j x))
    · exact opened ct j _ q.choose_spec o
    · exact iff_of_false (fun m => ((c.opened ..).2 m).elim o q) fun ⟨x, m⟩ =>
        o ((N.opened ct j).1.2 ⟨x, c.old m fun u => q ⟨x, u⟩⟩)
  have ap {i n y} (m : (s.book.desk i).approved n = some y) := once_some (c.approved i n) m
  refine ⟨fun f => N.clean (c.foul f), fun pid Y i m => ?_, fun pid Y m => ?_, fun pid j n m => ?_, fun x m y q => ?_,
    fun pid Y i m => ?_, by rw [c.tapes, c.fair]; exact co, fun pid j y m => ?_, fun lst => ?_, fun lst j m => ?_,
    fun pid j tr m => ?_, fun pid m => ?_, fun pid tr m => ?_, fun pid b k y m => ?_, fun pid b j m => ?_, fun ct => ?_,
    fun ct j => ?_, fun ct j i => ?_, fun ct j => ⟨rp ct j, fun m => ?_⟩, fun ct j => ⟨op ct j, fun m => ?_⟩, fun ct y m a => ?_,
    fun ct j z m => ?_, fun msg m => ?_, fun pid b k j y o m => ?_, fun vw => ?_, fun vw j m => w.backed m,
    fun vw j p m => (w.backed m).2, c.lawful, fun ct j k y m z q => ?_⟩
  · rcases (c.started ..).2 m with o | u
    · obtain ⟨a, b, j, d, f⟩ := N.started _ _ _ o; exact ⟨ly a, b, j, d, ow f⟩
    · exact started _ _ _ u m
  · by_cases o : s.ledger.Has (.pool pid Y)
    · obtain ⟨⟨i, a⟩, ⟨l, b⟩, d⟩ := N.layout pid Y (v.layout_iff.2 o); exact ⟨⟨i, (c.started ..).1 a⟩, ⟨l, c.gave b⟩, d⟩
    · exact layout _ _ (c.new ⟨layout_mem m, o⟩) ⟨layout_mem m, o⟩
  · rcases once_new (c.owner ..) m with o | u
    · obtain ⟨Y, a, b, l, d, f, k⟩ := N.owner _ _ _ o
      exact ⟨Y, ly a, (c.started ..).1 b, l, c.gave d, r.subset f, fun i n' x p q => k i n' x (c.named _ _ _ _ p q f) q⟩
    · exact owner _ _ _ u m
  · by_cases o : s.ledger.Has x.1
    · obtain ⟨a, o'⟩ := o
      rw [about_later w e ⟨a, o'⟩] at q; exact ow (N.about _ o' y q)
    · by_cases t : tries x.1
      · simp [about_tries t] at q
      · exact about _ (c.new ⟨⟨_, m⟩, o⟩ t) ⟨⟨_, m⟩, o⟩ y q
  · rcases c.passed pid Y i with o | u
    exacts [ly (N.passed _ _ _ (o ▸ m)), passed _ _ _ u m]
  · rcases once_new (c.held ..) m with o | u
    exacts [gc (e.subset (got_mem (N.held _ _ _ o))), gc (held _ _ _ u m)]
  · by_cases o : s.ledger.listed lst = none
    · by_cases q : ∃ pid, V (.call (.list lst pid))
      · obtain ⟨a, b⟩ := listed lst _ q.choose_spec o
        exact ⟨a, fun pid m => ⟨(w.backed (listed_mem m)).2, b pid m⟩⟩
      · have n : s'.ledger.listed lst = none := listed_eq_none.2 fun p m => listed_eq_none.1 o p (c.old m fun u => q ⟨p, u⟩)
        exact ⟨iff_of_false (fun m => ((c.listed _).2 m).elim (fun m => (N.listed lst).1.1 m o) q) (by simp [n]), by simp [n]⟩
    · rw [listed_now w e o]
      exact ⟨iff_of_true ((c.listed _).1 ((N.listed lst).1.2 o)) o, fun pid m =>
        let ⟨a, x, b⟩ := (N.listed lst).2 pid m; ⟨ne_none_of (fun _ => ly) a, x, c.gave b⟩⟩
  · obtain ⟨pid, f, -⟩ := w.backed m
    refine ⟨pid, f, ?_⟩
    rw [and_left_comm]
    refine ⟨fun x a b => w.point_unique a f b m, ?_⟩
    by_cases o : s.ledger.Has (.point lst j)
    · obtain ⟨p, a, b, -, d⟩ := N.point _ _ o
      cases (w.listed_later e a).symm.trans f
      exact ⟨ne_none_of (fun _ => once_some (c.held ..)) b, fun Y y n =>
        (c.late _).1 (d Y ((layout_now w e ((N.listed lst).2 _ a).1).symm.trans y) n)⟩
    · exact point _ _ (c.new ⟨m, o⟩) ⟨m, o⟩ pid f
  · rw [c.tapes]
    rcases once_new (c.ready ..) m with o | u
    · obtain ⟨a₀, lst, a, y, Y, a₁, a₂, a₃, a₄, a₅, a₆⟩ := N.ready _ _ _ o
      exact ⟨(c.late _).1 a₀, lst, a, y, Y, ly a₁, once_some (c.held ..) a₂, w.listed_later e a₃, c.has a₄, c.gave a₅, a₆⟩
    · exact ready _ _ _ u m
  · rw [c.tapes]
    by_cases o : s.book.late pid
    · exact (N.late _ o).imp (ne_none_of fun _ => once_some (c.live _)) fun ⟨j, tr, lst, x, d, a, Y, a₁, a₂, a₃, a₄⟩ =>
        ⟨j, tr, lst, x, d, a, Y, ly a₁, once_some (c.ready ..) a₂, c.gave a₃, a₄⟩
    · exact late _ (((c.late _).2 m).resolve_left o) m o
  · rw [c.tapes]
    rcases once_new (c.live _) m with o | u
    · obtain ⟨a₀, lst, j, y, Y, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := N.live _ _ o
      exact ⟨(c.late _).1 a₀, lst, j, y, Y, ly a₁, a₂, once_some (c.held ..) a₃, w.listed_later e a₄, c.has a₅, c.gave a₆,
        fun b hb k hk => ne_none_of (fun _ => w.tossed_later e) (a₇ b hb k hk)⟩
    · exact live _ _ u m
  · rcases o : s.ledger.tossed pid b k with _ | y'
    · exact tossed pid b k y.1 (c.new ⟨⟨_, tossed_mem m⟩, tossed_eq_none.1 o _⟩) o y m
    · cases (w.tossed_later e o).symm.trans m
      obtain ⟨tr, x, Y, a₁, a₂, a₃, a₄⟩ := N.tossed _ _ _ _ o
      exact ⟨tr, x, Y, ly a₁, once_some (c.live _) a₂, c.turned a₃, fun p q =>
        ⟨c.mint (a₄ p q).1, fun κ u z => ((a₄ p q).2 κ u z).mono r⟩⟩
  · by_cases o : s.ledger.Has (.commit pid b j)
    · exact ne_none_of (fun _ => once_some (c.ready ..)) (N.quiet _ _ _ o)
    · exact (commit _ _ _ (c.new ⟨m, o⟩)).1 ⟨m, o⟩
  · by_cases o : s.ledger.place ct = none
    · by_cases q : ∃ pid b, V (.call (.content ct pid b))
      · obtain ⟨pid, b, q⟩ := q
        obtain ⟨a, b⟩ := content ct _ _ q o
        refine ⟨a, fun y m => ⟨?_, b y m⟩⟩
        obtain ⟨Y, f, u⟩ := w.backed (place_mem m); obtain rfl := place_ext (L' := y.2.2) f m; exact u
      · have n : s'.ledger.place ct = none := w.place_eq_none.2 fun p b m =>
          v.place_eq_none.1 o p b (c.old m fun u => q ⟨p, b, u⟩)
        exact ⟨iff_of_false (fun m => ((c.entered _).2 m).elim (fun m => (N.content ct).1.1 m o) q) (by simp [n]), by simp [n]⟩
    · rw [place_now w e o]
      exact ⟨iff_of_true ((c.entered _).1 ((N.content ct).1.2 o)) o, fun y m =>
        let ⟨a, tr, x, mu, cm, d, a₁, a₂, a₃⟩ := (N.content ct).2 y m; ⟨a, tr, x, mu, cm, d, c.turned a₁, c.gave a₂, r.subset a₃⟩⟩
  · by_cases o : s.ledger.Has (.bind ct j)
    · obtain ⟨y, f, -, tr, mu, cm, x, n, z, a₁, a₂, a₃, a₄⟩ := (N.bound ct j).2 o
      exact ⟨iff_of_true ((c.bound ..).1 ((N.bound ct j).1.2 o)) (c.has o), fun m => ⟨y, pl f, fun x a b => w.bind_unique a (pl f) b m,
        tr, mu, cm, x, n, z, once_some (c.ready ..) a₁, c.gave a₂, ap a₃, a₄.mono r⟩⟩
    by_cases q : V (.call (.bind ct j))
    · refine ⟨(bound _ _ q o).1, fun m => ?_⟩
      obtain ⟨y, f, -⟩ := w.backed m
      exact ⟨y, f, fun x a b => w.bind_unique a f b m, (bound _ _ q o).2 m y f⟩
    · have n : ¬ s'.ledger.Has (.bind ct j) := fun m => o (c.old m q)
      exact ⟨iff_of_false (fun m => ((c.bound ..).2 m).elim (fun m => o ((N.bound ct j).1.1 m)) q) n, fun m => (n m).elim⟩
  · by_cases q : V (.call (.gate ct j i))
    · exact gated _ _ _ q
    · exact ⟨fun m => c.has ((N.gated ..).1 (((c.gated ..).2 m).resolve_right q)), fun m => (c.gated ..).1 ((N.gated ..).2 (c.old m q))⟩
  · by_cases o : s.book.replied ct j
    · obtain ⟨a, y, f, b, tr, mu, cm, x, z, a₁, a₂, a₃⟩ := (N.replied ct j).2 o
      exact ⟨c.has a, y, pl f, b, tr, mu, cm, x, z, c.gave a₁, c.gave a₂, fun p q => (a₃ p q).trans
        ((c.cm ..).elim id fun u => (commit _ _ _ u).2 ct _ f o).symm⟩
    · obtain ⟨x, u⟩ := ((c.replied ..).2 m).resolve_left o
      obtain ⟨_, k⟩ := (rp ct j).1 m
      obtain ⟨a, y, f, b, -⟩ := w.backed k
      exact ⟨a, y, f, b, (replied _ _ _ u o).2 m y f⟩
  · obtain ⟨x, k⟩ := (op ct j).1 m
    obtain ⟨⟨z, a⟩, y, f, ⟨ct', Y, f', ⟨z', a'⟩, b⟩, -⟩ := w.backed k
    refine ⟨(rp ct j).2 ⟨z, a⟩, fun y' q u p hp n => ?_⟩
    cases f.symm.trans q
    obtain rfl := place_ext (L := y.2.2) f f'
    cases (w.reply_block f f' a a').1
    exact (w.backed (b u p hp n)).1
  · by_cases q : ∃ j x, V (.call (.opens ct j x))
    · obtain ⟨j, x, q⟩ := q; exact closed _ _ _ q y m a
    · have k p (u : s'.book.opened ct p) : s.book.opened ct p := ((c.opened ..).2 u).resolve_right fun ⟨x, u⟩ => q ⟨p, x, u⟩
      obtain ⟨p, ac, hp⟩ := exists_honest_active X.row X.few y.2.2 y.2.1
      obtain ⟨-, y', f, -⟩ := (N.replied ct p).2 ((N.opened ct p).2 (k p (a p hp ac))).1
      cases (pl f).symm.trans m
      exact (N.closed ct _ f fun p hp ac => k p (a p hp ac)).imp (fun ⟨j, x, u⟩ => ⟨j, x, c.has u⟩)
        fun ⟨tr, mu, cm, x, j, b, a₁, a₂⟩ => ⟨tr, mu, cm, x, j, b, c.gave a₁, a₂.mono r⟩
  · by_cases o : s.ledger.Has (.opens ct j (some z))
    · obtain ⟨y, f, a, tr, mu, cm, x, sm, sd, a₁, a₂, a₃, a₄, a₅⟩ := N.picks _ _ _ o
      refine ⟨y, pl f, fun p hp ac => (c.opened ..).1 (a p hp ac), tr, mu, cm, x, sm, sd, c.gave a₁, c.gave a₂,
        fun p => c.gave (a₃ p), once_some (c.live _) a₄, ?_⟩
      refine ((c.pick y.1 y.2.1).resolve_right fun ⟨ct', j', z', Y, n, q⟩ => ?_) ▸ a₅
      obtain rfl := place_ext (L := y.2.2) (pl f) q
      obtain ⟨rfl, rfl, rfl⟩ := w.last_block (pl f) q m n.1
      exact n.2 o
    · obtain ⟨-, y, f, -⟩ := w.backed m
      obtain ⟨a, b, -⟩ := picks _ _ _ (c.new ⟨m, o⟩) ⟨m, o⟩ y f
      exact ⟨y, f, a, b⟩
  · rcases c.msgs msg m with o | ⟨ct, j, x, n⟩
    · obtain ⟨Y, a⟩ := N.msgs _ o
      exact ⟨Y, fun j hj => let ⟨n, z, b, d⟩ := a j hj; ⟨n, z, ap b, d⟩⟩
    · obtain ⟨-, y, f, -⟩ := w.backed n.1
      exact ⟨_, (picks _ _ _ (c.new n) n y f).2.2⟩
  · rcases q : s.ledger.scored pid b k j with _ | y'
    · exact scored _ _ _ _ _ (c.new ⟨⟨_, scored_mem m⟩, scored_eq_none.1 q _⟩) q o m
    · cases (w.scored_later e q).symm.trans m
      obtain ⟨ct, tr, mu, cm, x, sm, sd, Y, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := N.scored _ _ _ _ _ _ q
      exact ⟨ct, tr, mu, cm, x, sm, sd, Y, ly a₁, pl a₂, (c.opened ..).1 a₃, c.gave a₄, c.gave a₅, fun a => c.gave (a₆ a), a₇⟩
  · by_cases o : s.ledger.scene vw = none
    · by_cases q : ∃ x, V (.call (.view vw x))
      · obtain ⟨a, b⟩ := viewed vw _ q.choose_spec o
        refine ⟨a, fun x m => ?_⟩
        obtain ⟨-, y, f, u, -⟩ := w.backed (scene_mem m)
        obtain ⟨z, tr, l, a₁, a₂, a₃, a₄⟩ := b x m y f
        exact ⟨y, f, z, tr, l, a₁, a₂, a₃, u, a₄⟩
      · have n : s'.ledger.scene vw = none := scene_eq_none.2 fun p m => scene_eq_none.1 o p (c.old m fun u => q ⟨p, u⟩)
        exact ⟨iff_of_false (fun m => ((c.viewed _).2 m).elim (fun m => (N.viewed vw).1.1 m o) q) (by simp [n]), by simp [n]⟩
    · rw [scene_now w e o]
      refine ⟨iff_of_true ((c.viewed _).1 ((N.viewed vw).1.2 o)) o, fun x m => ?_⟩
      obtain ⟨y, f, z, tr, l, a₁, a₂, a₃, a₄, a₅, ⟨mu, cm, d, a₆⟩, ⟨d', a₇, a₈⟩, a₉⟩ := (N.viewed vw).2 x m
      exact ⟨y, pl f, z, tr, l, c.mint a₁, a₂, a₃, a₄, c.turned a₅, ⟨mu, cm, d, c.gave a₆⟩, ⟨d', gc (e.subset (got_mem a₇)), a₈⟩,
        fun p => let ⟨b₁, b₂, b₃, b₄, u, b₅, b₆⟩ := a₉ p; ⟨b₁.mono r, b₂, b₃.mono r, b₄, u, c.mint b₅, b₆⟩⟩
  · rw [c.tapes]
    rcases o : s.ledger.proved ct j with _ | y'
    · refine vals _ _ _ ?_ o y m z q
      exact ((c.mem (proved_mem m)).resolve_left (proved_eq_none.1 o _ _)).resolve_left id
    · cases (w.proved_later e o).symm.trans m
      rw [place_now w e (bind_place v (proved_bind (j := j) v (by simp [o])))] at q
      obtain ⟨a, f, b, d⟩ := N.vals _ _ _ _ o z q
      obtain ⟨a', f', b', d', -⟩ := c.salt _ _ _ _ a f
      exact ⟨a', f', d'.trans b, d.trans (funext fun x => by simp only [maskedLeaf, b'])⟩

/-- A state that can open has opened, if this holds where a reply or a gate is new. -/
theorem Shut.frame (S : Shut X.C s) (_ : Names X.g X.C X.p.key s L h) (c : Change X.C V s L h s' L' h')
    (new : ∀ ct j, (∃ x, V (.call (.reply ct j x))) ∨ (∃ p, V (.call (.gate ct p j))) → s'.book.replied ct j →
      (∀ y ∈ s'.ledger.place ct, j ∈ Γ.keepers y.2.1 → ∀ p, y.2.2.S p ∉ X.C → ¬ Γ.Active y.2.1 p → s'.book.gated ct p j) →
      s'.book.opened ct j :=
      by first | (intro _ _ v; simp at v; done) | simp) : Shut X.C s' := fun ct j m a => by
  by_cases q : (∃ x, V (.call (.reply ct j x))) ∨ ∃ p, V (.call (.gate ct p j))
  · exact new ct j q m a
  · exact (c.opened ..).1 (S ct j (((c.replied ..).2 m).resolve_right fun u => q (.inl u)) fun y f k p hp n =>
      ((c.gated ..).2 (a y (c.legal.place_later c.suffix f) k p hp n)).resolve_right fun u => q (.inr ⟨p, u⟩))
end Pingo.Game
