import ExactSeeds.Prep.Proof.KeyRealSide
/-! # Key generation: the simulator opens a page, asks for the seed, and mends a page -/
noncomputable section
namespace ExactSeeds.Prep.Key.Sim
open Classical Finset Function KeyBatch
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open Prep.Proof.Sim (Tame mean_pi_split pi_mem pi_unif pick_plus known_pick pick_pick streams_eq values_hand note_self put_cases)
open ExactSeeds.Proof.Batch (leaves_any mean_kernel)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {c g : ℕ} {K : Key.Link G c g} {X : G.Profile} {L : Key.Reading G} {A : Rho → Mat}
  {M : G.Program → G.Matching}
  {t : St G c g} {rid : G.Dg} {y : Page G c g} {R : G.Record} {book : Book G c g} {b : G.Func}
open ExactSeeds.Proof.KeyBatch (earlyBy)
variable (M L A) in
/-- The answers of the ideal step to the simulator. -/
abbrev below := under G.oracle.answer (generating M L A)
theorem mean_call {β : Type} (x : Ask G) (k : x.Ans → Acts G β) (u T) (φ) :
    mean (lawWith (below L A M) (call (R := Ask.Ans) x >>= k) (u, T)) φ = mean (lawWith G.oracle.answer
      (generating M L A x u) T) fun r => mean (lawWith (below L A M) (k r.1.1) (r.1.2, r.2)) φ := by
  rw [mean_lawWith_seq, lawWith_call]
  exact mean_map ..
theorem mean_call_pure {β : Type} {x : Ask G} (k : x.Ans → Acts G β) {u a} (T) (φ) (h : generating M L A x u = pure a) :
    mean (lawWith (below L A M) (call (R := Ask.Ans) x >>= k) (u, T)) φ = mean (lawWith (below L A M) (k a.1) (a.2, T)) φ := by
  rw [mean_call, h, mean_lawWith_pure]
theorem step_open (hg : Given K X L A M) (h : Inv K X A t) (hb : t.book rid = none) (hR : t.s.records rid = some R) (j : R.Joined)
    (F : G.Func → ℝ≥0∞) : let R₀ : G.Record := { R with car := 0, las := 0, priv := fun j => blank (R.priv j) }
    t.mean K F = mean (openings c g) (fun o => (t.set rid ⟨o, R₀, none, none⟩).mean K F) ∧ ∀ o ∈ (openings c g).support,
      Inv K X A (t.set rid ⟨o, R₀, none, none⟩) ∧ Settled K t.s rid ⟨o, R₀, none, none⟩ := by
  intro R₀
  have r := h.record rid R hR
  obtain ⟨hp, -⟩ := r.plain hg
  refine ⟨mean_split rid _ _ F (fun φ => ?_) (fun o n a => coord_other (t' := t.set rid _) rfl (note_self hR).symm (fun _ _ => rfl) a)
    fun o => dress_same (t' := t.set rid _) rfl (note_self hR).symm fun hid => ?_, fun o ho => ⟨?_, fun _ => ?_, nofun⟩⟩
  · simp only [St.coord, hb, St.set, update_self, h.values rid hb, Option.elim, keyLaw, mean_bind, mean_map, mean_bind', mean_pure',
      hp.streams (known (t.s.streams R.req.prog rid))]
    exact mean_keys fun _ _ _ ξ => mean (K.rest R.req.prog) fun κ => φ (K.build R.req.prog (known (t.s.streams R.req.prog rid)) ξ κ)
  · rw [dress_none hb, hR]
    simp only [truly, R₀, ← r.car]
  · have u := r.unopened hb
    refine h.at rfl (note_self hR).symm (fun _ _ => rfl) j ⟨r.known, r.parse, r.car, r.las, r.own, r.stage,
      fun a => by simp [St.set] at a, fun y a => ?_⟩
    obtain rfl := Option.some.inj ((update_self rid _ t.book).symm.trans a)
    exact ⟨rfl, rfl, rfl, rfl, rfl, j, ho, fun p v a => by simp [R₀, r.own] at a, fun i => by simp [R₀, blank],
      fun _ => by simp [St.set, h.values rid hb], by simp [St.set, h.values rid hb], fun _ => u.1, fun a => (a u.2).elim, nofun⟩
  · show K.Ties _ _ _ R.stage _
    rw [r.stage]; exact hp.first ..

variable (X K A) in
/-- The state in the course of a call on a page. -/
structure At (t : St G c g) (book : Book G c g) (b : G.Func) (rid : G.Dg) (y : Page G c g) (R : G.Record) : Prop where
  (inv : Inv K X A t) (rest : Rests K t fun n => False ∨ n = rid) (book : t.book = update book rid (some y))
  (record : t.s.records rid = some R) (known : b.known = t.s.known)
theorem rests_set {S} (h : Rests K t S) {t' : St G c g} {y' R'} (book : t'.book = update t.book rid (some y'))
    (s : t'.s = t.s.note rid R') : Rests K t' fun n => S n ∨ n = rid := fun n z a e => by
  rw [book, update_of_ne fun u => a (.inr u)] at e
  have := h n z (fun u => a (.inl u)) e
  rw [s]; exact this
namespace At
variable (h : At K X A t book b rid y R)
include h
theorem page : t.book rid = some y := by rw [h.book, update_self]
theorem ok : PageOk K A t rid y R := (h.inv.record rid R h.record).page y h.page
theorem next {t' : St G c g} {y' R'} (bk : t'.book = update t.book rid (some y')) (s : t'.s = t.s.note rid R')
    (v : ∀ n ≠ rid, t'.v n = t.v n) (e : R' = { R with spoiled := R'.spoiled, first := R'.first }) (p : PageOk K A t' rid y' R') :
    At K X A t' book b rid y' R' := by
  have r := h.inv.record rid R h.record
  refine ⟨h.inv.at bk s v p.joined ⟨s ▸ r.known, e ▸ r.parse, e ▸ r.car, e ▸ r.las, e ▸ r.own, e ▸ r.stage,
    fun a => by simp [bk] at a, fun z a => ?_⟩, fun n z a => rests_set h.rest bk s n z (by simpa using a),
    by rw [bk, h.book, update_idem], by rw [s]; exact update_self rid _ t.s.records, s ▸ h.known⟩
  obtain rfl : y' = z := by simpa [bk] using a
  exact p
/-- The seed and key of a name are drawn, if they are not drawn yet. -/
theorem step_key (ha : y.a = none) (T) (Φ : Rho × Pair → G.oracle.σ → ℝ≥0∞) (F : G.Func → ℝ≥0∞)
    (next : ∀ (t' : St G c g) z, At K X A t' book b rid { y with seen := some (z.1, Common.image (A z.1) z.2) } R → t'.s = t.s →
      t'.v = update t.v rid (some z) → t'.mean K F = Φ z T) : t.mean K F = mean (lawWith G.oracle.answer
      ((t.v rid).elim (do pure (← sample (unif Rho), ← sample Stock.key)) pure) T) fun r => Φ r.1 r.2 := by
  have p := h.ok
  let f (z : Rho × Pair) : St G c g :=
    ⟨update t.book rid (some { y with seen := some (z.1, Common.image (A z.1) z.2) }), t.s, update t.v rid (some z)⟩
  have go (z) (hz : z ∈ keys.support) := next (f z) z (h.next rfl (note_self h.record).symm (fun n a => update_of_ne a ..) rfl
    ⟨p.x, p.req, p.first, p.las, p.car, p.joined, p.opened, p.own, p.priv, fun _ => by simp [f],
      fun w a => Option.some.inj ((update_self rid _ t.v).symm.trans a) ▸ hz, p.live, p.passed, p.mended⟩) rfl rfl
  have split (μ : PMF (Rho × Pair)) (law : t.coord K rid = μ.bind (keyLaw K t.s rid y)) : t.mean K F = mean μ fun z => (f z).mean K F :=
    mean_split rid μ f F (fun φ => by rw [law, mean_bind]; simp only [St.coord, f, update_self, ha, Option.elim]; rfl)
      (fun z n a => coord_other (t' := f z) rfl (note_self h.record).symm (fun n a => update_of_ne a ..) a)
      fun z => dress_same (t' := f z) rfl (note_self h.record).symm fun hid => dress_some h.page h.record hid
  cases v : t.v rid with
  | some z =>
    rw [split (PMF.pure z) (by simp only [St.coord, h.page, ha, v, Option.elim, PMF.pure_bind]), mean_pure]
    simp only [Option.elim, mean_lawWith_pure]
    exact go z (p.key z v)
  | none =>
    rw [split keys (by simp only [St.coord, h.page, ha, v, Option.elim])]
    refine (mean_congr _ go).trans ?_
    simp only [keys, mean_bind, mean_map, Option.elim, mean_lawWith_sample_seq, mean_lawWith_pure]
theorem step_ask {β : Type} (ha : y.a = none) (k : Page G c g → Acts G β) (T φ) (F : G.Func → ℝ≥0∞)
    (next : ∀ (t' : St G c g) z, let y' := { y with seen := some (z.1, Common.image (A z.1) z.2) }
      At K X A t' book b rid y' R → t'.s = t.s → t'.v rid = some z →
      t'.mean K F = mean (lawWith (below L A M) (k y') ((t'.s, t'.v), T)) φ) :
    t.mean K F = mean (lawWith (below L A M) (asks rid y >>= k) ((t.s, t.v), T)) φ := by
  unfold asks
  split_ifs with u
  · rw [bind_map_left, mean_call]
    simp only [generating]
    rw [if_pos ⟨R, h.record, h.ok.joined⟩, mean_lawWith_seq]
    simp only [mean_lawWith_pure]
    refine h.step_key ha T (fun z T => mean (lawWith (below L A M)
      (k { y with seen := some (z.1, Common.image (A z.1) z.2) }) ((t.s, update t.v rid (some z)), T)) φ) F fun t' z h' s v => ?_
    rw [← s, ← v]; exact next t' z h' s (by rw [v, update_self])
  · have e := h.ok.seen ha
    cases v : t.v rid with
    | none => exact (u (by rw [e, v]; rfl)).elim
    | some z =>
      have := next t z
      rw [v] at e
      simp only [← show y.seen = some (z.1, Common.image (A z.1) z.2) from e] at this
      exact this h trivial v
theorem step_mend {β : Type} (ha : y.a = none) (hf : R.first = none) (k : Page G c g → Acts G β) (T φ) (F : G.Func → ℝ≥0∞)
    (next : ∀ (t' : St G c g) y' R', At K X A t' book b rid y' R' → t'.s = t.s.note rid R' → y'.a ≠ none →
      y'.Ties K t.s rid = y.Ties K t.s rid → y'.R.spoiled = y.R.spoiled →
      t'.mean K F = mean (lawWith (below L A M) (k y') ((t'.s, t'.v), T)) φ) :
    t.mean K F = mean (lawWith (below L A M) (mends K b rid y >>= k) ((t.s, t.v), T)) φ := by
  have kn : Setting.known (b.streams y.R.req.prog rid) = Setting.known (t.s.streams y.R.req.prog rid) := by
    rw [streams_eq (h.inv.record rid R h.record).known h.known, known_pick]
  let page (a : G.Stream) : Page G c g := ⟨y.o, { y.R with priv := R.priv }, y.seen, some a⟩
  rw [mends, bind_assoc, mean_call]
  simp only [generating, h.record]
  rw [if_pos ⟨h.ok.joined, hf⟩, mean_lawWith_seq]
  simp only [mean_lawWith_pure, bind_assoc, pure_bind, mean_lawWith_sample_seq, kn]
  refine h.step_key ha T (fun z T =>
    mean (redraw y.o z.1 (y.o.gives z.2)) fun ξ => mean (K.rest y.R.req.prog) fun κ => mean (lawWith (below L A M)
      (k (page (K.build y.R.req.prog (Setting.known (t.s.streams y.R.req.prog rid)) ξ κ)))
      ((t.s.note rid { R with spoiled := True }, update t.v rid (some z)), T)) φ) F fun t₁ z h₁ s₁ v₁ => ?_
  have p := h₁.ok
  have v₂ : t₁.v rid = some z := by rw [v₁, update_self]
  let f (a : G.Stream) : St G c g := ⟨update t₁.book rid (some (page a)), t₁.s.note rid { R with spoiled := True }, t₁.v⟩
  rw [mean_split rid (keyLaw K t₁.s rid y z) f F (fun φ => by
      simp only [St.coord, h₁.page, ha, v₂, f, page, update_self, Option.elim, mean_pure]; rfl)
      (fun a n e => coord_other (t' := f a) rfl rfl (fun _ _ => rfl) e)
      fun a => dress_same (t' := f a) rfl rfl fun hid => dress_some h₁.page h₁.record hid, ← s₁, ← v₁]
  simp only [keyLaw, mean_bind, mean_map]
  refine mean_congr _ fun ξ hξ => congrArg _ (funext fun κ => next (f _) (page _) _ (h₁.next rfl rfl (fun _ _ => rfl) rfl ?_)
    (s₁ ▸ rfl) nofun rfl rfl)
  exact ⟨p.x, p.req, p.first, p.las, p.car, p.joined, p.opened, p.own, fun _ => rfl, nofun, p.key, nofun, fun a => (a hf).elim,
    fun a e => ⟨rfl, ξ, κ, (Option.some.inj e).symm, (gave p.opened (p.key z v₂) hξ).1⟩⟩
/-- A change of what the simulator has noted in a page. -/
theorem noted {a n d e f}
    (own : ∀ p v, e p = some v → ∃ j ∈ G.plus.1, ∃ value, y.R.req.prog.role p = .input j value) (late : y.R.stage ≤ n) :
    let y' : Page G c g := { y with R := { y.R with named := a, stage := n, given := d, own := e, spoiled := f } }
    At K X A (t.set rid y') book b rid y' R ∧ (t.set rid y').coord K = t.coord K := by
  have p := h.ok
  refine ⟨h.next rfl (note_self h.record).symm (fun _ _ => rfl) rfl ⟨p.x, p.req, p.first, p.las, p.car, p.joined, p.opened, own,
    p.priv, p.seen, p.key, p.live, fun u => ⟨(p.passed u).1.trans late, (p.passed u).2⟩, p.mended⟩, funext fun m => ?_⟩
  by_cases u : m = rid
  · simp only [St.coord, St.set, u, update_self, h.page]; rfl
  · exact coord_other (t' := t.set rid _) rfl (note_self h.record).symm (fun _ _ => rfl) u
end At
variable (K) in
def tail {α : Type} (s : G.Func) (book : Book G c g) (rid : G.Dg) (r : α × Page G c g) : Acts G (α × Book G c g) :=
  (if ¬ r.2.Ties K s rid ∧ r.2.a = none then mends K s rid r.2 else pure r.2) >>= fun y => pure (r.1, update book rid (some y))
/-- The end of a call: a page with a false tie is mended. -/
theorem At.tail_step (h : At K X A t book b rid y R) {α : Type} {F F'} (hF : Agree (c := c) (g := g) (α := α) K X A F F') (T) (a : α)
    (m : y.a ≠ none → y.R.spoiled ∨ ¬ y.Ties K t.s rid) (d : R.first ≠ none → y.Ties K t.s rid) :
    t.mean K (fun s => F (a, s, T)) =
      mean (lawWith (below L A M) (tail K b book rid (a, y)) ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2) := by
  have done {t' : St G c g} {y' R'} (h' : At K X A t' book b rid y' R') (e : Settled K t'.s rid y') :
      t'.mean K (fun s => F (a, s, T)) = F' (a, update book rid (some y'), (t'.s, t'.v), T) := by
    rw [← h'.book]
    refine hF a t' T ⟨h'.inv, fun n z _ u => ?_⟩
    by_cases c : n = rid
    · subst c; rwa [Option.some.inj (u.symm.trans h'.page)]
    · exact h'.rest n z (by simpa using c) u
  rw [tail, ties_eq (h.inv.record rid R h.record).known h.known]
  split_ifs with u
  · refine h.step_mend u.2 (by_contra fun n => u.1 (d n)) _ T _ _ fun t' y' R' h' s e v _ => ?_
    rw [mean_lawWith_pure]
    exact done h' ⟨fun n => (e n).elim, fun _ => .inr (by rw [s]; exact (v ▸ u.1 :))⟩
  · rw [pure_bind, mean_lawWith_pure]
    exact done h ⟨fun e => by_contra fun n => u ⟨n, e⟩, m⟩
end ExactSeeds.Prep.Key.Sim
