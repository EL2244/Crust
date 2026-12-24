import SeedEngine.Proof.HonestPromiseReads
import SeedEngine.Proof.Layouts
import SeedEngine.Proof.Sharing
/-! The claims on the functionality alone. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s : G.Func}

/-! ## Runs on values -/
section Run
variable {P : G.Program} {h : G.Hand} {x x' : G.H → G.Priv} {named : G.Replies}

theorem run_later {p : G.Place} {r r' : ℕ} (a : P.round p ≤ r) (b : r ≤ r') : P.run h x named r' p = P.run h x named r p := by
  induction b with
  | refl => rfl
  | @step m b ih => exact (if_neg (by have : r ≤ m := b; omega)).trans ih

theorem truth_before {e e' : G.Replies} {p : G.Place} (k : P.before (P.round p) e = P.before (P.round p) e') :
    P.truth h x e p = P.truth h x e' p := by
  simp only [Program.truth, k]

theorem run_true {p : G.Place} {r : ℕ} (f : P.Formed p) (a : 1 ≤ P.round p) (b : P.round p ≤ r) :
    P.run h x named r p = P.truth h x (P.run h x named r) p := by
  obtain ⟨k, e⟩ : ∃ k, P.round p = k + 1 := ⟨P.round p - 1, by omega⟩
  rw [run_later e.le (e ▸ b)]
  refine ((if_pos e).trans (if_pos f)).trans (truth_before (funext fun p' => ?_))
  simp only [Program.before]
  split_ifs with d
  · exact (run_later (by omega) (by omega)).symm
  · rfl

theorem run_privs (k : ∀ p j v, P.role p = .input j v → j ∉ G.plus.1 → x j = x' j) (r : ℕ) :
    P.run h x named r = P.run h x' named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    simp only [Program.run, ih]
    split_ifs with a f
    · unfold Program.Formed at f
      unfold Program.truth
      split
      · next j v e => rw [k p j v e (by simpa only [e] using f)]
      all_goals rfl
    · rfl
    · rfl
end Run

theorem input_shape {P : G.Program} (sh : P.Shape X) {p j v} (r : P.role p = .input j v) :
    1 ≤ P.round p ∧ P.round p ≤ P.depth ∧ j ∈ P.preparers := by
  have := (sh.places p).1
  simp only [Program.Fitted, r] at this
  exact ⟨this.1, sh.round_depth fun ⟨_, _, _, e⟩ => (nomatch r.symm.trans e), this.2⟩

theorem run_indep (within : G.corrupt ⊆ G.plus.1) {C : G.Record} (sh : C.req.prog.Shape X) (jn : C.Joined) (t a a') :
    C.run t a = C.run t a' := run_privs (fun p j v r n => by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (jn j (sh.preparers.1 (input_shape sh r).2.2) fun c => n (within c))
  simp only [Record.privs, e, Option.getD_some]) _

/-! ## From the invariant -/

theorem Inv.passed (h : Inv X l s) {rid i out} (k : l.Passed rid i out) : ∃ C g z got a, Closed s rid C ∧
    C.first = some (g, z) ∧ C.priv i = some a ∧ out = C.result (s.streams C.req.prog rid) a rid i g got z := by
  obtain ⟨n, x, a, k1, k2⟩ := k
  obtain ⟨B, b1, -, b2, b3⟩ := h.run _ _ _ _ _ k1
  rw [h.got _ _ _ k2] at b3
  obtain ⟨C, g, z, got, c, f, e⟩ := b3
  obtain rfl := c.unique ⟨B, b1, rfl, by obtain ⟨B', d, rfl, d'⟩ := c; exact Option.some.inj (d.symm.trans b1) ▸ d'⟩
  exact ⟨_, g, z, got, a, c, f, b2, e⟩

theorem Inv.names (h : Inv X l s) {rid y} (k : l.Names X rid y) : ∃ B, s.records rid = some B ∧ B.req = y := by
  obtain ⟨i, n, x, a, k1, k2⟩ := k
  obtain ⟨B, b1, rfl, -⟩ := h.run _ _ _ _ _ k1
  exact ⟨B, b1, Option.some.inj ((h.each _ _ b1).parse.symm.trans k2)⟩

theorem Inv.closed_req (h : Inv X l s) {rid y C} (k : l.Names X rid y) (c : Closed s rid C) : C.req = y := by
  obtain ⟨B, b1, rfl⟩ := h.names k
  obtain ⟨B', d, rfl, -⟩ := c
  rw [Option.some.inj (d.symm.trans b1)]; rfl

theorem Inv.sound (h : Inv X l s) {rid C} (c : Closed s rid C) :
    Sound C (s.streams C.req.prog rid) ∧ X.parse C.x = some C.req := by
  obtain ⟨B, d, rfl, f⟩ := c
  obtain ⟨w, f⟩ := Option.isSome_iff_exists.1 f
  exact ⟨((h.each _ _ d).first w.1 w.2 f).2, (h.each _ _ d).parse⟩

theorem oneRequest : OneRequest := fun G _ X M l o rid i n x a j m x' a' k k' => by
  obtain ⟨s, h⟩ := occurs_inv o
  obtain ⟨B, b1, rfl, b2, -⟩ := h.run _ _ _ _ _ k
  obtain ⟨B', d1, rfl, d2, -⟩ := h.run _ _ _ _ _ k'
  obtain rfl := Option.some.inj (d1.symm.trans b1)
  refine ⟨((h.each _ _ b1).priv _ _ b2).1, rfl, ?_⟩
  rintro rfl
  exact ⟨h.once _ _ _ _ _ _ _ _ k k', Option.some.inj (b2.symm.trans d2)⟩

theorem allJoin : AllJoin := fun G _ X M l o rid y i out k p j t c => by
  obtain ⟨s, h⟩ := occurs_inv o
  obtain ⟨C, -, -, -, -, cl, -⟩ := h.passed p
  obtain rfl := h.closed_req k cl
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 ((h.sound cl).1.1 j t c)
  obtain ⟨B, d, rfl, -⟩ := cl
  obtain ⟨n, k⟩ := ((h.each _ _ d).priv j a e).2.2
  exact ⟨n, _, a, k⟩

theorem oneDigest : OneDigest := fun G _ X M l o rid i out rid' j out' p p' => by
  obtain ⟨s, h⟩ := occurs_inv o
  obtain ⟨C, g, z, got, a, c, f, -, rfl⟩ := h.passed p
  obtain ⟨C', g', z', got', a', c', f', -, rfl⟩ := h.passed p'
  refine ⟨fun (e : g = g') => h.uniq _ _ _ _ _ _ _ c c' f (e ▸ f'), ?_⟩
  rintro rfl
  obtain rfl := c.unique c'
  exact (Prod.mk.inj (Option.some.inj (f.symm.trans f'))).1

theorem spoilEnds : SpoilEnds := fun G _ X M l o rid i out k p => by
  obtain ⟨s, h⟩ := occurs_inv o
  obtain ⟨C, -, -, -, -, ⟨B, d, rfl, f⟩, -⟩ := h.passed p
  obtain ⟨B', d', b⟩ := h.spoil _ k
  obtain rfl := Option.some.inj (d'.symm.trans d)
  simp [strip, ((h.each _ _ d).spoiled b).1] at f

theorem sealedStays : SealedStays := fun G _ X M l o rid y k sl sp => by
  obtain ⟨s, h⟩ := occurs_inv o
  obtain ⟨B, d, rfl⟩ := h.names k
  obtain ⟨B', d', b⟩ := h.spoil _ sp
  obtain rfl := Option.some.inj (d'.symm.trans d)
  exact ((h.each _ _ d).spoiled b).2 sl

/-! ## The reading -/

/-- The run of a record, with the private values of any party that has joined as the default. -/
def runOf (B : G.Record) (t : G.Sets → G.Stream) : G.Replies := if h : ∃ a j, B.priv j = some a then B.run t h.choose else 0

/-- The reading of a state. -/
def reading (s : G.Func) : G.Reading where
  done := {rid | ∃ C, Closed s rid C}
  digest rid := (((s.records rid).bind (·.first)).map (·.1)).getD rid
  hand rid := ((s.records rid).map fun B => (strip B).hand (s.streams B.req.prog rid)).getD
    ⟨fun _ => s.hid rid, fun _ _ => none, 0, 0⟩
  run rid := ((s.records rid).map fun B => runOf (strip B) (s.streams B.req.prog rid)).getD 0
  pts rid k o := ((s.records rid).bind fun B => (B.req.prog.out k o).map fun u =>
    (G.kind k).pts.fill ((G.kind k).slot u.wire.slot) G.plus.1
      (B.req.prog.wire u.wire none ((strip B).hand (s.streams B.req.prog rid)) (runOf (strip B) (s.streams B.req.prog rid)))
      ((B.first.map (·.2)).getD 0 k o)).getD 0

theorem reading_at (within : G.corrupt ⊆ G.plus.1) (sh : ∀ x y, X.parse x = some y → y.prog.Shape X) (h : Inv X l s)
    {rid C g z j a} (c : Closed s rid C) (f : C.first = some (g, z)) (p : C.priv j = some a) :
    (reading s).digest rid = g ∧ (reading s).hand rid = C.hand (s.streams C.req.prog rid) ∧
    (reading s).run rid = C.run (s.streams C.req.prog rid) a ∧ ∀ k o u, C.req.prog.out k o = some u → (reading s).pts rid k o =
      (G.kind k).pts.fill ((G.kind k).slot u.wire.slot) G.plus.1
        (C.req.prog.wire u.wire none (C.hand (s.streams C.req.prog rid)) (C.run (s.streams C.req.prog rid) a)) (z k o) := by
  have r : runOf C (s.streams C.req.prog rid) = C.run (s.streams C.req.prog rid) a := by
    rw [runOf, dif_pos ⟨a, j, p⟩]
    exact run_indep within (sh _ _ (h.sound c).2) (h.sound c).1.1 ..
  obtain ⟨B, d, rfl, -⟩ := c
  replace f : B.first = some (g, z) := f
  rw [show (strip B).req = B.req from rfl] at r ⊢
  refine ⟨by simp [reading, d, f], by simp [reading, d], by simp [reading, d, r], fun k o u e => ?_⟩
  replace e : B.req.prog.out k o = some u := e
  simp only [reading, d, Option.bind_some, e, Option.map_some, Option.getD_some, r, f]

theorem explains (within : G.corrupt ⊆ G.plus.1) (sh : ∀ x y, X.parse x = some y → y.prog.Shape X) (h : Inv X l s)
    (rd : Reads X l s) : (reading s).Explains X l := by
  have pick : ∀ {rid y}, rid ∈ (reading s).done → l.Names X rid y → ∃ B g z, s.records rid = some B ∧ B.req = y ∧
      Closed s rid (strip B) ∧ B.first = some (g, z) := fun hd k => by
    obtain ⟨C, B, d, e, f⟩ := hd
    replace f : (strip B).first.isSome := e ▸ f
    obtain ⟨w, f'⟩ := Option.isSome_iff_exists.1 f
    exact ⟨B, w.1, w.2, d, h.closed_req (C := strip B) k ⟨B, d, rfl, f⟩, ⟨B, d, rfl, f⟩, f'⟩
  refine ⟨fun rid y i out k p => ?_, fun rid d y k t o u e => ?_, fun rid d y k => ?_, fun rid d y k t c ad r => ?_,
    fun rid d y k t n a => ?_, fun rid y k => ?_, fun i n x a rid y late r st p d => ?_⟩
  · obtain ⟨C, g, z, got, a, c, f, pr, rfl⟩ := h.passed p
    obtain rfl := h.closed_req k c
    obtain ⟨r1, r2, r3, r4⟩ := reading_at within sh h c f pr
    refine ⟨⟨C, c⟩, r1.symm, ⟨got, by rw [r3]; rfl⟩, fun t o => ?_⟩
    simp only [Record.result, Reading.value, r2, r3]
    cases e : C.req.prog.out t o with
    | none => rfl
    | some u => simp only [Option.map_some, r4 t o u e]; rfl
  · obtain ⟨B, g, z, b, rfl, c, f⟩ := pick d k
    obtain ⟨j, a, p, -⟩ := (h.sound c).1.2.2
    obtain ⟨-, r2, r3, r4⟩ := reading_at within sh h c f p
    rw [Reading.value, r2, r3, r4 t o u e]
    refine ⟨h.value_mem c .., ?_⟩
    have := (Proof.fills _ _ (G.kind t).pts _ ((G.kind t).isSlot u.wire.slot) G.plus.1
      (B.req.prog.wire u.wire none ((strip B).hand (s.streams B.req.prog rid)) ((strip B).run (s.streams B.req.prog rid) a)) (z t o)).1
    rwa [G.plus.2] at this
  · obtain ⟨B, g, z, b, rfl, c, f⟩ := pick d k
    obtain ⟨jn, dp, j, a, p, s1, s2, s3, s4⟩ := (h.sound c).1
    obtain ⟨-, r2, r3, -⟩ := reading_at within sh h c f p
    have R := h.each _ _ b
    have S := sh _ _ R.parse
    rw [r2, r3]
    refine ⟨B.privs a, fun i n x' a' k => ?_, ⟨fun t c => ⟨R.car t c, rfl⟩, R.las⟩, fun q ch => ?_, fun i t c => ?_, s1, s2, s3⟩
    · obtain ⟨B', d', -, e, -⟩ := h.run _ _ _ _ _ k
      obtain rfl := Option.some.inj (d'.symm.trans b)
      simp [Record.privs, e]
    · have ft := (S.places q).1
      refine run_true ?_ ?_ ((S.places q).2.trans dp) <;>
        rcases ch with ⟨A, φ, e⟩ | ⟨how, A, φ, e⟩ <;>
        simp only [Program.Formed, Program.Fitted, strip, e] at ft ⊢ <;> exact ft.1
    · obtain ⟨b', e⟩ := Option.isSome_iff_exists.1 (jn i t c)
      replace e : B.priv i = some b' := e
      have xi : B.privs a i = b' := by simp [Record.privs, e]
      refine ⟨xi ▸ (R.priv i b' e).2.1, fun q v r => ?_⟩
      obtain ⟨q1, q2, q3⟩ := input_shape S r
      by_cases m : i ∈ G.plus.1
      · exact (s4 q i v b' r m q3 q1 (q2.trans (Nat.le_succ _)) e c).trans (truth_pub r _ xi.symm rfl)
      · exact run_true (by simpa only [Program.Formed, strip, r] using m) q1 ((S.round_span q).trans dp)
  · obtain ⟨B, g, z, b, rfl, cl, f⟩ := pick d k
    obtain ⟨C, z', j, a, u, c', f', p', rest⟩ := (h.each _ _ b).reads t c ad r
    obtain ⟨j₀, a₀, p₀, -⟩ := (h.sound cl).1.2.2
    obtain ⟨r1, r2, r3, -⟩ := reading_at within sh h c' f' p'
    refine ⟨⟨C, c'⟩, r1, C.req, u, ?_, ?_⟩
    · obtain ⟨B', d', rfl, -⟩ := c'
      obtain ⟨n, k⟩ := ((h.each _ _ d').priv j a p').2.2
      exact ⟨j, n, _, a, k, (h.each _ _ d').parse⟩
    · rw [Reading.value, r2, r3, (reading_at within sh h cl f p₀).2.1]
      exact rest
  · obtain ⟨B, g, z, b, rfl, cl, f⟩ := pick d k
    obtain ⟨j₀, a₀, p₀, -⟩ := (h.sound cl).1.2.2
    rw [(reading_at within sh h cl f p₀).2.1]
    exact (h.each _ _ b).needs t n a
  · obtain ⟨B, b, rfl⟩ := h.names k
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (h.each _ _ b).known
    refine ⟨w, rd.fixed.symm.trans e, fun U ne => ?_⟩
    simp [reading, b, Record.hand, Func.streams, Setting.pick, ne, e]
  · obtain ⟨⟨P, g⟩, e1, e2, rfl⟩ := rd.peek i n late r d
    obtain ⟨x', a', B, s1, b, rfl⟩ := rd.went _ _ _ e1
    obtain rfl := rd.one _ _ _ _ _ _ _ _ st s1
    obtain ⟨B', b', rfl⟩ := h.names ⟨i, n, x, a, st, p⟩
    obtain rfl := Option.some.inj (b.symm.trans b')
    exact ⟨e2, by simp [reading, b', Record.hand]⟩

theorem computes : Computes := fun _ _ within _ _ sh _ o =>
  let ⟨_, h, rd⟩ := occurs_reads o
  ⟨_, explains within sh h rd⟩

theorem oneSharing : OneSharing := fun G _ within X M sh l o rid y k => by
  obtain ⟨R, h⟩ := computes G within X M sh l o
  refine ⟨fun t n u e => ?_, fun i out j out' p p' q tq => ?_⟩
  · by_cases d : rid ∈ R.done
    · exact ⟨_, (h.shares rid d y k t n u e).1, _, (h.shares rid d y k t n u e).2,
        fun i out p => by rw [(h.results rid y i out k p).2.2.2, e]; rfl⟩
    · exact ⟨0, zero_mem _, _, Points.Shares.zero .., fun i out p => absurd (h.results rid y i out k p).1 d⟩
  · obtain ⟨got, a⟩ := (h.results rid y i out k p).2.2.1
    obtain ⟨got', a'⟩ := (h.results rid y j out' k p').2.2.1
    rw [a, a']
    unfold Program.target at tq
    unfold Program.showing
    split
    · rfl
    · next e => simp [e] at tq
    · rfl

end SeedEngine.Proof.Promise
