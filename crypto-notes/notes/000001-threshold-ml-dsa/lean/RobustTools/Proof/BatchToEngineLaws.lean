import RobustTools.Proof.BatchToEngineFront
import RobustTools.Proof.BatchToFacts
import RobustTools.Proof.EntriesForm
/-! Runs of single calls on both sides, the second calls for a tree, and the split of an entry. -/
noncomputable section
namespace RobustTools.Proof.Batch.Engine
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}

variable (E) in
def hostL : (c : G.Hash ⊕ E.Hash) → Tb G × Tb₁ E → PMF (Two (Setting.Hash.Ans G) (fun _ => G.Dg) c × Tb G × Tb₁ E) :=
  (E.beside G.oracle).answer
def hashL (z : G.Hash) : Prog (G.Hash ⊕ E.Hash) (Two (Setting.Hash.Ans G) fun _ => G.Dg) (Setting.Hash.Ans G z) :=
  call (R := Two (Setting.Hash.Ans G) fun _ : E.Hash => G.Dg) (.inl z)
def hashL' (z : E.Hash) : Prog (G.Hash ⊕ E.Hash) (Two (Setting.Hash.Ans G) fun _ => G.Dg) G.Dg :=
  call (R := Two (Setting.Hash.Ans G) fun _ => G.Dg) (.inr z)
/-- A program over the hash of the engine, on the tape. -/
abbrev taped (X : G.Profile) (p : Prog G.Hash (Setting.Hash.Ans G) α) (T : Tape G) : PMF (α × Tape G) := lawWith (tape X) (lift p) T

theorem left_law (p : Prog G.Hash (Setting.Hash.Ans G) α) (T : Tape G) (U : Tb₁ E) :
    lawWith (hostL E) (p.via hashL) (T.tab, U) = (taped X p T).map fun r => (r.1, r.2.tab, U) := by
  have := lawWith_abs (h := ro (Setting.Hash.law G)) (fun T => (T, U)) (h' := fun z s => lawWith (hostL E) (hashL z) s)
    (fun z s => by rw [hashL, lawWith_call]; rfl) p T.tab
  rw [lawWith_via, ← this, ← ToIdeal.low_lift, ← ToIdeal.tape_low (X := X), PMF.map_comp]; rfl

theorem up_law (c : Plus G) (s : RS G) (U : Tb₁ E) :
    lawWith (below X M) (up₁ c) (s, U) = (plusReal E.entry X M c s).map fun r => (r.1, r.2, U) := by
  rw [up₁, lawWith_call]; rfl
theorem up_seq (c : Plus G) (f : c.Ans → Prog (Ask₁ E) (Ans₁ E) β) (s : RS G) (U : Tb₁ E) :
    lawWith (below X M) (up₁ c >>= f) (s, U) = (plusReal E.entry X M c s).bind fun r => lawWith (below X M) (f r.1) (r.2, U) := by
  rw [lawWith_seq, up_law, PMF.bind_map]; rfl
theorem peek_seq (f : G.Real → Prog (Ask₁ E) (Ans₁ E) β) (s : RS G) (U : Tb₁ E) :
    lawWith (below X M) (peek₁ >>= f) (s, U) = lawWith (below X M) (f s.1.1) (s, U) := by
  rw [peek₁, lawWith_call_seq]
  simp only [below, Lock.beside, peeked, PMF.pure_map, PMF.pure_bind]

theorem right_law (p : Prog G.Hash (Setting.Hash.Ans G) α) (s : G.Real) (T : Tape G) (a : Aux G) (U : Tb₁ E) :
    lawWith (below X M) (p.via fun z => up₁ (.hash z)) (((s, T), a), U) = (taped X p T).map fun r => (r.1, ((s, r.2), a), U) := by
  have := lawWith_abs (h := fun z T => lawWith (tape X) (call (Low.hash z)) T) (fun T => (((s, T), a), U))
    (h' := fun z t => lawWith (below (E := E) X M) (up₁ (.hash z)) t) (fun z T => by
      rw [up_law, plusReal, real_eq (c := .hash z) (fun _ h => nomatch h) (fun _ h => nomatch h), engine, onTape_map, lift_call, PMF.map_comp, PMF.map_comp]; rfl) p T
  rw [lawWith_via, ← this, taped, lift, lawWith_via]

theorem fresh_law (y : Lay E) (s : RS G) (U : Tb₁ E) : lawWith (below X M) (fresh up₁ y) (s, U) =
    .pure (({ y.1 with base := { y.1.base with runs := mirrors s.1.1 } }, y.2 ∨ ¬ Sane X M s.1), s, U) := by
  obtain ⟨s, a⟩ := s
  rw [fresh, up_seq, plusReal, PMF.pure_bind, up_seq, plusReal, PMF.pure_bind]; rfl

/-! ## Trees -/

theorem regrow {g : G.Dg} {j : G.H} {part : ℕ → G.K.Λ × G.K.Λ} {n d z} {T : Tape G} (w : Grown T.tab g j part n d z) :
    ∀ r ∈ (taped X (grow call g j (fun k _ => pure (part k)) n) T).support, r.2.tab = T.tab ∧ r.1.1 = d := by
  induction w with
  | zero => intro r hr; obtain rfl := mem_lift_pure.1 hr; exact ⟨rfl, rfl⟩
  | succ _ t ih =>
    intro r hr
    rw [taped, grow, mem_lift_bind] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [pure_bind, mem_lift_bind] at hr
    obtain ⟨a, ha, hr⟩ := hr
    obtain rfl := mem_lift_pure.1 hr
    obtain ⟨e, e'⟩ := ih y hy
    rw [lift_call, lawWith_call] at ha
    obtain ⟨k, k'⟩ := mem_tape_hash ha
    have := k' _ (by rw [e, e']; exact t)
    refine ⟨?_, congrArg Prod.fst this⟩
    rw [k]
    show update y.2.tab _ _ = _
    rw [this, e, e']
    exact update_eq_self_iff.2 t.symm

theorem part_coins (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) {z z' : ℕ → G.K.Λ} {k : ℕ} (e : ∀ a < k, z a = z' a) :
    (L.message t j y z).part j k = (L.message t j y z').part j k := by
  unfold Msg.part
  split_ifs with hk
  · simp only [Live.message, Program.listed]
    rw [SeedEngine.Proof.TreeAt.after_congr (p' := 0) (z' := z') _ _ (fun _ _ => rfl) e]
  · rfl

/-- After a message with a tree, the table holds its calls. -/
theorem sent_grown {L : G.Live} {t : G.Table} {j : G.H} {y : G.Entry} {T : Tape G} {r} (hr : r ∈ (taped X (L.send X t j y) T).support) :
    (L.view.len < L.req.prog.last → ∃ m, r.1 = (.round m, { L with sent := m }) ∧ (L.view.len + 1 = L.req.prog.tied + 4 ∧ j ∈ L.req.prog.dealers →
      ∃ d z, Grown r.2.tab L.view.now j (m.part j) (parts (L.req.prog.layers j)) d z)) ∧
    (¬ L.view.len < L.req.prog.last → (∃ m, r.1 = (.verdict m, L)) ∧ r.2 = T) := by
  unfold taped Live.send at hr
  dsimp only at hr
  refine ⟨fun lt => ?_, fun lt => ?_⟩
  · rw [if_pos lt] at hr
    split_ifs at hr with c
    · rw [bind_map_left, mem_lift_bind] at hr
      obtain ⟨w, hw, hr⟩ := hr
      obtain rfl := mem_lift_pure.1 hr
      obtain ⟨a, b, -⟩ := mem_grow_pure hw
      exact ⟨_, rfl, fun _ => ⟨_, _, a.congr fun i hi => let ⟨z', e, e'⟩ := b i hi; e'.trans (part_coins L t j y e)⟩⟩
    · rw [pure_bind] at hr
      obtain rfl := mem_lift_pure.1 hr
      exact ⟨_, rfl, fun q => absurd q c⟩
  · rw [if_neg lt] at hr
    obtain rfl := mem_lift_pure.1 hr
    exact ⟨⟨_, rfl⟩, rfl⟩

/-- The second calls leave the table as it is. -/
theorem keep_law (i : G.H) (sim : E.Sim) (o : Option (G.View × Option G.Msg)) (P : G.Program) (s : G.Real) (T : Tape G) (a : Aux G) (U : Tb₁ E)
    (h : ∀ v m, o = some (v, some m) → v.len + 1 = P.tied + 4 ∧ i ∈ P.dealers → ∃ d z, Grown T.tab v.now i (m.part i) (parts (P.layers i)) d z) :
    ∀ r ∈ (lawWith (below X M) (keep up₁ i sim o P) (((s, T), a), U)).support,
      (∃ said, r.1 = { sim with said := said }) ∧ ∃ T', r.2 = (((s, T'), a), U) ∧ T'.tab = T.tab := by
  intro r hr
  rcases o with _ | ⟨v, _ | m⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨_, rfl⟩, _, rfl, rfl⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨_, rfl⟩, _, rfl, rfl⟩
  rw [keep, mem_lawWith_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  refine ⟨⟨_, rfl⟩, ?_⟩
  split_ifs at hz with c
  · rw [mem_lawWith_map, grow_pure, right_law] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain ⟨d, z, g⟩ := h v m rfl c
    exact ⟨_, rfl, (regrow g w hw).1⟩
  · obtain rfl := mem_lawWith_pure.1 hz; exact ⟨_, rfl, rfl⟩

/-! ## Entries -/

/-- The table of tallies holds the hidden words and the hidden pieces of blinds. -/
def Fits (k : E.Marks) (w : E.tallies.Table) : Prop := w.1 = k.1 ∧ ∀ n, w.2 (n, true) = k.2 n G.plus

theorem pick_mix (hid known : E.Marks) (rid : G.Dg) :
    Setting.pick (hid.2 rid G.plus) ((Marks.mix 0 known).2 rid) = (hid.mix known).2 rid := by
  funext U; simp only [Marks.mix, Setting.pick]; split_ifs <;> rfl

theorem entry_split {hid : E.Marks} {w : E.tallies.Table} (fit : Fits hid w) (known : E.Marks) (check : Bool) (P : G.Program) (v : G.View)
    (W : G.World) (i : G.H) : entryOf X check P v W (hid.mix known) i =
    Tallying.real w (.enter (tag check v) i (frame X check P v) ⟨entryOf X check P v W (Marks.mix 0 known) i, fun c a => if check then
      ∑ b, weights (G.ring c).pts (G.ring c).slot P.preparers (some i) b *
        ((G.ring c).pts.phi ((G.ring c).slot b) G.plus.1 ((G.ring c).pts.x i) * P.tested c (some i) W v.seen a b) else 0⟩) := by
  funext c
  simp only [Tallying.real, entryOf]
  have word' : word (E.tallies.slots c) P.preparers {()} ((hid.mix known).1 (tag check v) c) i =
      word (E.tallies.slots c) P.preparers {()} ((Marks.mix 0 known).1 (tag check v) c) i +
      word (E.tallies.slots c) P.preparers {()} (only (holding G.f G.corrupt) (w.1 (tag check v) c)) i := by
    rw [← Word.word_add, fit.1]
    congr 1
    funext U
    by_cases q : G.corrupt ⊆ U.1 <;> simp [Marks.mix, only, holding, q]
  have point (a : G.Tested) (b : G.σ) : (G.ring c).pts.point ((G.ring c).slot b) (fun U => (hid.mix known).2 v.rid U c a) i =
      (G.ring c).pts.point ((G.ring c).slot b) (fun U => (Marks.mix 0 known).2 v.rid U c a) i +
      hid.2 v.rid G.plus c a * (G.ring c).pts.phi ((G.ring c).slot b) G.plus.1 ((G.ring c).pts.x i) := by
    rw [Entries.point_split _ _ G.plus]
    congr 2
    · funext U
      by_cases q : U = G.plus
      · subst q; simp [Marks.mix, Setting.pick]
      · simp [Marks.mix, Setting.pick, q]
    · simp [Marks.mix, Setting.pick]
  split_ifs with hc ch
  · subst ch
    have : w.2 (frame (E := E) X true P v).blind = hid.2 v.rid G.plus := fit.2 _
    simp only [word', this, Program.blinded, SeedEngine.Points.at, point, add_mul, sum_add_distrib, mul_add, mul_sum]
    rw [sum_comm (s := (univ : Finset G.Tested))]
    have e (x y z u : (G.ring c).Λ) : x * (y * z * u) = y * (x * (z * u)) := by ring
    simp only [e, frame]
    ring
  · simp only [word', mul_zero, sum_const_zero, mul_add, frame]
    ring
  · rfl

end RobustTools.Proof.Batch.Engine
