import MoulinTables.Proof.Two.Wire.Ends.Real.Ahead

/-! # The game in two rounds is the caller beside the real board, until the board breaks -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Relay (both byG mean_aside fixed_true spent_zero)
open MoulinTables.Wire.Ends.Real (both_bind both_map law_hashes)
open scoped ENNReal

section Upto
variable {X α σ τ : Type} {A : X → Type} {h : (x : X) → σ → PMF (A x × σ)} {h' : (x : X) → τ → PMF (A x × τ)} {Bad : τ → Prop}
theorem stays (keep : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (D : Prog X A α) (t : τ) (b : Bad t) :
    ∀ r ∈ (lawWith h' D t).support, Bad r.2 := by
  induction D generalizing t with
  | ret a => intro r e; rw [(PMF.mem_support_pure_iff ..).1 e]; exact b
  | draw l k ih => intro r e; obtain ⟨y, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih y t b r e
  | ask x k ih => intro r e; obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih y.1 y.2 (keep x t b y hy) r e
/-- Two hosts agree until the second is in a state that lasts and that wins. -/
theorem upto {I : σ → τ → Prop} (step : ∀ x s t, I s t → Coupled (fun a b => a.1 = b.1 ∧ I a.2 b.2 ∨ Bad b.2) 1 0 (h x s) (h' x t))
    (keep : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (same : ∀ a s t, I s t → F (a, s) ≤ F' (a, t)) (wins : ∀ r, Bad r.2 → 1 ≤ F' r) (D : Prog X A α) (s : σ) (t : τ) (i : I s t) :
    mean (lawWith h D s) F ≤ mean (lawWith h' D t) F' := by
  have le (D : Prog X A α) (s) : mean (lawWith h D s) F ≤ 1 := (mean_mono _ fun r _ => one r).trans_eq (mean_const _ _)
  induction D generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using same a s t i
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun y _ => ih y s t i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have := step x s t i (fun r => mean (lawWith h (k r.1) r.2) F) (fun r => mean (lawWith h' (k r.1) r.2) F') (fun r => le _ _)
      fun a b e => e.elim (fun e => e.1 ▸ ih a.1 a.2 b.2 e.2) fun e =>
        (le _ _).trans ((mean_const _ _).symm.trans_le (mean_mono _ fun r hr => wins r (stays keep _ _ e r hr)))
    rwa [one_mul, add_zero] at this
end Upto

variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)
def boardHost (h : Host R) : (x : Bytes ⊕ Post R) → Board R → Code' R (Two (fun _ => Out) Post.Reply x × Board R)
  | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, B => h x B
/-- What answers the calls of the caller. -/
def below := under (low (R := R) g) (boardHost (realBoard C C'))
def above := under (below (R := R) g C C') (outerHost C C' Q key)
theorem below_hash (z : Bytes) (t : Board R × Low R) : lawWith (below g C C') (post (.inl z)) t = .pure (g z, t) := by
  simp only [post, lawWith_call, below, under, boardHost, lawWith_map, low_hash, PMF.pure_map]
theorem below_ran {α : Type} (d : Code p α) (V) (t : Board R × Low R) :
    lawWith (below g C C') (d.serve (early (fun z => post (.inl z)) key) V) t = (ran g key d V).map (·, t) := by
  rw [ran_eq, law_early g key (below_hash g C C')]
/-- The notes after a message. -/
def joined (B : Board R) (j : p.Party) (l : Label p) : Notes R := { B.toNotes with who := update B.who l (insert j (B.who l)) }
theorem below_send {j l J} {B : Board R} (h : B.Allows C (.send j l J)) (w : ¬ B.broken) (t : Low R) :
    lawWith (below g C C') (post (.inr (.send j l J))) (B, t) =
      (lawWith (low g) (send C C' J.setting J.values (J.noise j) j l) t).map fun u => (u.1, B.note C (joined B j l) j l J, u.2) := by
  simp only [post, lawWith_call, below, under, boardHost, realBoard, board, if_pos (And.intro h w), lawWith_map, PMF.map_comp]
  rfl
theorem below_refused {x : Post R} {B : Board R} (h : ¬ (B.Allows C x ∧ ¬ B.broken)) (t : Low R) :
    below g C C' (.inr x) (B, t) = .pure (x.refuse, { B with broken := True }, t) := by
  simp only [below, under, boardHost, realBoard, board, if_neg h, lawWith_pure, PMF.pure_map]
theorem note_set (B : Board R) (M j l J) : (B.note C M j l J).set = M.set := by cases l <;> rfl
/-- A broken board stays broken. -/
theorem above_broken (x : Bytes ⊕ Move R) (t : State R × Board R × Low R) (b : t.2.1.broken) :
    ∀ r ∈ (above g C C' Q key x t).support, r.2.2.1.broken := by
  intro r e
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  refine stays (Bad := fun u : Board R × Low R => u.1.broken) (fun y u b r e => ?_) _ _ b w hw
  rcases y with z | y
  · have := below_hash g C C' z u
    rw [post, lawWith_call] at this
    rw [this] at e; rw [(PMF.mem_support_pure_iff ..).1 e]; exact b
  · rw [below_refused g C C' (B := u.1) (fun h => h.2 b) u.2] at e
    rw [(PMF.mem_support_pure_iff ..).1 e]; trivial

def Rel (u : (Both R × Low R) × Noises p) (s : State R × Board R × Low R) : Prop :=
  u = (((s.1.desk, s.1.vault), s.2.2), s.1.noise) ∧ Inv C g key s.1 s.2.1 ∧ s.2.1.set = fun _ => none
variable {g C C' Q key}
theorem step (K : Keeps (R := R) C C' Q g key) (x : Bytes ⊕ Move R) (u s) (h : Rel g C key u s) :
    Coupled (fun a b => a.1 = b.1 ∧ Rel g C key a.2 b.2 ∨ b.2.2.1.broken) 1 0 (hostBy g C C' Q key (soon C C') x u) (above g C C' Q key x s) := by
  obtain ⟨s, B, t⟩ := s
  obtain ⟨rfl, i, z⟩ := h
  dsimp only at i z
  have wh : ¬ B.broken := i.2.whole
  rcases x with x | x
  · simp only [hostBy, plain, above, under, wireHost, outerHost, lawWith_map, lawWith_call, low_hash, below_hash, PMF.pure_map]
    erw [below_hash]
    simp only [PMF.pure_map]
    exact .pure (.inl ⟨rfl, rfl, i, z⟩)
  cases x with
  | hash y =>
    simp only [hostBy, plain, above, under, wireHost, outerHost, move, outerMove, post, lawWith_map, lawWith_call, below, boardHost, realBoard,
      board, Board.Allows, wh, not_false_eq_true, and_self, if_true, z, Option.elim, PMF.map_comp]
    exact both_map _ fun a => .inl ⟨rfl, rfl, i, z⟩
  | commit j a =>
    simp only [hostBy, commitBy, above, under, outerHost, outerMove]
    split
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure (.inl ⟨rfl, rfl, i, z⟩)
    rename_i w
    rw [lawWith_seq, below_ran, PMF.bind_map, PMF.map_bind]
    refine both_bind _ fun o ho => ?_
    simp only [comp_apply]
    split
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure (.inl ⟨rfl, rfl, i, z⟩)
    rename_i ha
    have one (y) (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z) :
        Coupled (fun (a : Option (Message R) × _) (b : Option (Message R) × _) => a.1 = b.1 ∧ Rel g C key a.2 b.2 ∨ b.2.2.1.broken) 1 0
        ((lawWith (low g) (send C C' (s.desk.setting []) (values key s.vault) (y a j) j (.commit a)) t).map fun u =>
          (some ⟨.commit a, u.1⟩, (({ s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, s.vault), u.2), y))
        ((lawWith (below g C C') (do
          let u ← post (.inr (.send j (.commit a) (commitJob key s.desk s.vault (y a) a)))
          pure (some (⟨.commit a, u⟩ : Message R), ({ s with
            desk := { s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, noise := y } : State R))) (B, t)).map
          fun r => (r.1.1, r.1.2, r.2)) := by
      obtain ⟨al, next⟩ := K.commit s B j a i w o ho ha y hy
      have e := send_commit C C' key s.desk s.vault (y a) j a
      rw [bind_pure_comp, lawWith_map, below_send g C C' al wh, PMF.map_comp, PMF.map_comp, ← e]
      exact both_map _ fun u => .inl ⟨rfl, rfl, next _ rfl, z⟩
    rw [soon]
    split
    · rw [PMF.pure_map, PMF.pure_bind, pure_bind]; exact one _ (.inl rfl)
    · rename_i n
      rw [PMF.map_comp, PMF.bind_map, bind_map_left, lawWith_sample_seq, PMF.map_bind]
      exact both_bind _ fun v _ => one _ (.inr ⟨n, v, rfl⟩)
  | «show» j n k c =>
    simp only [hostBy, plain, above, under, wireHost, outerHost, move, outerMove]
    cases e : s.desk.sentAt j n k with
    | none => simp only [Option.elim, lawWith_pure, PMF.pure_map]; exact .pure (.inl ⟨rfl, rfl, i, z⟩)
    | some a =>
      obtain ⟨al, named, next⟩ := K.shows s B j n k a i e
      have sh : lawWith (below g C C') (post (.inr (.show j a c))) (B, t) = (lawWith (low g) (hidden a) t).map
          fun r => (c = (s.desk.at' (some (.attempt a))).bunch C C' r.1 a j true, B, r.2) := by
        simp only [post, lawWith_call, below, under, boardHost, realBoard, board, if_pos (And.intro (al c) wh), lawWith_map, PMF.map_comp,
          named, and_true]
        rfl
      simp only [Option.elim]
      rw [lawWith_seq, lawWith_seq]
      erw [sh]
      rw [PMF.bind_map, PMF.map_comp, PMF.map_bind, PMF.map_bind]
      refine both_bind _ fun r _ => ?_
      simp only [comp_apply]
      split
      · rw [lawWith_map, lawWith_map, law_beside, below_ran]
        simp only [PMF.map_comp]
        exact both_bind _ fun o ho => .pure (.inl ⟨rfl, rfl, next o ho, z⟩)
      · simp only [lawWith_pure, PMF.pure_map]; exact .pure (.inl ⟨rfl, rfl, i, z⟩)
  | call x named =>
    simp only [hostBy, plain, above, under, wireHost, outerHost, move, outerMove]
    split
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure (.inl ⟨rfl, rfl, i, z⟩)
    rename_i ad
    rw [lawWith_seq, lawWith_seq, law_beside, below_ran, PMF.bind_map, PMF.bind_map, PMF.map_comp, PMF.map_bind, PMF.map_bind]
    refine both_bind _ fun o ho => ?_
    have c := K.call s B x named i ad o ho
    have nl : ∀ j l, (s.desk.note named o.1.2 x o.1.1).2 = some (j, l) → ∀ a, l ≠ .commit a := by
      unfold Desk.note
      split
      · nofun
      · rintro _ _ ⟨⟩; nofun
      · intro _ _ e; obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e; cases e; nofun
      · nofun
    simp only [comp_apply] at c ⊢
    generalize s.desk.note named o.1.2 x o.1.1 = m at c nl
    obtain ⟨W, _ | ⟨j, l⟩⟩ := m
    · simp only [Option.elim, lawWith_pure, PMF.pure_map]; exact .pure (.inl ⟨rfl, rfl, c, z⟩)
    · simp only [Option.elim]
      rw [lawWith_seq, lawWith_seq, law_beside, below_ran, PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine both_bind _ fun d hd => ?_
      obtain ⟨-, -, next⟩ := c d hd
      simp only [comp_apply, lawWith_map]
      by_cases al : B.Allows C (.send j l (jobOf key W d.2 s.noise d.1 l))
      · have e : send C C' (jobOf key W d.2 s.noise d.1 l).setting (jobOf key W d.2 s.noise d.1 l).values
            ((jobOf key W d.2 s.noise d.1 l).noise j) j l = send C C' (W.setting d.1) (values key d.2) 0 j l := by
          cases l with
          | commit a => exact (nl _ _ rfl a rfl).elim
          | list l => exact send_list C C' key W d.2 j l d.1
          | step v => exact send_step C C' key W d.2 j v d.1 al.2.2.2.2.2.2.2.2.2.1
        simp only [below_send g C C' al wh, e, PMF.map_comp]
        exact both_map _ fun u => .inl ⟨rfl, rfl, next _ rfl, (note_set ..).trans z⟩
      · rw [post, lawWith_call, below_refused g C C' (fun h => al h.1), PMF.pure_map, PMF.pure_map]
        intro F F' one e
        rw [mean_pure, one_mul, add_zero]
        exact (mean_mono _ fun a _ => e a _ (.inr trivial)).trans_eq (mean_const _ _)

/-! ## The two games under a fixed function -/
variable (g C C' Q key)
/-- The last test. -/
def won (a : Bytes × Sig) (B : Book p) : P Prop := (fun b => b ∧ B.key ≠ none ∧ a.1 ∉ B.signed) <$> accepts call 55 key.pub.pk a.1 a.2
/-- The chance that the last test passes or `w` holds. -/
def last (a : Bytes × Sig) (B : Book p) (w : Prop) : ℝ≥0∞ := mean (fixed (V := fun _ => Out) g (won key a B)) fun b => ind (b ∨ w)
theorem left (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (game C C' Q A) True =
    mean (ideal Stock.key) fun key => mean (lawWith (plain g C C' Q key) A (({}, {}), fun _ => none, ())) fun r =>
      last g key r.1 r.2.1.1.book False := by
  have e : game C C' Q A = (do
      let key ← sample (ideal Stock.key); let r ← aside Table.law (A.serve (wireHost C C' Q key) ({}, {})); won key r.1 r.2.1.book) := by
    unfold game
    refine congrArg _ (funext fun key => congrArg₂ _ (by congr 2) (funext fun r => ?_))
    rw [won, ← bind_pure_comp]
  rw [fixed_true, e, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_aside]
  refine (mean_lawWith_serve (low g) (wireHost C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  simp only [last, or_false]
  rw [mean_ind_true, fixed_true]
theorem right (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (run (realBoard C C') (outer C C' Q A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (above g C C' Q key) A ({}, {}, fun _ => none, ())) fun r =>
      last g key r.1 r.2.1.desk.book r.2.2.1.broken := by
  have e : run (realBoard C C') (outer C C' Q A) =
      (fun r => r.1 ∨ r.2.broken) <$> aside Table.law ((outer C C' Q A).serve (boardHost (realBoard C C')) {}) := by
    unfold run; congr 3
  have o : outer C C' Q A = (do
      let key ← sample (ideal Stock.key); let r ← A.serve (outerHost C C' Q key) {}; (won key r.1 r.2.desk.book).via fun z => post (.inl z)) := by
    unfold outer
    refine congrArg _ (funext fun key => congrArg _ (funext fun r => ?_))
    simp only [won, via_map, via_accepts', via_call, bind_pure_comp]
  rw [fixed_true, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, o, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq]
  refine (mean_lawWith_serve (below g C C') (outerHost C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  refine (congrArg (mean · _) (law_hashes g (below_hash g C C') _ _)).trans ?_
  rw [mean_map, last]

theorem _root_.MoulinTables.Two.Wire.Ends.partReal (keeps : PartKeeps) : PartReal := fun p R C C' Q ε A _ hR _ _ => by
  have h := Whole.lift (fun _ : Bytes => unif Out) (game C C' Q A) (run (realBoard C C') (outer C C' Q A))
    (pure False) (pure False) 1 0 fun g => by
    simp only [fixed_false, add_zero, one_mul, Real.left, Real.right]
    refine mean_mono _ fun key _ => ?_
    have K := keeps p R C C' Q g key
    rw [Real.plain_soon hR K A _ fun r => Real.last g key r.1 r.2.1.book False]
    refine Real.upto (I := Real.Rel g C key) (Bad := fun t => t.2.1.broken) (Real.step K) (Real.above_broken g C C' Q key)
      (fun r => (mean_mono _ fun b _ => ind_le_one _).trans_eq (mean_const _ _)) (fun a s t i => ?_) (fun r b => ?_) A _ _ ⟨rfl, K.first, rfl⟩
    · simp only [i.1, i.2.1.2.whole]; exact le_rfl
    · simp only [Real.last, b, or_true, ind_pos trivial, mean_const, le_refl]
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero, one_mul] at h
  simp only [← Ladder.law_eq_lazy] at h
  exact ENNReal.toReal_mono (law_top _) h

end MoulinTables.Two.Wire.Ends.Real
