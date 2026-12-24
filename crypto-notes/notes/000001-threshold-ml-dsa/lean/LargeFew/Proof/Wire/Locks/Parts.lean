import LargeFew.Proof.Wire.Locks.Swap

/-! # The streams of an attempt in a cell of their own -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Signer) {α : Type}

def piece (o : Which R) (r : p.Helper → p.Signer → Rows R) : Piece p := o.elim (fun a l k => r a l (.s₁ k)) fun z a l => r a l (.noise z.1 z.2)
def glue (S N : Piece p) (l : p.Signer) (a : p.Helper) : Rows R
  | .s₁ k => S a l k | .noise .. => N a l
  | .u .. | .keyU .. | .gram _ | .keyGram .. | .rho _ | .key _ | .screen _ | .keyRho _ | .factor .. | .factorScreen .. | .screen₂ _ | .keyBit ..
  | .factor₂ .. | .factorScreen₂ .. => 0
variable (R) in
/-- The group and slot of position i. -/
def place (v : View p) (i : ℕ) : Which R :=
  let a := (v.list.at i).attempt.unpair.2.unpair; let o := (v.list.at i).kit.unpair.2.unpair.1
  if h : a.1 < p.most ∧ o < p.most ∧ a.2 < R.κ then some (⟨_, h.1⟩, ⟨_, h.2.2⟩) else none
def byParts : Shares R := fun v i _ Z => do
  let S : Piece p ← cell (.part v.list.coin.1 none); let N : Piece p ← cell (.part v.list.coin.1 (place R v i))
  pure (shared Cs v Z fun l => response (weigh v.list.coin.1 C (glue (R := R) S N l)) v i)
def split : (c : Cell R) → OnC R c.Val | .part x o => piece o <$> cell (.table (.streams x)) | c => cell c
variable {C Cs}
theorem response_glue (x : p.Req) (r : p.Helper → p.Signer → Rows R) (v : View p) (i l) :
    response (weigh x C (glue (R := R) (piece none r) (piece (place R v i) r) l)) v i = response (weigh x C (r · l)) v i := by
  unfold response atPlace place
  dsimp only
  split_ifs <;> rfl
theorem blur_twice {β : Type} (c : Cell R) (f : c.Val → c.Val → OnC R β) : Blur Cell.law (cell c >>= fun a => cell c >>= f a) (cell c >>= fun a => f a a) := by
  intro γ k T
  simp only [bind_assoc, Blur.lazy_seq, cell, lawWith_call]
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  refine mean_congr _ fun r hr => ?_
  rw [ro_some _ (LargeTables.Wire.Swap.ro_read hr).1, PMF.pure_bind]
theorem blur_parts (v i j Z) : Blur Cell.law ((byParts (R := R) C Cs v i j Z).via split) (byStreams C Cs v i j Z) := by
  have := blur_twice (.table (.streams v.list.coin.1)) fun (a b : p.Helper → p.Signer → Rows R) =>
    pure (shared Cs v Z fun l => response (weigh v.list.coin.1 C (glue (R := R) (piece none a) (piece (place R v i) b) l)) v i)
  simp only [response_glue] at this
  exact this
theorem blur_fold {β γ : Type} {f f' : β → γ → OnC R β} (h : ∀ b c, Blur Cell.law (f b c) (f' b c)) (l : List γ) (b : β) :
    Blur Cell.law (l.foldlM f b) (l.foldlM f' b) := by
  induction l generalizing b with
  | nil => exact .refl _
  | cons c l ih => exact (h b c).bind ih
theorem blur_board (second) {mid mid' : Mid R} {sh sh' : Shares R} (hm : ∀ M v, Blur Cell.law (mid M v) (mid' M v))
    (hs : ∀ v i j Z, Blur Cell.law (sh v i j Z) (sh' v i j Z)) (x s) : Blur Cell.law (board C Cs second mid sh x s) (board C Cs second mid' sh' x s) := by
  cases x with
  | step j v y d =>
    refine Blur.left ?_ _
    cases d with
    | none => exact .refl _
    | some d =>
      refine Blur.left (Blur.right _ fun f => (hm _ _).bind fun _ => Blur.right _ fun _ => Blur.right _ fun _ => Blur.right _ fun _ =>
        Blur.left (blur_fold (fun M i => ?_) _ _) _) _
      cases (d.2 i).join
      exacts [.refl _, Blur.left (hs _ _ _ _) _]
  | _ => exact .refl _
theorem via_split {q : OnC R α} (h : Reads (fun c => ∀ x o, c ≠ .part x o) q) : q.via split = q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask c k ih =>
    have e : split c = cell c := by cases c <;> first | rfl | exact (h.1 _ _ rfl).elim
    show split c >>= _ = _
    rw [e]; exact congrArg (Prog.ask c) (funext fun b => ih b (h.2 b))
theorem reads_table (q : Bare R α) {A : Cell R → Prop} (h : ∀ z, A (.table z)) : Reads A (onC q) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => rcases z with z | z; exacts [z.elim, ⟨h z, ih⟩]
theorem split_onC (q : Bare R α) : (onC q).via split = onC q := via_split (reads_table q fun _ _ _ => nofun)
theorem reads_mono {A A' : Cell R → Prop} (i : ∀ z, A z → A' z) {q : OnC R α} (h : Reads A q) : Reads A' q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨i z h.1, fun v => ih v (h.2 v)⟩
/-- The cells that hold no stream of a row. -/
def Apart : Cell R → Prop | .table (.streams _) | .part .. => False | _ => True
theorem reads_all {A : Cell R → Prop} (l : List (Guess R)) (h : ∀ q ∈ l, A q.key.cell) : Reads A (allTrue l) := by
  induction l with
  | nil => trivial
  | cons q l ih =>
    refine Reads.bind (p := q.check _) ?_ fun _ => (ih fun x m => h x (List.mem_cons_of_mem _ m)).bind fun _ => trivial
    have := h q List.mem_cons_self
    cases q <;> exact ⟨this, fun _ => trivial⟩
theorem reads_hash {A : Cell R → Prop} (second mid sh) (z : Hash R) (s : St R) (a : A (hashAt z)) (b : ∀ y, A (.spot y))
    (c : Shaped z → shut Cs s.B z = none → ∀ q ∈ guesses z, A q.key.cell) : Reads A (board C Cs second mid sh (.hash z) s) := by
  refine Reads.map _ ?_
  split_ifs with h
  · refine (reads_all _ (c h.2.1 h.2.2)).bind fun _ => LargeTables.Wire.Thin.reads_ite ?_ (reads_readH _ a)
    cases z <;> first | exact ⟨b _, fun _ => trivial⟩ | exact reads_readH s.M a
  · exact reads_readH _ a
theorem reads_apart (second mid sh) (x : Post R) (s : St R) (n : ∀ j v y d, x ≠ .step j v y d) : Reads Apart (board C Cs second mid sh x s) := by
  cases x with
  | step => exact (n _ _ _ _ rfl).elim
  | hash z => exact reads_hash _ _ _ z s trivial (fun _ => trivial) fun _ _ q _ => by cases q <;> trivial
  | other z =>
    refine Reads.map _ ?_
    split_ifs with m
    · exact ⟨by rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact m.elim | trivial, fun _ => trivial⟩
    · exact fun _ => trivial
  | hand => exact Reads.map _ (reads_handing (fun _ => trivial) ..)
  | respond => exact Reads.map _ ⟨trivial, fun _ => trivial⟩
  | «show» => simp only [board]; split_ifs; exacts [Reads.map _ ⟨trivial, fun _ => trivial⟩, trivial, Reads.map _ ⟨trivial, fun _ => trivial⟩]
theorem board_split (sh : Shares R) (x s) : (board C Cs false (midKeys Cs) sh x s).via split =
    board C Cs false (midKeys Cs) (fun v i j Z => (sh v i j Z).via split) x s := by
  cases x with
  | step j v y d =>
    have f (σ : Slot R → Rows R) (d : Shown) (l : List (Fin 16)) (M : Sums R) : (l.foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => do
        onC (setLocks Cs M v i (← sh v i j (Z - response σ v i)))) M).via split = l.foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => do
        onC (setLocks Cs M v i (← (sh v i j (Z - response σ v i)).via split))) M := by
      induction l generalizing M with
      | nil => rfl
      | cons i l ih => simp only [List.foldlM_cons, via_bind, ih]; cases (d.2 i).join <;> simp only [Option.elim, via_pure, via_bind, split_onC]
    simp only [board, Bool.false_eq_true, if_false, ← onC_bodies, via_bind, split_onC, via_pure]
    cases d with
    | none => rfl
    | some d => simp only [Option.elim_some, via_map, closeBy, via_bind, split_onC, via_sample, via_pure, f, midKeys, totals]
  | _ => exact via_split (reads_mono (fun _ a _ _ e => by subst e; exact a) (reads_apart _ _ _ _ _ nofun))

/-- The cell of all streams of a request, and the cells of its parts. -/
structure Parted (T K : Cells R) : Prop where
  other : ∀ c, (∀ x, c ≠ .table (.streams x)) → (∀ x o, c ≠ .part x o) → T c = K c
  part : ∀ x o, K (.part x o) = (T (.table (.streams x))).map (piece o)
def pieces : (p.Helper → p.Signer → Rows R) →+ (Which R → Piece p) := AddMonoidHom.mk' (fun r o => piece o r) fun a b => by funext o; cases o <;> rfl
theorem pieces_onto : Surjective (pieces (R := R)) := fun w => ⟨fun a l z => match z with
    | .s₁ k => w none a l k | .noise g s => w (some (g, s)) a l
    | .u .. | .keyU .. | .gram _ | .keyGram .. | .rho _ | .key _ | .screen _ | .keyRho _ | .factor .. | .factorScreen .. | .screen₂ _ | .keyBit ..
    | .factor₂ .. | .factorScreen₂ .. => 0, by funext o; cases o <;> rfl⟩
def fill (K : Cells R) (x : p.Req) (t : Which R → Option (Piece p)) : Cells R
  | .part y o => if y = x then t o else K (.part y o) | .table z => K (.table z) | .spot y => K (.spot y)
theorem lazy_split {q : OnC R α} (h : Reads (fun c => ∀ x, c ≠ .table (.streams x)) q) {T K : Cells R} (e : Parted T K) :
    lazy Cell.law (q.via split) T = lazy Cell.law q K := by
  induction q generalizing T K with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (h b) e)
  | ask c k ih =>
    have plain (n : ∀ x o, c ≠ .part x o) : lazy Cell.law (.ask c fun v => (k v).via split) T = lazy Cell.law (.ask c k) K := by
      rw [lazy, lazy, e.other c h.1 n]
      rcases K c with _ | v
      · refine congrArg (Cell.law c).bind (funext fun v => ih v (h.2 v) ⟨fun d a b => ?_, fun x o => ?_⟩)
        · by_cases z : d = c
          · subst z; simp
          · rw [update_of_ne z, update_of_ne z, e.other d a b]
        · rw [update_of_ne (n x o).symm, update_of_ne (h.1 x).symm, e.part]
      · exact ih v (h.2 v) e
    rcases c with z | y | ⟨x, o⟩
    · exact plain fun _ _ => nofun
    · exact plain fun _ _ => nofun
    show lazy Cell.law (.ask (.table (.streams x)) fun r => (k (piece o r)).via split) T = _
    rcases d : T (.table (.streams x)) with _ | r
    swap
    · rw [lazy, lazy, d, e.part, d]; exact ih _ (h.2 _) e
    have self : fill K x (fun _ => none) = K := by
      funext c; rcases c with _ | _ | ⟨y, o'⟩ <;> simp only [fill]
      split_ifs with z
      · rw [e.part, z, d]; rfl
      · rfl
    refine ext_mean fun φ => ?_
    have := fill_ahead (fun t => mean (lazy Cell.law (.ask (.part x o) k) (fill K x t)) φ) fun t o' n => by
      have up (v) : fill K x (update t o' (some v)) = update (fill K x t) (.part x o') (some v) := by
        funext c
        by_cases z : c = .part x o'
        · subst z; simp [fill]
        · rw [update_of_ne z]
          rcases c with _ | _ | ⟨y, o''⟩ <;> simp only [fill]
          split_ifs with w
          · rw [update_of_ne (by rintro rfl; exact z (by rw [w]))]
          · rfl
      rw [← Blur.touch (.part x o') _ (fill K x t), ro_none _ (by simp [fill, n]), PMF.bind_map, mean_bind]
      exact congrArg _ (funext fun v => by rw [up]; rfl)
    rw [self] at this
    rw [this, ← Guess.mean_onto (pieces (R := R)) pieces_onto, lazy, d, mean_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [lazy, show fill K x (fun o => some (pieces r o)) (.part x o) = some (piece o r) from if_pos rfl]
    refine congrArg (mean · φ) (ih _ (h.2 _) ⟨fun c a b => ?_, fun y o' => ?_⟩)
    · rw [update_of_ne (a x), e.other c a b]
      rcases c with _ | _ | _ <;> first | rfl | exact (b _ _ rfl).elim
    · simp only [fill]
      split_ifs with z
      · subst z; rw [update_self]; rfl
      · rw [update_of_ne (fun w => z (by cases w; rfl)), e.part]

end LargeFew.Wire.Locks
