import MoulinTables.Proof.Wire.Ends.Real.Ahead

/-! # The game is the caller beside the real board -/
noncomputable section
namespace MoulinTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Relay (both byG mean_aside fixed_true spent_zero)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

theorem both_bind {α β γ : Type} {Rel : β → γ → Prop} (μ : PMF α) {f : α → PMF β} {f' : α → PMF γ}
    (h : ∀ a ∈ μ.support, Coupled Rel 1 0 (f a) (f' a)) : Coupled Rel 1 0 (μ.bind f) (μ.bind f') := fun F F' h1 e => by
  rw [mean_bind, mean_bind, one_mul, add_zero]
  exact mean_mono _ fun a ha => by simpa only [one_mul, add_zero] using h a ha F F' h1 e
theorem both_map {α β γ : Type} {Rel : β → γ → Prop} (μ : PMF α) {f : α → β} {f' : α → γ} (h : ∀ a, Rel (f a) (f' a)) :
    Coupled Rel 1 0 (μ.map f) (μ.map f') := both_bind μ fun a _ => .pure (h a)

def boardHost (h : Host R) : (x : Bytes ⊕ Post R) → Board R → Code' R (Two (fun _ => Out) Post.Reply x × Board R)
  | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, B => h x B
/-- What answers the calls of the caller. -/
def below := under (low (R := R) g) (boardHost (realBoard C C'))
def above := under (below (R := R) g C C') (outerHost C C' Q key)
theorem below_hash (z : Bytes) (t : Board R × Low R) : lawWith (below g C C') (post (.inl z)) t = .pure (g z, t) := by
  simp only [post, lawWith_call, below, under, boardHost, lawWith_map, low_hash, PMF.pure_map]
theorem below_step (F x) (B : Book p) (V) (t : Board R × Low R) :
    lawWith (below g C C') ((Book.step C F Q x B).serve (early (fun z => post (.inl z)) key) V) t = (stepped C Q g key F x B V).map (·, t) := by
  rw [stepped_eq, law_early g key (below_hash g C C')]
/-- The notes after a message. -/
def joined (B : Board R) (j : p.Party) (l : Label p) : Notes R := { B.toNotes with who := update B.who l (insert j (B.who l)) }
theorem below_send {j l J} {B : Board R} (h : B.Allows C (.send j l J)) (t : Low R) :
    lawWith (below g C C') (post (.inr (.send j l J))) (B, t) =
      (lawWith (low g) (send C C' J.setting J.values (J.noise j) j l) t).map fun u => (u.1, B.note (joined B j l) j l J, u.2) := by
  simp only [post, lawWith_call, below, under, boardHost, realBoard, board, if_pos h, lawWith_map, PMF.map_comp]
  rfl
theorem note_set (B : Board R) (M j l J) : (B.note M j l J).set = M.set := by cases l <;> rfl

def Rel (u : (Both R × Low R) × Noises p) (s : State R × Board R × Low R) : Prop :=
  u = (((s.1.desk, s.1.vault), s.2.2), s.1.noise) ∧ Inv C g key s.1 s.2.1 ∧ s.2.1.set = fun _ => none
variable {g C C' Q key}
theorem step (K : Keeps (R := R) C C' Q g key) (x : Bytes ⊕ Move R) (u s) (h : Rel g C key u s) :
    Coupled (fun a b => a.1 = b.1 ∧ Rel g C key a.2 b.2) 1 0 (hostBy g C C' Q key (soon C C') x u) (above g C C' Q key x s) := by
  obtain ⟨s, B, t⟩ := s
  obtain ⟨rfl, i, z⟩ := h
  dsimp only at i z
  rcases x with x | x
  · simp only [hostBy, plain, above, under, wireHost, outerHost, lawWith_map, lawWith_call, low_hash, below_hash, PMF.pure_map]
    erw [below_hash]
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, rfl, i, z⟩
  cases x with
  | hash y =>
    simp only [hostBy, plain, above, under, wireHost, outerHost, move, outerMove, post, lawWith_map, lawWith_call, below, boardHost, realBoard,
      board, Board.Allows, if_true, z, Option.elim, PMF.map_comp]
    exact both_map _ fun a => ⟨rfl, rfl, i, z⟩
  | commit j a =>
    simp only [hostBy, commitBy, above, under, outerHost, outerMove]
    split
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, i, z⟩
    rename_i w
    rw [lawWith_seq, below_step, PMF.bind_map, PMF.map_bind]
    refine both_bind _ fun o ho => ?_
    simp only [comp_apply]
    split
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, i, z⟩
    rename_i ha
    have one (y) (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z) :
        Coupled (fun (a : Option (Message R) × _) (b : Option (Message R) × _) => a.1 = b.1 ∧ Rel g C key a.2 b.2) 1 0
        ((lawWith (low g) (send C C' (s.desk.setting []) (values key s.vault) (y a j) j (.commit a)) t).map fun u =>
          (some ⟨.commit a, u.1⟩, (({ s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, s.vault), u.2), y))
        ((lawWith (below g C C') (do
          let u ← post (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a)))
          pure (some (⟨.commit a, u⟩ : Message R), ({ s with
            desk := { s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, noise := y } : State R))) (B, t)).map
          fun r => (r.1.1, r.1.2, r.2)) := by
      obtain ⟨al, next⟩ := K.commit s B j a i w o ho ha y hy
      have e := send_commit C C' key s.desk s.vault (y a) j a
      rw [bind_pure_comp, lawWith_map, below_send g C C' al, PMF.map_comp, PMF.map_comp, ← e]
      exact both_map _ fun u => ⟨rfl, rfl, next _ rfl, z⟩
    rw [soon]
    split
    · rw [PMF.pure_map, PMF.pure_bind, pure_bind]; exact one _ (.inl rfl)
    · rename_i n
      rw [PMF.map_comp, PMF.bind_map, bind_map_left, lawWith_sample_seq, PMF.map_bind]
      exact both_bind _ fun v _ => one _ (.inr ⟨n, v, rfl⟩)
  | «show» j n k c =>
    simp only [hostBy, plain, above, under, wireHost, outerHost, move, outerMove]
    cases e : s.desk.kitAt j n k with
    | none => simp only [Option.elim, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, i, z⟩
    | some κ =>
      obtain ⟨v, hv, lt, hκ, al, ⟨J, hJ, kit⟩, -, next⟩ := K.shows s B j n k κ i e
      obtain ⟨k, rfl⟩ : ∃ k' : Fin 16, k = k'.val := ⟨⟨k, lt⟩, rfl⟩
      have val : Fin.ofNat 16 k.val = k := Fin.ext (Nat.mod_eq_of_lt lt)
      rw [val] at al
      have sh : lawWith (below g C C') (post (.inr (.show j v k c))) (B, t) = (lawWith (low g) (look (.kitKeys κ)) t).map
          fun r => (c = (s.desk.at' (some (.kit κ))).accept C' r.1 j, B, r.2) := by
        subst hκ
        simp only [post, lawWith_call, below, under, boardHost, realBoard, board, if_pos (al c), lawWith_map, PMF.map_comp, Option.mem_def.1 hJ,
          Option.elim, kit, and_true]
        rfl
      simp only [Option.mem_def.1 hv, Option.elim]
      rw [← val] at sh
      rw [lawWith_seq, lawWith_seq]
      erw [sh]
      rw [PMF.bind_map, PMF.map_comp, PMF.map_bind, PMF.map_bind]
      refine both_bind _ fun r _ => ?_
      simp only [comp_apply]
      split
      · rw [lawWith_map, lawWith_map, law_booked, below_step]
        simp only [PMF.map_comp]
        exact both_bind _ fun o ho => .pure ⟨rfl, rfl, next o ho, z⟩
      · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, i, z⟩
  | call x named =>
    simp only [hostBy, plain, above, under, wireHost, outerHost, move, outerMove]
    split
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, i, z⟩
    rename_i ad
    rw [lawWith_seq, lawWith_seq, law_booked, below_step, PMF.bind_map, PMF.bind_map, PMF.map_comp, PMF.map_bind, PMF.map_bind]
    refine both_bind _ fun o ho => ?_
    have c := K.call s B x named i ad o ho
    have nl : ∀ j l chals, (s.desk.note named o.1.2 x o.1.1).2 = some (j, l, chals) → ∀ a, l ≠ .commit a := by
      unfold Desk.note
      split
      · nofun
      · rintro _ _ _ ⟨⟩; nofun
      · intro _ _ _ e; obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e; cases e; nofun
      · nofun
    simp only [comp_apply] at c ⊢
    generalize s.desk.note named o.1.2 x o.1.1 = m at c nl
    obtain ⟨W, _ | ⟨j, l, chals⟩⟩ := m
    · simp only [Option.elim, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, c, z⟩
    · obtain ⟨al, next⟩ := c
      have e : send C C' (jobOf key W o.2 s.noise chals l).setting (jobOf key W o.2 s.noise chals l).values
          ((jobOf key W o.2 s.noise chals l).noise j) j l = send C C' (W.setting chals) (values key o.2) 0 j l := by
        cases l with
        | commit a => exact (nl _ _ _ rfl a rfl).elim
        | list l => exact send_list C C' key W o.2 j l chals
        | step v => exact send_step C C' key W o.2 j v chals al.2.2.2.2.2.2.2.1
      simp only [Option.elim, lawWith_map, below_send g C C' al, e, PMF.map_comp]
      exact both_map _ fun u => ⟨rfl, rfl, next _ rfl, (note_set ..).trans z⟩

/-! ## The two games under a fixed function -/
variable (g C C' Q key)
/-- The last test. -/
def won (a : Bytes × Sig) (B : Book p) : P Prop := (fun b => b ∧ B.key ≠ none ∧ a.1 ∉ B.signed) <$> accepts call 55 key.pub.pk a.1 a.2
def last (a : Bytes × Sig) (B : Book p) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won key a B) True
theorem law_hashes {X τ α : Type} {A : X → Type} {G : (x : X) → τ → PMF (A x × τ)} {hash : Bytes → Prog X A Out}
    (h : ∀ z t, lawWith G (hash z) t = .pure (g z, t)) (c : P α) (t : τ) :
    lawWith G (c.via hash) t = (fixed (V := fun _ => Out) g c).map (·, t) := by
  induction c using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, fixed_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, fixed_bind, fixed_sample, PMF.map_bind, ih]
  | hc z k ih => simp only [via_bind, via_call, lawWith_seq, h, PMF.pure_bind, fixed_bind, fixed_call]; exact ih _
theorem left (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (game C C' Q A) True =
    mean (ideal Stock.key) fun key => mean (lawWith (plain g C C' Q key) A (({}, {}), fun _ => none, ())) fun r => last g key r.1 r.2.1.1.book := by
  have e : game C C' Q A = (do
      let key ← sample (ideal Stock.key); let r ← aside Table.law (A.serve (wireHost C C' Q key) ({}, {})); won key r.1 r.2.1.book) := by
    unfold game
    refine congrArg _ (funext fun key => congrArg₂ _ (by congr 2) (funext fun r => ?_))
    rw [won, ← bind_pure_comp]
  rw [fixed_true, e, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_aside]
  refine (mean_lawWith_serve (low g) (wireHost C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  rw [last, fixed_true]
theorem right (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (run (realBoard C C') (outer C C' Q A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (above g C C' Q key) A ({}, {}, fun _ => none, ())) fun r => last g key r.1 r.2.1.desk.book := by
  have e : run (realBoard C C') (outer C C' Q A) = Prod.fst <$> aside Table.law ((outer C C' Q A).serve (boardHost (realBoard C C')) {}) := by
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
  rw [mean_map, last, ← mean_ind_true]

theorem _root_.MoulinTables.Wire.Ends.partReal (keeps : PartKeeps) : PartReal := fun p R C C' Q ε A _ hR _ _ => by
  have h := Whole.lift (fun _ : Bytes => unif Out) (game C C' Q A) (run (realBoard C C') (outer C C' Q A))
    (pure False) (pure False) 1 0 fun g => by
    simp only [fixed_false, add_zero, one_mul, Real.left, Real.right]
    refine mean_mono _ fun key _ => ?_
    have K := keeps p R C C' Q g key
    rw [Real.plain_soon hR K A _ fun r => Real.last g key r.1 r.2.1.book]
    have c := Coupled.run (Inv := fun _ => Real.Rel g C key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
      (fun x s t n _ r => (Real.step K x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (MoulinCores.Wire.Relay.spent_zero A)
      (s := ((({}, {}), fun _ => none, ()), 0)) (t := ({}, {}, fun _ => none, ())) ⟨rfl, K.first, rfl⟩
    have := c (fun r => Real.last g key r.1 r.2.1.1.1.book) (fun r => Real.last g key r.1 r.2.1.desk.book) (fun _ => PMF.coe_le_one _ _)
      fun r r' ⟨e, _, i⟩ => by simp only [e, i.1, le_refl]
    rwa [pow_zero, one_mul, mul_zero, add_zero] at this
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero, one_mul] at h
  simp only [← Ladder.law_eq_lazy] at h
  exact ENNReal.toReal_mono (law_top _) h

end MoulinTables.Wire.Ends.Real
