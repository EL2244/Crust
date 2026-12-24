import Rime.Mldsa87.Proof.Stamped.OpenHost
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Hop
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q Q' α τ τ' : Type} {R : Q → Type} {R' : Q' → Type}
section
variable (low : (z : Low ρ W) → Prog Q R z.Ans)
theorem reads_via (s a b) (x : Pt ρ W) : (reads call s a b x).via low = reads low s a b x := by
  have one (z : Low ρ W) : (call z : L ρ W _).via low = low z := bind_pure (low z)
  cases x <;> simp only [reads] <;> try exact one _
  · cases b.cells _ with
    | some v => rfl
    | none => exact congrArg (low _).bind (funext fun v => by cases s; exacts [rfl, rfl])
  · cases b.stamps _; exacts [one _, rfl]
  all_goals (generalize (if a = true then _ else none : Option (Plan ρ W)) = o; cases o <;> exact one _)
theorem hashes_via (a n b y) : (hashes call a n b y).via low = hashes low a n b y := by
  unfold hashes
  generalize (if a = true then _ else none : Option (Plan ρ W)) = o
  cases o with
  | none => exact bind_pure (low _)
  | some P => exact congrArg (low _).bind (funext fun v => by cases n; exacts [rfl, rfl])
theorem each_via {j : ℕ} (r : (x : Q) → Prog Q' R' (R x)) (f : Fin j → Prog Q R α) : (each j f).via r = each j fun i => (f i).via r := by
  induction j with
  | zero => rfl
  | succ j ih => exact (Hop.via_bind r (f 0) _).trans (congrArg _ (funext fun _ => (Hop.via_bind r _ _).trans (by rw [ih]; rfl)))
theorem slots_via (b gid i a cms) : (slots call b gid i a cms).via low = slots low b gid i a cms := by
  refine (each_via _ _).trans (congrArg _ (funext fun j => ?_))
  split_ifs
  · rfl
  · cases b.find j (cms j) <;> rfl
  · rfl
def planWith (f : Book ρ W → Bytes → Prog Q R Out) (dig : Fin W.qC → Dig → Prog Q R Dig) (g : Group (Gs ρ W)) (i : Fin ρ.n)
    (a : Tok ρ W) (c : Batch ρ) (K : Kept ρ W) : Prog Q R (Unit × Kept ρ W) :=
  if K.book.Opens i a then do
    let tr ← f K.book g.pk.encode; let sl ← slots low K.book g.gid i a c.cms
    pure ((), K.planned g ⟨a.n, a.S, c, sl, B.take 64 tr, ← dig a.n (B.take 64 tr)⟩)
  else pure ((), K)
def drawn₂ : Prog Q R (Seed × Dig) := do let sd ← sample (unif Seed); (sd, ·) <$> sample (unif Dig)
def onto (dig : Fin W.qC → Dig → Prog Q R Dig)
    (μ : Fin ρ.n → SignerSet (Gs ρ W) → Dig × Fin ρ.K → Dig → Vec 7 Fq → Kept ρ W → Prog Q R (Vec 7 Fq × Kept ρ W))
    (act named : Bool) : Sim ρ W R :=
  ⟨reads low true act, hashes low act named, fun _ n => (0, ·, 0) <$> low (.tok n), planWith low (hashes low act named) dig,
    fun _ _ _ => drawn₂, μ⟩
end
variable {low : (z : Low ρ W) → Prog Q R z.Ans} {low' : (z : Low ρ W) → Prog Q' R' z.Ans}
theorem leaves_planWith (f dig g i a c) (K : Kept ρ W) : Leaves (fun r => r.2 = K ∨ K.book.Opens i a ∧
    ∃ sl tr D, Slots K.book i a c.cms sl ∧ r.2 = K.planned g ⟨a.n, a.S, c, sl, tr, D⟩) (planWith low f dig g i a c K) := by
  unfold planWith
  split_ifs with h
  · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (slots_leaves ..) fun sl e => leaves_bind (leaves_true _) fun D _ =>
      .inr ⟨h, sl, _, D, e, rfl⟩
  · exact .inl rfl
theorem tame_over {dig μ} (h : Keeps μ) (act named : Bool) : (onto low dig μ act named).Tame := ⟨leaves_planWith _ _, h⟩
theorem few_over {c : Q → Bool} {dig μ} (hl : ∀ z, Law.Calls c (low z) 1) (hd : ∀ n tr, Law.Calls c (dig n tr) 1)
    (hm : ∀ i S a lab v K, Law.Calls c (μ i S a lab v K) ρ.n) (act named : Bool) : (onto low dig μ act named).Few c := by
  refine ⟨calls_reads hl _ _, calls_hashes hl _ _, fun _ _ => Law.calls_map.2 (hl _), fun g i a b K => ?_, fun _ _ _ _ _ _ _ => trivial, hm⟩
  show Law.Calls c (planWith _ _ _ _ _ _ _ _) _
  unfold planWith
  exact calls_ite (calls_le (calls_hashes hl ..) (fun _ => calls_add (calls_slots hl ..) fun _ => calls_add (hd ..) fun _ =>
    calls_pure (n := 0) _) (by omega)) (calls_pure _)

variable {H : (y : Q) → τ → PMF (R y × τ)} {H' : (y : Q') → τ' → PMF (R' y × τ')} {Rel : Kept ρ W → τ → Kept ρ W → τ' → Prop}
def Answers (H : (y : Q) → τ → PMF (R y × τ)) (low : (z : Low ρ W) → Prog Q R z.Ans) (t : τ) (g : Table ρ W) : Prop :=
  ∀ z, lawWith H (low z) t = .pure (g z, t)
theorem answers_still (g : Table ρ W) : Answers (still g) call () g := fun _ => PMF.pure_bind ..
variable {t : τ} {t' : τ'} {g g' : Table ρ W} {K K' : Kept ρ W}
theorem Answers.plain {Rel : Kept ρ W → τ → Kept ρ W → Unit → Prop} (h : Answers H low t g) {p p' : L ρ W α} (n : NoDraw p)
    (n' : NoDraw p') (e : Hop.eval g p = Hop.eval g' p') (r : Rel K t K' ()) : Read H (still g') Rel K K' (p.via low) t p' () := by
  unfold Read; rw [lawWith_via h n, lawWith_still g' n']; exact .pure ⟨e, r⟩
theorem read_via (h : ∀ z t t', Rel K t K' t' → Read H H' Rel K K' (low z) t (low' z) t') (p : L ρ W α) :
    ∀ t t', Rel K t K' t' → Read H H' Rel K K' (p.via low) t (p.via low') t' := by
  induction p with
  | ret a => exact fun _ _ r => .pure ⟨rfl, r⟩
  | draw q k ih => exact fun _ _ r => .draw q fun b _ => ih b _ _ r
  | ask z k ih =>
    intro t t' r
    show Tied _ (lawWith H (Prog.bind _ _) t) (lawWith H' (Prog.bind _ _) t')
    rw [lawWith_bind, lawWith_bind]
    exact (h z t t' r).bind fun a b x => x.1 ▸ ih _ _ _ x.2
theorem Read.map {β : Type} {p : Prog Q R α} {p' : Prog Q' R' α} (h : Read H H' Rel K K' p t p' t') (φ : α → β) :
    Read H H' Rel K K' (φ <$> p) t (φ <$> p') t' := by
  unfold Read; rw [lawWith_map, lawWith_map]; exact Tied.map h fun a b x => ⟨congrArg φ x.1, x.2⟩
theorem Read.bind {β : Type} {p : Prog Q R α} {p' : Prog Q' R' α} (h : Read H H' Rel K K' p t p' t') {f : α → Prog Q R β}
    {f' : α → Prog Q' R' β} {r : β × τ → β × τ' → Prop}
    (k : ∀ a t t', Rel K t K' t' → Tied r (lawWith H (f a) t) (lawWith H' (f' a) t')) :
    Tied r (lawWith H (p >>= f) t) (lawWith H' (p' >>= f') t') := by
  show Tied _ (lawWith H (Prog.bind _ _) t) (lawWith H' (Prog.bind _ _) t')
  rw [lawWith_bind, lawWith_bind]
  exact Tied.bind h fun a b x => x.1 ▸ k _ _ _ x.2
theorem read_drawn (r : Rel K t K' t') : Read H H' Rel K K' drawn₂ t drawn₂ t' :=
  .draw _ fun _ _ => .draw _ fun _ _ => .pure ⟨rfl, r⟩
theorem both_summed (eq : ∀ K t K' t', Rel K t K' t' → K = K')
    (sent : ∀ K t t' s, Rel K t K t' → Rel { K with sent := s } t { K with sent := s } t') (i S a lab v) :
    Both H H' Rel (summed i S a lab v) (summed i S a lab v) := ⟨fun K t K' t' r => by
  obtain rfl := eq _ _ _ _ r
  unfold summed
  refine Read.at (φ := id) ?_ fun _ _ _ r => sent _ _ _ _ r
  split_ifs
  exacts [.pure ⟨rfl, r⟩, .draw _ fun _ _ => .pure ⟨rfl, r⟩]⟩
theorem at_binds {dig dig' μ μ' act act' named named' G i a c} (r : Rel K t K t')
    (f : ∀ t t', Rel K t K t' → Read H H' Rel K K (hashes low act named K.book G.pk.encode) t (hashes low' act' named' K.book G.pk.encode) t')
    (sl : ∀ t t', Rel K t K t' → Read H H' Rel K K (slots low K.book G.gid i a c.cms) t (slots low' K.book G.gid i a c.cms) t')
    (d : K.book.Opens i a → ∀ sl tr t t', Rel K t K t' → Tied (fun x y => x.1 = y.1 ∧ let K₁ := K.planned G ⟨a.n, a.S, c, sl, tr, x.1⟩
      Rel K₁ x.2 K₁ y.2) (lawWith H (dig a.n tr) t) (lawWith H' (dig' a.n tr) t'))
    (eq : ∀ K t K' t', Rel K t K' t' → K = K')
    (bound : ∀ K t t' v, Rel K t K t' → Rel (K.bound G.gid i a c v) t (K.bound G.gid i a c v) t') :
    At H H' Rel (binds (onto low dig μ act named) G i a c K) t (binds (onto low' dig' μ' act' named') G i a c K) t' := by
  have p : At H H' Rel (planWith low (hashes low act named) dig G i a c K) t (planWith low' (hashes low' act' named') dig' G i a c K) t' := by
    unfold planWith
    split_ifs with o
    · refine (f t t' r).bind fun tr t t' r => (sl t t' r).bind fun s t t' r => ?_
      show Tied _ (lawWith H (Prog.bind _ _) t) (lawWith H' (Prog.bind _ _) t')
      rw [lawWith_bind, lawWith_bind]
      exact (d o s _ t t' r).bind fun x y e => .pure ⟨rfl, e.1 ▸ e.2⟩
    · exact .pure ⟨rfl, r⟩
  refine At.bind (g := fun _ K => (fun v => (v, K.bound G.gid i a c v)) <$> drawn₂)
    (g' := fun _ K => (fun v => (v, K.bound G.gid i a c v)) <$> drawn₂) p fun _ => ⟨fun K t K' t' r => ?_⟩
  obtain rfl := eq _ _ _ _ r
  exact (read_drawn r).at (φ := id) fun _ _ _ r => bound _ _ _ _ r
theorem slots_congr (h : ∀ a b c, g (.pad a b c) = g' (.pad a b c)) (b gid i a cms) :
    Hop.eval g (slots call b gid i a cms) = Hop.eval g' (slots call b gid i a cms) := by
  simp only [slots, eval_each]
  funext j
  split_ifs
  · rfl
  · cases b.find j (cms j); exacts [congrArg Sum.inr (h ..), rfl]
  · rfl
theorem worth_view (C' : PieceSet (Gs ρ W)) {dig act named act' named'} (view : List (Plan ρ W) → τ) (gl : τ → Table ρ W)
    (ans : ∀ t, Answers H low t (gl t))
    (h : ∀ (b : Book ρ W) x, Hop.eval (gl (view b.plans)) (reads call true act b x) = Hop.eval g (reads call true act' b x))
    (f : ∀ (b : Book ρ W) y, Hop.eval (gl (view b.plans)) (hashes call act named b y) = Hop.eval g (hashes call act' named' b y))
    (pad : ∀ t a b c, gl t (.pad a b c) = g (.pad a b c)) (tok : ∀ t n, gl t (.tok n) = g (.tok n))
    (d : ∀ l (P : Plan ρ W), P.n ∉ l.map (·.n) → P.D = g (.dig P.n) → lawWith H (dig P.n P.tr) (view l) = .pure (P.D, view (P :: l)))
    (B : Player ρ W) : worth H (whole C' (onto low dig summed act named) true B) (view []) =
      worth (still g) (whole C' (phase summed act' named') true B) () := by
  let Rel (K : Kept ρ W) (t : τ) (K' : Kept ρ W) (_ : Unit) : Prop := K = K' ∧ t = view K.book.plans
  have hf (y K t) (r : Rel K t K ()) : Read H (still g) Rel K K (hashes low act named K.book y) t (hashes call act' named' K.book y) () := by
    rw [← hashes_via low]
    exact (ans t).plain (noDraw_hashes noDraw_call ..) (noDraw_hashes noDraw_call ..) (r.2 ▸ f _ y) r
  refine worth_eq C' (Rel := Rel) (m' := onto call (fun n _ => call (Low.dig n)) summed act' named') (Match.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (tame_over keeps_summed _ _) ?_ (fun _ _ _ _ _ r => r.1 ▸ Iff.rfl) (show Rel .empty (view []) .empty () from ⟨rfl, rfl⟩) B
  · rintro x K t _ _ ⟨rfl, r⟩
    show Read _ _ _ _ _ (reads _ _ _ _ _) _ (reads _ _ _ _ _) _
    rw [← reads_via low]
    exact (ans t).plain (noDraw_reads noDraw_call ..) (noDraw_reads noDraw_call ..) (r ▸ h _ x) ⟨rfl, r⟩
  · rintro y K t _ _ ⟨rfl, r⟩; exact hf y K t ⟨rfl, r⟩
  · rintro st n K t _ _ r
    refine Read.map ?_ _
    unfold Read; rw [ans t, answers_still g]; exact .pure ⟨tok .., r⟩
  · exact both_summed (fun _ _ _ _ r => r.1) fun _ _ _ _ r => ⟨rfl, r.2⟩
  · rintro x v K t _ _ ⟨rfl, r⟩; refine ⟨rfl, ?_⟩; split_ifs <;> exact r
  · rintro z v K t _ _ ⟨rfl, r⟩; exact ⟨rfl, r⟩
  · rintro n i v K t _ _ ⟨rfl, r⟩; exact ⟨rfl, r⟩
  · rintro e K t _ _ ⟨rfl, r⟩; exact ⟨rfl, r⟩
  · rintro s G i l a c t _ _ - - - - ⟨rfl, r⟩
    refine at_binds ⟨rfl, r⟩ (fun t _ r => hf _ _ t r) (fun t _ r => ?_) (fun o sl tr t _ r => ?_) (fun _ _ _ _ r => r.1)
      fun _ _ _ _ r => ⟨rfl, r.2⟩
    · rw [← slots_via low]
      exact (ans t).plain (noDraw_slots noDraw_call ..) (noDraw_slots noDraw_call ..) (slots_congr (pad t) ..) r
    · rw [r.2, d _ ⟨a.n, a.S, c, sl, tr, g (.dig a.n)⟩ o.2 rfl, answers_still g]
      exact .pure ⟨rfl, rfl, rfl⟩

variable {G : Type} {RG : G → Type} {o : G → Bool} {k : ℕ} {low : (z : Low ρ W) → Prog (G ⊕ Low ρ W) (Two RG Low.Ans) z.Ans}
theorem weigh_reads (one : ∀ z, Weigh o k (low z) (profile k)) (cm : ∀ a b c, Weigh o k (low (.s (.commit a b c))) 1)
    (pad : ∀ a b c, Weigh o k (low (.pad a b c)) 1) (act b) (x : Pt ρ W) : Weigh o k (reads low true act b x) (profile k) := by
  cases x <;> simp only [reads] <;> try exact one _
  · cases b.cells _ with
    | some v => trivial
    | none => exact weigh_mono (weigh_bind (cm ..) fun _ => weigh_map _ (pad ..)) (le_max_right ..)
  · cases b.stamps _; exacts [one _, trivial]
  all_goals (generalize (if act = true then _ else none : Option (Plan ρ W)) = p; cases p <;> exact one _)
theorem weigh_hashes (one : ∀ z, Weigh o k (low z) (profile k)) (act b y) : Weigh o k (hashes low act false b y) (profile k) := by
  unfold hashes
  generalize (if act = true then _ else none : Option (Plan ρ W)) = p
  cases p with
  | none => exact one _
  | some P => exact weigh_bind (m := 0) (one _) fun _ => trivial
theorem near_two {v : Gains} {n m : ℕ} {ε p q : ℝ} (h : Near p q ((v.under profile n).freshX 1 0 m ε) ((v.under profile n).freshE 1 0 m ε)) :
    Near p q (v.freshX 2 n m ε) (v.freshE 2 n m ε) := by simpa only [Gains.under, profile, max_self, zero_add, one_mul, Nat.reduceAdd] using h
theorem card_bytes (n : ℕ) : Fintype.card (B n) = 2 ^ (8 * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
instance (z : Low ρ W) : Countable z.Ans := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases x <;> infer_instance
  all_goals infer_instance
end Rime.Mldsa87.Share.Hop
