import Graupel.Moves.Proof.RarePlan
import Graupel.Moves.Proof.StoreRare
/-! # Callers that also look at the PRF, and ledgers that may hold guesses at secrets of capsules

A look gets the answer of a call of the PRF and leaves no trace. All classes of rare events but the guess at the secret of a
capsule keep their bounds for any number of looks, and also after such guesses. -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α σ τ G : Type}

/-! ## Looks -/
/-- The calls to the stores, and looks. -/
abbrev Visit (L : Line) (kem : Kem) := Door L kem ⊕ Key × PrfIn kem.CT
abbrev Visit.Reply : Visit L kem → Type := Two Door.Reply fun z => z.2.Ans
/-- A function and a host that answer a look as a call of the PRF, and keep the state. -/
def looked (f : Fn L kem σ) : (x : Visit L kem) → σ → x.Reply × σ
  | .inl x, s => f x s
  | .inr z, s => ((f (.ask z.1 z.2) s).1, s)
def looking (h : Host L kem σ) : (x : Visit L kem) → σ → Prog (Spot L kem.CT) Spot.Ans (x.Reply × σ)
  | .inl x, s => h x s
  | .inr z, s => (fun r => (r.1, s)) <$> h (.ask z.1 z.2) s
theorem ev_looking (g) (h : Host L kem σ) : ev g (looking h) = looked (ev g h) := by
  funext x s; cases x; exacts [rfl, eval_map ..]
theorem noDraw_looking {h : Host L kem σ} (n : ∀ x s, NoDraw (h x s)) (x s) : NoDraw (looking h x s) := by
  cases x; exacts [n .., noDraw_map _ (n ..)]
/-- The caller keeps the order and the counts. Looks are free. -/
def Meek : Room L → Prog (Visit L kem) Visit.Reply α → Prop
  | _, .ret _ => True
  | ρ, .draw q k => ∀ y ∈ q.support, Meek ρ (k y)
  | ρ, .ask (.inl x) k => ρ.Lets x ∧ ∀ y, Meek (ρ.next x) (k y)
  | ρ, .ask (.inr _) k => ∀ y, Meek ρ (k y)
section
variable {f : Fn L kem σ} {f' : Fn L kem τ} {φ : σ → ℝ≥0∞} {φ' : τ → ℝ≥0∞} {ρ : Room L} {s : σ} {t : τ}
  {p : Prog (Visit L kem) Visit.Reply α}
theorem look_abs (a : τ → σ) (h : ∀ x t, f x (a t) = ((f' x t).1, a (f' x t).2)) (p : Prog (Visit L kem) Visit.Reply α) (t) :
    walk (looked f) φ p (a t) = walk (looked f') (fun t => φ (a t)) p t :=
  walk_abs a (fun x t => by cases x <;> simp only [looked, h]) p t
variable (α f f' φ φ') in
/-- From these states on, the left run is worth no more than the right run, whatever both callers do. -/
def Above (ρ : Room L) (s : σ) (t : τ) : Prop := ∀ p p' : Prog (Visit L kem) Visit.Reply α, Meek ρ p → Meek ρ p' →
  walk (looked f) φ p s ≤ walk (looked f') φ' p' t
/-- **Two runs side by side.** Each call and each look gives one reply and keeps the relation, or ends the comparison. -/
theorem look_sim (Rel : Room L → σ → τ → Prop) (last : ∀ ρ s t, Rel ρ s t → φ s ≤ φ' t)
    (look : ∀ ρ k x s t, Rel ρ s t → (f (.ask k x) s).1 = (f' (.ask k x) t).1 ∨ Above α f f' φ φ' ρ s t)
    (next : ∀ ρ x s t, ρ.Lets x → Rel ρ s t → ((f x s).1 = (f' x t).1 ∧ Rel (ρ.next x) (f x s).2 (f' x t).2) ∨
      Above α f f' φ φ' (ρ.next x) (f x s).2 (f' x t).2) (a : Meek ρ p) (r : Rel ρ s t) :
    walk (looked f) φ p s ≤ walk (looked f') φ' p t := by
  induction p generalizing ρ s t with
  | ret => exact last ρ s t r
  | draw q k ih => exact mean_mono _ fun y m => ih y (a y m) r
  | ask x k ih =>
    rcases x with x | z
    · rcases next ρ x s t a.1 r with ⟨e, r⟩ | o
      · exact (ih _ (a.2 _) r).trans_eq (by simp only [walk, looked, e])
      · exact o _ _ (a.2 _) (a.2 _)
    · rcases look ρ z.1 z.2 s t r with e | o
      · exact (ih _ (a _) r).trans_eq (by simp only [walk, looked, e])
      · exact o (.ask (.inr z) k) (.ask (.inr z) k) a a
/-- One run with an invariant. -/
theorem look_inv {ψ : σ → ℝ≥0∞} (I : Room L → σ → Prop) (last : ∀ ρ s, I ρ s → φ s ≤ ψ s)
    (next : ∀ ρ x s, ρ.Lets x → I ρ s → I (ρ.next x) (f x s).2) (a : Meek ρ p) (i : I ρ s) :
    walk (looked f) φ p s ≤ walk (looked f) ψ p s :=
  look_sim (fun ρ s t => s = t ∧ I ρ s) (fun ρ s _ r => r.1 ▸ last ρ s r.2) (fun _ _ _ _ _ r => .inl (r.1 ▸ rfl))
    (fun ρ x s _ o r => .inl (r.1 ▸ ⟨rfl, rfl, next ρ x s o r.2⟩)) a ⟨rfl, i⟩
theorem look_bound {c : ℝ≥0∞} (I : Room L → σ → Prop) (last : ∀ ρ s, I ρ s → φ s ≤ c)
    (next : ∀ ρ x s, ρ.Lets x → I ρ s → I (ρ.next x) (f x s).2) (a : Meek ρ p) (i : I ρ s) : walk (looked f) φ p s ≤ c :=
  (look_inv I last next a i).trans (walk_const ..).le
/-- The left run can no longer gain. -/
theorem Above.dead (D : Room L → σ → Prop) (last : ∀ ρ s, D ρ s → φ s = 0) (next : ∀ ρ x s, ρ.Lets x → D ρ s → D (ρ.next x) (f x s).2)
    (d : D ρ s) : Above α f f' φ φ' ρ s t := fun _ _ a _ => (look_bound D (fun ρ s i => (last ρ s i).le) next a d).trans zero_le
/-- The right run holds all that the left run can gain. -/
theorem Above.won {c : ℝ≥0∞} (top : ∀ s, φ s ≤ c) (W : τ → Prop) (last : ∀ t, W t → c ≤ φ' t) (next : ∀ x t, W t → W (f' x t).2)
    (w : W t) : Above α f f' φ φ' ρ s t := fun p p' _ _ =>
  (walk_le c top p s).trans (le_walk W (fun x t w => by cases x; exacts [next _ t w, w]) last p' t w)
end
variable (F : Prims E L kem.CT)
theorem look_track (u : G → _) (g φ) (p : Prog (Visit L kem) Visit.Reply α) (t) :
    walk (looked (step F g)) φ p t.1 = walk (looked (track F u g)) (fun t => φ t.1) p t := look_abs Prod.fst (fun _ _ => rfl) p t
/-- The game on hidden keys for callers that look. -/
def viewed (fin : Bool → List (Mark L kem.CT) → Prop) : Game (Seat L → kem.EK) (Visit.Reply (L := L) (kem := kem)) Bool :=
  .on Spot.law ((fun k => (k.1, Vault.first k.1 k.2, [])) <$> closed (rings L kem)) (looking (booked F)) fun b s => pure (decide (fin b s.2))
theorem viewed_eq (P : List (Mark L kem.CT) → Prop) (B) : ENNReal.ofReal ((viewed F fun _ l => P l).chance B) =
    mean (pairsLaw L kem) fun κ => mean (unif (Early L → Key)) fun f =>
      run Spot.law (looking (booked F)) (B (publics κ)) (start κ f, []) fun s => ind (P s.2) := by
  rw [viewed, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← avg_true, play, bind_map_left, Hop.avg_eq_mean, mean_rings]
  refine congrArg _ (funext fun κ => congrArg _ (funext fun f => ?_))
  rw [bind_pure_comp, lazy_map, mean_map]
  exact congrArg _ (funext fun r => by simp [indB, ind])
/-- A caller that never looks. -/
def blind (p : Prog (Door L kem) Door.Reply α) : Prog (Visit L kem) Visit.Reply α := p.via fun x => call (Sum.inl x)
theorem Tame.meek {ρ} {p : Prog (Door L kem) Door.Reply α} (a : Tame ρ p) : Meek ρ (blind p) := by
  induction p generalizing ρ with
  | ret => trivial
  | draw q k ih => exact fun y m => ih y (a y m)
  | ask x k ih => exact ⟨a.1, fun y => ih y (a.2 y)⟩
theorem serve_blind (h : Host L kem σ) (p : Prog (Door L kem) Door.Reply α) (s) : (blind p).serve (looking h) s = p.serve h s := by
  induction p generalizing s with
  | ret => rfl
  | draw q k ih => exact congrArg _ (funext fun y => ih y s)
  | ask x k ih => exact congrArg (h x s).bind (funext fun r => ih ..)

/-! ## Ledgers with no rare event but guesses on the inputs of pair keys -/
section
variable (l : List (Mark L CT)) (e : Mark L CT)
/-- The rare events, with the guesses off the inputs of pair keys alone. -/
def Amiss : Prop := (¬ Clash l e ∧ Guessed l e fun _ x => ¬ Paired x) ∨ Steady.Rare l e
def Slip : Prop := Amiss l e ∨ Clash l e
/-- No mark so far is such an event or a clash. -/
def Still : Prop := ¬ Ever l Slip
/-- Some mark meets P after marks with no such event and no clash. -/
def Leads (P : List (Mark L CT) → Mark L CT → Prop) : Prop := Ever l fun t e => P t e ∧ Still t
end
section
variable {l l' : List (Mark L CT)} {e e' : Mark L CT} {h h' : Label L CT} {k k' : Key} {x x' : PrfIn CT}
theorem Slip.off (a : Slip l e) : Off l e := a.imp_left (.imp_left fun ⟨c, u⟩ =>
  ⟨u.imp (fun ⟨k, x, h, x', _, u⟩ => ⟨k, x, h, x', u⟩) fun ⟨h, k, x, x', _, u⟩ => ⟨h, k, x, x', u⟩, c⟩)
theorem First.leads {P} (a : First l P) : Leads l P :=
  let ⟨e, t, i, p, c⟩ := a; ⟨e, t, i, p, fun ⟨e', t', j, z⟩ => c ⟨e', t', j, z.off⟩⟩
theorem Slip.guess (g : Guessed l e fun _ x => ¬ Paired x) : Slip l e := (Classical.em _).elim .inr fun c => .inl (.inl ⟨c, g⟩)
theorem Slip.names (a : e.Claims h k x) (n : h' ≠ h) (m : e' ∈ l) (b : e'.Claims h' k x) : Slip l e :=
  (Classical.em _).elim .inr fun c => .inl (by unfold Amiss Steady.Rare; (iterate 5 right); exact .inl ⟨c, h, h', k, x, a, n, e', m, b⟩)
theorem paired_tag (t : tagOf x' = tagOf x) (p : Paired x') : Paired x := by
  cases x' <;> first | exact p.elim | exact Single.eq (by trivial) t.symm ▸ p
theorem Still.head (c : Still (e :: l)) : ¬ Slip l e := fun o => c (ever_cons.2 (.inl o))
theorem Still.tail (c : Still (e :: l)) : Still l := fun o => c (ever_cons.2 (.inr o))
theorem Still.suffix (c : Still l) (s : l' <:+ l) : Still l' := fun ⟨a, t, s', p⟩ => c ⟨a, t, s'.trans s, p⟩
namespace Still
variable (c : Still l)
include c
theorem one (m : e ∈ l) : ∃ t, (∀ a ∈ t, a ∈ l) ∧ ¬ Slip t e :=
  let ⟨p, t, z⟩ := List.append_of_mem m; ⟨t, fun a i => by simp [z, i], (c.suffix ⟨p, z.symm⟩).head⟩
/-- Of two marks, one is no rare event and no clash beside the other. -/
theorem apart (m : e ∈ l) (m' : e' ∈ l) (n : e ≠ e') : ∃ t ⊆ l, e' ∈ t ∧ ¬ Slip t e ∨ e ∈ t ∧ ¬ Slip t e' := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rcases List.mem_cons.1 m with u | m <;> rcases List.mem_cons.1 m' with u' | m'
    · exact absurd (u.trans u'.symm) n
    · exact ⟨l, List.subset_cons_self .., .inl ⟨m', u ▸ c.head⟩⟩
    · exact ⟨l, List.subset_cons_self .., .inr ⟨m, u' ▸ c.head⟩⟩
    · exact let ⟨t, i, o⟩ := ih c.tail m m'; ⟨t, fun _ y => List.mem_cons_of_mem _ (i y), o⟩
theorem two (m : e ∈ l) (m' : e' ∈ l) (o : ∀ t, e' ∈ t → Slip t e) (o' : ∀ t, e ∈ t → Slip t e') : e = e' :=
  not_not.1 fun n => let ⟨t, _, z⟩ := c.apart m m' n; z.elim (fun z => z.2 (o t z.1)) fun z => z.2 (o' t z.1)
theorem even : .odd ∉ l := fun m => let ⟨_, _, o⟩ := c.one m; o (.inr (.inl rfl))
theorem nonzero : .zero ∉ l := fun m => let ⟨_, _, o⟩ := c.one m; o (.inl (by unfold Amiss Steady.Rare; (iterate 6 right); rfl))
/-- A name has one key. -/
theorem one_key (a : Claimed l h k x) (b : Claimed l h k' x') : k = k' := by
  obtain ⟨e, m, a⟩ := a; obtain ⟨e', m', b⟩ := b
  by_contra n
  obtain rfl := c.two m m' (fun t i => .inr <| .inr ⟨h, k, x, .inl a, .inr (.inr (.inl ⟨k', Ne.symm n, x', e', i, .inl b⟩))⟩)
    fun t i => .inr <| .inr ⟨h, k', x', .inl b, .inr (.inr (.inl ⟨k, n, x, e, i, .inl a⟩))⟩
  exact n (a.unique b).2.1
/-- A key has one name on the inputs that go together. -/
theorem one_owner (a : Claimed l h k x) (b : Claimed l h' k x') (t : tagOf x' = tagOf x) : h = h' := by
  obtain ⟨e, m, a⟩ := a; obtain ⟨e', m', b⟩ := b
  by_contra n
  refine n (a.unique (?_ : e.Claims h' k x')).1
  by_cases w : Twofold x
  · obtain rfl := w.single.eq t
    exact c.two m m' (fun _ i => .names a (Ne.symm n) i b) (fun _ i => .names b n i a) ▸ b
  · exact c.two m m' (fun _ i => .inr <| .inr ⟨h, k, x, .inl a, .inl ⟨w, h', Ne.symm n, k, x', t, e', i, .inl b⟩⟩)
      (fun _ i => .inr <| .inr ⟨h', k, x', .inl b, .inl ⟨not_twofold w t, h, n, k, x, t.symm, e, i, .inl a⟩⟩) ▸ b
theorem kept {s a b} (m : Claimed l (.hk s) k (.coinKey a b)) : .kept s k a b ∈ l := by
  obtain ⟨e, m, z⟩ := m
  unfold Mark.Claims at z
  split at z
  · obtain ⟨rfl, rfl, rfl⟩ := z
    obtain ⟨t, i, o⟩ := c.one m
    by_contra n
    exact o (.inr <| .inr ⟨_, _, _, .inl ⟨rfl, rfl, rfl⟩, by (iterate 6 right); exact .inl ⟨s, a, b, rfl, fun j => n (i _ j)⟩⟩)
  · obtain ⟨⟨⟩, rfl, ⟨⟩⟩ := z; exact m
  · exact z.elim
end Still
end

/-! ## The bound for one class -/
/-- For callers that look, the first such event is of the class P with chance at most b. -/
def Share (P : ∀ {L : Line} {CT : Type}, List (Mark L CT) → Mark L CT → Prop) (b : (L : Line) → ℝ → ℝ → ℕ → ℕ → (L.Place → ℕ) → ℝ) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) B δ γ (q m : ℕ) n, (∀ i, Meek (.first L q m n) (B i)) →
    kem.Fails δ → kem.Spread γ → (viewed F fun _ l => Leads l P).chance B ≤ b L δ γ q m n
theorem Share.part {P b} (a : Share P b) : Part P fun {_ L _} _ _ => b L := fun E L kem F B δ γ q m n o u v w => by
  refine le_trans ?_ (a E L kem F (fun i => blind (B i)) δ γ q m n (fun i => (tame_first o w i).meek) u v)
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), hidden_eq, viewed_eq]
  simp only [run, serve_blind]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => run_mono (fun _ => ind_mono First.leads) _
end Graupel.Reshare.Moves.Rare
