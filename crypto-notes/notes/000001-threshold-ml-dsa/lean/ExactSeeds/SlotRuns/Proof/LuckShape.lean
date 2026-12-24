import ExactSeeds.SlotRuns.Proof.LuckDefs
import ExactSeeds.SlotRuns.Proof.LuckMemory
/-! What one ask does to the memory, the values and the table in the first middle game. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf leaves_all leaves_bind leaves_then leaves_map leaves_mono challenges_eq)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

variable {L : BoxLog X.G}
theorem Order.ground {p : X.Pub} {pend} (o : Order p pend) (f : Filled p.st) : Ground p.m p.st p.T := by
  have hC : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
  have reqs (b : ℕ) : p.m.reqs[b]? = reqOf p.st b := by rw [o.reqs, List.getElem?_map]; rfl
  refine ⟨o.tidy, reqs, o.going, fun b h => o.reach.batches.going ((o.going b).1 h), fun k => ⟨(o.known k).1, fun b => ?_⟩,
    fun b r k j e x hx n => ?_, fun x h => ?_, fun j b h e => ?_⟩
  · exact by_contra fun h => (o.known k).2 b ((o.going b).1 h)
  · exact (o.going _).2 (o.reach.batches.passed (j.passed X.fits.profile hC o.reach.items ⟨r, reqs b ▸ e, hx⟩ n))
  · obtain ⟨r, e, -⟩ := o.reach.batches.going ((o.going _).1 h)
    rw [f.parts x r ((o.going _).1 h) e, partsAt, reqs, e, List.getD_eq_getElem?_getD]; rfl
  · obtain ⟨r, e', -⟩ := (o.reach.items j).fits h
    simp [e] at e'
theorem Inv.ground {s s'} (h : Inv μ none s s') : Ground s.1.1 s.1.2 s.2.2 := by
  have g := h.order.ground h.tied.filled
  rw [h.tied.same]
  exact ⟨g.tidy, g.reqs, g.going, g.joined, g.known, g.carried, g.parts, g.named⟩

theorem quiet_boxed : Quiet Sum.isRight (X.boxed μ) where
  rules _ _ := memory_calls_none ..
  macs _ _ _ _ := (Prog.Calls.call_zero (R := Left.Ans X) rfl 0).map
  admits _ _ _ _ _ := (Prog.Calls.call_zero (R := Left.Ans X) rfl 0).map
  passes _ _ _ _ _ := (Prog.Calls.call_zero (R := Left.Ans X) rfl 0).map
  sends _ _ _ _ _ := (Prog.Calls.call_zero (R := Left.Ans X) rfl 0).map
theorem left_calls (x : X.In) (s) : (X.leftFront μ x s).Calls Sum.isRight (hashing x).toNat := by
  unfold leftFront
  refine (front_calls ?_ ?_ ?_ quiet_boxed x s).mono (Nat.one_mul _).le
  exacts [fun y => y.elim, fun _ => Prog.Calls.call_one (R := Left.Ans X) _, fun _ => trivial]

/-- The parts of the memory that the potential reads stay. -/
def Stays (m m' : X.Mem) : Prop := m'.digest = m.digest ∧ m'.reqs = m.reqs ∧ m'.offers = m.offers ∧ m'.known = m.known
theorem calm_of (k : Stays m m') (s : Still st st') : Calm m st m' st' :=
  ⟨k.1, s.1, fun _ _ e => k.2.1 ▸ e, fun _ _ e => ⟨k.2.2.1 ▸ e, s.joined⟩, .inl k.2.2.2⟩
/-- A calm end of an ask that shows no digest. -/
def Mild (m : X.Mem) (st : X.St) (r : X.G.Answer X.ρ × X.Mem × X.St) : Prop := Calm m st r.2.1 r.2.2 ∧ ∀ g, r.1 ≠ .digest g
theorem any_leaf {α : Type} (p : Prog X.Left (Left.Ans X) α) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
theorem leaves_branch {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog X.Left (Left.Ans X) α} (h : Leaves P p)
    (h' : Leaves P p') : Leaves P (if c then p else p') := by split <;> assumption
theorem rules_still {x} (h : Plain x) (s : Still st st') : Leaves (fun r => Still st r.2) ((X.boxed μ).rules x st') :=
  leaves_mono (still_memory h st') fun _ => s.trans
theorem mild_closes (k : Stays m m') (s : Still st st') (i n) : Leaves (Mild m st) (closes (X.boxed μ) m' i n st') :=
  leaves_map (rules_still (x := .closeRun i n) trivial s) fun _ h => ⟨calm_of k h, nofun⟩
theorem mild_speaks (k : Stays m m') (s : Still st st') (i n u l) : Leaves (Mild m st) (speaks X.pk (X.boxed μ) m' i n u l st') :=
  leaves_map (P := fun r => r.2 = st') (leaves_map (any_leaf _) fun _ _ => rfl) fun _ h => ⟨calm_of k (h ▸ s), nofun⟩
theorem fold_still (i n) (l : List Reply) (y : Protocol.Answer X.ρ × X.St) (s : Still st y.2) :
    Leaves (fun r => Still st r.2) (l.foldlM (fun s z => (X.boxed μ).rules (.reply i n z) s.2) y) := by
  induction l generalizing y with
  | nil => exact s
  | cons z l ih => exact leaves_bind (rules_still (x := .reply i n z) trivial s) ih
theorem mild_plain (g : Ground m st T) (x) : Leaves (Mild m st) (X.leftFront μ (.inr (.plain x)) (m, st)) := by
  have hC : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
  have pass {m' x} (k : Stays m m') (h : Plain x) :
      Leaves (Mild m st) ((fun y => (Answer.plain y.1, m', y.2)) <$> (X.boxed μ).rules x st) :=
    leaves_map (rules_still h (.refl _)) fun _ h => ⟨calm_of k h, nofun⟩
  cases x with
  | approve | spoil | closeAttempt | drop | closeRun | restart => exact pass ⟨rfl, rfl, rfl, rfl⟩ trivial
  | join i b =>
    refine leaves_map (join_memory (cap := X.cap) (H := X.H) (a := X.a) (s := X.s) i b st) fun r h => ⟨⟨rfl, h.1, fun _ _ => id, fun d y e => ?_, .inl rfl⟩, nofun⟩
    obtain ⟨e, n⟩ := Option.filter_eq_some_iff.1 e
    exact ⟨e, h.2 _ (by simpa using n)⟩
  | name r =>
    refine ⟨⟨rfl, rfl, fun b q e => ?_, fun d y e => ⟨e, fun ⟨q, e', c, k⟩ => ?_⟩, .inl rfl⟩, nofun⟩
    · show (m.reqs ++ [r])[b]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
    · obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.exists_honest hC (P := q.prep) (by have := X.fits.profile.online; omega)
      obtain ⟨q', e''⟩ := Option.ne_none_iff_exists'.1 (g.named j y.b (k j hj hc))
      refine ⟨q, ?_, c, k⟩
      obtain ⟨B, hB, -⟩ := Option.map_eq_some_iff.1 e''
      have : (st.batches ++ [⟨r, false, false, false⟩])[y.b]? = st.batches[y.b]? :=
        List.getElem?_append_left (List.getElem?_eq_some_iff.1 hB).1
      rw [← e']
      exact congrArg _ this.symm
  | _ => exact ⟨calm_of ⟨rfl, rfl, rfl, rfl⟩ (.refl _), nofun⟩
theorem mild_ask (g : Ground m st T) (x : X.G.Ask X.ρ) (ho : ∀ y, x ≠ .offer y) (hn : ∀ d, x ≠ .go d) :
    Leaves (Mild m st) (X.leftFront μ (.inr x) (m, st)) := by
  have k : Stays m m := ⟨rfl, rfl, rfl, rfl⟩
  have no : Mild m st (.refused, m, st) := ⟨calm_of k (.refl _), nofun⟩
  cases x with
  | offer y => exact (ho y rfl).elim
  | go d => exact (hn d rfl).elim
  | plain x => exact mild_plain g x
  | fix known key =>
    simp only [leftFront, front]
    split_ifs with e
    · exact ⟨⟨rfl, rfl, fun _ _ => id, fun _ _ e => ⟨e, id⟩, .inr e⟩, nofun⟩
    · exact no
  | verdict i b pass points =>
    refine leaves_bind (rules_still (x := .verdict i b pass) trivial (.refl _)) fun r h => ?_
    split
    · refine ⟨calm_of ?_ h, nofun⟩
      dsimp only
      split_ifs
      exacts [k, k]
    · exact ⟨calm_of k h, nofun⟩
  | start i r =>
    refine leaves_branch (leaves_bind (rules_still (x := .start i r) trivial (.refl _)) fun r h => ?_) no
    split
    · refine leaves_then fun y => leaves_branch ?_ (mild_speaks (by exact k) h _ _ _ _)
      exact leaves_map (P := fun r => Still st r.2) (leaves_map (any_leaf _) fun _ _ => h) fun _ h => ⟨calm_of k h, nofun⟩
    · exact ⟨calm_of k h, nofun⟩
  | approved i n y =>
    simp only [leftFront, front]
    split
    · refine leaves_bind (P := fun r => r.2 = st) (leaves_map (any_leaf _) fun _ _ => rfl) ?_
      rintro ⟨ok, _⟩ rfl
      dsimp only
      split_ifs
      · exact leaves_bind (rules_still (x := .approved i n) trivial (.refl _)) fun r h => mild_speaks k h _ _ _ _
      · exact mild_closes k (.refl _) _ _
    · exact no
  | reply i n e y =>
    simp only [leftFront, front]
    split
    · rename_i u _
      have cl := mild_closes (μ := μ) k (.refl st) i n
      have one : Leaves (fun r => r.2 = st) (y.elim (pure (False, st)) ((X.boxed μ).passes m i u · st)) := by
        cases y
        exacts [rfl, leaves_map (any_leaf _) fun _ _ => rfl]
      split
      all_goals
        refine leaves_bind (P := fun r => r.2 = st) (by first | exact one | exact rfl) ?_
        rintro ⟨ok, _⟩ rfl
        refine leaves_branch cl (leaves_then fun w => leaves_branch cl (leaves_then fun ch => ?_))
        exact leaves_bind (fold_still i n _ _ (.refl _)) fun r h => leaves_branch ⟨calm_of k h, nofun⟩ (mild_speaks k h _ _ _ _)
    · exact no
/-- All asks but offers and the ask that lets a batch go on are calm. -/
theorem left_calm (g : Ground m st T) (x : X.In) (o : offering x = false) (n : ∀ d, x ≠ .inr (.go d)) :
    Leaves (fun r => Calm m st r.2.1 r.2.2 ∧ X.drew x r.1 = none) (X.leftFront μ x (m, st)) := by
  rcases x with (y | z) | x
  · exact y.elim
  · exact leaves_map (any_leaf _) fun _ _ => ⟨calm_of ⟨rfl, rfl, rfl, rfl⟩ (.refl _), rfl⟩
  · refine leaves_mono (mild_ask g x (fun y e => by simp [e, offering] at o) fun d e => n d (e ▸ rfl)) fun ⟨y, r⟩ h => ⟨h.1, ?_⟩
    cases y <;> first | rfl | exact (h.2 _ rfl).elim
theorem mid_offer (y) : X.mid μ (.inr (.offer y)) ((m, st), L, T) = .pure (.refused, (m, st), L, T) ∨
    (m.known ≠ none ∧ X.mid μ (.inr (.offer y)) ((m, st), L, T) = (unif X.G.Dg).map fun g => (.digest g, (m.offer g y, st), L, T)) := by
  simp only [mid, under, leftFront, front]
  split_ifs with k
  · exact .inl (PMF.pure_map _ _)
  · refine .inr ⟨k, ?_⟩
    rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
/-- A program with no call leaves the state of its host. -/
theorem law_quiet {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R α} (hp : p.Calls (fun _ => true) 0)
    (s s₀ : σ) : lawWith h p s = ((lawWith h p s₀).map Prod.fst).map (·, s) := by
  induction p with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hp b))
  | ask x k ih => exact absurd hp.1 (by simp)
theorem mid_go (G : Ground m st T) (g) : X.mid μ (.inr (.go g)) ((m, st), L, T) = .pure (.refused, (m, st), L, T) ∨
    ∃ (y : X.G.Offer X.ρ) (r : BatchReq X.Γ.N) (f : Held X.ρ → X.St), m.offers g = some y ∧ m.reqs[y.b]? = some r ∧ Ripe m st g y.b ∧
      (∀ h, (f h).values = h ∧ ∀ b, Joined X.C (f h) b → Joined X.C st b) ∧
      X.mid μ (.inr (.go g)) ((m, st), L, T) = (X.goLaw y.b r y.z y.named st.values).map fun h =>
        (.plain .done, ({ m with digest := update m.digest y.b (some g) }, f h), L, T) := by
  simp only [mid, under, leftFront, front]
  split
  · rename_i y o
    simp only [boxed, memory, Protocol.host]
    split
    · rename_i B e
      split_ifs with k
      · have r : reqOf st y.b = some B.req := ExactSeeds.Proof.reqOf_eq e
        refine .inr ⟨y, B.req, fun h => { st with
          batches := st.batches.set y.b { B with going := true }, count := st.count + B.req.attempts.length
          owner := fun x => if x ∈ partsOf B.req .kept then some (y.b, (partsOf B.req .kept).idxOf x) else st.owner x
          values := h }, o, (G.reqs _).trans r, ⟨by_contra fun d => ?_, ⟨_, r, k.2.1, k.2.2.1⟩, y, o, rfl⟩,
          fun h => ⟨rfl, fun b ⟨q, e', c⟩ => ⟨q, (reqOf_set (B' := { B with going := true }) e rfl rfl b).symm.trans e', c⟩⟩, ?_⟩
        · obtain ⟨B', e', c⟩ := (G.going _).1 d
          obtain rfl : B = B' := by simpa [e] using e'
          simp [k.1] at c
        · simp only [bind_assoc, pure_bind]
          rw [lawWith_seq, law_quiet _ (quiet_go ..) _ (.start, fun _ => none), goLaw, PMF.map_bind, PMF.bind_map]
          simp only [Function.comp_def, lawWith_pure, PMF.pure_map]
          rfl
      · exact .inl (PMF.pure_map _ _)
    · exact .inl (PMF.pure_map _ _)
  · exact .inl (PMF.pure_map _ _)
end ExactSeeds.SlotRuns.Proof.Setup
