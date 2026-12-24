import ExactSeeds.Robust.Proof.LuckCalls
import ExactSeeds.SlotRuns.Proof.LuckShape
/-! What one ask does to the memory, the values and the table in the second middle game. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_map leaves_mono)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb} {y y' : X.Party} {L : X.BoxLog}

theorem order_ground {p : X.Pub} {pend} (o : Order p pend) (f : Filled p.st) : Ground p.m p.st p.T := by
  have hC : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
  have reqs (b : ℕ) : p.m.reqs[b]? = reqOf p.st b := by rw [o.reqs, List.getElem?_map]; rfl
  refine ⟨o.tidy, reqs, o.going, fun b h => o.reach.batches.going ((o.going b).1 h), fun k => ⟨(o.known k).1, fun b => ?_⟩,
    fun b r k j e x hx n => ?_, fun x h => ?_, fun j b h e => ?_, o.shown⟩
  · exact by_contra fun h => (o.known k).2 b ((o.going b).1 h)
  · exact (o.going _).2 (o.reach.batches.passed (j.passed X.fits.profile hC o.reach.items ⟨r, reqs b ▸ e, hx⟩ n))
  · obtain ⟨r, e, -⟩ := o.reach.batches.going ((o.going _).1 h)
    rw [f.parts x r ((o.going _).1 h) e, partsAt, reqs, e, List.getD_eq_getElem?_getD]; rfl
  · obtain ⟨r, e', -⟩ := (o.reach.items j).fits h
    simp [e] at e'
theorem inv_ground {s s'} (h : Inv μ none s s') : Ground s.1.1 s.1.2.1.1 s.2.2 := by
  have g := order_ground h.order h.tied.filled
  rw [h.tied.same]
  exact ⟨g.tidy, g.reqs, g.going, g.joined, g.known, g.carried, g.parts, g.named, g.shown⟩

/-- The parts of the memory that the potential reads stay. -/
def Stays (m m' : X.Mem) : Prop :=
  m'.digest = m.digest ∧ m'.reqs = m.reqs ∧ m'.offers = m.offers ∧ m'.known = m.known ∧ m'.shown = m.shown
theorem calm_of (k : Stays m m') (s : Still st st') : Calm m st m' st' :=
  ⟨k.1, s.1, fun _ _ e => k.2.1 ▸ e, fun _ _ e => ⟨k.2.2.1 ▸ e, s.joined⟩, .inl k.2.2.2.1, k.2.2.2.2⟩
/-- A calm end of an ask that shows no digest. -/
def Mild (m : X.Mem) (st : X.St) (r : X.G.Answer X.ρ × X.Mem × X.Party) : Prop := Calm m st r.2.1 r.2.2.1.1 ∧ ∀ g, r.1 ≠ .digest g
theorem any_leaf {α : Type} (p : Prog X.Left (Left.Ans X) α) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
theorem leaves_branch {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog X.Left (Left.Ans X) α} (h : Leaves P p)
    (h' : Leaves P p') : Leaves P (if c then p else p') := by split <;> assumption
section Side
variable (s : Still st y.1.1)
include s
theorem rules_still {x} (h : Plain x) : Leaves (fun r => Still st r.2.1.1) ((X.boxed μ).rules x y) :=
  leaves_map (P := fun r : _ × X.St × X.G.tallies.State => Still st r.2.1) (leaves_map (still_memory h y.1.1) fun _ => s.trans) fun _ h => h
theorem sends_still (i u l) : Leaves (fun r => Still st r.2.1.1) ((X.boxed μ).sends m i u l y) :=
  leaves_map (P := fun r : _ × X.St × X.G.tallies.State => Still st r.2.1) (leaves_then fun _ => s) fun _ h => h
theorem commits_still (i u x) : Leaves (fun r => Still st r.2.1.1) ((X.boxed μ).commits m i u x y) :=
  leaves_map (P := fun r : _ × X.St × X.G.tallies.State => Still st r.2.1)
    (leaves_branch (leaves_then fun _ => leaves_map (any_leaf _) fun _ _ => s) s) fun _ h => h
theorem reveals_still (i g root) : Leaves (fun r => Still st r.2.1.1) ((X.boxed μ).reveals i g root y) := s
theorem passes_still (i g E) : Leaves (fun r => Still st r.2.1.1) ((X.boxed μ).passes i g E y) :=
  leaves_map (P := fun r : _ × X.St × X.G.tallies.State => Still st r.2.1) (leaves_map (any_leaf _) fun _ _ => s) fun _ h => h
theorem proves_still (j d S) : Leaves (fun r => Still st r.2.1.1) ((X.boxed μ).proves m j d S y) := leaves_map (any_leaf _) fun _ _ => s
theorem answers_still (l x d) : Leaves (fun r => Still st r.2.1.1) ((X.boxed μ).answers m l x d y) := leaves_map (any_leaf _) fun _ _ => s
theorem mild_closes (k : Stays m m') (i au n) : Leaves (Mild m st) (closes (X.boxed μ) m' i au n y) :=
  leaves_map (P := fun r : X.Party => Still st r.1.1)
    (leaves_branch s (leaves_map (rules_still s (x := .closeRun i n) trivial) fun _ h => h)) fun _ h => ⟨calm_of k h, nofun⟩
theorem mild_speaks (k : Stays m m') (i n u l root) : Leaves (Mild m st) (speaks X.pk (X.boxed μ) m' i n u l root y) := by
  refine leaves_bind (sends_still s i u l) fun r h => leaves_branch (leaves_bind (reveals_still h _ _ _) fun r h => ?_)
    (leaves_bind (P := fun r => Still st r.2.1.1) ?_ fun r h => ⟨calm_of k h, nofun⟩)
  · obtain ⟨_ | z, x⟩ := r
    exacts [mild_closes h k _ _ _, ⟨calm_of k h, nofun⟩]
  · cases u.check X.pk.2
    exacts [h, commits_still h _ _ _]
end Side
theorem fold_still (i n) (l : List Reply) (w : Robust.Answer X.ρ × X.Party) (s : Still st w.2.1.1) :
    Leaves (fun r => Still st r.2.1.1) (l.foldlM (fun s z => (X.boxed μ).rules (.reply i n z) s.2) w) := by
  induction l generalizing w with
  | nil => exact s
  | cons z l ih => exact leaves_bind (rules_still s (x := .reply i n z) trivial) ih
theorem mild_takes (s : Still st y.1.1) (i n u e root) :
    Leaves (Mild m st) (takes X.leftCall (fun y => pure (X.H y)) X.pk (X.boxed μ) m i n u e root y) := by
  have k : Stays m m := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine leaves_then fun w => leaves_branch (mild_closes s k _ _ _) ?_
  split
  · exact leaves_branch (mild_closes s k _ _ _) (mild_speaks s k _ _ _ _ _)
  · refine leaves_then fun ch => leaves_branch (mild_closes s k _ _ _) (leaves_bind (fold_still i n _ _ s) fun r h => ?_)
    exact leaves_branch ⟨calm_of k h, nofun⟩ (mild_speaks h (by exact k) _ _ _ _ _)
theorem mild_plain (g : Ground m y.1.1 T) (x) : Leaves (Mild m y.1.1) (X.leftFront μ (.inr (.plain x)) (m, y)) := by
  have hC : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
  have pass {m' x} (k : Stays m m') (h : Plain x) :
      Leaves (Mild m y.1.1) ((fun w => (Engine.Answer.plain w.1, m', w.2)) <$> (X.boxed μ).rules x y) :=
    leaves_map (rules_still (.refl _) h) fun _ h => ⟨calm_of k h, nofun⟩
  cases x with
  | approve | spoil | closeAttempt | drop | closeRun | restart => exact pass ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial
  | join i b =>
    refine leaves_map (leaves_map (leaves_map (join_memory (G := X.G) (cap := X.cap) (H := X.H) (a := X.a) (s := X.s) i b y.1.1)
      (P' := fun r => r.2.1.values = y.1.1.values ∧ ∀ c ≠ b, Joined X.C r.2.1 c → Joined X.C y.1.1 c) fun _ h => h)
      (P' := fun r => r.2.1.1.values = y.1.1.values ∧ ∀ c ≠ b, Joined X.C r.2.1.1 c → Joined X.C y.1.1 c) fun _ h => h)
      fun r h => ⟨⟨rfl, h.1, fun _ _ => id, fun d o e => ?_, .inl rfl, rfl⟩, nofun⟩
    obtain ⟨e, n⟩ := Option.filter_eq_some_iff.1 e
    exact ⟨e, h.2 _ (by simpa using n)⟩
  | name r =>
    refine ⟨⟨rfl, rfl, fun b q e => ?_, fun d o e => ⟨e, fun ⟨q, e', c, k⟩ => ?_⟩, .inl rfl, rfl⟩, nofun⟩
    · show (m.reqs ++ [r])[b]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
    · obtain ⟨j, hj, hc⟩ := exists_honest hC (P := q.prep) (by omega)
      obtain ⟨q', e''⟩ := Option.ne_none_iff_exists'.1 (g.named j o.b (k j hj hc))
      refine ⟨q, ?_, c, k⟩
      obtain ⟨B, hB, -⟩ := Option.map_eq_some_iff.1 e''
      have : (y.1.1.batches ++ [⟨r, false, false, false⟩])[o.b]? = y.1.1.batches[o.b]? :=
        List.getElem?_append_left (List.getElem?_eq_some_iff.1 hB).1
      rw [← e']
      exact congrArg _ this.symm
  | _ => exact ⟨calm_of ⟨rfl, rfl, rfl, rfl, rfl⟩ (.refl _), nofun⟩
theorem mild_ask (g : Ground m y.1.1 T) (x : X.G.Ask X.ρ) (ho : ∀ o, x ≠ .offer o) (hn : ∀ d, x ≠ .go d) :
    Leaves (Mild m y.1.1) (X.leftFront μ (.inr x) (m, y)) := by
  have k : Stays m m := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have no : Mild m y.1.1 (.refused, m, y) := ⟨calm_of k (.refl _), nofun⟩
  cases x with
  | offer o => exact (ho o rfl).elim
  | go d => exact (hn d rfl).elim
  | plain x => exact mild_plain g x
  | fix known key =>
    simp only [leftFront, front]
    split_ifs with e
    · exact ⟨⟨rfl, rfl, fun _ _ => id, fun _ _ e => ⟨e, id⟩, .inr e, rfl⟩, nofun⟩
    · exact no
  | verdict i b pass points =>
    refine leaves_bind (rules_still (x := .verdict i b pass) (.refl _) trivial) fun r h => ?_
    split
    · refine ⟨calm_of ?_ h, nofun⟩
      dsimp only
      split_ifs
      exacts [k, k]
    · exact ⟨calm_of k h, nofun⟩
  | start i r l =>
    refine leaves_branch (leaves_bind (rules_still (x := .start i r) (.refl _) trivial) fun r h => ?_) no
    split
    · exact leaves_then fun w => mild_speaks h (by exact k) _ _ _ _ _
    · exact ⟨calm_of k h, nofun⟩
  | audit i l =>
    simp only [leftFront, front]
    split
    · refine leaves_bind (rules_still (x := .audit i _) (.refl _) trivial) fun r h => ?_
      split
      · exact leaves_then fun w => mild_speaks h (by exact k) _ _ _ _ _
      · exact ⟨calm_of k h, nofun⟩
    · exact no
  | reply i au n e root list =>
    simp only [leftFront, front]
    split
    · refine leaves_branch (leaves_bind (P := fun r => Still y.1.1 r.2.1.1) ?_ fun r h =>
        leaves_branch (mild_closes h k _ _ _) (leaves_branch ⟨calm_of k h, nofun⟩ (mild_takes h _ _ _ _ _)))
        (mild_takes (.refl _) _ _ _ _ _)
      cases list
      exacts [.refl _, passes_still (.refl _) _ _ _]
    · exact no
  | account j l =>
    refine leaves_branch (leaves_then fun d => ?_) no
    split
    · exact ⟨calm_of k (.refl _), nofun⟩
    · refine leaves_bind (proves_still (.refl _) _ _ _) fun r h => ?_
      obtain ⟨_ | t, x⟩ := r
      exacts [⟨calm_of k h, nofun⟩, leaves_then fun _ => ⟨calm_of k h, nofun⟩]
  | answer l x =>
    exact leaves_branch (leaves_then fun d =>
      leaves_branch (leaves_map (answers_still (.refl _) _ _ _) fun _ h => ⟨calm_of k h, nofun⟩) no) no
/-- All asks but offers and the ask that lets a batch go on are calm. -/
theorem left_calm (g : Ground m y.1.1 T) (x : X.In) (o : offering x = false) (n : ∀ d, x ≠ .inr (.go d)) :
    Leaves (fun r => Calm m y.1.1 r.2.1 r.2.2.1.1 ∧ X.drew x r.1 = none) (X.leftFront μ x (m, y)) := by
  rcases x with (w | z) | x
  · exact w.elim
  · exact leaves_map (any_leaf _) fun _ _ => ⟨calm_of ⟨rfl, rfl, rfl, rfl, rfl⟩ (.refl _), rfl⟩
  · refine leaves_mono (mild_ask g x (fun w e => by simp [e, offering] at o) fun d e => n d (e ▸ rfl)) fun ⟨w, r⟩ h => ⟨h.1, ?_⟩
    cases w <;> first | rfl | exact (h.2 _ rfl).elim
theorem mid_offer (o) : X.mid μ (.inr (.offer o)) ((m, y), L, T) = .pure (.refused, (m, y), L, T) ∨
    (m.known ≠ none ∧ X.mid μ (.inr (.offer o)) ((m, y), L, T) = (unif X.G.Dg).map fun g => (.digest g, (m.offer g o, y), L, T)) := by
  simp only [mid, under, leftFront, front]
  split_ifs with k
  · exact .inl (PMF.pure_map _ _)
  · refine .inr ⟨k, ?_⟩
    rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
theorem mid_go (G : Ground m y.1.1 T) (g) : X.mid μ (.inr (.go g)) ((m, y), L, T) = .pure (.refused, (m, y), L, T) ∨
    ∃ (o : X.G.Offer X.ρ) (r : BatchReq X.Γ.N) (f : Held X.ρ → X.St), m.offers g = some o ∧ m.reqs[o.b]? = some r ∧ Ripe m y.1.1 g o.b ∧
      (∀ h, (f h).values = h ∧ ∀ b, Joined X.C (f h) b → Joined X.C y.1.1 b) ∧
      X.mid μ (.inr (.go g)) ((m, y), L, T) = (goLaw X o.b r o.z o.named y.1.1.values).map fun h =>
        (.plain .done, ({ m with digest := update m.digest o.b (some g) }, (f h, y.1.2), y.2), L, T) := by
  obtain ⟨⟨st, s⟩, d⟩ := y
  simp only [mid, under, leftFront, front]
  split
  · rename_i o e₀
    simp only [boxed, withAccounts, parties, memory, host]
    split
    · rename_i B e
      split_ifs with k
      · have r : reqOf st o.b = some B.req := reqOf_eq e
        refine .inr ⟨o, B.req, fun h => { st with
          batches := st.batches.set o.b { B with going := true }, count := st.count + B.req.attempts.length
          owner := fun x => if x ∈ partsOf B.req .kept then some (o.b, (partsOf B.req .kept).idxOf x) else st.owner x
          values := h }, e₀, (G.reqs _).trans r, ⟨by_contra fun d => ?_, ⟨_, r, k.2.1, k.2.2.1⟩, o, e₀, rfl⟩,
          fun h => ⟨rfl, fun b ⟨q, e', c⟩ => ⟨q, (reqOf_set (B' := { B with going := true }) e rfl rfl b).symm.trans e', c⟩⟩, ?_⟩
        · obtain ⟨B', e', c⟩ := (G.going _).1 d
          obtain rfl : B = B' := by simpa [e] using e'
          simp [k.1] at c
        · simp only [map_bind, map_pure, bind_assoc, pure_bind]
          rw [lawWith_seq, SlotRuns.Proof.Setup.law_quiet _ (quiet_go ..) _ X.leftStart.2, goLaw, PMF.map_bind, PMF.bind_map]
          simp only [Function.comp_def, lawWith_pure, PMF.pure_map]
          rfl
      · exact .inl (PMF.pure_map _ _)
    · exact .inl (PMF.pure_map _ _)
  · exact .inl (PMF.pure_map _ _)
end ExactSeeds.Robust.Proof.Setup.Luck
