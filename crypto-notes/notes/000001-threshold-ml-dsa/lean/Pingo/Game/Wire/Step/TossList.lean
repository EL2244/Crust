import Pingo.Game.Wire.Step.TossAll
import Pingo.Game.Wire.Logic
import Pingo.Game.Wire.Frame

/-! # Pingo: the listing of a label in the mirror -/
noncomputable section
namespace Pingo.Game.Toss
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {X : Ctx Γ} {C : Finset (Party Γ)} {V : Touch Γ → Prop} {s s' : Mir Γ} {L L' : Rec Γ} {h : Ghost Γ}
  {pid lst : Dig}

theorem Mild.change (a : Mild s s') (desk : s'.book.desk = s.book.desk) (record : L <:+ L')
    (ledger : ∃ l, s'.ledger = l ++ s.ledger ∧ ∀ e ∈ l, tries e.1 ∨ V (.call e.1)) (lawful : Lawful C s'.truth.tapes s'.ledger)
    (late : ∀ pid, (s.book.late pid → s'.book.late pid) ∧ (s'.book.late pid → s.book.late pid ∨ V (.late pid)))
    (live : ∀ pid, s'.book.live pid = s.book.live pid ∨ s.book.live pid = none ∧ V (.live pid))
    (listed : ∀ c, (s.book.listed c → s'.book.listed c) ∧ (s'.book.listed c → s.book.listed c ∨ ∃ pid, V (.call (.list c pid)))) :
    Change C V s L h s' L' h := by
  have eb := a.book; have et := a.truth
  refine {
    record, ledger, lawful, late, live, listed, table := a.table, foul := fun e => a.foul ▸ e, tapes := a.tapes, fair := ?fair
    started := ?started, passed := ?passed, entered := ?entered, viewed := ?viewed, bound := ?bound, replied := ?replied, opened := ?opened, gated := ?gated, leaf := ?leaf
    cm := ?cm, padded := ?padded, pool := ?pool, approved := ?approved, begun := ?begun, named := ?named, att := ?att, salt := ?salt, made := ?made, sd := ?sd
    pad := ?pad, cover := ?cover, lock := ?lock, pick := ?pick, msgs := ?msgs, owner := fun _ _ => .inl rfl, held := fun _ _ => .inl rfl
    ready := fun _ _ => .inl rfl }
  case salt => rw [et]; exact fun _ _ _ _ v e => ⟨v, e, rfl, rfl, .inl rfl⟩
  case made => rw [et]; exact fun _ _ _ _ e => ⟨fun n => (n e).elim, fun n => (n.2 (a.ledger.leaf.1 n.1)).elim⟩
  case named => rw [desk]; exact fun _ _ _ _ e _ _ => e
  case pool => rw [desk]; exact fun _ _ => .inl rfl
  case approved => rw [desk]; exact fun _ _ => .inl rfl
  case msgs => rw [et]; exact fun _ => .inl
  case fair => rw [et]
  all_goals first
    | (rw [et]; intros; exact .inl rfl)
    | (rw [eb]; intros; first | exact .inl rfl | exact ⟨id, .inl⟩)

/-- The earlier calls under turn on the label are passed on. -/
theorem again_turn (once : L.Once) {P : Other Γ → Prop} (hP : ∀ y, P y → ∃ x d a, y = .digest (.turn lst x d a)) :
    X.Tri (M.again X.C X.p.key X.part P) s L fun _ s' L' => L' = L ∧ ∃ l bad, ¬ bad ∧ s' = { s with
      book := { s.book with calls := s.book.calls.filter fun z => !decide (P z) }, ledger := l ++ s.ledger,
      truth := { s.truth with bad } } ∧ (∀ e ∈ l, ∃ a, e.1 = .tryTurn lst a) ∧ ∀ y ∈ s.book.calls, P y → ¬ s.Hit X.C y := by
  intro r hr
  rw [M.again, M.book_seq, M.change_seq] at hr
  have := M.forM_inv (fun done s' L' => L' = L ∧ ∃ l bad, s' = { s with
      book := { s.book with calls := s.book.calls.filter fun z => !decide (P z) }, ledger := l ++ s.ledger,
      truth := { s.truth with bad } } ∧ (∀ e ∈ l, ∃ a, e.1 = .tryTurn lst a) ∧ ∀ y ∈ done, s.Hit X.C y → bad) _ ?_
    ⟨rfl, [], _, rfl, by simp, by simp⟩ r hr
  · obtain ⟨e, l, bad, e', h₁, h₂⟩ := this
    by_cases b : bad
    · exact .inl (.inr ⟨e ▸ once, e' ▸ b⟩)
    · exact .inr ⟨e, l, bad, b, e', h₁, fun y hy p k => b (h₂ y (List.mem_filter.2 ⟨hy, by simpa using p⟩) k)⟩
  rintro l₁ y l₂ _ _ e ⟨rfl, l, bad, rfl, h₁, h₂⟩ r hr
  have : y ∈ s.book.calls.filter fun z => decide (P z) := e ▸ by simp
  obtain ⟨x, d, a, rfl⟩ := hP y (by simpa using (List.mem_filter.1 this).2)
  simp only [M.guess, M.mem_bind, M.mem_pure] at hr
  obtain ⟨_, _, _, ⟨_, _, _, hr, e⟩, rfl⟩ := hr
  cases e
  rw [M.run_sure (x := .tryTurn lst a) _ _ trivial trivial rfl, PMF.mem_support_pure_iff] at hr
  cases hr
  refine ⟨rfl, _ :: l, _, rfl, fun e he => (List.mem_cons.1 he).elim (fun h => ⟨_, congrArg Sigma.fst h⟩) (h₁ e), fun y hy k => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact .inl (h₂ y hy k)
  · cases List.mem_singleton.1 hy
    have e₁ : Ledger.listed (l ++ s.ledger) = s.ledger.listed ∧ Ledger.layout (l ++ s.ledger) = s.ledger.layout ∧
        ∀ v j, Ledger.Has (l ++ s.ledger) (.point v j) ↔ s.ledger.Has (.point v j) := by
      clear h₂ this
      induction l with
      | nil => exact ⟨rfl, rfl, fun _ _ => .rfl⟩
      | cons e l ih =>
        obtain ⟨a, e'⟩ := h₁ e List.mem_cons_self
        obtain ⟨_, u⟩ := e
        cases e'
        have := ih fun e he => h₁ e (List.mem_cons_of_mem _ he)
        exact ⟨this.1, this.2.1, fun v j => by rw [List.cons_append, Ledger.has_cons, this.2.2]; simp⟩
    refine .inr ?_
    simpa only [Mir.Hit, Ledger.Tossed, e₁.1, e₁.2.1, e₁.2.2] using k

theorem made_mono (a : Mild s s') (w : Ledger.Legal C s'.ledger) {y : Other Γ} (m : s.Made y) : s'.Made y := by
  have l := a.ledger
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> try exact m
  case digest.turn => exact Ledger.ne_none_of (fun _ => w.listed_later l.suffix) m
  all_goals simpa only [Mir.Made, l.layout, l.leaf, l.commit, l.place, l.scene] using m

/-- The label is listed at its first use, and it names one pool. -/
theorem listing {α : Type} {rest : M Γ α} {Q} {Y : Layout Γ} {m} {P : Other Γ → Prop} (H : X.Held h s L) (nc : ¬ L.Clash)
    (hY : s.ledger.layout pid = some Y) (gave : L.Gave (.list pid m) lst) (hP : ∀ y, P y ↔ ∃ x d a, y = .digest (.turn lst x d a))
    (st : Steady rest) (k : ∀ s', X.Held h s' L → Mild s s' → s'.book.desk = s.book.desk →
      Change X.C (· = .call (.list lst pid)) s L h s' L h → s'.ledger.listed lst = some pid → X.Tri rest s' L Q) :
    X.Tri (M.book >>= fun B => if ¬ B.listed lst then
        M.inner X.C X.p.key X.part (.list lst pid) >>= fun _ => M.again X.C X.p.key X.part P >>= fun _ =>
          M.change (fun s => { s with listed := fun c => s.listed c ∨ c = lst }) >>= fun _ => rest
      else M.change (fun s => { s with listed := fun c => s.listed c ∨ c = lst }) >>= fun _ => rest) s L Q := by
  have N := H.names; have T := H.tabs
  have close : ∀ s', ¬ s'.truth.bad → Mild s s' → s'.book.desk = s.book.desk → s'.book.late = s.book.late →
      s'.book.live = s.book.live → s'.book.table = s.book.table → (s'.book.listed = fun c => s.book.listed c ∨ c = lst) →
      (∃ l, s'.ledger = l ++ s.ledger ∧ ∀ e ∈ l, tries e.1 ∨ Touch.call e.1 = .call (.list lst pid)) →
      Lawful X.C s'.truth.tapes s'.ledger → s'.ledger.listed lst = some pid →
      (∀ y, s'.Hit X.C y → s.book.table (.other y) = none) → (∀ y ∈ s.book.calls, y ∈ s'.book.calls ∨ s'.Made y) →
      X.Tri rest s' L Q := by
    intro s' fine a desk late live table listed ledger lawful e missed calls
    have c : Change X.C (· = .call (.list lst pid)) s L h s' L h :=
      a.change desk List.suffix_rfl ledger lawful (by rw [late]; exact fun _ => ⟨id, .inl⟩) (by rw [live]; exact fun _ => .inl rfl)
        (by rw [listed]; exact fun c => ⟨.inl, Or.imp_right fun e => ⟨pid, e ▸ rfl⟩⟩)
    refine k s' ⟨fine, a.tabs T List.suffix_rfl T.mints T.hashes T.once (table ▸ T.table) (fun _ _ => .inl) (table ▸ missed)
      fun y hy => ?_, N.frame c (listed := ?_)⟩ a desk c e
    · exact (T.calls y (table ▸ hy)).elim (calls y) fun m => .inr (made_mono a lawful.legal m)
    · rintro _ _ ⟨⟩ -
      rw [listed, e]
      exact ⟨by simp, by rintro _ ⟨⟩; exact ⟨m, gave⟩⟩
  refine .book_seq ?_
  split_ifs with c
  · obtain ⟨p, e⟩ := Option.ne_none_iff_exists'.1 ((N.listed lst).1.1 c)
    obtain ⟨m', g'⟩ := ((N.listed lst).2 p e).2
    cases gave.inj g' T.once nc
    exact .change_seq (close _ H.fine ⟨fun _ _ => id, rfl, .refl _, rfl, rfl⟩ rfl rfl rfl rfl rfl ⟨[], rfl, by simp⟩ N.lawful e
      T.missed fun _ => .inl)
  have none : s.ledger.listed lst = none := by_contra fun e => c ((N.listed lst).1.2 e)
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.list lst pid) := ⟨none, by simp [hY]⟩
  refine .after (M.run_sure _ _ ok trivial rfl) (.seq (again_turn T.once fun y => (hP y).1) ?_)
  rintro _ _ _ ⟨rfl, l, bad, fine, rfl, hl, missed⟩
  have tried : ∀ e ∈ l, tries e.1 := fun e he => let ⟨_, h⟩ := hl e he; h ▸ trivial
  have lawful : Lawful X.C s.truth.tapes (l ++ ⟨.list lst pid, ()⟩ :: s.ledger) := (Lawful.cons N.lawful _ ok).tried tried fun G c m => by
    obtain ⟨a, m⟩ := m
    refine .inl ⟨a, (List.mem_append.1 m).resolve_left fun m => ?_⟩
    obtain ⟨_, e⟩ := hl _ m
    cases e
  have same : Same s.ledger (l ++ ⟨.list lst pid, ()⟩ :: s.ledger) :=
    (Same.cons (x := .list lst pid) () trivial _).trans (.append l (fun e he => let ⟨_, h⟩ := hl e he; h ▸ trivial) _)
  have e₁ : ∀ v, Ledger.listed (l ++ ⟨.list lst pid, ()⟩ :: s.ledger) v = Ledger.listed (⟨.list lst pid, ()⟩ :: s.ledger) v := by
    clear same lawful tried
    induction l with
    | nil => exact fun _ => rfl
    | cons e l ih =>
      obtain ⟨a, e'⟩ := hl e List.mem_cons_self
      obtain ⟨_, u⟩ := e
      cases e'
      exact ih fun e he => hl e (List.mem_cons_of_mem _ he)
  have a : Mild s { s with
      book := { s.book with calls := s.book.calls.filter fun z => !decide (P z), listed := fun c => s.book.listed c ∨ c = lst }
      ledger := l ++ ⟨.list lst pid, ()⟩ :: s.ledger, truth := { s.truth with bad } } := ⟨fun _ _ => id, rfl, same, rfl, rfl⟩
  refine .change_seq (close _ fine a rfl rfl rfl rfl rfl ⟨l ++ [⟨.list lst pid, ()⟩], by simp, fun e he => ?_⟩ lawful (by simp [e₁]) (fun y hit => ?_)
    fun y hy => ?_)
  · exact (List.mem_append.1 he).imp (tried e) fun h => by rw [List.mem_singleton.1 h]
  · by_cases ty : turns y
    swap
    · exact T.missed y ((a.hit ty).1 hit)
    rcases y with (_ | _ | _ | _ | ⟨v, x, d, z⟩ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact ty.elim | skip
    obtain ⟨h₁, Y', h₂, rfl⟩ := hit
    dsimp only at h₁ h₂
    rw [e₁, same.layout] at h₂
    by_cases e : lst = v
    · subst e
      by_contra n
      refine (T.calls _ n).elim (fun m => missed _ m ((hP _).2 ⟨_, _, _, rfl⟩) ⟨fun t => h₁ ?_, Y', h₂, rfl⟩) fun m => m none
      exact lawful.legal.tossedList_later (List.suffix_append _ _) t
    · rw [Ledger.listed_hit, if_neg e] at h₂
      exact T.missed _ ⟨fun t => h₁ (lawful.legal.tossedList_later same.suffix t), Y', h₂, rfl⟩
  · by_cases p : P y
    · obtain ⟨x, d, z, rfl⟩ := (hP y).1 p
      exact .inr (by simp [Mir.Made, e₁])
    · exact .inl (List.mem_filter.2 ⟨hy, by simpa using p⟩)
end Pingo.Game.Toss
