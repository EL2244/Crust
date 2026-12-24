import Block.Proof.First.Fetch
/-! # Each step of an honest party stays in step -/
noncomputable section
namespace Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {u u' : Secrets} {b b' : Prep} {i n sid : ℕ} {m : Machine} {B : Board rounds} {t : Task}

abbrev Ends := ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × Machine) × Mid
variable (g bad i) in
def conv (r : Ends) : ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × Machine) × Real :=
  (((mend g bad i r.2 r.1.1.1, r.1.1.2), upMachine bad r.2.1.2 r.2.1.1 i r.1.2), up g bad r.2.1.2 r.2.1.1 r.2.2)
variable (g bad i b u) in
def Post (r : Ends) : Prop := Grows b u r.2.1.1 r.2.1.2 ∧ (∀ j ≠ i, ∀ s n, (j, s, n) ∈ r.2.1.1.fetched → (j, s, n) ∈ b.fetched) ∧
  PrepFacts bad r.2.1.2 r.2.1.1 ∧ BoardFacts r.2.1.1 r.2.2 ∧ Facts g r.2.1.1 i r.1.2
variable (g Q bad u b i) in
def Good (p p' : Machine.Result) (B : Board rounds) : Prop :=
  lawWith (real g Q bad i) p (up g bad u b B) = (lawWith (mid g Q bad i) p' ((b, u), B)).map (conv g bad i) ∧
    ∀ r ∈ (lawWith (mid g Q bad i) p' ((b, u), B)).support, Post g bad u b i r
variable {p p' : Machine.Result}
theorem Det.good (P : PrepFacts bad u b) (d : Det g Q bad u b i p p' B) : Good g Q bad u b i p p' B := by
  obtain ⟨r, B', h', h, F, M⟩ := d
  rw [Good, h, h', PMF.pure_map]
  exact ⟨rfl, fun x hx => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx; exact ⟨.refl, fun _ _ _ _ => id, P, F, M⟩⟩
theorem fixed_pure {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem Good.step {α : Type} {q q' : Party α} {k k' : α → Machine.Result} {a : α} {B' : Board rounds}
    (h' : lawWith (mid g Q bad i) q' ((b, u), B) = .pure (a, (b, u), B'))
    (h : lawWith (real g Q bad i) q (up g bad u b B) = .pure (a, up g bad u b B')) (d : Good g Q bad u b i (k a) (k' a) B') :
    Good g Q bad u b i (q >>= k) (q' >>= k') B := by
  unfold Good; rw [law_then h, law_then h']; exact d
theorem Good.fetch {new : Bool} {k k' : Option Machine → Machine.Result} (P : PrepFacts bad u b) (F : BoardFacts b B)
    (no : Good g Q bad u b i (k none) (k' none) B)
    (reads : ∀ N, b.named sid = some (t, N) → b.drawn sid = none → ∀ o ∈ t.old, (b.drawn o).isSome)
    (yes : ∀ N u' f, b.may bad i sid t new = some N → Drawn bad b u u' sid t f → Good g Q bad u' (b.give i sid new f) i
      (k (some (upMachine bad u' (b.give i sid new f) i (fetched m sid new (f i))))) (k' (some (fetched m sid new (f i)))) B) :
    Good g Q bad u b i ((upMachine bad u b i m).fetch sid t new >>= k) (m.fetch sid t new >>= k') B := by
  have e : lawWith (real g Q bad i) ((upMachine bad u b i m).fetch sid t new >>= k) (up g bad u b B) =
      ((fixed g (Prep.answer Q bad (realDraw bad) toss (some i) (.fetch sid t new) (upPrep bad u b, u.s))).map fun r => (r.1, r.2, upBoard g bad u b B)).bind
        fun r => lawWith (real g Q bad i) (k (r.1.map (fetched (upMachine bad u b i m) sid new))) r.2 := rfl
  have e' : lawWith (mid g Q bad i) (m.fetch sid t new >>= k') ((b, u), B) =
      ((fixed g (Prep.answer Q bad (draw bad) toss (some i) (.fetch sid t new) (b, u))).map fun r => (r.1, r.2, B)).bind
        fun r => lawWith (mid g Q bad i) (k' (r.1.map (fetched m sid new))) r.2 := rfl
  rw [Good, e, e']
  simp only [Prep.answer, show (upPrep bad u b).may bad i sid t new = b.may bad i sid t new from rfl]
  cases h : b.may bad i sid t new with
  | none => simp only [Option.elim, fixed_pure, PMF.pure_map, PMF.pure_bind, Option.map_none]; exact no
  | some N =>
    obtain ⟨hN, -, -⟩ := may_some h
    have draws : fixed g (((upPrep bad u b).drawn sid).elim (realDraw bad sid t N u.s) fun f => pure (f, u.s)) =
        (fixed g ((b.drawn sid).elim (draw bad sid t N u) fun f => pure (f, u))).map (fun r => (fun j => lift bad r.2 t sid j (r.1 j), u.s)) ∧
        ∀ r ∈ (fixed g ((b.drawn sid).elim (draw bad sid t N u) fun f => pure (f, u))).support, Drawn bad b u r.2 sid t r.1 := by
      simp only [upPrep, taskOf_eq hN]
      cases d : b.drawn sid with
      | none => exact draw_up (P.fit _ _ _ hN) d (reads N hN d)
      | some f =>
        refine ⟨by simp only [Option.map_some, Option.elim, fixed_pure, PMF.pure_map], fun r hr => ?_⟩
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        obtain ⟨t', N', hN', o, y⟩ := P.drawn _ _ d
        cases hN.symm.trans hN'
        exact ⟨fun f' d' => ⟨Option.some.inj (d'.symm.trans d), rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, o, y⟩
    have fb {α β : Type} (p : Prog Oracle Oracle.Answer α) (k : α → Prog Oracle Oracle.Answer β) :
        fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := fixed_bind' ..
    simp only [Option.elim_some, fb, draws.1, fixed_pure, PMF.bind_map, PMF.map_bind, PMF.bind_bind, comp_def,
      PMF.pure_map, PMF.pure_bind, Option.map_some]
    constructor
    · refine PMF.ext fun x => tsum_congr fun r => ?_
      by_cases hr : r ∈ (fixed g ((b.drawn sid).elim (draw bad sid t N u) fun f => pure (f, u))).support
      · have D := draws.2 r hr
        beta_reduce
        rw [D.machine P hN, (D.up P hN).2 ((D.grows.board P F).symm), (yes N _ _ h D).1]
      · rw [show fixed g ((b.drawn sid).elim (draw bad sid t N u) fun f => pure (f, u)) r = 0 from
          (PMF.apply_eq_zero_iff _ _).2 hr, zero_mul, zero_mul]
    · intro x hx
      obtain ⟨r, hr, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      have D := draws.2 r hr
      obtain ⟨G, o, rest⟩ := (yes N _ _ h D).2 x hx
      exact ⟨D.grows.trans G, fun j e s n' h' => (o j e s n' h').resolve_left fun e' => e (congrArg Prod.fst e'), rest⟩
theorem Good.passes {a} (P : PrepFacts bad u b) (F : BoardFacts b B) (M : Facts g b i m)
    (d : ∀ B', BoardFacts b B' → (check g bad u b B a).isSome → Good g Q bad u b i p p' B') :
    Good g Q bad u b i ((upMachine bad u b i m).given (act (.passes a)) p) (m.given (act (.passes a)) p') B := by
  by_cases c : B.leave i = some a ∧ ∃ x ∈ check g bad u b B a, ∀ j ∈ honest bad a.2, ∃ σ ∈ B.counted a j, σ + x = 0
  · have e' : midAct g bad i (.passes a) ((b, u), B) = (True, { B with heads := B.heads ++ [.passes a] }) := if_pos c
    have e : (upBoard g bad u b B).act bad i (.passes a) = (True, upBoard g bad u b { B with heads := B.heads ++ [.passes a] }) := by
      simp only [Board.act, Board.Passes, check_up P F]; exact if_pos c
    have h := d { B with heads := B.heads ++ [.passes a] } ⟨F.sent, F.vowed, F.counted⟩ (let ⟨_, x, hx, _⟩ := c; hx ▸ rfl)
    refine Good.step (a := True) ((PMF.bind_pure _).trans (congrArg (fun y : Prop × _ => PMF.pure (y.1, (b, u), y.2)) e'))
      ((PMF.bind_pure _).trans (congrArg (fun y : Prop × _ => PMF.pure (y.1, (upPrep bad u b, u.s), y.2)) e)) ?_
    rw [if_pos trivial, if_pos trivial]; exact h
  · have e' : midAct g bad i (.passes a) ((b, u), B) = (False, B) := if_neg c
    have e : (upBoard g bad u b B).act bad i (.passes a) = (False, upBoard g bad u b B) := by
      simp only [Board.act, Board.Passes, check_up P F]; exact if_neg c
    refine Good.step (a := False) ((PMF.bind_pure _).trans (congrArg (fun y : Prop × _ => PMF.pure (y.1, (b, u), y.2)) e'))
      ((PMF.bind_pure _).trans (congrArg (fun y : Prop × _ => PMF.pure (y.1, (upPrep bad u b, u.s), y.2)) e)) ?_
    rw [if_neg id, if_neg id]
    exact (Det.quiet F M).good P
theorem toss_grows (k) : Grows b u (b.toss sid k) u := ⟨fun _ _ => id, fun _ _ h => ⟨h, rfl, rfl, rfl⟩, rfl, Set.Subset.rfl⟩
theorem join_grows : Grows b u (b.join sid) u := ⟨fun _ _ => id, fun _ _ h => ⟨h, rfl, rfl, rfl⟩, rfl, Set.Subset.rfl⟩
theorem Has.drawn {o c} (P : PrepFacts bad u b) (h : Has b i m o c) : (b.drawn o).isSome := let ⟨_, _, f, _⟩ := h; P.fetched _ _ _ f

variable (P : PrepFacts bad u b) (F : BoardFacts b B) (M : Facts g b i m)
include P F M
theorem good_join {h l} (ok : RunOk g b i m (.joining sid t h l)) (L : List In) :
    Good g Q bad u b i ((upMachine bad u b i m).join n sid t h l L) (m.join n sid t h l L) B := by
  unfold Machine.join
  split
  · refine .passes P F M fun B' F' c => .fetch P F' ((Det.quiet F' M).good P) (fun N hN d => ?_) fun N u' f may D => ?_
    · obtain ⟨j, hj, hon⟩ := fit_honest (P.fit _ _ _ hN)
      simp only [check, Board.check, Channels.total, Option.isSome_map] at c
      split_ifs at c with h'
      · have := (F.vowed _ j (F.counted _ j (h' j (mem_filter.2 ⟨hj, hon⟩)))).2.1
        exact absurd (d ▸ this : (none : Option (ℕ → Fetched)).isSome) nofun
      · cases c
    · obtain ⟨hN, fresh, -⟩ := may_some may
      have mem : (i, sid, true) ∈ (b.give i sid true f).fetched := Set.mem_insert ..
      refine Det.good (D.prep P hN) (.ora ⟨_, _, rfl, ?_, D.grows.boardFacts F', (D.facts P fresh M).set fun x e => ?_⟩)
      · refine congrArg (fun y => PMF.pure (((some (sid, _, y), []), _), _)) ?_
        simp only [upMachine, if_pos mem, taskOf_eq (b := b.give i sid true f) hN]
        exact listing_up (b := b.give i sid true f) hN ok.1 _ _
      · cases e; exact ⟨ok.1, fun _ => ⟨mem, N, hN⟩⟩
  · obtain ⟨f, N, hN⟩ := ok.2 rfl
    exact Det.good P (.passes P F M fun B' F' => .ora (.ite (fun _ => .notes F' (M.store f ⟨_, _, hN, ok.1⟩) _) (.quiet F' M)))
  · exact (Det.quiet F M).good P
/-- The party joins the session in both games. -/
theorem good_enter (hon : ¬ bad i) (l) : Good g Q bad u b i (Machine.enter sid >>= fun _ => pure ((none, l), upMachine bad u b i m))
    (Machine.enter sid >>= fun _ => pure ((none, l), m)) B := by
  have e : lawWith (real g Q bad i) (Machine.enter sid >>= fun _ => pure ((none, l), upMachine bad u b i m) : Machine.Result) (up g bad u b B) =
      ((fixed g (Prep.answer Q bad (realDraw bad) toss (some i) (.join sid) (upPrep bad u b, u.s))).map fun r => (r.1, r.2, upBoard g bad u b B)).bind
        fun r => .pure (((none, l), upMachine bad u b i m), r.2) := rfl
  have e' : lawWith (mid g Q bad i) (Machine.enter sid >>= fun _ => pure ((none, l), m) : Machine.Result) ((b, u), B) =
      ((fixed g (Prep.answer Q bad (draw bad) toss (some i) (.join sid) (b, u))).map fun r => (r.1, r.2, B)).bind
        fun r => .pure (((none, l), m), r.2) := rfl
  have c : ∃ j ∈ some i, ¬ bad j := ⟨i, rfl, hon⟩
  have G := join_grows (b := b) (u := u) (sid := sid)
  rw [Good, e, e']
  simp only [Prep.answer, if_pos c, fixed_pure, PMF.pure_map, PMF.pure_bind]
  refine ⟨congrArg PMF.pure ?_, fun r hr => ?_⟩
  · simp only [conv, up, G.board P F, G.machine P fun _ _ => id]; rfl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨G, fun _ _ _ _ => id, ⟨P.fit, P.fetched, P.drawn⟩, G.boardFacts F, G.facts P (fun _ _ => id) M⟩
theorem good_begin {k k' : Option Machine → Machine.Result} (has : ∀ o ∈ t.old, Has b i m o t.com)
    (no : k none = (upMachine bad u b i m).quiet) (no' : k' none = m.quiet)
    (yes : ∀ u' b' m', PrepFacts bad u' b' → BoardFacts b' B → Facts g b' i m' → Part b' i m' sid t →
      Det g Q bad u' b' i (k (some (upMachine bad u' b' i m'))) (k' (some m')) B) :
    Good g Q bad u b i ((upMachine bad u b i m).fetch sid t false >>= k) (m.fetch sid t false >>= k') B :=
  .fetch P F (no ▸ no' ▸ (Det.quiet F M).good P) (fun _ _ _ o e => (has o e).drawn P) fun N _ _ may D =>
    let ⟨hN, fresh, mem⟩ := may_some may
    (yes _ _ _ (D.prep P hN) (D.grows.boardFacts F) (D.facts P fresh M)
      ⟨Set.mem_insert .., ⟨N, hN⟩, mem, fun o e => D.grows.has (has o e)⟩).good (D.prep P hN)
theorem good_step (hon : ¬ bad i) (x) : Good g Q bad u b i ((upMachine bad u b i m).step i n x) (m.step i n x) B := by
  have q := (Det.quiet (Q := Q) F M).good P
  cases x with
  | inl x =>
    simp only [Machine.step]; unfold Machine.start
    split
    · exact good_begin P F M nofun rfl rfl fun _ _ _ P F M p => det_keying P F M p nofun _
    · exact (Det.quiet F (M.set fun x e => by cases e; exact ⟨rfl, nofun⟩)).good P
    · rename_i h c sid old S
      by_cases e : ∃ x ∈ m.stored old, x.hold = h
      · rw [if_pos e, if_pos (show ∃ x ∈ (upMachine bad u b i m).stored old, x.hold = h from e)]
        obtain ⟨x, hx, rfl⟩ := e
        exact good_begin P F M (fun o e => by cases e; exact M.stored _ _ hx) rfl rfl fun _ _ _ P F M p => det_keying P F M p nofun _
      · rw [if_neg e, if_neg (show ¬ ∃ x ∈ (upMachine bad u b i m).stored old, x.hold = h from e)]; exact q
    · rename_i sid old
      show Good g Q bad u b i (if (m.stored old).isSome then _ else _) _ B
      split_ifs
      exacts [good_enter P F M hon _, q]
    · rename_i sid old S k
      show Good g Q bad u b i ((m.stored old).elim _ _) _ B
      cases hx : m.stored old with
      | none => exact q
      | some x =>
        exact good_begin P F M (fun o e => by cases e; exact M.stored _ _ hx) rfl rfl fun _ _ _ P F M p => det_batch P F M p ⟨_, _, rfl⟩ _
    · exact Det.good P (.ite (fun _ => det_online P F (M.spend _) hon [] nofun) (.quiet F M))
    · exact (Det.quiet F (M.set fun x e => by cases e; trivial)).good P
    · exact q
  | inr x =>
    simp only [Machine.step, show (upMachine bad u b i m).runs = m.runs from rfl]
    cases hr : m.runs n with
    | none => exact q
    | some r =>
      have ok := M.runs _ _ hr
      cases r with
      | keying => exact (det_keying P F M ok.1 ok.2 _).good P
      | joining => cases x <;> first | exact good_join P F M ok _ | exact q
      | batch => exact (det_batch P F M ok.1 ok.2 _).good P
      | online => exact (det_online P F M hon _ ok.2).good P
      | gathering => cases x <;> first | exact (det_gather F M ..).good P | exact q
end Block.Middle
