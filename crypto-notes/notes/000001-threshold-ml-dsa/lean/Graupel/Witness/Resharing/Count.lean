import Graupel.Witness.Resharing.Sign
/-! # Graupel across resharing: a batch and a request at the machines of one committee

The coordinator runs the steps B1 to B4 in run 1 and the request W1 in run 2 at each signer, which is a machine of
committee c that holds a share. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans}
attribute [local irreducible] rings Model.game

theorem allows_any {w : Log (scheme F)} (h : (taken w).length < 2 ^ 30) (i run x) : (model F).allows w i run x := by
  have sum (f : Event (scheme F) → ℕ) (k) (a : ∀ e, f e ≤ k) (b : ∀ i, f (.corrupt i) = 0) (l : List (Event (scheme F))) :
      (l.map f).sum ≤ (l.filter stepped).length * k := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons e l ih =>
      have := a e
      cases e <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, stepped, b, if_true, List.length_cons, Nat.add_mul,
        Bool.false_eq_true, if_false] at this ⊢ <;> omega
  have few (w : Log (scheme F)) : blocks w ≤ (taken w).length * 8 ∧ (attempts w).ncard ≤ (taken w).length * 56 ∧
      requests w ≤ (taken w).length * 1 := by
    refine ⟨sum _ _ (fun e => by split <;> omega) (fun _ => rfl) _, ?_, sum _ _ (fun e => by split <;> omega) (fun _ => rfl) _⟩
    let f : Event (scheme F) × Attempt → Digest × Attempt := fun y => (match y.1 with
      | .step _ _ (.inl (.sign ⟨_, _, _, .inl (.inr b)⟩)) .. => b.1 | _ => 0, y.2)
    refine (Set.ncard_le_ncard (t := ↑(((taken w).toFinset ×ˢ univ).image f)) ?_).trans ?_
    · rintro ⟨rid, a⟩ ⟨i, run, ⟨h, s, m, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
      exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 (List.mem_filter.2 ⟨e, rfl⟩), mem_univ _⟩, rfl⟩)
    · rw [Set.ncard_coe_finset]
      exact card_image_le.trans (by simpa using List.toFinset_card_le _)
  have := few (w.add (.step i run x (Sum.inr Reply.refused) []))
  have e := taken_add w i run x (Sum.inr Reply.refused) []
  exact ⟨this.1.trans (by omega), this.2.1.trans (by omega), this.2.2.trans (by omega)⟩

/-! ## A machine that signs -/
/-- A step of signing at a machine that holds a share: the code runs on the keys of its store, and the machine keeps the
new state of signing. -/
theorem does_sign {run : ℕ} {m : (scheme F).State} {st : State E} {x : Given' L kem} {x' : Input} (held : m.1.held = some st)
    (act : action m.1 x = some (.sign x')) {P : Output × State E → Prop}
    (h : Sure (answers F.base (inner g) m.2.1.held) (Graupel.step st run x') P) :
    DoesAt g run m x fun z => ∃ y : Output × State E, P y ∧ z.1 = .inl y.1 ∧ z.2 = ({ m.1 with held := some y.2 }, m.2.1, m.2.2) := by
  unfold DoesAt
  simp only [Core.step, act, held, Option.elim]
  exact Acts.next (acts_signing h) fun y u => ⟨y.1, u.1, rfl, by rw [u.2]⟩

/-! ## The batch -/
variable {pub : Table × (Seat L → kem.EK)} {n : ℕ} {cmd : Command (types L kem.EK) → Prop}
/-- Machine s holds the signing state st, and all else is as in w₀. -/
def Holding (w₀ w : Conf F) (s : Seat L) (st : State E) : Prop :=
  w.state s = ({ (w₀.state s).1 with held := some st }, (w₀.state s).2)
/-- No run r' was started at machine s. -/
def Free (w : Log (scheme F)) (s : Seat L) (r' : ℕ) : Prop := ∀ c, ¬ w.Started s r' c
theorem started_add' {w : Log (scheme F)} {i j run run' y c o m} (h : (w.add (.step j run y o m)).Started i run' c) :
    w.Started i run' c ∨ i = j ∧ run' = run ∧ y = .inl c := by
  obtain ⟨o', m', e⟩ := h
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨o', m', e⟩
theorem stepAt_free {run r' : ℕ} (ne : run ≠ r') {x : Seat L → Given' L kem} (l : List (Seat L)) {w : Conf F} {Z : Seat L → Prop}
    (h : ∀ s, Z s → Free w.log s r') : Plays g (stepAt (F := F) run x l) w fun r => ∀ s, Z s → Free r.2.log s r' := by
  induction l generalizing w with
  | nil => exact h
  | cons j l ih =>
    refine Sure.bind (answer_log w _ run _) fun r e => Plays.map (Sure.mono (ih ?_) fun _ u => u)
    rcases e with e | ⟨o, m, e⟩ <;> rw [e]
    · exact h
    · exact fun s z c st => (started_add' st).elim (h s z c) fun u => ne u.2.1.symm
theorem mem_seatsOf {c : L.Place} {l : List Party} {s : Seat L} : s ∈ seatsOf c l ↔ s.1 = c ∧ s.2 ∈ l := by
  simp only [seatsOf, List.mem_map]
  exact ⟨fun ⟨j, m, e⟩ => e ▸ ⟨rfl, m⟩, fun ⟨a, b⟩ => ⟨s.2, b, Prod.ext a.symm rfl⟩⟩
theorem nodup_seatsOf (c : L.Place) {l : List Party} (h : l.Nodup) : (seatsOf c l).Nodup :=
  h.map fun _ _ e => congrArg Prod.snd e
theorem length_seatsOf (c : L.Place) (S : Finset Party) : (seatsOf c S.toList).length ≤ 128 := by
  simpa [seatsOf] using card_le_univ S
variable (g) in
/-- Party j of committee c holds the batch, and the bodies list its commitments. -/
structure ReadyAt (t : Task) (sec : Party → Secrets) (rid view : Digest) (x : Bodies) (j : Party) (kept : ByAttempt (Kept E))
    (s : State E) : Prop where
  (secrets : s.secrets = sec j) (idle : s.run 2 = .idle) (batch : s.batch rid = some (.ready t view x kept))
  (has : ∀ a, (kept a).isSome ↔ t.Has a) (fit : ∀ a, ∀ v ∈ kept a, (x a).2 j = some (inner g (.wCommit rid a j v.opener)).1)
/-- What the signers of committee c hold at the start. -/
structure Fresh (w₀ : Conf F) (c : L.Place) (t : Task) (sec : Party → Secrets) (hd : Digest) (tb : Table) : Prop where
  init : ∀ j ∈ t.signers, Holding w₀ w₀ (c, j) ⟨sec j, fun _ => .idle, fun _ => none⟩
  sizes : ∀ j ∈ t.signers, (sec j).id = j ∧ (sec j).T ≤ #t.signers ∧ ∀ i ∈ t.signers, i.val < (sec j).N
  handle : ∀ j ∈ t.signers, (sec j).handle = hd
  table : ∀ j ∈ t.signers, (sec j).table = tb
  clean : ∀ j ∈ t.signers, (c, j) ∉ C
  free : ∀ j ∈ t.signers, Free w₀.log (c, j) 1 ∧ Free w₀.log (c, j) 2
  some : t.signers.Nonempty
  seat : ∀ j ∈ t.signers, (w₀.state (c, j)).1.seat = (c, j)
  core : ∀ j ∈ t.signers, (w₀.state (c, j)).1.table = tb
section
variable {w₀ : Conf F} {c : L.Place} {hd : Digest}
/-- A round of signing at the signers, each from a state that meets its own hypothesis. -/
theorem round_sign {S : Finset Party} {run : ℕ} {w : Conf F} {x : Seat L → Given' L kem} (h : Shape pub C n cmd w.log) (small : n ≤ 2 ^ 29)
    (clean : ∀ j ∈ S, (c, j) ∉ C) (fresh : ∀ j ∈ S, (x (c, j)).isLeft → Free w.log (c, j) run)
    (u : ∀ j ∈ S, ∀ c', x (c, j) = .inl c' → cmd c')
    {st : Party → State E} (hold : ∀ j ∈ S, Holding w₀ w (c, j) (st j)) {x' : Party → Input}
    (act : ∀ j ∈ S, action { (w₀.state (c, j)).1 with held := some (st j) } (x (c, j)) = some (.sign (x' j)))
    {P : Party → Output × State E → Prop}
    (spec : ∀ j ∈ S, Sure (answers F.base (inner g) (w₀.state (c, j)).2.1.held) (Graupel.step (st j) run (x' j)) (P j)) :
    Plays g (stepAt (F := F) run x (seatsOf c S.toList)) w fun r => Shape pub C (n + 128) cmd r.2.log ∧
      (∀ j ∈ S, ∃ y : Output × State E, P j y ∧ r.1 (c, j) = some (.inl y.1) ∧ Holding w₀ r.2 (c, j) y.2 ∧
        .step (c, j) run (x (c, j)) (.inl y.1) (notes (CT := kem.CT) (Core.table (w.state (c, j)).1).pk (.inl y.1)) ∈
          r.2.log.events) ∧
      (∀ s ∉ seatsOf c S.toList, r.1 s = none ∧ r.2.state s = w.state s) ∧ w.log.events ⊆ r.2.log.events := by
  have len := length_seatsOf c S
  refine Sure.mono (stepAt_all (Q := fun s z => ∃ y : Output × State E, P s.2 y ∧ z.1 = .inl y.1 ∧
      z.2 = ({ (w₀.state s).1 with held := some y.2 }, (w₀.state s).2)) _ (nodup_seatsOf c S.nodup_toList) h
    (by omega) (fun ⟨s1, s2⟩ m => by obtain ⟨rfl, m'⟩ := mem_seatsOf.1 m; exact clean _ (mem_toList.1 m'))
    (fun ⟨s1, s2⟩ m z => by obtain ⟨rfl, m'⟩ := mem_seatsOf.1 m; exact fresh _ (mem_toList.1 m') z)
    (fun ⟨s1, s2⟩ m => by obtain ⟨rfl, m'⟩ := mem_seatsOf.1 m; exact u _ (mem_toList.1 m'))
    (fun s _ w' sm => allows_any sm _ _ _) fun s m => ?_) ?_
  · obtain ⟨s1, s2⟩ := s
    obtain ⟨rfl, m'⟩ := mem_seatsOf.1 m
    have m := mem_toList.1 m'
    rw [hold _ m]
    exact Sure.mono (does_sign (m := ({ (w₀.state (s1, s2)).1 with held := some (st s2) }, (w₀.state (s1, s2)).2)) (st := st s2)
      rfl (act _ m) (spec _ m)) fun z ⟨y, p, a, b⟩ => ⟨y, p, a, b⟩
  rintro r ⟨sh, yes, no, sub⟩
  refine ⟨sh.more (by omega) fun _ => id, fun j m => ?_, no, sub⟩
  obtain ⟨o, ro, ⟨y, p, a, b⟩, ev⟩ := yes (c, j) (mem_seatsOf.2 ⟨rfl, mem_toList.2 m⟩)
  subst a
  exact ⟨y, p, ro, b, ev⟩
end

section
variable {w₀ : Conf F} {c : L.Place} {t : Task} {sec : Party → Secrets} {hd : Digest} {tb : Table}
  (fr : Fresh (C := C) w₀ c t sec hd tb) (sh : Shape pub C n cmd w₀.log) (small : n ≤ 2 ^ 20)
  (passes : ∀ id, E.passes (E.eval tb (g (.inl (.streams id)))))
/-- The commands so far, and the batch started in run 1. -/
def Plus (cmd : Command (types L kem.EK) → Prop) (t : Task) (c' : Command (types L kem.EK)) : Prop := cmd c' ∨ c' = .other (.inl (.inl t))
include fr sh small passes
theorem plays_prepareAt : Plays g (prepareAt (F := F) c t) w₀ fun r => Shape pub C (n + 512) (Plus cmd t) r.2.log ∧
    ∃ view, ∀ j ∈ t.signers, ∃ kept st, Holding w₀ r.2 (c, j) st ∧
      ReadyAt g t sec r.1.1 view r.1.2 j kept st := by
  obtain ⟨j₀, m₀⟩ := fr.some
  obtain ⟨j₁, m₁, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => exact absurd (toList_eq_nil.1 e ▸ m₀) (notMem_empty _)
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  let tid := F.base.hash (.task hd t)
  have sec' j (m : j ∈ t.signers) := fr.sizes j m
  unfold prepareAt
  refine Plays.bind (round_sign (S := t.signers) (st := fun j => ⟨sec j, fun _ => .idle, fun _ => none⟩) (x' := fun _ => .start t)
    (cmd := Plus cmd t) (sh.more le_rfl fun _ => .inl) (by omega) fr.clean (fun j m _ => (fr.free j m).1) (fun _ _ _ e => .inr (Sum.inl.inj e).symm)
    fr.init (fun _ _ => rfl) fun j m => step_start (tid := tid) rfl ⟨(sec' j m).1.symm ▸ m, (sec' j m).2.1, (sec' j m).2.2⟩
      (by rw [fr.handle j m])) ?_
  rintro ⟨r, w⟩ ⟨sh, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ u : Seed × Opener, let c' := (inner g (.coinCommit tid j u.2)).1
      r (c, j) = some (.inl (.coinCommitment c')) ∧ Holding w₀ w (c, j) (State.put ⟨sec j, fun _ => .idle, fun _ => none⟩ 1
        (.coinCommitted t u.1 tid u.2 c')) := by
    obtain ⟨y, ⟨u, e⟩, ry, hy, -⟩ := yes j m
    subst e
    dsimp only at ry hy
    rw [(sec' j m).1] at ry hy
    exact ⟨u, ry, hy⟩
  choose! u hr hw using one
  dsimp only at sh ⊢
  generalize eL : (fun j => commitmentIn (outOf (r (c, j)))) = L
  have hL j (m : j ∈ t.signers) : L j = some (inner g (.coinCommit tid j (u j).2)).1 := by
    rw [← eL]; dsimp only; rw [hr j m]; rfl
  have none₁ j (m : j ∉ t.signers) : r (c, j) = none := (no (c, j) fun z => m (mem_toList.1 (mem_seatsOf.1 z).2)).1
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL]; dsimp only; rw [none₁ j m]; rfl
  let st₁ (j : Party) : State E := State.put ⟨sec j, fun _ => .idle, fun _ => none⟩ 1 (.coinCommitted t (u j).1 tid (u j).2
    (inner g (.coinCommit tid j (u j).2)).1)
  refine Plays.bind (round_sign (S := t.signers) (st := st₁) (x := fun _ => .inr (.inl (.coinCommitments L))) (x' := fun _ => .coinCommitments L) (sh.more le_rfl fun _ => id) (by omega) fr.clean
    (fun _ _ z => nomatch z) (fun _ _ _ e => nomatch e) hw (fun _ _ => rfl) fun j m => step_commitments rfl
      ⟨onL, by rw [show (st₁ j).secrets.id = j from (sec' j m).1]; exact hL j m⟩) ?_
  rintro ⟨r, w'⟩ ⟨sh, yes, no, -⟩
  have hw' j (m : j ∈ t.signers) : Holding w₀ w' (c, j) (State.put (st₁ j) 1 (.coinOpened t (u j).1 tid (u j).2 L)) :=
    by obtain ⟨y, e, -, hy, -⟩ := yes j m; subst e; exact hy
  have hr' j (m : j ∈ t.signers) : r (c, j) = some (.inl (.coinOpener (u j).2)) := by
    obtain ⟨y, e, ry, -⟩ := yes j m; subst e; exact ry
  dsimp only at sh ⊢
  generalize eo : (fun j => openerIn (outOf (r (c, j)))) = o
  have ho j (m : j ∈ t.signers) : o j = some (u j).2 := by rw [← eo]; dsimp only; rw [hr' j m]; rfl
  have none₂ j (m : j ∉ t.signers) : r (c, j) = none := (no (c, j) fun z => m (mem_toList.1 (mem_seatsOf.1 z).2)).1
  have ono : On (· ∈ t.signers) o := on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo]; dsimp only; rw [none₂ j m]; rfl
  generalize erid : batchId F.base (inner g) tb t tid L o = rid
  let st₂ (j : Party) : State E := State.put (st₁ j) 1 (.coinOpened t (u j).1 tid (u j).2 L)
  refine Plays.bind (round_sign (S := t.signers) (st := st₂) (x := fun _ => .inr (.inl (.coinOpeners o))) (x' := fun _ => .coinOpeners o) (sh.more le_rfl fun _ => id) (by omega) fr.clean
    (fun _ _ z => nomatch z) (fun _ _ _ e => nomatch e) hw' (fun _ _ => rfl) fun j m => step_openers (rid := rid) rfl
      ⟨ono, by rw [show (st₂ j).secrets.id = j from (sec' j m).1]; exact ho j m⟩ (fun i n => by rw [ho i n]; exact hL i n)
      (by rw [show (st₂ j).secrets.table = tb from fr.table j m]; exact passes) (fun _ => rfl)
      (by rw [show (st₂ j).secrets.table = tb from fr.table j m]; exact erid.symm)) ?_
  rintro ⟨r, w''⟩ ⟨sh, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ k : ByAttempt (Kept E × Digest × Rounded),
      r (c, j) = some (.inl (.commitments rid fun a => (k a).map (·.2))) ∧ Holding w₀ w'' (c, j) ((State.put (st₂ j) 1 (.bound rid)).store
        rid (.committed t fun a => (k a).map fun v => (v.1, v.2.1))) ∧
      ∀ a, ((k a).isSome ↔ t.Has a) ∧ ∀ v ∈ k a, v.2.1 = (inner g (.wCommit rid a j v.1.opener)).1 := by
    obtain ⟨y, ⟨k, e, f⟩, ry, hy, -⟩ := yes j m
    subst e
    rw [show (st₂ j).secrets.id = j from (sec' j m).1] at f
    exact ⟨k, ry, hy, f⟩
  choose! k hr hw'' hk using one
  dsimp only at sh ⊢
  have hy j (m : j ∈ t.signers) : batchIn (outOf (r (c, j))) = (rid, fun a => (k j a).map (·.2)) := by rw [hr j m]; rfl
  have hn j (m : j ∉ t.signers) : batchIn (outOf (r (c, j))) = (0, fun _ => none) := by
    rw [show r (c, j) = none from (no (c, j) fun z => m (mem_toList.1 (mem_seatsOf.1 z).2)).1]; rfl
  rw [head, Option.map_some, Option.bind_some, hy j₁ m₁]
  generalize ex : (fun a => (∑ j, (((batchIn (outOf (r (c, j)))).2 a).map (·.2)).getD 0,
    fun j => ((batchIn (outOf (r (c, j)))).2 a).map (·.1)) : Bodies) = x
  have hx a j (m : j ∈ t.signers) : (x a).2 j = (k j a).map (·.2.1) := by simp [← ex, hy j m, Function.comp_def]
  let st₃ (j : Party) : State E := (State.put (st₂ j) 1 (.bound rid)).store rid (.committed t fun a => (k j a).map fun v => (v.1, v.2.1))
  refine Plays.map (Sure.mono (round_sign (S := t.signers) (st := st₃) (x := fun _ => .inr (.inl (.bodies x))) (x' := fun _ => .bodies x) (sh.more le_rfl fun _ => id) (by omega) fr.clean
    (fun _ _ z => nomatch z) (fun _ _ _ e => nomatch e) hw'' (fun _ _ => rfl) fun j m =>
      (step_bodies (t := t) (kept := fun a => (k j a).map fun v => (v.1, v.2.1)) rfl (update_self ..) fun a => ⟨fun i => ?_, ?_⟩).mono
        (P' := fun y => y = (.done, (State.put (st₃ j) 1 .idle).store rid (.ready t (F.base.hash (.bodies rid x)) x
          fun a => (k j a).map (·.1)))) (by simp [Function.comp_def])) ?_)
  · by_cases n : i ∈ t.signers
    · simp [hx a i n, (hk i n a).1, n]
    · simp [← ex, hn i n, n]
  · rw [show (st₃ j).secrets.id = j from (sec' j m).1]
    cases e : k j a with
    | some v => exact (hx a j m).trans (by rw [e]; rfl)
    | none =>
      have out : ¬ t.Has a := fun h => by simpa [e] using (hk j m a).1.2 h
      show (x a).1 = 0
      rw [← ex]
      dsimp only
      refine sum_eq_zero fun i _ => ?_
      by_cases n : i ∈ t.signers
      · simp [hy i n, Option.not_isSome_iff_eq_none.1 (mt (hk i n a).1.1 out)]
      · simp [hn i n]
  rintro ⟨_, v⟩ ⟨sh, yes, -, -⟩
  refine ⟨sh.more (by omega) fun _ => id, F.base.hash (.bodies rid x), fun j m => ⟨fun a => (k j a).map (·.1), _,
    by obtain ⟨y, e, -, hy, -⟩ := yes j m; subst e; exact hy, rfl, rfl, update_self .., fun a => by simpa using (hk j m a).1, fun a y my => ?_⟩⟩
  obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 my
  rw [hx a j m, mz]
  exact congrArg some ((hk j m a).2 z mz)
end

section
variable {w₀ : Conf F} {c : L.Place} {t : Task} {sec : Party → Secrets} {hd : Digest} {tb : Table}
theorem action_request {core : Core E L} {tb : Table} {c : L.Place} {j : Party} (table : core.table = tb) (seat : core.seat = (c, j))
    (t : Task) (rid I msg) : action (CT := kem.CT) (EK := kem.EK) core (.inl (.sign (requestAt (kem := kem) tb.pk c t rid I msg))) =
      some (.sign (.sign t.signers rid I msg)) := by
  unfold action requestAt
  dsimp only
  rw [table, seat]
  rw [if_pos ⟨rfl, fun s z => by obtain ⟨i, -, rfl⟩ := mem_image.1 z; rfl⟩, image_image]
  exact congrArg (fun S => some (Action.sign (.sign S rid I msg))) image_id'
theorem prepare_free {w : Conf F} {Z : Seat L → Prop} (h : ∀ s, Z s → Free w.log s 2) :
    Plays g (prepareAt (F := F) c t) w fun r => ∀ s, Z s → Free r.2.log s 2 := by
  unfold prepareAt
  exact (stepAt_free (by decide) _ h).bind fun r h => (stepAt_free (by decide) _ h).bind fun r h =>
    (stepAt_free (by decide) _ h).bind fun r h => (stepAt_free (by decide) _ h).bind fun r h => h
variable (g) in
/-- Signer j of committee c has opened the attempts of I on the view, and r holds its reply. -/
structure OpenedAt (pk : PK) (c : L.Place) (t : Task) (I : Finset Attempt) (msg : Bytes) (sec : Party → Secrets)
    (rid view : Digest) (x : Bodies) (j : Party) (kept : ByAttempt (Kept E)) (r : Said kem.CT) (w : Conf F) (st : State E) : Prop where
  (secrets : st.secrets = sec j) (alive : st.Alive rid)
  (run : st.run 2 = .opened t rid view (Graupel.Control.digestOf (inner g) (sec j).table.pk msg) x kept) (has : ∀ a, (kept a).isSome ↔ a ∈ I)
  (fit : ∀ a, ∀ v ∈ kept a, (x a).2 j = some (inner g (.wCommit rid a j v.opener)).1)
  (reply : ∃ masked gates, r = some (.inl (.openers view masked gates)))
  (released : w.log.Released view (c, j) (requestAt pk c t rid I msg))
variable (fr : Fresh (C := C) w₀ c t sec hd tb) (sh : Shape pub C n cmd w₀.log) (small : n ≤ 2 ^ 20)
  (passes : ∀ id, E.passes (E.eval tb (g (.inl (.streams id))))) {I : Finset Attempt} {msg : Bytes}
  (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include fr sh small passes any has
/-- The batch, and the request to the signers of the list. -/
theorem plays_requestedAt {l : Finset Party} (sub : l ⊆ t.signers) :
    Plays g (requestedAt (F := F) tb.pk c t I msg l.toList) w₀ fun r =>
      Shape pub C (n + 640) (fun c' => Plus cmd t c' ∨ c' = .sign (requestAt tb.pk c t r.1.1.1 I msg)) r.2.log ∧
      (∀ s ∉ seatsOf c l.toList, r.1.2 s = none) ∧ ∃ view, ∀ j ∈ l, ∃ kept st, Holding w₀ r.2 (c, j) st ∧
        OpenedAt g tb.pk c t I msg sec r.1.1.1 view r.1.1.2 j kept (r.1.2 (c, j)) r.2 st := by
  unfold requestedAt
  refine Plays.bind (Sure.and (plays_prepareAt fr sh small passes) (prepare_free (c := c) (t := t) (g := g) (F := F) (w := w₀)
    (Z := fun s => s.1 = c ∧ s.2 ∈ t.signers) fun s z => by obtain ⟨s1, s2⟩ := s; obtain ⟨rfl, m⟩ := z; exact (fr.free s2 m).2)) ?_
  rintro ⟨⟨rid, x⟩, w⟩ ⟨⟨sh, view, h⟩, free⟩
  have h' j : ∃ (kept : ByAttempt (Kept E)) (st : State E), j ∈ t.signers → Holding w₀ w (c, j) st ∧
      ReadyAt g t sec rid view x j kept st := by
    by_cases m : j ∈ t.signers
    · obtain ⟨kept, st, a, b⟩ := h j m; exact ⟨kept, st, fun _ => ⟨a, b⟩⟩
    · exact ⟨fun _ => none, ⟨sec j, fun _ => .idle, fun _ => none⟩, fun z => (m z).elim⟩
  choose k st h using h'
  have hold j (m : j ∈ t.signers) := (h j m).1
  replace h j (m : j ∈ t.signers) := (h j m).2
  dsimp only at sh h free ⊢
  have inI j (m : j ∈ t.signers) : I.Nonempty ∧ ∀ a ∈ I, (k j a).isSome := ⟨any, fun a u => ((h j m).has a).2 (has a u)⟩
  refine Plays.map (Sure.mono (round_sign (S := l) (st := st) (x := fun _ => .inl (.sign (requestAt tb.pk c t rid I msg)))
    (x' := fun _ => .sign t.signers rid I msg) (n := n + 512) (cmd := fun c' => Plus cmd t c' ∨ c' = .sign (requestAt tb.pk c t rid I msg))
    (sh.more (by omega) fun _ => .inl) (by omega) (fun j m => fr.clean j (sub m)) (fun j m _ => free (c, j) ⟨rfl, sub m⟩)
    (fun _ _ _ e => .inr (Sum.inl.inj e).symm) (fun j m => hold j (sub m)) (fun j m => ?_) fun j m =>
      step_sign (μ := Graupel.Control.digestOf (inner g) tb.pk msg) (h j (sub m)).idle (h j (sub m)).batch (inI j (sub m))
        (by rw [(h j (sub m)).secrets, fr.table j (sub m)]) rfl) ?_)
  · exact action_request (core := { (w₀.state (c, j)).1 with held := some (st j) }) (fr.core j (sub m)) (fr.seat j (sub m)) ..
  rintro ⟨r, v⟩ ⟨sh', yes, no, -⟩
  refine ⟨sh'.more (by omega) fun _ => id, fun s z => (no s z).1, F.base.hash (.request view I (Graupel.Control.digestOf (inner g) tb.pk msg)),
    fun j m => ⟨fun a => if a ∈ I then k j a else none, ?_⟩⟩
  obtain ⟨y, e, ry, hy, ev⟩ := yes j m
  subst e
  refine ⟨_, hy, (h j (sub m)).secrets, ⟨_, _, _, _, update_self ..⟩, ?_, fun a => ?_, fun a y u => ?_, ⟨_, _, ry⟩,
    ⟨(c, j), rfl, 2, ⟨_, _, ev⟩, _, _, _, ev, List.mem_cons_self⟩⟩
  · rw [show (sec j).table = tb from fr.table j (sub m)]; rfl
  · by_cases u : a ∈ I <;> simp [u, (h j (sub m)).has a, has a]
  · exact (h j (sub m)).fit a y (by split_ifs at u; exacts [u, nomatch u])
end
end Graupel.Reshare.Control
