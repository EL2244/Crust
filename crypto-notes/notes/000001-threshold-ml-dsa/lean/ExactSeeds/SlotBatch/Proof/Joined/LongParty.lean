import ExactSeeds.SlotBatch.Proof.Joined.LongBatch
import ExactSeeds.SlotBatch.Proof.Joined.UsableMoved
import ExactSeeds.SlotBatch.Proof.Joined.RunRel
import ExactSeeds.SlotBatch.Proof.Joined.PointsBook
import ExactSeeds.SlotRuns.Proof.TopApproved
/-! The attempts of open runs lie in batches that the party has passed. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Long
open Classical Finset Function Common Setup WholeCounts
open SlotRuns (Engine)
open SlotRuns.Engine (front speaks closes)
open SlotRuns.Proof.Hop (quiet_bind quiet_foldlM quiet_challenges)
open SeedEngine.Setting (Call)
open Protocol (Local MayStart)
open Label (Open Stable Plain front_open leaves_map leaves_seq leaves_all leaves_mono)

variable {Γ : Profile} {G : Engine Γ}
section Front
variable {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {up : (y : Q₀) → Prog Q R (R₀ y)}
  {coins : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {side : G.Side ρ Q R τ}
  {m : G.Mem ρ} {i : G.H} {Ok : G.Sight → Prop} {o : Q → Bool}
theorem front_quiet (st : Stable Ok) (h₂ : ∀ z, (coins z).Calls o 0) (h₃ : ∀ x, (hash x).Calls o 0)
    (rules : ∀ y x, (side.rules y x).Calls o 0) (macs : ∀ m i u x, Ok u → (side.macs m i u x).Calls o 0)
    (sends : ∀ m i u l x, Ok u → (side.sends m i u l x).Calls o 0) (admits : ∀ m i u y x, Ok u → (side.admits m i u y x).Calls o 0)
    (passes : ∀ m i u y x, Ok u → (side.passes m i u y x).Calls o 0) (op : Open Ok (m.runs i)) {x : G.Ask ρ}
    (p : WholeCounts.Acting i x) (q : Plain Ok m i x) (y : τ) : (front up coins hash pk side (.inr x) (m, y)).Calls o 0 := by
  have close (m i n x) : (closes side m i n x).Calls o 0 := (rules _ _).map
  have speak (m i n) {u} (s : Ok u) (l x) : (speaks pk side m i n u l x).Calls o 0 := (sends _ _ _ _ _ s).map
  cases x with
  | start j r l =>
    simp only [front]
    split
    · refine quiet_bind (rules _ _) fun r => ?_
      split
      · exact quiet_bind (h₂ _) fun _ => .ite (macs _ _ _ _ (q.2 _)).map (speak _ _ _ (q.2 _) ..)
      · trivial
    · trivial
  | approved j n z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u k
      exact quiet_bind (admits _ _ _ _ _ (op.get k)) fun r =>
        .ite (quiet_bind (rules _ _) fun _ => speak _ _ _ (op.get k) ..) (close ..)
    · trivial
  | reply j n e z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u k
      refine .ite (quiet_bind trivial fun r => ?_) (quiet_bind (by cases z; exacts [trivial, passes _ _ _ _ _ (op.get k)]) fun r => ?_) <;>
        exact .ite (close ..) (quiet_bind (h₂ _) fun _ => .ite (close ..) (quiet_bind (quiet_challenges h₃ _ _) fun _ =>
          quiet_bind (quiet_foldlM (fun _ _ => rules _ _) _ _) fun _ => .ite trivial (speak _ _ _ (st.next (op.get k) _ _ _) ..)))
    · trivial
  | _ => exact p.elim
theorem front_refused {r l y} (rules : (side.rules (.start i r) y).Calls o 0) (no : Leaves (·.1 = .refused) (side.rules (.start i r) y)) :
    (front up coins hash pk side (.inr (.start i r l)) (m, y)).Calls o 0 ∧
      Leaves (fun z => z.2.1 = m) (front up coins hash pk side (.inr (.start i r l)) (m, y)) := by
  simp only [front]
  split
  · exact ⟨SeedEngine.Keyed.Proof.Ends.calls (b := 0) no rules (by rintro ⟨_, _⟩ rfl; trivial),
      leaves_seq.2 (leaves_mono no (by rintro ⟨_, _⟩ rfl; rfl))⟩
  · exact ⟨trivial, rfl⟩
end Front

variable {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} (size : ℕ)
/-- Each attempt of the view has the digest of a passed batch and a small index. -/
def Tagged (books : List J.Book) (u : G.Sight) : Prop := ∀ a < u.req.attempts.length,
  (∃ B ∈ books, B.out.map (J.digest ·.digest) = some (u.seen a).tag.1) ∧ ∃ j < size, (u.seen a).tag.2 = (j : ℕ)
theorem tagged_stable (books : List J.Book) : Stable (Tagged size books) := fun _ _ e t h a l => by
  rw [t.1]; exact h a (e ▸ l)
variable (C) in
structure Fine (Z : Finset J.E.Dg) (i : G.H) (p : J.Party) : Prop where
  books : ∀ B ∈ p.books, B.rid ∈ Z ∧ B.req.attempts.length ≤ size
  honest : i ∈ C → p.books = []
  waits : ∀ b B, p.mind.joined b = some true → p.books[b]? = some B → B.out = none
  ready : ∀ a, p.mind.ready a = true → a.2 < size
  sights : Open (Tagged size p.books) p.sights
variable {size}
theorem Fine.mono {Z Z' i} {p : J.Party} (f : Fine C size Z i p) (h : Z ⊆ Z') : Fine C size Z' i p :=
  ⟨fun B b => ⟨h (f.books B b).1, (f.books B b).2⟩, f.honest, f.waits, f.ready, f.sights⟩
theorem Fine.fade {Z i} {p : J.Party} (f : Fine C size Z i p) {mind sights salts} (r : ∀ a, mind.ready a = true → p.mind.ready a = true)
    (j : ∀ b, mind.joined b = some true → p.mind.joined b = some true) (s : Open (Tagged size p.books) sights) :
    Fine C size Z i ⟨salts, p.books, mind, sights⟩ :=
  ⟨f.books, f.honest, fun b B h => f.waits b B (j b h), fun a h => f.ready a (r a h), s⟩
theorem open_mono {Ok Ok' : G.Sight → Prop} {l} (o : Open Ok l) (h : ∀ u, Ok u → Ok' u) : Open Ok' l := fun b u e => h u (o b u e)

/-- An ask that is no act of a run opens no view, and only a start adds a book. -/
theorem host_sights {a s streams} {x : J.Calls} (hx : isAct x = false) {st : J.State} {Ok : G.H → G.Sight → Prop}
    (stable : ∀ i, Stable (Ok i)) (o : ∀ i, Open (Ok i) (st.party i).sights) : Leaves (fun r => ∀ i, Open (Ok i) (r.2.party i).sights ∧
      (begins x = false → (r.2.party i).books.length = (st.party i).books.length)) (host H C a s streams x st) := by
  let Same (b : Bool) (st' : J.State) : Prop := ∀ i, Open (Ok i) (st'.party i).sights ∧
    (b = false → (st'.party i).books.length = (st.party i).books.length)
  have same (b) : Same b st := fun i => ⟨o i, fun _ => rfl⟩
  have put (b i) {p : J.Party} (h : Open (Ok i) p.sights) (l : b = false → p.books.length = (st.party i).books.length) :
      Same b (st.put i p) := fun j => by
    by_cases e : j = i
    · subst e; simpa [State.put] using ⟨h, l⟩
    · simpa [State.put, e] using o j
  have act {i y} (p : Plain (Ok i) (st.party i).mem i y) : Leaves (fun r => Same false r.2) (acts H C a s streams st i y) :=
    leaves_map.2 (leaves_mono (front_open _ _ _ _ (stable i) (o i) p _) fun _ h => put _ i h fun _ => rfl)
  have fin (i n B out) : Leaves (fun r => Same false r.2) (ends H C a s st i n B out) :=
    leaves_seq.2 (leaves_all (fun _ => by refine put false i ?_ fun _ => ?_; exacts [o i, List.length_set]) _)
  have wait {c : Prop} [Decidable c] {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ B, Leaves (fun r => Same false r.2) (k B)) :
      Leaves (fun r => Same false r.2) (if c then y.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split
    · cases y
      exacts [same _, hk _]
    · exact same _
  show Leaves (fun r : J.Answers x × J.State => Same (begins x) r.2) _
  rcases x with (z | z) | x
  · exact leaves_map.2 (leaves_all (fun _ => same _) _)
  · exact leaves_map.2 (leaves_all (fun _ => same _) _)
  cases x <;> simp only [Setup.host]
  case fix =>
    split
    exacts [leaves_map.2 (leaves_all (fun _ => same _) _), same _]
  case draw i => exact leaves_seq.2 (leaves_all (fun r => by cases r; exacts [same _, put _ i (o i) fun _ => rfl]) _)
  case start i x =>
    cases J.request x _ _
    · exact same _
    · refine leaves_seq.2 (leaves_all (fun r => ?_) _)
      split
      · exact leaves_seq.2 (leaves_all (fun r => by rcases r with _ | ⟨_, _⟩; exacts [same _, put _ i (o i) nofun]) _)
      · exact same _
  case join => exact wait fun B => leaves_seq.2 (leaves_all (fun r => by cases r; exacts [fin .., same _, same _]) _)
  case round => exact wait fun B => leaves_seq.2 (leaves_all (fun r => by cases r; exacts [fin .., same _, same _]) _)
  case verdict => exact wait fun B => leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun _ => fin ..) _)) _)
  case fail => exact wait fun B => fin ..
  case approve => exact act trivial
  case closeRun => exact act rfl
  case closeAttempt i x => cases item _ x; exacts [same _, act trivial]
  case drop i k x => cases item _ x; exacts [same _, act trivial]
  case restart => exact act rfl
  all_goals cases hx

variable (C size) in
def AllFine (Z : Finset J.E.Dg) (st : J.State) : Prop := ∀ i, Fine C size Z i (st.party i)
theorem fine_host (small : ∀ x y, J.order x = some y → y.r.attempts.length ≤ size) {a s streams} {x : J.Calls} (hx : isAct x = false)
    {st : J.State} {Z} (f : AllFine C size Z st) :
    Leaves (fun r => Grown (AllFine C size) Z (begins x).toNat r.2) (host H C a s streams x st) := by
  refine leaves_mono (Label.leaves_and (host_moved x st) (host_sights hx (fun i => tagged_stable size _) fun i => (f i).sights))
    fun ⟨_, st'⟩ ⟨mv, k⟩ => ?_
  have stay {st'} (h : AllFine C size Z st') : Grown (AllFine C size) Z (begins x).toNat st' := ⟨Z, Subset.rfl, le_self_add, h⟩
  dsimp only at mv k ⊢
  cases mv with
  | same => exact stay f
  | fix => exact stay f
  | salt i n => exact stay (put_all f ((f i).fade (fun _ => id) (fun _ => id) (f i).sights))
  | acts i mind sights fd =>
    have o := (k i).1
    simp only [State.put, update_self] at o
    refine stay (put_all f ((f i).fade ?_ ?_ o)) <;> obtain fd | ⟨r, -, -, -, rfl⟩ := fd
    · exact fd.ready
    · intro y h
      simp only [ExactSeeds.Proof.startAt] at h
      split_ifs at h
      exact h
    exacts [fd.joined, fun _ => id]
  | start i y r rid e hc =>
    have b : begins x = true := by
      by_contra c
      simpa [State.put] using (k i).2 (by simpa using c)
    obtain ⟨w, hw, -, -, l⟩ := request_shape e
    refine ⟨insert rid Z, subset_insert .., by rw [b]; exact card_insert_le .., put_all (fun j => (f j).mono (subset_insert ..))
      ⟨fun B hB => ?_, fun c => absurd c hc, fun n B j q => ?_, (f i).ready,
        open_mono (f i).sights fun u t a l => ⟨let ⟨B, m, d⟩ := (t a l).1; ⟨B, List.mem_append_left _ m, d⟩, (t a l).2⟩⟩⟩
    · rcases List.mem_append.1 hB with m | m
      · exact ⟨mem_insert_of_mem ((f i).books B m).1, ((f i).books B m).2⟩
      · cases List.mem_singleton.1 m
        exact ⟨mem_insert_self .., l.trans_le (small _ _ hw)⟩
    · rcases lt_or_ge n (st.party i).books.length with d | d
      · rw [List.getElem?_append_left d] at q
        exact (f i).waits n B (by simpa [ExactSeeds.Proof.joinAt, update_of_ne d.ne] using j) q
      · rw [List.getElem?_append_right d] at q
        cases List.mem_singleton.1 (List.mem_of_getElem? q)
        rfl
  | ends i b B out j e =>
    have mem := List.mem_of_getElem? e
    have hc : i ∉ C := fun c => by simp [(f i).honest c] at e
    have fd : Fades (hints H a s) ((st.party i).mind.verdict b B.req out.isSome) (ended C i (st.party i).mind b B out) := by
      unfold ended; rw [if_pos hc]; exact fades_sweeps _ _
    refine stay (put_all f ⟨fun B' hB => ?_, fun c => absurd c hc, fun n B' j' q => ?_, fun y h => ?_,
      open_mono (f i).sights fun u t a l => ⟨?_, (t a l).2⟩⟩)
    · obtain m | rfl := List.mem_or_eq_of_mem_set hB
      exacts [(f i).books B' m, (f i).books B mem]
    · have := fd.joined n j'
      by_cases d : n = b
      · subst d; simp [Local.verdict] at this
      · rw [List.getElem?_set_ne (Ne.symm d)] at q
        exact (f i).waits n B' (by simpa [Local.verdict, update_of_ne d] using this) q
    · have := fd.ready y h
      simp only [Local.verdict] at this
      split_ifs at this with c
      exacts [c.2.2.trans_le ((f i).books B mem).2, (f i).ready y this]
    · obtain ⟨B', m, d⟩ := (t a l).1
      obtain ⟨n, q⟩ := List.getElem?_of_mem m
      have ne : b ≠ n := fun c => by
        subst c
        cases e.symm.trans q
        simp [(f i).waits b B j e] at d
      exact ⟨B', List.mem_of_getElem? ((List.getElem?_set_ne ne).trans q), d⟩

variable {Q : Type} {R : Q → Type} {lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y)}
  {pk : Online.Key} {key : G.H → G.Wires} {read : J.State → G.H → G.Sight → Prog Q R G.Streams}
theorem fine_front {st : J.State} {Z} (f : AllFine C size Z st) {o : Q → Bool} (ho : ∀ z, (lift (.inr z)).Calls o 0)
    (hr : ∀ i u, Tagged size (st.party i).books u → (read st i u).Calls o 0) (i) {y : G.Ask noRule} (p : WholeCounts.Acting i y)
    (found : ∀ r l, y = .start i r l → ∀ x ∈ r.attempts, ∃ g, byDigest (st.party i).books g = some x.1) :
    let run := front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) pk
      (sideOn lift H C pk key read st i) (.inr y) ((st.party i).mem, (st.party i).mind)
    run.Calls o 0 ∧ Leaves (fun z => Fine C size Z i ⟨(st.party i).salts, (st.party i).books, z.2.2, z.2.1.runs i⟩) run := by
  intro run
  let I (q : Local Γ.N) : Prop := (∀ a, q.ready a = true → (st.party i).mind.ready a = true) ∧
    ∀ b, q.joined b = some true → (st.party i).mind.joined b = some true
  let side := sideOn lift H C pk key read st i
  let side' : G.Side noRule Q R (Local Γ.N) :=
    { side with rules := fun x q => if Mild i x ∨ ∃ r, x = .start i r then side.rules x q else pure (.refused, q) }
  have K : SlotRuns.Proof.Approval.Keeps I side' := by
    refine ⟨fun x q k => ?_, fun _ _ _ _ k => leaves_map.2 (leaves_all (fun _ => k) _), fun _ _ _ _ _ k => leaves_map.2 (leaves_all (fun _ => k) _),
      fun _ _ _ _ _ k => leaves_map.2 (leaves_all (fun _ => k) _), fun _ _ _ _ _ k => leaves_map.2 (leaves_all (fun _ => k) _)⟩
    show Leaves _ (ite _ _ _)
    split_ifs with c
    swap
    · exact k
    refine Guess.leaves_via ?_ _
    obtain c | ⟨r, rfl⟩ := c
    · exact leaves_mono (rules_fades c) fun _ d => ⟨fun a h => k.1 a (d.ready a h), fun b h => k.2 b (d.joined b h)⟩
    · refine leaves_mono (rules_start r) ?_
      rintro ⟨_, _⟩ (⟨-, -, -, rfl⟩ | ⟨-, rfl⟩)
      · refine ⟨fun a h => ?_, k.2⟩
        simp only [ExactSeeds.Proof.startAt] at h
        split_ifs at h
        exact k.1 a h
      · exact k
  have mind : Leaves (fun z => I z.2.2) run := by
    have := K.front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) pk (.inr y)
      ((st.party i).mem, (st.party i).mind) ⟨fun _ => id, fun _ => id⟩
    refine (congrArg (Leaves _) ?_).mp this
    cases y <;> try exact p.elim
    all_goals
      obtain rfl : _ = i := p
      simp only [run, front, closes, speaks, side', side, Mild, true_or, if_true, or_true, exists_apply_eq_apply', false_or]
  have quiet (x q) : (side.rules x q).Calls o 0 := quiet_of_none (quiet_rules ..) _
  have plain (q : Plain (Tagged size (st.party i).books) (st.party i).mem i y) : run.Calls o 0 ∧
      Leaves (fun z => Fine C size Z i ⟨(st.party i).salts, (st.party i).books, z.2.2, z.2.1.runs i⟩) run :=
    ⟨front_quiet (hash := fun z => pure (H z)) (tagged_stable size _) ho (fun _ => trivial) quiet (fun _ _ _ _ s => (hr _ _ s).map)
      (fun _ _ _ _ _ s => (hr _ _ s).map) (fun _ _ _ _ _ s => (hr _ _ s).map) (fun _ _ _ _ _ s => (hr _ _ s).map) (f i).sights p q _,
    leaves_mono (Label.leaves_and mind (front_open _ _ _ _ (tagged_stable size _) (f i).sights q _)) fun _ k => (f i).fade k.1.1 k.1.2 k.2⟩
  cases y <;> try exact p.elim
  case approved => exact plain p
  case reply => exact plain p
  case start j r plan =>
    obtain rfl : j = i := p
    by_cases may : MayStart Γ (alone (st.party j).mem.reqs (st.party j).mind) j r
    · refine plain ⟨rfl, fun g a l => ?_⟩
      have hx : r.attempts[a]? = some r.attempts[a] := List.getElem?_eq_getElem l
      obtain ⟨d, e⟩ := found r _ rfl _ (List.mem_of_getElem? hx)
      obtain ⟨lt, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
      have e := of_decide_eq_true e
      simp only [Engine.Mem.first, hx, Option.map_some, Option.getD_some, Engine.Mem.tag, Party.mem, List.getElem?_eq_getElem lt,
        Option.bind_some, e]
      exact ⟨⟨_, List.getElem_mem lt, e⟩, _, (f j).ready _ (may.2.2.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hx)), rfl⟩
    · have := front_refused (up := fun y : Empty => (y.elim : Prog Q R Unit)) (coins := fun z => lift (.inr z))
        (hash := fun z => pure (H z)) (pk := pk) (m := (st.party j).mem) (l := plan) (quiet (.start j r) (st.party j).mind)
        (Guess.leaves_via (leaves_mono (rules_start r) fun _ k => (k.resolve_left fun k => may k.2.2.1).1) _)
      exact ⟨this.1, leaves_mono (Label.leaves_and mind this.2) fun _ k => (f j).fade k.1.1 k.1.2 (k.2 ▸ (f j).sights)⟩
theorem fine_act {st : J.State} {Z} (f : AllFine C size Z st) {o : Q → Bool} (ho : ∀ z, (lift (.inr z)).Calls o 0)
    (hr : ∀ i u, Tagged size (st.party i).books u → (read st i u).Calls o 0) {x : J.Calls} (hx : isAct x = true) :
    (hostOn lift H C pk key read x st).Calls o 0 ∧ Leaves (fun r => AllFine C size Z r.2) (hostOn lift H C pk key read x st) := by
  obtain ⟨i, r, rfl⟩ | ⟨i, n, y, rfl⟩ | ⟨i, n, e, y, rfl⟩ := isAct_cases hx <;> simp only [hostOn]
  · cases e : own _ r with
    | none => exact ⟨trivial, f⟩
    | some q =>
      simp only [Option.elim]
      split_ifs
      swap
      · exact ⟨trivial, f⟩
      have := fine_front (H := H) (pk := pk) (key := key) f ho hr i (y := .start i q r.plan) rfl fun q' _ d x hx => by
        cases d
        simp only [own, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
        obtain ⟨l, e, l', -, rfl⟩ := e
        obtain ⟨z, e⟩ := mem_mapM e x hx
        obtain ⟨n, k, rfl⟩ := Option.map_eq_some_iff.1 e
        exact ⟨_, k⟩
      exact ⟨this.1.map, leaves_map.2 (leaves_mono this.2 fun _ k => put_all f k)⟩
  · have := fine_front (H := H) (pk := pk) (key := key) f ho hr i (y := .approved i n y) rfl nofun
    exact ⟨this.1.map, leaves_map.2 (leaves_mono this.2 fun _ k => put_all f k)⟩
  · have := fine_front (H := H) (pk := pk) (key := key) f ho hr i (y := .reply i n e y) rfl nofun
    exact ⟨this.1.map, leaves_map.2 (leaves_mono this.2 fun _ k => put_all f k)⟩
end ExactSeeds.SlotBatch.Joined.Proof.Long
