import Refine.MoulinMajority.Proof.Coordinator.ReplayStep
import MoulinMajority.Proof.CallFlowBlind
open Common MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
/-! # The message of a replay against the message that the party sent -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinMajority.Task G} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {n : ℕ}
  {e : Staged G} {l : Link G} {H : Here G} {w : Words G} {s : Outgoing G (PartyState G)} {k : EarlyRest G} {c' : prepare.Early}

theorem replayed_get {β : Type} {s k} : ∀ (q : ℕ) {γ : List (Broadcast G)} {p : PreCommit G β}, q < γ.length →
    p.after (heardOf (γ.take q)) = .send s k → (replayed p γ)[q]? = some s
  | 0, r :: γ, p, _, e => by rw [List.take_zero, heardOf, List.map_nil, after_nil] at e; subst e; rfl
  | q + 1, r :: γ, p, lt, e => by
    cases p <;> first | exact replayed_get q (γ := γ) (by simpa using lt) e | cases e
theorem uses_getD {γ : Type} [Zero γ] (v : Use → γ) (u : Use) : (uses.map v).getD (uses.idxOf u) 0 = v u := by
  have idx : uses.idxOf u < uses.length := List.idxOf_lt_length_of_mem (by simp [uses])
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem idx, List.getElem_idxOf, Option.map_some, Option.getD_some]
theorem draw_zero (m k : ℕ) : Stream.draw 0 m k = 0 := by
  have z (a n) : integer (Stream.read 0 a n) = 0 := by
    have : ∀ L : List ℕ, integer (L.map fun i => nth (0 : MoulinMajority.Stream) (a + i)) = 0 := fun L => by
      induction L with
      | nil => rfl
      | cons x L ih =>
        have : nth (0 : MoulinMajority.Stream) (a + x) = 0 := by unfold nth; split <;> rfl
        rw [List.map_cons, this]; exact (congrArg (0 + 256 * ·) ih :)
    exact this _
  rw [draw_getD, Stream.kept_eq_in]
  generalize 2 ^ 22 + 1024 = N
  have all : ∀ y ∈ Stream.keptIn 0 m 0 N, y.1 = 0 := fun y hy => by
    simp only [Stream.keptIn, z, Nat.zero_mod, List.mem_filter, List.mem_map] at hy
    obtain ⟨⟨i, -, rfl⟩, -⟩ := hy; rfl
  generalize Stream.keptIn 0 m 0 N = L at all
  rw [List.getD_eq_getElem?_getD]
  rcases e : L[k]? with _ | y
  exacts [rfl, all y (List.mem_of_getElem? e)]
theorem arc_eq (ht : H.l.task = l.task) {o : Party G} (ho : o ∈ H.l.task.partners H.l.party) (a b : Party G) {u : Use} (hu : u ≠ .online) :
    H.arcAt X o a b u = arcOf X l H.runs o a b u := by
  funext n
  have sp (q) : H.l.streamId a b u q = l.streamId a b u q := by simp only [Link.streamId, ht]
  rw [arcOf, uses_getD]
  simp only [Here.arcAt, if_neg hu, if_pos ho, sp]
  have one (q : Bool) (m : ℕ) : (match (l.streamId a b u q).input with | some y => (X.gOf y.1 (H.runs o :: y.2)).draw m n | none => 0) =
      Stream.draw ((l.streamId a b u q).input.elim 0 fun y => X.gOf y.1 (H.runs o :: y.2)) m n := by
    cases (l.streamId a b u q).input
    exacts [(draw_zero _ _).symm, rfl]
  exact Prod.ext (congrArg Nat.cast (one false _)) (congrArg Nat.cast (one true _))
/-- The disclosed seeds and keys of party j meet their commitments. -/
structure Bound (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (w : Words G) (j : Party G) : Prop where
  seeds : ∀ y ∈ (seedsOf l w j).zipIdx, seedCom X l.task h j y.2 y.1 = (h.octets 0 j).getD y.2 []
  keys : ((l.task.partners j).map fun a =>
    (X.gOf "key" (keyOf l w j a :: l.sid :: ({ l with party := j }.ends a).map (le 2 ∘ l.task.number))).read 0 192) = h.octets 1 j
/-- The message of party j in round q + 1 passes the game's test. -/
def Meets (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (w : Words G) (j : Party G) (q : ℕ) : Prop :=
  ∀ e ∈ h[q]?, ∀ s ∈ (dueFrom l h j)[q]?, Same l.task j (s.body (heldBy X l h w j)) (e.2.1 j)
theorem octets_eq {p : ByteBlame.Parts G} (c : (p.map (·.1)).countP (· matches .octets _) ≤ 1) {x} (hx : x ∈ p) (u : x.1 matches .octets _) :
    p.octets = x.2 := by
  rw [List.countP_map, List.countP_eq_length_filter] at c
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, u⟩ : (p.find? (·.1 matches .octets _)).isSome)
  rw [Parts.octets]; erw [hy]
  rw [only_one c hx (List.mem_of_find?_eq_some hy) u (List.find?_some hy)]; rfl
/-- The link l names the session and the string of the dithers of the rounds h. -/
structure Names' (t : MoulinMajority.Task G) (l : Link G) (h : ByteBlame.RoundLog G) : Prop where
  (task : l.task = t) (three : 3 ≤ h.length) (last : ∀ e, h[h.length - 1]? = some e → l.sid = e.1.sid ∧ l.ditherSalt = e.1.ditherSalt)
variable (c : Told X key z t i parts h) (N : Names' t l h) (u : h[n]? = some e) (n1 : 1 ≤ n) (hj : j ∈ t.parties)
  (a : Holds t parts j (nonceOf h j) (seedsOf l w j) (keyOf l w j) h n e.1 H) (E : EarlyBut X .replay c' H)
include c N u
theorem Told.named : (1 ≤ n → l.sid = e.1.sid) ∧ (2 ≤ n → l.ditherSalt = e.1.ditherSalt) := by
  have lt := (List.getElem?_eq_some_iff.1 u).1
  obtain ⟨y, v⟩ : ∃ y, h[h.length - 1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨p, q⟩ := c.stays u (h.length - 1 - n) (by rwa [show n + (h.length - 1 - n) = h.length - 1 by omega])
  exact ⟨fun o => (N.last y v).1.trans (p o), fun o => (N.last y v).2.trans (q o)⟩
include n1 hj a E
/-- The body of the replay is the body on all that the party held. -/
theorem Told.body (fl : stepsAfter t j (h.take n) = .send s k) : s.body H.own = s.body (heldBy X l h w j) := by
  have lt := (List.getElem?_eq_some_iff.1 u).1
  obtain ⟨sid, nu⟩ := c.named N u
  rw [heldBy, (gives_own l h j _ _).val]
  refine Road.blind G t j _ s k _ _ c.sound.setup c.batch hj fl ?_
  rw [List.length_map, List.length_take_of_le lt.le]
  refine ⟨fun o ho v hv => ?_, fun b o x f => ?_, fun two p _ _ => ?_⟩
  · have m : o ∈ (partyList H.l.task).erase H.l.party := by
      rw [a.task, a.party, c.sound.nodup.mem_erase_iff]
      exact ⟨fun d => c.sound.partners_nodup.2 (d ▸ ho), partners_sub ho⟩
    have ho' : o ∈ H.l.task.partners H.l.party := by rwa [a.task, a.party]
    have nm := E.named (by rw [a.count]; omega) o m v
    simp only [ownOf, lookup_map, N.task, ho, if_true, Option.getD_some]
    rw [← a.runs, ← arc_eq (a.task.trans N.task.symm) ho' _ _ hv, ← arc_eq (a.task.trans N.task.symm) ho' _ _ hv, ← a.party]
    exact ⟨funext fun n => (nm n).1, funext fun n => (nm n).2⟩
  · exact (congrFun (congrFun (congrFun a.handed b) o) x).trans ((handed_take f h lt.le).trans (by rw [← N.task]; rfl))
  · have ne : l.ditherSalt ≠ [] := by
      rw [nu two, ← a.nu]; exact fun d => by have := (E.salt (by rw [a.count]; omega)).2; rw [d] at this; cases this
    show H.dith p = _
    rw [E.dith (by rw [a.count]; omega), a.seeds]
    simp only [ownOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
    cases (seedsOf l w j)[p]? with
    | none => rfl
    | some y => simp only [Option.elim, Option.map_some, Option.getD_some, Function.comp, ditherAt, if_neg (nu two ▸ ne), Link.dither, a.task, N.task,
        a.party, a.rid, a.nu, sid n1, nu two, Nat.zero_add]
omit E n1 hj in
theorem Told.again (b : Message G) : entriesAt X H b H.l j = Coordinator.again X l h w j e.1 b := by
  have F := c.chron.each n e u
  have bf := (before c.batch ((List.getElem?_eq_some_iff.1 u).1.le.trans c.most)).1
  rw [entriesAt, Coordinator.again, a.fields, F.toLinked.fields, a.task, N.task]
  refine List.flatMap_congr fun f hf => ?_
  rw [show next X _ _ = _ from Here.entry_gives X _ b f _]
  have := bf f (List.mem_of_mem_filter hf)
  cases f <;> first | exact this.elim |
    simp only [Here.entryAt, Link.ends, a.task, a.party, a.count, a.nonce, a.rid, a.audited, a.seeds, a.runs, F.task, F.count]
/-- The digests agree just when the message passes the game's test, if nothing collides. -/
theorem Told.met (fl : stepsAfter t j (h.take n) = .send s k) (B : Bound X l h w j) (sd : n = 3 → falseSeeds X e.1 (h.take 3) e.2.1 = [])
    (no : ¬ Clash X l h w) :
    digestOf X (entriesAt X H (s.body H.own) H.l j) = digestOf X (untagged (e.2.1 j)) ↔ Meets X l h w j n := by
  have F := c.chron.each n e u
  have lt := (List.getElem?_eq_some_iff.1 u).1
  obtain ⟨bf, one⟩ := before c.batch (lt.le.trans c.most)
  have jo := mem_olds.2 hj
  have due : (dueFrom l h j)[n]? = some s := by
    rw [dueFrom, N.task]; exact replayed_get n (by simpa using lt) (by rwa [← List.map_take])
  have mem : (s, e) ∈ ((dueFrom l h j).zip h).tail := List.mem_iff_getElem?.2 ⟨n - 1, by
    rw [List.getElem?_tail, show n - 1 + 1 = n by omega, List.getElem?_zip_eq_some]; exact ⟨due, u⟩⟩
  obtain ⟨P1, P2⟩ := (F.parted j jo).fields
  have oct : ∀ x ∈ e.2.1 j, x.1 matches .octets _ → j ∈ x.1.senders e.1.task → x.2.flatten = H.entryAt X (s.body H.own) x.1 := by
    intro x hx o se
    have oc := octets_eq (by rwa [P1, F.toLinked.fields]) hx o
    have b := bf x.1 (by rw [← F.toLinked.fields, ← P1]; exact List.mem_map_of_mem hx)
    have fi := P2 x hx
    obtain ⟨f, x⟩ := x
    cases f <;> try cases o
    dsimp only at oc se fi ⊢
    rcases b with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · obtain ⟨A, au⟩ := E.audit (by rw [a.count])
      have r : j ∈ t.rounders := (mem_sort _).1 se
      simp only [formK, sentForm, Field.senders, mem_sort, r, not_true, if_false, F.count, Nat.reduceEqDiff, F.task] at fi
      have xl : x.length = (e.1.audited.sort (· ≤ ·)).length := by
        rw [← fi.length_eq, ← a.audited, au, length_sort, A.card.1, a.task, List.length_replicate]
      simp only [Here.entryAt, a.count, Nat.reduceEqDiff, if_false, a.audited, a.seeds, List.flatMap_def]
      refine congrArg _ (List.ext_getElem (by rw [xl, List.length_map]) fun q h1 h2 => by_contra fun ne => no ⟨j, N.task ▸ jo, _, mem, .inr ⟨F.count, ?_⟩⟩)
      rw [List.getElem_map] at ne
      generalize hc : (e.1.audited.sort (· ≤ ·))[q]'(xl ▸ h1) = cc at ne
      have m : (cc, x[q]) ∈ (e.1.audited.sort (· ≤ ·)).zip (e.2.1 j).octets := by
        rw [oc]; exact List.mem_iff_getElem?.2 ⟨q, by simp [List.getElem?_zip_eq_some, ← hc, List.getElem?_eq_getElem h1]⟩
      have lt' : cc < (seedsOf l w j).length := by
        have := mem_range.1 (A.card.2 (au ▸ a.audited ▸ (mem_sort _).1 (hc ▸ List.getElem_mem _)))
        rw [← a.seeds, E.seedsSized.1, a.party, a.task, if_pos r]; rwa [a.task] at this
      have d := B.seeds (_, cc) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt'))
      have b := List.filter_eq_nil_iff.1 (sd rfl) j (by rw [F.task]; exact se)
      simp only [List.any_eq_true, not_exists, not_and, decide_eq_true_eq, not_not] at b
      refine ⟨_, m, ne, ?_⟩
      rw [List.getD_eq_getElem _ _ lt']
      refine .trans ?_ d.symm
      have := b _ m
      simpa only [seedCom, nonceOf, RoundLog.octets, List.getElem?_take_of_lt (show 0 < 3 by omega), F.task, N.task] using this
    · rw [show x = h.octets 1 j from oc.symm.trans (by simp only [RoundLog.octets, u, Option.elim]), ← B.keys]
      simp only [Here.entryAt, a.count, one_ne_zero, if_false, if_true, a.task, a.party, a.runs, a.rid, (c.named N u).1 le_rfl, N.task,
        Link.ends, List.flatMap_def]
      rfl
  have iff := met_iff (X := X) (b := s.body H.own) (a.task.trans F.task.symm) a.party n1 (F.task ▸ jo) (F.parted j jo)
    (by rwa [F.toLinked.fields, F.task]) oct
  have en : entriesAt X H (s.body H.own) e.1 j = entriesAt X H (s.body H.own) H.l j := by
    rw [entriesAt, entriesAt, a.fields, F.toLinked.fields, a.task, F.task]
  rw [en, F.task, ← N.task] at iff
  have body := c.body N u n1 hj a E fl
  refine ⟨fun d e' v s' v' => ?_, fun m => by rw [iff.2 (body ▸ m e u s due)]⟩
  cases u.symm.trans v; cases due.symm.trans v'
  refine body ▸ iff.1 (by_contra fun ne => no ⟨j, N.task ▸ jo, _, mem, .inl ?_⟩)
  rw [← body, ← c.again N u a]
  exact ⟨Ne.symm ne, d⟩
omit u n1 hj a E
/-- The count of rounds from round 2 on whose messages pass the test before one fails. -/
theorem Told.differs (j : Party G) : let d := (List.zipWith (fun s y => ¬ Same l.task j (s.body (heldBy X l h w j)) (y.2.1 j)) (dueFrom l h j) h).tail.findIdx id
    ∀ m, m < h.length → (m ≤ d ↔ ∀ q < m, Meets X l h w j (q + 1)) := by
  intro d m hm
  have due (q) (hq : q < h.length) : ∃ s, (dueFrom l h j)[q]? = some s := by
    obtain ⟨s, k, f, -⟩ := c.flies (List.getElem?_eq_getElem hq) j
    exact ⟨s, by rw [dueFrom, N.task]; exact replayed_get q (by simpa using hq) (by rwa [← List.map_take])⟩
  have co (L : List Prop) : (L >>= fun a => pure (decide a) : List Bool) = L.map fun a => decide a := List.flatMap_pure_eq_map ..
  have len : h.length ≤ (dueFrom l h j).length := by
    obtain ⟨s, v⟩ := due (h.length - 1) (by omega); have := (List.getElem?_eq_some_iff.1 v).1; omega
  obtain ⟨L, eL, lL, gL⟩ : ∃ L : List Bool, d = L.findIdx id ∧ L.length = h.length - 1 ∧ ∀ q (hq : q < L.length), (L[q] = false ↔ Meets X l h w j (q + 1)) := by
    refine ⟨_, rfl, ?_⟩
    erw [co]
    refine ⟨by simp; omega, fun q hq => ?_⟩
    have hq' : q + 1 < h.length := by simp at hq; omega
    simp only [List.getElem_map, List.getElem_tail, List.getElem_zipWith, decide_eq_false_iff_not, not_not, Meets]
    refine ⟨fun v e' a s' b => ?_, fun v => v _ (List.getElem?_eq_getElem hq') _ (List.getElem?_eq_getElem (by omega))⟩
    cases (List.getElem?_eq_getElem hq').symm.trans a; cases (List.getElem?_eq_getElem (show q + 1 < _ by omega)).symm.trans b; exact v
  rw [eL]
  refine ⟨fun le q hq => (gL q (by omega)).1 (List.not_of_lt_findIdx (show q < L.findIdx id by omega)), fun all => by_contra fun gt => ?_⟩
  have lt : L.findIdx id < L.length := by omega
  exact absurd ((gL _ lt).2 (all _ (by omega))) (by simpa using List.findIdx_getElem (w := lt))
end Refine.Moulin.Coordinator
