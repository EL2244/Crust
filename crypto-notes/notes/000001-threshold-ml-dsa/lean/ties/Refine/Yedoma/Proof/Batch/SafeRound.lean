import Refine.Yedoma.Proof.Batch.RoundImages
/-! # The steps of the rounding return -/
namespace Refine.Yedoma.Proof.Batch.Round
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open Classical
variable {E : Sight} {x : Seen}

/-- The pieces take their forms from a list that may be longer. -/
theorem give_stays (S : Serves E) {count r l form} (hc : Pieces.Cover x.net count r l) (now : x.Until r) (hl : count ≤ form.length)
    (hq : Under q form) : Stays E x (Pieces.give l form) fun _ => True := by
  obtain ⟨c1, -, c3, c4⟩ := hc
  refine (Stays.foldlM (fun i a => a = count * i / l.length) (by simp) fun i hi a ha => ?_).bind fun _ _ => Stays.pure trivial
  obtain ⟨⟨o, e⟩, -⟩ := c4 i hi
  have m1 : count * i / l.length ≤ count * (i + 1) / l.length := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have m2 : count * (i + 1) / l.length ≤ count := Nat.div_le_of_le_mul (by rw [Nat.mul_comm l.length]; exact Nat.mul_le_mul_left _ hi)
  have hs : Pieces.size count l.length i < lanes := by unfold Pieces.size; omega
  refine (Stays.reads fun r hr => (S.points r x _ _ hr e hs).1).bind fun n hn => ?_
  dsimp only [Pieces.size] at hn
  refine (Stays.need (by omega)).bind fun _ _ => (Stays.of ((S.gives x _ _ e hs).2.1 _ (.inl rfl) rfl now ?_ ?_)).bind
    fun _ _ => Stays.pure (by omega)
  · simp only [Pieces.size, List.length_take, List.length_drop]; omega
  · exact fun z hz => hq z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
theorem shown_stays (S : Serves E) (h : x.stage ≠ .joined) :
    Stays E x shown fun y => ∃ bits residues, y = .of bits residues ∧ y.Stand x.net x.done := fun r hr =>
  let ⟨_, _, e, hr', h⟩ := Stays.shown S h r hr
  ⟨_, _, e, hr', by cases e; exact ⟨_, _, rfl, h⟩⟩
omit X in
theorem leaders_le (p : Profile) : p.leaders ≤ 3 := by
  unfold Profile.leaders Profile.codeOf Code.of
  split
  · simp [Code.leadersOf]; omega
  · split <;> simp [Code.leadersOf]

/-- all has a list for each entry, and the lists of the entries in T that me knows have their lengths. -/
def Done (D : Deal.Dealing) (me : ℕ) (T : ℕ → Prop) (all : List (List ℕ)) : Prop := all.length = D.entries.length ∧
  ∀ i < D.entries.length, T i → D.entries[i]!.Knows me → all[i]!.length = D.entries[i]!.count
omit X in
theorem Done.mono {D me all} {T T' : ℕ → Prop} (h : Done D me T all) (k : ∀ i, T' i → T i) : Done D me T' all :=
  ⟨h.1, fun i hi t => h.2 i hi (k i t)⟩
omit X in
theorem Done.set {D me all T e own} (h : Done D me T all) (k : D.entries[e]!.Knows me → List.length own = D.entries[e]!.count) :
    Done D me (fun i => T i ∨ i = e) (all.set e own) := by
  refine ⟨by simpa using h.1, fun i hi t g => ?_⟩
  have hi' : i < all.length := h.1 ▸ hi
  by_cases he : i = e
  · subst he; rw [getElem!_pos _ i (by simpa using hi')]; simpa using k g
  · rw [getElem!_pos _ i (by simpa using hi'), List.getElem_set_ne (Ne.symm he), ← getElem!_pos all i hi']
    exact h.2 i hi (t.resolve_right he) g
/-- The side of entry e takes these points. -/
def Fed (E : Sight) (x : Seen) (D : Deal.Dealing) (y : ℕ × List ℕ) : Prop :=
  y.1 < D.entries.length ∧ ∀ w ∈ D.entries[y.1]!.side, Stays E x (giveResidues w y.2) fun _ => True
/-- The late numbers and sides so far, with at most n sides. -/
def Late (E : Sight) (x : Seen) (D : Deal.Dealing) (T : ℕ → Prop) (n : ℕ) (y : List (List ℕ) × List (ℕ × List ℕ)) : Prop :=
  Done D x.me T y.1 ∧ y.2.length ≤ n ∧ ∀ z ∈ y.2, Fed E x D z
theorem Late.mono {D y n n'} {T T' : ℕ → Prop} (h : Late E x D T n y) (k : ∀ i, T' i → T i) (hn : n ≤ n') : Late E x D T' n' y :=
  ⟨h.1.mono k, h.2.1.trans hn, h.2.2⟩

variable {b : Mind} {U : U32} {carried : List New} (G : Ground E x b U carried)
include G
/-- The rounding of a slot, on the attempts of its last lot. -/
theorem rounding_of {l} (hl : l ∈ b.layout.slots) {r} (hr : r ∈ l.2.rounding) : ∃ low ∈ l.2.lots.getLast?, 0 < low.count ∧
    low.first + low.count ≤ 64 ∧ low.first + low.count ≤ b.o.attempts.length ∧
    b.layout.Rounds x.net (turns b.o carried) low.first low.count r := by
  obtain ⟨counts, h, -⟩ := G.stands.slots.2
  obtain ⟨low, e, hk, hR, -⟩ := (h l hl).rounding.2 r hr
  have F := G.stands.formed.1.2.2 l hl
  have m := List.mem_of_getLast? e
  have := F.2 low m
  rw [hk] at this
  exact ⟨low, e, (F.1.lots.2 low m).1, (F.1.lots.2 low m).2, this, hR⟩
theorem _root_.Refine.Yedoma.Proof.Batch.differences_stays (A) (now : x.stage = .ready) (hd : x.done = b.layout.rounds[1]!)
    (hl : b.p.leaders = 0) (hs : Shaped b) (hf : NamesNew b.o → Full b) : Stays E x (b.differences A) fun _ => True := by
  have S := G.laws.serves
  have ⟨hp, ho, _⟩ := G.stands.formed.1
  refine Stays.forM fun l hl' => ?_
  dsimp only
  cases hr : l.2.rounding with
  | none => exact Stays.pure trivial
  | some r =>
    obtain ⟨low, e, h0, h64, ha, hc, hlong, hn, hR⟩ := rounding_of G hl' hr
    rw [if_neg (by simp [hl])] at hR
    have hne : l.2.lots ≠ [] := by rintro h; simp [h] at e
    have hi : l.2.lots.length - 1 < l.2.lots.length := by have := List.length_pos_iff.2 hne; omega
    have el : l.2.lots[l.2.lots.length - 1] = low := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi] at e; exact Option.some.inj e
    refine (Stays.entry hi).bind fun z hz => ?_
    rw [hz, el]
    refine (Stays.look fun t ht => ((G.below.deal E S _ x G.stands.dealing.1 (by simp [now])).1 r.lines t ht hc).2).bind fun m hm => ?_
    refine (Stays.foldlM (fun _ => Residues q r.lines.count) ⟨hm.1, by simpa [Deal.modulusOf, hlong] using hm.2⟩ fun k hk f hf' => ?_).bind
      fun f hf' => give_stays S hR.2.1 ⟨now, hd.le⟩ (hf'.1 ▸ hn) hf'.2
    simp only [List.length_range, List.getElem_range] at hk ⊢
    obtain ⟨v, ev, hv⟩ := images_some ho hs hf A (first := low.first + k) (count := 1) (f := (some ·.y)) (by omega) fun h _ g => ⟨_, rfl, g.1⟩
    obtain ⟨w, ew⟩ : ∃ w, subtract v (rounded b.p low.count k) f = some w :=
      ⟨_, given_eq.2 ⟨⟨hv, hf'.2, fun n g => (rounded_lt hp hk g).trans_le (hf'.1 ▸ hn)⟩, rfl⟩⟩
    exact Stays.may ⟨w, Option.bind_eq_some_iff.2 ⟨v, ev, ew⟩, hf'.1 ▸ subtract_facts ew⟩

variable (A : Matrix) (now : x.stage = .ready) (hd : x.done + 1 = b.layout.lateRound) (hs : Shaped b) (hf : NamesNew b.o → Full b)
include now hd hs hf
/-- One run of attempts under leaders. -/
theorem run_stays {run : ℕ × ℕ × List ℕ} {T n y} (hl : 0 < b.p.leaders) (h64 : run.1 + run.2.1 ≤ 64)
    (ha : run.1 + run.2.1 ≤ b.o.attempts.length) (hw : run.2.2.length = b.p.leaders + 1) (hn : n + 4 < lanes)
    (he : ∀ w ≤ b.p.leaders, let e := b.d.entries[run.2.2[w]!]!
      run.2.2[w]! < b.d.entries.length ∧ e.count = run.2.1 * 1536 ∧ e.long ∧ e.late ∧
        if w < b.p.leaders then ∃ j i a, e.owner = .dealer j i a else ∃ V, e.owner = .outside V)
    (h : Late E x b.d T n y) : Stays E x (run.2.2.zipIdx.foldlM (init := y) fun x (e, w) => do
      let (points, own) ← may (b.ledWord A run w)
      need (e < x.1.length ∧ x.2.length < lanes)
      pure (x.1.set e own, x.2 ++ [(e, points)])) (Late E x b.d (fun i => T i ∨ i ∈ run.2.2) (n + 4)) := by
  have ⟨hp, ho, _⟩ := G.stands.formed.1
  have h3 := leaders_le b.p
  refine (Stays.foldlM (fun w => Late E x b.d (fun i => T i ∨ i ∈ run.2.2.take w) (n + w)) (h.mono (by simp) le_rfl) fun w hw' z hz => ?_).mono
    fun z hz => hz.mono (by simp) (by simp; omega)
  simp only [List.length_zipIdx] at hw'
  obtain ⟨e1, e2, e3, e4, e5⟩ := he w (by omega)
  rw [getElem!_pos run.2.2 w hw'] at e1 e2 e3 e4 e5
  simp only [List.getElem_zipIdx, zero_add]
  obtain ⟨points, ep, hpts⟩ : ∃ l ∈ (if w < run.2.2.length - 1 then b.images A run.1 run.2.1 (·.summands[w]?) else some []),
      w < b.p.leaders → Residues q (run.2.1 * 1536) l := by
    split
    · obtain ⟨l, e, g⟩ := images_some ho hs hf A (f := (·.summands[w]?)) ha fun h _ g =>
        have : w < h.summands.length := by rw [g.2.1]; omega
        ⟨_, List.getElem?_eq_getElem this, g.2.2.1 _ (List.getElem_mem this)⟩
      exact ⟨l, e, fun _ => g⟩
    · exact ⟨_, rfl, by omega⟩
  obtain ⟨own, eo, hown⟩ : ∃ l ∈ (if b.d.entries[run.2.2[w]].Knows b.me then b.images A run.1 run.2.1 (some ·.own) else some []),
      Under q l ∧ (b.d.entries[run.2.2[w]].Knows b.me → l.length = run.2.1 * 1536) := by
    split
    · obtain ⟨l, e, g⟩ := images_some ho hs hf A (f := (some ·.own)) ha fun h _ g => ⟨_, rfl, by simpa [hl] using g.2.2.2⟩
      exact ⟨l, e, g.2, fun _ => g.1⟩
    · next g => exact ⟨_, rfl, nofun, fun g' => (g g').elim⟩
  obtain ⟨last, el, hlast⟩ : ∃ l ∈ (if w = run.2.2.length - 1 then lastWords b.p.codeOf own else some own), l.length = own.length := by
    split
    · exact ⟨_, given_eq.2 ⟨hown.1, rfl⟩, by simp⟩
    · exact ⟨_, rfl, rfl⟩
  refine (Stays.may (post := (· = (points, last))) ⟨_, ?_, rfl⟩).bind ?_
  · simp only [Option.mem_def] at ep eo el
    simp only [Mind.ledWord, Option.bind_eq_bind, ite_bind, Option.mem_def, Option.bind_eq_some_iff]
    exact ⟨_, given_eq.2 ⟨h64, rfl⟩, _, ep, _, List.getElem?_eq_getElem hw', _, List.getElem?_eq_getElem e1, _, eo, _, el, rfl⟩
  rintro _ rfl
  refine (Stays.need ⟨hz.1.1 ▸ e1, by have := hz.2.1; omega⟩).bind fun _ _ => Stays.pure ⟨(hz.1.set fun g => ?_).mono fun i g => ?_, ?_, ?_⟩
  · rw [getElem!_pos b.d.entries _ e1, ← G.me] at g
    rw [hlast, hown.2 g, e2]
  · rw [List.take_succ_eq_append_getElem hw', List.mem_append, List.mem_singleton] at g
    tauto
  · have := hz.2.1; simp; omega
  · intro z' g
    rcases List.mem_append.1 g with g | g
    · exact hz.2.2 z' g
    cases List.mem_singleton.1 g
    refine ⟨e1, fun s g => ?_⟩
    have O := G.stands.dealing.2.2.2.1.2.1 b.d.entries[run.2.2[w]]! (by rw [getElem!_pos b.d.entries _ e1]; exact List.getElem_mem _) e4
    split at e5
    · next lt =>
      obtain ⟨j, i, a, e5⟩ := e5
      simp only [e5, if_true] at O
      obtain ⟨-, s', g', y', ey, r1, r2, r3, r4, -⟩ := O
      cases g.symm.trans g'
      have : run.2.1 * 1536 < lanes := by simp only [lanes]; omega
      have hr : y'.ring = .Residue := by rw [r1, e3]; rfl
      exact Stays.of ((G.laws.serves.gives x _ _ ey (by omega)).2.1 _ (.inl hr) r4 ⟨now, by omega⟩ (by rw [(hpts lt).1]; omega)
        (by rw [hr]; exact (hpts lt).2))
    · obtain ⟨V, e5⟩ := e5
      simp only [e5] at O
      rw [O.1] at g; cases g
/-- One slot. -/
theorem slot_stays {l T n y} (hl : l ∈ b.layout.slots) (hn : n + 256 < lanes) (h : Late E x b.d T n y) :
    Stays E x (l.2.rounding.elim (pure y) fun r => do
      let (numbers, sides) ← r.runs.foldlM (init := y) fun x run => run.2.2.zipIdx.foldlM (init := x) fun x (e, w) => do
        let (points, own) ← may (b.ledWord A run w)
        need (e < x.1.length ∧ x.2.length < lanes)
        pure (x.1.set e own, x.2 ++ [(e, points)])
      let shift ← may ((Pieces.opened (← shown) r.opened).bind (less · b.p.codeOf.roundingConstant))
      if shift = [] then pure (numbers, sides) else do
        need (r.lines.count < lanes)
        pure (← b.d.absorb b.me r.lines (shift.take r.lines.count ++ .replicate (r.lines.count - shift.length) 0) numbers, sides))
      (Late E x b.d (fun i => T i ∨ ∃ r ∈ l.2.rounding, if 0 < b.p.leaders then ∃ z ∈ r.runs, i ∈ z.2.2 else ∃ z ∈ r.lines.words[0]!, z.1 = i)
        (n + 256)) := by
  have S := G.laws.serves
  have joined : x.stage ≠ .joined := by simp [now]
  have hq : b.p.codeOf.roundingConstant < q := Nat.mod_lt _ (by decide)
  cases hr : l.2.rounding with
  | none => exact Stays.pure (h.mono (by simp) (by omega))
  | some r =>
    obtain ⟨low, -, h0, h64, ha, hc, hlong, hn', hR⟩ := rounding_of G hl hr
    by_cases lead : 0 < b.p.leaders
    · rw [if_pos lead] at hR
      obtain ⟨r1, r2, r3⟩ := hR
      obtain ⟨-, c1, c2⟩ := stretches_cover (low := ⟨.Low, low.first, low.count, none, [], 0, none⟩) (turns := turns b.o carried)
      rw [← r2] at c1 c2
      simp only [List.length_map] at c1
      refine (Stays.foldlM (fun k => Late E x b.d (fun i => T i ∨ ∃ z ∈ r.runs.take k, i ∈ z.2.2) (n + 4 * k)) (h.mono (by simp) le_rfl)
        fun k hk z hz => ?_).bind fun ⟨numbers, sides⟩ hz => ?_
      · have m := List.getElem_mem hk
        have c := (c2 _ (List.mem_map_of_mem m)).2.2.1
        refine (run_stays G A now hd hs hf lead (c.trans h64) (c.trans ha) (r3 _ m).1 (by omega) (fun w g => ?_) hz).mono
          fun z hz => hz.mono (fun i g => ?_) (by omega)
        · obtain ⟨e1, e2, e3, e4, -, e5⟩ := (r3 _ m).2 w g
          refine ⟨e1, e2, e3, e4, ?_⟩
          split <;> rename_i lt
          · rw [if_pos lt] at e5; exact ⟨_, e5⟩
          · rw [if_neg lt] at e5; exact ⟨_, e5⟩
        · simp only [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at g
          rcases g with g | ⟨z, g | rfl, g'⟩
          · exact .inl (.inl g)
          · exact .inl (.inr ⟨z, g, g'⟩)
          · exact .inr g'
      refine (Stays.shown S joined).bind fun y' _ => (Stays.may (post := (· = [])) ⟨_, ?_, rfl⟩).bind ?_
      · simp [Pieces.opened, r1, less, given_eq, hq, Under]
      rintro _ rfl
      rw [if_pos rfl]
      exact Stays.pure (hz.mono (by simp [lead]) (by omega))
    · rw [if_neg lead] at hR
      obtain ⟨r1, r2, r3⟩ := hR
      have z0 : b.d.code.leadersOf = 0 := by rw [G.stands.dealing.2.1]; exact Nat.eq_zero_of_not_pos lead
      have late : b.layout.lateRound = b.layout.rounds[1]! + 2 := by simp [Layout.lateRound, lead]
      rw [Option.elim_some, r1]
      refine (Stays.pure (post := (· = y)) rfl).bind ?_
      rintro ⟨numbers, sides⟩ rfl
      refine (shown_stays S joined).bind ?_
      rintro _ ⟨bits, residues, rfl, st⟩
      obtain ⟨v, ev, v1, v2⟩ := ((G.below.pieces E ⟨0, 0, 0, 0, 0, 0, 0⟩ G.laws.builds G.laws.serves).2.2.2 bits residues _ _ st).1 _ _ _ r2 (by omega)
      have el : less v b.p.codeOf.roundingConstant = some _ := given_eq.2 ⟨⟨v2, hq⟩, rfl⟩
      refine (Stays.may (post := Residues q (low.count * 1536)) ⟨_, Option.bind_eq_some_iff.2 ⟨v, ev, el⟩,
        by simpa using v1, fun a g => ?_⟩).bind fun shift g => ?_
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 g
        exact Nat.mod_lt _ (by decide)
      rw [if_neg (by rintro rfl; have := g.1; simp at this; omega)]
      refine (Stays.need hc.2.2.1).bind fun _ _ t ht => ?_
      obtain ⟨all, t', e, ht', a1, a2⟩ := (G.below.deal E S _ x G.stands.dealing.1 joined).2.2 r.lines _
        (shift.take r.lines.count ++ .replicate (r.lines.count - shift.length) 0) numbers hc hlong G.stands.dealing.2.2.2.1 ⟨now, by omega⟩
        (by simp [g.1]; omega) (fun a m => (List.mem_append.1 m).elim (fun m => g.2 a (List.mem_of_mem_take m))
          fun m => by rw [List.eq_of_mem_replicate m]; decide) h.1.1 (fun y m => ⟨(r3 y (z0 ▸ m)).1, (r3 y (z0 ▸ m)).2.2⟩) t ht
      refine ⟨(all, sides), t', run_bind.2 ⟨all, t', G.me ▸ e, rfl⟩, ht', ⟨a1.trans h.1.1, fun i hi g k => ?_⟩, h.2.1.trans (by omega), h.2.2⟩
      have a2 := a2 i (h.1.1 ▸ hi)
      split at a2
      · exact a2
      · next no =>
        rw [a2]
        rcases g with g | ⟨_, e', g⟩
        · exact h.1.2 i hi g k
        · cases e'
          rw [if_neg lead] at g
          obtain ⟨z, m, rfl⟩ := g
          exact (no ⟨z0 ▸ List.mem_map_of_mem m, (r3 z m).2.1, k⟩).elim
theorem _root_.Refine.Yedoma.Proof.Batch.late_stays : Stays E x (b.late A) fun _ => True := by
  have S := G.laws.serves
  have slots : b.layout.slots.length ≤ 13 := by
    have := congrArg List.length G.stands.slots.1
    have p := G.stands.formed.1.1
    have := List.length_filter_le (fun s => decide ((lotsIn b.layout.profile b.layout.order s).1 ≠ [])) (List.range b.layout.profile.slots)
    have := p.packs
    have := p.sizes
    simp only [List.length_map, List.length_range] at *
    omega
  refine (Stays.foldlM (fun k => Late E x b.d (fun i => ∃ l ∈ b.layout.slots.take k, ∃ r ∈ l.2.rounding,
      if 0 < b.p.leaders then ∃ z ∈ r.runs, i ∈ z.2.2 else ∃ z ∈ r.lines.words[0]!, z.1 = i) (256 * k))
    ⟨⟨by simp [Deal.Dealing.blank], by simp⟩, le_rfl, by simp⟩ fun k hk z hz => ?_).bind fun ⟨numbers, sides⟩ hz => ?_
  · refine (slot_stays G A now hd hs hf (List.getElem_mem hk) (by simp only [lanes]; omega) hz).mono fun z hz => hz.mono (fun i g => ?_) (by omega)
    simp only [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at g
    obtain ⟨l, g | rfl, g'⟩ := g
    · exact .inl ⟨l, g, g'⟩
    · exact .inr g'
  refine (Stays.forM fun ⟨e, points⟩ m => ?side).bind fun _ _ => Stays.of ?enter
  case side =>
    obtain ⟨g1, g2⟩ := hz.2.2 _ (List.mem_reverse.1 m)
    refine (Stays.entry g1).bind ?_
    rintro _ rfl
    rw [getElem!_pos b.d.entries _ g1] at g2
    cases hside : b.d.entries[e].side with
    | none => exact Stays.pure trivial
    | some w => exact g2 w hside
  case enter =>
    rw [G.me]
    exact (G.below.deal E S _ x G.stands.dealing.1 (by simp [now])).2.1 true _ numbers G.stands.dealing.2.2.2.1 ⟨now, by omega⟩
      fun i hi g _ k => ⟨hz.1.1 ▸ hi, hz.1.2 i hi (by rw [List.take_length]; exact G.stands.dealing.2.2.2.2 i hi g) k⟩

end Refine.Yedoma.Proof.Batch.Round
