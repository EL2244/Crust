import Refine.Yedoma.Proof.Batch.Base
import Refine.Yedoma.Proof.Layout.Facts
/-! # The steps on nonces return -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open profile (Kind)

omit X in
theorem mapM_exists {α β : Type} {g : α → Option β} {P : β → Prop} {l : List α} (h : ∀ a ∈ l, ∃ y ∈ g a, P y) :
    ∃ m ∈ l.mapM g, m.length = l.length ∧ ∀ y ∈ m, P y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, nofun⟩
  | cons a l ih =>
    obtain ⟨y, hy, py⟩ := h a (by simp)
    obtain ⟨m, hm, len, pm⟩ := ih fun a ha => h a (by simp [ha])
    refine ⟨y :: m, ?_, by simp [len], by simpa using ⟨py, pm⟩⟩
    simp only [Option.mem_def] at hy hm ⊢
    simp [List.mapM_cons, hy, hm]
omit X in
theorem gathered_exists {source lines shifts : List ℕ} {c n} (hs : Residues q n source) (hl : shifts.length = lines.length)
    (hu : Under q shifts) (hc : c ≤ 1) (h : ∀ k ∈ lines, k = noLane ∨ k < n) : ∃ l ∈ gathered source lines shifts c, Residues q lines.length l := by
  obtain ⟨m, hm, -⟩ := mapM_exists (P := fun _ => True) (l := lines.zip shifts)
    (g := fun x => if x.1 = noLane then some 0 else source[x.1]?.map fun v => (v + x.2 * c) % q) fun x hx => by
      split
      · exact ⟨_, rfl, trivial⟩
      · next d =>
        have := (h _ (List.of_mem_zip hx).1).resolve_left d
        exact ⟨_, by simp [List.getElem?_eq_getElem (hs.1 ▸ this)]; rfl, trivial⟩
  have : gathered source lines shifts c = some m := by
    unfold gathered
    rw [show given (shifts.length = lines.length ∧ Under q source ∧ Under q shifts ∧ c ≤ 1) () = some () from
      given_eq.2 ⟨⟨hl, hs.2, hu, hc⟩, rfl⟩]
    exact hm
  exact ⟨m, this, gathered_facts this⟩
omit X in
/-- Each new part lies in a lot of some slot. -/
theorem lot_of {p : Profile} {o : Order} (hp : 0 < p.slots) {k : Kind} (hk : k ≠ .Low) {i} (hi : i < (o.news k).length) :
    ∃ s < p.slots, ∃ x ∈ (lotsIn p o s).1, x.kind = k ∧ x.first ≤ i ∧ i < x.first + x.count := by
  generalize hn : (o.news k).length = n at hi
  have up : n ≤ upTo n p.slots * p.slots := by
    have := Nat.lt_div_mul_add (a := n + p.slots - 1) hp
    unfold upTo; omega
  generalize he : upTo n p.slots = e at up
  have pos : 0 < e := Nat.pos_of_ne_zero fun z => by simp [z] at up; omega
  have h1 := Nat.mul_div_le i e
  have h2 := Nat.lt_mul_div_succ i pos
  have sh : (share p n (i / e)).1 ≤ i ∧ i < (share p n (i / e)).1 + (share p n (i / e)).2 := by
    simp only [share, he]; rw [Nat.mul_succ] at h2; omega
  have : 0 < (share p n (i / e)).2 := by omega
  refine ⟨i / e, (Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm]; omega), ?_⟩
  cases k with
  | Low => exact (hk rfl).elim
  | Kept =>
    obtain rfl : o.kept.length = n := by simpa [Order.news] using hn
    refine ⟨⟨.Kept, _, _, none, [], 0, none⟩, ?_, rfl, sh⟩
    simp only [lotsIn, List.foldl, this, if_true]
    split_ifs <;> simp
  | Fresh =>
    obtain rfl : o.fresh.length = n := by simpa [Order.news] using hn
    simp only [lotsIn, List.foldl, this, if_true]
    split_ifs <;> exact ⟨⟨.Fresh, _, _, none, [], _, none⟩, by simp; rfl, rfl, sh⟩

omit X in
theorem slots_pos {p : Profile} (h : p.Valid) : 0 < p.slots := by have := h.packs; omega

/-- New part i of kind k has its residues. -/
def PartStands (p : Profile) (held : List (List Held)) (k : Kind) (i : ℕ) : Prop := ∀ h ∈ (held[side k]!)[i]?, h.Fits p k
/-- held' has the shape, and the residues of all that held has, and of those in P. -/
def Better (b : Mind) (held : List (List Held)) (P : Kind → ℕ → Prop) (held' : List (List Held)) : Prop :=
  Shaped { b with held := held' } ∧ ∀ k ≠ Kind.Low, ∀ i, PartStands b.p held k i ∨ P k i → PartStands b.p held' k i
omit X in
theorem Better.trans {b held held' held''} {P Q R : Kind → ℕ → Prop} (h : Better b held P held') (h' : Better b held' Q held'')
    (hR : ∀ k ≠ Kind.Low, ∀ i, R k i → P k i ∨ Q k i) : Better b held R held'' :=
  ⟨h'.1, fun k hk i d => h'.2 k hk i (d.elim (fun d => .inl (h.2 k hk i (.inl d))) fun r =>
    (hR k hk i r).elim (fun p => .inl (h.2 k hk i (.inr p))) .inr)⟩
omit X in
theorem Better.refl {b held} {P : Kind → ℕ → Prop} (h : Shaped { b with held }) (hP : ∀ k ≠ Kind.Low, ∀ i, ¬ P k i) : Better b held P held :=
  ⟨h, fun k hk i d => d.resolve_right (hP k hk i)⟩
omit X in
theorem better_set {b held k i y} (h : Shaped { b with held }) (hk : k ≠ Kind.Low) (hy : Held.Fits b.p k y) :
    Better b held (fun k' i' => k' = k ∧ i' = i) (held.modify (side k) (·.set i y)) := by
  obtain ⟨⟨h3, h0, h1⟩, h2⟩ := h
  obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.1 h3
  cases k with
  | Low => exact (hk rfl).elim
  | Kept =>
    refine ⟨⟨⟨rfl, by simpa [side] using h0, h1⟩, h2⟩, fun k' hk' j d z hz => ?_⟩
    cases k' with
    | Low => exact (hk' rfl).elim
    | Fresh => exact d.resolve_right (by simp) z hz
    | Kept =>
      simp only [side, List.modify_zero_cons, List.getElem!_cons_zero, Option.mem_def, List.getElem?_set] at hz
      split_ifs at hz with e
      · cases hz; exact hy
      · exact d.resolve_right (fun c => e c.2.symm) z hz
  | Fresh =>
    refine ⟨⟨⟨rfl, h0, by simpa [side] using h1⟩, h2⟩, fun k' hk' j d z hz => ?_⟩
    cases k' with
    | Low => exact (hk' rfl).elim
    | Kept => exact d.resolve_right (by simp) z hz
    | Fresh =>
      simp only [side, List.modify_succ_cons, List.modify_zero_cons, List.getElem!_cons_succ, List.getElem!_cons_zero, Option.mem_def,
        List.getElem?_set] at hz
      split_ifs at hz with e
      · cases hz; exact hy
      · exact d.resolve_right (fun c => e c.2.symm) z hz

theorem replies_stay {E : Sight} {x : Seen} (S : Serves E) (h : x.stage ≠ .joined) :
    Stays E x shown fun y => ∃ r, y = replies r ∧ y.Stand x.net x.done := fun r hr =>
  ⟨_, r, rfl, hr, r, rfl, (S.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.2 h⟩

variable {E : Sight} {x : Seen} {b : Mind} {U : U32} {carried : List New} (G : Ground E x b U carried)
include G

/-- What the lines of nonces give on n lanes. -/
def Sourced (f n : ℕ) (s : List ℕ × List (List ℕ) × List ℕ) : Prop :=
  Residues q n s.1 ∧ (f ≠ 0 → s.2.1.length = f + 1 ∧ (∀ w ∈ s.2.1, Residues q n w) ∧ Residues q n s.2.2)

theorem lined_stays (now : x.stage = .ready) {L} (c : Deal.Covers b.d L) (hl : L.long) : Stays E x (b.lined L) (Sourced b.p.leaders L.count) := by
  have D := (G.below.deal E G.laws.serves b.d x G.stands.dealing.1 (by simp [now])).1 L
  have hm : Deal.modulusOf L.long = q := by simp [Deal.modulusOf, hl]
  rw [hm] at D
  refine (Stays.look fun r hr => (D r hr c).2).bind fun mixed hx => ?_
  split
  · next z => exact Stays.pure ⟨hx, fun d => (d z).elim⟩
  · next z =>
    have words : b.d.code.words = b.p.leaders + 1 := by
      have : b.d.code = b.p.codeOf := G.stands.dealing.2.1
      rw [this]
      unfold Profile.leaders at z ⊢
      cases hc : b.p.codeOf <;> simp_all [Code.words, Code.leadersOf]
    refine (Stays.foldlM (fun k y => y.1.length = k ∧ (∀ w ∈ y.1, Residues q L.count w) ∧ Residues q L.count y.2)
      ⟨rfl, by simp, by simp [hx.1], fun a ha => by rw [List.eq_of_mem_replicate ha]; exact q_pos⟩ ?_).bind fun y hy =>
        Stays.pure ⟨hx, fun _ => by simpa using hy⟩
    rintro w hw y ⟨h1, h2, h3⟩
    rw [List.getElem_range]
    have hw : w < b.d.code.words := by simpa [words] using hw
    refine (Stays.look fun r hr => (D r hr c).1 w hw true).bind fun a ha => ?_
    have e : plus y.2 1 a = some _ := given_eq.2 ⟨⟨by rw [h3.1, ha.1], h3.2, ha.2, by decide⟩, rfl⟩
    refine (Stays.may (post := Residues q L.count) ⟨_, e, h3.1 ▸ plus_facts e⟩).bind fun own ho => ?_
    refine (Stays.look fun r hr => (D r hr c).1 w hw false).bind fun a' ha' => Stays.pure ⟨by simp [h1], ?_, ho⟩
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact h2 v hv
    · rw [List.mem_singleton.1 hv]; exact ha'

theorem newPart_stays (now : x.stage = .ready) (hd : x.done = b.layout.rounds[0]!) {l : Slot} {y : Lot} {a s lines}
    (top : l.top.length = 3 ∧ ∀ u ∈ l.top, x.net.Replied l.nonces.count b.layout.rounds[0]! u) (ha : y.first + a < (b.o.news y.kind).length)
    (hs : Sourced b.p.leaders l.nonces.count s) (hl : lines.length = y.size) (hw : Within l.nonces lines) :
    Stays E x (b.newPart l y a s lines) (·.Fits b.p y.kind) := by
  have F := G.stands.formed
  refine (Stays.reads fun r hr => (G.laws.serves.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.1).bind ?_
  rintro _ rfl
  refine (replies_stay G.laws.serves (by simp [now])).bind ?_
  rintro _ ⟨r, rfl, hY⟩
  refine (Stays.entry ha).bind ?_
  rintro _ rfl
  have := F.1.1.sizes
  refine (Stays.need ⟨by rw [F.2.2.2.2.1, F.2.2.2.1]; omega, top.1.le⟩).bind fun _ _ => ?_
  refine (Stays.may (mapM_exists (P := (· < q)) fun n hn => ?_)).bind fun shifts ⟨h1, h2⟩ => Stays.may ?_
  · split
    · exact ⟨_, rfl, q_pos⟩
    · next d =>
      obtain ⟨k, hk, -⟩ := ((G.below.pieces E ⟨0, 0, 0, 0, 0, 0, 0⟩ G.laws.builds G.laws.serves).2.2.2 _ _ _ _ hY).2 l.top n (by omega) fun u hu => by
        obtain ⟨z, hz, h1, h2, h3, h4, h5⟩ := top.2 u hu
        exact ⟨z, hz, h1, h4, hd ▸ h5, h2 ▸ (hw n hn).resolve_left d, h2 ▸ h3⟩
      exact ⟨_, by rw [show Pieces.number (replies r) l.top n = some k from hk]; rfl, Nat.mod_lt _ q_pos⟩
  · obtain ⟨y1, e1, f1⟩ := gathered_exists (c := 1) hs.1 h1 h2 le_rfl hw
    obtain ⟨y2, e2, f2, g2⟩ := mapM_exists (P := Residues q lines.length) (l := List.range b.p.leaders)
      (g := fun w => do gathered (← s.2.1[w]?) lines shifts 0) fun w hw' => by
        have hw' := List.mem_range.1 hw'
        obtain ⟨k1, k2, -⟩ := hs.2 (by omega)
        rw [List.getElem?_eq_getElem (by omega)]
        exact gathered_exists (k2 _ (List.getElem_mem _)) h1 h2 (by decide) hw
    rw [hl] at f1 g2
    simp only [Option.mem_def] at e1 e2 ⊢
    simp only [e1, e2]
    split
    · next z => exact ⟨_, rfl, f1, by simpa using f2, g2, by simp [z, Residues]⟩
    · next z =>
      obtain ⟨y3, e3, f3⟩ := gathered_exists (c := if (panel x.net.parties.preparers (b.o.news y.kind)[y.first + a].turn
        b.p.leaders).val.testBit b.me then 0 else 1) (hs.2 z).2.2 h1 h2 (by split <;> decide) hw
      rw [Option.mem_def.1 e3]
      exact ⟨_, rfl, f1, by simpa using f2, g2, by rw [if_pos (by omega)]; rw [hl] at f3; exact f3⟩

open Classical in
theorem lot_stays (now : x.stage = .ready) (hd : x.done = b.layout.rounds[0]!) {l : Slot} {y : Lot} {src held1} {lines : List ℕ}
    (top : l.top.length = 3 ∧ ∀ u ∈ l.top, x.net.Replied l.nonces.count b.layout.rounds[0]! u) (cl : l.nonces.count < lanes)
    (hsrc : Sourced b.p.leaders l.nonces.count src) (h1 : Shaped { b with held := held1 })
    (row : (lines.length = if y.kind = .Low then 0 else y.count * y.size) ∧ Within l.nonces lines)
    (fills : if y.kind = .Low then y.places = none else ∃ u ∈ y.places, x.net.Asked .Residue (y.count * y.size) b.layout.rounds[0]! u)
    (room : y.first + y.count ≤ [b.o.kept.length, b.o.fresh.length, b.o.attempts.length][side y.kind]!) :
    Stays E x (y.places.elim (pure held1) fun picks => do
        let held ← (List.range y.count).foldlM (init := held1) fun held a => do
          need ((a + 1) * y.size ≤ lines.length ∧ y.first + a < held[side y.kind]!.length)
          let part ← b.newPart l y a src ((lines.drop (a * y.size)).take y.size)
          pure (held.modify (side y.kind) (·.set (y.first + a) part))
        need (lines.length ≤ y.count * y.size)
        givePicks picks (← may (spread lines fun i => (shape y.kind).lane y.count (i % y.size) (i / y.size)))
        pure held) (Better b held1 fun k i => y.kind = k ∧ y.first ≤ i ∧ i < y.first + y.count) := by
  split at fills
  · next lo => rw [fills]; exact Stays.pure (Better.refl h1 fun k hk i h => hk (h.1 ▸ lo))
  · next lo =>
    obtain ⟨u, hu, asked⟩ := fills
    rw [if_neg lo] at row
    rw [Option.mem_def.1 hu, Option.elim]
    have news : y.first + y.count ≤ (b.o.news y.kind).length := by
      revert room lo; cases y.kind <;> simp [side, Order.news]
    refine (Stays.foldlM (fun a => Better b held1 fun k i => y.kind = k ∧ y.first ≤ i ∧ i < y.first + a)
      (Better.refl h1 fun _ _ _ h => by omega) ?_).bind fun held2 h2 => ?_
    · intro a ha held2 h2
      have ha : a < y.count := by simpa using ha
      have fit : (a + 1) * y.size ≤ lines.length := row.1 ▸ Nat.mul_le_mul_right _ ha
      rw [List.getElem_range]
      have there : y.first + a < held2[side y.kind]!.length := by
        obtain ⟨-, k0, k1⟩ : held2.length = 3 ∧ held2[0]!.length = b.o.kept.length ∧ held2[1]!.length = b.o.fresh.length := h2.1.1
        revert news lo; cases y.kind <;> simp only [side, Order.news, k0, k1] <;> simp <;> omega
      refine (Stays.need ⟨fit, there⟩).bind fun _ _ => (newPart_stays G now hd top (by omega) hsrc
        (by rw [Nat.succ_mul] at fit; simp; omega) fun k hk => row.2 k (List.mem_of_mem_drop (List.mem_of_mem_take hk))).bind
        fun part hpart => Stays.pure (h2.trans (better_set h2.1 lo hpart) fun k _ i h => ?_)
      by_cases e : i = y.first + a
      · exact .inr ⟨h.1.symm, e⟩
      · exact .inl ⟨h.1, h.2.1, by omega⟩
    · have pos : 0 < y.size := by unfold Lot.size; cases y.kind <;> decide
      have e : spread lines (fun i => (shape y.kind).lane y.count (i % y.size) (i / y.size)) = some _ := given_eq.2 ⟨fun i hi => by
        rw [row.1] at hi ⊢
        rw [Nat.mul_comm y.count]
        exact lane_lt_places _ ((Nat.div_lt_iff_lt_mul pos).2 hi) (Nat.mod_lt _ pos), rfl⟩
      have sf := spread_facts e fun k hk => (row.2 k hk).elim (· ▸ by decide) fun h => by simp only [lanes] at cl; omega
      refine (Stays.need row.1.le).bind fun _ _ => (Stays.may (post := Residues (2 ^ 32) lines.length) ⟨_, e, sf⟩).bind fun list hl => ?_
      refine (Stays.of ((G.laws.serves.shows x u _ asked.1 rfl asked.2 ⟨now, hd.le⟩).2 list rfl (hl.1.trans row.1)
        ⟨by rw [hl.1, row.1]; exact asked.2, hl.2⟩)).bind fun _ _ => Stays.pure (by simpa using h2)

theorem nonces_stays (now : x.stage = .ready) (hd : x.done = b.layout.rounds[0]!) (hs : Shaped b) :
    Stays E x b.nonces fun held => Shaped { b with held } ∧ Full { b with held } := by
  obtain ⟨order, counts, holds, -⟩ := G.stands.slots
  have F := G.stands.formed.1
  refine (Stays.foldlM (fun n => Better b b.held fun k i => ∃ l ∈ b.layout.slots.take n, ∃ y ∈ l.2.lots, y.kind = k ∧ y.first ≤ i ∧
    i < y.first + y.count) (Better.refl hs (by simp)) ?_).mono fun held h => ⟨h.1, ?_⟩
  · intro n hn held0 h0
    have mem := List.getElem_mem hn
    have H := holds _ mem
    have take (k) (_ : k ≠ Kind.Low) (i) : (∃ l ∈ b.layout.slots.take (n + 1), ∃ y ∈ l.2.lots, y.kind = k ∧ y.first ≤ i ∧ i < y.first + y.count) →
        (∃ l ∈ b.layout.slots.take n, ∃ y ∈ l.2.lots, y.kind = k ∧ y.first ≤ i ∧ i < y.first + y.count) ∨
          ∃ y ∈ b.layout.slots[n].2.lots, y.kind = k ∧ y.first ≤ i ∧ i < y.first + y.count := by
      rw [List.take_succ_eq_append_getElem hn]
      rintro ⟨l, hl, h⟩
      exact (List.mem_append.1 hl).imp (⟨l, ·, h⟩) fun e => by rw [← List.mem_singleton.1 e]; exact h
    generalize b.layout.slots[n] = sl at mem H take
    obtain ⟨s, l⟩ := sl
    refine Stays.mono ?_ fun _ h => h0.trans h take
    dsimp only
    split
    · next z => exact Stays.pure (Better.refl h0.1 fun k hk i ⟨y, hy, e, _⟩ => by have := H.nonces.1.2 ⟨y, hy, e ▸ hk⟩; dsimp only at this; omega)
    · next z =>
      refine (replies_stay G.laws.serves (by simp [now])).bind ?_
      rintro _ ⟨r, rfl, hY⟩
      refine (Stays.may (((G.below.replies _ _ _ _ _ _ G.stands hY).1 _ mem).1 hd.ge)).bind fun places hp => ?_
      refine (lined_stays G now H.lines.1 H.lines.2.2.2.1).bind fun src hsrc => ?_
      have len := hp.length_eq
      refine (Stays.foldlM (fun g => Better b held0 fun k i => ∃ y ∈ l.lots.take g, y.kind = k ∧ y.first ≤ i ∧ i < y.first + y.count)
        (Better.refl h0.1 (by simp)) ?_).mono fun _ h => by simpa [← len] using h
      intro g hg held1 h1
      have hg1 : g < places.length := by simpa using hg
      have hg2 : g < l.lots.length := by dsimp only at len; omega
      simp only [List.getElem_zipIdx, Nat.zero_add]
      refine (Stays.entry hg2).bind ?_
      rintro _ rfl
      have row := List.forall₂_iff_get.1 hp |>.2 g hg2 hg1
      simp only [List.get_eq_getElem] at row
      have ymem := List.getElem_mem hg2
      have fills := (H.lots.2 _ ymem).1
      have room := (F.2.2 _ mem).2 _ ymem
      refine Stays.mono (p := Better b held1 fun k i => l.lots[g].kind = k ∧ l.lots[g].first ≤ i ∧ i < l.lots[g].first + l.lots[g].count) ?_
        fun _ h => h1.trans h fun k _ i ⟨y, hy, h⟩ => by
          rw [List.take_succ_eq_append_getElem hg2] at hy
          exact (List.mem_append.1 hy).imp (⟨y, ·, h⟩) fun e => by rw [← List.mem_singleton.1 e]; exact h
      exact lot_stays G now hd ⟨(H.nonces.2.1 (by dsimp only; omega)).2, H.nonces.2.2⟩ H.lines.1.2.2.1 hsrc h1.1 row fills room
  · have all (k : Kind) (hk : k ≠ .Low) (len : held[side k]!.length = (b.o.news k).length) : ∀ z ∈ held[side k]!, z.Fits b.p k := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      obtain ⟨s, hs', y, hy, h'⟩ := lot_of (o := b.o) (p := b.p) (slots_pos F.1) hk (len ▸ hi)
      have : s ∈ b.layout.slots.map (·.1) := by
        rw [order]; simpa using ⟨hs', List.ne_nil_of_mem hy⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 this
      rw [← (holds l hl).lots.1] at hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact h.2 k hk i (.inr ⟨l, by simpa using hl, y', hy', h'⟩) _ (List.getElem?_eq_getElem hi)
    exact ⟨all .Kept nofun (by simpa [side, Order.news] using h.1.1.2.1), all .Fresh nofun (by simpa [side, Order.news] using h.1.1.2.2)⟩

/-- With no round for the tops of nonces there is no new part. -/
theorem full_of_zero (hz : b.layout.rounds[0]! = 0) (hs : Shaped b) : Full b := by
  obtain ⟨order, counts, holds, -⟩ := G.stands.slots
  have all (k : Kind) (hk : k ≠ .Low) (len : b.held[side k]!.length = (b.o.news k).length) : ∀ z ∈ b.held[side k]!, z.Fits b.p k := by
    intro z hz'
    obtain ⟨s, hs', y, hy, h', -⟩ := lot_of (o := b.o) (p := b.p) (slots_pos G.stands.formed.1.1) hk
      (len ▸ List.length_pos_of_mem hz')
    have : s ∈ b.layout.slots.map (·.1) := by
      rw [order]; simpa using ⟨hs', List.ne_nil_of_mem hy⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 this
    rw [← (holds l hl).lots.1] at hy
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    have := ((holds l hl).nonces.2.1 ((holds l hl).nonces.1.2 ⟨y', hy', h' ▸ hk⟩)).1
    omega
  exact ⟨all .Kept nofun (by simpa [side, Order.news] using hs.1.2.1), all .Fresh nofun (by simpa [side, Order.news] using hs.1.2.2)⟩

end Refine.Yedoma.Proof.Batch
