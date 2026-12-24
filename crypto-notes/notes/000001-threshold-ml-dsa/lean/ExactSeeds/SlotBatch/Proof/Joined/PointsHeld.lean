import ExactSeeds.SlotBatch.Proof.Joined.Points
import ExactSeeds.SlotBatch.Proof.Joined.RunMessage
/-! # The sharings that a party holds, in the numbers of the ideal game -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns SlotRuns.Engine

section Needs
variable {Γ : Profile} {G : Engine Γ} {φ : ℕ → ℕ} {t : Vec 6 Fq} {u u' : G.Sight} {m : G.Mem noRule}
theorem touches_same {s s' : G.Seen} (n : s'.name = s.name) (k : s'.kept = s.kept) (f : s'.fresh = s.fresh) (l : s'.lay = s.lay)
    (g : s'.gate = s.gate) (g' : s'.gateAt = s.gateAt) (c x w) :
    (s.Touches c x w → s'.Touches c x w) ∧ s'.slot c x c w = s.slot c x c w := by
  cases s; cases s'
  cases n; cases k; cases f; cases l; cases g; cases g'
  rcases c with _ | _ | _ <;> cases x <;> cases w <;> exact ⟨id, rfl⟩
/-- What a first view needs reads the requests of batches only. -/
theorem needs_first {ρ ρ' : Rule} {m : G.Mem ρ} {m' : G.Mem ρ'} (e : m'.reqs = m.reqs) {r l d d' c w n}
    (h : (m.first r l d).Needs c w n) : (m'.first r l d').Needs c w n := by
  obtain ⟨a, la, g, lg, x, r₁, r₂⟩ := h
  have k := touches_same (s := { (m.first r l d).seen a with gate := r.gates.getD g default, gateAt := l.gates.getD g fun _ => G.base })
    (s' := { (m'.first r l d').seen a with gate := r.gates.getD g default, gateAt := l.gates.getD g fun _ => G.base })
    rfl (by simp only [Mem.first, e]) (by simp only [Mem.first, e]) rfl rfl rfl c x w
  exact ⟨a, la, g, lg, x, k.1 r₁, k.2.trans r₂⟩
theorem touches_renamed (s : G.Seen) : ∀ c (x : Place Γ.σ c) w',
    (renamed φ s (onName φ s.gate)).Touches c x w' ↔ ∃ w, onWire φ c w = w' ∧ s.Touches c x w := by
  have fetch (x : Seat Γ.σ) (w') : (renamed φ s (onName φ s.gate)).Fetches x w' ↔ ∃ w, onWire φ .short w = w' ∧ s.Fetches x w := by
    simp only [Seen.Fetches, Renaming.owner]
    constructor
    · rintro (⟨i, l, rfl⟩ | r)
      · exact ⟨_, rfl, .inl ⟨i, l, rfl⟩⟩
      · refine ⟨w', ?_, .inr r⟩
        split_ifs at r <;> obtain ⟨k, rfl⟩ := r <;> rfl
    · rintro ⟨w, rfl, ⟨i, l, rfl⟩ | r⟩
      · exact .inl ⟨i, l, rfl⟩
      · refine .inr ?_
        split_ifs at r ⊢ <;> obtain ⟨k, rfl⟩ := r <;> exact ⟨k, rfl⟩
  intro c x w'
  rcases c with _ | _ | _ <;> cases x <;> simp only [Seen.Touches, Renaming.owner, Renaming.nonceWire, fetch]
  case two.top k i => exact ⟨fun e => ⟨.top s.name k i, e.symm, rfl⟩, fun ⟨_, e, r⟩ => e ▸ r ▸ rfl⟩
  case two.mark x =>
    constructor
    · rintro (rfl | ⟨n, l, rfl⟩ | ⟨n, l, rfl⟩)
      exacts [⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inr (.inl ⟨n, l, rfl⟩)⟩, ⟨_, rfl, .inr (.inr ⟨n, l, rfl⟩)⟩]
    · rintro ⟨_, rfl, rfl | ⟨n, l, rfl⟩ | ⟨n, l, rfl⟩⟩
      exacts [.inl rfl, .inr (.inl ⟨n, l, rfl⟩), .inr (.inr ⟨n, l, rfl⟩)]
  case short.shift x =>
    constructor
    · rintro (rfl | ⟨n, l, rfl⟩ | ⟨w, e, r⟩)
      exacts [⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inr (.inl ⟨n, l, rfl⟩)⟩, ⟨w, e, .inr (.inr r)⟩]
    · rintro ⟨w, rfl, rfl | ⟨n, l, rfl⟩ | r⟩
      exacts [.inl rfl, .inr (.inl ⟨n, l, rfl⟩), .inr (.inr ⟨w, rfl, r⟩)]
  case long.low k =>
    constructor
    · rintro (r | rfl | ⟨k', l, rfl⟩)
      · split_ifs at r with d
        · exact ⟨.scaled s.name k, r.symm, .inl (by rw [if_pos d])⟩
        · obtain ⟨i, rfl⟩ := r; exact ⟨_, rfl, .inl (by rw [if_neg d]; exact ⟨i, rfl⟩)⟩
      exacts [⟨.gate s.gate k, rfl, .inr (.inl rfl)⟩, ⟨.key₂ k', rfl, .inr (.inr ⟨k', l, rfl⟩)⟩]
    · rintro ⟨w, rfl, r | rfl | ⟨k', l, rfl⟩⟩
      · refine .inl ?_
        split_ifs at r ⊢
        · exact r ▸ rfl
        · obtain ⟨i, rfl⟩ := r; exact ⟨i, rfl⟩
      exacts [.inr (.inl rfl), .inr (.inr ⟨k', l, rfl⟩)]
  case long.band k => exact ⟨fun e => ⟨.gate s.gate k, e.symm, rfl⟩, fun ⟨_, e, r⟩ => e ▸ r ▸ rfl⟩
  case long.release i =>
    constructor
    · rintro (rfl | ⟨i', l, rfl⟩)
      exacts [⟨_, rfl, .inl rfl⟩, ⟨.key₁ i', rfl, .inr ⟨i', l, rfl⟩⟩]
    · rintro ⟨w, rfl, rfl | ⟨i', l, rfl⟩⟩
      exacts [.inl rfl, .inr ⟨i', l, rfl⟩]
/-- Views that stand side by side need the same sharings. -/
theorem Sights.needs (h : Sights φ t m u u') (c w' n) : u'.Needs c w' n ↔ ∃ w, onWire φ c w = w' ∧ u.Needs c w n := by
  have seen {a g : ℕ} (la : a < u.req.attempts.length) (lg : g < u.req.gates.length) :
      ({ u'.seen a with gate := u'.req.gates.getD g default, gateAt := u'.plan.gates.getD g fun _ => G.base } : G.Seen) =
        Proof.renamed φ { u.seen a with gate := u.req.gates.getD g default, gateAt := u.plan.gates.getD g fun _ => G.base }
          (onName φ (u.req.gates.getD g default)) := by
    rw [h.renamed la, h.plan, h.req]
    simp only [Proof.renamed, onRun, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lg, Option.map_some,
      Option.getD_some]
  have len : u'.req.gates.length = u.req.gates.length := by simp [h.req, onRun]
  unfold Sight.Needs
  rw [h.like.length, len]
  constructor
  · rintro ⟨a, la, g, lg, x, r₁, r₂⟩
    rw [seen la lg] at r₁ r₂
    obtain ⟨w, rfl, r⟩ := (touches_renamed _ c x w').1 r₁
    exact ⟨w, rfl, a, la, g, lg, x, r, (Renaming.slot ..).symm.trans r₂⟩
  · rintro ⟨w, rfl, a, la, g, lg, x, r₁, r₂⟩
    refine ⟨a, la, g, lg, x, ?_⟩
    dsimp only
    rw [seen la lg]
    exact ⟨(touches_renamed _ c x _).2 ⟨w, rfl, r₁⟩, (Renaming.slot ..).trans r₂⟩
variable {J : Setup Γ G} {p : J.Party}
/-- The wires that a request needs gave output. -/
theorem sure_of_needs {r : RunReq Γ.N} (h₁ : ∀ z ∈ r.attempts, Whole p.books z) (h₂ : ∀ z ∈ r.gates, HasGate p.books z) {l d c w n}
    (h : (p.mem.first r l d).Needs c w n) : Sure p.books c w := by
  obtain ⟨a, la, g, lg, x, r₁, -⟩ := h
  replace la : a < r.attempts.length := la
  replace lg : g < r.gates.length := lg
  have e := List.getElem?_eq_getElem la
  obtain ⟨low, B, hB, q, hq, kept, fresh⟩ := h₁ _ (List.getElem_mem la)
  refine sure_of (fun P => ?_) c x w (fun _ => ?_) r₁
  · cases P <;> simp only [Seen.owner, Mem.first, e, Option.getD_some, Option.bind_some, Party.mem, List.getElem?_map,
      show p.books[_]? = some B from hB, Option.map_some, show B.req.attempts[_]? = some q from hq]
    exacts [low, kept, fresh]
  · show HasGate _ (r.gates.getD g default)
    rw [List.getD_eq_getElem _ _ lg]
    exact h₂ _ (List.getElem_mem lg)
theorem passed_of_sure {books : List J.Book} {c w b} (hs : Sure books c w) (hn : Wire.batch c w = some b) :
    ∃ B o, books[b]? = some B ∧ B.out = some o := by
  have gave {P : Part} {z : Name} (g : Gave books P z) (e : z.1 = b) : ∃ B o, books[b]? = some B ∧ B.out = some o :=
    let ⟨B, hB, o, ho, _⟩ := g; ⟨B, o, e ▸ hB, ho⟩
  cases c <;> cases w <;> simp only [Wire.batch, Option.some.injEq, reduceCtorEq] at hn
  case two.top | long.kept | long.fresh | long.scaled => exact gave hs hn
  case long.gate =>
    obtain ⟨B, hB, ho, -⟩ := hs
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
    exact ⟨B, o, hn ▸ hB, ho⟩
  all_goals exact gave hs.1 hn
end Needs

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {C : Finset G.H} {a : Rho × Mat}
  {t : Vec 6 Fq} {w : (J a.2).Inner (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {i : G.H}
  {p : (J a.2).Party}

/-- The batch of the ideal game that makes the wire gives it out in the slot. -/
def GoesOut (k : Clerk J h a.2) (c : Rg) (v : Wire c) (n : G.Sl) : Prop :=
  match Wire.batch c v with
  | none => (J a.2).keyed c v n
  | some b => ∃ y ∈ k.names[b]?, ∃ z ∈ (J a.2).X.parse y, ∃ o ∈ (J a.2).address c v, z.prog.out (ring c) (o, (J a.2).slot n) ≠ none
theorem key_on {c : Rg} {v : Wire c} (φ : ℕ → ℕ) (e : Wire.batch c v = none) : onWire φ c v = v := by
  cases c <;> cases v <;> simp only [Wire.batch, reduceCtorEq] at e <;> rfl
/-- A party that has passed the batch of a wire holds the sharings that this batch gives out. -/
theorem holds_iff (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) {c : Rg} {v : Wire c}
    (passed : ∀ n, Wire.batch c v = some n → ∃ B o, p.books[n]? = some B ∧ B.out = some o) (m : G.Sl) :
    Setup.Holds p.books c v m ↔ GoesOut k c (onWire (k.number i) c v) m := by
  unfold Setup.Holds GoesOut
  rw [batch_on]
  rcases hn : Wire.batch c v with _ | n
  · rw [key_on _ hn]; rfl
  obtain ⟨B, o, hB, ho⟩ := passed n hn
  obtain ⟨R, T, y, z⟩ := behind tidy b hB
  obtain ⟨R', held, pts, hR, -, -, hh⟩ := (b.record n B hB).2.2.2.2.1 o ho
  obtain rfl : R' = R := Option.some.inj (hR.symm.trans z.record.1)
  have name : k.names[k.number i n]? = some B.x := by
    rw [z.number, ← z.record.2]
    exact List.getElem?_idxOf (desks.names.2.2.2 _ _ hR)
  simp only [Option.map_some, address_on, hB, ho, name, z.parse, Option.mem_def, Option.some.injEq, exists_eq_left', hh, ne_eq,
    Option.map_eq_none_iff]

/-- The test of the reduction is the test of the party. -/
theorem admits_local (b : Beside C t w.desk k x i p) (r : RunReq Γ.N) (l : G.Plan) : Admits (k.local i) r l ↔ Admits p.books r l := by
  have len := b.books.length_eq
  have pair {n : ℕ} (hn : n < p.books.length) := (List.forall₂_iff_get.1 b.books).2 n hn (len ▸ hn)
  have number {n : ℕ} (hn : n < (k.books i).length) : k.number i n = k.names.idxOf (k.books i)[n].x := by
    simp only [Clerk.number, List.getElem?_eq_getElem hn, Option.elim]
  have back {n : ℕ} (hn : n < p.books.length) : (k.books i).findIdx (k.names.idxOf ·.x = k.number i n) = n := by
    refine (List.findIdx_eq (len ▸ hn)).2 ⟨by simp [number (len ▸ hn)], fun j lt => ?_⟩
    have := mt (b.minds.inj j (lt.trans hn) n hn) lt.ne
    rw [number ((lt.trans hn).trans_eq len)] at this
    simpa using this
  have reqs : (k.local i).map (·.req) = p.books.map (·.req) := by
    refine List.ext_getElem (by simp [Clerk.local, len]) fun n h₁ h₂ => ?_
    have hn : n < p.books.length := by simpa using h₂
    have e : (k.books i)[n].req = onBatch (k.number i) p.books[n].req := (pair hn).2.2.2.2
    have c := (b.usable.carried n _ (List.getElem?_eq_getElem hn)).2
    simp only [Clerk.local, List.getElem_map, e, onBatch]
    rw [List.map_map]
    rw [List.map_congr_left (g := id) fun y hy => ?_, List.map_id]
    have l₁ : y.1.1 < p.books.length := (eq_or_ne y.1.1 n).elim (· ▸ hn) fun q => ((c y hy).1 q).1.trans hn
    have l₂ : y.2.1 < p.books.length := (eq_or_ne y.2.1 n).elim (· ▸ hn) fun q => ((c y hy).2 q).1.trans hn
    simp only [comp_apply, onName, back l₁, back l₂, id]
  have holds (c v m) : Setup.Holds (k.local i) c v m ↔ Setup.Holds p.books c v m := by
    unfold Setup.Holds
    rcases Wire.batch c v with _ | n
    · rfl
    by_cases hn : n < p.books.length
    · have e : (k.books i)[n].out.map hollowOut = p.books[n].out.map hollowOut := (pair hn).2.2.2.1
      simp only [Clerk.local, List.getElem?_map, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (len ▸ hn), Option.map_some,
        Option.mem_def, Option.some.injEq, exists_eq_left']
      generalize (k.books i)[n].out = o' at e
      generalize p.books[n].out = o at e
      rcases o with _ | o <;> rcases o' with _ | o'
      · simp
      · cases e
      · cases e
      have same (s y) : o'.held s y = none ↔ o.held s y = none := by
        have := congrFun₂ (congrArg (·.held) (Option.some.inj e)) s y
        simp only [hollowOut] at this
        rw [← Option.map_eq_none_iff, this, Option.map_eq_none_iff]
      simp only [Option.some.injEq, exists_eq_left', ne_eq, same]
    · simp [Clerk.local, List.getElem?_eq_none (not_lt.1 hn), List.getElem?_eq_none (len ▸ not_lt.1 hn)]
  simp only [Admits, reqs, holds]
end ExactSeeds.SlotBatch.Joined.Proof
