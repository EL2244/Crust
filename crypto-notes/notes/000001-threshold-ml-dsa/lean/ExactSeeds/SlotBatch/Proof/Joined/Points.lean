import ExactSeeds.SlotBatch.Proof.Joined.PointsBook
/-! # True points and equal streams -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (wires)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {C : Finset G.H} {a : Rho × Mat}
  {t : Vec 6 Fq} {w : (J a.2).Inner (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {i : G.H}
  {p : (J a.2).Party}

/-- The tag of an item of a batch that the party has passed. -/
theorem tag_of_out {n : ℕ} {B : (J a.2).Book} (hB : p.books[n]? = some B) {o : (J a.2).E.Result} (ho : B.out = some o) (j : ℕ) :
    p.mem.tag (n, j) = ((J a.2).digest o.digest, (j : ZMod (2 ^ 16))) := by
  simp only [Engine.Mem.tag, Party.mem, hB, Option.bind_some, ho, Option.map_some, Option.getD_some]
theorem tag_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) {n : ℕ} {B : (J a.2).Book}
    (hB : p.books[n]? = some B) (ho : B.out ≠ none) (j : ℕ) : x.1.tag (k.number i n, j) = p.mem.tag (n, j) := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
  obtain ⟨R, T, y, z⟩ := behind tidy b hB
  have := ((desks.stage _ _ z.batch.1).2.2.2 _ _ z.record.1 rfl).2.2.2
  rw [tag_of_out hB ho]
  simp only [Engine.Mem.tag, z.number, this, went_of_out tidy b hB ho, Option.map_some, Option.getD_some]
/-- The last digest of a pass leads the party to the name of the batch. -/
theorem label_true (tidy : Tidy w φ) (b : Beside C t w.desk k x i p) {n : ℕ} {B : (J a.2).Book} (hB : p.books[n]? = some B)
    {o : (J a.2).E.Result} (ho : B.out = some o) :
    ((byDigest p.books ((J a.2).digest o.digest)).bind (p.books[·]?)).elim ((J a.2).digest o.digest) ((J a.2).digest ·.rid) =
      (J a.2).digest B.rid := by
  cases e : byDigest p.books ((J a.2).digest o.digest) with
  | none =>
    have := List.findIdx?_eq_none_iff.1 e B (List.mem_of_getElem? hB)
    simp [ho] at this
  | some m =>
    obtain ⟨hm, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    have hB' : p.books[m]? = some p.books[m] := List.getElem?_eq_getElem hm
    obtain ⟨o', ho', e'⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true h1)
    obtain ⟨y, hy, r1⟩ := (tidy.went _).2 _ (went_of_out tidy b hB ho)
    obtain ⟨y', hy', r2⟩ := (tidy.went _).2 _ (went_of_out tidy b hB' ho')
    rw [(J a.2).digest.injective e'] at hy'
    obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
    simp only [Option.bind_some, hB', Option.elim, ← r1, ← r2]
theorem known_of_books (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) (hp : p.books ≠ []) :
    k.known ≠ none := by
  obtain ⟨B, l, e⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨R, _, _, z⟩ := behind tidy b (n := 0) (B := B) (by simp [e])
  exact desks.known.2.1 (tidy.named _ _ z.record.1).2.2.1

theorem pointsTrue : PointsTrue := by
  intro Γ G J h H _ C _ a s hid k' set u v r i
  have known (hp : (u.1.party i).books ≠ []) : u.1.known ≠ none := fun e =>
    known_of_books r.tidy r.desks (r.party i) hp (by rw [r.known, e]; rfl)
  refine ⟨fun c w m hs hm => ?_, fun n B hB ho j => ?_, fun hk => ?_, known⟩
  · cases hn : Wire.batch c w with
    | some n => exact point_true set.batches r.tidy r.desks (r.party i) (fun rid B g y h1 h2 => (r.named rid B g y h1 h2).2) s _ hs hn hm
    | none =>
      have names (l : G.H) := r.key l c w hn
      have kept : (J a.2).keyed c w m := by simpa only [Holds, hn] using hm
      simp only [State.points, Setup.points, hn, keyPoints, if_pos kept]
      cases c <;> cases w <;> simp only [Wire.batch, reduceCtorEq] at hn <;> simp only [wires, onWire, names] <;> rfl
  · refine ⟨tag_true r.tidy r.desks (r.party i) hB ho j, ?_⟩
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
    obtain ⟨kn, hk⟩ := Option.ne_none_iff_exists'.1 (known fun e => by simp [e] at hB)
    obtain ⟨y, hy, hr⟩ := (r.tidy.went _).2 _ (went_of_out r.tidy (r.party i) hB ho)
    have off := r.desks.offers o.digest
    rw [show u.2.2.1.desk.offers o.digest = some y from hy] at off
    obtain ⟨t, ht, _, -, -, same⟩ := off
    obtain rfl : kn.1 = t := by simpa [r.known, hk] using ht
    have label := label_true r.tidy (r.party i) hB ho
    simp only [tag_of_out hB ho]
    constructor <;> funext U <;>
      simp only [moved, Engine.Streams.mix, labelled, hk, Option.elim_some, label, (same _).1, (same _).2, hr]
  · obtain ⟨kn, hk⟩ := Option.ne_none_iff_exists'.1 hk
    obtain ⟨h1, h2, h3, h4⟩ := r.desks.known.2.2 kn.1 (by simp [r.known, hk])
    simp only [moved, Engine.Streams.mix, labelled, hk, Option.elim_some, h1, h2, h3, h4, and_self]
end ExactSeeds.SlotBatch.Joined.Proof
