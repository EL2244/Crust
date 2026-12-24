import ExactSeeds.Robust.Proof.Join.PointsBook
/-! # True points and equal streams -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.TruePoints
open Classical Finset Function Common Setup
open Shares (Rg Wire)
open Engine (wires)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {a : Rho × Mat}
  {w : (J a.2).Inner' (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {i : G.H} {p : (J a.2).Party}

/-- The tag of an item of a batch on which the party is ready. -/
theorem tag_of_out {ρ : Rule} (m : Notes (G := G)) {n : ℕ} {B : (J a.2).Book} (hB : p.books[n]? = some B) {o : (J a.2).E.Result}
    (ho : B.out = some o) (j : ℕ) : (mem (ρ := ρ) p.books m).tag (n, j) = ((J a.2).digest o.digest, (j : ZMod (2 ^ 16))) := by
  simp only [Engine.Mem.tag, mem, hB, Option.bind_some, ho, Option.map_some, Option.getD_some]
theorem tag_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside w.desk k x i p) {ρ : Rule} (m : Notes (G := G)) {n : ℕ}
    {B : (J a.2).Book} (hB : p.books[n]? = some B) (ho : B.out ≠ none) (j : ℕ) :
    x.1.tag (k.number i n, j) = (mem (ρ := ρ) p.books m).tag (n, j) := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
  obtain ⟨R, T, y, z⟩ := behind tidy b hB
  have := ((desks.stage _ _ z.batch.1).2.2.2 _ _ z.record.1 rfl).2.2.2
  rw [tag_of_out m hB ho]
  simp only [Engine.Mem.tag, z.number, this, went_of_out tidy b hB ho, Option.map_some, Option.getD_some]
/-- Two results with one last digest come from one name. -/
theorem rid_of_digest (tidy : Tidy w φ) (b : Beside w.desk k x i p) {n n' : ℕ} {B B' : (J a.2).Book} (hB : p.books[n]? = some B)
    (hB' : p.books[n']? = some B') {o o' : (J a.2).E.Result} (ho : B.out = some o) (ho' : B'.out = some o') (e : o.digest = o'.digest) :
    B.rid = B'.rid := by
  obtain ⟨y, hy, r1⟩ := (tidy.went _).2 _ (went_of_out tidy b hB ho)
  obtain ⟨y', hy', r2⟩ := (tidy.went _).2 _ (went_of_out tidy b hB' ho')
  rw [← e] at hy'
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  exact r1.symm.trans r2
/-- The last digest of a pass leads the party to the name of the batch. -/
theorem label_true (tidy : Tidy w φ) (b : Beside w.desk k x i p) {n : ℕ} {B : (J a.2).Book} (hB : p.books[n]? = some B)
    {o : (J a.2).E.Result} (ho : B.out = some o) : label p.books ((J a.2).digest o.digest) = (J a.2).digest B.rid := by
  unfold label
  cases e : byDigest p.books ((J a.2).digest o.digest) with
  | none =>
    have := List.findIdx?_eq_none_iff.1 e B (List.mem_of_getElem? hB)
    simp [ho] at this
  | some m =>
    obtain ⟨hm, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    have hB' : p.books[m]? = some p.books[m] := List.getElem?_eq_getElem hm
    obtain ⟨o', ho', e'⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true h1)
    simp only [Option.bind_some, hB', Option.elim, rid_of_digest tidy b hB' hB ho' ho ((J a.2).digest.injective e')]
theorem known_of_books (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside w.desk k x i p) (hp : p.books ≠ []) :
    k.known ≠ none := by
  obtain ⟨B, l, e⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨R, _, _, z⟩ := behind tidy b (n := 0) (B := B) (by simp [e])
  exact desks.known.2.1 (tidy.named _ _ z.record.1).2.2.1
/-- The reduction holds the known streams of the parties. -/
theorem streams_eq {H : Bytes → Out} {s : Pair} {u : Left J h a} {v : Right J h a} (r : Rel H s u v) {kn} (hk : u.1.st.known = some kn) :
    v.1.known ≠ none ∧ v.1.streams = kn.1 := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (mt r.known.2.2 (by simp [hk]))
  simp [Clerk.streams, r.known.1, hk, hz]

theorem points_true : PointsTrue := by
  intro Γ G J h H _ _ a s hid F _ u v r i
  have known (hp : (u.1.st.party i).books ≠ []) : u.1.st.known ≠ none := fun e =>
    known_of_books r.tidy r.desks (r.party i) hp (by rw [r.known.1, e]; rfl)
  refine ⟨fun c w m hs hm => ?_, fun n B hB ho j => ?_, fun hk => ?_, known⟩
  · cases hn : Shares.Wire.batch c w with
    | some n => exact point_true F r.tidy r.desks (r.party i) (fun rid B g y h1 h2 => (r.named rid B g y h1 h2).2) s _ hs hn hm
    | none =>
      have names (l : G.H) := r.key l c w hn
      simp only [Setup.points, hn, State.key, if_true, key_on _ hn, wires, names]
      cases c <;> cases w <;> simp only [Shares.Wire.batch, reduceCtorEq] at hn <;> rfl
  · refine ⟨tag_true r.tidy r.desks (r.party i) _ hB ho j, ?_⟩
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
    obtain ⟨kn, hk⟩ := Option.ne_none_iff_exists'.1 (known fun e => by simp [e] at hB)
    obtain ⟨y, hy, hr⟩ := (r.tidy.went _).2 _ (went_of_out r.tidy (r.party i) hB ho)
    have off := r.desks.offers o.digest
    rw [show u.2.2.1.desk.offers o.digest = some y from hy] at off
    obtain ⟨-, _, -, -, same⟩ := off
    rw [(streams_eq r hk).2] at same
    have label := label_true r.tidy (r.party i) hB ho
    simp only [tag_of_out _ hB ho]
    refine ⟨funext fun U => ?_, fun e => funext fun c => funext fun t => funext fun U => ?_⟩ <;>
      simp only [moved, Engine.Streams.mix, labelled, hk, Option.elim_some, label, (same _).1, (same _).2, hr]
  · obtain ⟨kn, hk⟩ := Option.ne_none_iff_exists'.1 hk
    obtain ⟨h1, h2⟩ := r.desks.known.2.2.1 (streams_eq r hk).1
    rw [(streams_eq r hk).2] at h1 h2
    simp only [moved, Engine.Streams.mix, labelled, hk, Option.elim_some, h1, h2, and_self]

theorem once_true : Once := by
  rintro Γ G J h H _ _ a s _ _ _ u v r ⟨i, n, n', B, B', o, o', ne, hB, hB', ho, ho', e⟩
  have rid := rid_of_digest r.tidy (r.party i) hB hB' ho ho' e
  obtain ⟨R, _, _, z⟩ := behind r.tidy (r.party i) hB
  obtain ⟨R', _, _, z'⟩ := behind r.tidy (r.party i) hB'
  obtain rfl : R = R' := Option.some.inj (z.record.1.symm.trans (rid ▸ z'.record.1))
  exact ne ((r.party i).minds.inj n (List.getElem?_eq_some_iff.1 hB).1 n' (List.getElem?_eq_some_iff.1 hB').1
    (z.number.trans z'.number.symm))
end ExactSeeds.Robust.Join.Proof.TruePoints
