import Refine.Frazil.Proof.Round.Body
/-! # The coordinator opens the bodies of an honest round -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.SeedEngine hiding Fp unpackP pointP
open Refine.Frazil.Proof.Lists (pure_some pure_ok must_ok must_error drawn_some drawn_ok throw_some)
open Common (Bytes Vec)
open seed_engine (Abort)
open Refine.SeedEngine.Large (P Fp unpackP pointP)

theorem zipWith_maps {α β γ δ : Type} (g : β → γ → δ) (a : α → β) (b : α → γ) (l : List α) :
    List.zipWith g (l.map a) (l.map b) = l.map fun j => g (a j) (b j) := by induction l <;> simp [*]
theorem zip_maps {α β γ : Type} (a : α → β) (b : α → γ) (l : List α) : l.zip ((l.map a).zip (l.map b)) = l.map fun j => (j, a j, b j) := by
  induction l <;> simp [*]
theorem cut_mid {α : Type} (l : List α) (a b c : α → Bytes) {i n : ℕ} (h : ∀ j ∈ l, (a j).length = i ∧ (b j).length = n) :
    Desk.cutAt (l.map fun j => a j ++ (b j ++ c j)) i n = l.map b := by
  rw [Desk.cutAt, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  rw [Function.comp_apply, List.drop_left' (h j hj).1, List.take_left' (h j hj).2]

theorem opens_eq {g S μ} {b : Board} {f : Live} {bodies h keys} (plain : ¬ Guarded g.profile) (kept : b.kept f.positions[f.opened]!.1 = some h)
    (ek : Board.keysOf g S f.positions[f.opened]!.1 h (Desk.cutAt (List.zipWith (wrapped f.d f.opened) f.chains bodies) 0 (termsBytes g.profile)) =
      some (some keys)) :
    let read := response g.profile S (((rising S).zip (keys.2.zip (List.zipWith (wrapped f.d f.opened) f.chains bodies))).map fun y =>
      locked f.d f.opened y.1 y.2.1 (y.2.2.drop (termsBytes g.profile))) h.e
    (read = none → ∃ counts, b.opens g S μ f bodies =
      some (.ok (none, { f with opened := f.opened + 1, chains := List.zipWith chainRejected f.chains keys.1 }), { b with counts })) ∧
    ∀ z, read = some z → ∃ counts, b.opens g S μ f bodies =
      some (.ok (some (keys.2, f.picks[f.opened]?.bind (signature g μ z)), { f with opened := f.opened + 1 }), { b with counts }) := by
  have kept' : ∀ c, Board.kept { b with counts := c } f.positions[f.opened]!.1 = some h := fun _ => kept
  refine ⟨fun e => ?_, fun z e => ?_⟩ <;> simp only [Board.opens, Live.unlocked, lockKey, plain, if_false, kept', ek, Option.map_some, e] <;> exact ⟨_, rfl⟩

namespace Scene
variable {x : Scene} {d : Bytes} {ps : List Chosen} {m : ℕ → Store}
variable (x) in
/-- The premise on the body of one position. -/
def SoundAt (d : Bytes) (m : ℕ → Store) (i : ℕ) (y : Chosen) : Prop :=
  if x.verdict i y then Common.size (Common.centred (x.z i y)) < 2 ^ 21
  else response x.p x.S ((rising x.S).map fun j => locked d i j (x.tried i y (m j) j) (locked d i j (x.key i (m j) j 1) (x.points i y (m j) j)))
    (x.shared i).held.e = none
variable (x) in
/-- The coordinator stands before the bodies of position i. -/
def Before (d : Bytes) (ps : List Chosen) (i : ℕ) (o : ℕ → Opened) (f : Live) : Prop :=
  f.opened = i ∧ f.d = d ∧ f.positions = x.positions ∧ f.picks = ps ∧ f.chains = (rising x.S).map (o · |>.chain)

theorem opens_one {i o y} {b : Board} {f : Live} (h : x.Mid d ps i o) (ready : x.Ready b m) (hi : i < x.positions.length) (hy : y ∈ ps[i]?)
    {r : ℕ → Opened × Bytes} (e : ∀ j ∈ members x.S, x.body (m j) j (o j) (y, i) = some (.ok (r j))) (hf : x.Before d ps i o f)
    (sound : x.SoundAt d m i y) : ∃ counts, b.opens x.g x.S x.μ f ((rising x.S).map (r · |>.2)) = some
      (if x.verdict i y then .ok (some ((rising x.S).map fun j => x.key i (m j) j 1, signature x.g x.μ (x.z i y) y), { f with opened := i + 1 })
        else .ok (none, { f with opened := i + 1, chains := (rising x.S).map (r · |>.1.chain) }), { b with counts }) := by
  obtain ⟨hm, kept⟩ := ready.items i hi
  obtain ⟨k₀, k₁, ek, hk⟩ := keys_eq h hm hi hy e
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  choose! terms e2 e3 e4 _ using fun j hj => body_cases h hm hi hy (j := j) hj (e j hj)
  have plain : ∀ j ∈ members x.S, (wrapped d i (o j).chain (r j).2).drop (termsBytes x.p) = locked d i j (x.key i (m j) j 1) (x.points i y (m j) j) :=
    fun j hj => by simp only [Except.ok.inj (e2 j hj), wrapped, under_under, List.drop_left' (e3 j hj)]
  have read := opens_eq (μ := x.μ) (b := b) (f := f) (bodies := (rising x.S).map (r · |>.2)) h.team.row.1.bare.guarded (by rw [f1, f3]; exact kept)
    (by rw [f1, f2, f3, f5, zipWith_maps]; exact ek)
  simp only [f1, f2, f4, f5, zipWith_maps, zip_maps, List.map_map, Function.comp_def] at read
  unfold SoundAt at sound
  by_cases v : x.verdict i y = true
  · rw [if_pos v] at sound ⊢
    obtain ⟨c, e⟩ := read.2 (x.z i y) (by
      rw [List.map_congr_left (g := fun j => x.points i y (m j) j) fun j hj => by
        have := hk j (mem_iff.1 hj)
        rw [if_pos v] at this
        rw [plain j (mem_iff.1 hj), this, locked, locked, under_under], response_eq h hm ready.key, if_pos sound])
    rw [List.map_congr_left (f := k₁) (g := fun j => x.key i (m j) j 1) fun j hj => by have := hk j (mem_iff.1 hj); rwa [if_pos v] at this,
      Option.mem_def.1 hy, Option.bind_some] at e
    exact ⟨c, by rw [e, f2, f4, f5]⟩
  · rw [if_neg v] at sound ⊢
    obtain ⟨c, e⟩ := read.1 (by
      rw [List.map_congr_left (g := fun j => locked d i j (x.tried i y (m j) j) (locked d i j (x.key i (m j) j 1) (x.points i y (m j) j))) fun j hj => by
        have := hk j (mem_iff.1 hj)
        rw [if_neg v] at this
        rw [plain j (mem_iff.1 hj), this.2], sound])
    rw [List.map_congr_left (f := fun j => chainRejected (o j).chain (k₀ j)) (g := fun j => (r j).1.chain) fun j hj => by
      have := hk j (mem_iff.1 hj)
      rw [if_neg v] at this
      rw [Except.ok.inj (e2 j (mem_iff.1 hj)), this.1]; rfl] at e
    exact ⟨c, by rw [e, f2, f4]⟩

/-- The positions from i on, n of them. -/
def span (ps : List Chosen) (i n : ℕ) : List (Chosen × ℕ) := (ps.zipIdx.drop i).take n
theorem span_succ {i n : ℕ} (h : i < ps.length) : span ps i (n + 1) = (ps[i], i) :: span ps (i + 1) n := by
  rw [span, List.drop_eq_getElem_cons (by simpa using h), List.take_succ_cons]; simp [span]
theorem span_length {i n : ℕ} (h : i + n ≤ ps.length) : (span ps i n).length = n := by simp [span]; omega
theorem mem_span {i n : ℕ} {c : Chosen × ℕ} (h : c ∈ span ps i n) : i ≤ c.2 ∧ c.2 < i + n ∧ c.1 ∈ ps[c.2]? := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  simp only [span, List.length_take, List.length_drop, List.length_zipIdx] at hk
  simp [span]; omega

/-- No body is refused, and each leaves the lists as after says. -/
theorem bodies_ok (held : ∀ i < x.positions.length, x.Holds m i) (len : ps.length ≤ x.positions.length) {j : ℕ} (hj : j ∈ members x.S) :
    ∀ n i o, i + n ≤ ps.length → x.Mid d ps i o → ∀ e, (o j).inTurn (x.body (m j) j) (span ps i n) ≠ some (.error e)
  | 0, i, o, _, _, e => by simp [span, inTurn_nil, pure_some]
  | n + 1, i, o, hn, h, e => by
    rw [span_succ (by omega), inTurn_cons]
    intro c
    have hy : ps[i] ∈ ps[i]? := by simp
    rcases Lists.bind_some.1 c with ⟨_, c, -⟩ | ⟨r, c1, c⟩
    · obtain ⟨_, c, -⟩ := body_cases h (held i (by omega)) (by omega) hy hj c; cases c
    obtain ⟨_, c2, -⟩ := body_cases h (held i (by omega)) (by omega) hy hj c1
    rcases Lists.bind_some.1 c with ⟨_, c, -⟩ | ⟨_, -, c⟩
    · rw [Except.ok.inj c2] at c
      exact bodies_ok held len hj n (i + 1) (fun l => x.after (m l) l i (o l)) (by omega) (h.next fun _ _ => rfl) _ c
    · cases pure_some.1 c

theorem opens_all (len : ps.length ≤ x.positions.length) (answers : List Bytes) :
    ∀ n i o (b : Board) (f : Live) pos (pre post : ℕ → Bytes) (r : ℕ → Opened × Bytes), i + n ≤ ps.length → x.Mid d ps i o → x.Ready b m →
    x.Before d ps i o f → (∀ c ∈ span ps i n, x.SoundAt d m c.2 c.1) →
    (∀ j ∈ members x.S, (o j).inTurn (x.body (m j) j) (span ps i n) = some (.ok (r j)) ∧ (pre j).length = pos) →
    answers = (rising x.S).map (fun j => pre j ++ ((r j).2 ++ post j)) →
    x.Mid d ps (i + n) (r · |>.1) ∧ (∀ j ∈ members x.S, (r j).1 = { o j with chain := (r j).1.chain, accept := (r j).1.accept } ∧
      (r j).2.length = bodyBytes x.p * n ∧ (n = 0 → (r j).1 = o j) ∧ (o j).accept <+: (r j).1.accept ∧ ∀ c ∈ span ps i n,
        ∃ a ∈ (r j).1.accept[c.2]?, x.key c.2 (m j) j 1 <+: a ∧ (x.key c.2 (m j) j 1).length = keyBytes x.p) ∧
    ∃ counts chains, Board.opensAll x.g x.S x.μ answers n pos f b = some (match (span ps i n).find? fun c => x.verdict c.2 c.1 with
      | none => .ok (none, { f with opened := i + n, chains := (rising x.S).map (r · |>.1.chain) })
      | some c => .ok (some ((rising x.S).map fun j => x.key c.2 (m j) j 1, signature x.g x.μ (x.z c.2 c.1) c.1), { f with opened := c.2 + 1, chains }),
      { b with counts })
  | 0, i, o, b, f, pos, pre, post, r, _, h, _, hf, _, e, _ => by
    have e' : ∀ j ∈ members x.S, r j = (o j, []) := fun j hj => by simpa [span, inTurn_nil, pure_ok] using (e j hj).1
    refine ⟨⟨⟨h.team.row, h.team.keys, h.team.signers, fun j hj => by rw [e' j hj]; exact h.team.own j hj,
      fun j hj => by rw [e' j hj]; exact h.team.plain j hj, h.team.alone⟩,
      fun j hj => by rw [e' j hj]; exact h.lists j hj, fun k y hy => (h.numbers k y hy).congr (fun j hj => by simp only [e' j hj]) rfl⟩,
      fun j hj => by simp [e' j hj, span], b.counts, [], ?_⟩
    obtain ⟨f1, -, -, -, f5⟩ := hf
    simp only [span, List.take_zero, List.find?_nil, Board.opensAll, Nat.add_zero, ← f1]
    rw [List.map_congr_left (g := fun j => (o j).chain) fun j hj => by rw [e' j (mem_iff.1 hj)], ← f5]
  | n + 1, i, o, b, f, pos, pre, post, r, hn, h, ready, hf, sound, e, ea => by
    have hy : ps[i] ∈ ps[i]? := by simp
    have hi : i < x.positions.length := by omega
    rw [span_succ (by omega)] at e sound ⊢
    simp only [inTurn_cons, Lists.bind_ok, pure_ok] at e
    choose! r₁ e1 r₂ e2 e3 using fun j hj => (e j hj).1
    choose! terms c1 c2 c3 _ using fun j hj => body_cases h (ready.items i hi).1 hi hy (j := j) hj (e1 j hj)
    have c1 := fun j hj => Except.ok.inj (c1 j hj)
    have size : ∀ j ∈ members x.S, (r₁ j).2.length = bodyBytes x.p := fun j hj => by
      obtain ⟨a, -, ea, -⟩ := (ready.items i hi).1.kit hj
      simp only [c1 j hj, wrapped, locked, Lists.kp_under_length, List.length_append, c2 j hj, points, ea, Option.map_some, Option.getD_some, pack,
        le_length, List.length_map, List.length_range, bodyBytes]
    have mid : x.Mid d ps (i + 1) (r₁ · |>.1) := h.next fun j hj => by rw [c1 j hj]
    obtain ⟨cs, one⟩ := opens_one h ready hi hy e1 hf (sound (ps[i], i) (by simp))
    obtain ⟨m2, k2, cs2, ch2, rest⟩ := opens_all len answers n (i + 1) (r₁ · |>.1) { b with counts := cs }
      { f with opened := i + 1, chains := (rising x.S).map (r₁ · |>.1.chain) } (pos + bodyBytes x.p) (fun j => pre j ++ (r₁ j).2) post r₂ (by omega) mid
      ⟨ready.key, ready.items, ready.task⟩ ⟨rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, rfl⟩ (fun c hc => sound c (by simp [hc]))
      (fun j hj => ⟨e2 j hj, by rw [List.length_append, (e j hj).2, size j hj]⟩)
      (ea.trans (List.map_congr_left fun j hj => by simp only [e3 j (mem_iff.1 hj), List.append_assoc]))
    have cut : Desk.cutAt answers pos (bodyBytes x.p) = (rising x.S).map (r₁ · |>.2) := by
      rw [ea, List.map_congr_left (g := fun j => pre j ++ ((r₁ j).2 ++ ((r₂ j).2 ++ post j))) fun j hj => by
        simp only [e3 j (mem_iff.1 hj), List.append_assoc]]
      exact cut_mid _ _ _ _ fun j hj => ⟨(e j (mem_iff.1 hj)).2, size j (mem_iff.1 hj)⟩
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · rw [show i + (n + 1) = i + 1 + n by omega]
      exact ⟨⟨m2.team.row, m2.team.keys, m2.team.signers, fun j hj => by rw [e3 j hj]; exact m2.team.own j hj,
        fun j hj => by rw [e3 j hj]; exact m2.team.plain j hj, m2.team.alone⟩,
        fun j hj => by rw [e3 j hj]; exact m2.lists j hj, fun k y hy => (m2.numbers k y hy).congr (fun j hj => by simp only [e3 j hj]) rfl⟩
    · obtain ⟨q1, q2, -, q4, q5⟩ := k2 j hj
      have acc : (r₁ j).1.accept = (o j).accept ++ [x.key i (m j) j 1 ++ List.replicate (64 - (x.key i (m j) j 1).length) 0] := by rw [c1 j hj]; rfl
      rw [e3 j hj]
      refine ⟨by rw [q1, c1 j hj]; rfl, by rw [List.length_append, size j hj, q2]; ring, by omega,
        (acc ▸ List.prefix_append _ _).trans q4, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨t, ht⟩ := q4
        refine ⟨_, ?_, List.prefix_append _ (List.replicate (64 - (x.key i (m j) j 1).length) 0), c3 j hj⟩
        rw [← ht, acc, List.append_assoc, Option.mem_def, List.getElem?_append_right (by rw [(h.lists j hj).2.2]), (h.lists j hj).2.2]
        simp
      · exact q5 c hc
    · rw [Board.opensAll, cut, one, List.find?_cons]
      by_cases v : x.verdict i ps[i] = true
      · exact ⟨cs, f.chains, by simp only [v, if_true, Option.bind_some]⟩
      · refine ⟨cs2, ch2, ?_⟩
        simp only [v, Bool.false_eq_true, if_false, Option.bind_some, rest]
        rw [List.map_congr_left (f := fun j => (r j).1.chain) (g := fun j => (r₂ j).1.chain) fun j hj => by rw [e3 j (mem_iff.1 hj)],
          show i + (n + 1) = i + 1 + n by omega]
end Scene

end Refine.Frazil.Honest
