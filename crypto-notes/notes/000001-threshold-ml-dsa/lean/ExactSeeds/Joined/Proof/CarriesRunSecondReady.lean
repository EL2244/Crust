import ExactSeeds.Joined.Proof.CarriesRunSecondKept
import ExactSeeds.Joined.Proof.PointsResponse
/-! # After the second batch, the ideal game is ready for the second run -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Second
open Classical Finset Function Common Setup TheRun
open Shares (Engine)
open Shares.Proof (Trial)
open Shares.Proof.Trial (Within hot_of_wired)
open ExactSeeds.Proof.Runs (Ready laid grown here nodup_names wired_laid keptLaid_new keptLaid_old)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {C : Finset G.H} {x : J.Session} {z : J.Second} {rid g g' : J.E.Dg}
  {st : J.State} {j : G.H}
/-- The two books of a preparer. -/
theorem two_books (T : Two x z rid g st) (p : PassedAt x 1 g' st) (hj : j ∈ J.preparers x.y) : ∃ B B' o o',
    (st.party j).books = [B, B'] ∧ B.req = batchOf x ∧ B'.req = secondOf x z ∧ B.out = some o ∧ o.digest = g ∧ B'.out = some o' ∧
      o'.digest = g' ∧ (J.gives B'.x o'.shown .low 0 → (st.party j).mind.ready (1, 0) = true) := by
  obtain ⟨_, _, -, -, all⟩ := T
  obtain ⟨B, l, e, len, -, -, req, ⟨o, ho, d⟩, rest⟩ := (all j).2 hj
  obtain ⟨B', hB', o', ho', d'⟩ := p j hj
  rw [e] at hB'
  obtain rfl : l = [B'] := by
    rcases l with _ | ⟨b, _ | _⟩
    · cases hB'
    · cases hB'; rfl
    · simp at len
  exact ⟨B, B', o, o', e, req, (rest B' (by simp)).2.1, ho, d, ho', d', (rest B' (by simp)).2.2 o' ho'⟩
theorem no_books (T : Two x z rid g st) (hj : j ∉ J.preparers x.y) : (st.party j).books = [] :=
  let ⟨_, _, _, _, all⟩ := T; (all j).1 hj
theorem mem_repeated {y : Name} (hy : y ∈ x.repeated.attempts ++ x.repeated.gates) :
    y = (1, 0) ∨ (y.1 = 0 ∧ y.2 < x.y.r.gates) :=
  (List.mem_append.1 hy).imp List.mem_singleton.1 fun c => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 c
    exact ⟨rfl, List.mem_range.1 hi⟩
/-- A party with two books finds the items of the second request by their tags. -/
theorem own_two (F : x.Fits C 1) (ne : g ≠ g') {B B' : J.Book} {o o'} (ho : B.out = some o) (d : o.digest = g) (ho' : B'.out = some o')
    (d' : o'.digest = g') {ρ : Rule} {m : G.Mem ρ} (tag : ∀ i, m.tag (0, i) = (J.digest g, (i : ZMod (2 ^ 16))) ∧
      m.tag (1, i) = (J.digest g', (i : ZMod (2 ^ 16)))) : own [B, B'] (m.naming x.repeated) = some x.repeated := by
  have back (y : Name) (hy : y ∈ x.repeated.attempts ++ x.repeated.gates) : item [B, B'] ((m.tag y).1, (m.tag y).2.val) = some y := by
    obtain rfl | ⟨e, l⟩ := mem_repeated hy
    · rw [(tag 0).2]
      simp [item, byDigest, ho, ho', d, d', ne, List.findIdx?_cons]
    · obtain ⟨b, i⟩ := y
      obtain rfl : b = 0 := e
      have := F.sizes
      rw [(tag i).1, ZMod.val_natCast_of_lt (by dsimp only at l; omega)]
      simp [item, byDigest, ho, d, List.findIdx?_cons]
  simp only [Setup.own, Engine.Mem.naming]
  rw [mapM_back (t := m.tag) _ fun y hy => back y (List.mem_append_left _ hy),
    mapM_back (t := m.tag) _ fun y hy => back y (List.mem_append_right _ hy)]
  rfl
end One

theorem onRun_same {N n : ℕ} {φ : ℕ → ℕ} (e : ∀ b < n, φ b = b) {r : RunReq N} (hr : ∀ y ∈ r.attempts ++ r.gates, y.1 < n) :
    onRun φ r = r := by
  have one (l : List Name) (hl : ∀ y ∈ l, y.1 < n) : l.map (onName φ) = l :=
    (List.map_congr_left fun y hy => by simp [onName, e _ (hl _ hy)]).trans (List.map_id l)
  rw [onRun, one _ fun y hy => hr y (List.mem_append_left _ hy), one _ fun y hy => hr y (List.mem_append_right _ hy)]

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {k' : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {z : (J a.2).Second}
  {rid g g' : (J a.2).E.Dg} {u : Left J h a} {v : Right J h a} {w : Held (rule J h)}

variable (x z g g') in
/-- The batches have the numbers 0 and 1 on both sides, and they went on under the digests `g` and `g'`. -/
structure Numbered (k : Clerk J h a.2) (y : Ideal J h) : Prop where
  batches : ∃ T T', y.2.batches = [T, T'] ∧ T.req = batchOf x ∧ T'.req = secondOf x z ∧ T'.going = true
  tag : ∀ i, y.1.tag (0, i) = ((J a.2).digest g, (i : ZMod (2 ^ 16))) ∧ y.1.tag (1, i) = ((J a.2).digest g', (i : ZMod (2 ^ 16)))
  ne : g ≠ g'
  known : y.1.known ≠ none
  same : ∀ j, ∀ b < (k.books j).length, k.number j b = b
  books : ∀ j ∈ (J a.2).preparers x.y, ∃ B B' o o', k.books j = [B, B'] ∧ B.out = some o ∧ o.digest = g ∧ B'.out = some o' ∧
    o'.digest = g'

theorem numbered (f : G.Fits C k') (F : x.Fits C 1) (R : Rel H C s u v) (T : Two x z rid g u.1) (p : PassedAt x 1 g' u.1)
    (D : Redrawn H C 2 s x z w v) : Numbered x z g g' v.1 v.2.1 := by
  obtain ⟨T₀, l, eb, q₀, -, len, later⟩ := D.batches
  have numbers j (hj : j ∈ (J a.2).preparers x.y) : v.1.number j 0 = 0 ∧ v.1.number j 1 = 1 := by
    obtain ⟨B, B', -, -, e, -, q', -⟩ := two_books T p hj
    have inj := (R.party j).minds.inj 0 (by simp [e]) 1 (by simp [e])
    obtain ⟨-, -, ⟨T', hT', r'⟩, -⟩ := (R.party j).record 1 B' (by rw [e]; rfl)
    obtain ⟨-, -, ⟨T'', hT'', -⟩, -⟩ := (R.party j).record 0 B (by rw [e]; rfl)
    have l₁ := (List.getElem?_eq_some_iff.1 hT').1
    have l₀ := (List.getElem?_eq_some_iff.1 hT'').1
    rw [eb, List.length_cons] at l₁ l₀
    have ne : v.1.number j 1 ≠ 0 := fun c => by
      rw [c, eb] at hT'
      cases hT'
      have := congrArg (·.attempts) (q₀.symm.trans r')
      simp [batchOf, F.attempts.1, q', secondOf, onBatch, onName] at this
      omega
    omega
  obtain ⟨j₀, hj₀⟩ := online f F.lays
  have p₀ := F.sets.2.1 (mem_sdiff.1 hj₀).1
  obtain ⟨B, B', o, o', e, -, -, ho, rfl, ho', rfl, -⟩ := two_books T p p₀
  have h₀ : (u.1.party j₀).books[0]? = some B := by rw [e]; rfl
  have h₁ : (u.1.party j₀).books[1]? = some B' := by rw [e]; rfl
  obtain ⟨c', T', y', b'⟩ := behind R.tidy (R.party j₀) h₁
  obtain ⟨c₀, T'', y'', b⟩ := behind R.tidy (R.party j₀) h₀
  have w₀ := went_of_out R.tidy (R.party j₀) h₀ ho
  have w₁ := went_of_out R.tidy (R.party j₀) h₁ ho'
  have at₁ : v.2.1.2.batches[1]? = some T' := (numbers j₀ p₀).2 ▸ b'.number ▸ b'.batch.1
  obtain rfl : l = [T'] := by
    rw [eb] at at₁
    rcases l with _ | ⟨t, _ | _⟩
    · cases at₁
    · cases at₁; rfl
    · simp at len
  refine ⟨⟨T₀, T', eb, q₀, (later T' (by simp)).1, ((R.desks.stage _ _ b'.batch.1).2.2.2 _ _ b'.record.1 rfl).1.2
      fun c => by rw [(R.tidy.went _).1.2 c] at w₁; cases w₁⟩, fun i => ⟨?_, ?_⟩, fun c => ?_,
    fun c => R.desks.known.2.1 (R.tidy.named _ _ b.record.1).2.2.1 (R.desks.known.1.1 c), fun j n l => ?_, fun j hj => ?_⟩
  · rw [← tag_of_out h₀ ho, ← tag_true R.tidy R.desks (R.party j₀) h₀ (by simp [ho]), (numbers j₀ p₀).1]
  · rw [← tag_of_out h₁ ho', ← tag_true R.tidy R.desks (R.party j₀) h₁ (by simp [ho']), (numbers j₀ p₀).2]
  · obtain ⟨y₀, a₀, r₀⟩ := (R.tidy.went _).2 _ w₀
    obtain ⟨y₁, a₁, r₁⟩ := (R.tidy.went _).2 _ w₁
    rw [c] at a₀
    obtain rfl := Option.mem_unique a₀ a₁
    have := b.record.1
    rw [← r₀, r₁, b'.record.1] at this
    cases this
    have := (numbers j₀ p₀).1.symm.trans (b.number.trans (b'.number.symm.trans (numbers j₀ p₀).2))
    omega
  · rw [← (R.party j).books.length_eq] at l
    by_cases c : j ∈ (J a.2).preparers x.y
    · obtain ⟨_, _, -, -, e, -⟩ := two_books T p c
      have : n = 0 ∨ n = 1 := by simp [e] at l; omega
      rcases this with rfl | rfl
      exacts [(numbers j c).1, (numbers j c).2]
    · simp [no_books T c] at l
  · obtain ⟨B, B', o, o', e, -, -, ho, d, ho', d', -⟩ := two_books T p hj
    have := (R.party j).books
    rw [e] at this
    obtain ⟨D₀, l, r₀, t₀, e₀⟩ := List.forall₂_cons_left_iff.1 this
    obtain ⟨D₁, l', r₁, t₁, rfl⟩ := List.forall₂_cons_left_iff.1 t₀
    obtain rfl := List.forall₂_nil_left_iff.1 t₁
    have out {X X' : (J a.2).Book} {o} (e : X'.out.map hollowOut = X.out.map hollowOut) (ho : X.out = some o) :
        ∃ o', X'.out = some o' ∧ o'.digest = o.digest := by
      rw [ho] at e
      obtain ⟨o'', h1, h2⟩ := Option.map_eq_some_iff.1 e
      exact ⟨o'', h1, congrArg (·.digest) h2⟩
    obtain ⟨o₀, x₀, y₀⟩ := out r₀.2.2.2.1 ho
    obtain ⟨o₁, x₁, y₁⟩ := out r₁.2.2.2.1 ho'
    exact ⟨D₀, D₁, o₀, o₁, e₀, x₀, y₀.trans d, x₁, y₁.trans d'⟩

theorem reqs_eq (R : Rel H C s u v) (Z : Numbered x z g g' v.1 v.2.1) : v.2.1.1.reqs = [batchOf x, secondOf x z] := by
  obtain ⟨_, _, e, q, q', -⟩ := Z.batches
  rw [R.desks.names.2.2.1, e, ← q, ← q']; rfl
theorem agree (f : G.Fits C k') (R : Rel H C s u v) (Z : Numbered x z g g' v.1 v.2.1) :
    Trial.Agree (Y := trial J h H E 2 a s hid (streamsOf g' v.2.1.1) v.2.1.1.named f) v.2.1.1 v.2.1.1 := by
  refine ⟨⟨rfl, rfl, Z.known, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl, fun b l => (R.desks.blank b fun T hT => ?_).1⟩,
    fun ⟨b, i⟩ l => ?_⟩
  · obtain ⟨_, _, e, -⟩ := Z.batches
    rw [reqs_eq R Z] at l
    rw [e, List.getElem?_eq_none (by simpa using l)] at hT; cases hT
  · obtain rfl : b = 1 := by simpa [reqs_eq R Z] using l
    rw [(Z.tag i).2]; exact ⟨rfl, rfl⟩
theorem redrawn (Z : Numbered x z g g' v.1 v.2.1) (D : Redrawn H C 2 s x z w v) : v.2.1.2.owner (0, 0) = some (1, 0) ∧
    ∃ named kp f m ω ζ, v.2.1.2.values = laid (scene J h H C 2 a s) (secondOf x z) 1 named w kp f m ω ζ := by
  obtain ⟨T, T', e, -, -, go⟩ := Z.batches
  obtain ⟨_, l, e', -, -, -, later⟩ := D.batches
  obtain ⟨-, rfl⟩ := List.cons.inj (e.symm.trans e')
  exact (later T' (by simp)).2 go
theorem within (f : G.Fits C k') {known points} (F : x.Fits C 1) (R : Rel H C s u v) (Z : Numbered x z g g' v.1 v.2.1)
    (L : Laid H C 2 s x w) (D : Redrawn H C 2 s x z w v) :
    Within (Y := trial J h H E 2 a s hid known points f) v.2.1.1 v.2.1.2.values x.repeated := by
  obtain ⟨-, named, kp, fr, m, ω, ζ, val⟩ := redrawn Z D
  obtain ⟨_, _, _, _, _, _, -, rfl⟩ := L
  have z := F.sizes
  refine ⟨⟨by simp [Session.repeated]; omega, by simp [Session.repeated, Session.request]; omega, fun y hy => ?_⟩, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain rfl | ⟨-, c⟩ := mem_repeated hy
    exacts [by norm_num, by omega]
  · obtain rfl := List.mem_singleton.1 hy
    simp [reqs_eq R Z, val, laid, grown, here, secondOf]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    simp [reqs_eq R Z]
  · obtain rfl := List.mem_singleton.1 hy
    rw [val]
    exact hot_of_wired (Y := trial J h H E 2 a s hid known points f) (wired_laid (E := scene J h H C 2 a s) (y := (0, 0)) (j := 0)
      one_pos rfl (keptLaid_old (by simp) keptLaid_new)).1
  · obtain rfl := List.mem_singleton.1 hy
    simp [reqs_eq R Z]
/-- The runs of a party are those of the ideal game. -/
theorem runs_eq (R : Rel H C s u v) (same : ∀ j, ∀ b < (v.1.books j).length, v.1.number j b = b) (j) :
    (v.2.1.2.party j).runs = (u.1.party j).mind.runs := by
  have M := (R.party j).minds
  rw [M.runs]
  exact (List.map_congr_left fun r hr => by
    rw [onRun_same (same j) fun y hy => (M.inside.2.2 r hr y hy).trans_eq (R.party j).books.length_eq]; rfl).trans (List.map_id _)
theorem ready (f : G.Fits C k') (F : x.Fits C 1) (R : Rel H C s u v) (T : Two x z rid g u.1) (c : Closed x u.1)
    (p : PassedAt x 1 g' u.1) (good : ∀ j, ∀ B ∈ (u.1.party j).books[1]?, ∀ o ∈ B.out, (J a.2).gives B.x o.shown .low 0)
    (Z : Numbered x z g g' v.1 v.2.1) (D : Redrawn H C 2 s x z w v) : Ready (E := scene J h H C 2 a s) x.repeated 1 v.2.1.2 := by
  obtain ⟨T₀, T₁, e, q₀, q₁, -⟩ := Z.batches
  have z := F.sizes
  refine ⟨⟨online f F.lays, F.sets.2.2.1, fun c => (f.profile.opens _ c).1⟩, fun j hj => ?_,
    fun j hj => by rw [runs_eq R Z.same]; exact (c.online j (mem_sdiff.1 hj).1).1,
    fun y hy => ⟨_, List.mem_singleton.1 hy ▸ (redrawn Z D).1⟩, fun b d => by rw [D.marked.1]; rfl⟩
  have hj := (mem_sdiff.1 hj).1
  obtain ⟨B, B', o, o', eb, -, -, -, -, ho', -, rdy⟩ := two_books T p (F.sets.2.1 hj)
  have len : (v.1.books j).length = 2 := by rw [← (R.party j).books.length_eq, eb]; rfl
  obtain ⟨hold, -⟩ := (R.party j).minds.within 0 (by simp [eb])
  obtain ⟨-, rd, -⟩ := (R.party j).minds.within 1 (by simp [eb])
  rw [Z.same j 0 (by omega)] at hold
  rw [Z.same j 1 (by omega)] at rd
  refine ⟨hj, F.sets.2.2.1, F.sets.2.2.2.1, F.sets.2.2.2.2, by simp [Session.repeated], by simp [Session.repeated],
    by simp [Session.repeated, Session.request]; omega, nodup_names _, fun y hy => ?_, fun y hy => ?_, ⟨_, F.sets.2.1, fun y hy => ?_⟩,
    fun d => by rw [(R.party j).minds.approves]; exact c.approves j d,
    fun d => ⟨d, by rw [(R.party j).minds.tokens]; exact (c.online j hj).2.2 d⟩⟩
  · obtain rfl := List.mem_singleton.1 hy
    rw [rd]
    exact rdy (good j B' (by rw [eb]; rfl) o' ho')
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    rw [hold, c.gates j (F.sets.2.1 hj) i (List.mem_range.1 hi)]; rfl
  · obtain rfl | ⟨d, -⟩ := mem_repeated hy
    · exact ⟨T₁, by rw [e]; rfl, by rw [q₁]; rfl, by rw [q₁]; rfl⟩
    · exact ⟨T₀, by rw [d, e]; rfl, by rw [q₀]; rfl, by rw [q₀]; rfl⟩
end ExactSeeds.Joined.Proof.Carry.Second
