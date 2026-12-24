import Ml87.Glaze.Centred.Proof.Runs.Steps
-- A copy of `Glaze.Centred.Proof.Runs.First` at the constants of ML-DSA-87.
/-! # Honest key generation: rounds 1 and 2 -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}
variable {R₀ Qa Qs Qr : ℕ} {K : Crew Γ π} {v : Party Γ.ρ → Dig} {st : Held₅ π D test own binds} {z : Conf π D test own binds} {g : Fn Γ π} {i : Party Γ.ρ}

/-- No key is stored or loaded. -/
def Blank (f : Folder) : Prop := f.stored = (fun _ => none) ∧ f.loaded = ∅
theorem control_keygen (c a r f) : control₅ (π := π) i own binds (.inl (.keygen c a)) r f = op₅ .describe >>= fun keys =>
    if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then (fun y => (y.1, y.2, { f with count := f.count + 1 })) <$> first i keys f.count
    else pure (.quiet, none, f) := rfl
/-- The replies for rounds 2 to 5. -/
def Later : In₅ π Γ → Prop | .load .. | .session .. => False | _ => True
theorem control_later {y : In₅ π Γ} (h : Later y) (r f) : control₅ i own binds (.inr y) r f = op₅ .describe >>= fun _ =>
    r.elim (pure (.quiet, none, f)) (advance i own binds · f y) := by cases y <;> first | rfl | exact h.elim
/-- One of the rounds 2 to 5, where all parties have runs. -/
theorem Calm.later {x : Party Γ.ρ → In₅ π Γ} {ru : Party Γ.ρ → Run π Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ} (h : Calm K v st z) (plain : ∀ i, Plain v (.inr (x i))) (late : ∀ i, Later (x i))
    (run : ∀ i, runOf st z i = (some (ru i), sec i)) (blank : ∀ i, Blank (folder st z i))
    (P : Party Γ.ρ → Said₅ π Γ → Option (Run π Γ.ρ) × Secrets Γ.ρ → Folder → Stored D → Prop)
    (step : ∀ i bad reg f ld, Blank f → Sat (low D test (fix g) ⟨bad, i, K.secret i⟩) (advance i own binds (ru i) f (x i)) ((sec i, ld), reg, ())
      fun r w => w.2.1 = reg ∧ P i r.1 (r.2.1, w.1.1) r.2.2 w.1.2) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (everyone (fun i => .inr (x i)) st) (z, ()) fun r y =>
      Calm K v r.2 y.1 ∧ ∀ i, P i (r.1 i) (runOf r.2 y.1 i) (folder r.2 y.1 i) (store r.2 y.1 i) :=
  h.round plain (letting_inr plain) _ (fun i => control_later (late i) ..) P fun i bad reg => by rw [run]; exact step i bad reg _ _ (blank i)

/-! ## Round 1 -/
abbrev Hist (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (own binds : Prop) := (ℕ → Party Γ.ρ → Said₅ π Γ) × Held₅ π D test own binds
/-- The parcel from `i` to `j`. -/
def parcel (g : Fn Γ π) (i j : Party Γ.ρ) (cm : Dig) (e : Capsule π) (s : Box Γ.ρ) : Parcel π Γ.ρ :=
  let box := Box.only i j (s + val g (.pad i j cm e)); ⟨e.1, box, val g (.tag i j cm e box)⟩
/-- The run after round 1. -/
def started (i : Party Γ.ρ) (cm : Dig) (s : Box Γ.ρ) (e : Party Γ.ρ → Option (Capsule π × Parcel π Γ.ρ)) : Run π Γ.ρ :=
  { round := 2, cm, sent j := (e j).map (·.1), seeds U := if Deals i U then some (s U) else none }
def One (g : Fn Γ π) (K : Crew Γ π) (i : Party Γ.ρ) (o : Said₅ π Γ) (r : Option (Run π Γ.ρ) × Secrets Γ.ρ) (f : Folder) : Prop :=
  ∃ c s e, let cm := val g (.coin i c); o = .one cm (fun j => (e j).map (·.2)) ∧ r = (some (started i cm s e), { coin := c }) ∧ Blank f ∧
    ∀ j ≠ i, ∃ x, π.opens (K.kem j).2 x.1 = x.2 ∧ e j = some (x, parcel g i j cm x s)
variable [Inhabited π.kem.CT]
theorem first_round (sure : K.Sure) (inj : K.Apart) (pos : 0 < R₀) (h : Calm K v st z) (quiet : ∀ i run x o n, .step i run x o n ∉ z.log.events)
    (blank : ∀ i, Blank (folder st z i)) : Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (relayed st 0) (z, ()) fun r y =>
      Calm K v r.2 y.1 ∧ ∀ i, One g K i (r.1 0 i) (runOf r.2 y.1 i) (folder r.2 y.1 i) := by
  refine sat_map.2 (h.round (x := fun _ => .inl (.keygen ⟨Γ.ρ.T, univ, 0⟩ 0)) (fun _ => trivial) (letting_keygen pos quiet) _ (fun i => control_keygen ..) (fun i o r f _ => One g K i o r f) fun i bad reg => ?_)
  rw [if_pos inj]
  refine sat_map.2 (sat_bind.2 (sat_toss fun c => sat_bind.2 (sat_sample fun s => sat_bind.2 ((sat_others (fun j b => ∃ x, π.opens (K.kem j).2 x.1 = x.2 ∧
    b = some (x, parcel g i j (val g (.coin i c)) x s)) fun j _ => ?_).mono ?_))))
  · exact sat_bind.2 (sat_encaps fun x m => sat_bind.2 (gives_hashed.sat (sat_bind.2 (gives_hashed.sat (sat_pure.2 ⟨⟨x, sure.opens j x m, rfl⟩, rfl⟩)))))
  · rintro e _ ⟨a, rfl⟩
    exact sat_pure.2 ⟨rfl, c, s, e, rfl, rfl, blank i, a⟩

/-! ## Round 2 -/
/-- A later round of the honest network. -/
def next (s : ℕ) (r : Hist π D test own binds) : Net π D test own binds (Hist π D test own binds) :=
  (fun y => (update r.1 (s + 1) y.1, y.2)) <$> everyone (fun i => .inr (reply (r.1 s) i s)) r.2
theorem relayed_succ (s) : relayed st (s + 1) = relayed st s >>= next s := rfl
theorem next_eq {s} {r : Hist π D test own binds} {x : Party Γ.ρ → In₅ π Γ} {y} (h : r.1 s = y) (e : ∀ i, reply y i s = x i) :
    next s r = (fun y => (update r.1 (s + 1) y.1, y.2)) <$> everyone (fun i => .inr (x i)) r.2 := by simp only [next, h, e]
omit [Inhabited π.kem.CT]
/-- The seeds of party `i`, and those of the sets that hold `G`. -/
def held (x : Box Γ.ρ) (i : Party Γ.ρ) : SeedList Γ.ρ := fun U => if i ∈ U.1 then none else some (x U)
def common (x : Box Γ.ρ) (G : Finset (Party Γ.ρ)) : SeedList Γ.ρ := fun U => if Disjoint U.1 G then some (x U) else none
theorem among_held {x : Box Γ.ρ} {G} (h : i ∈ G) : among (held x i) G = common x G := funext fun U => by
  unfold among held common; split
  exacts [if_neg fun m => disjoint_left.1 ‹_› m h, rfl]
/-- The values of rounds 1 and 2: commitments, coins, seeds, encapsulations and the values under same. -/
structure Base (Γ : Setting) (π : Primitives) where
  (cms coins : Party Γ.ρ → Dig) (x : Box Γ.ρ) (sent : Party Γ.ρ → Party Γ.ρ → Option (Capsule π)) (same : Party Γ.ρ → Party Γ.ρ → B32)
def Base.sid (b : Base Γ π) (g : Fn Γ π) : Dig := val g (.view b.cms)
def Base.root (b : Base Γ π) (g : Fn Γ π) (G : Finset (Party Γ.ρ)) : Dig := val g (.root (b.sid g) G (common b.x G))
def Base.run (b : Base Γ π) (g : Fn Γ π) (i : Party Γ.ρ) : Run π Γ.ρ :=
  { round := 3, cm := b.cms i, sent := b.sent i, seeds := held b.x i, cms := b.cms, roots j := b.root g {i, j}, sid := b.sid g }
/-- All parties sent their coins. -/
structure Opened (g : Fn Γ π) (K : Crew Γ π) (b : Base Γ π) (r : Hist π D test own binds) (z : Conf π D test own binds) : Prop where
  calm : Calm K b.cms r.2 z
  first : firsts (r.1 0) = b.cms
  said : r.1 1 = fun i => .two (b.coins i) (b.same i)
  run : ∀ i, runOf r.2 z i = (some (b.run g i), { coin := b.coins i })
  blank : ∀ i, Blank (folder r.2 z i)
  coin : ∀ i, val g (.coin i (b.coins i)) = b.cms i
  same : ∀ i, ∀ j ≠ i, ∃ e, b.sent i j = some e ∧ b.same j i = val g (.same (b.sid g) j i e (b.root g {i, j}))
theorem Opened.unique (s : Sizes Γ.ρ) {g' b b'} {r : Hist π D test own binds} (h : Opened g K b r z) (h' : Opened g' K b' r z) : b = b' := by
  have said (i) := congrFun (h.said.symm.trans h'.said) i
  have run (i) := Option.some.inj (congrArg Prod.fst ((h.run i).symm.trans (h'.run i)))
  obtain ⟨_, _, x, _⟩ := b
  obtain ⟨_, _, x', _⟩ := b'
  refine congr (congr (congr (congr (congrArg _ (h.first.symm.trans h'.first)) (funext fun i => (Said₅.two.inj (said i)).1)) (funext fun U => ?_))
    (funext fun i => congrArg Run.sent (run i))) (funext fun i => (Said₅.two.inj (said i)).2)
  obtain ⟨i, d⟩ := exists_deals s U
  simpa [Base.run, held, deals_not_mem d] using congrFun (congrArg Run.seeds (run i)) U
theorem second_step (s : Sizes Γ.ρ) {b : Base Γ π} {sd : Party Γ.ρ → Box Γ.ρ} {e} {k : Party Γ.ρ → Capsule π} {par : Party Γ.ρ → Parcel π Γ.ρ} {bad reg f ld}
    (seed : ∀ U j, Deals j U → b.x U = sd j U) (sent : b.sent i = fun j => (e j).map (·.1)) (opens : ∀ j ≠ i, π.opens (K.kem i).2 (k j).1 = (k j).2)
    (got : ∀ j ≠ i, par j = parcel g j i (b.cms j) (k j) (sd j)) :
    Sat (low D test (fix g) ⟨bad, i, K.secret i⟩) (advance i own binds (started i (b.cms i) (sd i) e) f (.two b.cms par)) (({ coin := b.coins i }, ld), reg, ())
      fun r w => w.2.1 = reg ∧ ∃ sm, r.1 = .two (b.coins i) sm ∧ (r.2.1, w.1.1) = (some (b.run g i), { coin := b.coins i }) ∧ r.2.2 = f ∧
        ∀ j ≠ i, sm j = val g (.same (b.sid g) i j (k j) (b.root g {i, j})) := by
  rw [advance]
  dsimp only
  rw [if_pos ⟨rfl, rfl⟩]
  refine sat_bind.2 ((sat_others (fun j y => ∃ x, y = some x ∧ x.1 = k j ∧ ∀ U, Deals j U → i ∉ U.1 → x.2 U = sd j U) fun j n => ?_).mono ?_)
  · rw [got j n]
    refine sat_bind.2 (gives_decaps.sat (sat_bind.2 (gives_hashed.sat ?_)))
    have o : (((k j).1, π.opens (K.kem i).2 (k j).1) : Capsule π) = k j := Prod.ext rfl (opens j n)
    have only (x : Box Γ.ρ) : Box.only j i (Box.only j i x) = Box.only j i x := funext fun U => by unfold Box.only; split <;> rfl
    rw [if_pos (by dsimp only [parcel, Crew.secret]; rw [o, only])]
    dsimp only [parcel, Crew.secret]
    rw [o]
    exact sat_map.2 (gives_hashed.sat ⟨⟨_, rfl, rfl, fun U a m => by simp [Box.only, a, m]⟩, rfl⟩)
  rintro y _ ⟨a, rfl⟩
  rw [if_pos fun j n => by obtain ⟨x, e, -⟩ := a j n; simp [e]]
  have seeds : (fun U : PieceSet Γ.ρ => if i ∈ U.1 then none else (started i (b.cms i) (sd i) e).seeds U <|>
      (anyOf (Deals · U)).bind fun j => (y j).map (·.2 U)) = held b.x i := funext fun U => by
    unfold held; split
    · rfl
    next m =>
    obtain ⟨d, c⟩ := exists_deals s U
    rw [anyOf_deals c, started, seed U d c]
    by_cases o : Deals i U
    · simp [o, deals_unique c o]
    · obtain ⟨x, e, -, p⟩ := a d fun n => o (n ▸ c)
      simp [o, e, p U c m]
  rw [seeds]
  refine sat_bind.2 (gives_hashed.sat (sat_bind.2 ((gives_each (v := fun j => b.root g {i, j}) fun j => ?_).sat
    (sat_bind.2 ((sat_others (fun j y => y = val g (.same (b.sid g) i j (k j) (b.root g {i, j}))) fun j n => ?_).mono ?_)))))
  · rw [among_held (mem_insert_self ..)]; exact gives_hashed
  · obtain ⟨x, e, e', -⟩ := a j n
    rw [e, ← e']; exact gives_hashed
  · rintro sm _ ⟨p, rfl⟩
    exact sat_bind.2 (gives_coin.sat (sat_pure.2 ⟨rfl, sm, rfl, by rw [Base.run, sent]; rfl, rfl, p⟩))
variable [Inhabited π.kem.CT]
theorem second_round (s : Sizes Γ.ρ) {r : Hist π D test own binds} (h : Calm K (firsts (r.1 0)) r.2 z)
    (one : ∀ i, One g K i (r.1 0 i) (runOf r.2 z i) (folder r.2 z i)) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (next 0 r) (z, ()) fun r y => ∃ b, Opened g K b r y.1 := by
  choose c sd e said run blank sent using one
  have : Nonempty (Capsule π) := ⟨(default, 0)⟩
  choose! k opens sent using sent
  choose d deals using exists_deals s
  let b : Base Γ π := ⟨fun i => val g (.coin i (c i)), c, fun U => sd (d U) U, fun i j => (e i j).map (·.1), 0⟩
  have said' : r.1 0 = _ := funext said
  have first : firsts (r.1 0) = b.cms := by rw [said']; rfl
  rw [next_eq (x := fun i => .two b.cms fun l => ((e l i).map (·.2)).getD ⟨default, 0, 0⟩) said' fun _ => rfl]
  rw [first] at h
  refine sat_map.2 ((h.later (fun _ => by exact rfl) (fun _ => by exact trivial) run blank
    (fun i o r f _ => ∃ sm, o = .two (c i) sm ∧ r = (some (b.run g i), { coin := c i }) ∧ Blank f ∧
      ∀ j ≠ i, sm j = val g (.same (b.sid g) i j (k j i) (b.root g {i, j}))) fun i bad reg f ld bl => ?_).mono fun y w ⟨calm, p⟩ => ?_)
  · exact (second_step s (b := b) (k := (k · i)) (fun U j a => by rw [deals_unique a (deals U)]) rfl (fun j n => opens j i n.symm)
      fun j n => by rw [sent j i n.symm]; rfl).mono fun _ _ ⟨a, sm, p⟩ => ⟨a, sm, p.1, p.2.1, p.2.2.1 ▸ bl, p.2.2.2⟩
  · choose sm said run blank same using p
    exact ⟨{ b with same := sm }, calm, first, funext said, run, blank, fun _ => rfl, fun i j n =>
      ⟨k i j, by simp [b, sent i j n], (same j i n.symm).trans (by rw [pair_comm j i]; rfl)⟩⟩
theorem two_rounds (s : Sizes Γ.ρ) (sure : K.Sure) (inj : K.Apart) (pos : 0 < R₀) (h : ∀ v, Calm K v st z)
    (quiet : ∀ i run x o n, .step i run x o n ∉ z.log.events) (blank : ∀ i, Blank (folder st z i)) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (relayed st 1) (z, ()) fun r y => ∃ b, Opened g K b r y.1 :=
  sat_bind.2 fun r hr => have a := first_round sure inj pos (h (firsts (r.1.1 0))) quiet blank r hr; second_round s a.1 a.2

end Glaze.Game.Generated.Runs
