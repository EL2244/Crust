import Nunatak.Engine.Keygen.Proof.Signed.Core
/-! # What holds of all runs of the game with signed broadcasts -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open Bind (Sent helloOf OProg act got draws started blank digestOf noteAfter Checks Gives Acts Tidy More Draws third_facts leaves_and)
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α β σ : Type} {L : ℕ}
variable (c : Party) (code : Party → Said κ → Bytes) (pk : Party → Γ.PK)

/-- One answer of the honest parties, with what it signs. -/
inductive Next (s : List (Run G κ Γ Y)) : Option (Party × Bytes) → List (Run G κ Γ Y) → Prop
  | still : Next s none s
  | other (i m) : i ≠ c → m ∉ Set.range (code i) → Next s (some (i, m)) s
  | abroad {k r} (i x cts g) : s[k]? = some r → i ≠ c → Foreign c pk x.1 → Next s (some (i, code i (g, cts))) (s.set k (lend r x g))
  | start (ρ w) : Next s none (s ++ [fresh ρ w])
  | deliver {k r i} (bad peer ik d msg y g) : s[k]? = some r → i ≠ c → ¬ (r.run.party i).done →
      Gives c (r.run.party i) (r.run.coins i) i (Ok c code pk r i d msg) y →
      Next s (signs c code (r.run.party i).stage (nextRun c code pk s r i bad peer ik d msg y g) i)
        (s.set k (nextRun c code pk s r i bad peer ik d msg y g))
  | opens {k r} (i) : s[k]? = some r → Next s none (s.set k (openAt r i))
section Host
variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ)
theorem moves_spec (r : Run G κ Γ (Yb × Wire.Link L)) (i bad peer msg ok xs) :
    Leaves (Gives c (r.run.party i) (r.run.coins i) i ok) (moves c C nm Mac F expandA r i bad peer msg ok xs) := by
  refine leaves_and (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => Bind.act_spec ..)
    (leaves_and ?_ ?_)
  · by_cases h : (r.run.party i).stage = 0
    · rw [moves, if_neg (by omega), if_pos (by omega), pure_bind, Bind.act_zero c C nm Mac F expandA _ h]
      exact fun _ => rfl
    · exact leaves_all (fun _ e => absurd e h) _
  · by_cases h : (r.run.party i).stage = 2 ∧ ¬ ok
    · rw [moves, if_pos (.inr h.1), given, if_neg (by omega), if_neg h.2]
      exact fun _ _ => rfl
    · exact leaves_all (fun _ e e' => absurd ⟨e, e'⟩ h) _
theorem pre_next (x) (s : Runs G κ Γ Yb L) :
    Leaves (fun y => Next c code pk s y.1 y.2.2) (pre c code pk C nm Mac F expandA dg x s) := by
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact fun _ => .still
  · exact .still
  · show Next c code pk s (if _ then _ else _) s
    split
    · exact .still
    · next h => exact .other i m (fun a => h (.inl a)) fun a => h (.inr a)
  · simp only [pre]
    rcases e : s[k]? with _ | r
    · exact .still
    dsimp only
    split
    · exact .still
    · next n => exact leaves_map _ (leaves_all (fun g => .abroad i x cts g e (fun a => n (.inl a)) (not_not.1 fun a => n (.inr a))) _)
  · exact leaves_map _ (leaves_all (fun w => .start ρ w) _)
  · simp only [pre]
    rcases e : s[k]? with _ | r
    · exact .still
    dsimp only
    split
    · exact .still
    next n =>
    exact leaves_bind (moves_spec c C nm Mac F expandA r i bad peer msg _ xs) fun y hy => leaves_map _
      (leaves_all (fun g => .deliver bad peer ik d msg y g e (fun a => n (.inl a)) (fun a => n (.inr a)) hy) _)
  iterate 3 exact .still
  simp only [pre]
  rcases e : s[k]? with _ | r
  · exact .still
  dsimp only
  split
  · exact .still
  · exact .opens i e
theorem hostBy_next (sg x) (s : Runs G κ Γ Yb L) :
    Leaves (fun y => ∃ m, Next c code pk s m y.2) (hostBy c code pk C nm Mac F expandA dg sg x s) :=
  leaves_bind (pre_next c code pk C nm Mac F expandA dg x s) fun y hy => leaves_map _ (leaves_all (fun _ => ⟨_, hy⟩) _)
end Host

variable {c code pk}
theorem mem_bases {s : List (Run G κ Γ Y)} {P : Bind.Run G κ Y → Prop} : (∀ r ∈ s.map Run.base, P r) ↔ ∀ r ∈ s, P r.base :=
  List.forall_mem_map
theorem source_some {s : List (Run G κ Γ Y)} {j : Party} {w : Said κ} {a : ℕ} (h : source c s j w = some a) :
    ∃ u, s[a]? = some u ∧ said c u.base j = some w := by
  obtain ⟨l, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨_, List.getElem?_eq_getElem l, of_decide_eq_true e⟩
theorem source_none {s : List (Run G κ Γ Y)} {j : Party} {w : Said κ} (h : source c s j w = none) :
    ∀ u ∈ s, said c u.base j ≠ some w := fun u hu => of_decide_eq_false (List.findIdx?_eq_none_iff.1 h u hu)
theorem said_some {r : Bind.Run G κ Y} {j : Party} {w : Said κ} (h : said c r j = some w) :
    r.note.digest j = some w.1 ∧ r.run.sent 1 j (third j c) = some (.cts w.2) := by
  obtain ⟨g, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨e, ?_⟩
  generalize r.run.sent 1 j (third j c) = m at e'
  rcases m with _ | _ | _ | _ <;> cases e'
  rfl
/-- A check that passes on a message that some run signed is a check of the game below. -/
theorem checks_iff {s : List (Run G κ Γ Y)} {r : Run G κ Γ Y} {i d} {msg : Option (Said κ × Γ.Sig)} :
    Checks c (s.map Run.base) r.base i d (srcOf c s i msg (Ok c code pk r i d msg)) ↔
      Ok c code pk r i d msg ∧ srcOf c s i msg (Ok c code pk r i d msg) ≠ none := by
  constructor
  · rintro ⟨-, h⟩
    by_cases ok : Ok c code pk r i d msg
    · exact ⟨ok, fun e => by rw [e] at h; cases h⟩
    · rw [srcOf, if_neg ok] at h; cases h
  · rintro ⟨ok, h⟩
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
    rw [ha]
    obtain ⟨m, rfl, own, e, -⟩ := id ok.2
    rw [srcOf, if_pos ok] at ha
    obtain ⟨u, eu, su⟩ := source_some ha
    refine ⟨own, ?_⟩
    simp only [Bind.named, Option.bind_some, List.getElem?_map, eu, Option.map_some]
    rw [(said_some su).1, e]
theorem base_set (s : List (Run G κ Γ Y)) (k : ℕ) (r : Run G κ Γ Y) : (s.set k r).map Run.base = (s.map Run.base).set k r.base :=
  List.map_set
theorem at_base {s : List (Run G κ Γ Y)} {k : ℕ} {r} (e : s[k]? = some r) : (s.map Run.base)[k]? = some r.base := by
  rw [List.getElem?_map, e]; rfl
/-- A forged message stays noted. -/
theorem forged_next {s : List (Run G κ Γ Y)} {r : Run G κ Γ Y} {i bad peer ik d msg y g j} (h : (r.note.forged j).isSome) :
    ((nextRun c code pk s r i bad peer ik d msg y g).note.forged j).isSome := by
  show Option.isSome ((if _ then _ else _ : Party → Option (Said κ × Γ.Sig)) j) = true
  split
  · next e =>
    obtain ⟨m, rfl, -⟩ := e.1.2
    by_cases x : j = i
    · rw [x, update_self]; rfl
    · rwa [update_of_ne x]
  · exact h
theorem mem_set_of {s : List α} {k : ℕ} {r r' u : α} (e : s[k]? = some r) (hu : u ∈ s) : u ∈ s.set k r' ∨ u = r ∧ r' ∈ s.set k r' := by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hu
  by_cases x : k = a
  · subst x
    exact .inr ⟨Option.some.inj (ha.symm.trans e), List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1)⟩
  · exact .inl (List.mem_of_getElem? ((List.getElem?_set_ne x).trans ha))
/-- Some message was forged toward party `j`. -/
def Hit (s : List (Run G κ Γ Y)) (j : Party) : Prop := ∃ r ∈ s, (r.note.forged j).isSome
theorem forged_iff {s : List (Run G κ Γ Y)} : Forged (s.map Run.note) ↔ ∃ j, Hit s j :=
  ⟨fun ⟨_, hn, j, h⟩ => let ⟨r, hr, e⟩ := List.mem_map.1 hn; ⟨j, r, hr, e ▸ h⟩,
    fun ⟨j, r, hr, h⟩ => ⟨_, List.mem_map_of_mem hr, j, h⟩⟩
theorem Next.hit {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') {j} : Hit s j → Hit s' j := by
  rintro ⟨u, hu, x⟩
  cases h with
  | still | other => exact ⟨u, hu, x⟩
  | start => exact ⟨u, List.mem_append_left _ hu, x⟩
  | deliver bad peer ik d msg y g e =>
    rcases mem_set_of e hu with a | ⟨rfl, a⟩
    exacts [⟨u, a, x⟩, ⟨_, a, forged_next x⟩]
  | opens i e | abroad _ _ _ _ e =>
    rcases mem_set_of e hu with a | ⟨rfl, a⟩
    exacts [⟨u, a, x⟩, ⟨_, a, x⟩]
theorem Next.tidy {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') (t : ∀ r ∈ s, Tidy r.base) : ∀ r ∈ s', Tidy r.base := by
  intro u hu
  cases h with
  | still | other => exact t u hu
  | start ρ w => exact (List.mem_append.1 hu).elim (t u) fun a => List.mem_singleton.1 a ▸ Bind.tidy_start ρ w
  | deliver bad peer ik d msg y g e hi live hy =>
    exact (List.mem_or_eq_of_mem_set hu).elim (t u) fun a =>
      a ▸ (t _ (List.mem_of_getElem? e)).next c bad peer _ y.1 live (hy.1.moved _) _ g
  | @opens k r i e | @abroad k r _ _ _ _ e => exact (List.mem_or_eq_of_mem_set hu).elim (t u) fun a => a ▸ (t r (List.mem_of_getElem? e) :)
/-- With no forged message, an answer is one of the game below. -/
theorem Next.below {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') (n : ∀ j, ¬ Hit s' j) :
    Bind.Next c (fun _ => True) (s.map Run.base) (s'.map Run.base) := by
  cases h with
  | still | other => exact .still
  | start ρ w => rw [List.map_append]; exact .start ρ w trivial
  | @deliver k r i bad peer ik d msg y g e hi live hy =>
    rw [base_set]
    refine .deliver (r := r.base) bad peer d _ y g (at_base e) hi live ⟨hy.1, hy.2.1, fun a b => hy.2.2 a fun ok => b ?_⟩
    refine checks_iff.2 ⟨ok, fun x => n i ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), ?_⟩⟩
    obtain ⟨w, rfl, -⟩ := id ok.2
    show Option.isSome ((if _ then _ else _ : Party → Option (Said κ × Γ.Sig)) i) = true
    rw [if_pos ⟨ok, x⟩, update_self]
    rfl
  | @opens k r i e => rw [base_set]; exact .opens (r := r.base) i (at_base e)
  | @abroad k r i x cts g e =>
    obtain ⟨l, e'⟩ := List.getElem?_eq_some_iff.1 (at_base e)
    rw [base_set, show (lend r x g).base = r.base from rfl, ← e', List.set_getElem_self]
    exact .still
variable (c) in
/-- What holds of all runs. -/
def Inv (s : List (Run G κ Γ Y)) : Prop := (∀ r ∈ s, Tidy r.base) ∧ ((∀ j, ¬ Hit s j) → Bind.Inv c (s.map Run.base))
theorem Next.inv {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') (t : Inv c s) : Inv c s' :=
  ⟨h.tidy t.1, fun n => (h.below n).inv (t.2 fun j x => n j (h.hit x))⟩
theorem inv_nil : Inv c ([] : List (Run G κ Γ Y)) := ⟨nofun, fun _ => nofun⟩

/-! ## What a party signed -/
theorem after_sent (r : Keygen.Run G κ Y) (i : Party) (n : ℕ) (o) {j : Party} (h : n ≠ 1 ∨ j ≠ i) :
    (r.after i n o).sent 1 j = r.sent 1 j := by
  rcases o with _ | ⟨out, st⟩
  · rfl
  show update r.sent n (update (r.sent n) i out) 1 j = _
  by_cases e : n = 1
  · subst e
    rw [update_self, update_of_ne (h.resolve_left fun x => x rfl)]
  · rw [update_of_ne (Ne.symm e)]
theorem said_next {s : List (Run G κ Γ Y)} {r : Run G κ Γ Y} {i bad peer ik d msg y g j} (h : (r.run.party i).stage ≠ 1 ∨ j ≠ i) :
    said c (nextRun c code pk s r i bad peer ik d msg y g).base j = said c r.base j := by
  have e : (nextRun c code pk s r i bad peer ik d msg y g).base.note.digest j = r.base.note.digest j := by
    rcases h with h | h
    · exact congrFun (Bind.noteAfter_late c bad peer _ y.1 i h _ _ g).2.2 j
    · exact (Bind.noteAfter_ne c bad peer _ y.1 h _ _ _ g).2.2.2.1
  unfold said
  rw [e]
  exact congrArg (fun f : Party → Option (Msg G κ) => (r.base.note.digest j).bind fun g => (ctsOf (f (third j c))).map (g, ·))
    (after_sent r.run i _ y.2 h)
theorem said_early {r : Run G κ Γ Y} {i : Party} (t : Tidy r.base) (live : ¬ (r.run.party i).done) (h : (r.run.party i).stage ≤ 1) :
    r.note.digest i = none ∧ said c r.base i = none := by
  have := ((t i fun x => live (.inl x)).2.1 h).2
  exact ⟨this, by rw [said, this]; rfl⟩
variable (c) in
/-- Party `j` signed `w` in some run. -/
def Spoke (s : List (Run G κ Γ Y)) (j : Party) (w : Said κ) : Prop := ∃ r ∈ s, said c r.base j = some w
theorem Next.spoke {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') (t : ∀ r ∈ s, Tidy r.base) {j w} :
    Spoke c s j w → Spoke c s' j w := by
  rintro ⟨u, hu, x⟩
  cases h with
  | still | other => exact ⟨u, hu, x⟩
  | start => exact ⟨u, List.mem_append_left _ hu, x⟩
  | @deliver k r i bad peer ik d msg y g e hi live hy =>
    rcases mem_set_of e hu with a | ⟨rfl, a⟩
    · exact ⟨u, a, x⟩
    refine ⟨_, a, (said_next ?_).trans x⟩
    by_contra! z
    rw [z.2, (said_early (t u hu) live z.1.le).2] at x
    cases x
  | opens i e | abroad _ _ _ _ e =>
    rcases mem_set_of e hu with a | ⟨rfl, a⟩
    exacts [⟨u, a, x⟩, ⟨_, a, x⟩]

/-! ## The heads of the digests -/
variable (c pk) in
/-- A forged message bears the party's own digest, a digest has a head with the honest parties' keys, and each head abroad is
foreign. -/
structure Heads (r : Run G κ Γ Y) : Prop where
  forged : ∀ i f, r.note.forged i = some f → r.note.digest i = some f.1.1
  head : ∀ i, (r.note.digest i).isSome → ∃ ik, r.note.head i = some (false, update pk c ik)
  abroad : ∀ x ∈ r.note.abroad, Foreign c pk x.1.1
theorem Next.heads {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') (t : ∀ r ∈ s, Tidy r.base) (g : ∀ r ∈ s, Heads c pk r) :
    ∀ r ∈ s', Heads c pk r := by
  intro u hu
  cases h with
  | still | other => exact g u hu
  | start ρ w => exact (List.mem_append.1 hu).elim (g u) fun a => List.mem_singleton.1 a ▸ ⟨nofun, nofun, nofun⟩
  | @opens k r i e =>
    refine (List.mem_or_eq_of_mem_set hu).elim (g u) fun a => ?_
    have := g r (List.mem_of_getElem? e)
    exact a ▸ ⟨this.forged, this.head, this.abroad⟩
  | @abroad k r i x cts d e _ f =>
    refine (List.mem_or_eq_of_mem_set hu).elim (g u) fun a => ?_
    have := g r (List.mem_of_getElem? e)
    exact a ▸ ⟨this.forged, this.head, List.forall_mem_cons.2 ⟨f, this.abroad⟩⟩
  | @deliver k r i bad peer ik d msg y x e hi live hy =>
    refine (List.mem_or_eq_of_mem_set hu).elim (g u) fun a => ?_
    subst a
    have hr := List.mem_of_getElem? e
    have old := g r hr
    have gr := Bind.noteAfter_grows c bad peer (srcOf c s i msg (Ok c code pk r i d msg)) y.1 (t r hr i fun x => live (.inl x))
      (Checks c (s.map Run.base) r.base i d (srcOf c s i msg (Ok c code pk r i d msg))) x
    refine ⟨fun j f a => (gr.digest j _ ?_).1, fun j a => ?_, old.abroad⟩
    · have a : (if _ then _ else _ : Party → Option (Said κ × Γ.Sig)) j = some f := a
      split at a
      swap
      · exact old.forged j f a
      next ok =>
      by_cases z : j = i
      swap
      · exact old.forged j f ((update_of_ne z _ _).symm.trans a)
      subst z
      obtain rfl : msg = some f := (update_self j msg r.note.forged).symm.trans a
      obtain ⟨_, ⟨⟩, own, z, -⟩ := ok.1.2
      exact own.trans (congrArg some z.symm)
    · show ∃ ik', (if (r.run.party i).stage = 1 then _ else _ : Party → Option (Head Γ)) j = _
      by_cases z : (r.run.party i).stage = 1 ∧ j = i
      · exact ⟨ik, by rw [if_pos z.1, z.2, update_self]⟩
      have same : (nextRun c code pk s r i bad peer ik d msg y x).note.digest j = r.note.digest j := by
        rcases not_and_or.1 z with z | z
        · exact congrFun (Bind.noteAfter_late c bad peer _ y.1 i z _ _ x).2.2 j
        · exact (Bind.noteAfter_ne c bad peer _ y.1 z _ _ _ x).2.2.2.1
      obtain ⟨ik', e'⟩ := old.head j (same ▸ a)
      refine ⟨ik', ?_⟩
      split
      · next one => rwa [update_of_ne fun b => z ⟨one, b⟩]
      · exact e'
theorem lent_collides {s : List (Run G κ Γ Y)} (g : ∀ r ∈ s, Heads c pk r) (h : Lent (s.map Run.note)) : Collides (s.map Run.note) := by
  obtain ⟨_, hn, i, f, e, _, hn', x, hx, d⟩ := h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hn'
  have own := (g r hr).forged i f e
  obtain ⟨ik, hd⟩ := (g r hr).head i (by rw [own]; rfl)
  refine ⟨_, hn, i, _, own, _, hn', .inr ⟨x, hx, d, fun a => ?_⟩⟩
  have fo := (g r' hr').abroad x hx
  rw [← Option.some.inj (hd.symm.trans a)] at fo
  rcases fo with fo | ⟨j, hj, fo⟩
  · cases fo
  · exact fo (update_of_ne hj _ _)

/-! ## Keys come after the check -/
/-- The party passed its check, or holds no key. -/
def Gate (r : Run G κ Γ Y) (j : Party) : Prop := r.note.Passed j ∨ (r.run.party j).stage ≤ 2 ∧ (r.run.party j).kept = none
theorem Next.gate {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') (t : ∀ r ∈ s, Tidy r.base) (g : ∀ r ∈ s, ∀ j, Gate r j) :
    ∀ r ∈ s', ∀ j, Gate r j := by
  intro u hu j
  cases h with
  | still | other => exact g u hu j
  | start ρ w => exact (List.mem_append.1 hu).elim (g u · j) fun a => List.mem_singleton.1 a ▸ .inr ⟨Nat.zero_le _, rfl⟩
  | @opens k r i e | @abroad k r _ _ _ _ e => exact (List.mem_or_eq_of_mem_set hu).elim (g u · j) fun a => a ▸ (g r (List.mem_of_getElem? e) j :)
  | @deliver k r i bad peer ik d msg y x e hi live hy =>
    refine (List.mem_or_eq_of_mem_set hu).elim (g u · j) fun a => ?_
    subst a
    have hr := List.mem_of_getElem? e
    have gr := Bind.noteAfter_grows c bad peer (srcOf c s i msg (Ok c code pk r i d msg)) y.1 (t r hr i fun x => live (.inl x))
      (Checks c (s.map Run.base) r.base i d (srcOf c s i msg (Ok c code pk r i d msg))) x
    rcases g r hr j with (p | p) | p
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 p
      exact .inl (.inl (Option.isSome_iff_exists.2 ⟨a, gr.passed j a ha⟩))
    · exact .inl (.inr (forged_next p))
    by_cases z : j = i
    swap
    · exact .inr (((hy.1.moved (r := r.run) _).2 j z).symm ▸ p :)
    subst z
    by_cases ok : Ok c code pk r j d msg
    · refine .inl ((Classical.em (srcOf c s j msg (Ok c code pk r j d msg) = none)).elim (fun n => .inr ?_) fun n => .inl ?_)
      · obtain ⟨w, rfl, -⟩ := id ok.2
        show Option.isSome ((if _ then _ else _ : Party → Option (Said κ × Γ.Sig)) j) = true
        rw [if_pos ⟨ok, n⟩, update_self]
        rfl
      · show ((noteAfter c j bad peer _ y.1 (r.run.party j).stage _ r.base.note x).passed j).isSome
        rw [noteAfter, if_neg (by rw [ok.1]; decide), if_neg (by rw [ok.1]; decide), if_pos ⟨ok.1, checks_iff.2 ⟨ok, n⟩⟩]
        exact (congrArg _ (update_self ..)).trans (Option.isSome_iff_ne_none.2 n)
    refine .inr ?_
    show ((r.run.after j _ y.2).party j).stage ≤ 2 ∧ ((r.run.after j _ y.2).party j).kept = none
    rcases hy.1 with rfl | ⟨z, out, st', rfl, f, k⟩ <;> simp only [Run.after, update_self]
    · exact p
    · have l : (r.run.party j).stage ≤ 1 := by
        by_contra l
        cases hy.2.2 (by omega) ok
      exact ⟨by rw [f.2.1]; omega, (k l).1.trans p.2⟩
theorem gated : Gated := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c code dg α B h
  rw [play_eq c C nm Mac F expandA dg h]
  refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun ks _ => leaves_mono
    (leaves_serve (Inv := fun s => (∀ r ∈ s, Tidy r.base) ∧ ∀ r ∈ s, ∀ j, Gate r j) (fun x s hs => leaves_mono
      (hostBy_next c code _ C nm Mac F expandA dg _ x s) fun _ ⟨_, n⟩ => ⟨n.tidy hs.1, n.gate hs.1 hs.2⟩) B ⟨nofun, nofun⟩)
    fun y hy r hr i x => (hy.2 r hr i).resolve_right fun a => x.elim (by omega) fun b => ?_
  simp [a.2] at b
end Nunatak.Engine.Keygen.Signed
