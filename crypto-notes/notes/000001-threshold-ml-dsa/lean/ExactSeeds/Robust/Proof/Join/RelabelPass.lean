import ExactSeeds.SlotBatch.Proof.Joined.RelabelFunc
import ExactSeeds.Robust.Proof.Join.Watch
/-! # Passes in the ideal world of batches

A name has one last digest, two names have two, and a run keeps the number of its salt. The facts hold for each source of values. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Label
open Classical Function Common Setup
open RobustTools (Extra)
open SeedEngine.Setting (User Both)
open SlotBatch.Joined.Proof.Label

/-! ## The calls of the order of acts of batches -/

section Calls
variable {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile} {V : Extra E} {Q τ : Type} {R : Q → Type} {S : Q → Prop}
theorem only_ite {α : Type} {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (a : Only S p) (b : Only S q) : Only S (if c then p else q) := by
  split_ifs
  exacts [a, b]
theorem only_elim {α β : Type} {o : Option β} {p : Prog Q R α} {k : β → Prog Q R α} (a : Only S p) (b : ∀ y, Only S (k y)) :
    Only S (o.elim p k) := by
  cases o
  exacts [a, b _]
/-- Each part of the core but the draw of a salt makes calls that meet `S` only. -/
structure Spare (S : Q → Prop) (core : V.Core Q R τ) : Prop where
  fix : ∀ k k' x, Only S (core.fix k k' x)
  start : ∀ i y p x, Only S (core.start i y p x)
  go : ∀ i n x, Only S (core.go i n x)
  reply : ∀ i n e x, Only S (core.reply i n e x)
  entry : ∀ m i n c u x, Only S (core.entry m i n c u x)
  finish : ∀ i n x, Only S (core.finish i n x)
  result : ∀ i n x, Only S (core.result i n x)
  shows : ∀ m i n u x, Only S (core.shows m i n u x)
theorem front_only {hash : (z : E.Hash) → Prog Q R (SeedEngine.Setting.Hash.Ans E z)} {hash' : V.Hash → Prog Q R E.Dg} {core : V.Core Q R τ}
    (k : Spare S core) (h : ∀ z, Only S (hash z)) (h' : ∀ z, Only S (hash' z)) (strict : Prop) (c : V.Call) (n : ∀ i, c ≠ .inr (.draw i)) (s) :
    Only S (Extra.front X hash hash' core strict c s) := by
  have commit (m i n c u x) : Only S (Extra.commits' X hash' core m i n c u x) :=
    only_ite (only_seq (k.entry ..) fun _ => only_seq (only_via (fun _ => h' _) _) fun _ => trivial) trivial
  have latch (m a) : Only S (Extra.latches hash' strict m a) := only_map (only_via (fun _ => h' _) _)
  obtain ⟨m, x⟩ := s
  rcases c with (z | z) | c
  · exact only_map (h z)
  · exact only_map (h' z)
  cases c <;> simp only [Extra.front]
  case fix => exact only_map (k.fix ..)
  case draw i => exact (n i rfl).elim
  case start =>
    refine only_seq (k.start ..) fun y => ?_
    split
    exacts [only_map (commit ..), trivial]
  case root => exact only_elim trivial fun _ => only_ite trivial trivial
  case list =>
    exact only_elim trivial fun _ => only_ite (only_seq (only_via (fun _ => h' _) _) fun _ => only_ite trivial (only_ite trivial
      (only_ite (only_map (latch ..)) (only_seq (latch ..) fun _ => only_seq (k.go ..) fun _ => trivial)))) trivial
  case reply =>
    refine only_elim trivial fun _ => only_ite (only_ite trivial (only_seq (k.reply ..) fun y => ?_)) trivial
    split
    exacts [trivial, trivial, only_map (commit ..)]
  case ready => exact only_elim trivial fun _ => only_ite (only_seq (latch ..) fun _ => only_ite (only_map (k.finish ..)) trivial) trivial
  case «open» => exact only_elim trivial fun _ => only_ite (only_map (k.shows ..)) trivial
  case pads | entry => exact only_elim trivial fun _ => only_ite trivial trivial
  case result => exact only_map (k.result ..)
theorem simulator_spare (M : E.Program → E.Matching) {up : (c : E.Both) → Prog Q R (Both.Ans E c)}
    (u : ∀ c, (∀ i, c ≠ .inl (.draw i)) → Only S (up c)) : Spare S (Extra.simulator (E := V) X M up) := by
  have adv {α : Type} (p : E.Acts α) : Only S (p.via fun c => up (.inr c)) := only_via (fun c => u (.inr c) fun _ => nofun) p
  have hash {α : Type} (p : Prog E.Hash (SeedEngine.Setting.Hash.Ans E) α) : Only S (p.via fun z => up (.inr (.hash z))) :=
    only_via (fun z => u (.inr (.hash z)) fun _ => nofun) p
  refine ⟨fun _ _ _ => only_map (adv _), fun _ _ _ _ => only_seq (u _ fun _ => nofun) fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_,
    fun _ _ _ _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => u _ fun _ => nofun,
    fun _ _ _ _ _ => only_seq (only_elim trivial fun _ => adv _) fun _ _ => trivial⟩
  · split
    exacts [only_map (adv _), trivial]
  · simp only [Extra.simulator]
    split
    exacts [only_map (hash _), only_ite trivial (only_seq (u _ fun _ => nofun) fun _ => only_map (adv _)), trivial]
  · simp only [Extra.simulator]
    split
    exacts [only_map (hash _), only_ite trivial (only_seq (u _ fun _ => nofun) fun _ => adv _), trivial]
  · simp only [Extra.simulator]
    split
    exacts [only_seq (adv _) fun _ _ => trivial, fun _ => trivial]
  · simp only [Extra.simulator]
    split
    exacts [only_ite (only_map (adv _)) trivial, trivial]
end Calls

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

section Base
variable {Q : Type} {R : Q → Type} (back : J.Back h Q R) (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop)
  (want : Option J.E.Dg) (d : J.Desk h)
/-- A call of an honest party acts on the functionality as its side says. -/
theorem base_user (c : J.E.User) {P : User.Ans J.E c × J.E.Func → Prop} (p : Leaves P (SeedEngine.Setting.user J.X c d.state.1)) :
    Leaves (fun y => P (y.1, y.2.state.1)) (base back ends want (.inl c) d) := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  exact leaves_map.2 (leaves_serve_result (P := fun y : User.Ans J.E c × SlotBatch.Prep.State J.E (J.ρ h) => P (y.1, y.2.1))
    (leaves_map.2 p) _ _)
theorem base_grows (c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) : Leaves (fun y => Grows d.state.1 y.2.state.1 ∧
    ((∀ i, c ≠ .inl (.draw i)) → y.2.state.1.count = d.state.1.count)) (base back ends want c d) := by
  rcases c with c | c
  · exact leaves_mono (base_user back ends want d c (user_grows J.X c)) fun y q => ⟨q.1, fun n => q.2 fun i e => n i (e ▸ rfl)⟩
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  have run (c : SlotBatch.Prep.Ask J.E (J.ρ h)) (nd : ∀ rid z named gives, c ≠ .draw rid z named gives) (s' v') (g : Grows s s')
      (e : s'.count = s.count) : Leaves (fun y : (c.Ans × SlotBatch.Prep.State J.E (J.ρ h)) × J.Table × (J.E.Dg → Option (J.Offer h)) =>
        Grows s y.1.2.1 ∧ y.1.2.1.count = s.count)
      ((SlotBatch.Prep.preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h) c (s', v')).serve (answers back ends) (T, o)) :=
    leaves_serve_result (P := fun y : c.Ans × SlotBatch.Prep.State J.E (J.ρ h) => Grows s y.2.1 ∧ y.2.1.count = s.count)
      (leaves_mono (preparing_grows _ _ _ _ _ c v' nd) fun _ q => ⟨g.trans q.1, q.2.trans e⟩) _ _
  refine leaves_mono (P := fun y => Grows s y.2.state.1 ∧ y.2.state.1.count = s.count) ?_ fun _ q => ⟨q.1, fun _ => q.2⟩
  cases c with
  | draw rid z named gives =>
    simp only [base]
    split
    · split_ifs
      · exact leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun _ => ⟨.refl s, rfl⟩) _)) _)
      · exact ⟨.refl s, rfl⟩
    · exact ⟨.refl s, rfl⟩
  | spoil rid =>
    simp only [base]
    split
    · rename_i B _ _ e _
      split_ifs
      · exact leaves_seq.2 (leaves_all (fun y => leaves_map.2
          (run (.spoil rid) (fun _ _ _ _ => nofun) (s.note rid { B with car := y.2 }) _ (.note e rfl) rfl)) _)
      · exact leaves_map.2 (run (.spoil rid) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
    · exact leaves_map.2 (run (.spoil rid) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | hash z => exact leaves_map.2 (run (.hash z) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | fix k => exact leaves_map.2 (run (.fix k) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | points => exact leaves_map.2 (run (.points) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | go i n => exact leaves_map.2 (run (.go i n) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | look => exact leaves_map.2 (run (.look) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | take i n => exact leaves_map.2 (run (.take i n) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | judge i n y => exact leaves_map.2 (run (.judge i n y) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
end Base

/-- Only a call for a salt draws one. -/
theorem layers_only (c : J.extra.Call) (n : ∀ i, c ≠ .inr (.draw i)) (w : J.Inner' h) :
    Only (fun x => ∀ i, x ≠ .inl (.draw i)) (layers c w) := by
  refine only_serve (S := fun x : J.E.Both ⊕ J.extra.Hash => ∀ i, x ≠ .inl (.inl (.draw i))) (fun x s q => ?_)
    (front_only (simulator_spare _ fun c e => ?_) (fun _ => ?_) (fun _ => ?_) _ c n _) _
  rotate_left
  · exact only_call fun i e' => e i (Sum.inl.inj e')
  · exact only_call fun _ => nofun
  · exact only_call fun _ => nofun
  rcases x with (x | x) | x
  · exact only_map (only_call fun i e => q i (by cases e; rfl))
  · exact only_map (only_via (fun _ => only_call fun _ => nofun) _)
  · refine only_map ?_
    simp only [keeps]
    split
    exacts [trivial, only_map fun _ => trivial]

variable (w : J.Inner' h × Flags J)
/-- The state of the functionality. -/
abbrev func : J.E.Func := w.1.desk.state.1

theorem marked_leaves {ends want c} {d : J.Desk h × Flags J} {P : Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans c × J.Desk h → Prop}
    (p : Leaves P (base (truth J h) ends want c d.1)) : Leaves (fun y => P (y.1, y.2.1)) (marked ends want c d) := leaves_map.2 p
theorem served_grows {α : Type} {ends want} (p : Prog _ (Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) α) (d : J.Desk h × Flags J) :
    Leaves (fun y => Grows d.1.state.1 y.2.1.state.1) (p.serve (marked ends want) d) :=
  leaves_serve (I := fun d' : J.Desk h × Flags J => Grows d.1.state.1 d'.1.state.1) (fun x d' _ g => leaves_mono
    (marked_leaves (base_grows _ ends want d'.1 x)) fun _ q => g.trans q.1) (only_true p) (.refl _)
/-- Each call keeps first passes, their digests apart, and the numbers and names of runs. -/
theorem watch_grows (c : J.extra.Call) : Leaves (fun y => Grows (func w) (func y.2)) (watch c w) :=
  leaves_map.2 (served_grows _ (w.1.desk, w.2))
theorem watch_count (c : J.extra.Call) (n : ∀ i, c ≠ .inr (.draw i)) : Leaves (fun y => (func y.2).count = (func w).count) (watch c w) :=
  leaves_map.2 (leaves_serve (I := fun d : J.Desk h × Flags J => d.1.state.1.count = (func w).count) (fun x d q g => leaves_mono
    (marked_leaves (base_grows _ _ _ d.1 x)) fun _ p => (p.2 q).trans g) (layers_only c n w.1) rfl)
theorem watch_draw (i : J.E.H) : Leaves (fun y => ∃ g, y.1 = .salt g ∧ (func y.2).count =
    if g.isSome then update (func w).count i ((func w).count i + 1) else (func w).count) (watch (.inr (.draw i)) w) := by
  simp only [watch, layers, Extra.front, Extra.simulator, serve_map, serve_call, leaves_map]
  exact leaves_mono (marked_leaves (base_user _ _ _ _ _ (user_draw J.X))) fun _ q => ⟨_, rfl, q.2⟩
theorem watch_result (i : J.E.H) (n : ℕ) :
    Leaves (fun y => ∀ out, y.1 = .result (some out) → (func w).stand i n = .passed out) (watch (.inr (.result i n)) w) := by
  simp only [watch, layers, Extra.front, Extra.simulator, serve_map, serve_call, leaves_map]
  have u : Leaves (fun y : Option J.E.Result × J.E.Func => ∀ out, y.1 = some out → (func w).stand i n = .passed out)
      (SeedEngine.Setting.user J.X (.result i n) (func w)) := fun out e => by
    dsimp only at e
    split at e
    · rename_i q; rw [q, Option.some.inj e]
    · cases e
  exact leaves_mono (marked_leaves (base_user _ _ _ _ (.result i n) u)) fun _ q out e => q out (Extra.Answer.result.inj e)
theorem watch_start (i : J.E.H) (x : J.E.Name) (priv : J.E.Priv) : Leaves (fun y => ∀ rid m, y.1 = .started rid m →
    Owns (func y.2) i ((func w).count i) rid) (watch (.inr (.start i x priv)) w) := by
  simp only [watch, layers, Extra.front, Extra.simulator, serve_seq, serve_call, leaves_map, bind_map_left, bind_assoc, leaves_seq]
  refine leaves_mono (marked_leaves (base_user _ _ _ _ _ (user_start J.X x priv))) fun y q => ?_
  refine leaves_mono (leaves_and (served_grows _ y.2) (leaves_serve_result
    (P := fun r : (Option (ℕ × J.E.Request × J.E.Dg) × _) × _ => ∀ n z rid, r.1.1 = some (n, z, rid) → y.1 = some (rid, n))
    (leaves_serve_result (P := fun r : Option (ℕ × J.E.Request × J.E.Dg) × _ => ∀ n z rid, r.1 = some (n, z, rid) → y.1 = some (rid, n))
      ?_ _ _) _ _)) fun a g => leaves_mono (leaves_and (served_grows _ a.2) (leaves_serve_result
    (P := fun r : (J.extra.Answer × _) × _ => ∀ rid m, r.1.1 = .started rid m → ∃ n z, a.1.1.1 = some (n, z, rid))
    (leaves_serve_result (P := fun r : J.extra.Answer × _ => ∀ rid m, r.1 = .started rid m → ∃ n z, a.1.1.1 = some (n, z, rid))
      ?_ _ _) _ _)) fun b g' rid m e => ?_
  · split
    · rename_i e _
      exact leaves_map.2 (leaves_all (fun _ _ _ _ e' => by cases e'; exact e) _)
    · exact fun _ _ _ => nofun
  · split
    · rename_i e
      exact leaves_map.2 (leaves_all (fun _ _ _ e' => by cases e'; exact ⟨_, _, congrArg Prod.fst e⟩) _)
    · exact fun _ _ => nofun
  · obtain ⟨n, z, e⟩ := g'.2 rid m e
    exact g'.1.owns _ _ _ (g.1.owns _ _ _ (q.2.2 _ _ (g.2 n z rid e)))
theorem first_apart : Apart (func (first J h)) :=
  ⟨fun _ _ ⟨_, e, _⟩ => (by cases e), fun _ _ _ _ ⟨_, e, _⟩ => by cases e⟩
theorem watched_leaves {c : J.extra.Call} {P : Extra.Call.Ans J.extra c × J.Inner' h × Flags J → Prop} (p : Leaves P (watch c w)) :
    ∀ r ∈ ((watched J h).answer c w).support, P r := leaves_closed p
end ExactSeeds.Robust.Join.Proof.Label
