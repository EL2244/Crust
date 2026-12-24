import ExactSeeds.Joined.Proof.RelabelPass
import ExactSeeds.Joined.Proof.StartEngine
/-! # What the world with true values keeps: entries of the oracle, held outputs and salts -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Taking
open Classical Function Common Setup Label
open Shares (Engine)
open SeedEngine.Setting (Call User Hash front put user adversary)
open Prep (preparing)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

/-- A party that has passed holds the outputs under the last digest. -/
def Passing (s : J.E.Func) : Prop := ∀ j n out, s.stand j n = .passed out → s.holds j out.digest
/-- The later state keeps what is held and known. -/
structure Keeps (s s' : J.E.Func) : Prop where
  holds : ∀ j g, s.holds j g → s'.holds j g
  passing : Passing s → Passing s'
  known : s.known ≠ none → s'.known ≠ none
theorem Keeps.refl (s : J.E.Func) : Keeps s s := ⟨fun _ _ => id, id, id⟩
theorem Keeps.trans {s s' s'' : J.E.Func} (k : Keeps s s') (k' : Keeps s' s'') : Keeps s s'' :=
  ⟨fun _ _ c => k'.holds _ _ (k.holds _ _ c), k'.passing ∘ k.passing, k'.known ∘ k.known⟩
theorem Keeps.of_put {s s' : J.E.Func} (e : s'.holds = s.holds) (k : s.known ≠ none → s'.known ≠ none)
    (d : ∀ j n out, s'.stand j n = .passed out → s.stand j n = .passed out) : Keeps s s' :=
  ⟨fun _ _ c => e ▸ c, fun p j n out c => e ▸ p j n out (d j n out c), k⟩
theorem put_passed {s : J.E.Func} {i n} {x : J.E.Stand} (no : ∀ out, x ≠ .passed out) (j l out)
    (c : put s.stand i n x j l = .passed out) : s.stand j l = .passed out := by
  rw [put_apply] at c
  split_ifs at c
  exacts [(no _ c).elim, c]

theorem user_keeps (c : J.E.User) (s : J.E.Func) : Leaves (fun y => Keeps s y.2) (user J.X c s) := by
  cases c with
  | start i x priv =>
    simp only [user]
    split
    · exact .refl s
    split_ifs
    swap
    · exact .refl s
    refine leaves_seq.2 (leaves_call.2 fun rid => leaves_pure.2 ?_)
    split_ifs
    exacts [.of_put rfl id (put_passed nofun), .of_put rfl id fun _ _ _ => id]
  | draw i =>
    simp only [user]
    split_ifs
    exacts [leaves_map.2 (leaves_sample.2 fun a => .of_put rfl id fun _ _ _ => id), .refl s]
  | store | give | result | peek => exact .of_put rfl id fun _ _ _ => id
theorem preparing_keeps (c : Prep.Ask J.E (J.ρ h)) (s : J.E.Func) (v) :
    Leaves (fun y => Keeps s y.2.1) (preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h) c (s, v)) := by
  cases c with
  | hash z => exact leaves_map.2 (leaves_call.2 fun _ => .refl s)
  | fix k => exact .of_put rfl (fun _ => nofun) fun _ _ _ => id
  | points | look => exact .refl s
  | draw rid z named gives =>
    simp only [preparing]
    split
    · split_ifs
      exacts [leaves_map.2 (leaves_all (fun _ => .refl s) _), .refl s]
    · exact .refl s
  | go i n =>
    simp only [preparing, adversary, map_pure, leaves_pure]
    repeat' split
    all_goals first | exact .refl s | exact .of_put rfl id (put_passed nofun)
  | take i n =>
    simp only [preparing, leaves_pure]
    split
    exacts [.of_put rfl id (put_passed nofun), .refl s]
  | spoil rid =>
    simp only [preparing, leaves_pure]
    repeat' split
    all_goals first | exact .refl s | exact .of_put rfl id fun _ _ _ => id
  | judge i n o =>
    have fail : Keeps s { s with stand := put s.stand i n .over } := .of_put rfl id (put_passed nofun)
    simp only [preparing, leaves_pure]
    split
    · split
      · split_ifs
        · refine ⟨fun _ _ => .inl, fun p j l out c => ?_, id⟩
          dsimp only at c
          rw [put_apply] at c
          split_ifs at c with q
          · cases c; exact .inr ⟨q.1, rfl⟩
          · exact .inl (p j l out c)
        · exact fail
      · exact fail
    · exact fail
    · exact fail
    · exact .refl s

/-- The later table keeps all entries. -/
def Larger (T T' : J.Table) : Prop := ∀ z v, T z = some v → T' z = some v
section Base
variable {Q : Type} {R : Q → Type} (back : J.Back h Q R) (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop)
  (want : Option J.E.Dg)
theorem answers_larger (z : J.E.Hash) (d) : Leaves (fun y => Larger d.1 y.2.1 ∧ y.2.1 z = some y.1) (answers back ends z d) := by
  unfold answers
  split
  · exact ⟨fun _ _ => id, ‹_›⟩
  · rename_i n
    refine leaves_map.2 (leaves_all (fun y => ⟨fun z' v e => ?_, ?_⟩) _)
    · have ne : z' ≠ z := by rintro rfl; rw [n] at e; cases e
      dsimp only
      rw [update_of_ne ne]; exact e
    · dsimp only
      rw [update_self]
theorem served_larger {α : Type} (p : Prog J.E.Hash (Hash.Ans J.E) α) (d) :
    Leaves (fun y => Larger d.1 y.2.1) (p.serve (answers back ends) d) :=
  leaves_serve (I := fun d' : J.Table × _ => Larger d.1 d'.1) (fun z d' _ g => leaves_mono (answers_larger back ends z d')
    fun _ q z v e => q.1 z v (g z v e)) (only_true p) fun _ _ => id
/-- What a call of the preparation keeps. -/
structure More (d d' : J.Desk h) : Prop where
  table : Larger d.table d'.table
  keeps : Keeps d.state.1 d'.state.1
theorem More.refl (d : J.Desk h) : More d d := ⟨fun _ _ => id, .refl _⟩
theorem More.trans {d d' d'' : J.Desk h} (k : More d d') (k' : More d' d'') : More d d'' :=
  ⟨fun z v e => k'.table z v (k.table z v e), k.keeps.trans k'.keeps⟩
theorem base_more (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (d : J.Desk h) : Leaves (fun y => More d y.2) (base back ends want c d) := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  have run {α : Type} (p : Prog J.E.Hash (Hash.Ans J.E) (α × Prep.State J.E (J.ρ h))) (k : Leaves (fun y => Keeps s y.2.1) p) :
      Leaves (fun y : (α × Prep.State J.E (J.ρ h)) × J.Table × (J.E.Dg → Option (J.Offer h)) =>
        More (h := h) ⟨(s, v), T, o, w⟩ ⟨y.1.2, y.2.1, y.2.2, w⟩) (p.serve (answers back ends) (T, o)) :=
    leaves_mono (leaves_and (served_larger back ends p (T, o)) (leaves_serve_result k _ _)) fun _ q => ⟨q.1, q.2⟩
  rcases c with c | c
  · exact leaves_map.2 (run _ (leaves_map.2 (user_keeps c s)))
  cases c with
  | draw rid z named gives =>
    simp only [base]
    split
    · split_ifs
      · exact leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun _ => ⟨fun _ _ => id, .refl s⟩) _)) _)
      · exact .refl _
    · exact .refl _
  | spoil rid =>
    simp only [base]
    split
    · rename_i B _ _ _ _
      split_ifs
      · refine leaves_seq.2 (leaves_all (fun ⟨y₁, y₂⟩ => ?_) _)
        exact leaves_map.2 (run _ (leaves_mono (preparing_keeps (.spoil rid) (s.note rid { B with car := y₂ }) _)
          fun _ q => Keeps.trans (s' := s.note rid { B with car := y₂ }) (.of_put rfl id fun _ _ _ => id) q))
      · exact leaves_map.2 (run _ (preparing_keeps (.spoil rid) s v))
    · exact leaves_map.2 (run _ (preparing_keeps (.spoil rid) s v))
  | hash z => exact leaves_map.2 (run _ (preparing_keeps (.hash z) s v))
  | fix k => exact leaves_map.2 (run _ (preparing_keeps (.fix k) s v))
  | points => exact leaves_map.2 (run _ (preparing_keeps .points s v))
  | go i n => exact leaves_map.2 (run _ (preparing_keeps (.go i n) s v))
  | look => exact leaves_map.2 (run _ (preparing_keeps .look s v))
  | take i n => exact leaves_map.2 (run _ (preparing_keeps (.take i n) s v))
  | judge i n y => exact leaves_map.2 (run _ (preparing_keeps (.judge i n y) s v))
end Base

variable (w : J.Inner h × Flags J)
theorem watch_more (c : J.E.Call) : Leaves (fun y => More w.1.desk y.2.1.desk) (watch c w) :=
  leaves_map.2 (leaves_serve (I := fun d : J.Desk h × Flags J => More w.1.desk d.1) (fun x d _ g => leaves_mono
    (marked_leaves (base_more _ _ _ x d.1)) fun _ q => g.trans q) (only_true _) (.refl _))
theorem watch_hash (z : J.E.Hash) : Leaves (fun y => y.2.1.desk.table z = some y.1 ∧ y.2.1.desk.state = w.1.desk.state)
    (watch (.hash z) w) := by
  obtain ⟨⟨sim, pages, ⟨s, v⟩, T, o, u⟩, φ⟩ := w
  simp only [watch, layers, SeedEngine.Setting.frontBy, front, serve_map, serve_call, leaves_map, Prep.simulator, via_map, via_call, marked, base, preparing]
  exact leaves_mono (answers_larger _ _ z (T, o)) fun _ q => ⟨q.2, trivial⟩
theorem watch_salt (i : J.E.H) (c : i ∉ J.E.corrupt) (k : (func w).known ≠ none) :
    Leaves (fun y => ∃ g, y.1 = some g ∧ (func y.2).salt = update (func w).salt i (some g)) (watch (.draw i) w) := by
  simp only [watch, layers, SeedEngine.Setting.frontBy, front, serve_map, serve_call, leaves_map]
  refine leaves_mono (marked_leaves (base_user _ _ _ _ _ (P := fun y => ∃ g, y.1 = some g ∧
    y.2.salt = update (func w).salt i (some g)) ?_)) fun _ q => q
  simp only [user]
  rw [if_pos ⟨c, Option.isSome_iff_ne_none.2 k⟩]
  exact leaves_map.2 (leaves_sample.2 fun a => ⟨a, rfl, rfl⟩)
open Start in
/-- A start names the name of its input and touches no salt of another holder. If the request passes the tests and the holder may join
under the name that the table holds, the start is taken. -/
theorem watch_takes (i : J.E.H) (x : J.E.Name) : ∀ r ∈ (law (watch (.start i x ()) w)).support,
    (∀ rid m, r.1 = some (rid, m) → r.2.1.desk.table (.name x) = some rid) ∧ (∀ j ≠ i, (func r.2).salt j = (func w).salt j) ∧
    ∀ y rid, Taken w.1 i x y → w.1.desk.table (.name x) = some rid → Free (func w) i x y rid → r.1 ≠ none := by
  intro r hr
  obtain ⟨w, φ⟩ := w
  by_cases t : ∃ y, Taken w i x y
  · obtain ⟨y, t⟩ := t
    rw [law_watch_taken t, PMF.mem_support_bind_iff] at hr
    obtain ⟨rid, hrid, hr⟩ := hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨fun rid' m e => ?_, fun j ne => ?_, fun y' rid' t' e f => ?_⟩
    · unfold innerAfter at e ⊢
      split_ifs at e ⊢
      cases e
      exact update_self (Hash.name x) (some rid) w.desk.table
    · unfold innerAfter
      split_ifs with f <;> simp only [func, deskAfter, f, if_true, if_false, entered, update_of_ne ne]
    · obtain rfl : y' = y := Option.some.inj (t'.1.symm.trans t.1)
      rw [nameLaw, show w.desk.table (.name x) = some rid' from e] at hrid
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hrid
      simp only [innerAfter, if_pos (show Free w.desk.state.1 i x y' rid from f)]
      nofun
  · rw [law_watch_refused fun y k => t ⟨y, k⟩] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨nofun, fun _ _ => rfl, fun y _ k => (t ⟨y, k⟩).elim⟩
end ExactSeeds.Joined.Proof.Carry.Taking
