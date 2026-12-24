import MoulinUnaided.Statement.JoinedMany
import MoulinUnaided.Proof.Joined.Top
/-! # The scheme with many keys, with draws that are made ahead of the first fetch -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}

/-- For each session, what the parties get as a function of the key, if it was drawn ahead. -/
abbrev Ahead := ℕ → Option (Pair → ℕ → Fetched)
/-- The resource's state. -/
abbrev Res := Prep × Keys × Ahead
def keyAt (k : Keys) (sid : ℕ) (t : Task) : Pair := k.key.getD (k.number (t.old.getD sid)) 0
def moved (k : Keys) (sid : ℕ) (t : Task) : Keys := ⟨k.key, update k.number sid (k.number (t.old.getD sid))⟩
/-- The distribution of a draw ahead. -/
def ahead (C : Finset ℕ) (k : Keys) (sid : ℕ) (t : Task) (N : Named) : PMF (Pair → ℕ → Fetched) := match t with
  | .reshare .. => ((Keying.law (unif Auth)).bind fun x => (Extra.law .small).map (x, ·)).map fun ω s =>
      deliver (· ∈ C) t N ⟨ω.1.total s, 0, ω.1.wide, 0⟩ ω.2
  | _ => (drawOf (· ∈ C) (keyAt k sid t) t N).map fun f _ => f
theorem ahead_at (k : Keys) (sid t N) : (ahead C k sid t N).map (· (keyAt k sid t)) = drawOf (· ∈ C) (keyAt k sid t) t N := by
  cases t with
  | reshare => simp only [ahead, drawOf, totals, PMF.map_bind, PMF.map_comp, PMF.monad_map_eq_map, PMF.bind_map, comp_def, Task.size]
  | _ => simp only [ahead, PMF.map_comp]; exact PMF.map_id _
/-- A fetch, as a distribution. -/
def fetchP (C : Finset ℕ) (i sid : ℕ) (t : Task) (new : Bool) (z : Res) : PMF (Option Fetched × Res) :=
  (z.1.may (· ∈ C) i sid t new).elim (.pure (none, z)) fun N => (z.1.drawn sid).elim
    (((z.2.2 sid).elim (drawOf (· ∈ C) (keyAt z.2.1 sid t) t N) fun F => .pure (F (keyAt z.2.1 sid t))).map fun f =>
      (some (f i), z.1.give i sid new f, moved z.2.1 sid t, update z.2.2 sid none))
    fun f => .pure (some (f i), z.1.give i sid new f, z.2)
def setAhead (z : Res) (sid : ℕ) (F : Pair → ℕ → Fetched) : Res := (z.1, z.2.1, update z.2.2 sid F)
def Waits (z : Res) (sid : ℕ) (x : Task × Named) : Prop := z.1.named sid = some x ∧ z.1.drawn sid = none ∧ z.2.2 sid = none
def fillOne (C : Finset ℕ) (sid : ℕ) (z : Res) : PMF Res :=
  if h : ∃ x, Waits z sid x then (ahead C z.2.1 sid h.choose.1 h.choose.2).map (setAhead z sid) else .pure z
def fill (C : Finset ℕ) : List ℕ → Res → PMF Res | [], z => .pure z | sid :: L, z => (fill C L z).bind (fillOne C sid)
theorem fillOne_draw {sid x} {z : Res} (h : Waits z sid x) : fillOne C sid z = (ahead C z.2.1 sid x.1 x.2).map (setAhead z sid) := by
  have e : ∃ x, Waits z sid x := ⟨x, h⟩
  rw [fillOne, dif_pos e, Option.some.inj (e.choose_spec.1.symm.trans h.1)]
theorem fillOne_pure {sid} {z : Res} (h : ¬ ∃ x, Waits z sid x) : fillOne C sid z = .pure z := dif_neg h
theorem ahead_moved {k : Keys} {sid sid' t t' N} (e : sid' ≠ sid) : ahead C (moved k sid' t') sid t N = ahead C k sid t N := by
  cases t with
  | reshare => rfl
  | keygen => simp only [ahead, keyAt, moved, Task.old, Option.getD_none, update_of_ne e.symm]
  | batch => rfl
theorem fetch_fillOne (i sid' t new sid) (z : Res) :
    ((fetchP C i sid' t new z).bind fun r => (fillOne C sid r.2).map (r.1, ·)) = (fillOne C sid z).bind (fetchP C i sid' t new) := by
  obtain ⟨b, k, T⟩ := z
  have up {α : Type} (f : ℕ → Option α) (v) (h : update f sid' v sid = none) : sid = sid' ∨ f sid = none := by
    by_cases e : sid = sid'
    exacts [.inl e, .inr ((update_of_ne e ..).symm.trans h)]
  by_cases w : ∃ x, Waits (b, k, T) sid x
  swap
  · rw [fillOne_pure w, PMF.pure_bind, fetchP]
    cases hm : b.may (· ∈ C) i sid' t new with
    | none => simp only [Option.elim_none, PMF.pure_bind, fillOne_pure w, PMF.pure_map]
    | some N =>
      have no (f k' T') (hT : T' sid = none → sid = sid' ∨ T sid = none) : ¬ ∃ x, Waits (b.give i sid' new f, k', T') sid x := fun ⟨x, h1, h2, h3⟩ => by
        by_cases e : sid = sid'
        · subst e; simp [Prep.give] at h2
        · exact w ⟨x, h1, (update_of_ne e ..).symm.trans h2, (hT h3).resolve_left e⟩
      cases hd : b.drawn sid' with
      | none =>
        simp only [Option.elim_some, Option.elim_none, PMF.bind_map]
        exact congrArg _ (funext fun f => by rw [comp_apply, fillOne_pure (no f _ _ (up T _)), PMF.pure_map]; rfl)
      | some f => simp only [Option.elim_some, PMF.pure_bind, fillOne_pure (no f k T .inr), PMF.pure_map]
  obtain ⟨x, w⟩ := w
  rw [fillOne_draw w, PMF.bind_map]
  simp only [comp_def, fetchP, setAhead]
  cases hm : b.may (· ∈ C) i sid' t new with
  | none => simp only [Option.elim_none, PMF.pure_bind, fillOne_draw w, PMF.map_comp]; rfl
  | some N =>
    by_cases e : sid' = sid
    · subst e
      cases (may_named hm).symm.trans w.1
      have d : b.drawn sid' = none := w.2.1
      have d' : T sid' = none := w.2.2
      simp only [d, d', Option.elim_none, Option.elim_some, update_self, PMF.pure_map, update_idem, PMF.bind_map, comp_def]
      rw [← ahead_at k sid' t N, PMF.bind_map]
      refine congrArg _ (funext fun F => ?_)
      rw [comp_apply, fillOne_pure fun ⟨_, _, h, _⟩ => by simp [Prep.give] at h, PMF.pure_map]
    · have still (f k' T') (hT : T' sid = none) : Waits (b.give i sid' new f, k', T') sid x :=
        ⟨w.1, (update_of_ne (Ne.symm e) ..).trans w.2.1, hT⟩
      cases hd : b.drawn sid' with
      | none =>
        simp only [Option.elim_some, Option.elim_none, update_of_ne e, PMF.bind_map, comp_def,
          fun f => fillOne_draw (C := C) (still f (moved k sid' t) (update T sid' none) ((update_of_ne (Ne.symm e) ..).trans w.2.2)),
          ahead_moved e, PMF.map_comp, setAhead]
        simp only [← PMF.bind_pure_comp, comp_def]
        rw [PMF.bind_comm]
        simp only [update_comm e]
      | some f =>
        simp only [Option.elim_some, PMF.pure_bind, fillOne_draw (C := C) (still f k T w.2.2), PMF.map_comp, setAhead]; rfl
theorem fetch_fill (i sid' t new) : ∀ L (z : Res), ((fetchP C i sid' t new z).bind fun r => (fill C L r.2).map (r.1, ·)) =
    (fill C L z).bind (fetchP C i sid' t new)
  | [], z => by simp only [fill, PMF.pure_map, PMF.pure_bind]; exact PMF.bind_pure _
  | sid :: L, z => by
    rw [fill, PMF.bind_bind, ← funext (fetch_fillOne i sid' t new sid), ← PMF.bind_bind, ← fetch_fill i sid' t new L z, PMF.bind_bind]
    simp only [fill, PMF.map_bind, PMF.bind_map, comp_def]
theorem fill_keeps : ∀ L (z : Res), ∀ z' ∈ (fill C L z).support, z'.1 = z.1 ∧ z'.2.1 = z.2.1 ∧
    ∀ sid, z.1.named sid = none → z'.2.2 sid = z.2.2 sid
  | [], z, z', h => by rw [fill, PMF.mem_support_pure_iff] at h; subst h; simp
  | sid :: L, z, z', h => by
    obtain ⟨z₁, h₁, h₂⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨k1, k2, k3⟩ := fill_keeps L z z₁ h₁
    by_cases w : ∃ x, Waits z₁ sid x
    · obtain ⟨x, w⟩ := w
      rw [fillOne_draw w] at h₂
      obtain ⟨F, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₂
      exact ⟨k1, k2, fun j hj => (update_of_ne (fun e => by have := w.1; rw [k1, ← e, hj] at this; cases this) ..).trans (k3 j hj)⟩
    · rw [fillOne_pure w] at h₂
      cases (PMF.mem_support_pure_iff _ _).1 h₂
      exact ⟨k1, k2, k3⟩
/-- The naming of a session, as the scheme with many keys makes it. -/
def named (G : ℕ) (Q : Caps) (C : Finset ℕ) (sid : ℕ) (t : Task) (N : Named) (z : Res) : Res := (z.1.nameUpTo G Q (· ∈ C) sid t N,
  if z.1.named sid = none then ⟨z.2.1.key, update z.2.1.number sid z.1.count.1⟩ else z.2.1, z.2.2)
theorem upTo_keeps (b : Prep) (sid t N) : (b.nameUpTo G Q (· ∈ C) sid t N).drawn = b.drawn ∧ (b.nameUpTo G Q (· ∈ C) sid t N).fetched = b.fetched ∧
    ∀ j, b.named j ≠ none ∨ j ≠ sid → (b.nameUpTo G Q (· ∈ C) sid t N).named j = b.named j := by
  unfold Prep.nameUpTo; dsimp only; split_ifs with c
  exacts [⟨rfl, rfl, fun j hj => update_of_ne (fun e => hj.elim (fun h => h (by rw [e]; exact c.1)) fun h => h e) ..⟩, ⟨rfl, rfl, fun _ _ => rfl⟩]
theorem name_fill {sid' t N} : ∀ L (z : Res), (∀ sid ∈ L, z.1.named sid ≠ none) →
    fill C L (named G Q C sid' t N z) = (fill C L z).map (named G Q C sid' t N)
  | [], z, _ => by rw [fill, fill, PMF.pure_map]
  | sid :: L, z, h => by
    rw [fill, fill, name_fill L z fun j hj => h j (List.mem_cons_of_mem _ hj), PMF.bind_map, PMF.map_bind]
    refine bind_support fun z₁ h₁ => ?_
    have hn : z₁.1.named sid ≠ none := (fill_keeps L z z₁ h₁).1 ▸ h sid List.mem_cons_self
    have k := upTo_keeps (G := G) (Q := Q) (C := C) z₁.1 sid' t N
    have iff (x) : Waits (named G Q C sid' t N z₁) sid x ↔ Waits z₁ sid x := by
      simp only [Waits, named, k.1, k.2.2 sid (.inl hn)]
    rw [comp_apply]
    by_cases w : ∃ x, Waits z₁ sid x
    · obtain ⟨x, w⟩ := w
      rw [fillOne_draw w, fillOne_draw ((iff x).2 w), PMF.map_comp]
      refine congrArg₂ _ rfl ?_
      simp only [named]
      split_ifs with c
      · have e : sid ≠ sid' := fun e => hn (e ▸ c)
        rcases x with ⟨_ | _ | _, _⟩
        · simp only [ahead, keyAt, Task.old, Option.getD_none, update_of_ne e]
        · rfl
        · rfl
      · rfl
    · rw [fillOne_pure w, fillOne_pure (by simpa only [iff] using w), PMF.pure_map]
end MoulinUnaided.Joined.Many
