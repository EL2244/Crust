import Model.AL.Sane
import Model.AL.Flat
import Model.PC.SaneReal
/-! Calls below the vault with adaptive corruption, on the true runs. -/
namespace E2E.AL.A1
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AD
open E2E.PG (supp_ask not_supp_zero RI joined_cons passed_cons)
open E2E.PC.Real (LowSt)
attribute [local irreducible] unifT form

theorem bind_of {γ δ : Type} {d : Dist γ} {k : γ → Dist δ} {x : γ} {y : δ} (hx : d.Supp x) (hy : (k x).Supp y) :
    (d.bind k).Supp y := by
  obtain ⟨w, h1, h2⟩ := hx
  obtain ⟨v, h3, h4⟩ := hy
  exact ⟨w * v, List.mem_flatMap.mpr ⟨(x, w), h1, List.mem_map.mpr ⟨(y, v), h3, rfl⟩⟩, Rat.mul_pos h2 h4⟩
theorem pure_of {γ : Type} (x : γ) : (Dist.pure x).Supp x := ⟨1, by simp [Dist.pure], by decide⟩
theorem map_of {γ δ : Type} {d : Dist γ} (f : γ → δ) {x : γ} (hx : d.Supp x) : (d.map f).Supp (f x) := bind_of hx (pure_of _)
theorem supp_pmap {Q A σ β γ : Type} {st : Step σ Q A} {P : Prog Q A β} {f : β → γ} {s : σ} {r}
    (h : ((P.map f).run st s).Supp r) : ∃ y, (P.run st s).Supp y ∧ r = (f y.1, y.2) := by
  induction P generalizing s with
  | ret x => exact ⟨(x, s), pure_of _, supp_pure h⟩
  | ask q c ih =>
    obtain ⟨a, ha, h⟩ := supp_bind h
    obtain ⟨y, hy, e⟩ := ih a.1 h
    exact ⟨y, bind_of ha hy, e⟩
  | coin d c ih =>
    obtain ⟨a, ha, h⟩ := supp_bind h
    obtain ⟨y, hy, e⟩ := ih a h
    exact ⟨y, bind_of ha hy, e⟩

noncomputable def stL (m : Nat) : Step LowSt LQA LAA := (lowA engA m).step
theorem lowA_run {m : Nat} {s : LowSt} {n : Nat} {q : NQ} {r : LAA × LowSt} (h : (stL m s (.inr (n, q))).Supp r) :
    ∃ st u, s.2[n]? = some st ∧ (engA.step st q).Supp u ∧ r = (.inr u.1, (s.1, s.2.set n u.2)) := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  change (vecStep engA.step s.2 (n, q)).Supp v at hv
  unfold vecStep at hv
  split at hv
  · exact (not_supp_zero hv).elim
  · obtain ⟨w, hw, rfl⟩ := supp_map hv
    exact ⟨_, w, ‹_›, hw, rfl⟩
theorem vec_of {σ Q A : Type} {st : Step σ Q A} {l : List σ} {n : Nat} {q : Q} {x : σ} {u} (e : l[n]? = some x)
    (hu : (st x q).Supp u) : (vecStep st l (n, q)).Supp (u.1, l.set n u.2) := by
  unfold vecStep; simp only [e]; exact map_of (fun r => (r.1, l.set n r.2)) hu
theorem low_of {m : Nat} {s : LowSt} {n : Nat} {q : EngQ} {st u} (e : s.2[n]? = some st) (hu : (eng.step st q).Supp u) :
    ((low eng m).step s (.inr (n, q))).Supp (.inr u.1, (s.1, s.2.set n u.2)) := by
  have a : (vecStep eng.step s.2 (n, q)).Supp (u.1, s.2.set n u.2) := by
    exact vec_of (l := s.2) e hu
  have b : ((ansR (vec eng m)).step s.2 (n, q)).Supp (.inr u.1, s.2.set n u.2) :=
    map_of (fun r : RunOut × List eng.σ => ((Sum.inr r.1 : LA), r.2)) a
  exact map_of (fun r : LA × List eng.σ => (r.1, (s.1, r.2))) b
def upE (N : Nat × Nat) : EngQ → NQ | .init R => .init R N | .act x => .act x
theorem up_supp {N : Nat × Nat} {st : Option ES} {q : EngQ} {w} (h : (engA.step st (upE N q)).Supp w) :
    ∃ z, (eng.step st q).Supp z ∧ w = (.out z.1, z.2) := by
  cases q with
  | init R =>
    cases st with
    | some s => exact (not_supp_zero h).elim
    | none =>
      have h : (if R.Ok then (unifT Om).map fun ω => ((.out .quiet, some (R, ω, .init)) : EA × Option ES) else .zero).Supp w := h
      by_cases c : R.Ok
      · rw [if_pos c] at h
        obtain ⟨ω, a, rfl⟩ := supp_map h
        refine ⟨(.quiet, some (R, ω, .init)), ?_, rfl⟩
        show (if R.Ok then (unifT Om).map fun ω => ((.quiet, some (R, ω, .init)) : RunOut × Option ES) else .zero).Supp _
        rw [if_pos c]; exact map_of _ a
      · rw [if_neg c] at h; exact (not_supp_zero h).elim
  | act x =>
    cases st with
    | none => exact (not_supp_zero h).elim
    | some s => obtain ⟨R, ω, t⟩ := s; exact ⟨_, pure_of _, supp_pure h⟩
theorem upQ_run (N : Nat × Nat) (n : Nat) (q : EngQ) : upQ N (.inr (n, q)) = .inr (n, upE N q) := by cases q <;> rfl
theorem supp_liftE {α : Type} {m : Nat} {N : Nat × Nat} (T : Prog LQ LA α) {s : LowSt} {r : α × LowSt}
    (h : ((liftE N T).run (stL m) s).Supp r) : (T.run (low eng m).step s).Supp r := by
  induction T generalizing s with
  | ret x => exact h
  | coin d k ih => obtain ⟨b, hb, h⟩ := supp_bind h; exact bind_of hb (ih b h)
  | ask q k ih =>
    unfold liftE at h
    obtain ⟨u, hu, h⟩ := supp_ask h
    cases q with
    | inl x =>
      obtain ⟨v, hv, rfl⟩ := supp_map hu
      obtain ⟨w, hw, rfl⟩ := supp_map hv
      have b : ((oracleH RunOut).step s.1 x).Supp (.inl w.1, w.2) :=
        map_of (fun r : Y × Table Bytes Y => ((Sum.inl r.1 : LA), r.2)) hw
      have a : ((low eng m).step s (.inl x)).Supp (.inl w.1, (w.2, s.2)) :=
        map_of (fun r : LA × Table Bytes Y => (r.1, (r.2, s.2))) b
      exact bind_of a (ih _ h)
    | inr x =>
      obtain ⟨n, x⟩ := x
      rw [upQ_run] at hu
      obtain ⟨st, w, e, hw, rfl⟩ := lowA_run hu
      obtain ⟨z, hz, rfl⟩ := up_supp hw
      exact bind_of (low_of (m := m) e hz) (ih _ h)

theorem release_isSome (C : Id → Bool) (ω : Om) (t : RunSt) (i j : Id) :
    ((release C ω t i).join j).isSome = true ↔ j ≠ i ∧ (t.join j).isSome = true := by
  by_cases e : j = i <;> simp [release, e]
theorem RI_release {R : Par} {t : RunSt} (k : RI R t) (ω : Om) (i : Id) : RI (R.addC i) (release R.C ω t i) := by
  refine ⟨fun g hg => ?_, fun j hj => k.place j ((release_isSome ..).1 hj).2, fun j hj nh hl l hm => ?_⟩
  · obtain ⟨a, b⟩ := List.mem_filter.1 hg
    exact (release_isSome ..).2 ⟨by simpa using b, k.tag g a⟩
  · obtain ⟨a, b⟩ := (release_isSome ..).1 hj
    have hl' : 2 ≤ (t.tr j).length := by
      have : (release R.C ω t i).tr j = t.tr j := PG.upd_ne _ _ a
      rwa [this] at hl
    obtain ⟨c, d⟩ := List.mem_filter.1 hm
    have ne : l ≠ i := fun z => by subst z; simp [Par.addC, upd] at d
    refine (release_isSome ..).2 ⟨ne, k.all j b nh hl' l (List.mem_filter.2 ⟨c, ?_⟩)⟩
    simpa [Par.addC, upd, ne] using d

structure RunOk (h : VH) (n : Nat) (R : Par) (t : RunSt) : Prop where
  inv : RI R t
  hon : ∀ j, (t.join j).isSome → R.C j = false
  joined : ∀ j, (t.join j).isSome → ∃ src, h.Joined n j src
  passed : ∀ i cs, h.Passed n i cs → R.C i = true ∨ ((t.join i).isSome ∧ R.stop i ≤ (t.tr i).length)
theorem RunOk.cons {h : VH} {n R t} (k : RunOk h n R t) {q : VQ} {a : VA}
    (hq : ∀ i x o cs first, q = .reply n i x → a ≠ .out (.pass o cs first)) : RunOk ((q, a) :: h) n R t :=
  ⟨k.inv, k.hon, fun j hj => (k.joined j hj).imp fun _ => joined_cons _, fun i cs e => by
    rcases passed_cons e with e | ⟨x, o, f, a1, a2⟩
    · exact k.passed i cs e
    · exact absurd a2 (hq i x o cs f a1)⟩
theorem RunOk.expose {g : VH} {n : Nat} {R : Par} {t : RunSt} (k : RunOk g n R t) (ω : Om) (i : Id) :
    RunOk g n (R.addC i) (release R.C ω t i) := by
  refine ⟨RI_release k.inv ω i, fun j hj => ?_, fun j hj => ?_, fun j cs e => ?_⟩
  · obtain ⟨a, b⟩ := (release_isSome ..).1 hj
    exact (PG.upd_ne _ _ a).trans (k.hon j b)
  · exact k.joined j ((release_isSome ..).1 hj).2
  · by_cases c : j = i
    · exact .inl (c ▸ PG.upd_self ..)
    · refine (k.passed j cs e).imp (fun z => (PG.upd_ne _ _ c).trans z) fun z => ⟨(release_isSome ..).2 ⟨c, z.1⟩, ?_⟩
      have : (release R.C ω t i).tr j = t.tr j := PG.upd_ne _ _ c
      rw [this]; exact z.2
theorem supp_corruptionAll {m : Nat} {g : VH} (pl : List (Nat × Id)) {s : LowSt} {r : List Om × LowSt} (h : ((corruptionAll pl).run (stL m) s).Supp r) :
    r.2.1 = s.1 ∧ ∀ (n : Nat) R ω t, s.2[n]? = some (some (R, ω, t)) → RunOk g n R t →
      ∃ t', r.2.2[n]? = some (some (more pl n R, ω, t')) ∧ RunOk g n (more pl n R) t' := by
  induction pl generalizing s r with
  | nil => cases supp_pure h; exact ⟨rfl, fun n R ω t a b => by rw [more_nil]; exact ⟨t, a, b⟩⟩
  | cons x l ih =>
    obtain ⟨n0, i⟩ := x
    obtain ⟨u, hu, h⟩ := supp_ask h
    obtain ⟨st, w, e, hw, rfl⟩ := lowA_run hu
    cases st with
    | none => exact (not_supp_zero hw).elim
    | some z =>
      obtain ⟨R0, ω0, t0⟩ := z
      cases supp_pure hw
      obtain ⟨y, hy, rfl⟩ := supp_pmap h
      obtain ⟨a, b⟩ := ih hy
      refine ⟨a, fun n R ω t c d => ?_⟩
      by_cases f : n0 = n
      · subst f
        cases e.symm.trans c
        rw [more_self]
        exact b _ _ _ _ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1) (d.expose ω0 i)
      · rw [more_ne f]
        exact b _ _ _ _ ((List.getElem?_set_ne f).trans c) d

end E2E.AL.A1
