import MoulinUnaided.Proof.Box.KeepBaseBox
import MoulinUnaided.Proof.Box.KeepBaseStart
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {r : ℕ} {j : Party G} {u : Run G}

def State.wrote (s : State G) (r : ℕ) (j : Party G) (a : PartyRun G) (ts : List (Tag G)) (rs ps : List (Party G × StoredShare)) : State G :=
  { s.put r j a with tags := ts ++ s.tags, stored := rs ++ s.stored, reports := ps ++ s.reports }
theorem Duo.still_wrote (D : Duo G) (r j a ts rs ps) : D.Still (D.set (D.1.s.wrote r j a ts rs ps)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_right _ _, List.Subset.refl _⟩
def Duo.Kept (D : Duo G) (O : Table) (p : X (Option (Msg × State G))) : Prop :=
  All (fixed O p) fun o => ∀ y ∈ o, (D.set y.2).Facts O
theorem Duo.kept_none : D.Kept O (pure none) := All.pure nofun
theorem Duo.kept_some {m s} (h : (D.set s).Facts O) : D.Kept O (pure (some (m, s))) := All.pure fun _ e => by cases e; exact h
theorem Duo.kept_ite {c : Prop} [Decidable c] {m s} (h : c → (D.set s).Facts O) :
    D.Kept O (pure (if c then some (m, s) else none)) := by
  split_ifs with e
  exacts [Duo.kept_some (h e), Duo.kept_none]
theorem Duo.kept_if {c : Prop} [Decidable c] {p} (h : c → D.Kept O p) : D.Kept O (if c then p else pure none) := by
  split_ifs with e
  exacts [h e, Duo.kept_none]
theorem Duo.kept_then {α : Type} {p : X α} {a f} (e : fixed O p = PMF.pure a) (h : D.Kept O (f a)) : D.Kept O (p >>= f) := by
  unfold Duo.Kept
  rwa [fixed_bind, e, PMF.pure_bind]
theorem Keep.is_gen (h : u matches .keygen ..) : ∃ of ρ id, u = .keygen of ρ id := by cases u <;> simp at h ⊢
theorem Keep.is_batch (h : u matches .batch ..) : ∃ P key, u = .batch P key := by cases u <;> simp at h ⊢
theorem Keep.is_hand (h : u matches .reshare ..) : ∃ P key ρ id, u = .reshare P key ρ id := by cases u <;> simp at h ⊢

theorem Duo.Facts.push (F : D.Facts O) (e : D.1.s.runs[r]? = some u) {L st} (hb : D.1.s.place r j = ⟨L, st⟩)
    {x : Item G} {st' : Stage G} {o ts rs ps} (tags : ∀ t ∈ ts, t = (j, r, x :: L, o)) (recs : ∀ y ∈ rs, D.Has O y.2)
    (nw : ∀ ts m, x ≠ .request ts m) (shaped : (⟨x :: L, st'⟩ : PartyRun G).Shaped (D.1.told r) (O (.tie u.sid (D.1.told r).ω)) u)
    (serving : ∀ d dw p, st' = .serving d dw p → d.v = (D.1.told r).d.v) (pool : ∀ p ∈ st'.pool, p ∈ st.pool)
    (weights : ∀ P key ρ id l yq l' y yq' z, u = .reshare P key ρ id → x :: L = [.opens l yq, .coms l', .opened y yq', z] →
      omegaOf y = (D.1.told r).ω)
    (seated : ¬ ((⟨x :: L, st'⟩ : PartyRun G).stage matches .waiting | .listed ..))
    (guessed : ∀ d dw b, L = [] → x = .sums d dw b → lead u.parties = some j → ¬ (u matches .keygen ..) →
      (u.of, guess (d - (D.1.told r).d)) ∈ D.1.found)
    (sound : o = none ∨ ∃ sig, (D.set (D.1.s.wrote r j ⟨x :: L, st'⟩ ts rs ps)).Sound O sig) :
    (D.set (D.1.s.wrote r j ⟨x :: L, st'⟩ ts rs ps)).Facts O := by
  have S := D.still_wrote r j ⟨x :: L, st'⟩ ts rs ps
  have plain (ts m) : .request ts m ∉ x :: L := fun y => (List.mem_cons.1 y).elim (fun y => nw ts m y.symm) fun y =>
    F.plain r j ts m (by rwa [hb])
  have split (t) (ht : t ∈ ts ++ D.1.s.tags) : t ∈ D.1.s.tags ∨ t = (j, r, x :: L, o) :=
    (List.mem_append.1 ht).symm.imp_right (tags t)
  refine F.of_member S e rfl split (fun y hy => (List.mem_append.1 hy).symm.imp_right (recs y)) shaped
    (fun d dw p _ => serving d dw p) (fun P key hu l p hp => F.pooled r P key j (hu ▸ e) l p (by rw [hb]; exact pool p hp))
    (by simp [hb]) plain weights (fun _ => seated) (fun d dw b l n last => ?_) (sound.elim (fun none => ?_) id)
  · cases L with
    | nil => exact guessed d dw b rfl (Option.some.inj last) l n
    | cons y L => exact F.guessed r j d dw b u e l n (by rw [hb]; exact last)
  · obtain ⟨sig, T⟩ := F.sound
    have quiet (t) (ht : t ∈ ts ++ D.1.s.tags) : t ∈ D.1.s.tags ∨ t.2.2.2 = .none :=
      (split t ht).imp_right fun y => by rw [y]; exact none
    by_cases c : ∃ y σ k, st' = .coms y σ k
    · obtain ⟨y, σ, k, rfl⟩ := c
      obtain ⟨sig', T', e'⟩ := T.reset (r := r) (j := j) F plain (by simp [hb]) σ
      exact ⟨sig', T'.step F S rfl quiet fun _ _ _ z _ => by cases z; exact e'.symm⟩
    · exact ⟨sig, T.step F S rfl quiet fun y σ k z _ => absurd ⟨y, σ, k, z⟩ c⟩

theorem Then.Fits.cases {t g} {k : Then G} {L} (f : k.Fits t g u L) :
    (∃ dq tie tee of ρ id d dw a, k = .rho dq a.2 tie tee ∧ u = .keygen of ρ id ∧ L = [.sums d dw a]) ∨
    (∃ dq yq of ρ id x y z d dw a, k = .tee (rhoOf t.ω) g dq yq ∧ u = .keygen of ρ id ∧ L = [x, y, z, .sums d dw a]) ∨
    (∃ dq tie P key ρ id d dw a, k = .weights d dq a.2 tie ∧ u = .reshare P key ρ id ∧ L = [.sums d dw a]) ∨
    ∃ dq P key ρ id x y z d dw a, k = .tie g dq ∧ u = .reshare P key ρ id ∧ L = [x, y, z, .sums d dw a] := by
  unfold Then.Fits at f
  split at f
  · subst f; exact .inl ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := f; exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := f; exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩))
  · subst f; exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩))
  · exact f.elim
theorem Keep.both_bits {b : Bool × Bool} (e : elem ![bitVals b 0, bitVals b 1, 0] = 1 + Y) : b = (true, true) := by
  have e' : elem ![1, 1, 0] = 1 + Y := by simp [elem_eq, Fin.sum_univ_three]
  have e := elem.injective (e.trans e'.symm)
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  obtain ⟨_ | _, _ | _⟩ := b <;> simp [bitVals] at e0 e1 ⊢

theorem Duo.Facts.after (F : D.Facts O) (e : D.1.s.runs[r]? = some u) {c l y yq k L}
    (hb : D.1.s.place r j = ⟨.coms c :: L, .opens y c k⟩)
    (fits : k.Commits (D.1.told r) (O (.tie u.sid (D.1.told r).ω)) u y L) (H : (D.known O 0 r u).Holds u L) :
    D.Kept O (D.1.s.after r j u (.opens l yq :: .coms c :: L) y yq k) := by
  have ran := F.runs r u e
  rcases fits with ⟨d, dw, pool, a, P, key, rfl, rfl, rfl⟩ | ⟨yq', L, rfl, fits⟩
  · exact Duo.kept_some (F.push e hb (o := none) (ts := []) (rs := []) (ps := []) nofun nofun nofun rfl
      (fun _ _ _ z => by cases z; exact sub_eq_zero.1 H.1) (fun _ h => h) nofun nofun nofun (.inl rfl))
  rcases fits.cases with ⟨dq, tie, tee, of, ρ, id, d, dw, a, rfl, rfl, rfl⟩ | ⟨dq, yq'', of, ρ, id, x1, x2, x3, d, dw, a, rfl, rfl, rfl⟩ |
    ⟨dq, tie, P, key, ρ, id, d, dw, a, rfl, rfl, rfl⟩ | ⟨dq, P, key, ρ, id, x1, x2, x3, d, dw, a, rfl, rfl, rfl⟩
  · have w : omegaOf y = (D.1.told r).ω := H
    refine Duo.kept_some (F.push e hb (o := none) (ts := []) (rs := []) (ps := []) nofun nofun nofun
      ⟨⟨by rw [w], by rw [w]⟩, ?_⟩ nofun nofun nofun nofun nofun (.inl rfl))
    rintro (_ | _ | _ | _) <;> simp [teeLines, tieLines, Then.Opens]
  · obtain ⟨-, w1, w2⟩ : _ ∧ _ = (D.1.told r).bits ∧ teeOf y = (D.1.told r).Tz := H
    obtain ⟨-, ⟨qm, z1, -⟩, z2, z3⟩ := ran.gen of ρ id rfl
    refine Duo.kept_ite fun ⟨c1, c2, _⟩ => F.push e hb (o := none) (ts := [_]) (rs := [_]) (ps := [])
      (fun _ => List.mem_singleton.1) (fun _ hy => ?_) nofun trivial nofun nofun nofun nofun nofun (.inl rfl)
    cases List.mem_singleton.1 hy
    refine ⟨ran.lt, z3.trans ?_, ⟨_, e, trivial, rfl, rfl⟩, Option.isSome_iff_exists.2 ⟨_, z1⟩⟩
    rw [if_pos ⟨both_bits (z2.symm.trans (w1.symm.trans c1)), w2 ▸ c2⟩, w2]
    rfl
  · have w : omegaOf y = (D.1.told r).ω := H.1
    refine Duo.kept_some (F.push e hb (o := none) (ts := [_]) (rs := []) (ps := []) (fun _ => List.mem_singleton.1) nofun nofun
      ⟨by show _ = _; rw [w], ?_⟩ nofun nofun (fun _ _ _ _ _ _ _ _ _ _ _ z => by cases z; exact w) nofun nofun (.inl rfl))
    rintro (_ | _ | _ | _) <;> simp [tieLines, Then.Opens]
  · exact Duo.kept_ite fun _ => F.push e hb (o := none) (ts := [_]) (rs := []) (ps := []) (fun _ => List.mem_singleton.1)
      nofun nofun trivial nofun nofun nofun nofun nofun (.inl rfl)
end MoulinUnaided.Box
