import Seed.Statement.EpochSeeded
import Seed.Proof.EpochRealForge
import Seed.Proof.EpochRealSteadySession
import Seed.Proof.SessionSeeded
/-! # Calls that only look, and what reads the batch seeds -/
noncomputable section
namespace Seed.Phase.Host
open Classical Finset
variable {F : Type} [Field F] {τ : Types} (g : Host F τ) {σ : Scene F τ} {j : F}
theorem idle_take (a : j ∈ σ.corrupt) (b : (j ∈ σ.wiped ∨ j ∈ σ.exposed) ∨ j ∈ g.first) :
    g.step σ (.corrupt j) = σ := by rw [step, if_pos (by simpa only [mem_union] using b), insert_eq_of_mem a]
theorem idle_erase (a : j ∈ σ.wiped) : g.step σ (.erase j) = σ := by rw [step, insert_eq_of_mem a]
end Seed.Phase.Host
namespace Seed.EpochReal.World.Grow
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open Session.Real (XCall xAnswer sState expand said ownerAt)
variable {w : World} {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws} {e : w.KeysDraws}
local notation "H" => host seeds pk ψ d e

theorem bk_kept (xs : List w.SeedCall) : Session.Real.Kept (bk pk d xs) := by
  induction xs with
  | nil => exact ⟨nofun, nofun, Subset.rfl, Subset.rfl, nofun, nofun⟩
  | cons x xs ih => rcases bk_cons (pk := pk) (d := d) x xs with h | ⟨c, h⟩ <;> rw [h]; exacts [ih, ih.step c]
variable (pk d) in
/-- Two states that differ in calls that only look. -/
def Near (σ σ' : w.State) : Prop := ss pk d σ'.1 = ss pk d σ.1 ∧ told σ'.1 = told σ.1 ∧ σ'.2 = σ.2
theorem Near.trans {a b c : w.State} (h : Near pk d a b) (g : Near pk d b c) : Near pk d a c :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩
theorem near_of {a b : w.State} (h : Still pk d a b) : Near pk d a b := ⟨h.1, h.2.1, h.2.2.1⟩
theorem Near.book {a b : w.State} (h : Near pk d a b) : bk pk d b.1 = bk pk d a.1 := congrArg (·.book) h.1
theorem Near.step (u : w.Inner) (σ σ' : w.State) (h : Near pk d σ σ') :
    (H u σ).1 = (H u σ').1 ∧ Near pk d (H u σ).2 (H u σ').2 := by
  obtain ⟨xs, τ⟩ := σ
  obtain ⟨xs', τ'⟩ := σ'
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only [ss, told] at h1 h2 h3
  subst h3
  cases u with
  | seed y =>
    cases y with
    | signed y =>
      refine ⟨?_, congrArg (fun s => Session.Real.sStep _ _ _ _ s y) h1, ?_, rfl⟩
      · simp only [host, xAnswer, Session.Real.sAnswer, h1, h2]
      · change said (y :: _) = said (y :: _)
        cases y <;> first | exact h2 | exact congrArg (_ :: ·) h2
    | _ => exact ⟨by simp only [host, xAnswer, h1], h1, h2, rfl⟩
  | begin r u a =>
    have : left r pk d xs' = left r pk d xs := by unfold left; rw [h1]
    exact ⟨rfl, h1, h2, congrArg (fun θ => (KeysOpen.serve w.kem e (.begin θ u) τ').2) this⟩
  | keys y =>
    cases y with
    | act a => simp only [host]; split <;> exact ⟨rfl, h1, h2, rfl⟩
    | _ => exact ⟨rfl, h1, h2, rfl⟩
  | _ => exact ⟨rfl, h1, h2, rfl⟩
theorem Near.front {σ σ' : w.State} (h : Near pk d σ σ') (x s) :
    (exec H (front x s) σ).1 = (exec H (front x s) σ').1 ∧
      Near pk d (exec H (front x s) σ).2 (exec H (front x s) σ').2 :=
  exec_rel (fun u _ => Near.step u) (only_all x s) h

/-- Once the phase has followed the session, it follows again with no change. -/
theorem follow_near {σ : w.State} {r} (h : Inv pk d (some r) σ) : Near pk d σ (exec H (follow r) σ).2 := by
  obtain ⟨n, hn, hs, -⟩ := h.set r rfl
  obtain ⟨a1, a2⟩ := exec_standing (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) r σ
  have e0 : (exec H (follow r) σ).2 = _ := (congrArg Prod.snd (exec_bind (standing r) _ σ)).trans
    (exec_acts (n := n) (a2.2.2.1 ▸ hn.named) _ fun a ha => by
      simp only [List.mem_append, List.mem_map] at ha
      rcases ha with (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩
      exacts [.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩, .inl ⟨j, rfl⟩])
  have idle : ∀ (g : Phase.Host Zp w.τ) (τ) (l : List (Phase.Act Zp w.τ)), (∀ a ∈ l, g.step τ a = τ) →
      l.foldl g.step τ = τ := fun g τ l hl => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, hl a List.mem_cons_self, ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
  rw [e0, a2.2.2.1, idle _ _ _ fun a ha => ?_]
  · exact ⟨a2.1, a2.2.1, rfl⟩
  simp only [List.mem_append, List.mem_map, mem_toList, mem_filter] at ha
  rcases ha with (⟨j, ⟨j1, j2⟩, rfl⟩ | ⟨j, ⟨j1, j2⟩, rfl⟩) | ⟨j, ⟨j1, j2⟩, rfl⟩
  · have := hs.exposed ▸ (a1 j j1).1.1 j2
    exact Phase.Host.idle_take _ (hs.taken this) (.inl (.inr this))
  · exact Phase.Host.idle_erase _ (hs.erased j j1 ((a1 j j1).2.1.1 j2))
  · have j3 := (a1 j j1).2.2.1 j2
    refine Phase.Host.idle_take _ (hs.corrupt j j1 j3) ?_
    rcases hx : r.2 j with _ | x
    · refine .inr ?_
      change j ∈ n.1.1
      rw [hn.first]
      exact mem_sdiff.2 ⟨j1, fun c => by simpa [hx] using (Session.Frame.mem_listed.1 c).2⟩
    · refine .inl (or_iff_not_imp_right.2 fun c => hs.erased j j1 ?_)
      rw [hs.exposed] at c
      obtain ⟨π, p1, p2, p3, p4⟩ := not_not.1 fun g => c (Session.Frame.mem_bared.2 ⟨j1, x, hx, g⟩)
      exact ⟨π, ((bk_sound σ.1).2 π (by rw [p2, p3]; exact j3)).resolve_left p1, p2, p3, hx.trans (congrArg some p4)⟩

/-! ## The simulator's own calls -/
theorem out_process {s} {σ : w.State} (h : Inv pk d s.1 σ) (π) :
    let o := outer H (.seed (.processSeed π)) (s, σ)
    o.1 = some (if π ∈ (bk pk d σ.1).exposed then some (d.2.1 π) else none) ∧ o.2.1 = s ∧ Near pk d σ o.2.2 := by
  have st : Still pk d σ (.processSeed π :: σ.1, σ.2) := ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩
  simp only [outer, front]
  rw [if_neg (show ¬ Barred (.processSeed π) from id)]
  simp only [exec_bind, exec_pure]
  refine ⟨rfl, trivial, (near_of st).trans ?_⟩
  obtain ⟨_ | r, n⟩ := s
  · exact ⟨rfl, rfl, rfl⟩
  · exact follow_near (h.keep st.keep)
theorem out_phase (s) (σ : w.State) (π) : let o := outer H (.phaseSeed π) (s, σ)
    o.1 = (if π ∈ (bk pk d σ.1).exposedTail then some (ψ π) else none) ∧ o.2 = (s, onGame (.bared π) :: σ.1, σ.2) := by
  have e1 : (H (.seed (onGame (.bared π))) σ).1 = some (decide (π ∈ (bk pk d σ.1).exposedTail)) := if_neg id
  simp only [outer, front, exec_bind, ask, exec_call, e1]
  by_cases c : π ∈ (bk pk d σ.1).exposedTail
  · rw [if_pos (by simp [c]), if_pos c]; exact ⟨rfl, rfl⟩
  · rw [if_neg (by simp [c]), if_neg c]; exact ⟨rfl, rfl⟩
theorem bared_near (σ : w.State) (π) : Near pk d σ (onGame (.bared π) :: σ.1, σ.2) := ⟨if_neg id, rfl, rfl⟩
theorem own_spec {r : w.Run} {j π} (h : ownAt r j = some π) :
    ownerAt r j = some π ∧ w.seed.attempt π = r.1 ∧ w.seed.point π = j := by
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨a, of_decide_eq_true b⟩
theorem out_peek {r n} {σ : w.State} (h : Inv pk d (some r) σ) {i π} (ho : ownAt r i = some π)
    (hπ : π ∈ (bk pk d σ.1).exposedTail) (m) :
    outer H (.look (.peek (.seed m i))) ((some r, n), σ) = (some (some (e.1.1.1 m i)), (some r, n), σ) := by
  obtain ⟨θ, hn, hs, -⟩ := h.set r rfl
  have : i ∈ σ.2.keys.exposed := hs.exposed ▸ Session.Real.owner_exposed (y := expand d) (own_spec ho).1 hπ
  simp only [outer, front, ask, exec_map, exec_call, host, KeysOpen.serve, hn.named, KeysOpen.look, Bool.false_eq_true,
    if_false, Phase.Real.Peek.answer]
  rw [if_pos (.inl this)]

/-! ## The named run -/
section
variable {σ : Type} {h : (x : w.Inner) → σ → x.Reply × σ}
theorem front_start (r v s) (u : σ) : let o := (exec h (front (.start r v) s) u).1
    (o.1 = false ∧ o.2.1 = s.1) ∨ (o.1 = true ∧ o.2.1 = some r ∧ s.1 = none) := by
  simp only [front]
  by_cases c : s.1 ≠ none ∨ parties r ≠ w.keys.keys.base.committee ∨ w.p.f r.1 ≠ w.f ∨ ¬ w.mine r.1
  · rw [if_pos c]; exact .inl ⟨rfl, rfl⟩
  rw [if_neg c, exec_bind]
  split_ifs
  · exact .inl ⟨rfl, rfl⟩
  rw [exec_bind]
  split_ifs
  · exact .inl ⟨rfl, rfl⟩
  simp only [exec_bind, exec_pure]
  exact .inr ⟨trivial, trivial, not_not.1 fun a => c (.inl a)⟩
theorem front_other {x : w.Call} (hx : ∀ r v, x ≠ .start r v) (s) (u : σ) : (exec h (front x s) u).1.2.1 = s.1 := by
  obtain ⟨o, n⟩ := s
  cases x with
  | seed y => simp only [front]; split_ifs <;> simp only [exec_bind, exec_pure]
  | start r v => exact absurd rfl (hx r v)
  | round => cases o <;> simp only [front, exec_bind, exec_pure]
  | fix =>
    cases o with
    | none => rfl
    | some r => simp only [front, exec_bind]; split_ifs <;> simp only [exec_bind, exec_pure]
  | look y => simp only [front]; split_ifs <;> simp only [exec_map, exec_pure]
  | phaseSeed π => simp only [front, exec_bind]; split_ifs <;> simp only [exec_map, exec_pure]
  | «seal» y => simp only [front, exec_map]
theorem front_stays (x : w.Call) {s r} (hs : s.1 = some r) (u : σ) : (exec h (front x s) u).1.2.1 = some r := by
  by_cases c : ∀ r v, x ≠ .start r v
  · exact (front_other c s u).trans hs
  · obtain ⟨r', v, rfl⟩ : ∃ r' v, x = .start r' v := by simpa using c
    exact (front_start r' v s u).elim (·.2.trans hs) fun a => nomatch hs.symm.trans a.2.2
end
/-- The inner calls that read no batch seed. -/
def Bare (u : w.Inner) : Prop := (∃ y, u = .seed y) ∨ (∃ r v a, u = .begin r v a) ∨
  (∃ j, u = .keys (.act (.corrupt j)) ∨ u = .keys (.act (.erase j))) ∨ (∃ π, u = .secret π) ∨ ∃ y, u = .seal y
theorem bare_same {u : w.Inner} (hu : Bare u) (sd τ) : host seeds pk ψ d (reseed e sd) u τ = H u τ := by
  rcases hu with ⟨y, rfl⟩ | ⟨r, v, a, rfl⟩ | ⟨j, rfl | rfl⟩ | ⟨π, rfl⟩ | ⟨y, rfl⟩ <;> rfl
/-- Before the start, and in the call start itself, nothing reads the batch seeds. -/
theorem blind {n} {σ : w.State} (hσ : σ.2.named = none) (x : w.Call) (sd) :
    exec (host seeds pk ψ d (reseed e sd)) (front x (none, n)) σ = exec H (front x (none, n)) σ := by
  have plain : ∀ {α} {q : w.Back α}, Only Bare q → ∀ τ,
      exec (host seeds pk ψ d (reseed e sd)) q τ = exec H q τ := fun hq τ => by
    obtain ⟨a, b⟩ := exec_rel (h := host seeds pk ψ d (reseed e sd)) (h' := H) (Rel := Eq) (fun u hu τ _ c => by
      subst c
      rw [bare_same hu]
      exact ⟨rfl, rfl⟩) hq (rfl : τ = τ)
    exact Prod.ext a b
  cases x with
  | seed y => refine plain ?_ σ; exact only_ite _ trivial ((only_call (.inl ⟨_, rfl⟩)).bind fun _ => trivial)
  | start r v =>
    refine plain ?_ σ
    exact only_ite _ trivial ((only_gather (fun _ => (only_call (.inl ⟨_, rfl⟩)).map _) _ _).bind fun _ =>
      only_ite _ trivial ((only_call (.inl ⟨_, rfl⟩)).bind fun _ => only_ite _ trivial
        ((only_forM _ fun _ _ => (only_call (.inl ⟨_, rfl⟩)).map _).bind fun _ =>
          (only_call (.inr (.inl ⟨_, _, _, rfl⟩))).bind fun _ => (only_follow (fun _ => .inl ⟨_, rfl⟩) (fun j =>
            ⟨.inr (.inr (.inl ⟨j, .inl rfl⟩)), .inr (.inr (.inl ⟨j, .inr rfl⟩))⟩) r).bind fun _ => trivial)))
  | look y =>
    simp only [front]
    split_ifs with c
    · rfl
    cases y <;> first | exact absurd rfl c | simp only [ask, exec_map, exec_call, host, KeysOpen.serve, hσ]
  | phaseSeed π =>
    refine plain ?_ σ
    exact (only_call (.inl ⟨_, rfl⟩)).bind fun _ =>
      only_ite _ ((only_call (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))).map _) trivial
  | «seal» y => refine plain ?_ σ; exact (only_call (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))).map _
  | round => simp only [front, exec_pure]
  | fix => simp only [front, exec_pure]
end Seed.EpochReal.World.Grow
