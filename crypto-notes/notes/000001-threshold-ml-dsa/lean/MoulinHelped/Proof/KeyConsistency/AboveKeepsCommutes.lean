import MoulinHelped.Proof.KeyConsistency.AboveKeepsAll
import MoulinHelped.Proof.KeyConsistency.AboveRevealShift
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (g : Oracles)
namespace Key.KP

theorem map_on {α β : Type} (p : PMF α) {f f' : α → β} (h : ∀ a ∈ p.support, f a = f' a) : p.map f = p.map f' := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
    simp [ha]

theorem shift_zero (z : Upst G) (n : ℕ → Omega) (no : ℕ) (hn : n (z.keyNo no) = 0) : z.shift n no = 0 := by
  funext j
  by_contra hne
  obtain ⟨I, v, ρ, hp, hI, hpd⟩ := shift_open z n no j hne
  apply hne
  have e : ofP (nth (0 : Omega)) = 0 := by funext i; simp [ofP, nth]
  simp [Upst.shift, hp, hI, hpd, hn, e]

theorem index_nodup {w : World G} (hs : w.Sane Task.plan) {i j : ℕ} {I : SessionId G} {v v' : Party G → OutputShares}
    (hi : w.committed[i]? = some (I, v)) (hj : w.committed[j]? = some (I, v')) : i = j := by
  have nd := hs.toTidy.passed.1
  have hi' : (w.committed.map (·.1))[i]? = some I := by simp [hi]
  have hj' : (w.committed.map (·.1))[j]? = some I := by simp [hj]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with l | l
  · exact List.nodup_iff_getElem?_ne_getElem?.1 nd i j l (List.getElem?_eq_some_iff.1 hj').1 (hi'.trans hj'.symm)
  · exact List.nodup_iff_getElem?_ne_getElem?.1 nd j i l (List.getElem?_eq_some_iff.1 hi').1 (hj'.trans hi'.symm)

theorem changed_revealed {y : OnlineMove G} {z : Upst G} {m : ℕ} (h : RevealsAt g (.online y) z m) : Changed g (.online y) z m := by
  obtain ⟨nl, r, hr, no, I, v, hp, hk, hm, ht⟩ := h
  obtain ⟨w, s, b⟩ := z
  have e0 := step_after_eq g World.ideal0 y w s b
  have e1 := step_after_eq g World.ideal y w s b
  have hr' : r ∈ (upStep g (.online y) (w, s, b)).support := by
    change r ∈ (step Task.plan (modeAt g World.ideal) (.online y) (w, s, b)).support
    change r ∈ (step Task.plan (modeAt g World.ideal0) (.online y) (w, s, b)).support at hr
    rw [e1]; rw [e0] at hr; exact hr
  obtain ⟨hw, -, -⟩ := after_step (g := g) World.ideal y w ((s, b) : State G × Bool) r hr'
  have hp' : w.committed[no]? = some (I, v) := hw ▸ hp
  have hk' : Upst.keyNo (w, s, b) no = m := by rw [← hk]; simp only [Upst.keyNo, hw]
  have hn : s.firstTag I = none := by
    cases e : s.firstTag I with
    | none => rfl
    | some d => exact absurd ⟨no, I, v, hp', hk', hm, by simp [e]⟩ nl
  refine ⟨r, hr', no, .inl ⟨hk', ⟨⟨I, v, hp', hm⟩, fun I' v' e => ?_⟩, ?_⟩⟩
  · rw [hp'] at e; cases e; exact hn
  · rintro ⟨-, hpd⟩
    have := hpd I v hp
    rw [this] at ht
    simp at ht
theorem moving_calm {z : Upst G} (n : ℕ → Omega) (lf : z.LateFacts) (hs : z.1.Sane Task.plan) {no : ℕ} {I : SessionId G}
    {v : Party G → OutputShares} (hp : z.1.committed[no]? = some (I, v)) (hn : n (z.keyNo no) = 0) (a0 : OnlineRun G)
    (ha : a0 ∈ z.2.1.runs) (r' : Broadcast G) (hD : (⟨a0.transcript.task, r' :: a0.transcript.past⟩ : Transcript G).sid = some I) :
    z.shift n a0.own.1 a0.party = 0 := by
  by_contra hne
  obtain ⟨I', v', ρ, hp', hI', hpd⟩ := shift_open z n a0.own.1 a0.party hne
  obtain ⟨hrid, -, -⟩ := lf.ready a0.own.1 I' v' hp' (by rw [hI']) hpd a0 ha rfl
  rw [rid_cons a0.transcript r' I' hrid] at hD
  cases hD
  have := index_nodup hs hp hp'
  subst this
  exact hne (by rw [shift_zero z n _ hn]; rfl)

theorem reveal_commutes (wl : WellLate) (ok : G.Ok) (x : Move G) (z : Upst G) (a n : ℕ → Omega) (m : ℕ)
    (hz : Upst.Inv g z) (hl : z.2.2 = false) (h : RevealsAt g x z m) (hn : ∀ m', Changed g x z m' → n m' = 0) :
    upStep g x ((z.plant a).plant n) = (upStep g x (z.plant a)).map fun r => (r.1, r.2.plant n) := by
  obtain ⟨y, rfl⟩ := reveal_after (g := g) hz hl h
  have hm0 : n m = 0 := hn m (changed_revealed g h)
  have cl : z.Clauses g := hz.2.2.resolve_left (by simp [hl])
  have lf := wl G g z ok cl
  obtain ⟨no, I, v, hp, hk, hmk, hft, D, hD, hDr⟩ := revealed_rid (g := g) h
  have hk0 : n (z.keyNo no) = 0 := by rw [hk]; exact hm0
  have hψ : (z.plant a).shift n = z.shift n := shift_plant z a n
  have pick : ∀ (c : ℕ) (a' : OnlineRun G), (z.plant a).2.1.runs[c]? = some a' →
      ∃ a0 : OnlineRun G, z.2.1.runs[c]? = some a0 ∧ a'.own.1 = a0.own.1 ∧ a'.party = a0.party := by
    intro c a' ha'
    simp only [Upst.plant, List.getElem?_map] at ha'
    obtain ⟨a0, h0, rfl⟩ := Option.map_eq_some_iff.1 ha'
    exact ⟨a0, h0, rfl, rfl⟩
  have hq : ∀ c r p, y = .next c r p → ∀ a' ∈ (z.plant a).2.1.runs[c]?, (z.plant a).shift n a'.own.1 a'.party ≠ 0 →
      ∀ k, a'.take (z.plant a).2.1.tags (fun _ => False) r p ≠ some (.inr k) := by
    intro c r p e a' ha' hne
    exfalso
    subst e
    rw [hψ] at hne
    obtain ⟨a0, h0, eo, es⟩ := pick c a' ha'
    rw [eo, es] at hne
    have hD' : newDig z.2.1 (.next c r p) = some ⟨a0.transcript.task, r :: a0.transcript.past⟩ := by simp [newDig, h0]
    rw [hD] at hD'
    cases hD'
    exact hne (moving_calm n lf hz.1 hp hk0 a0 (List.mem_of_getElem? h0) r hDr)
  have hw : ∀ c ts msg, y = .sign c ts msg → ∀ a' ∈ (z.plant a).2.1.runs[c]?, (z.plant a).shift n a'.own.1 a'.party ≠ 0 →
      ∀ pool, a'.result ≠ some (some pool) := by
    intro c ts msg e a' ha' hne
    exfalso
    subst e
    rw [hψ] at hne
    obtain ⟨a0, h0, eo, es⟩ := pick c a' ha'
    rw [eo, es] at hne
    have hD' : newDig z.2.1 (.sign c ts msg) = some ⟨a0.transcript.task, { request := (ts, msg) } :: a0.transcript.past⟩ := by simp [newDig, h0]
    rw [hD] at hD'
    cases hD'
    exact hne (moving_calm n lf hz.1 hp hk0 a0 (List.mem_of_getElem? h0) _ hDr)
  have hb : ∀ c ts msg x', y = .fastSign c ts msg x' → ∀ a' ∈ (z.plant a).2.1.runs[c]?,
      (z.plant a).shift n a'.own.1 a'.party ≠ 0 → ∀ pool, a'.result ≠ some (some pool) := by
    intro c ts msg x' e
    subst e
    simp [newDig] at hD
  have ho : ∀ c r x', y = .fastNext c r x' → ∀ a' ∈ (z.plant a).2.1.runs[c]?, (z.plant a).shift n a'.own.1 a'.party ≠ 0 →
      (z.plant a).2.1.fast.waits.lookup c = none := by
    intro c r x' e
    subst e
    simp [newDig] at hD
  rw [plant_eq_addAt (z.plant a) n]
  show step Task.plan (modeAt g World.ideal) (.online y) (((z.plant a).1).addPassed ((z.plant a).shift n),
    ((z.plant a).2.1).addKeep ((z.plant a).shift n), (z.plant a).2.2) = _
  rw [after_addAt ((z.plant a).shift n) g World.ideal y (z.plant a).1 (z.plant a).2.1 (z.plant a).2.2 hq hw hb ho]
  refine map_on _ fun r hr => ?_
  have hs := reveal_shift (g := g) (.online y) z a n m hz hl h hm0 r hr
  rw [plant_eq_addAt r.2 n, hs]
  rfl

end Key.KP
end MoulinHelped
