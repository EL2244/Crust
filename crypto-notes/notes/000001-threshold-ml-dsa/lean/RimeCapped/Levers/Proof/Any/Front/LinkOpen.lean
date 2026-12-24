import RimeCapped.Levers.Proof.Any.Front.LinkOpenTied
import RimeCapped.Proof.Basics
/-! # Any T of N: Open, in the middle game and at the front -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx lowPads)
open Levers.Front (found)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G}

/-- The front's join is that of the middle game, with the first attempts of the others. -/
theorem join_eq (T : Table D) (u : Rec G) (g : Dig) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (n : Fin G.ρ.T) (vw : Dig) (sd : Seed) :
    ∃ num : Party G → ℕ, ((joins t T u g S list n vw sd).isSome →
      ∀ l ∈ S.honest.erase u.i, ∃ v ∈ t.sessions, v.i = l ∧ v.stage = 2 ∧ v.vw = vw ∧ num l = ν.st v.run) ∧
    (do pure (← Front.mates (t.sessions.map (shadow t ν)) S u.i fun v => v.stage = 2 ∧ v.vw = vw,
      ← found n sd fun m x p => T.low g (S.at m) x = some ((list m).1, some p))) = (joins t T u g S list n vw sd).map (num, ·) := by
  obtain ⟨a, b⟩ := mates_at_open (t := t) (ν := ν) S u.i vw
  unfold joins
  split_ifs with q
  · obtain ⟨num, e, h⟩ := b q
    refine ⟨num, fun _ => h, ?_⟩
    rw [e]
    cases found n sd fun m x p => T.low g (S.at m) x = some ((list m).1, some p) <;> rfl
  · exact ⟨0, nofun, by rw [a q]; rfl⟩
theorem after_congr {β : Type} {A : Mat} {d d' : Front.Code D β} (e : d = d') (s : World D) (Φ : β → World D → ℝ≥0∞) :
    after A key d s Φ = after A key d' s Φ := e ▸ rfl
theorem after_same {A : Mat} (T : Table D) (vw : Dig) (k : Front.Shadow G → Front.Shadow G) (Φ : Unit → World D → ℝ≥0∞) :
    after A key (Front.mark D (fun v => v.stage = 2 ∧ v.vw = vw) k) (world T f c) Φ =
      Φ () (world T { f with sessions := f.sessions.map fun u => if u.stage = 2 ∧ u.vw = vw then k u else u } c) := by
  rw [after_mark]; congr!
theorem open_sim (hn : 1 ≤ G.ρ.ns) (hK : G.ρ.ns ≤ G.ρ.K) (h1 : 0 ≤ G.ρ.η * G.ρ.V0) (h2 : 0 ≤ G.ρ.η * G.ρ.VB) (hP : 0 ≤ G.ρ.P) (a : Rho × Mat)
    (L : Tied key ν t f c) (s : t.Fine) (T : Table D) (h : ℕ) (X : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) :
    Sim a.2 key (answer D a key (.open h X S list sums) (t, T)) (Front.answer D a (.open h X S list sums)) (world T f c) (Moved key) := by
  refine take_sim L s.2 T h 1 _ _ fun u g hu _ p hg F Φ hF => ?_
  have mu := List.mem_of_getElem? hu
  have no : F (none, T) ≤ Φ none (world T f c) := hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  simp only [Option.elim_some, Option.elim_none, «open», after_obind, after_lift, after_test, after_fresh, after_oget, after_odiscard,
    after_need, after_opure, Option.map_some]
  rw [show (world T f c).1.key = t.key from L.key₁]
  rcases hk : t.key with _ | k
  · simp only [Option.elim_none, mean_pure']; exact no
  simp only [Option.elim_some]
  rw [after_books, L.books]
  show _ ≤ (place S u.i).elim _ _
  rcases e : place S u.i with _ | n
  · simp only [Option.elim_none, mean_pure']; exact no
  have hn' := place_eq_some.1 e
  simp only [Option.elim_some]
  by_cases q : list n = (u.cm, u.cm') ∧ (t.books u.i).att + G.ρ.K ≤ G.ρ.Qa ∧ (t.books u.i).Holds G.ρ.ns
  swap; · rw [if_neg q, if_neg (by exact q), mean_pure']; exact no
  rw [if_pos q, if_pos (by exact q), mean_bind']
  obtain ⟨q0, q1, q2⟩ := q
  rw [Mirrors.look, viewOf, mean_run_bind]
  refine mean_mono _ fun r₀ _ => ?_
  rw [Mirrors.look]
  refine mean_mono _ fun (r : Dig × Table D) _ => ?_
  rw [mean_bind']
  refine mean_mono _ fun sd _ => ?_
  simp only [mean_bind', mean_pure']
  by_cases fit : t.OnView S list sums r.1
  swap
  · exact mean_le _ fun y _ => mean_le _ fun keys _ => le_after _ _ fun _ _ => le_after _ _ fun b _ => by
      have bad := Stepped.free hF (v := sd) (t' := (opened a t r.2 h u g (a, k) X S list sums n r.1 sd y keys).1)
        (fun z => fit (.of_sound s.2.shape hu p rfl z.1)) (opened a t r.2 h u g (a, k) X S list sums n r.1 sd y keys).2
      cases every b
      · exact bad _ _
      · simp only [Option.elim_some]
        exact le_after _ _ fun _ _ => le_after _ _ fun _ _ => le_after _ _ fun _ _ => bad _ _
  have hi : u.i ∈ S.honest := mem_sdiff.2 ⟨hn' ▸ Signers.at_mem S n, (s.2.well u mu).honest⟩
  have nx := L.next u.i
  obtain ⟨num, hnum, ej⟩ := join_eq (t := t) (ν := ν) r.2 u g S list n r.1 sd
  rw [← L.shadows] at ej
  have ej' : (do pure (← Front.mates (world r.2 f c).1.sessions S (shadow t ν u).i fun v => v.stage = 2 ∧ v.vw = r.1,
      ← found n sd fun m x p => (world r.2 f c).1.table (.low g (S.at m) x) = some ((list m).1, some p))) = _ := ej
  rw [ej']
  generalize ho : joins t r.2 u g S list n r.1 sd = o at hnum
  rw [show (shadow t ν u).i = u.i from rfl, after_slots _ _ h1 h2 hP (s.2.well u mu).honest (by rw [L.books]; omega) (L.books ▸ q2)]
  let o' := o.map fun w => (num, fun j => low (sums j) - low (u.sent j) - ∑ m, (w m).2 j, G.ρ.offsets (a, k) X)
  refine le_of_le_of_eq (after_draws r.2 f (S := S) (b := (t.books u.i).att) (ℓ := fun j => (t.books u.i).next + j % G.ρ.ns) (o := o') hi
    (L.key₂ ▸ s.2.keyed (by simp [hg])) (by simp [Books.opened, L.books]) q1 (fun j => ?_) (fun x hx l hl j => ?_) _ _
    fun y keys log d => ?_) (after_congr ?_ _ _)
  rotate_right
  · cases o <;> rfl
  · have := Nat.mod_lt j.val hn
    simp only [update_self, Books.opened, L.books, mem_union, mem_Ico]; omega
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨v, hv, a1, a2, a3, a4⟩ := hnum (by simp [hw]) l hl
    have p2 : v.passed = 2 := by rcases (s.2.well v hv).stage with z | z <;> omega
    obtain ⟨st, b1, b2⟩ := L.attempts v hv p2.ge j
    have nm : (l, num l + j.val) = ν.of v j := by simp only [Names.of, a1, a4]
    refine ⟨_, (congrArg c.log.attempts nm).trans b2, b1.1 p2, ?_⟩
    simp [attempt, a3, fit.unjoined s hu p hn' q0]
  obtain ⟨ν', tied⟩ := tied_opened s hu p hn' q0 fit L hK a r.2 g sd y keys ho hnum d
  refine (hF _ _ _ (.inr ⟨sd, _, rfl, .inr ⟨{ shadow t ν u with
    passed := 2, first := (t.books u.i).next, start := (t.books u.i).att, S := S, list := list, sums := sums, vw := r.1, last := r.1,
    pk := (a, k), file := X, seeds := o.map fun w m => (w m).1 }, ν', { f with sessions := f.sessions.map fun s =>
      if s.stage = 2 ∧ s.vw = r.1 then { s with seeds := o.map fun w m => (w m).1 } else s }, _, rfl, rfl, tied⟩⟩)).trans_eq ?_
  simp only [every_some, Option.elim_some, after_write, opened, ho, update_self, update_idem]
  rcases o with _ | w
  · simp only [Option.map_none, Option.elim_none]
    rw [Mirrors.each fun _ => Mirrors.pure (), each_pure, mean_run_pure, after_same]; rfl
  · simp only [Option.map_some, Option.elim_some]
    rw [after_writes _ _ _ (fun j => .order r.1 (fun m => (w m).1) j) keys, after_same]; rfl
end RimeCapped.Levers.Any.Middle
