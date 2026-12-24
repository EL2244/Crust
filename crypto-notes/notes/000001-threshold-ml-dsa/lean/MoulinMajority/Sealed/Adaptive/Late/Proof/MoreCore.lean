import MoulinMajority.Sealed.Adaptive.Late.Proof.MoreMoves
import MoulinMajority.Sealed.Adaptive.Late.Proof.Redraw
/-! # The two simulators side by side, with late names -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More.Late
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {H : Story (Act.Reply (G := G)) IdealSigner.Call.Reply (List KeyState)} {b b₁ : Bool} {x : Act G}

/-- The machine that first takes the late names. -/
def lateMachine (ω : ℕ → Coins G) (P : Finset (Party G)) : Machine (Act.Reply (G := G)) IdealSigner.Call.Reply ((Stand G × Notes G) × Bool) :=
  fun x z => machine ω P x ((z.1.1.late x, z.1.2), z.2)
/-- For each run of the left simulator up to the fall of j there is a run of the right one. -/
def Core : Prop := ∀ (G : Setup) g (P : Finset (Party G)) j, G.Fit → j ∉ P → G.Bears (insert j P) → ∀ (ω : ℕ → Coins G) H z n l,
  Runs (box G g) (lateMachine ω (insert j P)) start H (((z, n), false), l) → z.fallen = P →
  n.coins.length ≤ G.maxRuns ∧ n.coins = (List.range n.coins.length).map ω ∧ ∃ ω' z' n', Runs (box G g) (lateMachine ω' P) start H (((z', n'), false), l) ∧
    z'.falls = z.falls ∧ patch P j (z', n') = (z, n) ∧ (∀ k, n.coins.length ≤ k → ω' k = ω k) ∧ ∀ k, coinLaw G (ω' k) = coinLaw G (ω k)

/-! ## The late names keep the relations -/
theorem redo_late [Bad] {ρ : Task G → Plan} {x : Move G} : redo (w.late ρ x) ω = (redo w ω).late ρ x := by
  have one (c : ℕ) (a : PrepRun G) : redoRun (w.late ρ x) ω (lateRun ρ x c a) = lateRun ρ x c (redoRun w ω a) := by
    have r := lateRun_renames (ρ := ρ) (x := x) (a := a) c
    rw [redoRun_congr (late_index _)]
    by_cases h : Drawn a
    · rw [Firm.same (.inl h.2.1) r]
      exact (Firm.same (.inl (by rw [redoRun_transcript]; exact h.2.1)) (lateRun_renames c)).symm
    · rw [show redoRun w ω a = a from if_neg h]
      exact if_neg (by rw [r.party, r.transcript]; exact h)
  have e : (redo (w.late ρ x) ω).runs = ((redo w ω).late ρ x).runs := List.ext_getElem? fun c => by
    rw [redo_get, late_get, late_get, redo_get]
    rcases w.runs[c]? with _ | a
    exacts [rfl, congrArg some (one c a)]
  rw [late_as_runs (w := redo w ω), ← late_runs, ← e]
  cases x <;> rfl
theorem told_late : Told (z.late x).w = Told z.w := by
  let _ := Bad.of z.fallen
  funext no t
  simp only [Told, late_w_committed]
  rw [late_w]
  refine propext (exists_congr fun I => and_congr_right' ⟨fun ⟨b, m, e⟩ => ?_, fun ⟨a, m, e⟩ => ?_⟩)
  · obtain ⟨a, m', r⟩ := late_mem_back m; exact ⟨a, m', by rwa [r.transcript, r.result] at e⟩
  · obtain ⟨b, m', r⟩ := late_mem (ρ := Task.plan) (x := naming x) m; exact ⟨b, m', by rwa [r.transcript, r.result]⟩
theorem sounds_late (fit : G.Fit) (h : z.Tidy) (hs : z.Sounds) : (z.late x).Sounds := by
  unfold Stand.Sounds at hs ⊢
  rw [late_fallen, late_w]
  let _ := Bad.of z.fallen
  intro b m kept
  obtain ⟨a, m', r⟩ := late_mem_back m
  rw [r.result] at kept
  rw [r.transcript]
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 kept
  refine (World.sound_congr fun i hi => ?_).2 (hs a m' kept)
  obtain ⟨u, M⟩ := h.tidy.locked (h.ok fit) m' hκ (Later.honest_old hi)
  exact holds_named M.mate (by have := M.long.1; have := M.past; omega)
theorem inv_late (fit : G.Fit) (h : Inv g P j ω z n l) : Inv g P j ω (z.late x) n l := by
  refine ⟨by rw [late_fallen]; exact h.sub, late_sane' h.sane, ⟨by rw [late_w_tables]; exact h.fed.coins, ?_, by rw [late_w_committed]; exact h.fed.zero,
    by rw [late_w_committed]; exact h.fed.length, by rw [told_late, late_w_committed, late_w_tables]; exact h.fed.moved⟩, h.signer, fun b hb => ?_,
    sounds_late fit h.sane.toTidy h.clean⟩
  · let _ := Bad.of z.fallen
    rw [late_w, redo_late, h.fed.redo]
  · have L := h.live b (by rwa [late_s] at hb)
    exact ⟨by rw [late_w_committed]; exact L.home, by rw [told_late]; exact L.wait, by rw [told_late]; exact L.ready⟩
theorem near_late (near : Near P j ω' tot z n z' n') : Near P j ω' tot (z.late x) n (z'.late x) n' := by
  refine ⟨by rw [late_falls, late_falls, near.falls], by rw [late_opened, late_opened, near.opened], ?_, by rw [late_w_tables]; exact near.notes, ?_⟩
  · let _ := Bad.of z.fallen
    rw [late_w, late_w, near.fallen, near.w, redo_late]
  · rw [late_s, late_s, near.s]
    congr 1; funext no i; simp only [gap, late_w_committed]
theorem toward_late (sub : z.fallen ⊆ P) (t : Toward g P zf nf (z.late x) n l) : Toward g P zf nf z n l :=
  ⟨(swells_late sub).trans t.grows, by have := t.moved; rwa [late_w_committed] at this⟩

/-! ## Runs -/
theorem goes_fallen {r} (h : Goes (box G g) (lateMachine ω D x ((z, n), b)) l τ (r, (z₁, n₁), b₁) l₁) : z.fallen ⊆ z₁.fallen ∧ (b₁ = false → b = false) := by
  have := Goes.fallen (z := z.late x) h
  rwa [late_fallen] at this
theorem runs_fallen {u u'} (h : Runs (box G g) (lateMachine ω D) u H u') : u.1.1.1.fallen ⊆ u'.1.1.1.fallen ∧ (u'.1.2 = false → u.1.2 = false) := by
  induction h with
  | nil => exact ⟨subset_rfl, id⟩
  | cons go _ ih => exact ⟨(goes_fallen go).1.trans ih.1, fun e => (goes_fallen go).2 (ih.2 e)⟩
theorem form_toward {x : Act G} {r : x.Reply} (fit : G.Fit) (h : Inv g P j ω z n l) (f : Form g P j ω z n l x r τ z₁ n₁ l₁)
    (t : Toward g P zf nf z₁ n₁ l₁) : Toward g P zf nf z n l := by
  let _ := Bad.of P
  cases f with
  | move go ok =>
    have gr := grows_step fit h.sane.toTidy h.sub go.steps
    have la := (move_inv fit h go ok).2
    refine ⟨(Swells.of gr).trans t.grows, fun no I hI y hy => ?_⟩
    obtain ⟨y₁, h₁, k₁, o₁, d₁⟩ := la.moved no I hI y hy
    have lt := (List.getElem?_eq_some_iff.1 hI).1
    have hI₁ : z₁.w.committed[no]? = some I := by
      obtain ⟨m, e⟩ : z.w.committed <+: z₁.w.committed := gr.passed
      rw [← e, List.getElem?_append_left lt]; exact hI
    obtain ⟨yf, hf, kf, of, df⟩ := t.moved no I hI₁ y₁ h₁
    refine ⟨yf, hf, kf.trans k₁, of.trans o₁, ?_⟩
    have := (df.mono (la.rises.levels lt)).add d₁
    rwa [sub_add_sub_cancel] at this
  | fall hi may => exact ⟨(Swells.of (grows_fall h.sane.toTidy h.sub hi)).trans t.grows, t.moved⟩
  | refused => exact t
theorem toward_refl : Toward g P z n z n l :=
  ⟨.refl _, fun _ _ _ y hy => ⟨y, hy, rfl, rfl, by rw [sub_self]; exact .zero⟩⟩
theorem runs_left (fit : G.Fit) (bears : G.Bears (insert j P)) {u u'} (h : Runs (box G g) (lateMachine ω (insert j P)) u H u')
    (flag : u'.1.2 = false) (sub : u'.1.1.1.fallen ⊆ P) (inv : Inv g P j ω u.1.1.1 u.1.1.2 u.2) :
    Inv g P j ω u'.1.1.1 u'.1.1.2 u'.2 ∧ Toward g P u'.1.1.1 u'.1.1.2 u.1.1.1 u.1.1.2 u.2 := by
  induction h with
  | nil => exact ⟨inv, toward_refl⟩
  | @cons u x r τ s l H u' go rest ih =>
    obtain ⟨⟨⟨z, n⟩, b⟩, l₀⟩ := u
    obtain ⟨⟨z₁, n₁⟩, b₁⟩ := s
    obtain rfl : b₁ = false := (runs_fallen rest).2 flag
    obtain rfl : b = false := (goes_fallen go).2 rfl
    have f := Goes.form (z := z.late x) go ((runs_fallen rest).1.trans sub)
    have := ih flag sub (f.inv fit bears (inv_late fit inv))
    exact ⟨this.1, toward_late inv.sub (form_toward fit (inv_late fit inv) f this.2)⟩
theorem form_twin {x r} (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z n l) (f : Form g P j ω z n l x r τ z₁ n₁ l₁)
    (t : Toward g P zf nf z₁ n₁ l₁) (near : Near P j ω' tot z n z' n') : ∃ z₁' n₁',
    Goes (box G g) (machine ω' P x ((z', n'), false)) l τ (r, (z₁', n₁'), false) l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' := by
  have fallen : z'.fallen = z.fallen := by rw [Stand.fallen, near.falls]; rfl
  have may (i) : z'.May i ↔ z.May i := by rw [Stand.May, fallen]; rfl
  have t₀ := form_toward goal.fit h f t
  cases f with
  | move go ok =>
    obtain ⟨z₁', n₁', go', near', ok'⟩ := move_twin goal h go ok t near
    refine ⟨z₁', n₁', goes_move.2 ⟨?_, by simpa using ok'⟩, near'⟩
    rwa [fallen, union_eq_right.2 h.sub]
  | @fall i hi m =>
    obtain ⟨e, near'⟩ := fall_twin goal h hi t₀ near
    refine ⟨_, _, goes_fall.2 ⟨rfl, rfl, by simpa using not_spoils (z := z') (z₁ := z'.without i) rfl, ?_⟩, near'⟩
    rw [if_pos ((may i).2 m), if_pos hi, ← e]
  | @refused i m =>
    refine ⟨z', n', goes_fall.2 ⟨rfl, rfl, by simpa using not_spoils (z := z') rfl, ?_⟩, near⟩
    rw [if_neg (mt (may i).1 m)]
theorem runs_twin (goal : Goal g P j ω ω' tot zf nf lf) {u u'} (h : Runs (box G g) (lateMachine ω (insert j P)) u H u') (e : u' = (((zf, nf), false), lf))
    (inv : Inv g P j ω u.1.1.1 u.1.1.2 u.2) (near : Near P j ω' tot u.1.1.1 u.1.1.2 z' n') :
    ∃ zf' nf', Runs (box G g) (lateMachine ω' P) (((z', n'), false), u.2) H (((zf', nf'), false), lf) ∧ Near P j ω' tot zf nf zf' nf' := by
  induction h generalizing z' n' with
  | nil => subst e; exact ⟨z', n', .nil _, near⟩
  | @cons u x r τ s l H u' go rest ih =>
    subst e
    obtain ⟨⟨⟨z, n⟩, b⟩, l₀⟩ := u
    obtain ⟨⟨z₁, n₁⟩, b₁⟩ := s
    obtain rfl : b₁ = false := (runs_fallen rest).2 rfl
    obtain rfl : b = false := (goes_fallen go).2 rfl
    have f := Goes.form (z := z.late x) go ((runs_fallen rest).1.trans goal.last.subset)
    have inv₀ := inv_late (x := x) goal.fit inv
    have inv₁ := f.inv goal.fit goal.bears inv₀
    obtain ⟨z₁', n₁', go', near'⟩ := form_twin goal inv₀ f (runs_left goal.fit goal.bears rest rfl goal.last.subset inv₁).2 (near_late near)
    obtain ⟨zf', nf', rest', last⟩ := ih rfl inv₁ near'
    exact ⟨zf', nf', .cons go' rest', last⟩
theorem core (patches : Patch.Patches) : Core := by
  intro G g P j fit out bears ω H z n l run last
  have inv := (runs_left fit bears run rfl last.subset inv_start).1
  obtain ⟨ω', pact, far, law, patched⟩ := finish patches fit out bears last inv
  obtain ⟨z', n', run', near⟩ := runs_twin ⟨fit, out, bears, last, inv, pact⟩ run rfl inv_start near_start
  have e : n.coins = _ := inv.fed.coins
  refine ⟨?_, by rw [e]; simp, ω', z', n', run', near.falls, patched z' n' near, far, law⟩
  let _ := Bad.of z.fallen
  have c := inv.sane.tidy.count
  rw [e, List.length_map, List.length_range]
  exact c.2.trans (List.countP_le_length.trans c.1)
end MoulinMajority.Adaptive.More.Late
