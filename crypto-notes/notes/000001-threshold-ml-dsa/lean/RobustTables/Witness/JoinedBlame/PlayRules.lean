import RobustTables.Witness.JoinedBlame.Play
import RobustTables.Witness.Joined.FrameMoves
import RobustTables.Witness.Run.Beside
import RobustTables.Proof.RunPasses
import RobustTables.Proof.Joined.ClearedOf

/-! # Blame with joined accounts: rules for playing the code of the clerk -/
noncomputable section
namespace RobustTables.Witness.Knitted.Clerk
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (Net Dossier ending noted fails Adds Gathers)
open RobustTables.Knitting (Fns Hid)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}

variable (J C) in
/-- Cheaters that name zeros, answer nothing and make no call. -/
@[reducible] def mute : J.Cheats C := ⟨Unit, (), fun w _ => pure (match w with
  | .word (.cover _) => 0 | .word (.pool _) => 0 | .word (.name _) => ({}, 0) | .word (.settle ..) => none | .word (.hear ..) => () | .word (.round ..) => fun _ => none
  | .word (.notice ..) => () | .word (.account ..) => fun _ => none | .word (.pair ..) => ()
  | .fix => (({}, 0, 0), Run.blankKnown J.R) | .offer _ => (Run.blankOffer J.R, [])
  | .say .. => fun _ => none | .commit .. => fun _ => none | .reveal .. => fun _ => none | .prove .. => fun _ => none | .answer .. => fun _ => none
  | .sign .. => fun _ => none | .point .. => fun _ => none, ())⟩

variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (t : J.Streams C) in
/-- From each state that meets `pre`, each end of the code meets `post`. Both read the game below alone. -/
def Goes (pre : Run.World J.R C → Prop) (c : J.Player C α) (post : α → Run.World J.R C → Prop) : Prop :=
  ∀ u b, pre (outOf u.1) → Ends U w Q key g t (fun a u' _ => post a (outOf u'.1)) c u b
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {pre : Run.World J.R C → Prop} {mid : α → Run.World J.R C → Prop}
  {post : β → Run.World J.R C → Prop}
namespace Goes
theorem pure {a : β} (h : ∀ v, pre v → post a v) : Goes U w Q key g t pre (pure a) post := fun _ _ e => ends_pure (h _ e)
theorem bind {c : J.Player C α} {f : α → J.Player C β} (h : Goes U w Q key g t pre c mid) (k : ∀ a, Goes U w Q key g t (mid a) (f a) post) :
    Goes U w Q key g t pre (c >>= f) post := fun u b e => ends_then (h u b e) fun a u b e => k a u b e
theorem map {c : J.Player C α} {f : α → β} (h : Goes U w Q key g t pre c fun a => post (f a)) : Goes U w Q key g t pre (f <$> c) post := fun u b e => ends_map (h u b e)
theorem mono {c : J.Player C β} {pre' post'} (h : Goes U w Q key g t pre c post) (a : ∀ v, pre' v → pre v) (k : ∀ x v, post x v → post' x v) :
    Goes U w Q key g t pre' c post' := fun u b e => (h u b (a _ e)).mono fun _ _ _ => k _ _
theorem fact {c : J.Player C β} (h : ∀ v, pre v → Goes U w Q key g t (· = v) c post) : Goes U w Q key g t pre c post := fun u b e => h _ e u b rfl
/-- A step of a run, by the rules for scripts on the run. -/
theorem step {x : J.R.Turn C} {post : Option x.Reply → Run.World J.R C → Prop}
    (h : ∀ v, pre v → Run.Ends {} U Q key (fixedOf w g) (fun a => post (some a)) (Run.turn x) v) : Goes U w Q key g t pre (turn x) post :=
  fun ⟨s, _, _⟩ _ e => on_turn (h (outOf s) e)
/-- A call on the chain or the hash of tallies. -/
theorem ask {z : J.R.Extra C} (h : ∀ v, pre v → ∀ b x, z = .inl (.name (b, x)) → v.1.2.1.offers b ≠ none) :
    Goes U w Q key g t pre (Knit.chain z) fun a v => a = (fixedOf w g).g z ∧ pre v :=
  map (step fun ⟨⟨_, _, _⟩, _⟩ e => Run.on_ask (h _ e) ⟨rfl, e⟩)
/-- A loop over numbered parties, where each step changes what belongs to its party alone. -/
theorem each {τ : Type} (π : Run.World J.R C → p.Party → τ) {I : Run.World J.R C → Prop} {A : p.Party → τ → Prop} {B : p.Party → β → τ → Prop} {n : ℕ} {e : Fin n → p.Party}
    (inj : Injective e) {f : Fin n → J.Player C β}
    (h : ∀ i v, I v → A (e i) (π v (e i)) → Goes U w Q key g t (· = v) (f i) fun x v' => I v' ∧ B (e i) x (π v' (e i)) ∧ ∀ l ≠ e i, π v' l = π v l) (v₀) :
    Goes U w Q key g t (fun v => v = v₀ ∧ I v ∧ ∀ i, A (e i) (π v (e i))) (each n f) fun x v' => I v' ∧ (∀ i, B (e i) (x i) (π v' (e i))) ∧ ∀ l, (∀ i, e i ≠ l) → π v' l = π v₀ l := by
  induction n generalizing v₀ with
  | zero => exact pure fun v k => ⟨k.2.1, fun i => i.elim0, fun _ _ => by rw [k.1]⟩
  | succ n ih =>
    refine fact ?_
    rintro v ⟨rfl, i₀, a₀⟩
    refine bind (c := f 0) (h 0 v i₀ (a₀ 0)) fun x => fact fun v₁ ⟨i₁, b₁, s₁⟩ => ?_
    have ne (i : Fin n) : e i.succ ≠ e 0 := fun c => Fin.succ_ne_zero i (inj c)
    refine map ((ih (e := fun i => e i.succ) (inj.comp (Fin.succ_injective n)) (fun i => h i.succ) v₁).mono
      (fun _ k => ⟨k, k ▸ i₁, fun i => by rw [k, s₁ _ (ne i)]; exact a₀ _⟩) fun y v₂ k => ⟨k.1, Fin.cases ((k.2.2 _ ne).symm ▸ b₁) k.2.1, fun l hl => ?_⟩)
    · rw [k.2.2 l fun i => hl _, s₁ l (hl 0).symm]
/-- A round beside cheaters that give fixed answers. -/
theorem gather {τ : Type} (π : Run.World J.R C → p.Party → τ) {I : Run.World J.R C → Prop} {A : p.Party → τ → Prop} {B : p.Party → Option β → τ → Prop} {S : Finset p.Party}
    {f : p.Party → J.Player C (Option β)} {Z : J.Cheats C} {k c} {N : J.Net Z.σ} (hk : ∀ a, k a = Pure.pure (c, N))
    (h : ∀ j ∈ S \ C, ∀ v, I v → A j (π v j) → Goes U w Q key g t (· = v) (f j) fun x v' => I v' ∧ B j x (π v' j) ∧ ∀ l ≠ j, π v' l = π v l) :
    Goes U w Q key g t (fun v => I v ∧ ∀ j ∈ S \ C, A j (π v j)) (Knit.gather Z S f k) fun r v' =>
      r.2 = N ∧ I v' ∧ (∀ j ∈ S \ C, B j (r.1 j) (π v' j)) ∧ ∀ j ∈ S ∩ C, r.1 j = c j := by
  refine fact fun v₀ k₀ => bind ((each π (I := I) (A := fun j o => j ∈ S \ C → A j o) (B := fun j x o => j ∈ S \ C → B j x o) (e := id) injective_id
    (f := fun j => if j ∈ S \ C then f j else Pure.pure none) (fun j v i a => ?_) v₀).mono (fun _ e => ⟨e, e ▸ k₀.1, fun j => e ▸ k₀.2 j⟩) fun _ _ => id) fun a => ?_
  · dsimp only [id]
    split_ifs with c
    · exact (h j c v i (a c)).mono (fun _ => id) fun _ _ e => ⟨e.1, fun _ => e.2.1, e.2.2⟩
    · exact pure fun _ e => ⟨e ▸ i, fun d => (c d).elim, fun _ _ => by rw [e]⟩
  · rw [hk, pure_bind]
    refine pure fun v e => ⟨rfl, e.1, fun j hj => ?_, fun j hj => if_pos hj⟩
    have : j ∉ S ∩ C := fun c => (mem_sdiff.1 hj).2 (mem_inter.1 c).2
    dsimp only
    rw [if_neg this]; exact e.2.1 j hj
/-- A loop over a list of parties. -/
theorem forM {I : List p.Party → Run.World J.R C → Prop} {f : p.Party → J.Player C Unit} (h : ∀ j l, Goes U w Q key g t (I (j :: l)) (f j) fun _ => I l) (l : List p.Party) :
    Goes U w Q key g t (I l) (l.forM f) fun _ => I [] := by
  induction l with
  | nil => exact pure fun _ => id
  | cons j l ih => exact bind (h j l) fun _ => ih
end Goes

/-- The reply of the clerk to true messages of round 1 is true, for each rule of reading. With no fold, true entries then sum to zero. -/
theorem flat_passes {ε : ℝ} (fine : X.Fine C U.1 ε) (ok : J.R.Ok) {n : Name} (flat : J.R.blocks n = none) {K : Finset Name} (hK : K ⊆ (X.attempts n).toFinset) {G : J.R.Ground}
    {s : (J.R.words C).Table} {d : J.R.Dg} {m : p.Party → J.R.Msg} (hm : ∀ j ∈ X.crew n, m j = Run.message C U G n s ⟨d, d, []⟩ j) (a : J.R.Dg × J.R.Coins) :
    let y := replyTo n K ⟨d, d, []⟩ m; let v : J.R.Sight := ⟨d, a.1, [] ++ [(y, a.2)]⟩
    (⟨d, d, []⟩ : J.R.Sight).Takes n y ∧ (¬ ∃ x, y = .level x) ∧ v.first.2 = K ∧ (∀ x ∈ X.attempts n, v.first.1 x = Run.trueReply G.under x) ∧
      ∀ t : (J.R.tallying C).Table, ∑ j ∈ X.crew n, Run.entered C U G n t v j () = 0 := by
  intro y v
  have e : y = .first (Reader.read (J := J) n m) K := if_pos rfl
  have due : (⟨d, d, []⟩ : J.R.Sight).Takes n y := by rw [e]; exact ⟨rfl, hK⟩
  have right : (⟨d, d, []⟩ : J.R.Sight).TrueAt U.1 G n y := Knots.trueAt_of (J := J.toJoint) (C := C) (U := U) (w := s) (G := G) (m := m) fine.ok ok (Reader.covers (J := J) n)
    (fun j hj B _ => by rw [hm j hj]; rfl) (fun j hj x _ => by rw [hm j hj]; rfl) due (by rw [e]; exact Reader.gathers (J := J) n _ m K)
  have all : v.AllTrue U.1 G n := fun i hi => by
    obtain rfl : i = 0 := by simpa [v] using hi
    exact ⟨by rw [show v.said[0].1 = y from rfl, e]; exact ⟨rfl, hK⟩, (Rowing.trueAt_last (u := ⟨d, d, []⟩) a.1 y).2 right⟩
  have run := runPasses p X J.R C U ε G n v fine ok
  refine ⟨due, by rw [e]; nofun, by simp only [v, e]; rfl, fun x hx => ?_, fun t => ?_⟩
  · obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew n) by have := Passes.wide fine.ok U.2 (b := n); omega)
    have back (y : Short) : X.R.pr₁ (X.R.up₁ y) = y := by simpa [fine.ok.rings.linear.2.1] using fine.ok.rings.linear.1 y 1
    rw [e] at right
    simp only [v, e]
    funext c
    have k := congrArg X.R.pr₁ ((right x hx c).trans (Passes.true_first fine.ok.rings ok.twice (ok.layout n) U.2 j₀ hx c))
    rw [back, back] at k
    exact k
  obtain ⟨β, r, k⟩ := Run.entered_eq (C := C) (U := U) (G := G) (b := n) t v
  simp only [k]
  exact run.2 (by simp [v, Course.Sight.rounds, flat]) all β r

end RobustTables.Witness.Knitted.Clerk
