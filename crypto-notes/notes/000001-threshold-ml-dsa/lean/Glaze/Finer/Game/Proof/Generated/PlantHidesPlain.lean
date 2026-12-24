import Glaze.Finer.Game.Proof.Generated.PlantHidesTie
import Glaze.Finer.Game.Proof.Generated.PlantWritesPlain
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesPlain` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: public calls, and operations that read no seed -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {ω : Names Γ.ρ}
  {A : Set (Entries Γ.ρ × Slot Γ.ρ)} {K : Set (Slot Γ.ρ × B32)} {c : Core Γ.ρ} {p : Side Γ.ρ}

/-! ## Oracles -/
theorem follows_hash (z) : Follows test C n Qr R₀ (.hash z) := fun _ _ ω A K m u _ h =>
  (Tracks.both (L := Both (Close C R₀ ω A K)) (f := (·, m)) (f' := (·, u)) (call z) fun _ => ⟨rfl, h⟩).map fun _ _ e => e
theorem follows_act_ora (i run z) : Follows test C n Qr R₀ (.act i run (.ora z)) := fun _ _ _ _ _ _ _ al h =>
  (h.read' (z := z) (by have := al.2; cases z <;> first | rfl | simp at this)).map fun _ _ e => e
theorem step_ora (z) : Step test C n Qr R₀ (.ora z) := by
  rcases k : key C z with _ | k₀
  · exact Follows.step fun _ _ _ _ _ _ _ _ h => (h.read' k).map fun _ _ e => e
  intro R σ H X q F F' ahead _ u h ν _ good flat
  refine step_le' (fun ω => ∃ v, (v, k₀.1) ∈ act C (core u) ∧ ω (v, k₀.1) = k₀.2) (insert k₀ (asked C (core u))) ahead
    (P := fun _ => go test C 2 X (.ora z)) (fun ω m near ok => ?_) flat (pay_read flat good.views_le k₀)
  refine ((near.close good (Set.subset_insert ..)).read (z := z) (fun v ⟨s, a, e⟩ => ?_) fun x e => ?_).map fun _ _ e => ⟨e, trivial⟩
  · obtain rfl := Option.some.inj (k.symm.trans e)
    exact ok ⟨v, a, rfl⟩
  · exact .inl (Option.some.inj (e.symm.trans k))

/-! ## Resources -/
/-- A corrupt dealer sends a seed that is not hidden. -/
theorem Tie.send (h : Tie C R₀ ω A K c p) {U : PieceSet Γ.ρ} (o : ¬ C ⊆ U.1) (v l s) :
    Tie C R₀ ω A K { c with mail := update c.mail (v, U, l) (some s) } { p with mail := update p.mail (v, U, l) (some s) } := by
  have g := h.good
  have far {w U' l'} (a : C ⊆ U'.1) : update c.mail (v, U, l) (some s) (w, U', l') = c.mail (w, U', l') :=
    update_of_ne (fun e => by cases e; exact o a) ..
  refine ⟨h.tabs.frame rfl (fun v z b => by cases z <;> exact b) fun z a b => by cases z <;> exact b,
    ⟨fun w U' l' => ?_, h.holds.got, h.holds.opened, h.holds.seeds⟩,
    ⟨g.tosses, g.owner, fun w i s' e => ?_, fun w U' l' x a e => ?_, g.opened, g.numbered, g.hidden, g.pieces, g.noises, g.pairs⟩, h.act, h.asked⟩
  · show update p.mail (v, U, l) (some s) (w, U', l') = (update c.mail (v, U, l) (some s) (w, U', l')).map _
    by_cases e : (w, U', l') = (v, U, l)
    · cases e; simp only [update_self, Option.map_some, if_neg o]
    · simp only [update_of_ne e, h.holds.mail]
  · obtain ⟨a, b, d, f⟩ := g.got w i s' e
    exact ⟨a, b, d, fun U' x y => (f U' x y).trans (far x).symm⟩
  · obtain ⟨b, d, f⟩ := g.mail w U' l' x a ((far a).symm.trans e)
    exact ⟨b, d, fun l'' x' e' => f l'' x' ((far a).symm.trans e')⟩
theorem follows_ask (c x) : Follows test C n Qr R₀ (.ask c x) := by
  intro R X ω A K m u al h
  obtain ⟨p, rfl, t⟩ := id h
  have calm (hx : Calm x) : Tracks (Both (Close C R₀ ω A K)) (go test C 2 X (.ask c x) (lower u p)) (go test C 3 X (.ask c x) u) :=
    (ask_lower u p c hx).map fun _ _ ⟨a, b, e⟩ => ⟨a, p, b, e ▸ t⟩
  cases x with
  | send v U l s =>
    by_cases e : ∃ i ∈ c, Deals i U
    · have o : ¬ C ⊆ U.1 := let ⟨i, a, b⟩ := e; fun x => dealer_not_mem b (x (al.1 i a))
      simp only [go, answer, Mach.ask, board, if_pos e]
      exact .pure ⟨rfl, _, rfl, t.send o v l s⟩
    · simp only [go, answer, Mach.ask, board, if_neg e]
      exact .pure ⟨rfl, h⟩
  | read v U =>
    refine .pure ⟨?_, h⟩
    rcases c with _ | i
    · rfl
    · refine (t.holds.mail v U i).trans ?_
      show _ = (core u).mail (v, U, i)
      rcases e : (core u).mail (v, U, i) with _ | s
      · rfl
      · exact congrArg some (if_neg fun a => (t.good.mail v U i s a e).1 (a (al.1 i rfl)))
  | _ => exact calm trivial

/-! ## Operations that read no seed -/
/-- The operations that neither read nor write seeds, and that ask no oracle of key generation. -/
def Coded : Op₅ Γ → Prop | .sign _ | .check .. | .test _ | .load _ | .session .. => True | _ => False
namespace Plain
def loud : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Bool
  | .inl (.inr _) | .inr (.send ..) | .inr (.read ..) => true | _ => false
theorem quiet (i run) (x : Op₅ Γ) (h : Coded x) (s) : (operate₅ test i run x s).Calls loud 0 := by
  cases x with
  | sign | check => exact .map (.call_zero rfl 0)
  | test | load => exact .pure ..
  | session x y =>
    simp only [operate₅]
    cases s.2 x
    · exact .pure ..
    · refine .map (Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun z => ?_) (.none _ 0))
      cases z
      exacts [.call_zero rfl _, .call_zero rfl _]
  | _ => exact h.elim
theorem unseeded (i run) (x : Op₅ Γ) (h : Coded x) (s : Secrets Γ.ρ) (S L) : operate₅ test i run x ({ s with seeds := S }, L) =
    (fun r => (r.1, { r.2.1 with seeds := S }, r.2.2)) <$> operate₅ test i run x (s, L) := by
  cases x with
  | sign | check | test | load => rfl
  | session x y =>
    simp only [operate₅]
    cases L x
    · rfl
    · simp only [Option.elim_some, Functor.map_map]
  | _ => exact h.elim
theorem kept (i run) (x : Op₅ Γ) (h : Coded x) (s L) : Leaves (fun r => r.2.1 = s) (operate₅ test i run x (s, L)) := by
  have := Writing.Plain.post (test := test) i run x (by cases x <;> first | trivial | exact h.elim) s L
  cases x <;> first | exact this | exact h.elim
theorem low_quiet (i v) (c : Core Γ.ρ) (p) (y) (h : ¬ loud y) (m u : Mach Γ R) (e : m = lower u p ∧ core u = c) :
    Tracks (Both fun m u => m = lower u p ∧ core u = c) (low C 2 i v y m) (low C 3 i v y u) := by
  obtain ⟨rfl, rfl⟩ := e
  rcases y with (z | z) | x
  · exact .both (call z) fun _ => ⟨rfl, rfl, rfl⟩
  · exact (h rfl).elim
  · exact ask_lower u p (some i) (by cases x <;> first | trivial | exact h rfl)
theorem byCode_lower (i run v) (x : Op₅ Γ) (h : Coded x) (u : Mach Γ R) (p) : Tracks (fun r r' => r.1 = r'.1 ∧ r.2 = lower r'.2 p ∧ core r'.2 = core u)
    (byCode test C 2 i run v x (lower u p)) (byCode test C 3 i run v x u) := by
  have e := unseeded (test := test) i run x h (u.secrets (i, run)) (p.seeds (i, run)) (u.keys i)
  have runs := (Runs.quiet (low_quiet (C := C) i v (core u) p) (quiet (test := test) i run x h (u.secrets (i, run), u.keys i)) _ u ⟨rfl, rfl⟩).leaves
    (Writing.leaves_serve (I := fun _ => True) (fun _ _ _ => Writing.leaves_all _ fun _ => trivial) (kept i run x h _ _) trivial)
  unfold byCode
  rw [show operate₅ test i run x ((lower u p).secrets (i, run), (lower u p).keys i) = _ from e, serve_map, Functor.map_map]
  refine runs.map ?_
  rintro ⟨a, m'⟩ ⟨a', u'⟩ ⟨⟨(rfl : a = a'), (rfl : m' = lower u' p), k⟩, s, -⟩
  refine ⟨rfl, (lower_secrets u' p (i, run) a.2.1 (p.seeds (i, run)) _).trans (by rw [update_eq_self]; rfl), (core_secrets ..).trans ?_⟩
  dsimp only at k s ⊢
  rw [k, s]
  exact congrArg (fun S => ({ core u with seeds := S } : Core Γ.ρ)) (update_eq_self ..)
end Plain
theorem follows_coded (i run) (x : Op₅ Γ) (hx : Coded x) : Follows test C n Qr R₀ (.act i run x) := by
  intro R X ω A K m u _ ⟨p, e, t⟩
  subst e
  have main := Plain.byCode_lower (test := test) (C := C) i run (fun _ => {}) x hx u p
  cases x with
  | sign | check | load => exact main.map fun _ _ ⟨a, b, e⟩ => ⟨a, p, by rw [a, b]; rfl, e ▸ t⟩
  | test x =>
    refine main.map ?_
    rintro ⟨a, m'⟩ ⟨a', u'⟩ ⟨(rfl : a = a'), (rfl : m' = lower u' p), e⟩
    refine ⟨rfl, p, ?_⟩
    simp only [Mach.after]; split <;> exact ⟨rfl, e ▸ t⟩
  | session x y =>
    refine main.map ?_
    rintro ⟨a, m'⟩ ⟨a', u'⟩ ⟨(rfl : a = a'), (rfl : m' = lower u' p), e⟩
    cases a <;> exact ⟨rfl, p, rfl, e ▸ t⟩
  | _ => exact hx.elim

/-! ## The start of a run -/
theorem Tie.toss (h : Tie C R₀ ω A K c p) {i run} (lt : c.tosses i < R₀) (free : c.sent (i, run) = none) (S d) :
    Tie C R₀ ω A K { c with
      seeds := update c.seeds (i, run) S, tosses := update c.tosses i (c.tosses i + 1), sent := update c.sent (i, run) (some d) }
      { p with seeds := update p.seeds (i, run) S } := by
  have g := h.good
  have far {v j r} (o : c.owner (v, j) = some r) : (j, r) ≠ (i, run) := fun e => (g.owner v j r o).1 (e ▸ free)
  refine ⟨h.tabs.frame rfl (fun v z b => by cases z <;> exact b) fun z a b => by cases z <;> exact b,
    ⟨h.holds.mail, h.holds.got, h.holds.opened, fun v j r s o e => (update_of_ne (far o) ..).trans (h.holds.seeds v j r s o e)⟩,
    ⟨fun j => ?_, fun v j r e => ⟨?_, (g.owner v j r e).2⟩, fun v j s e => ?_, g.mail, g.opened, g.numbered, g.hidden, g.pieces, g.noises, g.pairs⟩,
    h.act, h.asked⟩
  · show update c.tosses i (c.tosses i + 1) j ≤ R₀ ∧
      {r | update c.sent (i, run) (some d) (j, r) ≠ none}.encard ≤ update c.tosses i (c.tosses i + 1) j
    by_cases e : j = i
    · subst e; rw [update_self]
      refine ⟨lt, (Set.encard_le_encard (t := insert run {r | c.sent (j, r) ≠ none}) fun r hr => ?_).trans
        ((Set.encard_insert_le ..).trans (by rw [Nat.cast_succ]; gcongr; exact (g.tosses j).2))⟩
      by_cases e : r = run
      · exact .inl e
      · exact .inr (by simpa [update_of_ne, e] using hr)
    · simpa [update_of_ne, e] using g.tosses j
  · exact fun x => (g.owner v j r e).1 ((update_of_ne (far e) (some d) c.sent).symm.trans x)
  · obtain ⟨a, b⟩ := g.got v j s e
    exact ⟨fun r o => (update_of_ne (far o) ..).trans (a r o), b⟩
theorem go_toss {k} (hk : 2 ≤ k) (X : Fin R → Full Γ) (i run) (m : Mach Γ R) : go test C k X (.act i run .toss) m =
    sample (Common.unif B32) >>= fun c => (fun d => (d, Mach.after
      { m with secrets := update m.secrets (i, run) { coin := c }, keys := update m.keys i (m.keys i) } (.act i run .toss) d)) <$>
      sample (Common.unif Dig) := by
  simp only [go, answer, byCode, operate₅, serve_seq, serve_sample, serve_map, ora₅, serve_call, low, if_pos hk, _root_.map_bind,
    _root_.bind_map_left, Functor.map_map]
  rfl
theorem follows_toss (i run) : Follows test C n Qr R₀ (.act i run .toss) := by
  intro R X ω A K m u al ⟨p, e, t⟩
  subst e
  rw [go_toss le_rfl, go_toss (by norm_num)]
  refine .seq _ fun c => .both _ fun d => ⟨rfl, { p with seeds := update p.seeds (i, run) fun _ => none }, ?_, ?_⟩
  · exact congrArg (Mach.after · (.act i run .toss) d) (lower_secrets u p (i, run) { coin := c } (fun _ => none) _)
  · have e := core_secrets u (i, run) { coin := c } (update u.keys i (u.keys i))
    exact (congrArg (fun c : Core Γ.ρ => Tie C R₀ ω A K
      { c with tosses := update u.tosses i (u.tosses i + 1), sent := update u.sent (i, run) (some d) } _) e).mpr (t.toss al.2.1 al.2.2 _ d)

end Glaze.Game.Generated.Plant.Hiding
