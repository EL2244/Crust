import LargeTables.Proof.Many.Turns

/-! # Salts, and the simple calls of the functionality -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable (M : Fin k → Mat) (key : KeyOnly.Key) {X i} {l : F.Homes k × F.setting.Func} {u : Right F k}
theorem Rel.touch (R : Rel X i l u) (r : Fin k) : Rel X i (setHome l.1 r (homeL l r), l.2) ((setHome u.1.1 r (homeR u r), u.1.2), u.2) := by
  by_cases hr : r = i
  · subst hr
    have := rel_own R (h' := homeL l r) ⟨rfl, fun _ _ e => e⟩ (fun _ _ e => .inl e) (homeR u r) rfl
    rwa [← show u.2.1 = homeL l r from R.home] at this ⊢
  · rw [R.homeR_eq hr]; exact rel_other R hr ⟨rfl, fun _ _ e => e⟩ fun _ _ e => .inl e
theorem Rel.func (R : Rel X i l u) {f t w} (a : Inv X l.1 f) (b : Copy i l.1 f t) (c : Part i l.1 f w) : Rel X i (l.1, f) ((u.1.1, t), u.2.1, w) :=
  ⟨a, R.homes, R.salts, R.ready, R.owner, R.home, b, c⟩
theorem Rel.ours (R : Rel X i l u) : Ours i u.1.1 = Ours i l.1 := by funext z; rw [Ours, Ours, R.owner]
theorem left_port (r : Fin k) (c : F.setting.Both) (f) :
    (tag r (port (F := F) (call (R := Both.Ans _) c))).serve (codeL C C' X i) f = primed (Normal.both C C' X c f) := by
  rw [tag_port, serve_call]; exact engine_primed ..
theorem right_port (r : Fin k) (ours) (c : F.setting.Both) (t) : (tag r (port (F := F) (call (R := Inner.Ans) (.inl c)))).serve (Frame.shadow C C' X ours) t =
    Frame.shadow (k := k) C C' X ours (.inl (.inl (.inl c))) t := by
  rw [tag_port, serve_call]
theorem goL_engine (r z) : goL C C' N X ν i M key l r (.engine z) = (fun o => ((o.1, homeL l r), o.2)) <$> primed (adversary C C' z l.2) := by
  rw [goL, within, turn, tag_map, serve_map]
  exact congrArg _ (left_port C C' r (.inr z) _)
theorem goR_engine (r z) : goR C C' N X ν i M key u r (.engine z) = (fun o => (((o.1.1, homeR u r), o.1.2), o.2)) <$>
    (Frame.shadow C C' X (Ours i u.1.1) (.inl (.inl (.inl (.inr z)))) u.1.2).serve (outer C C' N X ν key) u.2 := by
  rw [goR_other _ _ _ _ _ _ _ _ _ (.engine z) fun h => h.2, turn, tag_map, serve_map, serve_map]
  simp only [innerPorts, runPorts, via_call]
  rw [right_port]
theorem left_engine (z) (s : F.Home × F.setting.Func) : up (k := k) (Over.left C C' N X ν false key (.engine z) s) =
    (fun o => (o.1, s.1, o.2)) <$> primed (adversary C C' z s.2) := by
  simp only [Over.left, turn, Normal.served_eq, serve_map, port, runPorts, via_call, serve_call, Normal.codeOf, engineL, up, via_map, Functor.map_map, primed]
/-- A call of the adversary, from a bound on the three functionalities. -/
theorem engine_of (R : Rel X i l u) (r z)
    (e : ∀ l u, Rel X i l u → ∀ ours, ours = Ours i l.1 → Below X i ((fun o => (o.1, l.1, o.2)) <$> primed (adversary C C' z l.2)) ((fun o => (o.1.1, (u.1.1, o.1.2), o.2)) <$>
      (Frame.shadow C C' X ours (.inl (.inl (.inl (.inr z)))) u.1.2).serve (outer C C' N X ν key) u.2)) :
    Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .engine z)) l) (hostR C C' N X ν i M key (.inr (r, .engine z)) u) := by
  rw [hostL_plain _ _ _ _ _ _ _ _ _ _ (.engine z) trivial, hostR_plain _ _ _ _ _ _ _ _ _ _ (.engine z) trivial, goL_engine, goR_engine,
    Functor.map_map, Functor.map_map]
  exact e _ _ (R.touch r) (Ours i u.1.1) R.ours
theorem engine_hash (R : Rel X i l u) (r z) :
    Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .engine (.hash z))) l) (hostR C C' N X ν i M key (.inr (r, .engine (.hash z))) u) := by
  refine engine_of C C' N ν M key R r _ fun l u R ours ho => ?_
  simp only [Frame.shadow]
  rw [own_eq]
  simp only [adversary, primed_map, Functor.map_map]
  exact Below.map _ fun _ => ⟨rfl, R⟩
theorem engine_points (R : Rel X i l u) (r) :
    Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .engine .points)) l) (hostR C C' N X ν i M key (.inr (r, .engine .points)) u) := by
  refine engine_of C C' N ν M key R r _ fun l u R ours ho => ?_
  simp only [Frame.shadow]
  rw [own_eq]
  simp only [adversary, R.copy.store]
  exact Below.pure R
theorem engine_ready (R : Rel X i l u) (r) :
    Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .engine .ready)) l) (hostR C C' N X ν i M key (.inr (r, .engine .ready)) u) := by
  refine engine_of C C' N ν M key R r _ fun l u R ours ho => ?_
  simp only [Frame.shadow, serve_map]
  rw [handed_eq, left_engine]
  exact Below.pure (R.func { R.inv with } { R.copy with ready := .rfl } { R.part with ready := .rfl })
theorem runs_iff (R : Rel X i l u) (j n) : (∃ B ∈ (u.1.2.joined j n).bind u.1.2.records, Ours i l.1 B.x) ↔ Runs l.1 l.2 i j n := by
  rw [R.copy.joined]
  constructor
  · rintro ⟨B, hB, y, e₁, e₂⟩
    obtain ⟨rid, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hB
    have := R.copy.records rid
    rw [h₂] at this
    generalize hb : l.2.records rid = b at this
    cases this with | some h => exact ⟨rid, _, y, h₁, hb, h.1.1 ▸ e₁, e₂⟩
  · rintro ⟨rid, B, y, h₁, h₂, e₁, e₂⟩
    have := R.copy.records rid
    rw [h₂] at this
    generalize hb : u.1.2.records rid = b at this
    cases this with | some h => exact ⟨_, by rw [h₁]; exact hb, y, h.1.1.trans e₁, e₂⟩
theorem part_record (R : Rel X i l u) {j n} (a : Runs l.1 l.2 i j n) :
    u.2.2.joined j n = l.2.joined j n ∧ (u.2.2.joined j n).bind u.2.2.records = (l.2.joined j n).bind l.2.records := by
  have e := (R.part.joined j n).trans (if_pos a)
  obtain ⟨rid, B, y, h₁, h₂, e₁, e₂⟩ := a
  refine ⟨e, ?_⟩
  rw [e, h₁, Option.bind_some, Option.bind_some, R.part.records, h₂, Option.filter_some, if_pos (decide_eq_true ⟨y, e₁, e₂⟩)]
theorem copy_record (R : Rel X i l u) {j n} (a : ¬ Runs l.1 l.2 i j n) : (u.1.2.joined j n).bind u.1.2.records = (l.2.joined j n).bind l.2.records := by
  rw [R.copy.joined]
  rcases h : l.2.joined j n with _ | rid
  · rfl
  · have := R.copy.records rid
    rw [Option.bind_some, Option.bind_some]
    generalize hb : l.2.records rid = b, u.1.2.records rid = b' at this
    cases this with
    | none => rfl
    | some e => exact congrArg _ (e.2 fun ⟨y, e₁, e₂⟩ => a ⟨rid, _, y, h, hb, e.1.1 ▸ e₁, e₂⟩)
theorem engine_chosen (R : Rel X i l u) (r j n) : Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .engine (.chosen j n))) l)
    (hostR C C' N X ν i M key (.inr (r, .engine (.chosen j n))) u) := by
  refine engine_of C C' N ν M key R r _ fun l u R ours ho => ?_
  subst ho
  simp only [Frame.shadow]
  split
  · next h =>
    rw [serve_map, handed_eq, left_engine]
    simp only [adversary, (part_record R ((runs_iff R j n).1 h)).2]
    exact Below.pure R
  · next h =>
    rw [own_eq]
    simp only [adversary, copy_record R fun a => h ((runs_iff R j n).2 a)]
    exact Below.pure R

/-- The memory after a draw. -/
def drew (h : F.Home) (j : p.Party) (g : Option F.Dg) : F.Home := if g.isSome then { h with salts := update h.salts j (h.salts j + 1) } else h
def readied (s : F.Homes k) (old : Set p.Party) (j : p.Party) (g : Option F.Dg) : F.Homes k := if g.isSome then { s with ready := insert j old } else s
theorem draw (R : Rel X i l u) (r j) :
    Below X i (hostL C C' N X ν i (update M i key.1.2) (.inr (r, .draw j)) l) (hostR C C' N X ν i M key (.inr (r, .draw j)) u) := by
  have L : hostL C C' N X ν i (update M i key.1.2) (.inr (r, .draw j)) l =
      (fun o => (o.1, readied (setHome l.1 r (drew (homeL l r) j o.1)) l.1.ready j o.1, o.2)) <$> primed (user C X.profile (.draw j) l.2) := by
    simp only [hostL, Homes.move, within, turn, tag_map, serve_map, Functor.map_map]
    exact congrArg _ (left_port C C' r (.inl (.draw j)) _)
  have one : up (k := k) (Over.left C C' N X ν false key (.draw j) u.2) = (fun o => (o.1, drew u.2.1 j o.1, o.2)) <$> primed (user C X.profile (.draw j) u.2.2) := by
    simp only [Over.left, turn, Normal.served_eq, serve_map, port, runPorts, via_call, serve_call, Normal.codeOf, engineL, up, via_map, Functor.map_map, primed]
    rfl
  have Rr : hostR C C' N X ν i M key (.inr (r, .draw j)) u = (fun o => (o.1, (readied (setHome u.1.1 r (drew (homeR u r) j o.1)) u.1.1.ready j o.1,
      o.1.elim u.1.2 fun a => { u.1.2 with salts := u.1.2.salts.draw j a }), drew u.2.1 j o.1, o.2)) <$> primed (user C X.profile (.draw j) u.2.2) := by
    simp only [hostR, relay, Homes.move, runR, Turn.Local, and_false, if_false, within, turn, tag_map, serve_map, Functor.map_map, innerPorts, runPorts, via_call]
    erw [right_port]
    simp only [Frame.shadow, serve_map, Functor.map_map]
    erw [handed_eq, one, Functor.map_map]
    rfl
  rw [L, Rr]
  simp only [user]
  by_cases hc : j ∉ C ∧ l.2.ready
  · rw [if_pos hc, if_pos (by rwa [R.part.ready])]
    simp only [primed_map, Functor.map_map]
    refine Below.map _ fun a => ⟨rfl, ?_⟩
    have T := R.touch r
    show Rel X i (readied (setHome l.1 r (drew (homeL l r) j (some a))) l.1.ready j (some a), { l.2 with salts := l.2.salts.draw j a })
      ((readied (setHome u.1.1 r (drew (homeR u r) j (some a))) u.1.1.ready j (some a), { u.1.2 with salts := u.1.2.salts.draw j a }),
        drew u.2.1 j (some a), { u.2.2 with salts := u.2.2.salts.draw j a })
    simp only [readied, drew, Option.isSome_some, if_true]
    have I := R.inv
    have n (t : F.setting.Func) (h : ∀ j ∈ l.1.ready, t.salts.newest j = l.2.salts.newest j) :
        ∀ b ∈ insert j l.1.ready, (t.salts.draw j a).newest b = (l.2.salts.draw j a).newest b := fun b hb => by
      simp only [Salts.draw, update_apply]
      split
      · rfl
      · next e => exact h b (hb.resolve_left e)
    refine ⟨{ T.inv with count := ?_, joined := fun b m rid e => ?_, runs := fun c => ?_, stage := fun c => ?_ }, fun c hc => ?_, ?_, ?_, R.owner, ?_,
      { R.copy with count := ?_, newest := n _ R.copy.newest }, { R.part with count := ?_, newest := n _ R.part.newest }⟩
    · simp only [Salts.draw, I.count]; rfl
    · obtain ⟨e₁, e₂, e₃⟩ := I.joined b m rid e
      refine ⟨e₁, ?_⟩
      show m ≤ update l.1.salts j (l.1.salts j + 1) b ∧ (b ∈ insert j l.1.ready → m < update l.1.salts j (l.1.salts j + 1) b)
      by_cases hb : b = j
      · subst hb; rw [update_self]; omega
      · rw [update_of_ne hb]; exact ⟨e₂, fun h => e₃ (h.resolve_left hb)⟩
    · by_cases hc : c = r
      · subst hc; simp only [readied, setHome, drew, Option.isSome_some, if_true, update_self]; exact I.runs c
      · simp only [readied, setHome, Option.isSome_some, if_true, update_of_ne hc]; exact I.runs c
    · by_cases hc : c = r
      · subst hc; simp only [readied, setHome, drew, Option.isSome_some, if_true, update_self]; exact I.stage c
      · simp only [readied, setHome, Option.isSome_some, if_true, update_of_ne hc]; exact I.stage c
    · simp only [readied, setHome, Option.isSome_some, if_true, update_apply]
      split
      · next e => rw [R.homeR_eq (e ▸ hc)]
      · exact R.homes c hc
    · simp only [readied, setHome, drew, homeL, homeR, Option.isSome_some, if_true, R.salts]
    · simp only [readied, Option.isSome_some, if_true, R.ready]
    · simp only [readied, setHome, drew, homeL, Option.isSome_some, if_true, R.home, update_apply]
      split
      · next e => subst e; rfl
      · rfl
    · simp only [Salts.draw, R.copy.count]
    · simp only [Salts.draw, R.part.count]
  · rw [if_neg hc, if_neg (by rwa [R.part.ready])]
    exact Below.pure (R.touch r)

end LargeTables.Run.Many
