import Pingo.Game.Inner.Locks.Plant

/-! # Pingo: the calls that read no key, blind or pad -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {x : Inner Γ} {s : St Γ}

theorem nonce_eight (s : St Γ) : s.nonce 8 = s.nonce 9 := by funext pid b k j; simp [St.nonce]
theorem commit_eight (s : St Γ) : s.commit key part 8 = s.commit key part 9 := by funext L pid b k j w; simp [St.commit]
theorem stage_eight (hx : ¬ Special x) : stage C key part 8 l x s = stage C key part 9 l x s := by
  cases x <;> first | exact (hx trivial).elim | simp only [stage, opens, proves, scores, nonce_eight, commit_eight, Nat.reduceLT,
    Nat.reduceLeDiff, le_refl, if_true, if_false]

variable {H : Hid Γ} {K : Dig → Party Γ → Option F} {Λ : Dig → Option (Place Γ → Vec 5 Fq)}
theorem base_recast_of
    (e : (fun r => (r.1, ({ r.2 with tapes := s.tapes } : Truth Γ))) <$>
        truth C key part l x { s.toTruth with tapes := (layoutFor l x).elim s.tapes fun L => merge C L s.tapes H } =
      (fun r => (r.1, ({ r.2 with tapes := s.tapes } : Truth Γ))) <$>
        truth C key part l x { s.toTruth with tapes := (layoutFor l x).elim s.tapes fun L => merge C L s.tapes s.hid }) :
    base C key part l x (recast s H K Λ) = (fun r => (r.1, recast r.2 H K Λ)) <$> base C key part l x s := by
  have := congrArg ((fun r : x.Ans × Truth Γ => (r.1, recast { s with toTruth := r.2 } H K Λ)) <$> ·) e
  simp only [Functor.map_map] at this
  simp only [base, Functor.map_map]
  exact this
theorem base_recast_none (e : layoutFor l x = none) :
    base C key part l x (recast s H K Λ) = (fun r => (r.1, recast r.2 H K Λ)) <$> base C key part l x s :=
  base_recast_of (by simp only [e, Option.elim_none])
variable (h : Alike s.hid H)
include h
theorem base_coins (pid) : base C key part l (.coins pid) (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> base C key part l (.coins pid) s := base_recast_of (by
  cases layoutFor l (.coins pid) with
  | none => rfl
  | some L =>
    simp only [truth, map_pure, Option.elim_some]
    rw [funext (h.coins (C := C) (L := L) (T := s.tapes) s.fair _ _ (fun _ _ _ => False) (fun _ _ _ => none) pid)])
theorem base_kappa (pid n j) : base C key part l (.kappa pid n j) (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> base C key part l (.kappa pid n j) s := base_recast_of (by
  cases layoutFor l (.kappa pid n j) with
  | none => rfl
  | some L => simp only [truth, map_pure, Option.elim_some, h.piecesAt])
theorem base_point (lst j) : base C key part l (.point lst j) (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> base C key part l (.point lst j) s := base_recast_of (by
  cases layoutFor l (.point lst j) with
  | none => rfl
  | some L => simp only [truth, map_pure, Option.elim_some, h.cellsAt (c := .elem (.toss lst)) id])
theorem base_weights (ct j w) : base C key part l (.weights ct j w) (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> base C key part l (.weights ct j w) s := base_recast_of (by
  cases layoutFor l (.weights ct j w) with
  | none => rfl
  | some L =>
    simp only [truth, map_pure, Option.elim_some, h.foldMask]
    generalize (Option.bind (l.place ct) _) = o
    cases o <;> rfl)
theorem base_coin (ct j w) : base C key part l (.coin ct j w) (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> base C key part l (.coin ct j w) s := base_recast_of (by
  cases layoutFor l (.coin ct j w) with
  | none => rfl
  | some L =>
    simp only [truth, map_pure, Option.elim_some, h.foldMask]
    generalize (Option.bind (l.place ct) _) = o
    cases o <;> rfl)
theorem scores_recast (pid b k j c) : scores C part 9 l pid b k j c (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> scores C part 9 l pid b k j c s := by
  have e : (recast s H K Λ).late = s.late := rfl
  simp only [scores, e]
  generalize (Option.bind (l.layout pid) _) = o
  rcases o with _ | ⟨L, a⟩
  · rfl
  · simp only [Option.elim_some, Nat.reduceLT, if_true, map_bind, map_pure, St.at, h.bitsAt]
    rfl
theorem proves_recast (ct k j) : proves C key part 9 l ct k j (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> proves C key part 9 l ct k j s := by
  have e : (recast s H K Λ).late = s.late := rfl
  simp only [proves, e, Nat.reduceLT, if_true, if_false]
  generalize (Option.bind (l.place ct) _) = o
  rcases o with _ | ⟨pid, b, L, a, w, c, o⟩
  · rfl
  · have e' : (recast s H K Λ).at C L = merge C L s.tapes H := rfl
    have e'' : s.at C L = merge C L s.tapes s.hid := rfl
    simp only [Option.elim_some, map_bind, map_pure, e', e'', h.masksAt, h.known]
    refine bind_congr fun salt => bind_congr fun y => congrArg pure ?_
    split_ifs
    · rfl
    · generalize Squares.Secrets.entries _ _ _ = v
      rcases v with _ | v
      · rfl
      · simp only [Option.elim_some]
        split_ifs <;> rfl
omit h in
theorem opens_recast (ct j last) : opens key part 9 l ct j last (recast s H K Λ) =
    (fun r => (r.1, recast r.2 H K Λ)) <$> opens key part 9 l ct j last s := by
  have e : (recast s H K Λ).nonce 9 = s.nonce 9 := rfl
  simp only [opens, Nat.reduceLT, if_true, pure_bind, e]
  rcases l.place ct with _ | ⟨pid, b, L⟩
  · rfl
  · simp only [Option.elim_some, map_bind, map_pure]
    cases last <;> rfl
omit h in
theorem commit_recast (L pid b k j w) : (recast s H K Λ).commit key part 9 L pid b k j w =
    (s.commit key part 9 L pid b k j w).map (recast · H K Λ) := by
  have e : (recast s H K Λ).late = s.late := rfl
  simp only [St.commit, Nat.reduceLT, if_false, e]
  cases s.late pid b k j with
  | none => exact (PMF.pure_map (recast · H K Λ) s).symm
  | some a => exact (PMF.map_comp (fun y : Nonce × Pending Γ => s.keep pid b k j { a with nonce := y.1, held := y.2 }) _ (recast · H K Λ)).symm
theorem stage_recast (hx : ¬ Special x) (hc : ∀ pid b k j w, x ≠ .cells pid b k j w) :
    stage C key part 9 l x (recast s H K Λ) = (fun r => (r.1, recast r.2 H K Λ)) <$> stage C key part 9 l x s := by
  cases x <;> simp only [stage, Nat.reduceLT, if_true, if_false, Functor.map_map, map_pure]
  case part | tryKey => exact (hx trivial).elim
  case coins => exact base_coins h _
  case kappa => exact base_kappa h ..
  case point => exact base_point h ..
  case weights => exact base_weights h ..
  case coin => exact base_coin h ..
  case score => exact scores_recast h ..
  case prove => exact proves_recast h ..
  case opens => exact opens_recast ..
  case leaf => rfl
  case cells => exact (hc _ _ _ _ _ rfl).elim
  case respond vw j =>
    have e : (recast s H K Λ).nonce 9 = s.nonce 9 := rfl
    generalize (Option.bind (l.scene vw) _) = o
    rcases o with _ | ⟨x, pid, b, L⟩
    · rfl
    · have e' : (recast s H K Λ).at C L = merge C L s.tapes H := rfl
      have e'' : s.at C L = merge C L s.tapes s.hid := rfl
      simp only [Option.elim_some, e, e', e'', h.pairAt (c := .mask vw) id]
      split_ifs <;> simp only [map_bind, map_pure, pure_bind] <;> rfl
  all_goals exact base_recast_none rfl
theorem law_recast (hx : ¬ Special x) (t : Fips) : lawWith fipsRo (stage C key part 9 l x (recast s H K Λ)) t =
    (lawWith fipsRo (stage C key part 9 l x s) t).map fun r => ((r.1.1, recast r.1.2 H K Λ), r.2) := by
  by_cases hc : ∃ pid b k j w, x = .cells pid b k j w
  · obtain ⟨pid, b, k, j, w, rfl⟩ := hc
    refine ext_mean fun φ => ?_
    simp only [stage, Nat.reduceLT, if_true, if_false, mean_map]
    cases l.layout pid with
    | none => simp only [Option.elim_none, pure_bind, mean_lawWith_map, mean_lawWith_sample]
    | some L => simp only [Option.elim_some, commit_recast, mean_lawWith_sample_seq, mean_map, mean_lawWith_map, mean_lawWith_sample]
  · rw [stage_recast h hx fun pid b k j w e => hc ⟨_, _, _, _, _, e⟩, lawWith_map]
/-- Stage 8 on a recast state, at a call other than part and tryKey. -/
theorem hostAt_recast {z : Bytes ⊕ Inner Γ} (hz : ∀ x, z = .inr x → ¬ Special x) (f : Prop) (t : Fips) :
    hostAt 8 C key part z ((l, f, recast s H K Λ), t) = (hostAt 9 C key part z ((l, f, s), t)).map fun r =>
      (r.1, (r.2.1.1, r.2.1.2.1, recast r.2.1.2.2 H K Λ), r.2.2) := by
  rcases z with y | x
  · rw [hostAt_hash, hostAt_hash, PMF.map_comp]; rfl
  by_cases a : l.Allows C s.tapes s.pick x
  · rw [hostAt_allowed a, hostAt_allowed (s := recast s H K Λ) a, stage_eight (hz x rfl), law_recast h (hz x rfl), PMF.map_comp,
      PMF.map_comp]
    rfl
  · rw [hostAt_refused a, hostAt_refused (s := recast s H K Λ) a, PMF.pure_map]
omit h in
/-- Such a call keeps the table, the keys and the locks. -/
theorem hostAt_frame {z : Bytes ⊕ Inner Γ} (hz : ∀ x, z = .inr x → ¬ Special x) (w : Whole Γ) :
    ∀ r ∈ (hostAt 9 C key part z w).support,
      r.2.1.2.2.hid = w.1.2.2.hid ∧ r.2.1.2.2.key = w.1.2.2.key ∧ r.2.1.2.2.locks = w.1.2.2.locks := by
  obtain ⟨⟨l, f, s⟩, t⟩ := w
  intro r hr
  rcases guarded_cases (look := fun s : St Γ => (s.tapes, s.pick)) hr with ⟨-, e⟩ | ⟨x, a, rfl, -, -, -, m⟩
  · rw [e]; exact ⟨rfl, rfl, rfl⟩
  · have := law_recast (C := C) (key := key) (part := part) (l := l) (K := s.key) (Λ := s.locks) (Alike.refl s.hid) (hz x rfl) t
    rw [show recast s s.hid s.key s.locks = s from rfl] at this
    rw [show lawWith _ (stage C key part 9 l x s) t = _ from this, PMF.mem_support_map_iff] at m
    obtain ⟨u, -, e⟩ := m
    rw [← (Prod.ext_iff.1 (Prod.ext_iff.1 e).1).2]; exact ⟨rfl, rfl, rfl⟩
end Pingo.Game.Locks
