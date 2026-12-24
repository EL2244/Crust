import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Proof.Math.Final.LawsSim
import Sylvanite.Proof.Math.Final.Lengths
/-! The last query of direct evaluation, and sessions with the honest server. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem kref_inj : Function.Injective (kref C) := fun _ _ e => encD_injective (List.cons.inj e).2

theorem le_length_frame {t : Word} {fs : List Bytes} {f} (h : f ∈ fs) :
    f.length ≤ (frame t fs).length := by
  have : f <:+: frame t fs := by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem h
    exact ⟨Fips202.bytesOfLane t ++ (a.flatMap fun f =>
      Fips202.bytesOfLane (BitVec.ofNat 64 f.length) ++ f) ++
      Fips202.bytesOfLane (BitVec.ofNat 64 f.length), _, by simp [frame]; rfl⟩
  exact this.length_le

/-- A short H2 string parses to its fields. -/
theorem parse_h2In (k : Digest × Bytes × Bytes × Bytes) (h : (h2In C k).length < 2 ^ 64) :
    partialInv (h2In C) (h2In C k) = some k := by
  cases e : partialInv (h2In C) (h2In C k) with
  | none => exact absurd ⟨k, rfl⟩ (partialInv_none.1 e)
  | some k' =>
    have e' := partialInv_some e
    have := (frame_inj (fun x hx => (le_length_frame hx).trans_lt ((congrArg List.length e').trans_lt h))
      (fun x hx => (le_length_frame hx).trans_lt h) e').2
    simp only [List.cons.injEq, and_true] at this
    exact congrArg some (Prod.ext (encD_injective this.1)
      (Prod.ext this.2.1 (Prod.ext this.2.2.1 this.2.2.2)))

namespace Setting
variable {T : Setting C N} {H : ∀ q, TR C N q}

theorem of_pointOf {Hz kid k t x p} (h : T.pointOf Hz kid k t x = some p) :
    partialInv T.W.tag t = some p.1 ∧ t = p.1.1.1 ∧ x = p.2.1.1 ∧
      ((C.suite N).H.toH (Hz (.inl (.inl (.ht kid p.1))))).isSome := by
  obtain ⟨t', h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨F, h3, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v, h4, -⟩ := Option.bind_eq_some_iff.1 h3
  exact ⟨h1, (partialInv_some h1).symm, (partialInv_some h2).symm,
    Option.isSome_iff_exists.2 ⟨v, h4⟩⟩

theorem point_gives (sk t x) : Gives H (T.L₀.point sk t x)
    ((T.pointOf (zf H) sk.1.kid sk.1.coins.k t x).map fun p =>
      .inl (h2In C (sk.1.kid, t, x, encF p.2.2))) := by
  dsimp only [L₀, lastT, pointOf]
  cases partialInv T.W.tag t with
  | none => rfl
  | some t' =>
    cases partialInv T.W.input x with
    | none => rfl
    | some x' =>
      refine gives_liftR ((eval_induced ..).trans ?_)
      simp only [eval_bind, eval_hash, PMF.pure_bind, symAt, Option.bind_some]
      cases (C.suite N).H.toH (induced (zf H) (.inl (.ht sk.1.kid t'))) with
      | none => rfl
      | some h =>
        simp only [eval_bind, eval_hash, PMF.pure_bind, Option.bind_some]
        split_ifs with c c' c'
        exacts [rfl, absurd c c', absurd c' c, rfl]

theorem permit_gives (kid : Digest) (t n) : Gives H (T.L₀.permit (kref C kid) t n)
    (0, (partialInv T.W.tag t).any fun t' => decide (n < 65535) &&
      ((C.suite N).H.toH (zf H (.inl (.inl (.ht kid t'))))).isSome) := by
  dsimp only [L₀, lastT]
  rw [Function.partialInv_left kref_inj]
  cases partialInv T.W.tag t with
  | none => rfl
  | some t' =>
    dsimp only
    split_ifs with c
    · simp [Gives, not_lt.2 c]
    · simp only [Option.any_some, not_le.1 c, decide_true, Bool.true_and]
      exact gives_map _ (gives_liftR (eval_induced ..))

theorem lastLaws (hH : T.Ok H) : T.S₀.LastLaws T.L₀ H where
  name ref := ⟨ref, rfl⟩
  point sk t x := by
    have e : ((T.pointOf (zf H) sk.1.kid sk.1.coins.k t x).map fun p =>
        (.inl (h2In C (sk.1.kid, t, x, encF p.2.2)) : TQ C N)).map (fun q => T.L₀.out q (H q)) =
        T.valOf H sk.1 t x := by
      unfold valOf
      cases hp : T.pointOf (zf H) sk.1.kid sk.1.coins.k t x with
      | none => rfl
      | some p =>
        obtain ⟨-, rfl, rfl, -⟩ := of_pointOf hp
        exact congrArg (some ∘ encD) ((hH _).trans ((hashEqs T.fits T.E _).h2 ..)).symm
    refine ⟨_, point_gives sk t x, fun q nm hq hn => ?_, 0, 0, _, e ▸ evaluate₀ sk t x,
      permit_gives sk.1.kid t x.length, fun ho => ?_, fun _ => rfl,
      fun y => ⟨0, e ▸ verify₀ sk t x y, fun _ => rfl⟩⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
      obtain ⟨-, rfl, rfl, -⟩ := of_pointOf hp
      cases eq_of_pure hn
      refine (congrArg (Option.map _) (parse_h2In _ ?_)).trans rfl
      have := p.1.1.2; have := p.2.1.2; have := length_encD sk.1.kid
      simp [h2In, frame, Fips202.length_bytesOfLane]; omega
    · rw [Option.isSome_map] at ho
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ho
      obtain ⟨h1, -, rfl, h2⟩ := of_pointOf hp
      rw [h1]
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true p.2.1.2, h2⟩

theorem startLaw : T.S₀.StartLaw T.L₀ T.X₀ H := fun ck t lens l ⟨req, st⟩ h => by
  obtain ⟨t', r, z, ht, hn, hl, hd, -, -⟩ := of_start h
  obtain ⟨hv, -, hh, -⟩ := dummyFacts hd
  refine ⟨hn, fun n m => ⟨0, (permit_gives ck.kid t n).trans ?_⟩⟩
  rw [ht, Option.any_some, decide_eq_true (hl n m)]
  exact congrArg (fun b => PMF.pure (0, b)) (Option.isSome_iff_exists.2 ⟨hv, hh⟩)

theorem sessionLaw (hL : T.Lens) (exact) : T.S₀.SessionLaw T.X₀ exact H := by
  rintro sk pk ⟨s, hs, l, hk⟩ l₀ ck hv t lens l₁ req st h1 l₂ resp h2 l₃ d st' h3
  have w := honestLaws (H := H) hL
  obtain ⟨l', g⟩ := loads T.plain_attempts hL hk
  cases may_eq hv g
  obtain ⟨resp', -, -, a, b⟩ := w.answer s hs l sk pk hk _ _ g t lens l₁ req st h1
  cases a _ h2
  cases b _ h3
  refine ⟨List.length_map _, fun a ha x => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
  rw [ite_self, w.names.full _ _ _ _ hv, ← w.consistent s hs l sk pk hk]; rfl

theorem echoLaw (hL : T.Lens) : T.S₀.EchoLaw T.X₀ (echo T.W T.Good) H := by
  rintro sk pk ⟨s, hs, l, hk⟩ l₀ ck hv t lens l₁ req st h1 resp h2 req' e
  obtain ⟨l', g⟩ := loads T.plain_attempts hL hk
  cases may_eq hv g
  obtain ⟨resp', r, a, -⟩ := (honestLaws (H := H) hL).answer s hs l sk pk hk _ _ g t lens l₁ req st h1
  cases may_eq h2 r
  exact a req' e

end Setting

/-! ### The same over strings -/

namespace Scheme
variable {Q Q' Leak : Type} {R : Q → Type} {R' : Q' → Type} {S : Scheme Q' R' Leak}
  {X : S.ClientSim} {ι : ∀ q, Comp Q R (R' q)} {H : ∀ q, R q} {H' : ∀ q, R' q}
  (e : ∀ {α : Type} (c : Comp Q' R' α), (c.subst ι).eval H = c.eval H')
include e

theorem Consistent.lower (h : S.Consistent H') : (S.lower ι).Consistent H := by
  simpa only [Consistent, Scheme.lower, e] using h
theorem Verifies.lower (h : S.Verifies H') : (S.lower ι).Verifies H := by
  simpa only [Verifies, Scheme.lower, e] using h
theorem ClientSim.Names.lower (h : X.Names H') : (X.lower ι).Names H :=
  ⟨by simpa only [ClientSim.lower, e] using h.det,
    by simpa only [ClientSim.lower, Scheme.lower, e] using h.full⟩
theorem ClientSim.NamesShort.lower (h : X.NamesShort H') : (X.lower ι).NamesShort H := by
  simpa only [NamesShort, ClientSim.lower, Scheme.lower, e] using h
end Scheme

namespace Setting
variable {T : Setting C N} (O : Bytes → Block)

/-- For every hash function: the function of a generated key is the one that the server evaluates. -/
theorem scheme_consistent {Leak} {Y : Parties C N Leak} (hY : T.Plain Y) (hL : T.Lens) :
    (scheme T.W Y T.Good T.β).Consistent O :=
  (consistent hY hL).lower (T.eval_subst_lower O)
theorem scheme_verifies : (scheme T.W (attempts T.W) T.Good T.β).Verifies O :=
  verifies.lower (T.eval_subst_lower O)
theorem scheme_names : (T.X₀.lower T.β.lower).Names O := names.lower (T.eval_subst_lower O)
theorem scheme_namesShort : (T.X₀.lower T.β.lower).NamesShort O :=
  (namesShort (T.ok_ext O)).lower (T.eval_subst_lower O)

end Setting
end Sylvanite.Final
