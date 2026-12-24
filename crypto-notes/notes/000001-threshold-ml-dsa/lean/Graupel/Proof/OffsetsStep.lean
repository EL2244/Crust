import Graupel.Proof.OffsetsAlg
import Graupel.Proof.OffsetsJoint
noncomputable section
namespace Graupel.Proof.Offsets
open Classical Finset Function Common
variable {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {n : ℕ} {α β : Type}

theorem pure_law (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem bind_law (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
namespace Setting
variable (G : Setting K N n) (x : M) (φ : Rid n → N) (g : Cell n → M × N)
def part (T : Task n) (j : Fin n) (f : N) : M × N := ((G.lam T.set j * G.ell T.source j) • x, if G.Head T j then f else 0)
def shift (z : Cell n) (f : N) : M × N :=
  if z.point then G.ell z.rid.task.target z.i • G.part x z.rid.task z.j f else -(G.ell z.rid.task.target z.i • G.part x z.rid.task z.j f)
def liftProc : Proc M N n → Proc M N n
  | .old T j y => .old T j (y + G.ell T.source j • x)
  | .added ρ i y => .added ρ i (y + G.ell ρ.task.target i • (x, φ ρ))
  | .listed ρ i y => .listed ρ i (y + G.ell ρ.task.target i • x)
  | p => p
def lift (s : State K M N n) : State K M N n :=
  ⟨s.next, G.liftProc x φ ∘ s.proc, fun r a i => (s.disk r a i).map (· + G.ell r i • x), s.echo⟩
def Sound (t : (Rid n → Option N) × State K M N n) : Prop :=
  (∀ p T i, t.2.proc p = .new T i → G.Takes T.source T.set) ∧ ∀ ρ, t.1 ρ = (t.2.echo ρ).map (·.at x + φ ρ)
abbrev realAt := G.answer (M := M) (m := PMF) .nothing (fun z => PMF.pure (g z + G.shift x z (φ z.rid)))
  fun ρ j => if G.Head ρ.task j then PMF.pure (φ ρ) else G.flood
abbrev bareAt := G.answer (M := M) (m := PMF) .nothing (fun z => PMF.pure (g z))
  fun ρ j => if G.Head ρ.task j then PMF.pure 0 else G.flood
abbrev jointAt := G.joint (m := PMF) x (fun ρ w => PMF.pure (w.at x + φ ρ)) (G.bareAt g)
theorem lift_put (s : State K M N n) (p v) : G.lift x φ (s.put p v) = (G.lift x φ s).put p (G.liftProc x φ v) := by
  simp only [lift, State.put, comp_update]
theorem lift_start (s : State K M N n) (v) : G.lift x φ (s.start v) = (G.lift x φ s).start (G.liftProc x φ v) := by
  simp only [lift, State.start, State.put, comp_update]
theorem lift_proc (s : State K M N n) (p) : (G.lift x φ s).proc p = G.liftProc x φ (s.proc p) := rfl
theorem lift_disk (s : State K M N n) (r a i) : (G.lift x φ s).disk r a i = (s.disk r a i).map (· + G.ell r i • x) := rfl
variable {G}
omit [AddCommGroup N] [Module K N] in
theorem Fits.ell_seat (h : G.Fits) {r : ℕ} {i : Fin n} (hi : i.val < G.size r) (e : ¬ G.Honest r i) : G.ell r i = 0 :=
  h.ell_corrupt (by_contra fun c => e ⟨hi, c⟩)
theorem Fits.seal_eq (h : G.Fits) (ρ : Rid n) (j : Fin n) (y : M) (f : N) (key : Fin n → ℕ) (known : Fin n → M × N) {i : Fin n}
    (hi : i.val < G.size ρ.task.target ∧ i ∉ G.low ρ.task.target) :
    let str k := if G.Honest ρ.task.target k then g (G.cell .nothing (key k) ρ j k) else known k
    let str' k := if G.Honest ρ.task.target k then g (G.cell .nothing (key k) ρ j k) +
      G.shift x (G.cell .nothing (key k) ρ j k) (φ (G.cell .nothing (key k) ρ j k).rid) else known k
    G.through ρ.task.target (G.lam ρ.task.set j • (y + G.ell ρ.task.source j • x), f + if G.Head ρ.task j then φ ρ else 0) str' i +
      str' i = G.through ρ.task.target (G.lam ρ.task.set j • y, f) str i + str i := by
  intro str str'
  have c : (G.lam ρ.task.set j • (y + G.ell ρ.task.source j • x), f + if G.Head ρ.task j then φ ρ else 0) =
      (G.lam ρ.task.set j • y, f) + G.part x ρ.task j (φ ρ) := by simp [part, mul_smul]
  rw [c, h.through_add _ _ _ (str := str) fun k hk => ?_, add_assoc]
  · by_cases e : G.Honest ρ.task.target i
    · simp [str, str', e, shift, cell, hi.2]
    · simp [str, str', e, h.ell_seat hi.1 e]
  · by_cases e : G.Honest ρ.task.target k
    · simp [str, str', e, shift, cell, hk]
    · have := h.room ρ.task.target
      have : k.val + 1 < G.t ρ.task.target := by simpa [low] using hk
      simp [str, str', e, h.ell_seat (by omega) e]
theorem Fits.sum_eq (h : G.Fits) (ρ : Rid n) (hT : G.Takes ρ.task.source ρ.task.set) (i : Fin n) (key : Fin n → ℕ)
    (seals : Fin n → M × N) {str str' : Fin n → M × N} (e₁ : ∀ j ∈ ρ.task.set, G.Honest ρ.task.source j →
      str' j = str j + G.shift x (G.cell .nothing (key j) ρ j i) (φ (G.cell .nothing (key j) ρ j i).rid))
    (e₂ : ∀ j, ¬ G.Honest ρ.task.source j → str' j = str j) :
    (∑ j ∈ ρ.task.set, if i ∈ G.low ρ.task.target then str' j else seals j - str' j) =
      (∑ j ∈ ρ.task.set, if i ∈ G.low ρ.task.target then str j else seals j - str j) + G.ell ρ.task.target i • (x, φ ρ) := by
  have all : ∑ j ∈ ρ.task.set, G.part x ρ.task j (φ ρ) = (x, φ ρ) := by
    ext
    · simp only [part, Prod.fst_sum, ← sum_smul, h.sum_lam hT, one_smul]
    · simp only [part, Prod.snd_sum, h.sum_head hT]
  rw [← all, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  by_cases e : G.Honest ρ.task.source j
  · by_cases l : i ∈ G.low ρ.task.target
    · simp [e₁ j hj e, l, shift, cell]
    · simp only [e₁ j hj e, l, shift, cell, if_false, reduceCtorEq]; abel
  · have z : G.part x ρ.task j (φ ρ) = 0 := by
      simp [part, h.ell_seat (hT.1 j hj) e, show ¬ G.Head ρ.task j from fun c => e ⟨hT.1 j hj, c.mem.2⟩]
    simp [e₂ j e, z]
theorem Fits.opens_eq (h : G.Fits) {r a : ℕ} {S : Finset (Fin n)} (hS : G.Takes r S) (s : State K M N n)
    (e : ∀ j ∈ S \ G.corrupt r, (s.disk r a j).isSome) :
    ∑ j ∈ S \ G.corrupt r, G.lam S j • ((s.disk r a j).map (· + G.ell r j • x)).getD 0 =
      ∑ j ∈ S \ G.corrupt r, G.lam S j • (s.disk r a j).getD 0 + x := by
  have one : ∑ j ∈ S \ G.corrupt r, G.lam S j * G.ell r j = 1 := (sum_subset sdiff_subset fun j hj c => by
    rw [h.ell_corrupt (by simpa [hj] using c), mul_zero]).trans (h.sum_lam hS)
  refine Eq.trans ?_ (congrArg (_ + ·) (show ∑ j ∈ S \ G.corrupt r, (G.lam S j * G.ell r j) • x = x by rw [← sum_smul, one, one_smul]))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (e j hj)
  simp [hy, mul_smul]

theorem Fits.step (h : G.Fits) (q : Call K M N n) (t) (ht : G.Sound x φ t) :
    G.realAt x φ g q (G.lift x φ t.2) = (G.jointAt x φ g q t).map fun r => (r.1, G.lift x φ r.2.2) := by
  obtain ⟨y, s⟩ := t
  cases q
  case startOld T j =>
    simp only [answer, joint, pure_law, bind_law, PMF.pure_bind, PMF.pure_map, plus, lift_disk]
    cases s.disk T.source T.name j <;> simp only [Option.map]
    split
    · rw [lift_start]; rfl
    · rfl
  case startNew T i =>
    simp only [answer, joint, pure_law, bind_law, PMF.pure_bind, PMF.pure_map, plus]
    split
    · rw [lift_start]; rfl
    · rfl
  case deal p old new key known =>
    simp only [answer, joint, pure_law, bind_law, plus, lift_proc]
    cases s.proc p <;> simp only [liftProc, PMF.pure_bind, PMF.pure_map]
    split
    · rename_i T j z _
      have fl : (if G.Head T j then PMF.pure (φ ⟨T, old, new⟩) else G.flood) =
          (if G.Head T j then PMF.pure 0 else G.flood).map (· + if G.Head T j then φ ⟨T, old, new⟩ else 0) := by
        split <;> simp only [PMF.pure_map, zero_add, add_zero]
        exact (PMF.map_id _).symm
      simp only [streams_pure, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, lift_put]
      rw [fl, PMF.bind_map]
      refine congrArg _ (funext fun f => congrArg PMF.pure (Prod.ext (congrArg some (funext fun i => ?_)) rfl))
      exact if_ctx_congr Iff.rfl (fun hi => h.seal_eq x φ g ⟨T, old, new⟩ j z f key known hi) fun _ => rfl
    · simp only [PMF.pure_bind, PMF.pure_map]
  case add p old new key known seals =>
    simp only [answer, joint, pure_law, bind_law, plus, lift_proc]
    cases e : s.proc p <;> simp only [liftProc, PMF.pure_bind, PMF.pure_map]
    split
    · rename_i T i _
      simp only [streams_pure, PMF.pure_bind, PMF.pure_map, lift_put, liftProc]
      exact congrArg (fun v => PMF.pure (true, (G.lift x φ s).put p (.added _ i v)))
        (h.sum_eq x φ ⟨T, old, new⟩ (ht.1 p T i e) i key seals (fun j hj c => by simp [hj, c]) fun j c => by simp [c])
    · simp only [PMF.pure_bind, PMF.pure_map]
  case list p w =>
    simp only [answer, joint, pure_law, bind_law, PMF.pure_bind, lift_proc]
    cases s.proc p <;> simp only [liftProc, PMF.pure_map]
    rename_i ρ i z
    by_cases c : s.echo ρ = none ∨ s.echo ρ = some w ∨ Cut.nothing = .echo
    · have val : (y ρ).elim (PMF.pure (w.at x + φ ρ)) pure = PMF.pure (w.at x + φ ρ) := by
        rw [show y ρ = _ from ht.2 ρ]
        rcases c with c | c | c <;> simp_all [pure_law]
      rw [if_pos (show (G.lift x φ s).echo ρ = none ∨ (G.lift x φ s).echo ρ = some w ∨ _ from c), if_pos c]
      simp only [val, PMF.pure_bind, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (congrArg (fun v => some (ρ, i, v)) ?_) ?_)
      · simp only [Weights.at, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, smul_sub, smul_add]
        abel
      · simp only [lift, State.put, comp_update, liftProc, Prod.fst_add, Prod.smul_fst]
    · rw [if_neg (show ¬ ((G.lift x φ s).echo ρ = none ∨ (G.lift x φ s).echo ρ = some w ∨ _) from c), if_neg c]
      simp only [PMF.pure_map]
  case write p a =>
    simp only [answer, joint, pure_law, bind_law, PMF.pure_bind, PMF.pure_map, plus, lift_proc]
    cases s.proc p <;> simp only [liftProc, lift_disk, Option.map_eq_none_iff]
    split
    · simp only [lift, State.put, comp_update, liftProc]
      congr 3; funext r b k; split
      · rename_i c; rw [c.1, c.2.2]; rfl
      · rfl
    · rfl
  case opens r a S =>
    simp only [answer, joint, pure_law, bind_law, PMF.pure_bind, PMF.pure_map, plus, lift_disk, Option.isSome_map]
    split
    · rename_i c; rw [h.opens_eq x c.1 s c.2]; rfl
    · rfl
  case peek r a i => simp only [answer, joint, pure_law, bind_law, PMF.pure_bind, PMF.pure_map, plus, lift_disk]
end Setting
end Graupel.Proof.Offsets
