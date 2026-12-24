import Sylvanite.Proof.Math.Sponge.Secure
import Sylvanite.Proof.Math.Sponge.Shake
import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Final.LazyCosts
/-! The calls of Keccak-f that the parties of Sylvanite make, and the transfer for its suites. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Cl
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak Leak' α β : Type} {S S' : Scheme Q R Leak} {H : ∀ q, R q}

theorem Coupled.map {γ δ} {r : α → β → Prop} {r' : γ → δ → Prop} {p p'} (h : Coupled r p p')
    (f : α → γ) (g : β → δ) (e : ∀ a b, r a b → r' (f a) (g b)) : Coupled r' (p.map f) (p'.map g) := by
  obtain ⟨c, rfl, rfl, h⟩ := h
  refine ⟨c.map (Prod.map f g), by simp only [PMF.map_comp]; rfl, by simp only [PMF.map_comp]; rfl,
    fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  exact e _ _ (h a ha)

def Scheme.Refines.relabel (ρ : S.Refines S' H) (f : Leak → Leak') :
    (S.mapLeak f).Refines (S'.mapLeak f) H :=
  have both : ∀ {α β} {r : α → β → Prop} {c : Comp Q R (Leak × Option α)}
      {c' : Comp Q R (Leak × Option β)},
      Coupled (Both r) (c.eval H) (c'.eval H) →
      Coupled (Both r) ((Prod.map f id <$> c).eval H) ((Prod.map f id <$> c').eval H) := fun h => by
    rw [eval_map, eval_map]; exact h.map _ _ fun _ _ e => ⟨congrArg f e.1, e.2⟩
  { ρ with
    keyGen s hs := both (ρ.keyGen s hs)
    blindEval a b t r e := by simp only [eval_map, ρ.blindEval a b t r e]
    evaluate a b t r e := by simp only [eval_map, ρ.evaluate a b t r e]
    verify a b t x y e := by simp only [eval_map, ρ.verify a b t x y e]
    upkeep a b e := by simp only [eval_map, ρ.upkeep a b e]
    validate pk r := both (ρ.validate pk r)
    shorten pk r l a h := by
      rw [eval_map] at h
      obtain ⟨⟨l', o⟩, h, e⟩ := (PMF.mem_support_map_iff ..).1 h
      cases e; exact ρ.shorten pk r l' a h
    stored sh r := both (ρ.stored sh r)
    blind a b t xs e := both (ρ.blind a b t xs e)
    finalize a b r e := by
      rw [eval_map, eval_map]
      exact (ρ.finalize a b r e).map _ _ fun _ _ e => ⟨congrArg (Prod.map f id) e.1, e.2⟩ }

/-- The scheme that does not hash master secrets of more than `n` bytes. -/
def Scheme.trim (S : Scheme Q R Leak) (n : ℕ) : Scheme Q R Leak :=
  { S with derive m l := if m.length ≤ n then S.derive m l else pure [] }

def Scheme.Refines.trim (ρ : S.Refines S' H) {n} (h : ∀ m ∈ S.master.support, m.length ≤ n) :
    (S.trim n).Refines S' H :=
  { ρ with derive m hm l := by simp only [Scheme.trim, if_pos (h m hm)]; exact ρ.derive m hm l }

theorem cost_of_map {w : Q → ℕ} {c : Comp Q R α} {f : α → β} {n} (h : (f <$> c).Cost w n) :
    c.Cost w n := by
  induction c generalizing n with
  | pure => exact .pure ..
  | query q k ih => exact Cost.query' (fun r => ih r (h.of_query.2 r)) (by have := h.of_query.1; omega)
  | sample p k ih => exact .sample _ _ _ fun r => ih r (h.of_sample r)

/-- The blocks that the sponge absorbs, and at least `2 ^ 512` more if they exceed `l`. -/
noncomputable abbrev blocksOf (l : ℕ) (m : Bytes) : ℕ := Shake.sponge.limited l (.inr m)

/-- The price of a label. -/
noncomputable def labelPrice (l : ℕ) (label : Bytes) : ℕ :=
  label.length / 136 + 2 + Sponge.wide Shake.Cap * if l < label.length / 136 + 2 then 1 else 0

theorem cost_blocks {c : Comp Bytes (RB Bytes Block) α} {n L b l} (h : c.QBound n) (h' : c.Cost (wLong L) 0)
    (hb : L / 136 + 1 + Sponge.wide Shake.Cap * (if l < L / 136 + 1 then 1 else 0) ≤ b) :
    c.Cost (blocksOf l) (n * b) := by
  induction h with
  | pure a n => exact .pure ..
  | sample p k n _ ih => exact .sample _ _ _ fun x => ih x (h'.of_sample x)
  | query q k n _ ih =>
    have ⟨a, e⟩ := h'.of_query
    refine Cost.query' (fun r => ih r ((e r).mono (by omega))) ?_
    have : q.length < L := by by_contra x; simp [wLong, not_lt.1 x] at a
    have := Nat.div_le_div_right (c := 136) this.le
    have e : (Shake.sponge.pad q).length = _ := Shake.length_pad q
    simp only [blocksOf, Sponge.limited, Sponge.calls, Sponge.long, Sum.elim_inr, e, add_mul]
    split_ifs at hb ⊢ <;> omega

theorem prices_of {S : Scheme Bytes (RB Bytes Block) Leak} {X : S.ClientSim} {v}
    (h : S.Costs X (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 v) (s : ShortCalls S)
    (few : ∀ st r, Leaves (fun o => ∀ y, o.1.2 = some y → y.length ≤ S.nOut) (S.finalize st r))
    (f : Leak → Leak') {l} (hl : 2 ^ 15 ≤ l) (hv : v ≤ 132 := by norm_num) :
    ((S.mapLeak f).trim num(digestBytes)).Prices (blocksOf l) (labelPrice l)
      (2 ^ 56) (2 ^ 45) (2 ^ 53) (2 ^ 38) (2 ^ 20) (2 ^ 22) :=
  have k : ∀ {α} {c : Comp Bytes (RB Bytes Block) α} {n m}, c.QBound n → c.Cost (wLong (2 ^ 22)) 0 →
      n * 30841 ≤ m → c.Cost (blocksOf l) m := fun a b e =>
    (cost_blocks a b (by rw [if_neg (by omega)]; omega)).mono e
  { derive m x := by
      simp only [Scheme.trim]; split
      exacts [(cost_blocks (h.derive m x) (s.derive m x) le_rfl).mono
        (by unfold labelPrice; split_ifs <;> omega), .pure ..]
    keyGen _ := (k (h.keyGen _) (s.keyGen _) (by norm_num)).map _
    upkeep _ := (k (h.upkeep _) (s.upkeep _) (by norm_num)).map _
    validate _ _ := (k (h.validate ..) (s.validate ..) (by norm_num)).map _
    shorten _ := k (h.shorten _) (s.shorten _) (by norm_num)
    stored _ _ := (k (h.stored ..) (s.stored ..) (by norm_num)).map _
    blind _ _ _ := (k (h.blind ..) (s.blind ..) (by norm_num)).map _
    blindEval _ _ _ := (k (h.blindEval ..) (s.blindEval ..) (by norm_num)).map _
    finalize _ _ := (k (h.finalize ..) (s.finalize ..) (by norm_num)).map _
    evaluate _ _ _ := (k (h.evaluate ..) (s.evaluate ..) (by omega)).map _
    verify _ _ _ _ := (k (h.verify ..) (s.verify ..) (by omega)).map _
    fn _ _ _ _ := k (h.fn ..) (s.fn ..) (by omega)
    few st r := Prices.leaves_bind (few st r) fun _ e => e }

noncomputable abbrev exactPrice (l : ℕ) : Srv → ℕ :=
  Srv.price (labelPrice l) (2 ^ 56) (2 ^ 45) (2 ^ 53) (2 ^ 38) (2 ^ 20) (2 ^ 22)

theorem exactPrice_le {l n} (hn : n ≤ 32) (q : Srv) :
    exactPrice l q + n * 2 ^ 22 * q.wEval ≤ q.limited l := by
  rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [exactPrice, Srv.price, Srv.limited, Srv.keccaks, Srv.long, Srv.wEval, labelPrice,
      Option.elim] <;> omega

theorem slack_eq : slack = fun N : ℕ => (N : ℝ≥0∞) ^ 2 / Fintype.card Shake.Cap := by
  funext N; rw [Shake.card_cap, slack]; norm_cast

open Consts Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) (z' : LazySizes C c k) (hn : P.nMain ≤ 32) (Good : P.PkWit → Prop)
  (g : ℕ → Leak)
include s z z' hn

/-- Anything that refines Sylvanite over every permutation plays its games up to `slack`, for
parties `Y` whose lazy form is the same and cheap. -/
theorem carries_of {Y : Parties C (proofs C.hashes c k) Leak} (g : Leak → Leak')
    (ρ₀ : ∀ H, (lazy (bridge h (proofBytes h f)) (C.wire c k) Y Good).Refines
      (scheme (C.wire c k) Y Good (bridge h (proofBytes h f))) H) {X v}
    (hY : (lazy (bridge h (proofBytes h f)) (C.wire c k) Y Good).Costs X
      (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 v) (hv : v ≤ 132)
    {l} (hl : 2 ^ 15 ≤ l) {T} (ρ : ∀ π : Equiv.Perm Shake.State, Nonempty ((T π).Refines
      ((scheme (C.wire c k) Y Good (bridge h (proofBytes h f))).mapLeak g)
      (Shake.sponge.hash π))) :
    let good := fun pk r => (goodKey (C.wire c k) Good pk r).subst (bridge h (proofBytes h f)).lower
    Carries (Shake.sponge.play T good) (((scheme (C.wire c k) Y Good
      (bridge h (proofBytes h f))).mapLeak g).play good Rom) (Shake.sponge.emul l)
      (Shake.sponge.limited l) (exactPrice l) (Pw.price (exactPrice l) (2 ^ 57)) (2 ^ 57) slack := by
  intro good
  have hc := lazy_costs_le z' (h := h) (f := f) (C.wire c k) Good
  have hs := lazy_shortCalls (bridge h (proofBytes h f)) (C.wire c k) (attempts (C.wire c k)) Good
  rw [slack_eq]
  refine Shake.sponge.carries ρ (fun H => ⟨((ρ₀ H).relabel g).trim (n := num(digestBytes)) ?_⟩)
    (fun H pk r => (lazy_goodKey h f s z H Good pk r).symm)
    (prices_of hY (lazy_shortCalls ..) ?_ g hl hv) ?_
    (fun _ => le_rfl) (by
      show _ + P.nMain * _ ≤ _
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _).trans (by norm_num))
  · intro m hm
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
    simp
  · rintro (_ | st) r
    · intro y e; cases e
    · simp only [lazy, typed, subst_map]
      refine Leaves.bind_all _ fun o y e => ?_
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact List.length_ofFn.le
  · intro pk r
    have := (cost_blocks (hc.validate pk none) (hs.validate pk none) (b := 2 ^ 15) (l := l)
      (by rw [if_neg (by omega)]; omega)).mono (m := 2 ^ 45) (by norm_num)
    simp only [lazy, typed, attempts, liftR, subst_map] at this
    simp only [goodKey, liftR, Comp.subst_bind]
    exact (cost_of_map (cost_of_map this)).bind (m := 0) fun o => by cases o <;> exact .pure ..

theorem carries {l} (hl : 2 ^ 15 ≤ l) {T} (ρ : ∀ π : Equiv.Perm Shake.State, Nonempty ((T π).Refines
      ((scheme (C.wire c k) (attempts (C.wire c k)) Good (bridge h (proofBytes h f))).mapLeak g)
      (Shake.sponge.hash π))) :
    let good := fun pk r => (goodKey (C.wire c k) Good pk r).subst (bridge h (proofBytes h f)).lower
    Carries (Shake.sponge.play T good) (((scheme (C.wire c k) (attempts (C.wire c k)) Good
      (bridge h (proofBytes h f))).mapLeak g).play good Rom) (Shake.sponge.emul l)
      (Shake.sponge.limited l) (exactPrice l) (Pw.price (exactPrice l) (2 ^ 57)) (2 ^ 57) slack :=
  carries_of h f s z z' hn Good g (fun H => lazy_refines h f s z H Good)
    (lazy_costs_le z' (C.wire c k) Good) (by norm_num) hl ρ

end Sylvanite.Final
