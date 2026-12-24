import Refine.GyreHelped.Proof.OracleMid
/-! # The host between under one function -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

attribute [-simp] List.ofFn_succ
variable {N : ℕ} {C : Finset (Fin N)} (key : Fin N → Fin N → Bytes) (g : (z : Point) → z.V N)

/-- The values of the spots under `g` and the pair keys. -/
def spotVal : (z : Spot C) → z.V
  | .pub z => g z
  | .grp d => fun x => (g (.head (padInp (key x.1.1 x.1.2) x.1.1 x.1.2 d)), g (.tail (padInp (key x.1.1 x.1.2) x.1.1 x.1.2 d)))
  | .seed d j => g (.head (drawInp (key j j) d j.1))

theorem gather_via {Q Q' ι A : Type} {R : Q → Type} {R' : Q' → Type} [Zero A] (h : (x : Q) → Prog Q' R' (R x)) {f : ι → Prog Q R A}
    {v : ι → A} (e : ∀ i, (f i).via h = pure (v i)) (l : List ι) : (gather f l).via h = pure fun i => if i ∈ l then v i else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [gather, via_bind, e, ih, pure_bind, via_pure]
    congr 1; funext k
    by_cases c : k = i
    · subst c; simp
    · simp [c]
theorem ren_via (z : Spot C) : ((ren key z).via fun z => pure (g z) : Pg _) = pure (spotVal key g z) := by
  cases z with
  | pub z => exact via_call _ _
  | seed d j => exact via_call _ _
  | grp d =>
    rw [ren, gather_via _ (v := spotVal key g (.grp d)) fun x => by simp only [via_bind, via_call, pure_bind, via_pure]; rfl]
    simp
/-- A program on spots, run under `g`. -/
abbrev under {α : Type} (p : Split C α) : Pg α := p.via fun z => pure (spotVal key g z)
theorem under_pub {α : Type} (p : Reading N α) : under (C := C) key g (pub p) = p.via fun z => pure (g z) := by
  rw [pub, under, via_via]; simp only [via_call]; rfl

theorem of_values (l : Bytes) (p : List Bytes) : (Oracles.of g).values l p = joinParts (g (.head (l, p))) (g (.tail (l, p))) := by
  unfold Oracles.of; dsimp only
theorem joinParts_head (h : Head) (t : Tail N) (c : Fin 640) : joinParts h t c = h c := by
  unfold joinParts
  rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact c.2), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact c.2),
    List.getElem_ofFn]

/-- The digest after a message and replies, the newest first. -/
def linkOf (O : Oracles) (id : Name) (msg : Bytes) : List (List Fq) → Bytes
  | [] => firstLink O id msg
  | r :: l => nextLink O (linkOf O id msg l) r
theorem chain_via (id : Name) (msg : Bytes) (l : List (List Fq)) :
    ((chain id msg l).via fun z => pure (g z) : Pg _) = pure (linkOf (.of g) id msg l) := by
  induction l with
  | nil => simp only [chain, via_bind, via_call, pure_bind, via_pure]; rfl
  | cons r l ih => simp only [chain, via_bind, via_call, pure_bind, via_pure, ih]; rfl
/-- The part of a pad that the pairs with the holders `l` give. -/
def padSum (O : Oracles) (k : Fin N → Bytes) (j : Fin N) (d : Bytes) (l : List (Fin N)) : ℕ → Fq := fun c =>
  (l.map fun i => (if j < i then 1 else -1) * O.values (label "pad") [k i, le 4 (min j i : Fin N), le 4 (max j i : Fin N), d] c).sum
theorem padFrom_via (k : Fin N → Bytes) (j : Fin N) (d : Bytes) (l : List (Fin N)) :
    ((padFrom k j d l).via fun z => pure (g z) : Pg _) = pure (padSum (.of g) k j d l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [padFrom, via_bind, via_call, pure_bind, via_pure, ih]
    refine congrArg pure (funext fun c => ?_)
    simp only [padSum, List.map_cons, List.sum_cons, of_values, padInp]
theorem relayWith_via {P : Setting} {Q Q' τ ω : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x))
    (C : Finset (Fin P.N)) (st : (Fin P.N → Signer P) × ω) (j small step) (known : Option τ) (answer : τ → Prog Q R (Bytes × ω)) :
    (relayWith C st j small step known answer).via h = relayWith C st j small step known fun x => (answer x).via h := by
  unfold relayWith
  rw [via_ite, via_ite]
  refine if_congr .rfl rfl (if_congr .rfl rfl ?_)
  split
  · simp only [via_bind, via_pure]
  · rfl

/-! ## Pads, seeds and `G` of the specification -/
section Values
variable {P : Setting} {C : Finset (Fin P.N)} {pair hidden : Pairs P.N (Fin 32 → Fin 256)} {g : (z : Point) → z.V P.N} {y : HolderKey P}
  {S : List (Fin P.N)} {d : Bytes} (hy : y.holder = pairKey C pair hidden y.me) (hC : y.me ∉ C)
include hy hC
theorem stream_pair {i} (hi : i ≠ y.me) (hi' : i ∉ C) :
    (Oracles.of g).values (label "pad") [y.holder i, le 4 (min y.me i : Fin P.N), le 4 (max y.me i : Fin P.N), d] =
      streamOf (spotVal (C := C) (pairKey C pair hidden) g (.grp d)) (min y.me i) (max y.me i) := by
  have key (a b : Fin P.N) (t : a < b) (ha : a ∉ C) (hb : b ∉ C) :
      padInp (pairKey C pair hidden a b) a b d = (label "pad", [ofFn (hidden a b), le 4 a, le 4 b, d]) := by
    simp only [padInp, pairKey, ha, hb, or_self, if_false, min_eq_left t.le, max_eq_right t.le]
  rw [hy, of_values, pairKey, if_neg (by simp [hC, hi'])]
  rcases lt_or_gt_of_ne hi with t | t
  · rw [min_eq_right t.le, max_eq_left t.le, streamOf, dif_pos ⟨t, hi', hC⟩, ← key _ _ t hi' hC]; rfl
  · rw [min_eq_left t.le, max_eq_right t.le, streamOf, dif_pos ⟨t, hC, hi'⟩, ← key _ _ t hC hi']; rfl
theorem real_seed : y.seed (.of g) d = seedOf (spotVal (C := C) (pairKey C pair hidden) g (.seed d ⟨y.me, hC⟩)) := by
  rw [HolderKey.seed, seedOf, hy, of_values]
  exact congrArg elem (funext fun b => joinParts_head _ _ (⟨b, by omega⟩ : Fin 640))
omit hy hC
theorem real_lock (j : Fin P.N) (s : F11) : unlocking (.of g) d j s = g (.head (lockInp d j s)) := by
  funext c
  rw [unlocking, of_values]
  exact joinParts_head _ _ c

variable {O : Oracles} {u : Hon C → Blk P.N} {k : Fin P.N → Bytes} (hC : y.me ∉ C) (nd : S.Nodup) (hj : y.me ∈ S)
  (hk : ∀ i ∈ C, y.holder i = k i) (hu : ∀ i ≠ y.me, i ∉ C →
    O.values (label "pad") [y.holder i, le 4 (min y.me i : Fin P.N), le 4 (max y.me i : Fin P.N), d] = streamOf u (min y.me i) (max y.me i))
include hC nd hj hk hu
theorem real_pad {Γ : Type} [AddCommGroup Γ] (v : Pairs P.N Γ) (ev : Γ →+ Fq) (c : ℕ) (h : ∀ a b, streamOf u a b c = ev (v a b)) :
    y.pad O S d c = ev (padsOf (S.toFinset \ C) v y.me) + padSum O k y.me d (S.filter (· ∈ C)) c := by
  rw [← padsOf_read (mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hC⟩), HolderKey.pad, padSum, ← List.sum_toFinset _ (nd.filter _),
    ← sum_filter_add_sum_filter_not _ (· ∉ C)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr (by ext; simp; try tauto) fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hi
    rw [hu i h1 (mem_sdiff.1 h2).2, h]
  · refine sum_congr (by ext i; simp; exact fun _ t e => hC (e ▸ t)) fun i hi => ?_
    rw [hk i (by simpa using hi : i ∈ S ∧ i ∈ C).2]
theorem real_one : (fun c : Fin 308 => y.pad O S d c) =
    padsOf (S.toFinset \ C) (conv1 u) y.me + fun c : Fin 308 => padSum O k y.me d (S.filter (· ∈ C)) c := by
  funext c
  exact real_pad hC nd hj hk hu (conv1 u) (Pi.evalAddMonoidHom _ c) c fun _ _ => rfl
theorem real_two : ((fun i => y.pad O S d i, fun i => y.pad O S d (1280 + i)) : Vec 5 Fq × Vec 6 Fq) =
    padsOf (S.toFinset \ C) (conv2 u) y.me + (fun i : Fin (5 * 256) => padSum O k y.me d (S.filter (· ∈ C)) i,
      fun i : Fin (6 * 256) => padSum O k y.me d (S.filter (· ∈ C)) (1280 + i)) := by
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · exact real_pad hC nd hj hk hu (conv2 u) ((Pi.evalAddMonoidHom _ c).comp (AddMonoidHom.fst _ _)) c fun _ _ => rfl
  · exact real_pad hC nd hj hk hu (conv2 u) ((Pi.evalAddMonoidHom _ c).comp (AddMonoidHom.snd _ _)) (1280 + c) fun _ _ => rfl
theorem real_three (x : Third P.N) : Third.flat S (x + .of S (y.pad O S d)) =
    Third.flat S (x + padsOf (S.toFinset \ C) (conv3 S u) y.me + .of S (padSum O k y.me d (S.filter (· ∈ C)))) := by
  refine flat_third_congr (funext fun c => ?_) fun i hi => ?_
  · simp only [Third.of, Prod.fst_add, Pi.add_apply, add_assoc]
    refine congrArg (x.1 c + ·) ?_
    exact real_pad hC nd hj hk hu (conv3 S u) ((Pi.evalAddMonoidHom _ c).comp (AddMonoidHom.fst _ _)) c fun _ _ => rfl
  · simp only [Third.of, Prod.snd_add, Pi.add_apply, add_assoc, elemsAt, if_pos hi]
    refine congrArg (x.2 i + ·) ?_
    rw [← elem_coords ((padsOf (S.toFinset \ C) (conv3 S u) y.me).2 i), ← elem_add]
    refine congrArg elem (funext fun b => ?_)
    let ev : Third P.N →+ Fq := ⟨⟨fun x => coords (x.2 i) b, by simpa using congrFun (coords_smul 0 0) b⟩, fun x z => by
      simp only [Prod.snd_add, Pi.add_apply, coords_add]⟩
    exact real_pad hC nd hj hk hu (conv3 S u) ev _ fun a a' => by
      show _ = coords (elemsAt S _ 640 i) b
      rw [elemsAt, if_pos hi, coords_elem, Nat.add_assoc]
end Values
end Refine.GyreHelped
