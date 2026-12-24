import Flurry.Witness.On
import Flurry.Witness.Join
/-! # The honest coordinator makes a key -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function

theorem pairAll {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j ∈ ({0, 1} : Finset (Fin 3)), P j := by
  intro j hj
  rcases mem_insert.1 hj with rfl | hj
  · exact h0
  · obtain rfl := mem_singleton.1 hj; exact h1
theorem other0 : ∀ j ∈ ({0, 1} : Finset (Fin 3)).erase 0, j = 1 := by decide
theorem other1 : ∀ j ∈ ({0, 1} : Finset (Fin 3)).erase 1, j = 0 := by decide
theorem one' : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
theorem sum01 {β : Type} [AddCommMonoid β] (f : Fin 3 → β) : ∑ j ∈ {0, 1}, f j = f 0 + f 1 := sum_pair (by decide)
theorem plain_two (r0 r1 : ZMod 512) (t0 t1 : Vec 6 Fq) (p0 p1 : Cover) :
    plain (rot r0 (ofPlain t0 + p0) + rot r1 (ofPlain t1 + p1) - (rot r0 p0 + rot r1 p1)) = rot r0 t0 + rot r1 t1 := by
  rw [Common.rot_add, Common.rot_add, add_add_add_comm, add_sub_cancel_right]
  have a (x y : Cover) : plain (x + y) = plain x + plain y := rfl
  have b (t : Vec 6 Fq) : plain (ofPlain t) = t := rfl
  rw [a, plain_rot, plain_rot, b, b]
theorem low_two {b : ℕ} (hb : b ≤ 23) (r0 r1 : ZMod 512) (t0 t1 : Pad b) (p0 p1 : Cover) :
    lowPart b (rot r0 (full t0 + p0) + rot r1 (full t1 + p1) - (rot r0 p0 + rot r1 p1)) = rot r0 t0 + rot r1 t1 := by
  rw [Common.rot_add, Common.rot_add, add_add_add_comm, add_sub_cancel_right, low_add hb, low_rot hb, low_rot hb, low_full hb,
    low_full hb]
variable {P : ℕ} {π1 π2 : ℝ} {piece : PMF Pair} {row : ℕ → Row} {M : Type → Type 1} [Monad M]
/-- The calls that the coordinator's two runs make. -/
def Used : Call (group P π1 π2 piece row) → Prop
  | .name .. | .peek | .vouch _ => False | .offer g i | .enter g i .. => g = [] ∧ i ∈ ({0, 1} : Finset (Fin 3)) | _ => True
variable {ask : (x : Call (group P π1 π2 piece row)) → M x.Value}
  {g : (z : Bytes ⊕ GIn (group P π1 π2 piece row)) → Low (group P π1 π2 piece row) z} {rho : Rho} {A : Mat}
  {nm K : Fin 3 → Fin 3 → PairKey} {pr : Mem (group P π1 π2 piece row) → Fin 3 → Fin 3 → PairKey}
theorem share_two (key : Fin 3 → PairKey) (i : Fin 3) (ds w sum) : shareAt g key i [] {0, 1} ds w sum =
    sum + (rot (w 0) (hv g (.pair (key 0) (.deal [] 0 i (ds 0)))) + rot (w 1) (hv g (.pair (key 1) (.deal [] 1 i (ds 1))))) := by
  refine congrArg (sum + ·) ((sum01 _).trans ?_)
  rw [if_pos (first ..), if_pos one']
/-- A finished and checked key of party i. -/
abbrev keyOf (k : Made (group P π1 π2 piece row)) (i : Fin 3) (body sum : Cover) (v : Tag) : Key (group P π1 π2 piece row) :=
  ⟨⟨[], {0, 1}, k.ds, [], []⟩, i, k.r.kid, true, body, sum, some (k.r.pk, v), true,
    fun _ => initial 2 (row #({0, 1} : Finset (Fin 3))).B #({0, 1} : Finset (Fin 3)), none⟩
variable (g rho A nm K pr) in
/-- The state after the key is made: the key is the sum of the turned pieces, and the shares are those of `Joins`. -/
def Keyed (k : Made (group P π1 π2 piece row)) (m : Mem (group P π1 π2 piece row)) (s : Secrets (group P π1 π2 piece row)) : Prop :=
  ∃ (x0 x1 : Pair) (u0 u1 : Fin 3 → Share) (b0 b1 sum : Cover) (v1 : Tag),
    let r := byPlace (G := group P π1 π2 piece row) {0, 1} (hv g (.turn k.r.kid))
    let F (i : Fin 3) := rot (r 0) (padded 2 0 (modq x0.1) u0 i) + rot (r 1) (padded 2 1 (modq x1.1) u1 i) +
      (rot (r 0) (u0 i) + rot (r 1) (u1 i))
    x0 ∈ piece.support ∧ x1 ∈ piece.support ∧ k.t = rot (r 0) (image A x0) + rot (r 1) (image A x1) ∧
    k.r.D = {0, 1} ∧ k.r.terms = [] ∧ k.r.pk = PK.encode ⟨rho, A, high k.t⟩ ∧
    m.named = nm ∧ m.next = 2 ∧ m.revealed = [] ∧ m.keys 0 = some (keyOf k 0 b0 sum k.v) ∧ m.keys 1 = some (keyOf k 1 b1 sum v1) ∧
    s.pair = pr ∧ s.F 1 = F 1 ∧ shareAt g (K 0) 0 [] {0, 1} k.ds r k.dealt = F 0 ∧
    k.v = tagAt g (K 0) 0 [] {0, 1} k.ds k.r r k.dealt
set_option maxHeartbeats 1600000 in
theorem key_run (J : Judge ask g rho A Used) (hp : ∀ m, m.named = nm → pr m = K) (hK : K 1 0 = K 0 1) {Post}
    (h : ∀ k m s, Keyed g rho A nm K pr k m s → m.vouched = [] → Post k (m, s)) :
    J.W (keyRun ask rho A) ({ Mem.empty with named := nm }, ⟨pr, 0, 0, 0⟩) Post := by
  have t2 := two (i := 0) (j := 1) (by decide)
  unfold keyRun
  refine J.did ⟨rfl, first ..⟩ (did_offer (show (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide) (hp _ rfl) fun x0 h0 s0 => ?_)
  refine J.did ⟨rfl, one'⟩ (did_offer (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide) (hp _ rfl) fun x1 h1 s1 => ?_)
  refine J.does trivial (do_h (J.does trivial (do_h ?_)))
  refine J.does trivial (do_open rfl ⟨rfl, first .., t2, rfl, Nat.zero_lt_two⟩ ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_open rfl ⟨rfl, one', t2, rfl, Nat.one_lt_two⟩ ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_agree rfl rfl ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_agree rfl rfl ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (finishes rfl rfl (hp _ rfl) (pairAll rfl rfl) fun pk v F0 hpk hv0 _ => ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (finishes rfl rfl (hp _ rfl) (pairAll rfl rfl) fun pk' v1 F1 hpk' _ hF1 => ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  obtain rfl : pk = pk' := hpk.trans hpk'.symm
  refine J.does trivial (do_check rfl rfl rfl (fun j hj => ?_) ?_)
  · obtain rfl := other0 j hj
    refine does_take ?_
    dsimp only; rw [hp _ rfl, hp _ rfl, hK]
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_check rfl rfl rfl (fun j hj => ?_) ?_)
  · obtain rfl := other1 j hj
    refine does_take ?_
    dsimp only; rw [hp _ rfl, hp _ rfl, hK]
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_h (J.does trivial (do_h (J.pure (h _ _ _ ?_ rfl)))))
  rw [pkAt, sum01, padsAt, padsAt, if_pos (first ..), if_pos one'] at hpk
  subst hpk
  refine ⟨x0, x1, fun i => hv g (.pair (K 0 i) (.deal [] 0 i (hv g (.commit (.piece [] 0) s0)).1)),
    fun i => hv g (.pair (K 1 i) (.deal [] 1 i (hv g (.commit (.piece [] 1) s1)).1)), _, _, _, v1, h0, h1, plain_two _ _ _ _ _ _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hF1.trans ((share_two ..).trans ?_), (share_two ..).trans ?_, hv0⟩
  · rw [hK]; rfl
  · rw [← hK]; rfl
end Flurry.Wit
