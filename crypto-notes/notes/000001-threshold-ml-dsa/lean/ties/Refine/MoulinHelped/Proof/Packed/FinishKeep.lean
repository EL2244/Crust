import Refine.MoulinHelped.Proof.Packed.Claims
import Refine.MoulinHelped.Proof.Packed.FinishBase
open Common Refine.Moulin Moulin MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # Round 12 of a packed batch: the outputs, and the first coins of the check -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (RelationsIs)
open Refine.Helped.Check (entry_q join_bytes d_val dq_val)
variable {G : Setup} {X : Tables} {role : Role} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed} {t : MoulinHelped.Task G} {i : Party G}

theorem shown_last (t : MoulinHelped.Task G) : openedIn t 11 = 244 * attemptGroups t := by simp [openedIn, Packed.ahead, zeroed]; omega
/-- The value in clear of show j of round 11 at slot s. -/
def clearAt (t : MoulinHelped.Task G) (γ : ℕ → Broadcast G) (s j : ℕ) : Fp := ((γ 11).word (t.slots * j + s)).1
theorem ends_eq (hT : 0 < attemptGroups t) (s : ℕ) : ends t γ s = if ∀ j < 2 * attemptGroups t, clearAt t γ s j = 0 ∨ clearAt t γ s j = 1
    then some (coinsOf (attemptGroups t) ((List.range (244 * attemptGroups t)).map (got t γ s))) else none := by
  obtain ⟨k, e, hk⟩ := opens_end (coinBit t) hT (lessAt t) (hotAt t)
  have n : (endClaims (coinBit t) (attemptGroups t) (lessAt t) (hotAt t)).length = 244 * attemptGroups t := by
    simp [endClaims, List.length_flatMap]; omega
  have a (j) (hj : j < 2 * attemptGroups t) : shownOf ((List.range (244 * attemptGroups t)).map (got t γ s)) j = clearAt t γ s j := by
    rw [shownOf, List.getD_eq_getElem _ _ (by simp; omega)]; simp [got, clearAt]
  rw [ends, prog_seven hT, e]
  dsimp only
  rw [hk _ (by simp), n]
  dsimp only
  by_cases c : ∀ j < 2 * attemptGroups t, clearAt t γ s j = 0 ∨ clearAt t γ s j = 1
  · rw [if_pos c, if_pos fun j hj => a j hj ▸ c j hj]; rfl
  · rw [if_neg c, if_neg fun u => c fun j hj => a j hj ▸ u j hj]
theorem test_last (F : Facts t) : Test t γ 11 ↔ ∀ n < 2 * attemptGroups t * t.slots, ((γ 11).word n).1 = 0 ∨ ((γ 11).word n).1 = 1 := by
  have k := F.k2
  simp only [Test, show ¬ 11 = 3 by decide, if_false, if_true, ends_eq F.T_le.1, Option.isSome_ite]
  refine ⟨fun h n hn => ?_, fun h s hs j hj => h _ (by nlinarith)⟩
  have := h (n % t.slots) (Nat.mod_lt _ (by omega)) (n / t.slots) ((Nat.div_lt_iff_lt_mul (by omega)).2 hn)
  rwa [clearAt, Nat.div_add_mod] at this
/-- The coin of attempt τ is the first of two candidates whose bit is 1. -/
theorem coin_eq (F : Facts t) (h : Test t γ 11) {τ : ℕ} (hτ : τ < t.attempts) : coinOf t γ τ =
    ([2 * (τ / t.slots), 2 * (τ / t.slots) + 1].find? (clearAt t γ (τ % t.slots) · = 1)).map fun c j =>
      if j < 121 then (got t γ (τ % t.slots) (2 * attemptGroups t + 121 * c + j)).2 else 0 := by
  have k := F.k2
  have g : τ / t.slots < attemptGroups t := (Nat.div_lt_iff_lt_mul (by omega)).2 (by have := F.T_k.1; rw [Nat.mul_comm]; omega)
  have s := (show ∀ s < t.slots, (ends t γ s).isSome from h) _ (Nat.mod_lt τ (by omega))
  rw [ends_eq F.T_le.1, Option.isSome_ite] at s
  rw [coinOf, if_pos hτ, ends_eq F.T_le.1, if_pos s, Option.bind_some, coinsOf, if_pos g]
  have a (j) (hj : j < 244 * attemptGroups t) : ((List.range (244 * attemptGroups t)).map (got t γ (τ % t.slots))).getD j 0 = got t γ (τ % t.slots) j := by
    rw [List.getD_eq_getElem _ _ (by simpa)]; simp
  have b (c) (hc : c < 2 * attemptGroups t) : heldOf (((((List.range (244 * attemptGroups t)).map (got t γ (τ % t.slots))).drop (2 * attemptGroups t)).drop (121 * c)).take 121) =
      fun j => if j < 121 then (got t γ (τ % t.slots) (2 * attemptGroups t + 121 * c + j)).2 else 0 := funext fun j => by
    rw [heldOf, List.drop_drop]
    split
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
  simp only [List.find?_cons, List.find?_nil, shownOf, a _ (show 2 * (τ / t.slots) < _ by omega), a _ (show 2 * (τ / t.slots) + 1 < _ by omega)]
  have u (j) : (got t γ (τ % t.slots) j).1 = clearAt t γ (τ % t.slots) j := rfl
  simp only [u]
  cases decide (clearAt t γ (τ % t.slots) (2 * (τ / t.slots)) = 1)
  · cases decide (clearAt t γ (τ % t.slots) (2 * (τ / t.slots) + 1) = 1)
    · rfl
    · exact congrArg some (b (2 * (τ / t.slots) + 1) (by omega))
  · exact congrArg some (b (2 * (τ / t.slots)) (by omega))

theorem tie_spec (K : KeptAs role t i o p) (hu : p.tied.val = []) {clear : Slice U64}
    (hc : Fps clear.val (t.slots * openedIn t 11) fun n => ((γ 11).word n).1) : packed.finish.Packed.tie p clear ⦃ q => ∃ s : alloc.vec.Vec U64,
      q = { p with tied := s } ∧ if Holder role t i then Fps s.val (t.slots * openedIn t 11)
        fun e => eval t i o (got t γ (e / openedIn t 11) (e % openedIn t 11)).2 else s.val = [] ⦄ := by
  have L := K.layout; have F := L.facts; have mx := L.max; have sl := shown_last t; have T := F.T_le; have k := F.k63; have k2 := F.k2
  have ek := L.k; have eg := L.groups; have ck := @count_kept G t; have tp : top t true = rest t true + 2816 + 256 * t.attempts := rfl
  have b : t.slots * openedIn t 11 ≤ 63 * (244 * 16) := Nat.mul_le_mul k (by omega)
  unfold packed.finish.Packed.tie packed.finish.Packed.tie_loop
  refine spec_bind (L.shown_spec _ (by simp) (by simp)) fun count ec => spec_bind K.holds fun h hh => ?_
  replace ec : count.val = openedIn t 11 := ec
  have run (n : Usize) (hn : n.val = if Holder role t i then t.slots * openedIn t 11 else 0) :
      loop (fun (it, s) => packed.finish.Packed.tie_loop.body p.kept clear p.l count it s) (⟨0#usize, n⟩, p.tied) ⦃ (s : alloc.vec.Vec U64) =>
        Fps s.val n.val fun e => eval t i o (got t γ (e / openedIn t 11) (e % openedIn t 11)).2 ⦄ := by
    refine index_loop _ (fun m (s : alloc.vec.Vec U64) => Fps s.val m
      fun e => eval t i o (got t γ (e / openedIn t 11) (e % openedIn t 11)).2) _ _ _ _ (by simp) (hu ▸ Fps.nil _) ?_ ?_
    · intro m it it' s hm u J
      have hk := K.kept
      split at hn
      swap
      · omega
      rw [if_pos ‹_›] at hk
      have := J.1
      simp only [packed.finish.Packed.tie_loop.body, u, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨j, ej⟩
      step as ⟨g, eg'⟩
      rw [ec] at ea ej
      have a1 : a.val < t.slots := by rw [ea]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have j1 : j.val < 244 * attemptGroups t := by rw [ej, ← sl]; exact Nat.mod_lt _ (by omega)
      refine spec_bind (Pₘ := fun y => Fp1 y (eval t i o (if j.val < 2 * attemptGroups t then 0 else
        cell true (tieAt t (Packed.tiedOf t (γ 3) 11 j.val) a.val)))) ?_ fun y hy => ?_
      · split
        · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 Circ.zero_fp
        · rw [if_neg (by scalar_tac)]
          simp only [secret_deref, Std.lift, bind_tc_ok]
          refine spec_bind (L.tied_of_spec (r := γ 3) _ 11#usize j (by simp) fun _ => ⟨by scalar_tac, by omega⟩) fun z ez => ?_
          have z1 : z.val < 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t := by
            rw [ez]; simp only [Packed.tiedOf]; rw [if_neg (by simp)]; scalar_tac
          have := F.tieAt_lt z1 a1
          have c3 : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (by have := F.c_le; omega) F.cands_le.1
          refine spec_bind (L.tie_at_spec z a (by omega) (by omega)) fun w ew => spec_mono (fps_vec hk w (by omega)) fun y hy => ?_
          rw [ew, ez] at hy; exact hy
      have kj : p.l.k.val * j.val + a.val < t.slots * openedIn t 11 := by rw [ek, sl]; nlinarith
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      refine spec_bind (fps_slice hc i2 (by omega)) fun f hf => spec_bind (fp_add_spec y f hy.1 hf.1) fun z hz =>
        spec_bind (secret_push _ s z (by omega)) fun s' es => (spec_ok _).2 ⟨_, rfl, es ▸ J.push ⟨hz.1, hz.2.trans ?_⟩⟩
      rw [show fpOf y = _ from hy.2, show fpOf f = _ from hf.2, e2, e1, ek, ← ea, ← ej]
      simp [got, eval]
      exact (mul_one _).symm
    · intro it it' s u J
      simp only [packed.finish.Packed.tie_loop.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, J⟩
  by_cases c : Holder role t i
  · rw [if_pos (by simp [hh, c])]
    refine spec_bind (Pₘ := fun z => z.1 = p.l ∧ z.2.1 = p.l ∧ z.2.2.val = t.slots * openedIn t 11) ?_ ?_
    · have : p.l.k.val * count.val = t.slots * openedIn t 11 := by rw [ek, ec]
      step as ⟨n, en⟩; omega
    rintro ⟨_, _, n⟩ ⟨rfl, rfl, en⟩
    exact spec_bind (run n (by rwa [if_pos c])) fun s hs => (spec_ok _).2 ⟨s, rfl, by rw [if_pos c]; exact en ▸ hs⟩
  · rw [if_neg (by simp [hh, c]), bind_tc_ok]
    exact spec_bind (run 0#usize (by rw [if_neg c]; rfl)) fun s hs => (spec_ok _).2 ⟨s, rfl, by rw [if_neg c]; exact List.length_eq_zero_iff.1 hs.1⟩
theorem kept_nonce_spec (K : KeptAs role t i o p) {r : Broadcast G} (hn : Holder role t i → Fps p.nonces.val (t.slots * polysPerVector t)
    fun e => eval t i o (nonceSlot t r (e % polysPerVector t) (e / polysPerVector t))) (τ : Usize) (hτ : τ.val < t.attempts) :
    p.nonce τ ⦃ (s : alloc.vec.Vec U64) => if Holder role t i then Fps s.val 2816 fun g => eval t i o (nonceCoeffs t r τ.val g) else s.val = [] ⦄ := by
  have L := K.layout; have F := L.facts; have mx := L.max; have k := F.k63; have K32 := F.K32; have B := F.B_le; have cp := F.c_pos
  have co := coordinates_val
  unfold packed.Packed.nonce packed.Packed.nonce_loop
  rw [none_ok, bind_tc_ok]
  refine spec_bind K.holds fun h hh => ?_
  by_cases c : Holder role t i
  · rw [if_pos (by simp [hh, c]), bind_tc_ok]
    simp only [if_pos c]
    refine index_loop _ (fun m (s : alloc.vec.Vec U64) => Fps s.val m fun g => eval t i o (nonceCoeffs t r τ.val g)) _ _ _ _ (by simp) (Fps.nil _) ?_ ?_
    · intro g it it' s hg u J
      rw [co] at hg
      have := J.1
      simp only [packed.Packed.nonce_loop.body, u, bind_tc_ok, secret_deref]
      refine spec_bind (L.coordinate_spec τ g (by omega) (by omega)) fun a ha => ?_
      step as ⟨y, ey⟩
      step as ⟨z, ez⟩
      have y1 : y.val = polysPerUnit t * (11 * τ.val + g.val / 256) + g.val % 256 % polysPerUnit t :=
        ey ▸ Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[0]?) ha))
      have z1 : z.val = g.val % 256 / polysPerUnit t := ez ▸ Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[1]?) ha))
      have y2 : y.val < polysPerVector t := by
        have := Nat.mod_lt (g.val % 256) (show 0 < polysPerUnit t by omega)
        have : polysPerUnit t * (11 * τ.val + g.val / 256 + 1) ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (by omega)
        rw [y1, polysPerVector, show 11 * polysPerUnit t * t.attempts = polysPerUnit t * (11 * t.attempts) by ring]; rw [Nat.mul_succ] at this; omega
      have z2 : z.val < t.slots := by rw [z1]; exact Nat.div_lt_of_lt_mul (by have := F.c_k.1; omega)
      have w : p.l.b.val * z.val + y.val < t.slots * polysPerVector t := by rw [L.b]; nlinarith
      have : t.slots * polysPerVector t ≤ 63 * (11 * 128 * 32) := Nat.mul_le_mul k B
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      refine spec_bind (fps_vec (hn c) i2 (by omega)) fun f hf => spec_bind (secret_push _ s f (by omega)) fun s' es =>
        (spec_ok _).2 ⟨_, rfl, es ▸ J.push ?_⟩
      rwa [e2, e1, L.b, Nat.mul_add_mod, Nat.mod_eq_of_lt y2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt y2, add_zero, y1, z1,
        show nonceSlot t r _ _ = nonceCoeffs t r τ.val g.val by simp [nonceCoeffs, below, hg]] at hf
    · intro it it' s u J
      simp only [packed.Packed.nonce_loop.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, co ▸ J⟩
  · rw [if_neg (by simp [hh, c]), bind_tc_ok]
    simp only [if_neg c]
    refine index_loop _ (fun _ (s : alloc.vec.Vec U64) => s.val = []) _ _ _ _ le_rfl rfl (fun _ _ _ _ u => absurd u (by simp)) ?_
    intro it it' s u J
    simp only [packed.Packed.nonce_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩
theorem holds_piece {l : List U32} {n a k : ℕ} {z y : Vals} (h : HoldsQ l n z) (hk : a + k ≤ n) (e : ∀ j < k, (y j).2 = (z (a + j)).2) :
    HoldsQ (l.slice a (a + k)) k y := by
  have ll : l.length = n := by simpa [nats] using congrArg List.length h
  refine List.ext_getElem (by simp [nats, List.slice]; omega) fun j h1 h2 => ?_
  have := List.getElem_of_eq h (i := a + j) (by simp at h2; simp [nats]; omega)
  simpa [nats, List.slice, e j (by simpa using h2)] using this
/-- A part of points mod q that a holder has, and that another role has not. -/
theorem part_q {c : Prop} [Decidable c] {all : Slice U32} {m : ℕ} {z y : Vals} (h : if c then HoldsQ all.val m z else all.val = [])
    (first count : Usize) (hm : first.val + count.val ≤ m) (e : ∀ j < count.val, (y j).2 = (z (first.val + j)).2) :
    packed.finish.part all first count ⦃ s => if c then HoldsQ s.val count.val y else s.val = [] ⦄ := by
  split at h
  · have ll : all.val.length = m := by simpa [nats] using congrArg List.length h
    refine spec_mono (part_spec all first count fun _ => ll ▸ hm) fun s hs => ?_
    rw [if_pos ‹_›, hs]; exact holds_piece h hm e
  · refine spec_mono (part_spec all first count fun u => absurd h u) fun s hs => ?_
    rw [if_neg ‹_›, hs, h]; simp [List.slice]
theorem points_p (hk : i ∈ t.holders) {l : List U64} {n : ℕ} {f : ℕ → Fp} {z : Vals} (h : if Holder role t i then Fps l n f else l = [])
    (e : ∀ j < n, f j = (z j).1) : PointsP role l n z := by
  unfold PointsP; split
  · rwa [if_neg fun u => u.1 ‹_›] at h
  · rw [if_pos ⟨‹_›, hk⟩] at h; exact (h.congr e).holds
theorem points_q (hk : i ∈ t.holders) {l : List U32} {n : ℕ} {z : Vals} (h : if Holder role t i then HoldsQ l n z else l = []) : PointsQ role l n z := by
  unfold PointsQ; split
  · rwa [if_neg fun u => u.1 ‹_›] at h
  · rwa [if_pos ⟨‹_›, hk⟩] at h
/-- What the attempts are made from. -/
structure Ending (role : Role) (t : MoulinHelped.Task G) (i : Party G) (γ : ℕ → Broadcast G) (o : PartyState G) (p : packed.Packed) : Prop extends KeptAs role t i o p where
  images : HoldsQ p.images.val (1536 * t.attempts) (γ 7).word
  nonces : Holder role t i → Fps p.nonces.val (t.slots * polysPerVector t) fun e => eval t i o (nonceSlot t (γ 3) (e % polysPerVector t) (e / polysPerVector t))
  correlations : if Holder role t i then Fps p.correlations.val (256 * t.attempts) fun e => eval t i o (keptValue t (2816 + e)) + ((γ 7).sum e).1
    else p.correlations.val = []
  tied : if Holder role t i then Fps p.tied.val (t.slots * openedIn t 11)
    fun e => eval t i o (got t γ (e / openedIn t 11) (e % openedIn t 11)).2 else p.tied.val = []
  keptQ : if Holder role t i then HoldsQ p.kept_q.val (Packed.count t true).2 (Packed.points t i o true) else p.kept_q.val = []
theorem made_spec (E : Ending role t i γ o p) (hT : Test t γ 11) (hl : LayoutIs.Lives t (γ 3) e.audit.live.val) {clear : Slice U64}
    (hc : Fps clear.val (t.slots * openedIn t 11) fun n => ((γ 11).word n).1) (τ : Usize) (hτ : τ.val < t.attempts) :
    packed.finish.Packed.made p e clear τ ⦃ r => i ∈ t.holders →
      Option.Rel (fun m y => MadeIs role ((ended t γ).out i o) (γ 7).word τ.val y m) r ((ended t γ).revealed τ.val) ⦄ := by
  have L := E.layout; have F := L.facts; have mx := L.max; have sl := shown_last t; have T := F.T_le; have k := F.k63; have k2 := F.k2
  have ek := L.k; have eg := L.groups; have K32 := F.K32; have co := coordinates_val; have n256 := n_val; have ca := F.cands_le.1
  have ce := coin_eq F hT hτ
  have g1 : τ.val / t.slots < attemptGroups t := (Nat.div_lt_iff_lt_mul (by omega)).2 (by have := F.T_k.1; rw [Nat.mul_comm]; omega)
  have s1 : τ.val % t.slots < t.slots := Nat.mod_lt _ (by omega)
  unfold packed.finish.Packed.made
  step as ⟨s, es⟩
  step as ⟨g, eg'⟩
  rw [ek] at es eg'
  rw [← es, ← eg'] at ce; rw [← eg'] at g1; rw [← es] at s1
  have m1 : t.slots * (2 * g.val + 1) + s.val < t.slots * openedIn t 11 := by rw [sl]; nlinarith
  have m2 : t.slots * openedIn t 11 ≤ 63 * (244 * 16) := Nat.mul_le_mul k (by omega)
  have m3 : p.l.k.val * 2 * g.val = t.slots * (2 * g.val) := by rw [ek]; ring
  have m4 := Nat.mul_add_one t.slots (2 * g.val)
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (Usize.mul_spec (x := i2) (y := g) (by rw [e2]; omega)) fun i3 e3 => ?_
  rw [e2, m3] at e3
  step as ⟨i4, e4⟩
  refine spec_bind (fps_slice hc i4 (by omega)) fun f hf => ?_
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (Usize.mul_spec (x := p.l.k) (y := i6) (by rw [ek, e6, e5]; omega)) fun i7 e7 => ?_
  rw [ek, e6, e5] at e7
  step as ⟨i8, e8⟩
  refine spec_bind (fps_slice hc i8 (by omega)) fun f1 hf1 => ?_
  rw [e4, e3] at hf; rw [e8, e7] at hf1
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (first_one_spec _ 0#usize 2#usize (n := 2) (f := fun j => clearAt t γ s.val (2 * g.val + j))
    (((Fps.nil _).push hf).push hf1) (by simp) (by simp)) fun b ⟨_, b2, b3, b4⟩ => ?_
  replace b2 : b.val ≤ 2 := b2
  step as ⟨c, ec⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  have told : (ended t γ).revealed τ.val = (coinOf t γ τ.val).map fun _ => 0 := rfl
  split
  · have : b.val = 2 := by scalar_tac
    have n0 : ¬ clearAt t γ s.val (2 * g.val) = 1 := b3 0 (by simp) (by omega)
    have n1 : ¬ clearAt t γ s.val (2 * g.val + 1) = 1 := b3 1 (by simp) (by omega)
    exact (spec_ok _).2 fun _ => by rw [told, ce]; simp [n0, n1]
  have b5 : b.val < 2 := by scalar_tac
  replace ce : coinOf t γ τ.val = some fun j => if j < 121 then (got t γ s.val (2 * attemptGroups t + 121 * c.val + j)).2 else 0 := by
    have := b4 b5
    rw [ce, ec, e1]
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with u | u <;> rw [u] at this ⊢
    · simp [show clearAt t γ s.val (2 * g.val) = 1 from this]
    · simp [show ¬ clearAt t γ s.val (2 * g.val) = 1 from b3 0 (by simp) (by omega), this]
  have li : p.images.val.length = 1536 * t.attempts := by simpa [nats] using congrArg List.length E.images
  have lk : fips.LEN_K = ok 1536#usize := by
    obtain ⟨r, u, h⟩ := spec_imp_exists (show fips.LEN_K ⦃ r => r.val = 1536 ⦄ by unfold fips.LEN_K fips.K fips.N; step*)
    rw [u, show r = 1536#usize from UScalar.eq_of_val_eq h]
  simp only [lk, bind_tc_ok, secret_deref, secret_new]
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨i16, e16⟩
  step as ⟨s2, es2⟩
  refine spec_bind (to_vec_any _ (fun _ => rfl) _) fun v ev => spec_bind (kept_nonce_spec E.toKeptAs E.nonces τ hτ) fun s3 h3 => ?_
  have : ntt.N.val * τ.val = 256 * τ.val := by rw [n256]
  step as ⟨i17, e17⟩
  refine spec_bind (part_fps (by rw [deref_val]; exact E.correlations) i17 _ (by omega)) fun s5 h5 =>
    spec_bind (to_vec_any _ (fun _ => rfl) _) fun v2 ev2 => spec_bind (L.shown_spec _ (by simp) (by simp)) fun i18 e18 => ?_
  replace e18 : i18.val = openedIn t 11 := e18
  have m5 : i18.val * s.val + openedIn t 11 ≤ t.slots * openedIn t 11 := by
    rw [e18, ← Nat.mul_add_one, Nat.mul_comm]; exact Nat.mul_le_mul_right _ s1
  step as ⟨i19, e19⟩
  step as ⟨i20, e20⟩
  step as ⟨i21, e21⟩
  step as ⟨i22, e22⟩
  refine spec_bind (Usize.mul_spec (x := i22) (y := c) (by rw [e22]; omega)) fun i23 e23 => ?_
  rw [e22] at e23
  step as ⟨i24, e24⟩
  step as ⟨i25, e25⟩
  refine spec_bind (part_fps (by rw [deref_val]; exact E.tied) i24 i25 (by omega)) fun s8 h8 =>
    spec_bind (to_vec_any _ (fun _ => rfl) _) fun v4 ev4 => ?_
  have := hl.2
  step as ⟨i26, e26⟩
  have lv : i26.val = candidateOf t (γ 3) τ.val ∧ i26.val < t.candidates := by
    have h1 : τ.val < (nats e.audit.live.val).length := by simp [nats]; omega
    have h2 : i26.val = (nats e.audit.live.val)[τ.val] := by simp [nats, e26]
    refine ⟨by rw [candidateOf, ← hl.1, List.getD_eq_getElem _ _ h1, h2], ?_⟩
    have := List.getElem_mem h1
    rw [← h2, hl.1] at this
    exact List.mem_range.1 (List.mem_filter.1 this).1
  have : dist.COORDINATES.val * i26.val = 2816 * i26.val := by rw [co]
  step as ⟨i27, e27⟩
  refine spec_bind (part_q (y := (ended t γ).out i o (.nonce τ.val)) (by rw [deref_val]; exact E.keptQ) i27 _
    (by simp only [Packed.count, if_true]; omega) fun j hj => ?_) fun s11 h11 => spec_bind (to_vec_any _ (fun _ => rfl) _) fun v6 ev6 =>
      (spec_ok _).2 fun hk => ?_
  · simp [ended, ce, co ▸ hj, e27, co, lv.1]
  rw [told, ce]
  refine .some ⟨?_, .inr ⟨rfl, rfl⟩, points_p hk h3 fun j _ => by simp [ended, outs, ce], ev2 ▸ points_p hk (n256 ▸ h5) fun j hj => ?_,
    ev4 ▸ points_p hk (e25 ▸ h8) fun j hj => ?_, ev6 ▸ points_q hk (co ▸ h11)⟩
  · rw [ev, es2, show i16.val = i13.val + 1536 by omega]
    exact holds_piece E.images (by omega) fun j _ => by rw [e13]; rfl
  · simp [ended, outs, ce, hj, e17, n256, eval, add_assoc]
    exact (mul_one _).symm
  · have : i24.val + j = openedIn t 11 * s.val + (2 * attemptGroups t + 121 * c.val + j) := by rw [← e18]; omega
    rw [this, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [ended, outs, ce, hj]
theorem entry_if_q {c : Prop} [Decidable c] {s : Slice U32} {m : ℕ} {z : Vals} (h : if c then HoldsQ s.val m z else s.val = [])
    (hm : m ≤ 2 ^ 20) : channel.entry field.Fq.Insts.Moulin_coreFieldScalar s ⦃ y => (show alloc.vec.Vec U8 from y).val.length ≤ 2 ^ 24 ∧
      (c → bytes (show alloc.vec.Vec U8 from y).val = MoulinHelped.pack [(true, m)] z) ⦄ := by
  split at h
  · exact spec_mono (entry_q h (by omega)) fun y u => ⟨by rw [Check.packed_le u]; simp [Form.size, MoulinHelped.width]; omega, fun _ => u⟩
  · exact spec_mono (entry_q (n := 0) (z := 0) (by rw [h]; rfl) (by simp)) fun y u => ⟨by rw [Check.packed_le u]; simp [Form.size], fun c => absurd c ‹_›⟩
/-- The claims of round 11 land with the value 0. -/
theorem seen_last (n : ℕ) (h : (claimsAt t 11).length = n) :
    seenTo t γ 10 ++ List.zipWith Eng.Pending.shown (waitAt t (γ 3) 11) (List.replicate n 0) = seenTo t γ 11 := by
  rw [seenTo_succ (n := 10) (by omega)]
  congr 1
  refine List.ext_getElem (by simp [waitAt, checkedAt, h]) fun j _ _ => ?_
  simp [waitAt, checkedAt, landed, Eng.Pending.shown]
theorem Plain.last (P : Plain t i γ o 10 p) {q : packed.Packed} (e1 : q.work.plain = p.work.plain) (e2 : q.given = p.given) (e3 : q.mixed = p.mixed)
    (seen : RelationsIs q.work.relations (vals t i o) (seenTo t γ 11) [] false) : Plain t i γ o 11 q := by
  refine ⟨?_, ?_, fun _ _ => e1 ▸ P.plain (by omega) (by omega), fun _ => ?_, ?_, ?_, fun _ => seen, ?_, ?_, fun _ _ => e3 ▸ P.mixed (by omega) (by omega),
    ?_, ?_, ?_, ?_, ?_⟩ <;> first | (intros; omega) | skip
  rw [place_succ, show gives t false 11 = 0 from rfl, e2]; exact P.given (by omega)
theorem Held'.last (P : Held' t i γ o 10 p) {q : packed.Packed} (e1 : q.kept = p.kept) (e2 : q.kept_q = p.kept_q) (e3 : q.given_kept = p.given_kept)
    (e4 : q.nonces = p.nonces) (e5 : q.second = p.second) (tied : Fps q.tied.val (t.slots * openedIn t 11)
      fun e => eval t i o (got t γ (e / openedIn t 11) (e % openedIn t 11)).2) : Held' t i γ o 11 q := by
  refine ⟨?_, fun _ => e1 ▸ P.kept (by omega), fun _ => e2 ▸ P.keptQ (by omega), fun _ _ => e3 ▸ P.given (by omega) (by omega), ?_,
    fun _ _ => e4 ▸ P.nonces (by omega) (by omega), ?_, fun _ _ => e5 ▸ P.seen (by omega) (by omega), ?_, ?_, fun _ => tied, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intros; omega)
theorem ended_mask {j : ℕ} (hj : j < 2816) : vals t i o true (rest t true + j) = ((ended t γ).out i o .keyMask j).1 := by
  simp [ended, outs, below, hj, eval, keptValue, vals, cell]
theorem ended_guard {j : ℕ} (hj : j < t.macCount.1) : vals t i o true (mid t + j) = ((ended t γ).out i o .macKeys j).1 := by
  simp [ended, outs, below, hj, eval, vals, cell]
theorem ended_beyond {τ : ℕ} (hτ : t.attempts ≤ τ) : (ended t γ).revealed τ = none := by
  simp [ended, outs, coinOf, hτ.not_gt]
theorem ended_pad : (ended t γ).out i o .pad = 0 := by
  funext n; simp [ended, outs, eval]
theorem ended_void (τ : ℕ) (h : (ended t γ).revealed τ = none) :
    (ended t γ).out i o (.nonce τ) = 0 ∧ (ended t γ).out i o (.cross τ) = 0 ∧ (ended t γ).out i o (.noise τ) = 0 := by
  have c : coinOf t γ τ = none := by simpa [ended, outs] using h
  refine ⟨?_, ?_, ?_⟩ <;> funext n <;> simp [ended, outs, eval, c]
set_option maxHeartbeats 2000000 in
/-- Round 12: the test of the bits, the outputs, and the points of the first coins. -/
theorem keep_round (R : Round X role 10 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 10 p) :
    packed.finish.Packed.keep p e d ⦃ Passes X role 12 H' γ o ⦄ := by
  have L := S.all.layout; have F := L.facts; have mx := L.max; have C := R.early.ch; have K := S.keptAs (by omega)
  have sl := shown_last H'.l.task; have T := F.T_le; have k := F.k63; have ek := L.k; have eg := L.groups; have K32 := F.K32
  have co := coordinates_val; have d8 := d_val; have d16 := dq_val; have ck := @count_kept G H'.l.task; have ca := F.cands_le.1
  have tp : top H'.l.task true = rest H'.l.task true + 2816 + 256 * H'.l.task.attempts := rfl
  have cq : (Packed.count H'.l.task true).2 = 2816 * H'.l.task.candidates + H'.l.task.macCount.2 + 32 := rfl
  obtain ⟨-, c1, c2⟩ := counts_at L
  have big := L.small.2.2.2.2.2.2.2.2.2.2.1
  have fl := rounds_eq L.ok.packed
  have att := R.early.task.attempts
  have ex := R.early.task.extra
  have kq : if Holder role H'.l.task H'.l.party then HoldsQ p.kept_q.val (Packed.count H'.l.task true).2 (Packed.points H'.l.task H'.l.party o true)
      else p.kept_q.val = [] := by
    split
    exacts [(S.held ‹Holder ..›.1 ‹Holder ..›.2).keptQ (by omega), (S.unkept ‹_›).keptQ]
  unfold packed.finish.Packed.keep
  refine spec_bind (R.landed.values_word (b := false) side_p (n := 1#usize) (m := H'.l.task.slots * openedIn H'.l.task 11) (by rw [R.fields, fl]; rfl)
    (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common) fun clear hc => ?_
  replace hc : Fps clear.val (H'.l.task.slots * openedIn H'.l.task 11) fun n => ((γ 11).word n).1 := by rw [R.reply]; exact (holdsIn_p.1 hc).fps
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  have a0 : a.val = H'.l.task.macCount.1 := ea ▸ Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[0]?) ex))
  have b0 : b.val = H'.l.task.macCount.2 := eb ▸ Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[1]?) ex))
  step as ⟨i0, e0⟩
  have m1 : i0.val * p.l.k.val ≤ H'.l.task.slots * openedIn H'.l.task 11 := by rw [e0, eg, ek, sl]; nlinarith
  have m2 : H'.l.task.slots * openedIn H'.l.task 11 ≤ 63 * (244 * 16) := Nat.mul_le_mul k (by omega)
  step as ⟨i1, e1⟩
  have lc := hc.1
  step as ⟨s, es⟩
  refine spec_bind (are_bits_spec s (n := i1.val) (f := fun n => ((γ 11).word n).1) (by
    rw [es, List.slice, List.drop_zero, Nat.sub_zero]; exact hc.take (by omega))) fun bits hb => ?_
  rw [e1, e0, eg, ek, ← test_last F] at hb
  unfold Passes
  cases bits
  · simp only [moulin_majority.require, Bool.false_eq_true, if_false, err_branch, err_back, bind_tc_ok]
    refine (spec_ok _).2 ?_
    rw [if_neg (by simpa using hb)]
    simp only [Here.why, R.early.early.2.1, R.n_eq, fl]; rfl
  have hT : Test H'.l.task γ 11 := hb.1 rfl
  simp only [moulin_majority.require, if_true, ok_branch, bind_tc_ok, show 12 - 1 = 11 from rfl, if_pos hT]
  refine spec_bind C.is_party fun party hp => ?_
  refine spec_bind (Pₘ := fun w => w.plain = p.work.plain ∧ if role = .follower then w = p.work else
    RelationsIs w.relations (vals H'.l.task H'.l.party o) (seenTo H'.l.task γ 11) [] false) ?_ fun w ⟨w1, w2⟩ => ?_
  · split
    · have r : role ≠ .follower := by simpa [hp] using ‹party = true›
      have cl : (claimsAt H'.l.task 11).length = openedIn H'.l.task 11 := by
        simpa [showsAt] using (R.shaped L (by omega)).lengths.1 11 (by simp)
      refine spec_bind (L.shown_spec _ (by simp) (by simp)) fun i2 e2 => ?_
      step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO i2 rfl as ⟨v, ev, _⟩
      refine spec_bind (Eng.land_spec ((S.plain r).waits (by omega) (by omega)) v.deref (List.replicate i2.val 0)
        ⟨by rw [deref_val, ev]; simp; exact fun _ => Circ.zero_fp.1, by rw [deref_val, ev]; simp; exact .inr Circ.zero_fp.2⟩ (by simp [waitAt, cl, e2])) ?_
      rintro ⟨_, r1⟩ ⟨-, h⟩
      exact (spec_ok _).2 ⟨rfl, by rw [if_neg r, ← seen_last i2.val (cl.trans e2.symm)]; exact h⟩
    · exact (spec_ok _).2 ⟨rfl, by rw [if_pos (by simpa [hp] using ‹¬ party = true›)]⟩
  have untied : p.tied.val = [] := by
    by_cases c : Holder role H'.l.task H'.l.party
    exacts [(S.held c.1 c.2).untied le_rfl, (S.unkept c).tied]
  refine spec_bind (tie_spec (γ := γ) (p := { p with work := w }) ⟨L, K.kept⟩ untied (by rwa [deref_val])) ?_
  rintro _ ⟨tied, rfl, ht⟩
  rw [none_ok, bind_tc_ok]
  have E (out) : Ending role H'.l.task H'.l.party γ o { p with work := w, covers := alloc.vec.Vec.new _, tied := tied, outputs := out } :=
    ⟨⟨L, K.kept⟩, S.all.images (by omega), fun c => (S.held c.1 c.2).nonces (by omega) (by omega), by
      split
      exacts [(S.held ‹Holder ..›.1 ‹Holder ..›.2).correlations (by omega) le_rfl, (S.unkept ‹_›).correlations], ht, kq⟩
  refine spec_bind (Pₘ := fun out : prepare.Outputs => out.attempts.val.length = H'.l.task.attempts ∧ (H'.l.party ∈ H'.l.task.holders →
    ∀ τ (h : τ < out.attempts.val.length), Option.Rel (fun m y => MadeIs role ((ended H'.l.task γ).out H'.l.party o) (γ 7).word τ y m)
      out.attempts.val[τ] ((ended H'.l.task γ).revealed τ))) ?_ fun out ⟨o1, o2⟩ => ?_
  · unfold packed.finish.Packed.keep_loop
    refine index_loop _ (fun m (out : prepare.Outputs) => out.attempts.val.length = m ∧ (H'.l.party ∈ H'.l.task.holders →
      ∀ τ (h : τ < out.attempts.val.length), Option.Rel (fun m y => MadeIs role ((ended H'.l.task γ).out H'.l.party o) (γ 7).word τ y m)
        out.attempts.val[τ] ((ended H'.l.task γ).revealed τ))) _ _ _ _ (by simp)
      ⟨by simp [S.all.fresh le_rfl], fun _ τ h => absurd h (by simp [S.all.fresh le_rfl])⟩ ?_ ?_
    · rintro τ it it' out hτ u ⟨J1, J2⟩
      simp only [packed.finish.Packed.keep_loop.body, u, bind_tc_ok]
      refine spec_bind (made_spec (e := e) (E out) hT (R.lives L.ok (by decide)) (by rwa [deref_val]) τ (att ▸ hτ)) fun m hm => ?_
      step as ⟨v, ev⟩
      refine ⟨_, rfl, by simp [ev, J1], fun c j hj => ?_⟩
      simp only [ev, List.getElem_append]
      split
      · exact J2 c j _
      · obtain rfl : j = τ.val := by simp [ev] at hj; omega
        simpa using hm c
    · rintro it it' out u J
      simp only [packed.finish.Packed.keep_loop.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, att ▸ J⟩
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine spec_bind (L.rest_spec true) fun i2 e2 => spec_bind (part_fps (by rw [deref_val]; exact K.kept) i2 _ (by omega)) fun s4 h4 =>
    spec_bind (to_vec_any _ (fun _ => rfl) _) fun v1 ev1 => ?_
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  refine spec_bind (part_fps (by rw [deref_val]; exact K.kept) i5 a (by scalar_tac)) fun s7 h7 => spec_bind (to_vec_any _ (fun _ => rfl) _) fun v3 ev3 => ?_
  have e5' : i5.val = mid H'.l.task := by rw [mid]; scalar_tac
  have : dist.COORDINATES.val * p.l.candidates.val = 2816 * H'.l.task.candidates := by rw [co, L.candidates]
  step as ⟨i6, e6⟩
  refine spec_bind (part_q (y := (ended H'.l.task γ).out H'.l.party o .macKeys) (by rw [deref_val]; exact kq) i6 b (by omega)
    fun j hj => by simp [ended, b0 ▸ hj, e6, this]) fun s10 h10 => spec_bind (to_vec_any _ (fun _ => rfl) _) fun v5 ev5 => ?_
  set z := cat (8, 0) (narrow (ch H'.l.task (vals H'.l.task H'.l.party o) true 0, 0)) (narrow (ch H'.l.task (vals H'.l.task H'.l.party o) true 8,
    (wide (skip (0, 2816 * H'.l.task.candidates + H'.l.task.macCount.2 + 16) (Packed.points H'.l.task H'.l.party o true))).2)) with ez
  have K' := (E { out with mask := v1, extra := (v3, v5) }).toKeptAs
  refine spec_bind (K'.own att 0#usize _ (by simp; omega)) fun s12 h12 => spec_bind (entry_if (c := Holder role H'.l.task H'.l.party) (m := 8) (z := z) ?_
    (by omega)) fun y1 ⟨l1, h1⟩ => spec_bind (K'.own att _ _ (by omega)) fun s13 h13 => spec_bind (entry_if (c := Holder role H'.l.task H'.l.party) (m := 8)
      (z := skip (8, 0) z) ?_ (by omega)) fun y2 ⟨l2, h2⟩ => spec_bind (join_bytes y1 _ (by rw [deref_val]; exact (Nat.add_le_add l1 l2).trans (by norm_num))) fun y3 h3 => ?_
  · split at h12 <;> simp only [*, if_true, if_false]
    exact (d8 ▸ h12).congr fun j hj => by simp [cat, hj, narrow_ch]
  · split at h13 <;> simp only [*, if_true, if_false]
    exact (d8 ▸ h13).congr fun j hj => by simp [cat, skip, hj, narrow_ch]
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  have l3 := congrArg List.length h3
  simp only [bytes_length, List.length_append, deref_val] at l3
  replace l3 : (show alloc.vec.Vec U8 from y3).val.length ≤ 2 ^ 25 := l3.trans_le ((Nat.add_le_add l1 l2).trans (by norm_num))
  refine spec_bind (part_q (y := skip (16, 0) z) (by rw [deref_val]; exact kq) i8 _ (by scalar_tac) fun j hj => ?_) fun s17 h17 =>
    spec_bind (entry_if_q (c := Holder role H'.l.task H'.l.party) (m := 16) (z := skip (16, 0) z) (d16 ▸ h17) (by omega)) fun y4 ⟨l4, h4'⟩ => spec_bind (join_bytes y3 _ (by rw [deref_val]; exact (Nat.add_le_add l3 l4).trans (by norm_num))) fun y5 h5 => ?_
  · have : i8.val = 2816 * H'.l.task.candidates + H'.l.task.macCount.2 + 16 := by scalar_tac
    simp [ez, cat, skip, narrow, wide, nth, d16 ▸ hj, this]
  step as ⟨v9, e9⟩
  step as ⟨v10, e10⟩
  step as ⟨v11, e11⟩
  simp only [Std.lift, bind_tc_ok]
  rw [d8] at e9 e10; rw [d16] at e11
  refine spec_bind (Check.coin_field_spec C.group (l := (H'.sent' (sentAt H'.l.task γ H'.l.party 12)).l) rfl (F := [(false, 8), (false, 8), (true, 16)])
    (.cons e9 (.cons e10 (.cons e11 .nil)))) fun f hf => spec_bind (single_spec f y5) fun m hm => (spec_ok _).2 ⟨m, rfl, fun _ _ => ?_, ?_⟩
  · rw [R.next (by omega), fl]
    refine part_one hf (fun r u => ?_) hm
    have c : Holder role H'.l.task H'.l.party := ⟨r, dealer_keeps R.sound L.ok.packed u⟩
    rw [h5, h3, deref_val, deref_val, h1 c, h2 c, h4' c]
    show _ = MoulinHelped.pack [(false, 8), (false, 8), (true, 16)] (if H'.l.party ∈ H'.l.task.dealers.toFinset then z else 0)
    rw [if_pos (show H'.l.party ∈ H'.l.task.dealers.toFinset from List.mem_toFinset.2 u), show ([(false, 8), (false, 8), (true, 16)] : Form) = [(false, 8)] ++ ([(false, 8)] ++ [(true, 16)]) from rfl,
      pack_app, pack_app, skip_skip, List.append_assoc]
    rfl
  have un (c : ¬ Holder role H'.l.task H'.l.party) : Unkept { p with work := w, covers := alloc.vec.Vec.new _, tied := tied, outputs :=
      { out with mask := v1, extra := (v3, v5) } } :=
    let u := S.unkept c; ⟨u.kept, u.keptQ, u.nonces, by rwa [if_neg c] at ht, u.correlations, u.second⟩
  refine ⟨⟨L, fun _ => S.all.images (by decide), fun u => absurd u (by decide), fun _ c => ⟨ev1 ▸ points_p c (co ▸ h4) fun j hj => ?_,
    ev3 ▸ points_p c (a0 ▸ h7) fun j hj => ?_, ev5 ▸ points_q c (b0 ▸ h10), ended_pad, ended_void, o1, fun τ hτ => ?_, o2 c⟩,
    fun u => absurd u (by decide), fun _ => S.all.parts (by decide), fun _ => S.all.folded (by decide)⟩, fun r => ⟨un fun c => c.1 r, ?_, (S.idle r).folded⟩,
    fun r => ?_, fun r c => ?_, fun c => un fun u => c u.2⟩
  · rw [e2]; exact ended_mask hj
  · rw [e5']; exact ended_guard hj
  · exact ended_beyond hτ
  · rw [if_pos r] at w2; exact w2 ▸ (S.idle r).relations
  · exact (S.plain r).last w1 rfl rfl (by rwa [if_neg r] at w2)
  · exact (S.held r c).last rfl rfl rfl rfl rfl (by rwa [if_pos ⟨r, c⟩] at ht)
end Refine.Helped.Packed
