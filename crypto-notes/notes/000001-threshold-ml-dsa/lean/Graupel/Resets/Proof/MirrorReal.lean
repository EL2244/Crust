import Graupel.Resets.Proof.MirrorPlan
/-! # Graupel under copies: the real steps at fixed tables -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law pair At.nonce Live.value Live.lock Live.response)
open Graupel.Falls.Mirror (eval_ite eval_forEach hashes hashed_first hashed_later hashed_hash hashed_each)
open Graupel.Resets.Wide (At Live Content Fixed Pads Stem part table)
variable {E : Evaluator} {α β : Type}

/-- One part of a quadruple of pads, as an additive map. -/
def partHom (k : Masked) : Pads →+ k.Pad := ⟨⟨part k, by cases k <;> rfl⟩, by cases k <;> exact fun _ _ => rfl⟩
theorem part_lift (k : Masked) (v : k.Pad) : partHom k (Wide.lift k v) = v := by cases k <;> rfl
theorem asked_each {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {z} (i : Fin n)
    (h : z ∈ asked g (f i)) : z ∈ asked g (each n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each, asked_bind, List.mem_append]
    cases i using Fin.cases with
    | zero => exact .inr h
    | succ i => exact .inl (.inr (ih i h))
namespace Scene
variable (G : Scene E) (j : Party)
theorem eval_hash (y) : eval (G.code j) (hash y) = G.F.hash y := rfl
theorem eval_mu (pk msg) : eval (G.code j) (digest shake pk msg) = G.D.mu pk msg := rfl
theorem code_prf (k : Party) (x : PrfInput) (e : (min j k, max j k) = pair x) :
    G.code j (.prf k x) = if k ∈ G.C then G.F.prf (G.κ.K (min j k, max j k)) x else G.D.own x := by
  show Hop.eval _ (ite _ _ _) = _
  rw [eval_ite]
  exact if_congr Iff.rfl rfl (if_pos e)
theorem eval_openAll (S : Finset Party) (st : Party → Stem) (f : Digest × Rounded → β) {commit : Party → Opener → Code E (Digest × β)}
    (h : ∀ k o, eval (G.code j) (commit k o) = ((G.D.seal (st k) o).1, f (G.D.seal (st k) o).2)) {L : ByParty Digest}
    (full : ∀ k ∈ S, (L k).isSome) (r : ByParty Opener) : eval (G.code j) (openAll S commit L r) =
      let t (k : Party) := G.D.passes (st k) ((L k).getD 0) ((r k).getD 0)
      if ∀ k ∈ S, (t k).isSome then some fun k => if k ∈ S then some (f ((t k).getD 0)) else none else none := by
  have e (k) (m : k ∈ S) : (G.D.passes (st k) ((L k).getD 0) ((r k).getD 0)).isSome ↔ some (G.D.seal (st k) ((r k).getD 0)).1 = L k := by
    obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (full k m)
    simp [Data.passes, e]
  simp only [openAll, eval_map, eval_each, eval_ite, eval_pure, h]
  rw [if_congr (forall₂_congr e) rfl rfl, if_congr (forall₂_congr fun k m => by rw [if_pos m]) rfl rfl]
  simp only [Option.map_some]
  split_ifs with a
  · refine congrArg some (funext fun k => ?_)
    split_ifs with m
    · have := (e k m).2 (a k m)
      unfold Data.passes at this ⊢
      split_ifs at this ⊢ <;> simp_all
    · rfl
  · rfl
theorem eval_pick (μ w) : eval (G.code j) (pickChallenge G.P.T.A μ w) = eval G.D.low (Up.steer (fun z => table (.top z)) G.P.T.A μ w) := by
  simp only [pickChallenge, Up.steer, Sign.balls, eval_bind, eval_map, eval_each, eval_pure]; rfl
theorem eval_streams (coin nb) : eval (G.code j) (each (nb.val + 1) fun b => oracle (.blockId coin (b.castLE nb.2)) >>= fun id =>
    oracle (.streams id)) = eval G.D.low (Up.streams (fun z => table (.top z)) coin nb) := by
  simp only [Up.streams, eval_each]; rfl
theorem share_eq (S) : phaseShare (G.sec j) S = phaseShare (Sums.holding G.P.T j (G.κ.share j)) S := rfl
theorem lock_eq (S) : lockValues (G.sec j) S = lockValues (Sums.holding G.P.T j (G.κ.share j)) S := rfl
variable {j}
theorem eval_coins (h : j ∉ G.C) (s u x) : eval (G.code j) (coins (G.sec j) s u x) = G.D.rd ⟨j, s, u, x⟩ :=
  (G.code_prf j j _ (by rw [min_self, max_self]; rfl)).trans (if_neg h)
/-- A pad is the sum over the honest pairs and the part toward the corrupt signers. -/
theorem eval_pad (x : Wide.Input E) (h : j ∈ G.P.among x) :
    eval (G.code j) (pad (G.sec j) x.set x.masked (x.context G.P)) = part x.masked (eval G.D.low (Wide.padOf G.P x j)) := by
  have h' := mem_sdiff.1 h
  simp only [pad, Wide.padOf, Up.among, eval_map, eval_each, eval_ite, eval_pure, eval_call]
  rw [show part x.masked = partHom x.masked from rfl, map_add, map_sum, Wide.Setting.toward, part_lift,
    ← Fintype.sum_ite_mem (x.set ∩ G.P.C), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have cp := G.code_prf j k (.pad (min j k) (max j k) x.masked (x.context G.P)) rfl
  have sg (v : Pads) : partHom x.masked (Up.signed j k v) = Up.signed j k (partHom x.masked v) := by
    unfold Up.signed; split_ifs; exacts [rfl, map_neg ..]
  have z : Up.signed j k (0 : x.masked.Pad) = 0 := by unfold Up.signed; split_ifs; exacts [rfl, neg_zero]
  have one : j ∈ G.P.among x ∧ k ∈ (G.P.among x).erase j ↔ k ∈ x.set.erase j ∧ k ∉ G.C :=
    ⟨fun u => have v := mem_erase.1 u.2; ⟨mem_erase.2 ⟨v.1, (mem_sdiff.1 v.2).1⟩, (mem_sdiff.1 v.2).2⟩,
      fun u => have v := mem_erase.1 u.1; ⟨h, mem_erase.2 ⟨v.1, mem_sdiff.2 ⟨v.2, u.2⟩⟩⟩⟩
  have two : k ∈ x.set ∩ G.C ↔ k ∈ x.set.erase j ∧ k ∈ G.C :=
    ⟨fun u => have v := mem_inter.1 u; ⟨mem_erase.2 ⟨fun e => h'.2 (e ▸ v.2), v.1⟩, v.2⟩,
      fun u => mem_inter.2 ⟨(mem_erase.1 u.1).2, u.2⟩⟩
  show Up.signed j k (if k ∈ x.set.erase j then G.code j (.prf k (.pad (min j k) (max j k) x.masked (x.context G.P))) else 0 : x.masked.Pad) =
    partHom x.masked (Up.signed j k (if j ∈ G.P.among x ∧ k ∈ (G.P.among x).erase j then G.D.g (.pad (x.name G.P, min j k, max j k))
      else 0 : Pads)) + if k ∈ x.set ∩ G.C then
      Up.signed j k (G.F.prf (G.κ.K (min j k, max j k)) (.pad (min j k) (max j k) x.masked (x.context G.P))) else 0
  rw [cp, sg]
  by_cases a : k ∈ x.set.erase j
  · rw [if_pos a]
    by_cases c : k ∈ G.C
    · rw [if_pos c, if_neg fun u => (one.1 u).2 c, if_pos (two.2 ⟨a, c⟩), map_zero, z, zero_add]
    · rw [if_neg c, if_pos (one.2 ⟨a, c⟩), if_neg fun u => c (two.1 u).2, add_zero]; rfl
  · rw [if_neg a, if_neg fun u => a (one.1 u).1, if_neg fun u => a (two.1 u).1, map_zero, add_zero]
theorem eval_commitW (s : Seed) {B : Fixed E} (h : j ∈ G.P.honest B.t.signers) (a b) :
    eval (G.code j) (commitW (G.sec j) B.t.signers s (B.rid G.P) a b) =
      (G.kept j s (B.rid G.P) B.t.signers a b, G.fixes ⟨j, s, B, a, b⟩) := by
  have c := (mem_sdiff.1 h).2
  simp only [commitW, eval_bind, eval_pure, eval_map, share_eq, fixes, Wide.veiled, At.nonce, kept]
  erw [eval_coins G c, eval_coins G c, eval_coins G c, G.eval_pad (.w B a) h]
  rfl
theorem eval_gated (h : j ∉ G.C) (s : Seed) (W : Content E) : eval (G.code j) (gated (G.sec j) W.t.signers (W.view G.P)
    fun a => if a ∈ W.I then some (G.opW j s (W.rid G.P) a) else none) = G.message j s W := by
  have e (d) (t : Party → Party) (v : Party → Key) (hv : ∀ k, G.code j (.prf k (.gate (min j k) (max j k) d (t k))) = v k) :
      eval (G.code j) (forEach (fun k => if k ∈ W.t.signers.erase (G.sec j).id then some () else none) fun k _ =>
      call (Call.prf k (.gate (min (G.sec j).id k) (max (G.sec j).id k) d (t k)))) =
      fun k => if k ∈ W.t.signers.erase j then some (v k) else none := by
    rw [eval_forEach]; funext k; show Option.map _ (if k ∈ W.t.signers.erase j then _ else _) = _
    split_ifs; exacts [congrArg some (hv k), rfl]
  have v1 (k) : G.code j (.prf k (.gate (min j k) (max j k) (W.view G.P) j)) = G.value (W.view G.P) j k :=
    (G.code_prf j k _ (by rfl)).trans (if_congr (or_iff_right h).symm rfl rfl)
  have v2 (k) : G.code j (.prf k (.gate (min j k) (max j k) (W.view G.P) k)) = G.value (W.view G.P) k j :=
    (G.code_prf j k _ (by rfl)).trans (if_congr (or_iff_left h).symm (by rw [min_comm, max_comm]; rfl) (by rw [min_comm, max_comm]; rfl))
  simp only [gated, eval_bind, eval_map]
  erw [e _ (fun _ => j) _ v1, e _ id _ v2, eval_forEach]
  refine Prod.ext (funext fun a => ?_) rfl
  show Option.map _ _ = ite _ _ _
  split_ifs <;> rfl
variable {y : Live E} (same : y.W.toFixed = y.B) (h : y.j ∈ G.P.honest y.W.t.signers)
include same h
theorem eval_shareValue : eval (G.code y.j) (shareValue (G.sec y.j) y.B.t.signers (y.W.told G.P y.o) y.a (G.held y)) = G.told y := by
  have c := (mem_sdiff.1 h).2
  have p := G.eval_pad (y.onValue G.P) h
  rw [show (y.onValue G.P).set = y.B.t.signers from congrArg (·.t.signers) same] at p
  simp only [shareValue, eval_bind, eval_map, told, Wide.telling, share_eq, Live.value]
  erw [eval_coins G c, p]
  rfl
theorem eval_shareResponse (v' l') : eval (G.code y.j) (shareResponse (G.sec y.j) y.B.t.signers (y.B.rid G.P) (y.W.last G.P y.o v') y.a
    (G.held y, l')) = G.closed y v' l' := by
  have c := (mem_sdiff.1 h).2
  have p := G.eval_pad (y.onLock G.P v' l') h
  have p' := G.eval_pad (y.onResponse G.P v') h
  rw [show (y.onLock G.P v' l').set = y.B.t.signers from congrArg (·.t.signers) same] at p
  rw [show (y.onResponse G.P v').set = y.B.t.signers from congrArg (·.t.signers) same] at p'
  simp only [shareResponse, held, eval_bind, eval_pure, closed, Wide.closing, Live.lock, Live.response, Up.multipliers, eval_each,
    share_eq, lock_eq, At.nonce]
  erw [eval_coins G c, eval_coins G c, eval_coins G c, p, p']
  refine Prod.ext (funext fun π => ?_) (funext fun i => ?_)
  · simp only [Falls.Wide.cut]
    split_ifs with h
    · simp only [Pi.add_apply, if_pos h]; rfl
    · rfl
  · rfl
omit same h
variable (y)
theorem hashed_value (d) : .ciphertext (E.valueAt y.j G.P.T y.b y.a.position y.pick.2) ∈
    hashes (G.code y.j) (shareValue (G.sec y.j) y.B.t.signers d y.a (G.held y)) := hashed_first _ (hashed_hash _)
theorem hashed_response (rid d l') : let l := hashes (G.code y.j) (shareResponse (G.sec y.j) y.B.t.signers rid d y.a (G.held y, l'))
    let ct := E.valueAt y.j G.P.T y.b y.a.position y.pick.2
    .ciphertext ct ∈ l ∧ (∀ k, .half (y.products G.P l' k).2 ∈ l) ∧
      .lock (G.F.hash (.ciphertext ct)) (fun k => G.F.hash (.half (y.products G.P l' k).2)) ∈ l ∧
      .ciphertext (G.P.T.ctResponse y.pick.2) ∈ l := by
  refine ⟨hashed_first _ (hashed_hash _), fun k => hashed_later _ (hashed_first _ (hashed_each k (hashed_hash _))),
    hashed_later _ (hashed_later _ (hashed_first _ ?_)), hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_hash _))))⟩
  rw [eval_each]; exact hashed_hash _
end Scene
end Graupel.Resets.Mirror
