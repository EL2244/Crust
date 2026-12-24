import Refine.Seed.Proof.SessionTop.Machine.Defs
import Refine.Seed.Proof.Log

/-! # A delivery and a member, under the calls of two states -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf plain settle)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn lastingRing vec

/-! ## The log under two sets of calls -/

section Posts
variable {H K : Log.Calls} {n : ℕ} {k l : setup.Keyring} {run : Dig} {step r : ℕ} {b : List ℕ}
  (hp : ∀ j head, head.getD 0 0 = step → H.post run j head = K.post run j head)
  (hs : ∀ j c u s, Log.signedBy H k j c u s = Log.signedBy K l j c u s)
include hp hs

theorem seen_same : Log.Proof.seen H n k run step = Log.Proof.seen K n l run step := funext fun x => by
  unfold Log.Proof.seen
  by_cases c : x.2.1.getD 0 0 = step
  · simp only [hp _ _ c, hs]
  · exact (if_neg fun a => c a.2.1).trans (if_neg fun a => c a.2.1).symm

theorem posts_same (h : H.part = K.part) : Log.posts H n k run step r b = Log.posts K n l run step r b := by
  have : Log.accept H n k run step r b = Log.accept K n l run step r b := funext fun e => by
    unfold Log.accept
    by_cases c : (Log.within b e.head).getD 0 0 = step
    · simp only [hp _ _ c, hs, h]
    · exact (if_neg fun a => c a.2.1).trans (if_neg fun a => c a.2.1).symm
  rw [Log.posts, this, Log.posts]

theorem posts_strip {α : Type} {f g : F → Log.Message → Option α} (h : ∀ j x, f j x = g j { x with part := none })
    (h' : ∀ j x, g j x = g j { x with part := none }) :
    ((Log.posts H n k run step r b).map (Log.inbox b)).map (fun x j => (x j).bind (f j)) =
      ((Log.posts K n l run step r b).map (Log.inbox b)).map fun x j => (x j).bind (g j) := by
  unfold Log.posts
  rcases Log.entriesFrom b 0 with _ | es
  · rfl
  refine congrArg some (funext fun j => ?_)
  have e := (Log.Proof.inbox_strip (H := H) (n := n) (keys := k) (run := run) (step := step) (r := r) (b := b) (es := es) j).trans
    ((seen_same hp hs).symm ▸ (Log.Proof.inbox_strip (H := K) (n := n) (keys := l) (run := run) (step := step) (r := r)
      (b := b) (es := es) j).symm)
  dsimp only
  rw [funext (h j), funext (h' j)]
  exact (Option.bind_map.symm.trans (congrArg (·.bind (g j)) e)).trans Option.bind_map

end Posts

theorem inbox_bytes {b : List ℕ} (hb : Bytes b) {ps j x} (h : Log.inbox b ps j = some x) :
    Bytes x.body ∧ ∀ p ∈ x.part, Bytes p := by
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨Log.Proof.within_lt hb _, fun q hq => ?_⟩
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hq
  exact Log.Proof.within_lt hb _

theorem unpackF_length {b : List ℕ} {n : ℕ} {l : List F} (h : unpackF b n = some l) : l.length = n := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, hu⟩ := Option.ite_none_right_eq_some.1 hu
  cases hu
  rw [List.length_map, Refine.Seed.Proof.cands_length]
theorem party_committee {st : setup.Setup} {j : F} (h : j ∈ parties st) : j ∈ (model st).committee () := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range'_1] at hk
  exact mem_image.2 ⟨k - 1, mem_range.2 (by omega), by rw [Nat.sub_add_cancel hk.1]⟩

/-! ## Bodies -/

section Bodies
variable {H K : Calls} {st : setup.Setup} {π ρ : Process} {m : Member (model st) (types st)} {i : F} {x : Log.Message}

theorem bodyOf_same (hk : H.kemValid = K.kemValid) (hp : H.part [] = K.part []) (hm : π.me = ρ.me) :
    bodyOf H st π m i x = bodyOf K st ρ m i x := by
  unfold bodyOf digestsOf
  rw [hk, hp, hm]
  rfl
theorem bodyOf_strip (hk : H.kemValid = K.kemValid) (h2 : m.last ≠ some .deal) (h8 : m.last ≠ some .spread) :
    bodyOf H st π m i x = bodyOf K st ρ m i { x with part := none } := by
  unfold bodyOf
  rw [hk]
  rcases hl : m.last with _ | s
  · rfl
  cases s <;> first | exact absurd hl h2 | exact absurd hl h8 | rfl

def stepOf : Body (model st) (types st) → Step
  | .join .. => .join | .deal _ => .deal | .state _ => .state | .answer _ => .answer | .file _ => .file | .echo => .echo
  | .coin _ => .coin | .spread _ => .spread | .gather _ => .gather | .show _ => .show

theorem bodyOf_step {y} (h : bodyOf H st π m i x = some y) : m.last = some (stepOf y.1) := by
  unfold bodyOf at h
  rcases hl : m.last with _ | s
  · rw [hl] at h; cases h
  cases s <;> rw [hl] at h <;> dsimp only at h <;> (try split_ifs at h) <;>
    first | (cases h; rfl) | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)

theorem bodyOf_join {ek u a} (h : bodyOf H st π m i x = some (.join ek u, a)) :
    ek = x.body.take 1568 ∧ u = x.body.drop 1568 ∧ x.body.length = 1568 + vkLen st ∧ H.kemValid ek := by
  have hl : m.last = some .join := bodyOf_step h
  unfold bodyOf at h
  rw [hl] at h
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact ⟨rfl, rfl, c.1, c.2⟩

theorem bodyOf_deal {d a s} (h : bodyOf H st π m i x = some (.deal d, a, s)) :
    d.1 = digestsOf H st x.parts ∧ (∀ u ∉ 0 :: following st.f.val (members (env H st π) m) i, d.2 u = 0) ∧
      a = x.part.map (partOf st ((π.me : F) ∈ 0 :: following st.f.val (members (env H st π) m) i)) := by
  have hl : m.last = some .deal := bodyOf_step h
  unfold bodyOf at h
  rw [hl] at h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨l, -, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨rfl, fun u hu => funext fun c => if_neg hu, rfl⟩

theorem bodyOf_file {y a} (hb : Bytes x.body) (h : bodyOf H st π m i x = some (.file y, a)) :
    (∀ j, ∀ p ∈ y j, Bytes p.1 ∧ p.1.length = 1568) ∧ ∀ j ∉ (model st).committee (), y j = none := by
  have hl : m.last = some .file := bodyOf_step h
  unfold bodyOf at h
  rw [hl] at h
  dsimp only at h
  split_ifs at h with k1 k2 <;> cases h
  · exact ⟨nofun, fun _ _ => rfl⟩
  refine ⟨fun j p hp => ?_, fun j hj => if_neg fun k => hj (Params.missing_sub k)⟩
  obtain ⟨k3, hp⟩ := Option.ite_none_right_eq_some.1 hp
  cases hp
  refine ⟨fun u hu => hb u (List.mem_of_mem_drop (List.mem_of_mem_take hu)), ?_⟩
  have := List.idxOf_lt_length_of_mem (mem_rising.2 k3)
  rw [rising_length] at this
  rw [List.length_take, List.length_drop, k2.2.1]
  have := Nat.mul_le_mul_left (1568 + packedLen (pairsLen st.plan)) (Nat.succ_le_of_lt this)
  rw [Nat.mul_succ] at this
  omega

theorem bodyOf_spread {y a s} (h : bodyOf H st π m i x = some (.spread y, a, some s)) :
    ∀ c : Columns st, width st #(dealers (env H st π) m) ≤ c.val → s c = 0 := by
  have hl : m.last = some .spread := bodyOf_step h
  unfold bodyOf at h
  rw [hl] at h
  dsimp only at h
  split_ifs at h
  · cases h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2
  obtain ⟨p, -, hl⟩ := Option.bind_eq_some_iff.1 hl
  intro c hc
  exact List.getD_eq_default _ _ ((unpackF_length hl).trans_le hc)

end Bodies

/-! ## A member under calls that differ in the digests of posts and parts and in the draws of a run -/

section Swap
variable (H : Calls) (P : Dig → ℕ → List ℕ → Dig) (Q : List ℕ → Dig) (R : List ℕ → Dig → Dig)
  (D : Key → ℕ → Dig → ℕ → ℕ → Key) (V : Key → ℕ → Dig → ℕ → ℕ → ℕ → List F) (W : Dig → ℕ → ℕ → List Dig → ℕ → List F)
def swapped : Calls := { H with post := P, part := Q, root := R, drawKey := D, drawValues := V, weigh := W }
variable {H P Q R D V W} {st : setup.Setup} {π : Process} {m : Member (model st) (types st)}
  (hd : ∀ s j c a i, a ≠ 1 → a ≠ 5 → D s j c a i = H.drawKey s j c a i)
include hd

theorem phaseKeys_swap : phaseKeys (swapped H P Q R D V W) st π = phaseKeys H st π := by
  have e : phaseSeed (swapped H P Q R D V W) st π = phaseSeed H st π := hd _ _ _ 7 0 (by decide) (by decide)
  have e' : ∀ s, (swapped H P Q R D V W).drawKey s π.me (dig st.sid) 6 0 = H.drawKey s π.me (dig st.sid) 6 0 :=
    fun s => hd _ _ _ 6 0 (by decide) (by decide)
  unfold phaseKeys
  rw [e, e', e']
  rfl

theorem holds_swap
    (h2 : 2 ≤ number m.last → D = H.drawKey ∧ V = H.drawValues ∧ W = H.weigh ∧
      ∀ c j head, head.getD 0 0 = 2 → P c j head = H.post c j head)
    (h4 : 2 ≤ number m.last → number m.last ≤ 4 → Q = H.part)
    (h5 : 5 ≤ number m.last → ∀ c j head, head.getD 0 0 = 5 → P c j head = H.post c j head) (h9 : m.table.isSome → R = H.root) {r}
    (h : Holds H st π m r) : Holds (swapped H P Q R D V W) st π m r := by
  have e6 : hedgeSeed (swapped H P Q R D V W) st π = hedgeSeed H st π := hd _ _ _ 3 0 (by decide) (by decide)
  have e7 : phaseSeed (swapped H P Q R D V W) st π = phaseSeed H st π := hd _ _ _ 7 0 (by decide) (by decide)
  have e8 := phaseKeys_swap (P := P) (Q := Q) (R := R) (V := V) (W := W) (st := st) (π := π) hd
  have ei : 2 ≤ number m.last → (planOf (swapped H P Q R D V W) st π m).id = (planOf H st π m).id := fun k =>
    funext fun _ => funext fun _ => funext fun _ => (h2 k).2.2.2 _ _ _ rfl
  have ef : 5 ≤ number m.last → (planOf (swapped H P Q R D V W) st π m).fileId = (planOf H st π m).fileId := fun k =>
    funext fun _ => funext fun _ => funext fun _ => h5 k _ _ _ rfl
  have ec : 2 ≤ number m.last → countedCtx (planOf (swapped H P Q R D V W) st π m) (env (swapped H P Q R D V W) st π) m =
      countedCtx (planOf H st π m) (env H st π) m := fun k => by
    unfold countedCtx
    rw [ei k]
    rfl
  have ee : 5 ≤ number m.last → echoCtx (planOf (swapped H P Q R D V W) st π m) (env (swapped H P Q R D V W) st π) m =
      echoCtx (planOf H st π m) (env H st π) m := fun k => by
    unfold echoCtx
    rw [ec (by omega), ef k]
    rfl
  have e3 : _root_.Seed.Session.context (planOf (swapped H P Q R D V W) st π m) (env (swapped H P Q R D V W) st π) m =
      _root_.Seed.Session.context (planOf H st π m) (env H st π) m := by
    unfold _root_.Seed.Session.context
    rcases hl : m.last with _ | s
    · rfl
    rw [hl] at ec ee
    cases s <;> first | rfl | exact congrArg Ctx.counted (ec (by decide)) | exact congrArg Ctx.echoed (ee (by decide))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := h
  refine ⟨a1, a2, a3.trans (congrArg _ e3.symm), a4, a5, ⟨a6.1.trans (by rw [e6]), a6.2⟩, a7.trans ?_, a8.trans (by rw [e8]), a9, a10,
    a11.trans (ite_same Iff.rfl (fun k => ?_) fun _ => rfl), a12.trans (ite_same Iff.rfl (fun k => ?_) fun _ => rfl), a13,
    a14, a15, a16, a17, ?_, ?_⟩
  rotate_right
  · rcases e : m.table with _ | t <;> rw [e] at a19 h9
    · exact a19
    · obtain rfl := h9 rfl
      exact a19
  · exact congrArg (fun u : Option (ext.SigningKey × List ℕ) =>
      if 1 ≤ number m.last then H.kemKey (env H st π).seed ++ (u.map (·.2)).getD [] else []) e8.symm
  · obtain ⟨rfl, rfl, rfl, -⟩ := h2 k.1
    obtain rfl := h4 k.1 k.2
    rfl
  · rw [ei (by omega)]
    rfl
  · split_ifs at a18 ⊢
    · obtain ⟨c, hc, b1, b2, b3⟩ := a18
      exact ⟨c, hc, b1, b2.trans (by rw [e7]), b3⟩
    · exact a18

end Swap

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {y : CDraws st G}
  {μ m : Member (model st) (τ st G)} {π : Pr}

/-! ## The digests in two states -/

section Digests
variable {vk : Pr ⊕ Party → Vk} {z : Z st G} {T : Posts}
omit [Fintype Pr]

theorem post_same {c j head} (h2 : head.getD 0 0 = 2 ∨ head.getD 0 0 = 5 → μ.joins = m.joins)
    (h5 : head.getD 0 0 = 5 → μ.counted = m.counted) :
    (reading vk z T μ).post c j head = (reading vk z T m).post c j head := by
  refine congrArg (fun u : Option _ => (u.map z.hash).getD (tabled T c j head)) ?_
  unfold postIn
  refine ite_same Iff.rfl (fun k => ?_) fun _ => ite_same Iff.rfl (fun k => ?_) fun _ => rfl
  · have := h2 (.inl k.2)
    cases μ
    cases this
    rfl
  · have := h2 (.inr k.2)
    have := h5 k.2
    cases μ
    cases ‹_ = m.joins›
    cases this
    rfl
theorem part_early (h : number μ.last < 7) (h' : number m.last < 7) : (reading vk z T μ).part = (reading vk z T m).part :=
  funext fun _ => congrArg z.hash ((if_pos h).trans (if_pos h').symm)
theorem part_late (h : 7 ≤ number μ.last) (h' : 7 ≤ number m.last) (e : μ.counted = m.counted) :
    (reading vk z T μ).part = (reading vk z T m).part := funext fun b => congrArg z.hash <| by
  unfold partIn
  dsimp only
  rw [if_neg (not_lt.2 h), if_neg (not_lt.2 h'), e]
end Digests

theorem draws_same (h : μ.joins = m.joins) : (HA y μ π).drawKey = (HA y m π).drawKey ∧
    (HA y μ π).drawValues = (HA y m π).drawValues ∧ (HA y μ π).weigh = (HA y m π).weigh := by
  cases μ
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem keys_same (μ m : Member (model st) (τ st G)) (s j c a i) (h1 : a ≠ 1) (h5 : a ≠ 5) :
    (HA y μ π).drawKey s j c a i = (HA y m π).drawKey s j c a i :=
  ite_same Iff.rfl (fun k => absurd k (by omega)) fun _ => rfl
theorem calls_swapped (μ m : Member (model st) (τ st G)) : HA y μ π = swapped (HA y m π) (HA y μ π).post (HA y μ π).part
    (HA y μ π).root (HA y μ π).drawKey (HA y μ π).drawValues (HA y μ π).weigh := rfl

theorem near_self (m : Member (model st) (τ st G)) : Near m m :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => by omega, id, fun _ => rfl⟩

theorem near_settle {q : Plan (model st) (τ st G)} {e m' o} (h : settle q e m = some (m', o)) :
    m'.joins = m.joins ∧ number m'.last < 7 := by
  unfold settle plain at h
  dsimp only at h
  split_ifs at h <;> cases h <;> exact ⟨rfl, by simp [number]⟩

open _root_.Seed.Session in
theorem near_round {q : Plan (model st) (τ st G)} {e i m' o} (h : _root_.Seed.Session.round q e m i = some (m', o)) :
    Near m' m := by
  unfold _root_.Seed.Session.round at h
  rcases hl : m.last with _ | s
  · rw [hl] at h
    cases h
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => by simp [number], by simp [hl, number], by simp [hl, number]⟩
  cases s <;> rw [hl] at h <;> dsimp only at h
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    exact ⟨by simp [hl, number], fun _ _ => rfl, fun _ => by simp [number], by simp [hl, number], by simp [hl, number]⟩
  · cases h
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => by simp [number], by simp [hl, number], by simp [hl, number]⟩
  · unfold _root_.Seed.Session.answer at h
    dsimp only at h
    split_ifs at h
    · obtain ⟨a, b⟩ := near_settle h
      exact ⟨fun _ => a, by simp [hl, number], fun _ => b, by simp [hl, number], by simp [hl, number]⟩
    · cases h
      exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => by simp [number], by simp [hl, number], by simp [hl, number]⟩
  · obtain ⟨a, b⟩ := near_settle h
    exact ⟨fun _ => a, by simp [hl, number], fun _ => b, by simp [hl, number], by simp [hl, number]⟩
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h
    exact ⟨fun _ => rfl, fun _ _ => rfl, by simp [hl, number], by simp [hl, number], by simp [hl, number]⟩
  · unfold coin at h
    split_ifs at h <;> cases h <;> exact ⟨fun _ => rfl, fun _ _ => rfl, by simp [hl, number], by simp [hl, number], by simp [hl, number]⟩
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨fun _ => rfl, fun _ _ => rfl, by simp [hl, number], by simp [number], by simp [hl, number]⟩
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨fun _ => rfl, fun _ _ => rfl, by simp [hl, number], by simp [number], by simp [hl, number]⟩
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨fun _ => rfl, fun _ _ => rfl, by simp [hl, number], by simp [number], by simp [hl, number]⟩
  · cases h

theorem holds_near (n : Near μ m) (I : Inv (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m)) {r}
    (h : Holds (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m) r) :
    Holds (HA y μ π) st (πA y π) (down (vkOf y) y.1.2 m) r := by
  rw [calls_swapped μ m]
  refine holds_swap (keys_same μ m) (fun k => ?_) (fun _ (k : number m.last ≤ 4) => part_early (n.early k) (by omega))
    (fun (k : 5 ≤ number m.last) c j head _ => post_same (fun _ => n.joins (by omega)) fun _ => n.counted (by omega) (by omega))
    (fun k => ?_) h
  swap
  · have e : μ.table = m.table := n.kept (by have := I.table; rw [k] at this; exact of_decide_eq_true this.symm)
    cases μ
    cases e
    rfl
  obtain ⟨a, b, c⟩ := draws_same (y := y) (π := π) (n.joins k)
  exact ⟨a, b, c, fun c j head e => post_same (fun _ => n.joins k) fun k => by omega⟩
theorem inv_near (μ) (I : Inv (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m)) :
    Inv (HA y μ π) st (πA y π) (down (vkOf y) y.1.2 m) := by
  have e : phaseKeys (HA y μ π) st (πA y π) = phaseKeys (HA y m π) st (πA y π) := by
    rw [calls_swapped μ m]
    exact phaseKeys_swap (keys_same μ m)
  refine ⟨I.joined, I.early, fun k => ⟨(I.enough k).1, (I.enough k).2.trans ?_⟩, I.held, I.unheld, I.untold, I.told,
    I.counted, I.uncounted, I.dealt, I.wanting, I.unfiled, I.filed, I.listed, I.passed, I.coin, I.table, I.made⟩
  exact congrArg (fun u : Option (ext.SigningKey × List ℕ) =>
    some ((HA y m π).kemKey (eA y m π).seed, (u.map (·.2)).getD [])) e.symm

theorem signedBy_ring {H K : Log.Calls} (hv : H.verify = K.verify) {k : setup.Keyring}
    {l : List (F × mldsa.verify.PublicKey)} (h1 : words k.parties = l.map (·.1.val)) (h2 : k.keys.val = l.map (·.2))
    (j c u s) : Log.signedBy H k j c u s = Log.signedBy K (ringOf l) j c u s := by
  have hl : l.length ≤ Usize.max := by
    have := k.keys.property
    rwa [h2, List.length_map] at this
  have e : ∀ {α : Type} (g : _ → α), (vec (l.map g)).val = l.map g := fun g => by
    unfold vec
    rw [dif_pos (by rwa [List.length_map])]
    simp
  unfold Log.signedBy ringOf
  dsimp only
  rw [e, e, hv, h2, show Rust.nats k.parties.val = _ from h1, Rust.nats, List.map_map]
  congr 4
  funext a
  show a.1.val = (BitVec.ofNat 16 a.1.val).toNat
  rw [BitVec.toNat_ofNat]
  have := ZMod.val_lt a.1
  omega

/-- The code reads the posts that the game reads. -/
theorem delivered_near (hs : SetupOk st) (n : Near μ m) {r} (h : Holds (HA y μ π) st (πA y π) (down (vkOf y) y.1.2 m) r)
    (b : List ℕ) :
    (delivered (HA y μ π) (setupOf y) (πA y π) (down (vkOf y) y.1.2 m) r b).map
        (inboxOf (HA y μ π) st (πA y π) (down (vkOf y) y.1.2 m)) =
      (messages (vkOf y) y.1.2 y.2.2 m π (dig r.context) b).map
        (inboxOf (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m)) := by
  have n0 : number m.last = 0 ↔ m.last = none := by rcases m.last with _ | s; simp [number]; cases s <;> simp [number]
  have n1 : number m.last = 1 ↔ m.last = some .join := by rcases m.last with _ | s; simp [number]; cases s <;> simp [number]
  have d : delivered (HA y μ π) (setupOf y) (πA y π) (down (vkOf y) y.1.2 m) r b =
      if number m.last = 0 then some fun _ => none else (Log.posts (HA y μ π).toCalls st.n.val
        (if number m.last = 1 then (setupOf y).keys else r.keys) (dig r.context) (number m.last) (G.point π).val b).map
          (Log.inbox b) := rfl
  rw [d]
  unfold messages
  dsimp only
  by_cases c0 : m.last = none
  · rw [if_pos c0, if_pos (n0.2 c0)]
    rfl
  rw [if_neg c0, if_neg (mt n0.1 c0)]
  have hp : ∀ j head, head.getD 0 0 = number m.last → (HA y μ π).toCalls.post (dig r.context) j head =
      (reading (vkOf y) y.1.2 y.2.2 m).toCalls.post (dig r.context) j head := fun j head e =>
    post_same (fun k => n.joins (by omega)) fun k => n.counted (by omega) (by omega)
  have hk : ∀ j c u s, Log.signedBy (HA y μ π).toCalls (if number m.last = 1 then (setupOf y).keys else r.keys) j c u s =
      Log.signedBy (reading (vkOf y) y.1.2 y.2.2 m).toCalls (if m.last = some .join then lastingRing (st := st) (vkOf y) else
        ringOf (present (rising (dom (p := model st) () m.joins)) fun j =>
          (joinsDown (vkOf y) m.joins j).bind fun x => G.base.phaseKey (x.2.take 2592))) j c u s := fun j c u s => by
    by_cases c1 : m.last = some .join
    · rw [if_pos c1, if_pos (n1.2 c1)]
      rfl
    rw [if_neg c1, if_neg (mt n1.1 c1)]
    obtain ⟨k1, k2⟩ := h.2.2.2.2.2.2.2.2.1
    rw [members_down (eB := eB y π m.joins)] at k1 k2
    exact signedBy_ring rfl k1 k2 j c u s
  by_cases c : m.last = some .deal ∨ m.last = some .spread
  · have e : (HA y μ π).toCalls.part = (reading (vkOf y) y.1.2 y.2.2 m).toCalls.part := by
      rcases c with c | c
      · exact part_early (n.early (by simp [c, number])) (by simp [c, number])
      · exact part_late (n.late (by simp [c, number])) (by simp [c, number])
          (n.counted (by simp [c, number]) (by simp [c, number]))
    have e1 := posts_same (n := st.n.val) (r := (G.point π).val) (b := b) hp hk e
    have e2 : inboxOf (HA y μ π) st (πA y π) (down (vkOf y) y.1.2 m) =
        inboxOf (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m) :=
      funext fun x => funext fun i => congrArg (x i).bind (funext fun _ => bodyOf_same rfl (congrFun e []) rfl)
    rw [e2]
    exact congrArg (fun u : Option _ => (u.map (Log.inbox b)).map _) e1
  · rw [not_or] at c
    exact posts_strip hp hk (fun _ _ => bodyOf_strip rfl c.1 c.2) fun _ _ => bodyOf_strip rfl c.1 c.2
theorem clash_near (n : Near μ m) {r b} (h : Clashes (HA y μ π) (setupOf y) (πA y π) (down (vkOf y) y.1.2 m) r b) :
    (m.last = some .deal ∨ m.last = some .spread) ∧
      ∃ j d, Log.Clash (reading (vkOf y) y.1.2 y.2.2 m).toCalls (dig r.context) j b d := by
  obtain ⟨c, x, -, j, u, -, -, es, he, a, ha, a', ha', k1, k2, k3, k4, k5⟩ := h
  replace c : number m.last = 2 ∨ number m.last = 8 := c
  have hp : ∀ j head, (reading (vkOf y) y.1.2 y.2.2 μ).post (dig r.context) j head =
      (reading (vkOf y) y.1.2 y.2.2 m).post (dig r.context) j head := fun j head =>
    post_same (fun _ => n.joins (by omega)) fun _ => n.counted (by omega) (by omega)
  refine ⟨?_, j.val, u.id, es, he, a, ha, a', ha', k1, k2, k3, (hp _ _).symm.trans k4, (hp _ _).symm.trans k5⟩
  revert c
  rcases m.last with _ | s
  · simp [number]
  · cases s <;> simp [number]

/-! ## The shape of what a delivery of bytes gives -/

variable {c : Dig} {b : List ℕ} {ms} (hb : Bytes b) (hm : messages (vkOf y) y.1.2 y.2.2 m π c b = some ms) {X}
  (hX : X = inboxOf (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m) ms)
include hb hm hX

theorem read_from {j u} (h : X j = some u) : ∃ x, (Bytes x.body ∧ ∀ p ∈ x.part, Bytes p) ∧
    bodyOf (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m) j x = some u := by
  rw [hX] at h
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨x, ?_, h2⟩
  unfold messages at hm
  dsimp only at hm
  split_ifs at hm
  all_goals first
    | (cases hm; cases h1)
    | (obtain ⟨ps, -, rfl⟩ := Option.map_eq_some_iff.1 hm; exact inbox_bytes hb h1)

theorem inbox_up (h : m.last ≠ some .show) :
    inboxUp (vkOf y) y.1.2 y.2.2 m π ms = up (vkOf y) y.1.2 (dom (p := model st) () m.joins) X := by
  funext i
  unfold inboxUp up
  rw [← hX]
  rcases e : X i with _ | ⟨u, a⟩
  · rfl
  obtain ⟨x, -, k⟩ := read_from hb hm hX e
  have hl : m.last = some (stepOf u) := bodyOf_step k
  cases u <;> first | exact absurd hl h | rfl
theorem shape_join {j ek u a} (h : X j = some (.join ek u, a)) :
    Bytes ek ∧ ek.length = 1568 ∧ G.base.kemValid ek ∧ Bytes u ∧ u.length = vkLen st := by
  obtain ⟨x, ⟨k, -⟩, e⟩ := read_from hb hm hX h
  obtain ⟨rfl, rfl, k1, k2⟩ := bodyOf_join e
  exact ⟨fun a ha => k a (List.mem_of_mem_take ha), List.length_take_of_le (by omega), k2,
    fun a ha => k a (List.mem_of_mem_drop ha), by rw [List.length_drop]; omega⟩
theorem shape_deal {i d a s} (h : X i = some (.deal d, a, s)) :
    Canon y.1.2 (dom (p := model st) () m.joins) i (turn y.1.2 (dom (p := model st) () m.joins) i d.1, d.2) ∧
      ∀ p ∈ a, ∃ b, Bytes b ∧ p = partOf st (G.point π ∈ 0 :: following st.f.val (dom (p := model st) () m.joins) i) b := by
  obtain ⟨x, ⟨-, k⟩, e⟩ := read_from hb hm hX h
  have hl : m.last = some .deal := bodyOf_step e
  obtain ⟨k1, k2, rfl⟩ := bodyOf_deal e
  rw [members_down (eB := eB y π m.joins)] at k2 ⊢
  refine ⟨⟨fun j hj => ?_, k2⟩, fun p hp => ?_⟩
  · refine (if_neg fun c => hj (dom_sub _ (in_erase.1 c).2)).trans ?_
    rw [k1, digestsOf, if_neg fun c => hj (party_committee c)]
    exact congrArg y.1.2.hash (if_pos (by simp [hl, number]))
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨q, k q hq, by rw [show (((proc G π 0).me : ℕ) : F) = G.point π from cast_val _]; rfl⟩
theorem shape_file {h x a} (e : X h = some (.file x, a)) :
    (∀ j, ∀ p ∈ x j, Bytes p.1 ∧ p.1.length = 1568) ∧ ∀ j ∉ (model st).committee (), x j = none := by
  obtain ⟨u, ⟨k, -⟩, e⟩ := read_from hb hm hX e
  exact bodyOf_file k e
theorem shape_spread {h x a s} (e : X h = some (.spread x, a, some s)) :
    ∀ c, width st #(dom (p := model st) () m.counted) ≤ c.val → s c = 0 := by
  obtain ⟨u, -, e⟩ := read_from hb hm hX e
  have := bodyOf_spread e
  rwa [dealers_down (eB := eB y π m.joins)] at this

end Refine.Seed.SessionTop.Proof.Machine
