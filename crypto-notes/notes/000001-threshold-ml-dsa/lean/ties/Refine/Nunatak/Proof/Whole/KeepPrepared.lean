import Refine.Nunatak.Proof.Whole.KeepGrow
import Refine.Nunatak.Proof.Whole.KeepSeeds
import Refine.Nunatak.Proof.Game.Keep
/-! # What the engine hands a signer is a finished batch of the model -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 RState toCap verifierPiece Part)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code

variable {Y : Scene} {G : MState → Prop} {g : Code.State} {N : Notes} {st : MState} {p : Party} {x : nunatak.party.Party}
  {rq : Request} {sid : Sid} {r : ERun} {P : Got} {y : nunatak.engine.Prepared}
theorem Scene.expands (F : Y.Fair) (ρ : Roles) (J : Piece) (sid : Sid) :
    Expands Y.C.O (Y.K.pair (ρ (lacking J))) (b64Bytes sid) (Y.seed ρ J sid) := F.1 _ ▸ Whole.expands Y.C _ sid
/-- A party holds few marks, and fewer batches than have run if it has not kept the batch named s. -/
theorem room {O K} (h : Holds O K G g N st p) (hx : g.party p = some x) (L : Listed g.names g.link st) {s : Bytes}
    (mem : s ∈ g.names.batches) (new : s ∉ (N.party p).batches.map (·.1)) :
    x.batches.val.length < 2 ^ 20 ∧ x.nonces.val.length ≤ 2 ^ 26 ∧ x.attempts.val.length ≤ 2 ^ 26 := by
  have T := (h.tracks hx).2
  have mk : Marks x (N.party p) := T.1.marks
  have S := T.2
  have a := (List.subperm_of_subset S.apart.2.1 (l₂ := N.names.nonces.map (·.1)) fun id hid => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hid
    obtain ⟨k, hk, -⟩ := S.nonces m hm
    exact nonce_mem S.names.2.2.2.2.1 hk).length_le
  have b := (List.subperm_of_subset S.apart.2.2 (l₂ := N.names.attempts) fun id hid => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hid
    obtain ⟨m, r, k, j, Q⟩ := S.placed (List.mem_range.1 ht)
    exact attempt_mem S.names.2.2.2.2.2 (find_iff.1 Q.find).1).length_le
  have c : ((N.party p).batches.map (·.1)).length ≤ (g.names.batches.erase s).length :=
    (List.subperm_of_subset T.2.apart.1 fun b hb => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      refine (List.mem_erase_of_ne fun z : b'.1 = s => new (z ▸ hb)).2 ?_
      rw [← show _ = (N.party p).batches from congrArg (·.1) mk.1] at hb'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨B', w, -⟩ := T.1.batches y hy
      exact batch_mem L.names.2.2.2.1 (h.names.1 ▸ w)).length_le
  have d := List.length_erase_of_mem mem
  have e := List.length_pos_of_mem mem
  have := L.sizes; have := L.count.2; have := mk.length
  simp only [List.length_map, List.length_range, h.names.1] at a b c; omega
theorem prepared_of (F : Y.Fair) (h : Holds Y.C.O Y.K G g N st p) (hx : g.party p = some x) (L : Listed g.names g.link st)
    (S : Seeds Y g.names g.link st rq sid) (A : Agrees Y g.names st r rq sid) (mem : b64Bytes sid ∈ g.names.batches)
    (ρ : ∀ j < rq.plan.fresh, ∀ k ∈ st.nonces[g.names.nonce (b64Bytes sid, j)]?, k.roles = rq.plan.roles)
    (me : rq.plan.roles (roleOf r.me) = p) (unkept : (b64Bytes sid, p) ∉ g.kept) (pok : rq.plan.Ok) (part : r.st.part = some P)
    (nm : bytes y.sid.val = b64Bytes sid) (ip : IsPlan y.plan rq.plan) (one : ∀ q, IsPlan q rq.plan → q = y.plan)
    (tags : HoldsTags (Y.inputs r rq sid) P (bytes y.tags.val))
    (lens : y.rounding.val.length = rq.plan.fresh ∧ y.masked.val.length = rq.plan.attempts.length)
    (gs : ∀ k, ∀ v ∈ y.rounding.val[k]?, Below 8 v.val ((Y.inputs r rq sid).gFresh r.st (toCap k)))
    (ws : ∀ a, ∀ w ∈ y.masked.val[a]?, Below 16 w.val ((Y.inputs r rq sid).w1Hat r.st (toCap a))) :
    ∃ B ns rs, IsPrepared Y.C.O Y.K p x N st y r.me B ns rs := by
  have new : b64Bytes sid ∉ (N.party p).batches.map (·.1) := fun y => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 y; exact unkept (e ▸ h.known.1 b hb)
  obtain ⟨-, -, ρ', pl, B, b₁, b₂, b₃, b₄, b₅, -, -, b₈⟩ := L.batch _ mem
  obtain ⟨q, hq, e₁, e₂⟩ := S.plan
  obtain rfl : q = (ρ', pl) := Option.some.inj (hq.symm.trans b₁)
  obtain rfl : pl = y.plan := one _ e₂
  have bρ : B.roles = rq.plan.roles := b₃.trans e₁
  have len := (plan_lengths ip).2
  have few : rq.plan.fresh ≤ 64 ∧ rq.plan.attempts.length ≤ 64 := ⟨pok.1, pok.2.2.1⟩
  have ex := Scene.expands F rq.plan.roles
  obtain ⟨B', hB, key⟩ := S.batch
  obtain rfl : B' = B := Option.some.inj (hB.symm.trans b₂)
  obtain ⟨P', hP, τ, hτ, t₁, t₂⟩ := A.tags
  obtain rfl : P' = P := Option.some.inj (hP.symm.trans part)
  obtain ⟨n₁, n₂⟩ := filterMap_range (f := fun j => st.nonces[g.names.nonce (b64Bytes sid, j)]?) fun j hj =>
    (S.nonces j hj).imp fun _ => (·.1)
  obtain ⟨r₁, r₂⟩ := filterMap_range (f := fun t => st.attempts[g.names.attempt (b64Bytes sid, t)]?) fun t ht =>
    (S.attempts t ht).imp fun _ => (·.1)
  generalize List.filterMap (fun j => st.nonces[g.names.nonce (b64Bytes sid, j)]?) _ = ns at n₁ n₂
  generalize List.filterMap (fun j => st.attempts[g.names.attempt (b64Bytes sid, j)]?) _ = rs at r₁ r₂
  have pris := fun n => h.pristine (b64Bytes sid, n) unkept
  have l₁ : lacking (verifierPiece r.me.rev) = roleOf r.me.rev ∧ lacking (pieceOf r.me) = roleOf r.me.rev := by
    generalize r.me = i; revert i; decide
  refine ⟨B', ns, rs, ⟨b₄, nm ▸ new, fun m hm z => unkept (nm ▸ z ▸ h.known.2 m hm), room h hx L mem new⟩,
    ⟨by rw [h.names.1, nm]; exact b₂, fun u hu => ⟨⟨bρ ▸ ip.roles, bρ ▸ me⟩, ?_, ?_, ?_⟩⟩,
    ⟨n₁.trans ip.fresh.symm, lens.1.trans n₁.symm, fun j k hk => ?_⟩,
    ⟨r₁.trans len.symm, lens.2.trans r₁.symm, fun t a ha => ?_⟩, ?_⟩
  · exact hu
  · show B'.key r.me.rev = _
    rw [key, bρ, nm, ← l₁.1]; exact (ex _ sid).batch.symm
  · show N.link (bytes y.sid.val) = _
    rw [h.names.2, nm, S.link, bρ]; exact (ex 2 sid).link.symm
  · have lj : j.val < rq.plan.fresh := n₁ ▸ some_lt hk
    rw [n₂ _ lj] at hk
    obtain ⟨k', hk', X⟩ := S.nonces _ lj
    obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
    have z := ρ _ lj k' hk'
    obtain ⟨u₁, u₂⟩ := (pris j.val).1 k' hk' r.me (z ▸ me)
    refine ⟨by rw [h.names.1, nm]; exact hk', u₁, u₂, ⟨z ▸ ip.roles, z ▸ me⟩, fun J _ => ?_, ?_⟩
    · rw [X, z]; simp only [oldName, nm]; exact ((ex J sid).nonce _ (by omega)).symm
    · have lt : j.val < y.rounding.val.length := lens.1 ▸ lj
      rw [A.rounding _ lj k' hk', getElem!_pos y.rounding.val _ lt]; exact gs _ _ (List.getElem?_eq_getElem lt)
  · have lt : t.val < rq.plan.attempts.length := r₁ ▸ some_lt ha
    rw [r₂ _ lt] at ha
    obtain ⟨a', ha', X, E⟩ := S.attempts _ lt
    obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
    obtain ⟨a'', ha'', z₁, z₂⟩ := b₈ t.val _ (List.getElem?_eq_getElem (len ▸ lt))
    obtain rfl : a'' = a' := Option.some.inj (ha''.symm.trans ha')
    refine ⟨by rw [h.names.1, nm]; exact ha', z₁, (pris t.val).2 a'' ha' r.me (by rw [z₁, bρ]; exact me), ?_,
      fun m e₁ e₂ e₃ e₄ e₅ => ⟨fun J _ => ?_, ?_, ?_, ?_, e₃, e₄, e₅⟩⟩
    · rw [h.names.1, n₁, z₂, nm, ← ip.fresh, getElem!_pos y.plan.attempts.val _ (len ▸ lt)]
    · rw [X, z₁, bρ, nm, e₁]; exact ((ex J sid).attempt _ (by omega)).symm
    · rw [(E _).1, z₁, bρ, nm, e₁, ← l₁.2]; exact ((ex _ sid).eta _ (by omega)).symm
    · show a''.key r.me.rev = _
      rw [(E _).2, z₁, bρ, nm, e₁, ← l₁.1]; exact ((ex _ sid).key _ (by omega)).symm
    · have lt' : t.val < y.masked.val.length := lens.2 ▸ lt
      rw [A.masked _ lt a'' ha', e₂, getElem!_pos y.masked.val _ lt']; exact ws _ _ (List.getElem?_eq_getElem lt')
  · rw [tags_bytes tags pok hτ, dealtTags, t₁ B' hB]
    refine congrArg (fun l : Bytes => (List.ofFn fun k => tagBytes (τ.1 k)).flatten ++ l) ?_
    have : rs.map (·.tag r.me) = (List.range rq.plan.attempts.length).map fun t => τ.2 (toCap t) := by
      refine List.ext_getElem? fun t => ?_
      by_cases ht : t < rq.plan.attempts.length
      · obtain ⟨a, ha, -⟩ := S.attempts t ht
        simp only [List.getElem?_map, r₂ t ht, Option.mem_def.1 ha, Option.map_some, t₂ t ht a ha, List.getElem?_range ht]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have z := congrArg (List.flatMap fun v : AttemptTags etaMac => fieldBytes v.2.2 ++ tagBytes v.1 ++ tagBytes v.2.1) this
    rw [List.flatMap_map, List.flatMap_map] at z
    exact z.symm

end Refine.Nunatak.Whole
