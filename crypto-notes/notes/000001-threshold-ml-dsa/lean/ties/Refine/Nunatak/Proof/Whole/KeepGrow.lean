import Refine.Nunatak.Proof.Whole.KeepJoin
import Refine.Nunatak.Proof.Dealer.Bits
/-! # The relations after a batch joins signing -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 RState toCap records verifierPiece Part)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code

section Signing
variable {O : Oracles} {c : Corruption} {K : Keys} {G G' : MState → Prop} {g : Code.State} {N : Notes} {st R : MState} {p : Party}
  {roles : Roles} {sid key : Bytes} {plan : nunatak.engine.Plan} {B : BatchRec} {ns : List NRec} {rs : List ARec}
theorem joinNames_eq (M : Names) : joinNames M roles sid plan = grown M roles sid plan := by
  simp [joinNames, grown, List.map_map, Function.comp_def]
theorem reground (I : Inv O c K G g N st) (h : G' st) : Inv O c K G' g N st :=
  ⟨I.whole, fun p hp => let H := I.holds p hp
    ⟨H.names, H.kept, h, H.near, H.roles, H.approvals, H.party, H.known, H.pristine⟩, I.corrupt, I.links, I.took, I.signs⟩
theorem tracks_grow {x} (T : Tracks O K p x N st) (L : Listed N.names N.link st) (run : Runnable N.names roles sid plan)
    (F : Code.Fits N.names roles sid plan B ns rs) : Tracks O K p x (growNotes N roles sid plan key) (app st [B] ns rs) := by
  refine ⟨?_, Sound.grow T.2 (L.brings run F)⟩
  obtain ⟨-, -, -, l₁, l₂, l₃⟩ := L.names
  have M := T.1
  have lk {b B₀} (w : st.batches[N.names.batch b]? = some B₀) : update N.link sid key b = N.link b :=
    update_of_ne (fun x : b = sid => run.2.1 (x ▸ batch_mem l₁ w)) _ _
  refine ⟨M.number, M.pieces, M.key, M.marks, fun b hb => ?_, fun m hm => ?_, fun t m hm => ?_, ?_⟩
  · obtain ⟨B₀, w, i, H⟩ := M.batches b hb
    refine ⟨B₀, ?_, i, H.roles, H.tags, H.key, (lk w).trans H.link⟩
    show _ ∈ (app st [B] ns rs).batches[(grown N.names roles sid plan).batch _]?
    rw [grown_batch (batch_mem l₁ w), Option.mem_def, app_batches (some_lt w)]; exact w
  · obtain ⟨k, w, i, H⟩ := M.nonces m hm
    refine ⟨k, ?_, i, H⟩
    show _ ∈ (app st [B] ns rs).nonces[(grown N.names roles sid plan).nonce _]?
    rw [grown_nonce (nonce_mem l₂ w), Option.mem_def, app_nonces (some_lt w)]; exact w
  · obtain ⟨b, hb, r, w, v, H⟩ := M.attempts t m hm
    refine ⟨b, hb, r, ?_, ?_, H⟩
    · show _ ∈ (app st [B] ns rs).attempts[(grown N.names roles sid plan).attempt ((N.party p).id t)]?
      rw [grown_attempt (attempt_mem l₃ w), Option.mem_def, app_attempts (some_lt w)]; exact w
    · show _ = (app st [B] ns rs).batches[(grown N.names roles sid plan).batch _]?
      rw [grown_batch (batch_mem l₁ v.symm), app_batches (some_lt v.symm)]; exact v
  · have s := M.session
    show match x.signing, (N.party p).session with
      | some y, some z => HasSession _ K p x _ _ y z | none, none => True | _, _ => False
    revert s
    cases x.signing <;> cases (N.party p).session <;> intro s
    · trivial
    · exact s.elim
    · exact s.elim
    · refine ⟨s.notes, s.key, ⟨s.batches.1, fun e he => ?_⟩, s.steps.imp fun a u w => w.imp id ?_⟩
      · obtain ⟨b, hb, a₁, a₂, a₃, a₄, a₅⟩ := s.batches.2 e he
        obtain ⟨B₀, w, -⟩ := M.batches b (List.mem_of_getElem? hb)
        exact ⟨b, hb, a₁, a₂, a₃, a₄, a₅.trans (lk w).symm⟩
      · rintro ⟨t, ht, r, f, H⟩
        refine ⟨t, ht, r, ?_, H⟩
        show _ ∈ (app st [B] ns rs).find ((grown N.names roles sid plan).attempt ((N.party p).id t))
        rw [grown_attempt (attempt_mem l₃ (find_iff.1 f).1)]; exact app_find f _ _ _
/-- The relation of signing after a batch, for any records R of the game that are near the new ones. -/
theorem inv_grow (I : Inv O c K G g N st) (L : Listed g.names g.link st) (run : Runnable g.names roles sid plan)
    (F : Code.Fits g.names roles sid plan B ns rs) (hk : key.length = 32) (h : G' (app st [B] ns rs)) (near : Near R (app st [B] ns rs))
    (old : ∀ j r, g.records.find j = some r → R.find j = some r) :
    Inv O c K G' { g with records := R, names := grown g.names roles sid plan, link := update g.link sid key }
      (growNotes N roles sid plan key) (app st [B] ns rs) := by
  obtain ⟨p, hp⟩ := exists_honest c
  have e := (I.holds p hp).names
  have A := L.brings run F
  have L' := L.grow run F hk
  have l₃ := L.names.2.2.2.2.2
  refine ⟨I.whole, fun q hq => ?_, I.corrupt, ⟨fun id hid => ?_, fun e he => ?_, I.links.shaped, fun e he => ?_⟩,
    fun j ⟨r, k⟩ f i m hi e => ?_, I.signs⟩
  · have H := I.holds q hq
    refine ⟨⟨congrArg (grown · roles sid plan) e.1, congrArg (fun l : Bytes → Bytes => update l sid key) e.2⟩, H.kept, h, near,
      L'.roles, H.approvals, ?_, H.known, fun id hid => ⟨fun k w i e => ?_, fun r w i e => ?_⟩⟩
    · have w := H.party
      show match g.party q with | none => _ | some x => _
      split at w <;> rename_i y <;> simp only [y]
      · exact ⟨w.1, w.2.1, fun k hk i => (List.mem_append.1 hk).elim (w.2.2 k · i) fun x => (F.nonces.2 k x).2.1 i⟩
      · exact ⟨w.1, tracks_grow w.2 (by rw [e.1, e.2]; exact L) (e.1 ▸ run) (e.1 ▸ F)⟩
    · rcases A.nonce_back w with w | w
      · exact (H.pristine id hid).1 k w i e
      · exact ⟨(F.nonces.2 k w).2.2 i, (F.nonces.2 k w).2.1 i⟩
    · rcases A.attempt_back w with w | w
      · exact (H.pristine id hid).2 r w i e
      · exact (A.new L.names.2.1 w).2.1.1 i
  · have hid : id ∈ (grown g.names roles sid plan).attempts := e.1 ▸ hid
    exact ⟨(L'.batch _ (L'.origin.2 id hid).1).1, (L'.origin.2 id hid).2⟩
  · obtain ⟨num, msg, r, k, rest, a, f, b⟩ := I.links.sealed e he
    exact ⟨num, msg, r, k, rest, List.mem_append_left _ a, by
      show (app st [B] ns rs).find ((grown N.names roles sid plan).attempt _) = _
      rw [grown_attempt a]; exact app_find f _ _ _, b⟩
  · obtain ⟨j, r, k, f, a, b⟩ := I.links.log e he
    have up (i) (s : Spent' g j i) :
        Spent' { g with records := R, names := grown g.names roles sid plan, link := update g.link sid key } j i := by
      obtain ⟨r₀, f₀, s⟩ := s
      refine ⟨r₀, old j _ f₀, ?_⟩
      show ((grown g.names roles sid plan).attempts[j]!, _) ∈ g.spent
      rwa [getElem!_grown (l₃ ▸ some_lt (find_iff.1 f).1)]
    exact ⟨j, r, k, app_find f _ _ _, a, fun σ x => ⟨(b σ x).1, (b σ x).2.imp (fun y => ⟨y.1, up _ y.2⟩) fun y => ⟨y.1, up _ y.2⟩⟩⟩
  · rcases find_app_back L.found f with f | ⟨hr, -⟩
    · show ((grown g.names roles sid plan).attempts[j]!, _) ∈ g.took
      rw [getElem!_grown (l₃ ▸ some_lt (find_iff.1 f).1)]; exact I.took j _ f i m hi e
    · rw [show r.message i = none from (A.new L.names.2.1 hr).2.1.1 i] at e; cases e
end Signing

variable {Y : Scene} {z z' : Z} {M : Names} {link : Bytes → Bytes} {st : MState} {rq : Request} {sid : Sid} {r : ERun}
  {plan : nunatak.engine.Plan} {B : BatchRec} {ns : List NRec} {rs : List ARec}
theorem plan_lengths {p} (h : IsPlan plan p) : plan.old.val.length = p.old.length ∧ plan.attempts.val.length = p.attempts.length :=
  ⟨by simpa using congrArg List.length h.old, by simpa [nats] using congrArg List.length h.attempts⟩
theorem plan_place {p} (h : IsPlan plan p) {t : ℕ} {a} (ha : plan.attempts.val[t]? = some a) : a.val = p.placeOf t := by
  have := congrArg (·[t]?) h.attempts
  simp only [nats, List.getElem?_map, ha, Option.map_some] at this
  simp [Nunatak.Engine.Plan.placeOf, ← this]
theorem plan_old {p} (h : IsPlan plan p) : plan.old.val.map oldName = p.old.map fun o => (b64Bytes o.1, o.2.val) := h.old
theorem Ground.mem (G : Ground Y z M link st) : b64Bytes sid ∈ M.batches ↔ sid ∈ z.settled := by
  rw [G.settled]; exact List.mem_map_of_injective Y.h.1
theorem roles_mem (L : Listed M link st) {id : Name} {n} (h : st.nonces[M.nonce id]? = some n) : (id, n.roles) ∈ M.nonces := by
  have m := nonce_mem L.names.2.2.2.2.1 h
  have lt : M.nonce id < (M.nonces.map (·.1)).length := List.idxOf_lt_length_iff.2 m
  have a := List.getElem_idxOf lt
  have b := congrArg (·[M.nonce id]?) L.names.2.2.2.2.1
  rw [List.length_map] at lt
  simp only [List.getElem?_map, h, List.getElem?_eq_getElem lt, Option.map_some, Option.some.injEq] at b
  have := List.getElem_mem lt
  rwa [show M.nonces[M.nonce id] = (id, n.roles) from Prod.ext ((List.getElem_map (l := M.nonces) Prod.fst).symm.trans a) b] at this
theorem new_batch {sid'} (run : sid' ∉ M.batches) {roles} : (grown M roles sid' plan).batch sid' = M.batches.length := by
  simp [grown, Names.batch, List.idxOf_append_of_notMem run]
theorem new_nonce (L : Listed M link st) {s} (run : s ∉ M.batches) {roles j} (h : j < plan.fresh.val) :
    (grown M roles s plan).nonce (s, j) = st.nonces.length + j := by
  have nm : (s, j) ∉ M.nonces.map (·.1) := fun x => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 x
    exact run (by have := L.origin.1 y hy; rwa [e] at this)
  have := congrArg List.length L.names.2.2.2.2.1
  simp only [List.length_map] at this
  simp only [grown, Names.nonce, List.map_append, List.map_map, Function.comp_def, List.map_id']
  rw [List.idxOf_append_of_notMem nm, idxOf_range_map s h, List.length_map, this]
theorem new_attempt (L : Listed M link st) {s} (run : s ∉ M.batches) {roles t} (h : t < plan.attempts.val.length) :
    (grown M roles s plan).attempt (s, t) = st.attempts.length + t := by
  simp only [grown, Names.attempt]
  rw [List.idxOf_append_of_notMem fun x => run (L.origin.2 _ x).1, idxOf_range_map s h, L.names.2.2.2.2.2]
variable (G : Ground Y z M link st) (hr : r ∈ z.runs) (q : r.request = some rq) (ip : IsPlan plan rq.plan) (pok : rq.plan.Ok)
  (new : sid ∉ z.settled)
include G hr q ip
theorem Ground.old_at {i : ℕ} {o} (ho : rq.plan.old[i]? = some o) :
    ∃ n ∈ st.nonces[M.nonce (b64Bytes o.1, o.2.val)]?, n.roles = rq.plan.roles := by
  obtain ⟨-, n, hn, e, -⟩ := G.old r hr i o (request_plan q ▸ ho)
  exact ⟨n, hn, request_plan q ▸ e⟩
include new in
theorem Ground.runnable (valid : nunatak.engine.Plan.valid plan = ok true) (few : M.batches.length < 2 ^ 20) :
    Runnable M rq.plan.roles (b64Bytes sid) plan := by
  refine ⟨Y.h.2.1 _, fun x => new (G.mem.1 x), few, valid, ip.roles, fun o ho => ?_⟩
  obtain ⟨o', ho', e⟩ := List.mem_map.1 (plan_old ip ▸ List.mem_map_of_mem (f := oldName) ho)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ho'
  obtain ⟨n, hn, x⟩ := G.old_at hr q ip hi
  rw [← e, ← x]; exact roles_mem G.listed hn
include new pok in
theorem Ground.fits (D : Made Y z' st rq sid B ns rs) (ix : z'.index = z.index) :
    Code.Fits M rq.plan.roles (b64Bytes sid) plan B ns rs := by
  refine ⟨D.batch.1, ⟨D.lengths.1.trans ip.fresh.symm, fun n hn => ?_⟩,
    List.forall₂_iff_get.2 ⟨D.lengths.2.trans (plan_lengths ip).2.symm, fun t a b => ?_⟩⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hn
    exact ⟨(D.nonces j n hj).1, (D.nonces j n hj).2.1⟩
  obtain ⟨x, y, w, -⟩ := D.attempts t _ (List.getElem?_eq_getElem a)
  refine ⟨x, w.trans ?_, y⟩
  have pl := plan_place ip (List.getElem?_eq_getElem b)
  have lt : rq.plan.placeOf t < rq.plan.fresh + rq.plan.old.length := by
    have := (plan_lengths ip).2 ▸ b
    refine pok.2.2.2.2.1 _ ?_
    simp [Nunatak.Engine.Plan.placeOf, this]
  simp only [List.get_eq_getElem, pl, places, plan_old ip, ip.fresh]
  split
  · rename_i f
    rw [← new_nonce (plan := plan) (roles := rq.plan.roles) G.listed (fun x => new (G.mem.1 x)) (ip.fresh ▸ f)]
    congr 1; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left, f]
  · rename_i f
    have l : rq.plan.placeOf t - rq.plan.fresh < rq.plan.old.length := by omega
    obtain ⟨n, hn, -⟩ := G.old_at hr q ip (List.getElem?_eq_getElem l)
    have := (G.index _ _).trans (if_pos (nonce_mem G.listed.names.2.2.2.2.1 hn))
    have e : (List.map (fun x => (b64Bytes sid, x)) (List.range rq.plan.fresh) ++
        List.map (fun o => (b64Bytes o.1, o.2.val)) rq.plan.old)[rq.plan.placeOf t]! =
        (b64Bytes rq.plan.old[rq.plan.placeOf t - rq.plan.fresh].1, rq.plan.old[rq.plan.placeOf t - rq.plan.fresh].2.val) := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append, f, l]
    rw [e, grown_nonce (nonce_mem G.listed.names.2.2.2.2.1 hn)]
    simp only [Nunatak.Engine.Plan.oldAt, if_neg f, List.getElem?_eq_getElem l, Option.bind_some, RState.indexOf, ix]
    exact congrArg (·.getD 0) this
omit hr q ip
variable {run : ℕ} {z₁ : Z}
theorem Ground.batch_of (R : ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1) (n : (rq, sid) ∈ z.names) (s : sid ∈ z.settled) : Seeds Y M link st rq sid ∧
    ∀ j < rq.plan.fresh, ∀ k ∈ st.nonces[M.nonce (b64Bytes sid, j)]?, k.roles = rq.plan.roles := by
  obtain ⟨rq', n', S⟩ := G.seeds sid s
  obtain rfl : rq' = rq := R _ n' _ n rfl
  refine ⟨S, fun j hj k hk => ?_⟩
  obtain ⟨y, hy, e, ip⟩ := S.plan
  obtain ⟨-, -, ρ, pl, B₀, b₁, -, -, -, -, b₆, -⟩ := G.listed.batch _ (G.mem.2 s)
  obtain rfl : y = (ρ, pl) := Option.some.inj (hy.symm.trans b₁)
  have := List.inj_on_of_nodup_map G.listed.names.2.1 (roles_mem G.listed hk) (b₆ j (ip.fresh ▸ hj)) rfl
  exact (congrArg Prod.snd this).trans e
/-- The run of a batch that has joined is marked and keeps its nonces. -/
theorem Ground.marks (h : Ripe Y z₁ run r rq sid) (e₁ : z.runs = z₁.runs) (e₂ : z.names = z₁.names) (s : sid ∈ z.settled)
    (runs : z'.runs = z.runs.set run (marked r))
    (names : z'.names = z.names) (kept : z'.kept = (Y.kept z run r rq sid).kept) (settled : z'.settled = z.settled)
    (index : z'.index = z.index) : Ground Y z' M link st := by
  have back {a} (ha : a ∈ z'.runs) : a ∈ z.runs ∨ a = marked r := List.mem_or_eq_of_mem_set (runs ▸ ha)
  have m : r ∈ z.runs := e₁ ▸ h.mem
  have A := G.agrees r m rq h.named.1 sid h.named.2 s h.ends.2
  obtain ⟨S, ρ⟩ := G.batch_of (e₂ ▸ h.runs.names.2) (e₂ ▸ h.name) s
  refine ⟨G.listed, settled ▸ G.settled, by simpa only [RState.indexOf, index] using G.index,
    by rw [settled, names]; exact G.seeds, fun a ha => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · rw [settled]
    rcases back ha with x | rfl
    · exact G.agrees a x
    · exact fun u hu v hv w y => let A := G.agrees r m u hu v hv w y; ⟨A.1, A.2, A.3, A.4⟩
  · rw [settled]
    rcases List.mem_append.1 (kept ▸ hy) with x | x
    · exact G.kept y x
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 x
      have lt : k < rq.plan.fresh := request_plan h.named.1 ▸ List.mem_range.1 hk
      obtain ⟨n, hn, -⟩ := S.nonces k lt
      exact ⟨s, n, hn, (ρ k lt n hn).trans (congrArg (·.roles) (request_plan h.named.1)), A.rounding k lt n hn⟩
  · rw [settled]
    rcases back ha with x | rfl
    exacts [G.old a x, G.old r m]
/-- The batch joins signing. -/
theorem Ground.joins (h : Ripe Y z run r rq sid) (R' : Runs Y z') (e : z'.runs = z.runs.set run (marked r))
    (D : Made Y z' st rq sid B ns rs) (ip : IsPlan plan rq.plan) (run' : Runnable M rq.plan.roles (b64Bytes sid) plan)
    (F : Code.Fits M rq.plan.roles (b64Bytes sid) plan B ns rs) (runs : z₁.runs = z.runs) (names : z₁.names = z.names)
    (kept : z₁.kept = z.kept) (settled : z₁.settled = z.settled ++ [sid]) (index : z₁.index = z.index ++
      (List.range rq.plan.fresh).zipWith (fun k i => ((sid, k), i)) ((List.range rq.plan.fresh).map (st.nonces.length + ·))) :
    Ground Y z₁ (grown M rq.plan.roles (b64Bytes sid) plan)
      (update link (b64Bytes sid) (b32Bytes (Y.seed rq.plan.roles 2 sid).onlineMac)) (app st [B] ns rs) := by
  have L := G.listed
  obtain ⟨-, -, -, l₁, l₂, l₃⟩ := L.names
  have new := run'.2.1
  have up {s} (x : s ∈ z.settled) : s ∈ z₁.settled := settled ▸ List.mem_append_left _ x
  have nb {s B₀} (w : st.batches[M.batch s]? = some B₀) :
      (app st [B] ns rs).batches[(grown M rq.plan.roles (b64Bytes sid) plan).batch s]? = some B₀ := by
    rw [grown_batch (batch_mem l₁ w), app_batches (some_lt w)]; exact w
  have nn {id k} (w : st.nonces[M.nonce id]? = some k) :
      (app st [B] ns rs).nonces[(grown M rq.plan.roles (b64Bytes sid) plan).nonce id]? = some k := by
    rw [grown_nonce (nonce_mem l₂ w), app_nonces (some_lt w)]; exact w
  have na {id k} (w : st.attempts[M.attempt id]? = some k) :
      (app st [B] ns rs).attempts[(grown M rq.plan.roles (b64Bytes sid) plan).attempt id]? = some k := by
    rw [grown_attempt (attempt_mem l₃ w), app_attempts (some_lt w)]; exact w
  have fb : (app st [B] ns rs).batches[(grown M rq.plan.roles (b64Bytes sid) plan).batch (b64Bytes sid)]? = some B := by
    simp [new_batch new, app, l₁]
  have fn {j} (hj : j < rq.plan.fresh) :
      (app st [B] ns rs).nonces[(grown M rq.plan.roles (b64Bytes sid) plan).nonce (b64Bytes sid, j)]? = ns[j]? := by
    simp [new_nonce L new (ip.fresh ▸ hj), app, List.getElem?_append_right]
  have fa {t} (ht : t < rq.plan.attempts.length) :
      (app st [B] ns rs).attempts[(grown M rq.plan.roles (b64Bytes sid) plan).attempt (b64Bytes sid, t)]? = rs[t]? := by
    simp [new_attempt L new ((plan_lengths ip).2 ▸ ht), app, List.getElem?_append_right]
  refine ⟨L.grow run' F (b32Bytes_length _), by simp [grown, settled, G.settled], fun s j => ?_, fun s hs => ?_,
    fun a ha u hu s hs w part => ?_, fun y hy => ?_, fun a ha i o ho => ?_⟩
  · have old := G.index s j
    have mem : (b64Bytes s, j) ∈ (grown M rq.plan.roles (b64Bytes sid) plan).nonces.map (·.1) ↔
        (b64Bytes s, j) ∈ M.nonces.map (·.1) ∨ s = sid ∧ j < rq.plan.fresh := by
      simp only [grown, List.map_append, List.mem_append, List.map_map, Function.comp_def, List.map_id', ip.fresh]
      refine or_congr_right ⟨fun x => ?_, fun x => List.mem_map.2 ⟨j, List.mem_range.2 x.2, x.1 ▸ rfl⟩⟩
      obtain ⟨k, hk, x⟩ := List.mem_map.1 x
      exact ⟨Y.h.1 (congrArg Prod.fst x).symm, (show k = j from congrArg Prod.snd x) ▸ List.mem_range.1 hk⟩
    simp only [RState.indexOf, index, List.find?_append, List.zipWith_map_right, List.zipWith_self, List.find?_map] at old ⊢
    by_cases o : (b64Bytes s, j) ∈ M.nonces.map (·.1)
    · rw [if_pos o] at old
      obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 old
      rw [if_pos (mem.2 (.inl o)), grown_nonce o, hy, ← ey]; rfl
    rw [if_neg o, Option.map_eq_none_iff] at old
    rw [old, Option.none_or]
    by_cases f : s = sid ∧ j < rq.plan.fresh
    · obtain ⟨rfl, hj⟩ := f
      rw [if_pos (mem.2 (.inr ⟨rfl, hj⟩)), new_nonce L new (ip.fresh ▸ hj), show (List.range rq.plan.fresh).find? _ = some j from ?_]
      · rfl
      · refine List.find?_range_eq_some.2 ⟨by simp, List.mem_range.2 hj, fun k hk => ?_⟩
        simp; omega
    · rw [if_neg fun x => (mem.1 x).elim o f, show (List.range rq.plan.fresh).find? _ = none from ?_]
      · rfl
      · refine List.find?_eq_none.2 fun k hk x => f ?_
        simp only [Function.comp_apply, decide_eq_true_eq, Prod.mk.injEq] at x
        exact ⟨x.1.symm, x.2 ▸ List.mem_range.1 hk⟩
  · rw [names]
    rcases List.mem_append.1 (settled ▸ hs) with x | x
    · obtain ⟨u, hu, S⟩ := G.seeds s x
      have m := G.mem.2 x
      refine ⟨u, hu, ?_, ?_, ?_, fun j hj => ?_, fun t ht => ?_⟩
      · obtain ⟨y, hy, w⟩ := S.plan
        refine ⟨y, ?_, w⟩
        rw [grown_batch m, Option.mem_def]; simp only [grown]; rw [List.getElem?_append_left (some_lt hy)]; exact hy
      · rw [update_of_ne fun e : b64Bytes s = b64Bytes sid => new (e ▸ m)]; exact S.link
      · obtain ⟨y, hy, w⟩ := S.batch; exact ⟨y, nb hy, w⟩
      · obtain ⟨y, hy, w⟩ := S.nonces j hj; exact ⟨y, nn hy, w⟩
      · obtain ⟨y, hy, w⟩ := S.attempts t ht; exact ⟨y, na hy, w⟩
    · obtain rfl : s = sid := by simpa using x
      refine ⟨rq, h.name, ⟨(rq.plan.roles, plan), ?_, rfl, ip⟩, update_self .., ⟨B, fb, D.batch.2⟩, fun j hj => ?_, fun t ht => ?_⟩
      · rw [new_batch new, ← L.count.1]; simp [grown]
      · have lt : j < ns.length := D.lengths.1 ▸ hj
        exact ⟨ns[j], (fn hj).trans (List.getElem?_eq_getElem lt), (D.nonces j _ (List.getElem?_eq_getElem lt)).2.2.1⟩
      · have lt : t < rs.length := D.lengths.2 ▸ ht
        obtain ⟨-, -, -, a, b, -⟩ := D.attempts t _ (List.getElem?_eq_getElem lt)
        exact ⟨rs[t], (fa ht).trans (List.getElem?_eq_getElem lt), a, b⟩
  · rw [runs] at ha
    rcases List.mem_append.1 (settled ▸ w) with x | x
    · have A := G.agrees a ha u hu s hs x part
      obtain ⟨S, -⟩ := G.batch_of h.runs.names.2 (h.runs.name ha hs hu) x
      obtain ⟨P, hP, τ, hτ, t₁, t₂⟩ := A.tags
      refine ⟨A.ended, ⟨P, hP, τ, hτ, fun B₀ w => ?_, fun t ht k w => ?_⟩, fun j hj k w => ?_, fun t ht k w => ?_⟩
      · obtain ⟨y, hy, -⟩ := S.batch; exact t₁ B₀ (hy.trans ((nb hy).symm.trans w))
      · obtain ⟨y, hy, -⟩ := S.attempts t ht; exact t₂ t ht k (hy.trans ((na hy).symm.trans w))
      · obtain ⟨y, hy, -⟩ := S.nonces j hj; exact A.rounding j hj k (hy.trans ((nn hy).symm.trans w))
      · obtain ⟨y, hy, -⟩ := S.attempts t ht; exact A.masked t ht k (hy.trans ((na hy).symm.trans w))
    · obtain rfl : s = sid := by simpa using x
      obtain rfl : u = rq := Option.some.inj (hu.symm.trans (h.runs.request ha hs h.name))
      obtain ⟨b, hb, e₁, e₂, e₃, e₄⟩ : ∃ b ∈ z'.runs, b.sid = some s ∧ b.me = a.me ∧ b.st = a.st ∧ Y.inputs b u s = Y.inputs a u s := by
        rcases mem_set_or (marked r) h.at' ha with y | rfl
        exacts [⟨a, e ▸ y, hs, rfl, rfl, rfl⟩, ⟨marked a, e ▸ mem_set_self _ h.at', hs, rfl, rfl, rfl⟩]
      obtain ⟨v, hv, -⟩ := h.runs.honest a ha
      obtain ⟨b', hb', m, s', -, -, ended⟩ := h.signers a.me (by rw [request_plan hu]; exact honest_at.1 (v ▸ hv))
      obtain rfl := R'.unique (e ▸ hb') hb s' e₁ (m.trans e₂.symm)
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 part
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (h.runs.parts a ha P hP)
      obtain ⟨t₁, t₂⟩ := D.tags b' hb e₁ P (e₃ ▸ hP) τ hτ
      refine ⟨e₃ ▸ ended, ⟨P, hP, τ, hτ, fun B₀ w => ?_, fun t ht k w => e₂ ▸ t₂ t k ((fa ht).symm.trans w)⟩,
        fun j hj k w => ?_, fun t ht k w => ?_⟩
      · obtain rfl := Option.some.inj (fb.symm.trans w); exact e₂ ▸ t₁
      · rw [← e₄, ← e₃]; exact (D.nonces j k ((fn hj).symm.trans w)).2.2.2 b' hb e₁ ended
      · rw [← e₄, ← e₃]; exact (D.attempts t k ((fa ht).symm.trans w)).2.2.2.2.2 b' hb e₁ ended
  · obtain ⟨x, n, hn, w⟩ := G.kept y (kept ▸ hy); exact ⟨up x, n, nn hn, w⟩
  · obtain ⟨x, n, hn, w⟩ := G.old a (runs ▸ ha) i o ho; exact ⟨up x, n, nn hn, w⟩

end Refine.Nunatak.Whole
