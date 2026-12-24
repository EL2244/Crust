import Refine.Nunatak.Proof.Whole.KeepPrepared
import Refine.Nunatak.Proof.Whole.Finish
import Refine.Nunatak.Proof.Whole.Quiet
/-! # The finish of a batch at a signer -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 RState toCap verifierPiece Part records)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code
open nunatak (Abort)

section Calls
variable {O : Oracles} {K : Keys} {N : Notes} {st : MState} {p : Party} {x : nunatak.party.Party} [nunatak.Ext] (P : Called O K)
include P
theorem forgets (T : Tracks O K p x N st) : ∃ x', nunatak.party.Party.forget x = ok x' ∧ x'.preparing = x.preparing ∧
    x'.seen = x.seen ∧ Tracks O K p x' (N.upd p Note.forget) st := by
  obtain ⟨x', run, a, b, e, N', s₁, Y, -, T', -⟩ := WP.spec_imp_exists (P p ⟨0, false⟩ x N st T).forget
  rw [yields_iff, sem_change', pure_inj] at Y
  cases Y
  exact ⟨x', run, b, a.2.2.2, T'⟩
theorem keeps {y i B ns rs} (T : Tracks O K p x N st) (Q : IsPrepared O K p x N st y i B ns rs) :
    ∃ a x₁ x₂ x₃, nunatak.party.Party.keep { x with preparing := none } y = ok (a, x₁) ∧
      (match a with | .Ok _ => x₂ = x₁ | .Err _ => nunatak.party.Party.drop_plan x₁ y.plan = ok x₂) ∧
      nunatak.party.Party.forget x₂ = ok x₃ ∧ x₃.preparing = none ∧ x₃.seen = x.seen ∧
      match keep (bytes y.sid.val) y.plan { N.party p with working := none } with
      | .ok n => said id a = .ok () ∧ Tracks O K p x₃ (N.upd p fun _ => n.forget) st
      | .error e => said id a = .error e ∧
          Tracks O K p x₃ (N.upd p fun n => (dropPlan y.plan { n with working := none }).forget) st := by
  have Q' : IsPrepared O K p { x with preparing := none } (N.upd p ({ · with working := none })) st y i B ns rs :=
    ⟨by rw [upd_party]; exact Q.plan, Q.batch, Q.nonces, Q.attempts, Q.tags⟩
  obtain ⟨⟨a, x'⟩, run, sm, pr, o, N', s₁, Y, E, T', -⟩ :=
    WP.spec_imp_exists ((P _ ⟨0, false⟩ _ _ st (Tracks.work T none)).keep y i B ns rs Q')
  rw [yields_iff, sem_bind_ok _ _ _ (sem_me ..), sem_bind, sem_liftExcept, pure_bind, upd_party, Option.map_none] at Y
  cases k : keep (bytes y.sid.val) y.plan { N.party p with working := none } with
  | ok n' =>
    simp only [k, sem_change', pure_inj] at Y
    cases Y
    cases a <;> simp only [Gives] at E
    obtain ⟨x₃, run', u, v, T''⟩ := forgets P T'
    rw [upd_upd, upd_upd] at T''
    exact ⟨_, x', x', x₃, run, rfl, run', u.trans pr, v.trans sm.2.2.2, rfl, T''⟩
  | error err =>
    simp only [k, pure_inj] at Y
    cases Y
    cases a <;> simp only [Gives] at E
    subst E
    obtain ⟨x₂, run₂, sm₂, pr₂, e, N', s₁, Y, -, T₂, -⟩ := WP.spec_imp_exists ((P p ⟨0, false⟩ x' _ st T').drop y.plan)
    rw [yields_iff, sem_change', pure_inj] at Y
    cases Y
    obtain ⟨x₃, run', u, v, T''⟩ := forgets P T₂
    rw [upd_upd, upd_upd] at T''
    exact ⟨_, x', x₂, x₃, run, run₂, run', u.trans (pr₂.trans pr), v.trans (sm₂.2.2.2.trans sm.2.2.2), rfl, T''⟩
end Calls

variable {Y : Scene} {z : Z} {run : ℕ} {r : ERun} {rq : Request} {sid : Sid} {st : MState} {s : Code.State} {N : Notes}
  {plan : nunatak.engine.Plan}
theorem Ground.set {M link st'} (G : Ground Y z M link st) (hr : z.runs[run]? = some r) (F : Full r) (F' : Full { r with st := st' })
    (part : st'.part = r.st.part) (a : r.st.mine <+: st'.mine) (b : r.st.theirs <+: st'.theirs) :
    Ground Y (z.setRun run { r with st := st' }) M link st := by
  have m := List.mem_of_getElem? hr
  refine ⟨G.listed, G.settled, G.index, G.seeds, fun c hc u hu v hv w y => ?_, G.kept, fun c hc => ?_⟩ <;>
    rcases List.mem_or_eq_of_mem_set hc with x | rfl
  exacts [G.agrees c x u hu v hv w y, (G.agrees r m u hu v hv w (part ▸ y)).grow (d := r.done) F F' part a b, G.old c x, G.old r m]
/-- The notes once the batch has joined. -/
def Scene.joinedNotes (Y : Scene) (N : Notes) (plan : nunatak.engine.Plan) (rq : Request) (sid : Sid) : Notes :=
  if b64Bytes sid ∈ N.names.batches then N else
    growNotes N rq.plan.roles (b64Bytes sid) plan (b32Bytes (Y.seed rq.plan.roles 2 sid).onlineMac)
/-- **The delivery**, before the party keeps the batch. -/
theorem delivers (F : Y.Fair) (h : Ripe Y z run r rq sid) (full : ∀ a ∈ z.runs, Full a)
    (I : Inv Y.C.O Y.c Y.K (Ground Y z s.names s.link) s N st) (ip : IsPlan plan rq.plan)
    (valid : nunatak.engine.Plan.valid plan = ok true) (few : s.names.batches.length < 2 ^ 20) :
    let d := Y.delivery z st run (marked r) rq sid
    let g := counted Y.C.O Y.K s rq.plan.roles plan (b64Bytes sid)
    Inv Y.C.O Y.c Y.K (Ground Y d.1 g.names g.link) g (Y.joinedNotes N plan rq sid) d.2 ∧ Runs Y d.1 ∧
      d.1.runs = z.runs.set run (marked r) ∧ d.1.names = z.names ∧ d.1.dropped = z.dropped ∧
      d.1.kept = (Y.kept z run r rq sid).kept ∧ sid ∈ d.1.settled ∧ g.names.batches.length ≤ s.names.batches.length + 1 := by
  obtain ⟨p, hp⟩ := exists_honest Y.c
  have H := I.holds p hp
  have G : Ground Y z s.names s.link st := H.ground
  have pok : rq.plan.Ok := request_plan h.named.1 ▸ (h.runs.honest r h.mem).2.2
  unfold Scene.delivery Scene.joinedNotes counted
  dsimp only
  rw [H.names.1]
  by_cases o : sid ∈ z.settled
  · rw [if_neg fun x => h.ready.1 x o, if_pos (G.mem.2 o), if_pos (G.mem.2 o)]
    exact ⟨reground I (G.marks h rfl rfl o rfl rfl rfl rfl rfl), h.marks rfl rfl rfl rfl fun s => ⟨.inl, fun x => x.elim id (· ▸ o)⟩,
      rfl, rfl, rfl, rfl, o, Nat.le_succ _⟩
  have new : b64Bytes sid ∉ s.names.batches := fun x => o (G.mem.1 x)
  rw [if_pos (h.ready.2 o), if_neg new, if_neg new]
  have R' : Runs Y { Y.kept z run r rq sid with settled := z.settled ++ [sid] } := h.marks rfl rfl rfl rfl fun s => by simp
  obtain ⟨B, ns, rs, e, D⟩ := records_made (st := st) (w := Y.kept z run r rq sid) R' rfl rfl (fun a ha => by
    rcases List.mem_or_eq_of_mem_set ha with x | rfl
    exacts [full a x, full r h.mem]) h.name (mem_set_self _ h.at') h.named.2 rfl
  rw [e]
  have run' := G.runnable h.mem h.named.1 ip o valid few
  have fits := G.fits h.mem h.named.1 ip pok o D rfl
  have G₁ := G.joins (z₁ := z.join rq sid ((List.range rq.plan.fresh).map (st.nonces.length + ·))) h R' rfl D ip run' fits
    rfl rfl rfl rfl rfl
  have ex := Scene.expands F rq.plan.roles
  rw [joinNames_eq, show List.ofFn (Y.C.O.link (Y.K.pair (rq.plan.roles (lacking 2))) (b64Bytes sid)) = _ from (ex 2 sid).link]
  refine ⟨inv_grow I G.listed run' fits (b32Bytes_length _) ?_ ⟨?_, ?_⟩ fun j k f => ?_,
    h.marks rfl rfl rfl rfl fun s => by simp [RState.join, RState.keep, RState.setRun], rfl, rfl, rfl, rfl,
    List.mem_append_right _ (List.mem_singleton_self _), by simp [grown]⟩
  · exact G₁.marks h rfl rfl (List.mem_append_right _ (List.mem_singleton_self _)) rfl rfl rfl rfl rfl
  · refine List.rel_append H.near.nonces (List.forall₂_iff_get.2 ⟨by simp [D.lengths.1, ip.fresh], fun j a b => ?_⟩)
    obtain ⟨u, -, v, -⟩ := D.nonces j _ (List.getElem?_eq_getElem b)
    have : j < 64 := (D.lengths.1 ▸ b).trans_le pok.1
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact ⟨u, funext fun J => (v J).trans ((ex J sid).nonce j this).symm⟩
  · refine List.rel_append H.near.attempts (List.forall₂_iff_get.2 ⟨by simp [D.lengths.2, (plan_lengths ip).2], fun t a b => ?_⟩)
    obtain ⟨-, -, -, v, -⟩ := D.attempts t _ (List.getElem?_eq_getElem b)
    have lt : t < plan.attempts.val.length := by simpa using a
    have : t < 64 := (D.lengths.2 ▸ b).trans_le pok.2.2.1
    obtain ⟨-, u, -⟩ := (List.forall₂_iff_get.1 fits.attempts).2 t b lt
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at u ⊢
    exact ⟨u, funext fun J => (v J).trans ((ex J sid).attempt t this).symm⟩
  · obtain ⟨a, b⟩ := find_iff.1 f
    exact find_iff.2 ⟨(List.getElem?_append_left (some_lt a)).trans a, (List.getElem?_append_left (some_lt b)).trans b⟩
theorem joined_eq (B : Books) (p : Party) : Books.joined Y (Books.cleared B p) p plan rq sid = { B with
    stage := update B.stage p none
    notes := Notes.upd { Y.joinedNotes B.notes plan rq sid with kept := (b64Bytes sid, p) :: B.notes.kept } p
      ({ · with working := none }) } := by
  unfold Books.joined Scene.joinedNotes
  dsimp only [Books.cleared, Books.noted]
  by_cases o : b64Bytes sid ∈ B.notes.names.batches
  · simp only [o, ↓reduceIte]; rfl
  · simp only [o, ↓reduceIte, joinNames_eq]; rfl
theorem plan_unique {r r' : nunatak.engine.Plan} {p} (h : IsPlan r p) (h' : IsPlan r' p) : r = r' := by
  have v {a b : Usize} (e : a.val = b.val) : a = b := UScalar.eq_of_val_eq e
  have i : Function.Injective fun o : nunatak.engine.OldNonce => (bytes o.sid.val, o.number.val) := fun ⟨a, b⟩ ⟨c, d⟩ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [show a = c from Std.Array.ext _ _ (bytes_injective e₁), show b = d from UScalar.eq_of_val_eq e₂]
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := r
  obtain ⟨⟨a', b', c'⟩, d', e', f'⟩ := r'
  rw [show a = a' from v (h.roles.1.trans h'.roles.1.symm), show b = b' from v (h.roles.2.1.trans h'.roles.2.1.symm),
    show c = c' from v (h.roles.2.2.trans h'.roles.2.2.symm), show d = d' from v (h.fresh.trans h'.fresh.symm),
    show e = e' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 i (h.old.trans h'.old.symm)),
    show f = f' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => v) (h.attempts.trans h'.attempts.symm))]
theorem joinedNotes_same : let N' := Y.joinedNotes N plan rq sid
    N'.party = N.party ∧ N'.approvals = N.approvals ∧ N'.kept = N.kept := by
  unfold Scene.joinedNotes; split <;> exact ⟨rfl, rfl, rfl⟩
theorem counted_after {O K ρ s' κ p x x'} : { counted O K (Code.after s p [] [] x x' (s.approvals p) s.signs) ρ plan s' with kept := κ } =
    let g := counted O K s ρ plan s'
    Code.after { g with kept := κ } p [] [] x x' (g.approvals p) g.signs := by
  unfold counted
  by_cases o : s' ∈ s.names.batches
  · simp only [Code.after, o, ↓reduceIte]
  · simp only [Code.after, o, ↓reduceIte]
theorem counted_same {O K ρ s'} : let g := counted O K s ρ plan s'
    g.party = s.party ∧ g.kept = s.kept ∧ g.approvals = s.approvals := by
  unfold counted; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
theorem keep_nonces {s' : Bytes} {n n' : Note} (k : keep s' plan n = .ok n') : ∀ m ∈ n'.nonces, m ∈ n.nonces ∨
    ∃ j < plan.fresh.val, m = ⟨(s', j), plan.roles, false, false⟩ := by
  unfold keep at k
  cases o : List.mapM (findNonce n plan.roles) (plan.old.val.map oldName) with
  | error => rw [o] at k; cases k
  | ok old =>
    rw [o] at k; cases k
    refine fun m hm => (List.mem_append.1 hm).imp id fun y => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 y; exact ⟨j, List.mem_range.1 hj, rfl⟩
theorem dropPlan_live (n : Note) : ∀ m ∈ (dropPlan plan n).nonces, m.spent = false → m ∈ n.nonces := by
  intro m hm sp
  obtain ⟨m₀, a, rfl⟩ := List.mem_map.1 hm
  split at sp
  · cases sp
  · rwa [if_neg ‹_›]
theorem finish (P : Parts) (W : Words64) (F : Y.Fair) : Finish Y := by
  intro n s B u p x plan e run rq sid r e' Q st' u' hn J hp hx prep stage hr A tags pl part ends a b one R₀ see
  have Pl : Placed Y p x B u.1.1 := by have := J.placed p hp; rwa [hx] at this
  have S := Pl.stage
  rw [prep, stage] at S
  obtain ⟨-, ip, -, r₁, hr₁, party, q, nm, undone, -⟩ := S
  obtain rfl : r₁ = r := Option.some.inj (hr₁.symm.trans hr)
  have m := List.mem_of_getElem? hr
  have lt := some_lt hr
  have R := J.runs.1
  have F₀ : Full { r₁ with st := st' } := full_of (r := { r₁ with st := st' }) A (request_plan q)
  have h : Ripe Y (u.1.1.setRun run { r₁ with st := st' }) run { r₁ with st := st' } rq sid :=
    ⟨R₀, by simp [RState.setRun, lt], ⟨q, nm⟩, ends, by simp [A.run.1]⟩
  have pok : rq.plan.Ok := A.fixed.plan.2
  have G := (J.signing.holds p hp).ground
  obtain ⟨v, valid, hv⟩ := letI := Y.C.sign; WP.spec_imp_exists (P.dealt.2.1.valid plan)
  obtain rfl : v = true := hv.2 ⟨_, ip, pok⟩
  obtain ⟨I₁, R₁, runs, names, dropped, kept, settled, few⟩ := delivers F h (fun c hc => by
      rcases List.mem_or_eq_of_mem_set hc with x | rfl
      exacts [J.full c x, F₀])
    (reground J.signing (G.set hr (J.full _ m) F₀ (A.run.1.trans part.symm) a b)) ip valid (by have := J.count.1; omega)
  have same : Y.delivery (u.1.1.setRun run { r₁ with st := st' }) u.1.2.proto run (marked { r₁ with st := st' }) rq sid =
      Y.delivery u.1.1 u.1.2.proto run { r₁ with st := st', done := true } rq sid := by
    unfold Scene.delivery
    rw [show (u.1.1.setRun run { r₁ with st := st' }).setRun run (marked { r₁ with st := st' }) =
      u.1.1.setRun run { r₁ with st := st', done := true } by simp only [RState.setRun, List.set_set]]
  rw [same] at I₁ R₁ runs names dropped kept settled
  obtain ⟨al, proto⟩ := see
  generalize Y.delivery u.1.1 u.1.2.proto run { r₁ with st := st', done := true } rq sid = d at *
  simp only [RState.setRun, List.set_set] at runs names dropped
  replace runs : d.1.runs = u.1.1.runs.set run { r₁ with st := st', done := true } := runs
  replace kept : d.1.kept = u.1.1.kept ++ (List.range r₁.plan.fresh).map fun k =>
    (r₁.party, sid, k, r₁.plan.roles, (Y.inputs r₁ rq sid).gFresh st' (toCap k)) := kept
  obtain ⟨gp, gk, ga⟩ := counted_same (s := s) (plan := plan) (O := Y.C.O) (K := Y.K) (ρ := rq.plan.roles) (s' := b64Bytes sid)
  obtain ⟨np, na, nk⟩ := joinedNotes_same (Y := Y) (N := B.notes) (plan := plan) (rq := rq) (sid := sid)
  simp only [counted_after, finished, joined_eq, upd_party]
  generalize counted Y.C.O Y.K s rq.plan.roles plan (b64Bytes sid) = g at *
  generalize Y.joinedNotes B.notes plan rq sid = N₁ at *
  have H₁ := I₁.holds p hp
  have G₁ : Ground Y d.1 g.names g.link d.2 := H₁.ground
  have hx₁ : g.party p = some x := gp ▸ hx
  have sk : B.notes.kept = s.kept := (J.signing.holds p hp).kept
  have m' : ({ r₁ with st := st', done := true } : ERun) ∈ d.1.runs := runs ▸ mem_set_self _ hr
  have named : (rq, sid) ∈ d.1.names := names ▸ R.name m nm q
  have undid : ¬ Done u.1.1 p sid := fun ⟨c, hc, x, y, w⟩ => by
    rw [R.unique_party hc m y nm (x.trans party.symm), undone] at w; cases w
  have unkept : (b64Bytes sid, p) ∉ g.kept := by rw [gk, ← sk]; exact fun x => undid ((Pl.runs r₁ m party sid nm).2.1 x)
  obtain ⟨Sd, ρ⟩ := G₁.batch_of R₁.names.2 named settled
  have me : rq.plan.roles (roleOf r₁.me) = p := by rw [request_plan q, ← (R.honest _ m).1, party]
  obtain ⟨o, eo, ho⟩ := letI := Y.C.batch Y.tr Y.T rq.plan []; WP.spec_imp_exists (P.signs W _ _ Q st' e'
    (Y.C.serves Y.tr Y.T [] (Y.inputs r₁ rq sid) _ _ pok rfl rfl).1 A).prepared
  rw [if_pos ends] at ho
  obtain ⟨y, rfl, y₁, y₂, y₃, y₄, y₅, y₆, y₇⟩ := ho
  have nm' : bytes y.sid.val = b64Bytes sid := y₁ ▸ A.fixed.sid
  obtain rfl : plan = y.plan := (y₂.trans pl).symm
  obtain ⟨B₀, ns, rs, Pr⟩ := prepared_of (r := { r₁ with st := st', done := true }) F H₁ hx₁ G₁.listed Sd
    (G₁.agrees _ m' rq q sid nm settled (by simp [A.run.1])) (G₁.mem.2 settled) ρ me unkept pok A.run.1 nm' ip
    (fun _ x => plan_unique x ip) (y₃ ▸ tags) ⟨y₄, y₅⟩ y₆ y₇
  letI := Y.C.sign
  have C : Called Y.C.O Y.K := fun p => (P.parties W _ _ p Y.C.signs).2
  have T := (H₁.tracks hx₁).2
  obtain ⟨a, x₁, x₂, x₃, k₁, k₂, k₃, k₄, k₅, k₆⟩ := keeps C T Pr
  rw [nm'] at k₆
  refine ⟨y, a, x₁, x₂, x₃, eo, k₁, k₂, k₃, ?_⟩
  have more : ∀ y ∈ g.kept, y ∈ (b64Bytes sid, p) :: s.kept := fun _ x => List.mem_cons_of_mem _ (gk ▸ x)
  have h₁ := H₁.kept_more more
  have fr : Frame p u.1.1 u'.1.1 := ((Frame.setRun (r' := { r₁ with st := st', done := true }) hr party party).trans
    ⟨fun _ _ x _ => runs ▸ x, fun _ x _ => show _ ∈ u.1.1.runs.set _ _ from runs ▸ x, fun _ x => kept ▸ List.mem_append_left _ x, fun _ x _ => dropped ▸ x⟩).trans
    (.alike al)
  have up {t} (x : Done u.1.1 p t) : Done d.1 p t := by
    obtain ⟨c, hc, w⟩ := x
    rcases mem_set_or { r₁ with st := st', done := true } hr hc with y | rfl
    exacts [⟨c, runs ▸ y, w⟩, by rw [undone] at w; cases w.2.2]
  have down {t} (x : Done d.1 p t) : Done u.1.1 p t ∨ t = sid := by
    obtain ⟨c, hc, w⟩ := x
    rcases List.mem_or_eq_of_mem_set (runs ▸ hc) with y | rfl
    exacts [.inl ⟨c, y, w⟩, .inr (Option.some.inj (w.2.1.symm.trans nm))]
  have now : Done d.1 p sid := ⟨_, m', party, nm, rfl⟩
  have seen : sid ∈ B.seen p := by
    refine (Pl.runs r₁ m party sid nm).1 fun o => ?_
    have := (A.linked.flags.2.2.2 ends.1).1
    have := List.length_filterMap_le (·.level) st'.mine
    simp only [Nunatak.Engine.Inputs.levelsOut, o, List.length_nil] at *
    omega
  have close (f : Note → Note) (T₃ : Tracks Y.C.O Y.K p x₃ (N₁.upd p fun n => (f n).forget) d.2)
      (ses : (f (N₁.party p)).session = (N₁.party p).session)
      (ids : ∀ t < (N₁.party p).attempts.length, (f (N₁.party p)).id t = (N₁.party p).id t)
      (bs : ∀ c ∈ (f (N₁.party p)).batches, c ∈ (N₁.party p).batches ∨ c.1 = b64Bytes sid)
      (ns : ∀ c ∈ (f (N₁.party p)).nonces, (∃ c' ∈ (N₁.party p).nonces, c'.id = c.id) ∧ (c.spent = false → c ∈ (N₁.party p).nonces) ∨
        ∃ j < y.plan.fresh.val, c = ⟨(b64Bytes sid, j), y.plan.roles, false, false⟩) (reach : Reached Y.calling x₃) :
      Joint Y (n + 1) (Code.after { g with kept := (b64Bytes sid, p) :: s.kept } p [] [] x x₃ (g.approvals p) g.signs)
        { B with
          stage := update B.stage p none
          notes := Notes.upd { N₁ with kept := (b64Bytes sid, p) :: s.kept } p fun n => (f n).forget } u' := by
    have I₂ := inv_quiet (I₁.kept_more more) hp hx₁ (h₁.after hx₁ (N' := Notes.upd { N₁ with kept := (b64Bytes sid, p) :: s.kept } p
      fun n => (f n).forget) (Tracks.notes T₃ rfl rfl rfl) rfl rfl rfl H₁.approvals (by
        rw [upd_party]
        refine ⟨fun c hc => (bs c ((forget_sub _).1 c hc)).elim (h₁.known.1 c) fun w => w ▸ List.mem_cons_self, fun c hc => ?_⟩
        rcases ns c ((forget_sub _).2.1 c hc) with ⟨⟨c', hc', w⟩, -⟩ | ⟨j, -, rfl⟩
        exacts [w ▸ h₁.known.2 c' hc', List.mem_cons_self])) (quiet_forget ses ids)
    refine ⟨proto ▸ reground I₂ (al.ground G₁), ⟨al.ran R₁, by rw [al.runs, runs, List.length_set]; exact J.runs.2⟩, fun t ht => ?_,
      fun c hc => ?_, ⟨few.trans (Nat.succ_le_succ J.count.1), fun t => (J.count.2 t).trans (Nat.le_succ _)⟩, fun t c hc => ?_⟩
    · by_cases e : t = p
      · subst e
        simp only [Code.after, update_self]
        refine al.placed ⟨by rw [k₄]; simp [AtStage], k₅ ▸ Pl.seen, fun c hc w v hv => ?_, fun c hc w => ?_, fun c hc sp => ?_⟩
        · have iff : (b64Bytes v, t) ∈ (b64Bytes sid, t) :: s.kept ↔ Done d.1 t v := by
            rw [List.mem_cons, ← sk]
            refine ⟨fun x => x.elim (fun x => Y.h.1 (congrArg Prod.fst x) ▸ now) fun x => ?_, fun x => (down x).elim (fun x => ?_)
              fun x => .inl (x ▸ rfl)⟩
            · obtain ⟨v', -, e, w⟩ := Pl.kept _ x rfl
              exact Y.h.1 e ▸ up w
            · obtain ⟨c', hc', w₁, w₂, w₃⟩ := x
              exact .inr ((Pl.runs c' hc' w₁ v w₂).2.2 ⟨c', hc', w₁, w₂, w₃⟩)
          refine ⟨?_, iff⟩
          rcases List.mem_or_eq_of_mem_set (runs ▸ hc) with x | rfl
          exacts [(Pl.runs c x w v hv).1, fun _ => Option.some.inj (hv.symm.trans nm) ▸ seen]
        · rcases List.mem_cons.1 hc with rfl | x
          · exact ⟨sid, seen, rfl, now⟩
          · obtain ⟨v, w₁, w₂, w₃⟩ := Pl.kept c (sk ▸ x) w; exact ⟨v, w₁, w₂, up w₃⟩
        · rw [upd_party] at hc
          rcases ns c ((forget_sub _).2.1 c hc) with ⟨-, x⟩ | ⟨j, hj, rfl⟩
          · obtain ⟨v, ρ, γ, w₁, w₂, w₃, w₄⟩ := Pl.takes c (np ▸ x sp) sp
            exact ⟨v, ρ, γ, w₁, w₂, kept ▸ List.mem_append_left _ w₃, dropped ▸ w₄⟩
          · refine ⟨sid, r₁.plan.roles, (Y.inputs r₁ rq sid).gFresh st' (toCap j), rfl, request_plan q ▸ ip.roles, kept ▸ List.mem_append_right _
              (List.mem_map.2 ⟨j, List.mem_range.2 (request_plan q ▸ ip.fresh ▸ hj), by rw [← party]⟩), fun x => ?_⟩
            exact undid (R.delivered.2.2 _ (dropped ▸ x))
      · have := J.placed t ht
        have w : (Code.after { g with kept := (b64Bytes sid, p) :: s.kept } p [] [] x x₃ (g.approvals p) g.signs).party t = s.party t := by
          simp [Code.after, e, gp]
        rw [w]
        split at this
        · exact this.frame e fr (update_of_ne e ..) rfl (fun c hc => by
            rw [sk]; exact ⟨fun x => (List.mem_cons.1 x).resolve_left fun x => e (hc ▸ congrArg Prod.snd x), List.mem_cons_of_mem _⟩)
            ((update_of_ne e _ N₁.party).trans (congrFun np t))
        · exact (update_of_ne e ..).trans this
    · rcases List.mem_or_eq_of_mem_set (runs ▸ al.runs ▸ hc) with x | rfl
      exacts [J.full c x, F₀]
    · by_cases e : t = p
      · subst e; obtain rfl : x₃ = c := by simpa [Code.after] using hc
        exact reach
      · exact J.reached t c (by simpa [Code.after, e, gp] using hc)
  rw [sk]
  cases k : keep (b64Bytes sid) y.plan { N₁.party p with working := none } with
  | ok n' =>
    rw [k] at k₆
    obtain ⟨a', b', -, more', f⟩ := keep_facts k
    refine ⟨k₆.1, fun reach => ?_⟩
    have := close (fun _ => n') k₆.2 a' (fun t ht => ?_) (fun c hc => ?_)
      (fun c hc => (keep_nonces k c hc).imp (fun x => ⟨⟨c, x, rfl⟩, fun _ => x⟩) id) reach
    · simpa only [Books.noted, Notes.upd, update_idem, update_self] using this
    · obtain ⟨m, r, k, j, Pl⟩ := T.2.placed ht
      have z := Pl.roles.1
      simp only [Note.roles, Option.map_eq_some_iff] at z
      obtain ⟨u, hu, -⟩ := z
      have w : n'.attempts[t]! = (N₁.party p).attempts[t]! := by
        simp only [f, List.getElem!_eq_getElem?_getD, List.getElem?_append_left ht]
      simp only [Note.id, w, b', List.getElem?_append_left (some_lt hu)]
    · rw [b'] at hc
      exact (List.mem_append.1 hc).imp id fun w => by rw [List.mem_singleton.1 w]
  | error err =>
    rw [k] at k₆
    refine ⟨k₆.1, fun reach => ?_⟩
    have := close (fun n => dropPlan y.plan { n with working := none }) k₆.2 rfl (fun _ _ => rfl) (fun _ => .inl)
      (fun c hc => .inl ⟨dropPlan_ids _ _ c hc, dropPlan_live _ c hc⟩) reach
    simpa only [Books.noted, Notes.upd, update_idem, update_self, Function.comp_apply] using this

end Refine.Nunatak.Whole
