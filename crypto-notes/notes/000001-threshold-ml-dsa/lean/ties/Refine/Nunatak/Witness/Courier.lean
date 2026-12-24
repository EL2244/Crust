import Refine.Nunatak.Witness.Calls
import Refine.Nunatak.Witness.Run
import Refine.Nunatak.Proof.Game.Top
import Refine.Nunatak.Proof.Party.All
import Refine.Nunatak.Proof.Party.Plan
/-!
# Honest parties of the crate sign

A courier runs a batch of one nonce and one attempt in the game on the code, has both signers keep it, and carries each message
to the other signer. With no corrupt party, each call of the opening returns Ok, each signer has a session in work that the
relation Tracks holds of, and the same run against the model's parties notes no forgery. If the true values of the attempt pass both tests, three more calls end in a
signature, which the crate mldsa's verifier accepts. The claim holds for every draw of the batch, and Protocol.CanComplete says
that some draw passes both tests. That the challenge has its 49 coefficients is a premise on SHAKE256. The control: under a constant MAC, E₂ takes E₁'s first message under
another message to sign, and a forgery is noted.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function
open nunatak (Abort)

/-- One fresh nonce and one attempt on it. -/
def plan₁ : nunatak.engine.Plan := ⟨rr, 1#usize, .new _, .from [0#usize] (by scalar_tac)⟩
/-- Bytes as a slice of the crate. -/
def slice (x : Bytes) : Slice U8 := ((value (vec x)).getD (.new _)).deref
/-- The bytes of a reply. -/
def sent {α : Type} (f : α → Bytes) : Said α → Bytes | some (.ok a) => f a | _ => []
/-- The batch, both keeps, E₂'s approval of ctx' and msg', E₁'s first message on ctx and msg, and E₂'s reply. -/
def opening (sid : Std.Array U8 64#usize) (v : Code.Named) (ctx msg ctx' msg' : Slice U8) :
    Prog Move Move.Reply (Said Unit × Said Unit × Said Bytes × Said Bytes) :=
  .ask (.batch (Equiv.refl _) (bytes sid.val) plan₁ v) fun _ => .ask (.keep sid 0) fun k₀ => .ask (.keep sid 1) fun k₁ =>
    .ask (.step (.approve 2 rr ctx' msg')) fun _ => .ask (.step (.sign 1 rr ctx msg 1#usize)) fun a =>
    .ask (.step (.cosign 2 0 (slice (sent id a)))) fun b => .ret (k₀, k₁, a, b)
/-- E₂'s reply b goes to E₁, its answer to E₂, and E₂'s to E₁. -/
def closing (b : Bytes) : Prog Move Move.Reply (Said (Bool × Bytes)) :=
  .ask (.step (.signing 1 (slice b))) fun x => .ask (.step (.cosign 2 0 (slice (sent (·.2) x)))) fun y =>
    .ask (.step (.signing 1 (slice (sent id y)))) .ret

/-- **Honest parties sign.** -/
def Signs : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (q : Party) (K : Keys) sid v (ctx msg : Slice U8), Fair K → Alive K →
  Shared K → ctx.val.length ≤ 255 → msg.val.length < 2 ^ 29 →
  Leaves (fun r : _ × Code.State => ∃ a b, r.1 = (some (.ok ()), some (.ok ()), some (.ok a), some (.ok b)) ∧
      (∃ N st, ∀ p ≠ 0, ∃ x ∈ r.2.party p, x.signing ≠ none ∧ Tracks (r.2.oracles mac K) K p x N st) ∧
      ∃ t ∈ r.2.records.find 0, ∀ σ, Passing K t.1 t.2 (formatted (bytes ctx.val) (bytes msg.val)) σ →
        Leaves (·.1 = some (.ok (true, sigBytes σ))) ((closing b).serve (host C mac ⟨q, false⟩ K) r.2) ∧
        ∀ pk sig : Slice U8, bytes pk.val = (PK.of K.a K.t).encode → bytes sig.val = sigBytes σ →
          mldsa.verify.verify .MlDsa65 pk ctx msg sig = ok true)
    ((opening sid v ctx msg ctx msg).serve (host C mac ⟨q, false⟩ K) (start mac K C)) ∧
  Leaves (·.1.2.forged = false) (((opening sid v ctx msg ctx msg).serve (relay mac ⟨q, false⟩ K.a.1) noNotes).serve
    (model ⟨q, false⟩ K) ⟨[], [], [], []⟩)
/-- After the batch, the value that the preparation hands each signer meets the premise of keep. -/
def Handed : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (q : Party) (K : Keys) (sid : Std.Array U8 64#usize) v, Fair K →
  Alive K → Leaves (fun r : _ × Code.State => ∀ i, ∃ x ∈ r.2.party (roleOf i), ∃ N st y B ns rs,
      prepared r.2.records r.2.names sid plan₁ i = ok y ∧ IsPrepared (r.2.oracles mac K) K (roleOf i) x N st y i B ns rs)
    (host C mac ⟨q, false⟩ K (.batch (Equiv.refl _) (bytes sid.val) plan₁ v) (start mac K C))
/-- **Control.** Under a constant MAC, the run against the model's parties notes a forgery when the two signers hold different
messages. -/
def Forges : Prop := ∀ (q : Party) (K : Keys) sid v (ctx msg ctx' msg' : Slice U8), Alive K → ctx.val.length ≤ 255 →
  msg.val.length < 2 ^ 29 → ctx'.val.length ≤ 255 → msg'.val.length < 2 ^ 29 →
  formatted (bytes ctx.val) (bytes msg.val) ≠ formatted (bytes ctx'.val) (bytes msg'.val) →
  Leaves (·.1.2.forged = true) (((opening sid v ctx msg ctx' msg').serve (relay (fun _ _ _ _ => 0) ⟨q, false⟩ K.a.1) noNotes).serve
    (model ⟨q, false⟩ K) ⟨[], [], [], []⟩)

/-- The premises of Signs on the key hold together. -/
theorem keys_met : ∃ K : Keys, Fair K ∧ Alive K ∧ Shared K := by
  obtain ⟨rho, e⟩ := seed_ends
  refine ⟨⟨(rho, Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))), 0, 0, pairOf⟩,
    ⟨pairKeys, rfl⟩, e, by simp [size], by simp [size], ?_⟩
  ext i <;> simp [modq]
theorem valid_plan : nunatak.engine.Plan.valid plan₁ = ok true := by
  have key : nunatak.engine.Plan.valid plan₁ ⦃ r => r = true ⦄ := by
    have l0 (used : alloc.vec.Vec Bool) (hu : used.val.length = 1) :
        nunatak.engine.Plan.valid_loop1 ⟨0#usize, plan₁.attempts.len⟩ plan₁.attempts 1#usize used true ⦃ w all =>
          w.val = [true] ∧ all = true ⦄ := by
      unfold nunatak.engine.Plan.valid_loop1
      refine index_loop (fun y : Span × alloc.vec.Vec Bool × Bool =>
        nunatak.engine.Plan.valid_loop1.body plan₁.attempts 1#usize y.1 y.2.1 y.2.2)
        (fun i y => y.1.val.length = 1 ∧ y.2 = true ∧ (1 ≤ i → y.1.val = [true])) _ _ _ _ (by simp) ⟨hu, rfl, by simp⟩ ?_ ?_
      · rintro i it it' ⟨w, all⟩ hi en ⟨p1, p2, -⟩
        have hi : i.val = 0 := by simpa [plan₁] using hi
        simp only [nunatak.engine.Plan.valid_loop1.body, en, bind_tc_ok] at p1 p2 ⊢
        step as ⟨a, ha⟩
        have : a.val = 0 := by simp [ha, plan₁, hi]
        rw [if_pos (by scalar_tac)]
        step as ⟨a', ha'⟩
        have : a'.val = 0 := by simp [ha', plan₁, hi]
        step as ⟨_, back, _, hb⟩
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 p1
        exact ⟨_, rfl, by simp [hb, p1], p2, fun _ => by simp [hb, hx, this]⟩
      · rintro it it' ⟨w, all⟩ en h
        simp only [nunatak.engine.Plan.valid_loop1.body, en, bind_tc_ok]
        exact (WP.spec_ok _).2 ⟨_, rfl, h.2.2 (by simp [plan₁]), h.2.1⟩
    have l1 (used : alloc.vec.Vec Bool) (hu : used.val = [true]) :
        nunatak.engine.Plan.valid_loop2 ⟨0#usize, 1#usize⟩ used true ⦃ r => r = true ⦄ := by
      unfold nunatak.engine.Plan.valid_loop2
      refine WP.spec_mono (all_loop _ (fun j => used.val[j]! = true) _ _ true (by simp) ?_ ?_) fun r hr =>
        hr.2 ⟨rfl, fun j _ x => by obtain rfl : j = 0 := by simpa using x
                                   simp [hu]⟩
      · intro i it it' y _ hi en
        simp only [nunatak.engine.Plan.valid_loop2.body, en, bind_tc_ok]
        have : i.val < used.val.length := by simpa [hu] using hi
        step as ⟨b, hb⟩
        exact ⟨_, rfl, by rw [getElem!_pos used.val _ (by omega), ← hb]; simp⟩
      · intro it it' y en
        simp [nunatak.engine.Plan.valid_loop2.body, en]
    have lz : nunatak.engine.Plan.valid_loop0 ⟨0#usize, plan₁.old.len⟩ plan₁.old true ⦃ r => r = true ⦄ := by
      unfold nunatak.engine.Plan.valid_loop0
      refine WP.spec_mono (all_loop _ (fun _ => True) _ _ true (by simp) ?_ ?_) fun r hr => hr.2 ⟨rfl, fun _ _ _ => trivial⟩
      · intro i it it' y _ hi en
        simp [plan₁] at hi
      · intro it it' y en
        simp [nunatak.engine.Plan.valid_loop0.body, en]
    have most := most_val
    unfold nunatak.engine.Plan.valid
    have sum : plan₁.fresh + plan₁.old.len = ok 1#usize := by
      obtain ⟨n, e, hn⟩ := WP.spec_imp_exists (Usize.add_spec (x := plan₁.fresh) (y := plan₁.old.len) (by simp [plan₁]; scalar_tac))
      rw [e, show n = 1#usize from UScalar.eq_of_val_eq (by simpa [plan₁] using hn)]
    simp only [sum, bind_tc_ok]
    step with valid_spec as ⟨b, hb⟩
    rw [if_pos (hb.2 (by simp [Valid, plan₁, rr])), if_neg (by simp [plan₁]; scalar_tac)]
    rw [if_neg (by simp [plan₁])]
    step as ⟨e, he⟩
    rw [if_neg (by simp [he, plan₁]), if_neg (by simp [plan₁]; scalar_tac)]
    step with lz as ⟨z, hz⟩
    rw [if_pos hz]
    step as ⟨u, hu⟩
    step with l0 as ⟨w, all, hw, ha⟩
    exact ha ▸ l1 w hw
  obtain ⟨r, e, rfl⟩ := WP.spec_imp_exists key
  exact e
theorem slice_val {x : Bytes} (h : x.length < 2 ^ 30) : bytes (slice x).val = x ∧ (slice x).val.length = x.length := by
  obtain ⟨v, e, hv⟩ := WP.spec_imp_exists (vec_spec x (by scalar_tac))
  have : bytes (slice x).val = x := by simpa [slice, e, value_ok, alloc.vec.Vec.deref] using hv
  exact ⟨this, by simpa using congrArg List.length this⟩

theorem leaves_and {α : Type} {P Q : α → Prop} {p : world.Prog α} (h : Leaves P p) (h' : Leaves Q p) :
    Leaves (fun a => P a ∧ Q a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x => exact x.elim
theorem leaves_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : world.Prog α) := h
theorem leaves_of_eq {α : Type} {P : α → Prop} {p : world.Prog α} (h : ∃ a, p = pure a ∧ P a) : Leaves P p := by
  obtain ⟨a, rfl, h⟩ := h; exact h
theorem not_leaves {α : Type} {p : world.Prog α} : ¬ Leaves (fun _ => False) p := by
  induction p with
  | ret a => exact id
  | draw l k ih => exact fun h => ih _ (h l.support_nonempty.choose)
  | ask x => exact x.elim
/-- What holds at each end of the second run, if none is bad, holds at each end of the first. -/
theorem transfer {α β : Type} {R : α → β → Prop} {Bad P : β → Prop} {p q} (h : Sim R Bad p q)
    (l : Leaves (fun b => ¬ Bad b ∧ P b) q) : Leaves (fun a => ∃ b, R a b ∧ P b) p := by
  induction h with
  | ret r => exact ⟨_, r, l.2⟩
  | draw _ _ ih => exact fun x => ih x (l x)
  | bad b => exact (not_leaves (Code.leaves_mono (leaves_and b l) fun _ x => x.2.1 x.1)).elim

variable {mac : Mac} {q : Party} {K : Keys} {N : Notes} {st : MState}
/-- A run against the model's parties. -/
abbrev low {β : Type} (mac : Mac) (q : Party) (K : Keys) (A : Prog Move Move.Reply β) (N : Notes) (st : MState) :=
  (A.serve (relay mac ⟨q, false⟩ K.a.1) N).serve (model ⟨q, false⟩ K) st
theorem low_ask {β : Type} (m : Move) (k : m.Reply → Prog Move Move.Reply β) : low mac q K (.ask m k) N st =
    below mac ⟨q, false⟩ K m N st >>= fun r => low mac q K (k r.1.1) r.1.2 r.2 := Prog.serve_bind _ _ _ _
theorem low_step {β : Type} {m : Move} {k : m.Reply → Prog Move Move.Reply β} {a N' st'}
    (e : below mac ⟨q, false⟩ K m N st = pure ((a, N'), st')) : low mac q K (.ask m k) N st = low mac q K (k a) N' st' := by
  rw [low_ask, e]; rfl
theorem play_eq {α : Type} (h : Alive K) (p : Party) (prog : Run α) : (Code.play ⟨q, false⟩ K.a.1 p N prog).serve (model ⟨q, false⟩ K) st =
    (fun r => ((some r.1.1, r.1.2), r.2)) <$> sem (model ⟨q, false⟩ K) prog N st := by
  rw [Code.play, if_pos ⟨h, by simp⟩, serve_map]; rfl
theorem play_pure {α : Type} (h : Alive K) {p : Party} {prog : Run α} {e N' st'}
    (E : sem (model ⟨q, false⟩ K) prog N st = pure ((e, N'), st')) :
    (Code.play ⟨q, false⟩ K.a.1 p N prog).serve (model ⟨q, false⟩ K) st = pure ((some e, N'), st') := by rw [play_eq h, E]; rfl

/-- The notes and the records after the batch. -/
theorem low_batch (S : Bytes) (hS : S.length = 64) (v : Code.Named) :
    Leaves (fun r => ∃ key r₀ k₀, r.1.2 = { noNotes with
        names := ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩, link := update noNotes.link S key } ∧
      Holding r₀ k₀ r.2 r₀ k₀ ∧ Dealt K r₀ k₀ ∧ r₀.message = (fun _ => none) ∧ k₀.live = (fun _ => none) ∧ k₀.spent = fun _ => false)
      (below mac ⟨q, false⟩ K (.batch (Equiv.refl _) S plan₁ v) noNotes ⟨[], [], [], []⟩) := by
  have run : Runnable noNotes.names (Equiv.refl _) S plan₁ :=
    ⟨hS, by simp [noNotes], by simp [noNotes], valid_plan, ⟨rfl, rfl, rfl⟩, by simp [plan₁]⟩
  have e : prepare noNotes.names (Equiv.refl _) S plan₁ v = (do
      let tags ← askModel (.batch (Equiv.refl _) v.keys v.tags)
      let g ← askModel (.nonce 0 (v.X 0))
      let s ← askModel (.prepare 0 0 (v.P 0) (v.eta 0) (v.once 0) (v.dealt 0))
      pure ((tags, [g], [s]), ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩)) := by
    have f : plan₁.fresh.val = 1 ∧ plan₁.old.val = [] ∧ plan₁.attempts.val = [0#usize] := by simp [plan₁]
    unfold prepare
    rw [f.1, f.2.1, f.2.2]
    simp only [noNotes, List.range_one, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.length_nil,
      List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind, List.length_cons,
      zero_add]
    erw [List.idxOf_cons_self]
  simp only [below, relay, if_pos run, e]
  intro key kB X
  show Leaves _ (model _ K (.inr (.prepare 0 0 _ _ _ _)) ⟨[_], [_], [], []⟩ >>= _)
  simp only [model, Protocol.parties, List.getElem?_cons_zero, if_true]
  intro P eta kA
  refine ⟨_, _, _, rfl, ⟨rfl, ⟨.refl _, .refl _⟩, rfl⟩, ⟨rfl, rfl, fun i => ?_, fun i => ?_⟩, rfl, rfl, rfl⟩
  · exact if_neg (free _ _ _)
  · exact if_neg (free _ _ _)

/-- The notes once signer i has kept the batch S. -/
def keptBy (S : Bytes) (i : Signer) (N : Notes) : Notes :=
  Notes.upd { N with kept := (S, roleOf i) :: N.kept } (roleOf i) fun _ => note S false false false none 0
theorem keptBy_first (S N) : (keptBy S 0 N).party 1 = note S false false false none 0 := by
  simp [keptBy, Notes.upd, roleOf]
theorem keptBy_second (S N) : (keptBy S 1 N).party 2 = note S false false false none 0 ∧ (keptBy S 1 N).party 1 = N.party 1 := by
  simp [keptBy, Notes.upd, roleOf]
theorem low_keep (h : Alive K) (sid : Std.Array U8 64#usize) (i : Signer) (e : N.party (roleOf i) = ⟨[], [], [], none, 0, none⟩)
    (e' : N.names.plans[N.names.batch (bytes sid.val)]? = some (Equiv.refl _, plan₁)) (new : (bytes sid.val, roleOf i) ∉ N.kept) :
    below mac ⟨q, false⟩ K (.keep sid i) N st = pure ((some (.ok ()), keptBy (bytes sid.val) i N), st) := by
  have k : keep (bytes sid.val) plan₁ ⟨[], [], [], none, 0, none⟩ = .ok (note (bytes sid.val) false false false none 0) := by
    simp [keep, plan₁, note, List.range_succ]; rfl
  have f : (note (bytes sid.val) false false false none 0).forget = note (bytes sid.val) false false false none 0 := by
    simp [Note.forget, note]
  have r := keep_run (p := roleOf i) (plan := plan₁) (bytes sid.val) { N with kept := (bytes sid.val, roleOf i) :: N.kept }
  simp only [e, k, f] at r
  simp only [below, relay, e']
  rw [if_neg (by exact new)]
  exact play_pure h (congrArg (·.serve (model ⟨q, false⟩ K) st) r)
seal sem in
/-- The opening up to E₂'s call. -/
theorem low_opening (h : Alive K) (sid v) {ctx msg ctx' msg' : Slice U8} (hc : ctx.val.length ≤ 255) (hm : msg.val.length < 2 ^ 29)
    (hc' : ctx'.val.length ≤ 255) (hm' : msg'.val.length < 2 ^ 29) {P}
    (last : ∀ key r₀ k₀ N st r k, let S := bytes sid.val; let M := formatted (bytes ctx.val) (bytes msg.val)
      Dealt K r₀ k₀ → Noted S key N (note S false true true (some ⟨M, 1, rr, [.started 0 (log₁ mac S key M r₀)], false⟩) 1)
        (note S false false false none 0) [((formatted (bytes ctx'.val) (bytes msg'.val), rr), false)]
        [(S, "1", log₀ S M ++ body1 (r₀.eta 0, (r₀.tag 0).2.2))] → N.sealed.length = 1 → Holding r₀ k₀ st r k →
      r.message 0 = some M → r.sent1 = some (r₀.eta 0, (r₀.tag 0).2.2) → k.live 0 = some 0 → k.spent 0 = false →
      r.message 1 = none → k.spent 1 = false → k.live 1 = none →
      Leaves (fun y => P (((some (.ok ()), some (.ok ()), some (.ok (m₁ mac S key M r₀)), some y.1.1), y.1.2), y.2))
        (sem (model ⟨q, false⟩ K) (cosign mac ⟨q, false⟩ 2 0 true (formatted (bytes ctx'.val) (bytes msg'.val)) rr (m₁ mac S key M r₀)) N st)) :
    Leaves P (low mac q K (opening sid v ctx msg ctx' msg') noNotes ⟨[], [], [], []⟩) := by
  unfold opening
  rw [low_ask]
  refine Code.leaves_bind (low_batch _ (by simp) v) ?_
  rintro ⟨⟨_, N₀⟩, st⟩ ⟨key, r₀, k₀, e₀, H, D, a, b, d⟩
  dsimp only at e₀ H ⊢
  obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆, z₇, z₈⟩ : (∀ p, N₀.party p = ⟨[], [], [], none, 0, none⟩) ∧
      N₀.names.plans[N₀.names.batch (bytes sid.val)]? = some (Equiv.refl _, plan₁) ∧ N₀.kept = [] ∧ N₀.approvals 2 = [] ∧
      N₀.names.attempt (bytes sid.val, 0) = 0 ∧ N₀.link (bytes sid.val) = key ∧ N₀.forged = false ∧ N₀.sealed = [] := by
    rw [e₀]; exact ⟨fun _ => rfl, by simp [Names.batch], rfl, rfl, by simp [Names.attempt], by simp, rfl, rfl⟩
  clear e₀
  rw [low_step (low_keep h sid 0 (z₁ _) z₂ (by simp [z₃])), low_step (low_keep (N := keptBy (bytes sid.val) 0 N₀) h sid 1
    (by simp [keptBy, Notes.upd, roleOf, z₁]) z₂ (by simp [keptBy, Notes.upd, roleOf, z₃]))]
  have approved {N : Notes} {n₁ n₂} (n : Noted (bytes sid.val) key N n₁ n₂ [] []) (s : N.sealed = []) : ∃ N',
      below mac ⟨q, false⟩ K (.step (.approve 2 rr ctx' msg')) N st = pure ((some (.ok ()), N'), st) ∧
      Noted (bytes sid.val) key N' n₁ n₂ [((formatted (bytes ctx'.val) (bytes msg'.val), rr), false)] [] ∧ N'.sealed = [] := by
    refine ⟨{ N with approvals := update N.approvals 2 (N.approvals 2 ++ [((formatted (bytes ctx'.val) (bytes msg'.val), rr), false)]) },
      ?_, ⟨n.first, n.second, by simp [n.approvals], n.names, n.link, n.clean, n.sealed⟩, s⟩
    simp only [below, relay, relayStep, if_neg (not_le.2 hm')]
    exact play_pure h (by rw [if_neg (by simp [Valid, rr]; omega)]; exact sem_modify ..)
  obtain ⟨N₁, e₁, n₁⟩ := approved (N := keptBy (bytes sid.val) 1 (keptBy (bytes sid.val) 0 N₀))
    ⟨(keptBy_second ..).2.trans (keptBy_first ..), (keptBy_second ..).1, z₄, z₅, z₆, z₇, by simp⟩ z₈
  refine Eq.mpr (congrArg _ (low_step e₁)) ?_
  obtain ⟨N, st', r, k, E, n, H', f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈⟩ := call_sign (mac := mac) (q := q) (act := false) (K := K)
    (ctx := bytes ctx.val) (msg := bytes msg.val) (by simpa using hc) rfl
    n₁.1 H (congrFun a 0) (congrFun d 0) (congrFun b 0)
  rw [n₁.2] at f₈
  have e₂ : below mac ⟨q, false⟩ K (.step (.sign 1 rr ctx msg 1#usize)) N₁ st =
      pure ((some (.ok (m₁ mac (bytes sid.val) key (formatted (bytes ctx.val) (bytes msg.val)) r₀)), N), st') := by
    simp only [below, relay, relayStep, if_neg (not_le.2 hm)]; exact play_pure h E
  refine Eq.mpr (congrArg _ ((low_step e₂).trans (low_ask ..))) ?_
  have len : (m₁ mac (bytes sid.val) key (formatted (bytes ctx.val) (bytes msg.val)) r₀).length = 910 := by simp [m₁, frame, x₁]
  have last := last key r₀ k₀ N st' r k D n f₈ H' f₁ f₂ f₃ f₄ (f₅.trans (congrFun a 1)) (f₆.trans (congrFun d 1))
    (f₇.trans (congrFun b 1))
  revert last len
  generalize m₁ mac (bytes sid.val) key (formatted (bytes ctx.val) (bytes msg.val)) r₀ = m
  intro len last
  obtain ⟨s₁, s₂⟩ := slice_val (x := m) (by omega)
  have e₃ : below mac ⟨q, false⟩ K (.step (.cosign 2 0 (slice m))) N st' = (fun r => ((some r.1.1, r.1.2), r.2)) <$>
      sem (model ⟨q, false⟩ K) (cosign mac ⟨q, false⟩ 2 0 true (formatted (bytes ctx'.val) (bytes msg'.val)) rr m) N st' := by
    simp only [below, relay, relayStep, n.approvals, s₁, List.getElem?_cons_zero]
    rw [if_neg (by omega), play_eq h]
  refine Code.leaves_bind (P := fun y => P (((some (.ok ()), some (.ok ()), some (.ok m), y.1.1), y.1.2), y.2)) ?_
    fun _ x => leaves_pure x
  exact e₃ ▸ leaves_map last

seal sem in
theorem forges : Forges := by
  intro q K sid v ctx msg ctx' msg' h hc hm hc' hm' ne
  refine low_opening h sid v hc hm hc' hm' fun key r₀ k₀ N st r k D n one _ _ _ _ _ _ _ _ => ?_
  have map {X : world.Prog ((Except Abort Bytes × Notes) × MState)} (l : Leaves (fun y => y.1.2.forged = true) X) :
      Leaves (fun y : (Except Abort Bytes × Notes) × MState => y.1.2.forged = true)
        ((fun r => ((r.1.1, r.1.2.upd 2 Note.forget), r.2)) <$> X) := leaves_map l
  unfold cosign
  rw [sem_forgets, cosign_first (by simp) n]
  have k (items) : Code.Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) (rest (fun _ _ _ _ => 0) ⟨q, false⟩ items) := by
    refine (forged_plain.orEnd 2 (Code.Keeps.mapM _ fun i => Plain.cosignItem _ _ 2 forged_pays 0 i (forged_plain' _))).bind
      fun _ => (Code.Keeps.me 2).bind fun _ => ?_
    dsimp only
    split
    exacts [(forged_plain.endSession 2).bind fun _ => .pure _, .pure _]
  refine Code.leaves_mono (map ?_) fun _ x => x
  rw [sem_bind]
  refine Code.leaves_bind (P := fun y => y.1.2.forged = true) ?_ ?_
  swap
  · rintro ⟨⟨_ | _, N'⟩, s⟩ u
    exacts [u, caught_of_keeps ((forged_plain.change 2 (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => k _) _ u s]
  rw [Second.sem_check', if_neg (by simp [x₁]), if_neg (by rw [sealed_iff]; simp [x₁, Link.seal, Link.tag, Notes.linkAt])]
  refine congrArg Notes.forged (if_pos ⟨⟨rr, by simp, fun x => nomatch x⟩, fun y => ne ?_⟩)
  obtain ⟨e, he⟩ := List.length_eq_one_iff.1 one
  have := n.sealed _ (List.mem_singleton_self _)
  simp only [upd_sealed, he, List.mem_singleton] at y this
  rw [← this] at y
  simp only [upd_party, note_id, Prod.mk.injEq, true_and, log₀] at y
  exact (header_inj (by simp) (by simp) (by norm_num) (by norm_num) (by simp [formatted]; omega) (by simp [formatted]; omega)
    y).2.2.1.symm
theorem low_closing (h : Alive K) {S key M r₀ k₀ r k σ} (D : Dealt K r₀ k₀) (H : Shared K) (P : Passing K r₀ k₀ M σ)
    (n : Noted S key N (note S false true true (some ⟨M, 1, rr, [.started 0 (log₁ mac S key M r₀)], false⟩) 1)
      (note S false true true (some ⟨M, 0, rr, [.answered 0 (log₂ mac K S key M r₀ k₀)], false⟩) 0) [((M, rr), false)]
      [(S, "2", log₁ mac S key M r₀ ++ body2 (msg2 K r₀ k₀ M))]) (g : Holding r₀ k₀ st r k) (a₁ : r.message 0 = some M)
    (a₂ : k.live 0 = some 0) (a₃ : k.spent 0 = false) (a₄ : r.sent2 = some (msg2 K r₀ k₀ M)) (a₅ : r.message 1 = some M)
    (a₆ : r.challenge 1 = some (trueCh K r₀ k₀ M)) (a₇ : k.live 1 = some 0) (a₈ : k.spent 1 = false) :
    Leaves (fun y => ¬ y.1.2.forged = true ∧ y.1.1 = some (.ok (true, sigBytes σ)))
      (low mac q K (closing (frame 0 [item 3 0 (x₂ mac K S key M r₀ k₀)])) N st) := by
  obtain ⟨N₃, st₃, r₃, k₃, E₃, n₃, g₃, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₀⟩ := call_open (q := q) (act := false) D H P n g a₁ a₂ a₃ a₄
  obtain ⟨N₄, st₄, r₄, k₄, _, _, E₄, n₄, g₄, c₁, c₂, c₃, c₄, c₅, c₆⟩ :=
    call_test (q := q) (act := false) D H P n₃ g₃ (b₇.trans a₅) (b₈.trans a₆) (b₉.trans a₇) (b₀.trans a₈) b₆
  obtain ⟨N₅, st₅, E₅, u⟩ := call_finish (q := q) (act := false) D H P n₄ g₄ (c₁.trans b₁) (c₂.trans b₂) (c₃.trans b₃) (c₄.trans b₄) (c₅.trans b₅) c₆
  obtain ⟨s₁, s₂⟩ := slice_val (x := frame 0 [item 3 0 (x₂ mac K S key M r₀ k₀)]) (by simp [frame, item, x₂])
  obtain ⟨s₃, s₄⟩ := slice_val (x := frame 0 [item 1 0 (x₃ mac K S key M r₀ k₀)]) (by simp [frame, item, x₃])
  obtain ⟨s₅, s₆⟩ := slice_val (x := frame 0 [item 4 0 (x₄ mac K S key M r₀ k₀)]) (by simp [frame, item, x₄])
  unfold closing
  rw [low_step (a := some (.ok _)) (by
      simp only [below, relay, relayStep, s₁]; rw [if_neg (by rw [s₂]; simp [frame, item, x₂])]; exact play_pure h E₃),
    low_step (a := some (.ok _)) (by
      simp only [below, relay, relayStep, sent, s₃, n₃.approvals, List.getElem?_cons_zero]
      rw [if_neg (by rw [s₄]; simp [frame, item, x₃])]; exact play_pure h E₄),
    low_step (a := some (.ok _)) (by
      simp only [below, relay, relayStep, sent, id, s₅]; rw [if_neg (by rw [s₆]; simp [frame, item, x₄])]; exact play_pure h E₅)]
  exact ⟨by simp [u], rfl⟩
/-- The crate mldsa's verifier takes the signature of an attempt whose true values pass. -/
theorem verified_of (F : K.a.2 = Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn K.a.1))) (h : Alive K) {r k σ} {ctx msg pk sig : Slice U8} (hc : ctx.val.length ≤ 255) (D : Dealt K r k)
    (H : Shared K) (P : Passing K r k (formatted (bytes ctx.val) (bytes msg.val)) σ) (e : bytes pk.val = (PK.of K.a K.t).encode)
    (e' : bytes sig.val = sigBytes σ) : mldsa.verify.verify .MlDsa65 pk ctx msg sig = ok true := by
  obtain ⟨-, -, -, a, b, c, d⟩ := passing_facts _ D H P
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h
  have r' : (Fips204.pkDecode Fips204.ml65 (PK.of K.a K.t).encode).1 = .ofFn K.a.1 := by
    simp [Fips204.pkDecode, Fips204.part, PK.encode_form, PK.of]
  have asm := assemble_model (msg := formatted (bytes ctx.val) (bytes msg.val)) (σ := σ) (r' ▸ hT)
    (by rw [F, ← Mldsa.expandA_total hT]) (ch := trueCh K r k _) rfl (by rw [← d]; rfl)
    fun i => by rw [← d]; simp only [assemble, signature, decide_eq_true_eq]
  rw [if_pos ⟨a, congrFun b, c⟩] at asm
  have ver := Fips204.Main.assembleSound Fips204.ml65 (Mldsa.par_stock .MlDsa65) Fips204.real Mldsa.used _
    (muOf K.a K.t (formatted (bytes ctx.val) (bytes msg.val))) _ _ _ _ (PK.length_encode _)
    (by rw [w1Encode_cells, real_h _ (by decide)]; exact challenge_ct _ _) asm
  obtain ⟨y, ey, hy⟩ := WP.spec_imp_exists (Mldsa.verifies .MlDsa65 pk ctx msg sig default).1
  rw [ey, hy.2]
  change Fips204.verify Fips204.ml65 _ _ _ _ _ _ = _
  rw [Fips204.verify, if_neg (by simpa using hc), e, e', Fips204.verifyInternal, real_h _ (by norm_num), real_h _ (by norm_num),
    show Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes (bytes ctx.val).length 1 ++ bytes ctx.val ++ bytes msg.val =
      formatted (bytes ctx.val) (bytes msg.val) by simp [Fips204.integerToBytes, formatted]]
  exact congrArg (some <$> ·) ver
theorem verified (F : Fair K) (h : Alive K) {r k σ} {ctx msg pk sig : Slice U8} (hc : ctx.val.length ≤ 255) (D : Dealt K r k)
    (H : Shared K) (P : Passing K r k (formatted (bytes ctx.val) (bytes msg.val)) σ) (e : bytes pk.val = (PK.of K.a K.t).encode)
    (e' : bytes sig.val = sigBytes σ) : mldsa.verify.verify .MlDsa65 pk ctx msg sig = ok true := verified_of F.2 h hc D H P e e'
theorem handed : Handed := by
  intro W C mac q K sid v F h
  refine Code.leaves_mono (transfer ((matched_all parties W C mac _ F _).1 _ _ _ (inv_start parties W C mac _ F))
    (Code.leaves_mono (low_batch _ (by simp) v) fun y x => ⟨by obtain ⟨_, _, _, e, -⟩ := x; rw [e]; exact nofun, x⟩)) ?_
  rintro ⟨_, s⟩ ⟨⟨⟨_, N⟩, st⟩, ⟨-, I⟩, key, _, _, rfl, -⟩ i
  have H := I.holds (roleOf i) fun x => by cases x.1
  have P := H.party
  split at P
  · exact absurd h P.1
  rename_i x hx
  obtain ⟨y, B, ns, rs, a, -, -, b⟩ := prepared_ok (roles := Equiv.refl _) (sid := sid) (plan := plan₁) F.1 H hx
    (by rw [← H.names.1]; simp [Names.batch]) (by rw [← H.kept]; simp [noNotes])
  exact ⟨x, hx, _, _, y, B, ns, rs, a, b⟩
/-- The opening against the model's parties, and the closing of an attempt whose true values pass. -/
theorem low_signs (h : Alive K) (H : Shared K) (sid v) {ctx msg : Slice U8} (hc : ctx.val.length ≤ 255) (hm : msg.val.length < 2 ^ 29) :
    Leaves (fun y => ¬ y.1.2.forged = true ∧ ∃ a b, y.1.1 = (some (.ok ()), some (.ok ()), some (.ok a), some (.ok b)) ∧
      y.1.2.forged = false ∧ (∀ p ≠ 0, (y.1.2.party p).session ≠ none) ∧ ∃ r k, y.2.find 0 = some (r, k) ∧ Dealt K r k ∧ ∀ σ,
        Passing K r k (formatted (bytes ctx.val) (bytes msg.val)) σ →
        Leaves (fun y => ¬ y.1.2.forged = true ∧ y.1.1 = some (.ok (true, sigBytes σ))) (low mac q K (closing b) y.1.2 y.2))
      (low mac q K (opening sid v ctx msg ctx msg) noNotes ⟨[], [], [], []⟩) := by
  refine low_opening h sid v hc hm hc hm fun key r₀ k₀ N st r k D n _ g a₁ a₂ a₃ a₄ a₅ a₆ a₇ => leaves_of_eq ?_
  obtain ⟨N', st', r', k', E, n', g', b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := call_answer (mac := mac) (q := q) (act := false)
    (S := bytes sid.val) (M := formatted (bytes ctx.val) (bytes msg.val)) (by simp) D n g a₁ a₂ a₅ a₆ a₇
  refine ⟨_, E, by simp [n'.clean], _, _, rfl, n'.clean, fun p hp => ?_, r', k', g'.find,
    D.same g'.same.1 g'.same.2, fun σ P => ?_⟩
  · obtain rfl | rfl : p = 1 ∨ p = 2 := by revert p; decide
    exacts [by simp [n'.first], by simp [n'.second]]
  · obtain ⟨⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩, y₁, y₂, y₃⟩ := g'.same
    exact low_closing h D H (P.same ⟨x₁.symm, x₂.symm, x₃.symm, x₄.symm, x₅.symm, x₆.symm, x₇.symm⟩ ⟨y₁.symm, y₂.symm, y₃.symm⟩)
      n' g' b₁ (b₂.trans a₃) (b₃.trans a₄) b₄ b₅ b₆ b₇ b₈
theorem signs : Signs := by
  intro W C mac q K sid v ctx msg F h H hc hm
  refine ⟨Code.leaves_mono (transfer (sim_serve parties W C mac _ F _ (inv_start parties W C mac _ F)) (low_signs h H sid v hc hm)) ?_,
    Code.leaves_mono (low_signs h H sid v hc hm) fun _ x => by simpa using x.1⟩
  · rintro ⟨_, s⟩ ⟨⟨⟨_, N⟩, st⟩, ⟨rfl, I⟩, a, b, e, u, live, r, k, f, D, rest⟩
    have hon (p) : Honest ⟨q, false⟩ p := fun x => by cases x.1
    have L := (I.holds 0 (hon 0)).alike
    obtain ⟨f₁, f₂⟩ := find_iff.1 f
    obtain ⟨r₁, e₁, x⟩ := (forall₂_get? L.attempts).2 _ f₁
    obtain ⟨k₁, e₂, y⟩ := (forall₂_get? L.nonces).2 _ f₂
    refine ⟨a, b, e, ⟨N, st, fun p hp => ?_⟩, (r₁, k₁), find_iff.2 ⟨e₁, x.2.1 ▸ e₂⟩, fun σ P => ⟨?_,
      fun pk sig => verified F h hc D H (P.same x y)⟩⟩
    · have P := (I.holds p (hon p)).party
      split at P
      · exact absurd h P.1
      · rename_i x hx
        refine ⟨x, hx, fun o => live p hp (P.2.1.noSession o), P.2⟩
    · exact Code.leaves_mono (transfer (sim_serve parties W C mac _ F _ I) (rest σ (P.same x y))) fun _ ⟨_, u, w⟩ => u.1.trans w

end Refine.Nunatak.Witness
