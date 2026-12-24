import Refine.GyreHelpedBatch.Witness.PlayEnd
import Refine.GyreHelpedBatch.Proof.Play.Public
import Refine.GyreHelped.Witness.Answers
/-! # A signer of the crate answers all three rounds, and its public call answers and refuses -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {key : Keys c} {α β : Type}
open _root_.GyreHelped.Engine.Witness (Desk signCrew)
variable {ω : Table c.p lock} {r : Run c.p} {t : TaskNo c.p} {pk : Rho × Vec 6 Fq} {i : Fin c.N}
open _root_.GyreHelped.Engine.Witness (rank)
variable {out : Circuit.Out c.k (Fin c.k → Fq)} [Wide]

omit [Wide] in
theorem place_set {z : Holder c} {n u S st} (e : z.held[z.place n]? = some u) :
    let z' : Holder c := { z with held := z.held.set (z.place n) (n, S, st) }
    z'.held[z'.place n]? = some (n, S, st) := by
  intro z'
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have : z'.place n = z.place n := (List.findIdx_eq (by simpa [z'] using lt)).2 ⟨by simp [z'], fun j hj => by
    rw [List.getElem_set_ne hj.ne']; exact List.not_of_lt_findIdx hj⟩
  rw [this]; exact List.getElem?_set_self lt
omit [Wide] in
theorem does_then {g s Ψ} {p : Prop} {d : Decidable p} {u v : Moves c α} (n : p) (h : Does calm ω g u s Ψ) :
    Does calm ω g (@ite _ p d u v) s Ψ := by rwa [if_pos n]
variable (key ω r t i out) in
/-- The signer holds the first lane at the stage `g`. -/
def AtStage (g : GyreHelped.Stage) (st : State c) : Prop :=
  ∃ z S, Late key ω r t i out z st ∧ st.book.labels = [spoke out r t] ∧ z.held[z.place name0]? = some (name0, S, g)
omit [Wide] in
theorem att {st : State c} (lb : st.book.labels = [spoke out r t]) :
    st.book.attempt name0 = some ((spoke out r t).2, 0, ⟨0, c.valid.2.1.1⟩) := by
  simp only [Book.attempt, lb, name0, number_dig (big (Nat.zero_le _)).2, List.getElem?_cons_zero, Option.bind_some]
  exact dif_pos c.valid.2.1.1
theorem three_rounds {msg : Bytes} (sm : msg.length < 2 ^ 31) : Leads zero key calm ω (AtStage key ω r t i out .held)
    fun st => ¬ st.failed ∧ (st.code.signers i r).isSome ∧ ∃ a, st.record.msg1 a i = some msg ∧ (st.record.v3 a i).isSome := by
  have next {st st' : State c} {z z' s'} (a : Late key ω r t i out z st) (e1 : st'.book = st.book.put i r z') (e2 : st'.record = s')
      (f : Fine zero key calm ω st') (s : Stay st.code st'.code) (x : Extends st.record s') : Late key ω r t i out z' st' :=
    ⟨f, (e2 ▸ x).born.subset a.born, fun b hb => s.1 _ (a.procs b hb),
      ⟨s.2 _ _ a.signer.1, by rw [e1]; simp only [Book.put, update_self]⟩, by rw [e1]; exact a.labels⟩
  refine (Answers.leads (B := AtStage key ω r t i out (.first msg)) <|
    Answers.one (steps c _ _ (.round1 i r msg (request1 (name0, msg)))) fun st g ⟨z, S, a, lb, e⟩ => ⟨a.fine, ?one⟩).trans
    ((Answers.leads (B := AtStage key ω r t i out (.second msg 0)) <|
      Answers.one (steps c _ _ (.round2 i r (request2 (name0, 0)))) fun st g ⟨z, S, a, lb, e⟩ => ⟨a.fine, ?two⟩).trans
    (Answers.leads <| Answers.one (steps c _ _ (.round3 i r (request3 (name0, GyreHelped.Witness.psi0, GyreHelped.Witness.psi1))))
      fun st g ⟨z, S, a, lb, e⟩ => ⟨a.fine, ?three⟩))
  case one =>
    have s1 : Small msg ∧ Small (request1 (name0, msg)) := by
      simp only [GyreHelped.Small, request1, List.length_append, Name.bytes_length, le_length]; omega
    simp only [shim, toParty, a.signer.2, if_pos s1, Play.round1, read_enc (enc := request1) (x := (name0, msg)) fun _ => request1_inj,
      ne_eq, not_true, if_false, e, att lb]
    exact does_any _ fun v s' => ⟨rfl, fun st' e1 e2 f s x _ => ⟨_, S, next a e1 e2 f s x, by rw [e1]; exact lb, place_set e⟩⟩
  case three =>
    have s1 : Small (request3 (name0, GyreHelped.Witness.psi0, GyreHelped.Witness.psi1)) := by
      simp only [GyreHelped.Small, request3, List.length_append, Name.bytes_length, wire_length, List.length_ofFn]; norm_num
    simp only [shim, toParty, a.signer.2]
    refine does_then s1 ?_
    simp only [Play.round3, read_enc (enc := request3)
      (x := (name0, GyreHelped.Witness.psi0, GyreHelped.Witness.psi1)) fun _ e => GyreHelped.Witness.request3_injective e, e, att lb]
    obtain ⟨-, b, d, hb, H⟩ := sign_held a.fine.1 a.signer.2 e
    obtain rfl := Option.some.inj (hb.symm.trans (att lb))
    obtain ⟨-, share, ⟨rho, tt⟩, hk, -⟩ := a.fine.1.signers.ok i r _ a.signer.2
    refine (does_move (mv := .round3 _ i _ _) (Φ := fun v s' => Option.isSome v ∧ ∃ a, s'.msg1 a i = some msg ∧ (s'.v3 a i).isSome) ?_).bind ?_
    · simp only [answerAt, H.took, H.pub, H.stage.1, H.stage.2.1, H.stage.2.2, Stage.msg, Stage.reply, show (spoke out r t).2.rid.run = r from rfl, hk, if_true]
      refine Engine.Witness.goes_bind.2 ((goes_true _).mono fun mu _ => ?_)
      rw [if_pos (by exact GyreHelped.Witness.passes _ _ _ _)]
      exact Engine.Witness.goes_bind.2 ((goes_true _).mono fun _ _ => Engine.Witness.goes_bind.2 ((goes_true _).mono fun _ _ =>
        Engine.Witness.goes_bind.2 ((goes_true _).mono fun _ _ => 
          ⟨rfl, ((spoke out r t).2, 0, ⟨0, c.valid.2.1.1⟩), H.stage.1, by simp only [update_self]; rfl⟩)))
    rintro (_ | v) s' ⟨h1, h2⟩
    · cases h1
    exact ⟨rfl, fun st' e1 e2 f s x _ => ⟨f.2, s.2 _ _ a.signer.1, e2 ▸ h2⟩⟩
  case two =>
    have s1 : Small (request2 (name0, 0)) := by
      simp only [GyreHelped.Small, request2, List.length_append, Name.bytes_length, wire_length, List.length_ofFn]; norm_num
    simp only [shim, toParty, a.signer.2]
    refine does_then s1 ?_
    simp only [Play.round2,
      read_enc (enc := request2) (x := (name0, 0)) fun _ e => GyreHelped.Witness.request2_injective e, e, att lb]
    exact does_any _ fun v s' => ⟨rfl, fun st' e1 e2 f s x _ => ⟨_, S, next a e1 e2 f s x, by rw [e1]; exact lb, place_set e⟩⟩

/-- The play of `played` up to the take, and on to any states that lists of requests reach from there. -/
theorem taken (c : Scene) (key : Keys c) (r : Run c.p) (g : ∃ τ, (c.size τ).val = 1) : ∃ ω t i out, i ∉ c.Cs ∧ ∀ B : State c → Prop,
    Leads zero key calm ω (AtStage key ω r t i out .held) B → ∃ l, Plays zero key calm ω
      ((relayKey GyreHelped.expand slots (own c) r).via pass >>= fun _ => asks l) first fun ok st => ok ∧ B st := by
  obtain ⟨k, _, _, hk⟩ := drawn
  obtain ⟨t, et, ht⟩ : ∃ t : TaskNo c.p, t = c.size (task c) ∧ t.val = 1 := ⟨_, rfl, epsilon_spec g⟩
  have t1 : 0 < t.val := by omega
  obtain ⟨ω, -, hd, hl⟩ := Engine.Witness.exists_table (own c) c.ok 0 (ridOf r t) ht GyreHelped.expand k (0, 0, 0, 0)
  obtain ⟨i, hT, hi⟩ := honest_signer c
  generalize ho : (Circuit.groups LinearMap.id (ridOf r t).task.val (GyreHelped.expand k.2.2)
    ((own c).lanes ω c.p.κ (ridOf r t).run (Engine.Witness.ridDealing (ridOf r t)) 0)).run.2 = outs at hl
  let out := outs ⟨0, t1⟩
  let pk : Rho × Vec 6 Fq := (k.2.2, image (GyreHelped.expand k.2.2) k.key)
  let Q (st : State c) : Prop := ∀ j ∉ c.Ch, ∃ e, st.book.procs (rank c.Ch j) = some e ∧ e.j = j ∧ e.y.stage = .passed ∧ e.spent = [0]
  have keep (st st' : State c) (q : Q st) (e : st'.book.procs = st.book.procs) : Q st' := fun j hj => e ▸ q j hj
  have S := steps c zero key
  have late (st : State c) (h : Done key ω (ridOf r t) pk (sole i r ⟨[ofFn (dig 0)], 1, []⟩) (fun D => ∃ o, Engine.Witness.OutsFor c.p.D₀
      (Circuit.groups LinearMap.id t.val (GyreHelped.expand pk.1) ((own c).lanes ω c.k r (Engine.Witness.ridDealing (ridOf r t)) 0)).run.2 o ∧
      ∀ j, nodeOf GyreHelped.expand (own c) ω (ridOf r t) pk j D = .pass fun b => (o b).map (evalAt (helperPt j))) st) :
      Late key ω r t i out ⟨[ofFn (dig 0)], 1, []⟩ st ∧ ∀ j ∉ c.Ch, Sent (key := key) r t out [] st j := by
    obtain ⟨D, P, ⟨o, h1, h2⟩, a, b⟩ := h
    refine ⟨⟨a.fine, a.born, fun j hj => rid_val (r := r) (t := t) j ▸ a.procs j hj,
      ⟨a.signers i (by simp [sole, ridOf]), by simp [a.book.1, sole]⟩, .inl a.book.2.1⟩, fun j hj => ?_⟩
    obtain ⟨pts, e⟩ := b j hj
    rw [rid_val] at e
    have s := (blank_shape (key := key) (rid := ridOf r t) D P j pts).trans (node_shape (ω := ω) (pk := pk) D j).symm
    rw [h2 j] at s
    obtain ⟨o', e1, e2⟩ := Plan.map_eq_pass s
    have e3 := congrFun (h1.1.trans ho) ⟨0, t1⟩
    exact ⟨_, e, rfl, rfl, rfl, fun _ => ⟨D, P, pts, rfl, o', e1, fun h => ⟨(congrArg (·.d) (congrFun e2 _)).symm.trans (congrArg (·.d) e3),
      (congrArg (·.void) (congrFun e2 _)).symm.trans (congrArg (·.void) e3)⟩⟩, fun n => absurd rfl n⟩
  refine ⟨ω, t, i, out, hi, fun B more => ?_⟩
  obtain ⟨l, hl'⟩ := (((signer_ready S (hk c r).1 et hi).trans (batch_passes S ht)).trans ((Leads.of_le late).trans (hands ht))).trans
    ((Leads.of_le fun st a => ⟨⟨a.1, fun j hj => let ⟨_, h⟩ := a.2 j hj; h.2.2.2.2.2 (by simp)⟩,
        fun j hj => let ⟨e, h⟩ := a.2 j hj; ⟨e, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩).trans
      ((takes hi hT (fun l => (hl l).1) keep).trans ((Leads.of_le fun st ⟨⟨z, a, lb, mem, held⟩, _⟩ => by
        have lt : z.place name0 < z.held.length := List.findIdx_lt_length_of_exists (by simpa using mem)
        have e := List.getElem?_eq_getElem lt
        exact ⟨z, _, a, lb, e.trans (congrArg some (Prod.ext (place_named e) (Prod.ext rfl (held _ (List.getElem_mem lt)))))⟩).trans more)))
  exact ⟨l, (key_played (O := zero) (key := key) calm_ok calm_off (own c) r hd).bind fun K st h => hl' st (early hi h.1 h.2)⟩

/-- **All three rounds are answered.** The relay of a key generation and some list of requests end with positive chance in a state
where each request was answered, no call failed, and an honest signer of the crate has answered rounds 1 and 3 of one attempt on the
message. The claims in round 3 are made up to pass the public test, so no signature follows. -/
theorem played_three (c : Scene) (key : Keys c) (r : Run c.p) (g : ∃ τ, (c.size τ).val = 1) {msg : Bytes} (sm : msg.length < 2 ^ 31) :
    ∃ (w : Own c.p lock) (l : List (Ask c)) (y : Prop × State c), Can y (sample (tables c.p lock) >>= fun ω => aside Raw.law
      (((relayKey GyreHelped.expand slots w r).via pass >>= fun _ => asks l).serve (host zero key ω) first)) ∧ y.1 ∧ ¬ y.2.failed ∧
    ∃ i ∉ c.Cs, (y.2.code.signers i r).isSome ∧ ∃ a, y.2.record.msg1 a i = some msg ∧ (y.2.record.v3 a i).isSome := by
  obtain ⟨ω, t, i, out, hi, h⟩ := taken c key r g
  obtain ⟨l, hl⟩ := h _ (three_rounds sm)
  obtain ⟨⟨ok, st⟩, ⟨h0, h1, h2⟩, can⟩ := can_play hl
  exact ⟨own c, l, (ok, st), Can.bind (.sample (tables_support ω)) can, h0, h1, i, hi, h2⟩

/-! ## The public call -/
theorem first_one {f : Public.First c} {st : State c} {Φ : Except Abort Bytes → Book c → Prop} (fine : Fine zero key calm ω st)
    (here : (st.code.signers f.i f.r).isSome) (d : ∀ g, Does calm ω g (f.shim zero key st.book) st.record fun y _ => Φ y.1 y.2.2) :
    All calm (f.host zero key ω st) fun y => Φ y.1 y.2.book ∧ Fine zero key calm ω y.2 ∧ (y.2.code.signers f.i f.r).isSome := by
  refine fun g _ => (all_bind (q := Prog.via lift _)).2 (all_lift.2 ((Engine.Witness.Goes.can (d g)).mono ?_))
  rintro ⟨⟨v, hint, k'⟩, s'⟩ ⟨h, can⟩
  rcases Public.step_first fine.1 (under_of_can can) with ⟨rfl, good⟩ | ⟨ne, O', has, v', x', e, same, good⟩
  · exact ⟨h, ⟨good, fine.2⟩, here⟩
  dsimp only
  rw [if_neg (by cases hint <;> first | exact absurd rfl ne | simp), all_bind]
  refine (all_of_has has).mono ?_
  rintro _ rfl
  rw [all_pure, some?_ok e]
  obtain ⟨⟨pub, y⟩, hy⟩ := Option.isSome_iff_exists.1 here
  simp only [Public.First.act, hy] at e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨⟨_, _⟩, -, e⟩ := bind_ok e
  cases ok_inj e
  obtain rfl := same _ rfl
  exact ⟨h, ⟨good, fun n => n.elim fine.2 fun n => n rfl⟩, by simp⟩
/-- **The public call refuses and answers.** After the relay of a key generation and a list of answered requests of `Play.game`, an honest
signer of the crate refuses the public call under an approval for no signers, then answers it under an approval for `T` signers, and no call fails. -/
theorem public_played (c : Scene) (key : Keys c) (r : Run c.p) (g : ∃ τ, (c.size τ).val = 1) {msg : Bytes} (sm : msg.length < 2 ^ 31) :
    ∃ (w : Own c.p lock) (l : List (Ask c)) (f : Public.First c) (nobody : Slice U32) (y : Prop × State c), nobody.val = [] ∧ f.i ∉ c.Cs ∧
      (f.r = r ∧ f.msg = msg ∧ f.S.val.length = c.T) ∧ Can y (sample (tables c.p lock) >>= fun ω => aside Raw.law do
        let x ← ((relayKey GyreHelped.expand slots w r).via pass >>= fun _ => asks l).serve (host zero key ω) first
        let a ← { f with S := nobody }.host zero key ω x.2
        let b ← f.host zero key ω a.2
        pure (x.1 ∧ a.1 = .error .Message ∧ b.1.isOk, b.2)) ∧ y.1 ∧ ¬ y.2.failed ∧ (y.2.code.signers f.i f.r).isSome := by
  obtain ⟨ω, t, i, out, hi, h⟩ := taken c key r g
  obtain ⟨l, hl⟩ := h _ (.of_le fun _ a => a)
  obtain ⟨-, rules, -⟩ := ask0_facts (c := c) (r := r)
  let L : List (Fin c.N) := (ask0 c).S (c.setting r 0)
  have few : c.N ≤ 1024 := c.valid.1.2.2
  let S : Slice U32 := .from (L.map fun j : Fin c.N => (⟨BitVec.ofNat 32 j.val⟩ : U32)) (by
    have := usize_big; have : L.length = c.T := rules.facts.2.2.1; have := c.valid.1.2.1; rw [List.length_map]; omega)
  have hS : nats S.val = L.map Fin.val := by
    simp only [S, nats, Slice.from_val, List.map_map]
    exact List.map_congr_left fun j _ => Nat.mod_eq_of_lt (by have := j.2; omega)
  have s1 : Small msg ∧ Small (request1 (name0, msg)) := by
    simp only [GyreHelped.Small, request1, List.length_append, Name.bytes_length, le_length]; omega
  let f : Public.First c := ⟨i, r, S, msg, request1 (name0, msg)⟩
  let nobody : Slice U32 := .from [] (by simp)
  obtain ⟨y, hy, can⟩ := All.aside (F := calm) (Φ := fun y : Prop × State c => y.1 ∧ ¬ y.2.failed ∧ (y.2.code.signers i r).isSome)
    (q := do
      let x ← ((relayKey GyreHelped.expand slots (own c) r).via pass >>= fun _ => asks l).serve (host zero key ω) first
      let a ← { f with S := nobody }.host zero key ω x.2
      let b ← f.host zero key ω a.2
      pure (x.1 ∧ a.1 = .error .Message ∧ b.1.isOk, b.2)) <| all_bind.2 <| All.mono hl fun ⟨ok, st⟩ ⟨h0, z, S', a, lb, e⟩ => by
    obtain ⟨-, b, d, hb, H⟩ := sign_held a.fine.1 a.signer.2 e
    obtain rfl := Option.some.inj (hb.symm.trans (att lb))
    refine all_bind.2 (All.mono (first_one (Φ := fun v k => v = .error .Message ∧ k = st.book) a.fine a.signer.1 fun g => ?_)
      fun ⟨v, st'⟩ ⟨⟨h1, h2⟩, fine, here⟩ => all_bind.2 (All.mono (first_one (Φ := fun v _ => v.isOk) fine here fun g => ?_)
        fun y ⟨h3, fine', here'⟩ => ⟨⟨h0, h1, h3⟩, fine'.2, here'⟩))
    · rw [Public.First.shim, if_pos ⟨s1, z, a.signer.2, name0, _, _, e, List.append_assoc .., fun q =>
        List.not_mem_nil ((q i).1 (List.mem_map_of_mem H.signers.2))⟩]
      exact ⟨rfl, rfl⟩
    · dsimp only at h2
      rw [Public.First.shim, h2, if_neg]
      · simp only [f, shim, toParty, show st.book.signers i r = some z from a.signer.2, if_pos s1, Play.round1, read_enc (enc := request1) (x := (name0, msg)) fun _ => request1_inj,
          ne_eq, not_true, if_false, e, att lb]
        refine does_any _ fun _ _ => ?_
        exact Eq.refl true
      rintro ⟨-, z', hz', n, rest, u, hu, e1, e2⟩
      obtain rfl : z = z' := Option.some.inj (a.signer.2.symm.trans hz')
      obtain rfl : name0 = n := (GyreHelped.Name.bytes_append_inj ((List.append_assoc ..).symm.trans e1)).1
      obtain rfl := Option.some.inj (e.symm.trans hu)
      refine e2 fun j => ?_
      rw [hS]
      exact ⟨fun q => let ⟨a, ha, e⟩ := List.mem_map.1 q; List.mem_map.2 ⟨a, mem_signers.1 (H.signers.1 ▸ List.mem_toFinset.2 ha), e⟩,
        fun q => let ⟨a, ha, e⟩ := List.mem_map.1 q; List.mem_map.2 ⟨a, List.mem_toFinset.1 (H.signers.1 ▸ mem_signers.2 ha), e⟩⟩
  exact ⟨own c, l, f, nobody, y, rfl, hi, ⟨rfl, rfl, by simp only [f, S, Slice.from_val, List.length_map]; exact rules.facts.2.2.1⟩,
    Can.bind (.sample (tables_support ω)) can, hy⟩
end Refine.GyreHelpedBatch.Play.Witness
