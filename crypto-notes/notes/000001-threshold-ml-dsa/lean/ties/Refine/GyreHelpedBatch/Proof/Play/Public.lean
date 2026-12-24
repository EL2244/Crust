import Refine.GyreHelpedBatch.Statement.Play.Public
import Refine.GyreHelpedBatch.Proof.Play.All
import Refine.GyreHelpedBatch.Proof.Play.Join
import Refine.GyreHelped.Proof.Among
import GyreHelped.Approved.Proof
/-! # The public call of round 1: the proof -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Public
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Query
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Approved (Word Approved)
open _root_.GyreHelped.Approved (refusal passed_inv serve_fst signed_approved)
variable {c : Scene} {O : Oracles} {key : Keys c} {ω : Table c.p lock} {T : Tab c} {k k' : Book c} {s s' : Rec c} {x : Code c} {f : First c}

/-- The crate's test is the book's. -/
theorem others_iff (sm : Small f.msg ∧ Small f.b) {z} (hz : k.signers f.i f.r = some z) {pk}
    {sp : Signer (c.setting f.r pk)} (e : List.Forall₂ (Same O key T k s f.i f.r) sp.held z.held) :
    Among.ForOthers sp (nats f.S.val) f.b ↔ f.Others k := by
  constructor
  · rintro ⟨n, rest, a, e1, e2, e3⟩
    rcases sign_find e n with ⟨h, -⟩ | ⟨u, h, h1, h2, h3⟩
    · rw [h] at e2; cases e2
    · rw [h1] at e2; cases e2
      exact ⟨sm, z, hz, n, rest, h, h2, e1, fun q => e3 (by unfold Among.Of; rw [show u.S = h.2.1 from h3.2.1]; exact q)⟩
  · rintro ⟨-, z', hz', n, rest, h, h2, e1, e3⟩
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    obtain ⟨u, h1, h3⟩ := sign_found e h2
    exact ⟨n, rest, _, e1, h1, fun q => e3 (by unfold Among.Of at q; rw [show u.S = h.2.1 from h3.2.1] at q; exact q)⟩

theorem step_first [Wide] {g v h} (G : Good O key ω T k s x) (d : Did g ω T (f.shim O key k) s (v, h, k') s') :
    (h = .skip ∧ Good O key ω T k' s' x) ∨ (h ≠ .skip ∧ ∃ O', Has T (ideal O key ω g (some (f.i, f.r)) h) O' ∧
      ∃ v' x', @First.act c f (calls O') x = ok (v', x') ∧ (∀ u ∈ v', u = v) ∧ Good O key ω T k' s' x') := by
  have test (O' : Oracles) (sm : Small f.msg ∧ Small f.b) {z} (hz : k.signers f.i f.r = some z) {pub y}
      (e : x.signers f.i f.r = some (pub, y)) : ∃ m b, slice? f.msg = some m ∧ slice? f.b = some b ∧
        @sign.among.Signer.round1_among (calls O').toExt y pub f.S m b =
          if f.Others k then ok (.Err .Message, y) else @sign.Signer.round1 (calls O').toExt y pub m b := by
    obtain ⟨b, h1, h2, h3⟩ := slice?_small sm.2
    obtain ⟨m, k1, -, -⟩ := slice?_small sm.1
    obtain ⟨-, share, pk, -, -, -, -, code⟩ := G.signers.ok _ _ z hz
    obtain ⟨-, sp, hs, -, -, -, same⟩ := code _ e
    refine ⟨m, b, k1, h1, (@Among.tests _ (calls O').toExt O _ y sp pub f.S m b hs h3).trans (if_congr ?_ rfl rfl)⟩
    rw [h2]; exact others_iff sm hz same
  unfold First.shim at d
  by_cases o : f.Others k
  · rw [if_pos o] at d
    obtain ⟨e, rfl⟩ := did_pure.1 d; cases e
    refine .inr ⟨nofun, O, has_pure, ?_⟩
    rcases e : x.signers f.i f.r with _ | ⟨pub, y⟩
    · exact ⟨none, x, by simp only [First.act, e], by simp, G⟩
    obtain ⟨sm, z, hz, -⟩ := id o
    obtain ⟨m, b, h1, h2, h3⟩ := test O sm hz e
    refine ⟨some (.error .Message), x, ?_, by simp, G⟩
    simp only [First.act, e, h1, h2, need, bind_tc_ok, h3, if_pos o, sent]
    show ok (_, { x with signers := update x.signers f.i (update (x.signers f.i) f.r (some (pub, y))) }) = _
    rw [← e, update_eq_self, update_eq_self]
  rw [if_neg o] at d
  rcases step_round1 f.i f.r f.msg f.b ω T k s x g v h k' s' G d with e | ⟨ne, O', has, v', x', call, same, good⟩
  · exact .inl e
  refine .inr ⟨ne, O', has, v', x', Eq.trans ?_ call, same, good⟩
  rcases did_party G d with e | ⟨z, hz, sm, -⟩
  · exact absurd e.1 ne
  rcases e : x.signers f.i f.r with _ | ⟨pub, y⟩
  · simp only [First.act, act, e]
  obtain ⟨m, b, h1, h2, h3⟩ := test O' sm hz e
  simp only [First.act, act, e, h1, h2, need, bind_tc_ok, h3, if_neg o]
  rw [bind_map_left]
  exact congrArg _ (funext fun ⟨_, _⟩ => rfl)

theorem shim_third' : (f.shim O key k).Calls third 1 := .ite trivial (shim_third O key k _)

theorem join_first [Wide] (f : First c) (u v) (j : Joined O key ω u v) :
    Sim (fun r r' => r.1 = r'.1 ∧ Joined O key ω r.2 r'.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (f.host O key ω u.1).serve keepRaw u.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve keepCooked
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (answered O key (.inr f) v.1.1).serve (model ω) v.1.2) v.2) := by
  obtain ⟨⟨k, s, x, failed⟩, T⟩ := u
  obtain ⟨⟨_, _⟩, U⟩ := v
  obtain ⟨rfl, rfl, hU, live, good⟩ := j
  dsimp only at hU live good
  let out (r : ((Except Abort Bytes × Hint c × Book c) × Rec c) × Cooked c) : Except Abort Bytes × (Book c × Rec c) × Cooked c :=
    (r.1.1.1, (r.1.1.2.2, r.1.2), r.2)
  refine Sim.law_right (q' := sample (unif F11) >>= fun g => cooked ((f.shim O key k).serve (answerAt g ω) s) U >>= fun r => pure (out r)) ?_ ?_
  · have e : ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve keepCooked
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (answered O key (.inr f) k).serve (model ω) s) U : Pg _) =
        cooked ((f.shim O key k).serve (model ω) s) U >>= fun r => pure (out r) := by
      simp only [answered, serve_map, Functor.map_map, cooked, bind_pure_comp]; rfl
    rw [e, Env.law_sample_seq]
    simp only [law_seq]
    rw [← PMF.bind_bind, seed_first ω shim_third']
  refine Sim.map_left ?_
  simp only [First.host, serve_seq, serve_sample, bind_map_left]
  refine Sim.same _ fun g => (sim_cook _ hU).bind ?_
  rintro ⟨⟨⟨v, hint, k'⟩, s'⟩, T'⟩ ⟨_, U'⟩ ⟨rfl, hU', le, under⟩
  rcases step_first (good.mono le) under with ⟨rfl, good'⟩ | ⟨ne, O', has, v', x', call, same, good'⟩
  · exact .pure ⟨rfl, rfl, rfl, hU', live, good'⟩
  dsimp only
  rw [if_neg (by cases hint <;> first | exact absurd rfl ne | simp), serve_seq,
    show Prog.serve keepRaw (ideal O key ω g (some (f.i, f.r)) hint) T' = pure (O', T') from has, pure_bind, serve_pure, some?_ok call]
  rcases v' with _ | v'
  · exact .pure ⟨rfl, rfl, rfl, hU', live, good'⟩
  · obtain rfl := same v' rfl
    exact .pure ⟨rfl, rfl, rfl, hU', by simpa using live, good'⟩

/-! ## Each move of round 1 has its approval -/
def one : Move c.p lock → Bool | .round1 .. => true | _ => false
section Quiet
variable (O key) (n : ℕ) (e : Entry c) (k) (b : Bytes)
theorem taken_one (v) : (e.taken O key n v).Calls one 0 := quiet_seq rfl fun _ => trivial
theorem hear_one : (hear O key n e k b).Calls one 0 := by
  unfold hear
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | trivial
    | exact (taken_one O key n _ _).map
    | exact quiet_seq rfl fun _ => trivial
    | exact quiet_seq rfl fun _ => (taken_one O key n _ _).map
theorem speak_one : (speak O key n e).Calls one 0 := by
  unfold speak
  dsimp only
  split <;> (try split) <;>
    first
    | trivial
    | exact quiet_seq rfl fun _ => trivial
    | exact quiet_seq rfl fun _ => by split <;> first | trivial | exact quiet_seq rfl fun _ => trivial
theorem toss_one : (toss O key n e).Calls one 0 := by
  unfold toss
  split
  · exact quiet_seq rfl fun _ => quiet_seq rfl fun _ => trivial
  · trivial
theorem round_one : (round O key n e k b).Calls one 0 := by
  have send (e' : Entry c) {f : _ → Moves c (Except Abort Bytes × Hint c × Book c)} (hf : ∀ r, (f r).Calls one 0) :
      (speak O key n e' >>= f).Calls one 0 := Prog.Calls.bind_le (speak_one O key n e') hf le_rfl
  unfold round
  dsimp only
  split
  · trivial
  · split
    · trivial
    split
    · trivial
    exact quiet_seq rfl fun _ => send _ fun r => by split <;> trivial
  · refine Prog.Calls.bind_le (b := 0) (hear_one O key k n e b) (fun r => ?_) le_rfl
    split
    · exact Prog.Calls.bind_le (toss_one O key n _) (fun _ => send _ fun r => by split <;> trivial) le_rfl
    · trivial
  · trivial
  · trivial
end Quiet
theorem shim_one (a : Ask c) (h : ∀ i r msg b, a ≠ .round1 i r msg b) : (shim O key a k).Calls one 0 := by
  cases a with
  | model mv =>
    obtain ⟨mv, free⟩ := mv
    cases mv <;> first | exact quiet_seq rfl fun _ => trivial | exact free.elim
  | start j r t => exact quiet_seq rfl fun _ => by split <;> trivial
  | round n b => exact toParty_calls k fun e => round_one O key k n e b
  | handOff n b =>
    refine toParty_calls k fun e => ?_
    unfold handOff
    dsimp only
    split <;> (try split) <;> (try split) <;> first | trivial | exact quiet_seq rfl fun _ => trivial
  | enrol i r =>
    simp only [shim]
    split
    · trivial
    split
    · split
      · exact Prog.Calls.bind_le (b := 0) (Prog.Calls.call_zero rfl 0).map (fun _ => trivial) le_rfl
      · trivial
    · trivial
  | nonce i r => exact toParty_calls k fun z => .ite trivial (quiet_seq rfl fun _ => by split <;> trivial)
  | take i r b =>
    refine toParty_calls k fun z => .ite ?_ trivial
    unfold take
    dsimp only
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      first | trivial | exact quiet_seq rfl fun _ => trivial | exact quiet_seq rfl fun _ => by split <;> trivial
  | round1 i r msg b => exact absurd rfl (h i r msg b)
  | round2 i r b =>
    refine toParty_calls k fun z => ?_
    unfold round2
    split <;> (try split) <;> first | trivial | exact quiet_seq rfl fun _ => trivial
  | round3 i r b =>
    refine toParty_calls k fun z => ?_
    unfold round3
    split <;> (try split) <;> first | trivial | exact quiet_seq rfl fun _ => by split <;> trivial
theorem first_passes (G : Good O key ω T k s x) (l) : (f.shim O key k).Calls (fun mv => (refusal (f.word :: l) mv).isSome) 0 := by
  unfold First.shim
  split
  · trivial
  rename_i o
  simp only [shim, toParty]
  split
  swap
  · trivial
  rename_i z hz
  split
  swap
  · trivial
  rename_i sm
  unfold round1
  split
  · trivial
  rename_i n named e1
  split
  · trivial
  split
  swap
  · trivial
  rename_i n' S a e2 e3
  refine quiet_seq ?_ fun _ => trivial
  obtain ⟨-, a', d, e4, H⟩ := sign_held G hz e2
  obtain rfl : a = a' := Option.some.inj (e3.symm.trans e4)
  have q : ∀ j, j ∈ S.map Fin.val ↔ j ∈ nats f.S.val := by_contra fun q =>
    o ⟨sm, z, hz, n, _, _, e2, (read_some e1).symm.trans (List.append_assoc ..), q⟩
  have e5 : a.1.req.signers = univ.filter fun j : Fin c.N => j.val ∈ nats f.S.val := by
    rw [← H.signers.1]; ext j
    simp only [List.mem_toFinset, mem_filter, mem_univ, true_and, ← q]
    exact (List.mem_map_of_injective Fin.val_injective).symm
  simp only [refusal, H.named.2, e5, First.word, List.mem_cons_self, if_true, Option.isSome_none]

theorem Sim.and_right {α β : Type} {R : α → β → Prop} {P : β → Prop} {p : Pg α} {q : Pg β} (h : Sim R p q) (l : Leaves P q) :
    Sim (fun a b => R a b ∧ P b) p q := fun F F' h1 hF => by
  refine (h F (fun b => if P b then F' b else 1) h1 fun a b r => ?_).trans ?_
  · split_ifs with e
    exacts [hF a b ⟨r, e⟩, h1 a]
  · gcongr
    refine mean_mono _ fun b hb => ?_
    obtain ⟨t, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
    rw [if_pos (lawWith_leaves l t w hw)]

/-- The two sides agree, and each answer in round 1 has its approval. -/
def Both (O : Oracles) (key : Keys c) (ω : Table c.p lock) (u : (List (Word c.p) × State c) × Tab c) (v : (Book c × Rec c) × Cooked c) : Prop :=
  Joined O key ω (u.1.2, u.2) v ∧ _root_.GyreHelped.Approved.Inv (u.1.1, v.1.2)
theorem join [Wide] (q : Query c) (u v) (j : Both O key ω u v) :
    Sim (fun r r' => r.1 = r'.1 ∧ Both O key ω r.2 r'.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (host O key ω q u.1).serve keepRaw u.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve keepCooked
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (answered O key q v.1.1).serve (model ω) v.1.2) v.2) := by
  have right {l} (i : _root_.GyreHelped.Approved.Inv (l, v.1.2)) (h : (answered O key q v.1.1).Calls (fun mv => (refusal l mv).isSome) 0) :
      Leaves (fun r => _root_.GyreHelped.Approved.Inv (l, r.2.1.2)) ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve keepCooked
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (answered O key q v.1.1).serve (model ω) v.1.2) v.2 : Pg (q.Reply × _)) :=
    leaves_map _ (serve_fst (P := fun y : q.Reply × Book c × Rec c => _root_.GyreHelped.Approved.Inv (l, y.2.2)) _ _ _ (leaves_map _ (passed_inv _ _ _ ω _ h i)))
  have left {l : List (Word c.p)} {ρ : Type} {p : Run' c (ρ × State c)} {q : Pg (ρ × (Book c × Rec c) × Cooked c)}
      (h : Sim (fun r r' => (r.1 = r'.1 ∧ Joined O key ω r.2 r'.2) ∧ _root_.GyreHelped.Approved.Inv (l, r'.2.1.2))
        ((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve keepRaw u.2) q) :
      Sim (fun r r' => r.1 = r'.1 ∧ Both O key ω r.2 r'.2)
        ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun y => (y.1, l, y.2)) <$> p).serve keepRaw u.2) q := by
    rw [serve_map, Functor.map_map]
    refine Sim.map_left ?_
    unfold Sim at h ⊢
    rw [Env.law_map, ← PMF.map_id (Env.closed.law q)] at h
    exact (Coupled.of_map h).mono (fun a b r => ⟨r.1.1, r.1.2, r.2⟩) le_rfl le_rfl
  cases q with
  | inl a => exact left (Sim.and_right (join_step O key ω a.1 (steps c O key a.1) (u.1.2, u.2) v j.1) (right j.2 (Prog.Calls.of_le
      (fun mv h => by cases mv <;> first | rfl | cases h) (shim_one a.1 a.2)).map))
  | inr f =>
    refine left (Sim.and_right (join_first f (u.1.2, u.2) v j.1) (right (j.2.more f.word) (Prog.Calls.map ?_)))
    exact j.1.1 ▸ first_passes j.1.2.2.2.2 _

theorem calls_to {o : Move c.p lock → Bool} {o' : Ask c → Bool} {B : Forger c} {q : ℕ} (ho : ∀ mv, o mv → loud mv)
    (h : ∀ a k, (shim O key a k).Calls o (o' a).toNat) (hB : B.Calls (marks o') q) : (toModel O key B).Calls o q :=
  Prog.Calls.bind_le (b := 0) (Prog.Calls.serve (k := 1) (fun a k => by
    rw [one_mul]
    cases a with
    | inl a => exact (h a.1 k).map
    | inr f => exact Prog.Calls.map (.ite trivial (shim_calls' O key k ho _ trivial))) hB _) (fun _ => trivial) (by omega)
theorem marks_or {o o' : Ask c → Bool} {B : Forger c} {a b : ℕ} (h : B.Calls (marks o) a) (h' : B.Calls (marks o') b) :
    B.Calls (marks fun x => o x || o' x) (a + b) := (h.or h').of_le fun x e => by cases x; exacts [e, by cases e]
theorem bounded {B : Forger c} {Qc QG Qb Rk E R : ℕ} (h : Bounds B Qc QG Qb Rk E R) :
    Bounded (toModel O key B) (Qc + R) QG (Qb + E) Rk := by
  refine ⟨calls_to ?_ (fun a k => shim_calls' O key k ?_ a ?_) (marks_or h.coin h.round),
    calls_to ?_ (fun a k => shim_calls' O key k ?_ a ?_) h.lock,
    calls_to ?_ (fun a k => shim_calls' O key k ?_ a ?_) (marks_or h.start h.enrol),
    calls_to ?_ (fun a k => shim_calls' O key k ?_ a ?_) h.keygen⟩
  any_goals (intro mv h; cases mv <;> first | rfl | cases h)
  all_goals
    rcases a with ⟨mv, free⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · cases mv <;> first | exact free.elim | exact le_rfl | (rename_i x _; cases x <;> simp)
    all_goals first | trivial | exact Nat.zero_le _ | simp [Bool.toNat_le]

theorem carries_holds : Carries := by
  intro _ c O key B count n
  refine ⟨Sim.pr ?_, fun _ _ _ _ _ _ => bounded⟩
  unfold game Engine.game Engine.play
  rw [LawfulMonad.bind_assoc]
  refine Sim.same (sample (tables c.p lock)) fun ω => ?_
  have run := Sim.serve (fun a u v j => join (O := O) (key := key) (ω := ω) a u v j) B
    (s := (([], ⟨.empty, .empty, ⟨fun _ => none, fun _ _ => none⟩, False⟩), fun _ => none)) (t := ((.empty, .empty), fun _ => none))
    ⟨⟨rfl, rfl, fun _ => rfl, id, Good.empty⟩, LabelInv.empty, fun _ _ _ h => by simp [State.empty] at h⟩
  erw [aside_serve (Z := W.Q) (V := W.R) Raw.law (host O key ω), LawfulMonad.bind_assoc,
    aside_twice (Z := W.Q) (V := W.R) Oracle.law (answered O key) (model ω), bind_map_left, bind_map_left]
  refine Sim.bind run ?_
  rintro ⟨⟨r, m, sig⟩, ⟨l, st⟩, T⟩ ⟨_, ⟨k, s⟩, U⟩ ⟨rfl, ⟨-, rfl, -, live, -⟩, inv⟩
  dsimp only at live inv ⊢
  by_cases win : ∃ pub, IsPublic pub (c.setting r ((keyOf GyreHelped.expand ω st.record r).1.1, (keyOf GyreHelped.expand ω st.record r).2)) ∧
      ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧ mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true
  · obtain ⟨pub, hp, w⟩ := win
    refine Sim.congr_right (congrArg (fun x : Pg Prop => x >>= _) (accepts_of hp w)) (Sim.pure ?_)
    rintro (t | ⟨-, t⟩)
    · exact absurd t live
    · exact ⟨trivial, t.1, fun hs => t.2.1 (signed_approved inv hs), t.2.2⟩
  · refine .of_forall _ ?_
    rintro _ (t | ⟨t, -⟩)
    · exact absurd t live
    · exact absurd t win

theorem unforgeable_of (h : Carries) : Unforgeable := by
  intro w c O key B count n Qc QG Qb Rk E R L hB hL
  have := cellsUnforgeable65' c.p lock slots H GyreHelped.expand (toModel O key B) count n (Qc + R) QG (Qb + E) Rk L c.ok le_rfl
    ((h w c O key B count n).2 _ _ _ _ _ _ hB) hL
  have e : ((@Fintype.card lock.F lock.fin : ℕ) : ℝ) = (q : ℝ) ^ 11 := (congrArg Nat.cast card_F11).trans (Nat.cast_pow _ _)
  rw [e] at this
  exact (h w c O key B count n).1.trans this
end Refine.GyreHelpedBatch.Play.Public
