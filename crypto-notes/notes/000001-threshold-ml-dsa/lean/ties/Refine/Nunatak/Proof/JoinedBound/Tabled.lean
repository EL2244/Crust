import Refine.Nunatak.Proof.JoinedBound.Runs
import Refine.Nunatak.Proof.Joined.Tabled
/-! # The game on the code against the model's run, on each table -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Whole (Raw Agree BatchCall BatchReply corrupt)
open _root_.Nunatak.Whole.Bound (Wins isRead guard_cases via_idle)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Engine.Exchange (padLen)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output sigOf)
open Refine.Nunatak.Whole (Joint Scene Lost Matched firstU noBooks U lost_stays)
open Refine.Nunatak.Batch (Books the)

variable {B : Keygen.Hashes} {C : Keygen.Linked.Outside B} {T : Keygen.Game.Tables B × Whole.Tables} {F : Prf B} {c : Party}
  {keys : Identity} {g : Keygen.Game.Coded} {α : Type}
theorem closed_left (k) (q : Above B α) : closed (X := Pairs B c) k (q.via fun y => call (R := Reply2 B c) (.inl y)) =
    (q.via ((Pairs B c).guard (· = k))).via fun y => call (R := Reply2 B c) (.inl y) := by
  unfold closed; rw [via_via, via_via]; congr 1; funext x; exact via_call ..
theorem closed_right (k) (q : Batch.Above α) : closed (X := Pairs B c) k (q.via fun y => call (R := Reply2 B c) (.inr y)) =
    q.via fun y => call (R := Reply2 B c) (.inr y) := by
  induction q with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inr x)) (funext ih)
theorem closed_bind {β : Type} (k) (p : Batches B c α) (f : α → Batches B c β) :
    closed k (p >>= f) = closed k p >>= fun a => closed k (f a) := via_bind ..
theorem closed_map {β : Type} (k) (p : Batches B c α) (f : α → β) : closed k (f <$> p) = f <$> closed k p := via_map ..
variable (T F c keys g) in
abbrev withParties (Y : Scene) : (x : (Pairs B c).O ⊕ BatchCall gfField etaMac (.plain H expandA)) → Both B × U →
    world.Prog (Reply2 B c x × Both B × U)
  | .inl y, s => (fun r => (r.1, r.2, s.2)) <$> modelRuns T F c keys g y s.1
  | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> Y.host y s.2
variable (T F c keys g) in
abbrev withNone : (x : (Pairs B c).O ⊕ BatchCall gfField etaMac (.plain H expandA)) → Both B → world.Prog (Reply2 B c x × Both B)
  | .inl y, s => modelRuns T F c keys g y s
  | .inr y, s => pure (refused T y, s)
variable (c) in
abbrev relays (mac : Mac) (k : ℕ) (key : Key) (both : Bool) : (m : Run B ⊕ Whole.Move) → List Keygen.Game.Note × Books →
    Batches B c (Two Run.Reply Whole.Move.Reply m × List Keygen.Game.Note × Books)
  | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> (relay c (named c k) m s.1).via fun y => call (R := Reply2 B c) (.inl y)
  | .inr m, s => (if both then (fun r => (r.1, s.1, r.2)) <$> Whole.relay (corrupt c) mac key m s.2
      else (·, s) <$> relayAlone c m).via fun y => call (R := Reply2 B c) (.inr y)
variable (C T c keys) in
abbrev onCode (k : ℕ) (Y : Scene) : (m : Run B ⊕ Whole.Move) → Keygen.Bound.World B × Code.State →
    world.Prog (Two Run.Reply Whole.Move.Reply m × Keygen.Bound.World B × Code.State)
  | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> runs C T c keys (named c k) m s.1
  | .inr m, s => (fun r => (r.1, s.1, r.2)) <$> Whole.host Y.C Y.T Y.c Y.K m s.2
theorem left_parties (Y : Scene) (k mac key both m N Bk rs u) :
    (closed k (relays c mac k key both (.inl m) (N, Bk))).serve (withParties T F c keys g Y) (rs, u) =
      (fun r => ((r.1.1, r.1.2, Bk), r.2, u)) <$> (relay c (named c k) m N).serve (modelRuns T F c keys g) rs := by
  rw [closed_map, closed_left, relay_guard, serve_map, serve_via]
  simp only [serve_call]
  rw [serve_fst, Functor.map_map]
theorem right_serve (Y : Scene) (q : Batch.Above α) (rs u) :
    (q.via fun y => call (R := Reply2 B c) (.inr y) : Batches B c α).serve (withParties T F c keys g Y) (rs, u) =
      (fun r => (r.1, rs, r.2)) <$> q.serve Y.host u := by
  rw [← serve_snd]
  refine (serve_via ..).trans ?_
  congr 1
  funext x s
  exact serve_call ..
theorem right_parties (Y : Scene) (e : Y.c = corrupt c) (k m N Bk rs u) :
    (closed k (relays c Y.C.O.mac k (Y.K.a, image Y.K.a.2 Y.K.s) true (.inr m) (N, Bk))).serve (withParties T F c keys g Y) (rs, u) =
      (fun r => ((r.1.1, N, r.1.2), rs, r.2)) <$> Y.above m Bk u := by
  refine (congrArg (Prog.serve _ · _) (closed_right k _)).trans ((right_serve Y _ rs u).trans ?_)
  rw [if_pos rfl, serve_map, Functor.map_map, ← e]
theorem lost_two (Y : Scene) (e : Y.c = corrupt c) (k) (p : Second B α) {N Bk rs u} (l : Lost Bk u) :
    Leaves (fun r => Lost r.1.2.2 r.2.2) ((closed k (p.serve (relays c Y.C.O.mac k (Y.K.a, image Y.K.a.2 Y.K.s) true) (N, Bk))).serve
      (withParties T F c keys g Y) (rs, u)) := by
  induction p generalizing N Bk rs u with
  | ret => exact l
  | draw _ _ ih => exact fun x => ih x l
  | ask m f ih =>
    show Leaves _ ((closed k (relays c _ k _ true m (N, Bk) >>= _)).serve _ _)
    rw [closed_bind, serve_seq]
    rcases m with m | m
    · rw [left_parties, bind_map_left]
      exact Code.leaves_bind (Code.leaves_true _) fun r _ => ih _ l
    · rw [right_parties Y e, bind_map_left]
      exact Code.leaves_bind (lost_stays Y _ _ m l) fun r j => ih _ j
variable (G : Keygen.Generates) (Db : Keygen.Bound) (W : Words64) (P : Keygen.Game.Points B T.1) (K : Keygen.Game.Takes B)
  (E : Keygen.Game.Expands B F) (ks : Keyed keys)
include G Db W P K E ks
theorem near_two {Y : Scene} (e : Y.c = corrupt c) (M : ∀ m, Matched Y m) (k) (p : Second B α) {n j w s N Bk rs u}
    (hp : p.Calls (Sum.elim (fun _ => false) Whole.Move.calls) j) (hj : n + j ≤ 2 ^ 20 - 1) (I : Even C T c keys w N rs)
    (J : Joint Y n s Bk u) :
    Near (fun a b => a.1 = b.1.1 ∧ a.2.1.broke = false ∧ ∃ n, Joint Y n a.2.2 b.1.2.2 b.2.2) (fun b => Lost b.1.2.2 b.2.2)
      (p.serve (onCode C T c keys k Y) (w, s))
      ((closed k (p.serve (relays c Y.C.O.mac k (Y.K.a, image Y.K.a.2 Y.K.s) true) (N, Bk))).serve
        (withParties T F c keys g Y) (rs, u)) := by
  induction p generalizing n j w s N Bk rs u with
  | ret => exact .ret ⟨rfl, I.2.1, n, J⟩
  | draw l _ ih => exact .draw l fun x => ih x (hp x) hj I J
  | ask m f ih =>
    show Near _ _ (onCode C T c keys k Y m (w, s) >>= _) ((closed k (relays c _ k _ true m (N, Bk) >>= _)).serve _ _)
    rw [closed_bind, serve_seq]
    have one := hp.1
    rcases m with m | m
    · rw [left_parties, bind_map_left, bind_map_left]
      refine (run_move (g := g) G Db W P K E ks _ m I).bind (fun a b r => ?_) fun _ x => x.elim
      obtain ⟨⟨r₁, N'⟩, rs'⟩ := b
      obtain ⟨x, i⟩ := r
      dsimp only at x i ⊢
      rw [x]; exact ih r₁ (hp.2 _) (by simpa using hj) i J
    · rw [right_parties Y e, bind_map_left, bind_map_left]
      refine (Near.of_sim (M m n s Bk u ?_ J)).bind (fun a b r => ?_) fun b x => lost_two Y e k _ x
      · cases w' : m.calls
        · exact .inr rfl
        · simp only [Sum.elim_inr, w'] at one; exact .inl (by simp at one; omega)
      · obtain ⟨⟨r₁, Bk'⟩, u'⟩ := b
        obtain ⟨x, i⟩ := r
        dsimp only at x i ⊢
        rw [x]; exact ih r₁ (hp.2 _) (by simp only [Sum.elim_inr] at one ⊢; omega) I i
theorem near_none (mac key k) (p : Second B α) {w N Bk rs} (I : Even C T c keys w N rs) {Bad} :
    Near (fun a b => a.1 = b.1.1 ∧ a.2.broke = false) Bad
      (p.serve (fun | .inl m, w => runs C T c keys (named c k) m w | .inr m, w => pure (lonely T m, w)) w)
      ((closed k (p.serve (relays c mac k key false) (N, Bk))).serve (withNone T F c keys g) rs) := by
  induction p generalizing w N rs with
  | ret => exact .ret ⟨rfl, I.2.1⟩
  | draw l _ ih => exact .draw l fun x => ih x I
  | ask m f ih =>
    rcases m with m | m
    · show Near _ _ (runs C T c keys (named c k) m w >>= _) ((closed k (relays c _ k _ false (.inl m) (N, Bk) >>= _)).serve _ _)
      rw [closed_bind, serve_seq, closed_map, closed_left, relay_guard, serve_map, serve_via, bind_map_left]
      simp only [serve_call]
      refine (run_move (g := g) G Db W P K E ks _ m I).bind (fun a b r => ?_) fun _ x => x.elim
      obtain ⟨⟨r₁, N'⟩, rs'⟩ := b
      obtain ⟨x, i⟩ := r
      dsimp only at x i ⊢
      rw [x]; exact ih r₁ i
    · have e : (closed k (relays c mac k key false (.inr m) (N, Bk))).serve (withNone T F c keys g) rs =
          pure ((lonely T m, N, Bk), rs) := by
        rcases m with _ | _ | _ | _ | _ | _ | m | _ | _ <;> try rfl
        cases m <;> rfl
      show Near _ _ ((f _).serve _ w) ((closed k (relays c _ k _ false (.inr m) (N, Bk) >>= _)).serve _ _)
      rw [closed_bind, serve_seq, e]
      exact ih _ I
omit G Db W P K E ks
theorem tabled_of (G : Keygen.Generates) (Db : Keygen.Bound) : Tabled := by
  intro W h g B C D F c keys J' strong A T K E ks short P
  rw [← id_map (game C D T c keys J' strong A)]
  refine Near.odds_le (R := fun (a : Prop) (b : Prop × Prop) => a → b.1 ∨ b.2) (Bad := fun b => b.1 ∨ b.2) ?_ (fun _ _ r x => r x) fun _ x => x
  unfold game clean
  rw [one_eq]
  erw [serve_map, bind_map_left]
  refine (first_near (g := g) G Db W P K E ks _ A.first (N := []) (rs := [])
    ⟨⟨rfl, rfl, fun _ _ _ _ a => by cases a⟩, rfl, by simp⟩ (Bad := fun _ => False)).bind (fun a b r => ?_) fun _ x => x.elim
  obtain ⟨⟨k, x⟩, w⟩ := a
  obtain ⟨⟨_, N⟩, rs⟩ := b
  obtain ⟨rfl, I⟩ := r
  dsimp only at I ⊢
  have whole : ¬ w.broke = true := by simp [I.2.1]
  rw [I.1.notes]
  split
  · exact .ret fun y => absurd y whole
  have ne : ∀ c : Party, c + 1 ≠ c ∧ c + 2 ≠ c := by decide
  have lone {y sh n cs} {st : Keygen.State (Keygen.Game.hashes T.1 cs C.toOutside n)} (S : Keygen.IsShare _ y st sh) :
      Near (fun a b => a → b.1 ∨ b.2) (fun b => b.1 ∨ b.2) (match the (Names y) with
        | none => pure True
        | some key => do
          let (o, w) ← (A.rest x key false).serve (fun
            | .inl m, w => runs C T c keys (named c k) m w
            | .inr m, w => pure (lonely T m, w)) w
          pure (w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ .ok false))
        (do
          let (r, _) ← (closed k (second c D.O.mac k (A.rest x sh.key false) N sh.key false)).serve (withNone T F c keys g) rs
          pure (Accepts sh.key.1 sh.key.2 (bytes r.1.msg.val) (sigOf (bytes r.1.sig.val)), False)) := by
    rw [names_of S]
    refine (near_none (g := g) G Db W P K E ks D.O.mac sh.key k (A.rest x sh.key false) I (Bad := fun _ => False)).bind
      (fun a b r => .ret fun v => .inl ?_) fun _ x => x.elim
    rw [← r.1]
    exact Code.accepted S.key.1 (by simpa [alloc.vec.Vec.deref] using S.key.2.1) (v.resolve_left (by simp [r.2]))
  rcases pair_cases I k (ne c).1 with ⟨a, b⟩ | ⟨y, u, R, d, n, cs, a, b, me, S⟩ <;>
    rcases pair_cases I k (ne c).2 with ⟨a', b'⟩ | ⟨y', v, R', d', n', cs', a', b', me', S'⟩ <;> rw [a, b, a', b']
  · exact .ret fun y => absurd y whole
  · exact lone S'
  · exact lone S
  obtain rfl : R' = R := Option.some.inj (d'.symm.trans d)
  dsimp only
  by_cases z : Agree c expandA u v ∧ copyAt (fused c rs k) 0 (c + 1) c = copyAt (fused c rs k) 0 (c + 2) c
  swap
  · rw [if_neg z]; exact .bad (.inl trivial)
  have Fa := fair_of (D := D) (h := h) d me me' S S' z.1 z.2
  have key : u.key = ((scene D T c h (fused c rs k) 0 u v).K.a,
      image (scene D T c h (fused c rs k) 0 u v).K.a.2 (scene D T c h (fused c rs k) 0 u v).K.s) := Prod.ext rfl z.1.2.2.2.2.2
  rw [if_pos z, common_of (D := D) (h := h) d me me' S S' z.1 z.2]
  unfold staged
  dsimp only
  generalize hY : scene D T c h (fused c rs k) 0 u v = Y at *
  have e : Y.c = corrupt c ∧ Y.C = D ∧ Y.T = T.2 := hY ▸ ⟨rfl, rfl, rfl⟩
  have J : Joint Y 0 (handOver c y y') noBooks firstU := hY ▸ joint_hand d me me' S S' z.1 z.2 G W P
  rw [key, ← e.1, ← e.2.1, ← e.2.2]
  refine (near_two (g := g) G Db W P K E ks e.1 (Whole.moves W Y Fa).1 k _ (short ..) (by omega) I J).bind
    (fun a b r => .ret fun v => ?_)
    fun b l => l.elim (fun f => (Classical.em _).elim (fun y => .inl (.inr y)) fun n => .inr ⟨f, n⟩) fun y => .inl (.inr y)
  obtain ⟨e₂, whole, n, i⟩ := r
  have i := i.signing
  rcases v with v | v | v
  · rw [whole] at v; cases v
  · rw [i.whole] at v; cases v
  obtain ⟨pk, epk, hpk⟩ := WP.spec_imp_exists (vec_spec (PK.of Y.K.a (image Y.K.a.2 Y.K.s)).encode (by rw [PK.length_encode]; scalar_tac))
  have hpk : bytes pk.deref.val = (PK.of Y.K.a (image Y.K.a.2 Y.K.s)).encode := by simpa [alloc.vec.Vec.deref] using hpk
  obtain ⟨t, f⟩ := v pk.deref hpk
  refine .inl (.inl ?_)
  rw [← e₂]
  refine ⟨Code.accepted Fa.2 hpk t, ?_⟩
  cases strong
  · exact fun x => by obtain ⟨⟨m, o⟩, h, rfl⟩ := List.mem_map.1 x; exact f (Code.given_of_log Y.c i h fun x => by cases x)
  · exact fun h => f (Code.given_of_log Y.c i h fun _ => rfl)

end Refine.Nunatak.Joined.Bound
