import Graupel.Turns.Keys.Strong.Proof.Tokens.Guard
import Graupel.Turns.Keys.Strong.Proof.Tokens.Upward
import Graupel.Turns.Whole.Proof.JoinTop
import Graupel.Turns.Whole.Proof.QuietTracks
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # After key generation, the strong forms with tokens: the commitments fix the point of an attempt -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens.Agrees
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Up (hashOf steerOf seals handle kept_law val_call)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole.Wide (Tokens.Call)
open Graupel.Proof.Two.Whole.Wide.Tokens (Ground World Memory Links Content At Op Try Input Names Made exactOp answer_step waved
  put_ne op waiting Store Waiting)
open Graupel.Proof.Two.Whole.Wide.Tokens.Ground (Firm Left Sim Tested firm_opened keeps_open keeps_seal look_opened seen_eq later_put
  leaves_any)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters)
open Graupel.LastMessage (Does sideOk onLeft)
open Graupel.Release.Marks (yields_steerAt)
attribute [local irreducible] Signer.least bestOffset offsetPoint firstGood
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}

/-! ## What a request does to the memory and the list of points -/
section
variable {R : Rosters S} {N : Links S}
/-- A request that picks a challenge notes a point. -/
def Wrote : (x : Tokens.Call C S) → Memory S → x.Reply → List (Picked S) → Prop
  | .steer n i y, m, some (some _), l => ∀ a W, m.tries n i = .opened a W → ∃ z, (W, y, i, z) ∈ l
  | _, _, _, _ => True
variable (R N) in
theorem answering_step (g : Bytes → Out) (pk : PK) {T : Up.Table E} (e : T.pk.encode = pk.encode) (x : Tokens.Call C S) (m) :
    Does (sideOk (exactOp g pk)) (onLeft (Made x m))
      (fun r => Whole.Wide.Tokens.Step R N (muOf g pk) x m r.1.1 r.1.2 ∧ Wrote x m r.1.1 r.2) (answering R N T x m) := by
  cases x
  case steer n i y =>
    have ask (z : Op C S) (h : Made (.steer n i y) m z) :
      Does (sideOk (exactOp g pk)) (onLeft (Made (.steer n i y) m)) (fun _ => True) (op z) := .ask h
    simp only [answering]; split
    swap; · exact ⟨.inl ⟨rfl, rfl⟩, trivial⟩
    next a W t =>
    refine Does.then (.over (.each fun k => by split_ifs; exacts [ask _ trivial, trivial]) fun _ => trivial) fun
      | none => ⟨.inl ⟨rfl, rfl⟩, trivial⟩
      | some _ => Does.map (P := fun o => o.1.isSome → o.2.isSome) (Does.then (.each fun _ => ask _ trivial) fun _ =>
          .over (.each fun _ => .over (ask _ trivial) fun _ => trivial) fun c => by cases firstGood c <;> simp) ?_
    rintro ⟨_ | o, z⟩ u
    · exact ⟨.inr ⟨_, _, _, t, rfl, rfl⟩, trivial⟩
    obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 (u rfl)
    exact ⟨.inr ⟨_, _, _, t, rfl, rfl⟩, fun _ _ t' => by cases t.symm.trans t'; exact ⟨z, .head _⟩⟩
  all_goals exact (answer_step R N g pk e _ m).map fun _ u => ⟨u.2, trivial⟩
/-- The data of round R1 and the openers of a try that has picked its challenge and sent no lock. -/
def steered : Try S → Option (Content S × Up.Seeds) | .steered _ W x _ | .told _ W x _ => some (W, x) | _ => none
/-- Each such try has a noted point. -/
def Noted (m : Memory S) (l : List (Picked S)) : Prop := ∀ n i W x, steered (m.tries n i) = some (W, x) → ∃ z, (W, x, i, z) ∈ l
variable {μ : Bytes → Bytes} {x : Tokens.Call C S} {m m' : Memory S} {r : x.Reply}
theorem waved_tries (n j) (W : Content S) (msg k i) :
    (waved m n j W msg).tries k i = m.tries k i ∨ ∃ a, (waved m n j W msg).tries k i = .marked a W msg := by
  by_cases u : k = n
  swap; · exact .inl (congrFun (update_of_ne u ..) i)
  subst u
  simp only [waved, update_self]
  split
  · next e => split_ifs; exacts [.inr ⟨_, rfl⟩, .inl e.symm]
  · exact .inl rfl
theorem Noted.next {l l'} (h : Noted m l) (step : Whole.Wide.Tokens.Step R N μ x m r m') (wrote : Wrote x m r l') :
    Noted m' (l' ++ l) := by
  have old : Noted m (l' ++ l) := fun n i W y e => (h n i W y e).imp fun _ => List.mem_append_right _
  have put {n i t} (at' : ∀ W y, steered t = some (W, y) → ∃ z, (W, y, i, z) ∈ l' ++ l) : Noted (m.put n i t) (l' ++ l) :=
    fun n' i' W y e => by
      by_cases u : n' = n ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := u; rw [Whole.Wide.Tokens.put_same] at e; exact at' W y e
      · rw [put_ne t u] at e; exact old _ _ _ _ e
  cases x with
  | ora z => exact (step : m' = m) ▸ old
  | pass y => obtain ⟨e, rfl⟩ := step; exact old
  | b1 j U u => obtain ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩ := step <;> exact old
  | b2 n L => obtain rfl | ⟨_, _, _, -, rfl⟩ := step <;> exact old
  | b3 n L => obtain rfl | ⟨_, _, _, _, _, -, rfl⟩ := step <;> exact old
  | bind n k I => obtain rfl | ⟨_, _, _, _, _, _, -, -, rfl⟩ := step <;> exact old
  | b4 n i => obtain rfl | ⟨_, _, _, _, -, -, -, -, rfl⟩ := step; exacts [old, put nofun]
  | ready n y => obtain ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ := step <;> exact old
  | w1 n I D msg =>
    obtain ⟨-, rfl⟩ | ⟨j, B, y, -, -, -, rfl⟩ := step
    · exact old
    intro k i W y e
    obtain u | ⟨_, u⟩ := waved_tries (m := m) n j _ msg k i <;> rw [u] at e
    exacts [old _ _ _ _ e, nomatch e]
  | opens n i => obtain rfl | ⟨_, _, _, -, rfl⟩ := step; exacts [old, put nofun]
  | steer n i y =>
    obtain ⟨-, rfl⟩ | ⟨a, W, o, t, rfl, rfl⟩ := step
    · exact old
    cases o
    · exact put nofun
    · exact put fun _ _ e => by cases e; exact (wrote a W t).imp fun _ => List.mem_append_left _
  | tell n i =>
    obtain rfl | ⟨a, W, y, o, e, rfl⟩ := step
    exacts [old, put fun _ _ q => old n i _ _ (by rw [e]; exact q)]
  | close n i ls => obtain ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩ := step; exacts [old, put nofun]
  | respond n i y => obtain ⟨-, rfl⟩ | ⟨_, _, _, _, _, -, -, rfl⟩ := step; exacts [old, put nofun]
end

/-! ## The point that the commitments give -/
variable {G : Ground C S} {ℓ ℓ' ℓ'' : Commit.State (seals C E)} {s : Memory S} {w : World C S} {W : Content S} {a : At S}
  {i : Fin 56} {z : Bytes}
variable (G) in
/-- In the state ℓ, the listed commitments give the point z for attempt i on the data W, and no later step changes that. -/
def Spots (ℓ : Commit.State (seals C E)) (W : Content S) (i : Fin 56) (z : Bytes) : Prop :=
  (∀ k ∈ W.hon G.R, Firm ℓ (.w (W.rid G.N) i k) (((W.reply i).2 k).getD 0)) ∧ Release.Marks.spotOf G.top G.T.A W.mu (Graupel.widen
    (Whole.drop #W.task.set) ((W.reply i).1 - ∑ k ∈ W.task.set, (G.seen ℓ W.task (.w (W.rid G.N) i) (W.reply i).2 k).2)) = some z
theorem Spots.keeps (h : Spots G ℓ W i z) (g : G.Keeps ℓ ℓ') : Spots G ℓ' W i z :=
  ⟨fun k m => (g.firm _ _ (h.1 k m)).1, by
    rw [sum_congr rfl fun k m => by rw [g.seen fun b => h.1 k (mem_sdiff.2 ⟨m, b⟩)]]; exact h.2⟩
variable (G) in
/-- No honest party opened a commitment in the name of a corrupt member. -/
def Clean (ℓ : Commit.State (seals C E)) (W : Content S) (i : Fin 56) : Prop :=
  ∀ k ∈ G.R.bad W.task.target, ∀ h y, ℓ.stage h ≠ .opened (.w (W.rid G.N) i k) y
/-- The last opening fixes the point that the sum of the shares gives. -/
theorem moment_spots (v : G.Inv s w) {h c n m} {y : Vec 6 Fq} (e : w.lots.stage h = .sealed (.w (W.rid G.N) a.i a.party) c)
    (own : (W.reply a.i).2 a.party = some c) (mem : a.party ∈ W.hon G.R) (clean : Clean G w.lots W a.i)
    (mu : W.mu = muOf (hashOf G.top) G.T.pk m)
    (one : ∀ k ∈ ((Input.w W.toFixed a.i).hon G.R).erase a.party, w.content W.toFixed a.i k = some W)
    (spot : spotAt G.top G.κ.table (G.moment w a W m (w.body h).2) y = some z) :
    Spots G (w.lots.openAt h (.w (W.rid G.N) a.i a.party)
      (c, G.written w a W h ((y, 0) + w.rest G.R (.w W.toFixed a.i) a.party)) n) W a.i z := by
  generalize hx : G.written w a W h _ = x
  have k := keeps_open (G := G) e x n
  have ap := v.sealed.apart.openAt e x n
  have mine : (w.lots.openAt h (.w (W.rid G.N) a.i a.party) (c, x) n).stage h =
    .opened (.w (W.rid G.N) a.i a.party) (c, x) := by simp [Commit.State.openAt]
  have old (j) (u : j ∈ W.task.set.erase a.party) (b : j ∉ G.R.bad W.task.target) :
      Firm w.lots (.w (W.rid G.N) a.i j) (((W.reply a.i).2 j).getD 0) := by
    obtain ⟨-, -, -, _, _, _, h1, h2⟩ := v.padded.content _ _ _ _ (one j (mem_erase.2 ⟨ne_of_mem_erase u,
      mem_sdiff.2 ⟨mem_of_mem_erase u, b⟩⟩))
    rw [h1]; exact firm_opened v.sealed.apart h2
  refine ⟨fun j u => ?_, Eq.trans ?_ spot⟩
  · by_cases t : j = a.party
    · rw [t, own]; exact firm_opened ap mine
    · exact (k.firm _ _ (old j (mem_erase.2 ⟨t, (mem_sdiff.1 u).1⟩) (mem_sdiff.1 u).2)).1
  · simp only [spotAt, Up.Tokens.Moment.rounded, Ground.moment, if_pos one, Option.bind_some, mu]
    refine congrArg (Release.Marks.spotOf G.top G.T.A _) (congrArg (Graupel.widen _) ?_)
    have turn {A : Type} [AddCommGroup A] (s b e t : A) : s - (b - e + t) = e + (s - t - b) := by abel
    have cut : x.2 = (w.body h).2 - roundCoarse (Whole.drop #W.task.set) (y + (w.rest G.R (.w W.toFixed a.i) a.party +
        a.toward ((Input.w W.toFixed a.i).name G.N)).1) := by rw [← hx, Ground.written, add_assoc, Prod.fst_add, Prod.snd_sub]
    rw [← add_sum_erase _ _ (mem_sdiff.1 mem).1, Ground.seen, if_neg (mem_sdiff.1 mem).2, own, Option.getD_some, ← turn, ← cut]
    refine congrArg₂ (fun (s : Dig × Rounded) t => _ - (s.2 + t)) (look_opened ap mine) (sum_congr rfl fun j u => ?_)
    rw [k.seen (old j u), seen_eq (clean j), if_pos u]
/-- A request keeps the invariant, and the commitments give each point that it notes. -/
theorem sim_answering (nm : Names) (v : G.Inv s w) (x) : G.Sim w (answering G.R G.N G.T x s) fun y w' =>
    (G.Alive y.1.2 w' → G.Inv y.1.2 w') ∧ ∀ n ∈ y.2, Spots G w'.lots n.1 n.2.2.1 n.2.2.2 := by
  cases x
  case steer r i x =>
    rw [answering]; split
    swap; · exact .pure ⟨fun _ => v, nofun⟩
    next a W T =>
    refine (Ground.sim_tested v _ _ _ _).bind ?_
    rintro (_ | y) w ⟨v, t⟩
    · exact .pure ⟨fun _ => v, nofun⟩
    refine (Sim.reads fun _ _ a => yields_steerAt a _ _ _).map ?_
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨h1, h2, sh⟩ := show G.Trying s _ r i (.opened a W) from T ▸ v.ran.tries r i
    obtain ⟨_, u⟩ := sh.2.2
    have firm := fun k (m : k ∈ W.hon G.R) => (t _ rfl k (mem_sdiff.1 m).1).1
    have sum : ∑ k ∈ W.task.set, (G.seen _ W.task (.w (W.rid G.N) i) (W.reply i).2 k).2 = ∑ k ∈ W.task.set, (y k).2 :=
      sum_congr rfl fun k m => by rw [seen_eq (v.clean_w nm (v.alive.1 _ (h2 ▸ (v.padded.sent _ _ _ _ u).1))), ← (t _ rfl k m).2]
    refine ⟨fun al => ?_, fun n m => ?_⟩
    swap
    · obtain ⟨z, q, rfl⟩ := List.mem_map.1 m
      exact ⟨firm, sum ▸ Option.mem_toList.1 q⟩
    have st : G.Steers _ W i (steerOf G.top G.T.A W.mu
      (Graupel.widen (Whole.drop #W.task.set) ((W.reply i).1 - ∑ k ∈ W.task.set, (y k).2))) := ⟨firm, by rw [sum]⟩
    dsimp only at al ⊢
    generalize steerOf G.top G.T.A W.mu _ = o at st al ⊢
    have m := later_put (s := s) (r := r) (i := i) (y := o.elim .over (.steered a W x)) (by cases o <;> simp [T, Try.rank])
    refine v.memory m al (v.ran.put (.self m) ?_ (fun _ _ e => by cases o <;> cases e) rfl nofun)
    cases o; exacts [trivial, ⟨h1, h2, sh, st⟩]
  all_goals exact (Ground.kept nm v _).map fun _ _ p => ⟨p, nofun⟩

/-! ## What each run of the game above keeps -/
variable (G) in
/-- Unless two commitments clash, the streams that are fixed stay. -/
def Steady (ℓ ℓ' : Commit.State (seals C E)) : Prop := (ℓ.clash → ℓ'.clash) ∧ (¬ ℓ'.clash → Commit.Apart ℓ → G.Keeps ℓ ℓ' ∧ Commit.Apart ℓ')
theorem Steady.refl : Steady G ℓ ℓ := ⟨id, fun _ a => ⟨.refl, a⟩⟩
theorem Steady.trans (h : Steady G ℓ ℓ') (h' : Steady G ℓ' ℓ'') : Steady G ℓ ℓ'' := ⟨h'.1 ∘ h.1, fun n a =>
  let ⟨p, b⟩ := h.2 (mt h'.1 n) a; let ⟨q, c⟩ := h'.2 n b
  ⟨⟨fun _ _ _ e => q.opened _ _ _ (p.opened _ _ _ e), fun _ _ f => let u := p.firm _ _ f
    ⟨(q.firm _ _ u.1).1, (q.firm _ _ u.1).2.trans u.2⟩⟩, c⟩⟩
theorem waiting_steady (s1 T) (x : Op C S) (t : Store S × Waiting C S) :
    Leaves (fun r => Steady G t.2.1 r.2.2.1) (waiting G.R G.N s1 T x t) := by
  have lot (h st b) : Leaves (fun r => Steady G t.2.1 r.2) (t.2.1.lot (unif Dig) h st b : Whole.Wide.Tokens.Middle C S _) := by
    by_cases ok : t.2.1.stage h = .new ∧ (seals C E).kind st = h.1
    · rw [lot_new ok.1 ok.2]
      exact fun _ _ => ⟨fun c => by simp [Commit.State.sealAt, c], fun n a => keeps_seal a ok.1 n⟩
    · rw [lot_no ok]; exact .refl
  have opens (h y) : Leaves (fun r => Steady G t.2.1 r.2) (t.2.1.opens h y : Whole.Wide.Tokens.Middle C S _) := by
    by_cases e : ∃ st c, t.2.1.stage h = .sealed st c
    · obtain ⟨st, c, e⟩ := e
      rw [opens_sealed e]; exact fun n => ⟨id, fun _ a => ⟨keeps_open e y n, a.openAt e y n⟩⟩
    · rw [opens_no fun st c u => e ⟨st, c, u⟩]; exact .refl
  rcases x with (z | c) | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | ⟨st, c, n⟩ | ⟨a, B⟩ | ⟨a, W, m⟩ | _ | _ | _ | _ <;> simp only [waiting]
  any_goals exact Commit.leaves_map _ fun _ => .refl
  · generalize Option.filter _ _ = o
    cases o; exacts [.refl, Commit.leaves_then (lot ..) fun _ => id]
  · cases handle (C := C) (E := E) none r
    exacts [.refl, Commit.leaves_bind (Commit.leaves_true _) fun _ _ => Commit.leaves_then (opens ..) fun _ => id]
  · have named (b) : Steady G t.2.1 { t.2.1 with named := (st, c) :: t.2.1.named, stray := b } :=
      ⟨id, fun _ a => ⟨Tested.keeps (st := st) (c := c) (y := none) ⟨rfl, rfl, rfl, rfl, nofun⟩, a⟩⟩
    refine Commit.leaves_then (P := fun r => Steady G t.2.1 r.2) ?_ fun _ => id
    unfold Commit.State.test; split_ifs
    exacts [named _, Commit.leaves_map _ fun _ => named _]
  · cases a.handle (C := C); exacts [.refl, Commit.leaves_then (lot ..) fun _ => id]
  · rcases a.handle (C := C) with _ | h
    · exact .refl
    · simp only [Option.elim]; cases t.2.2 h
      exacts [.refl, Commit.leaves_bind (Commit.leaves_true _) fun _ _ => Commit.leaves_then (opens ..) fun _ => id]
  · exact leaves_any _ fun ok => by split_ifs; exacts [Commit.leaves_map _ fun _ => .refl, .refl]
theorem left_keeps {l} (h : Noted s l) (x) (t : Left C S) : ∀ r ∈ (lawWith G.HL (answering G.R G.N G.T x s) t).support,
    Steady G t.1.2.2.1 r.2.1.2.2.1 ∧ Noted r.1.1.2 (r.1.2 ++ l) := fun r m => by
  refine ⟨(kept_law (P := fun u => Steady G t.1.2.2.1 u.1.2.2.1) ?_ (Commit.leaves_true _) t .refl r m).1, ?_⟩
  · rintro (y | e) u k r m
    swap; · exact e.elim
    obtain ⟨q, mq, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact k.trans (kept_law (P := fun _ => True) (P' := fun r => Steady G u.1.2.2.1 r.2.2.2.1) (fun _ _ _ _ _ => trivial)
      (Commit.leaves_then (waiting_steady _ _ y u.1.2) fun _ => id) u.2 trivial q mq).2
  refine (fun u => h.next u.1 u.2) (Does.support (h := G.HL) ?_
    (answering_step G.R G.N (hashOf G.top) G.T.pk rfl x s) t r m)
  rintro (y | e) u r m
  swap; · exact e.elim
  rcases y with (z | c) | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try trivial
  have e : G.HL (.inl (.ora (.inl z))) u = .pure (G.top z, u) := Sign.Once.pmf_ext fun F =>
    ((val_call G.HL (Sum.inl (Op.ora (.inl z))) (fun a t => F (a, t)) u).symm.trans (G.reads_left ..)).trans (avg_pure ..).symm
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e ▸ m)
  rcases z with (((y | _) | _) | _) | _ <;> try trivial
  exact fun _ => rfl
end Graupel.Turns.Keys.Strong.Tokens.Agrees
