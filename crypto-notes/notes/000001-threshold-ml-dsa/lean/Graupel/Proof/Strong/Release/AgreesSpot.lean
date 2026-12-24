import Graupel.Proof.Strong.Release.Guard
import Graupel.Proof.TwoWholeWideJoinTop
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Up
/-! # Graupel: the commitments fix the point of an attempt -/
noncomputable section
namespace Graupel.Release.Marks.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Ground (Firm Left Shown Sim Tested firm_opened keeps_open keeps_seal look_opened seen_eq later_put)
open Graupel.LastMessage (Does)
attribute [local irreducible] Signer.least bestOffset offsetPoint firstGood
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {G : Ground C S} {ℓ ℓ' ℓ'' : Commit.State (seals C E)}
  {s : Memory S} {w : World C S} {W : Content S} {a : At S} {i : Fin 56} {z : Bytes}

variable (G) in
/-- In the state ℓ, the listed commitments give the point z for attempt i on the data W, and no later step changes that. -/
def Spots (ℓ : Commit.State (seals C E)) (W : Content S) (i : Fin 56) (z : Bytes) : Prop :=
  (∀ k ∈ W.hon G.R, Firm ℓ (.w (W.rid G.N) i k) (((W.reply i).2 k).getD 0)) ∧ spotOf G.top G.T.A W.mu
    ((W.reply i).1 - ∑ k ∈ W.task.set, (G.seen ℓ W.task (.w (W.rid G.N) i) (W.reply i).2 k).2) = some z
theorem Spots.keeps (h : Spots G ℓ W i z) (g : G.Keeps ℓ ℓ') : Spots G ℓ' W i z :=
  ⟨fun k m => (g.firm _ _ (h.1 k m)).1, by
    rw [sum_congr rfl fun k m => by rw [g.seen fun b => h.1 k (mem_sdiff.2 ⟨m, b⟩)]]; exact h.2⟩
variable (G) in
/-- No honest party opened a commitment in the name of a corrupt signer. -/
def Clean (ℓ : Commit.State (seals C E)) (W : Content S) (i : Fin 56) : Prop :=
  ∀ k ∈ G.R.bad W.task.target, ∀ h y, ℓ.stage h ≠ .opened (.w (W.rid G.N) i k) y
/-- The last opening fixes the point that the sum of the shares gives. -/
theorem moment_spots (v : G.Inv s w) {h c n m} {y : Vec 6 Fq} (e : w.lots.stage h = .sealed (.w (W.rid G.N) a.i a.party) c)
    (own : (W.reply a.i).2 a.party = some c) (mem : a.party ∈ W.hon G.R) (clean : Clean G w.lots W a.i)
    (mu : W.mu = Hops.Core.muOf (hashOf G.top) G.T.pk m)
    (one : ∀ k ∈ ((Whole.Wide.Input.w W.toFixed a.i).hon G.R).erase a.party, w.content W.toFixed a.i k = some W)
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
  · simp only [spotAt, Ground.moment, if_pos one, Option.bind_some, mu]
    refine congrArg (spotOf G.top G.T.A _) ?_
    have turn {A : Type} [AddCommGroup A] (s b e t : A) : s - (b - e + t) = e + (s - t - b) := by abel
    have low : x.2 = (w.body h).2 - roundTo 14 (y + (w.rest G.R (.w W.toFixed a.i) a.party +
        a.toward ((Whole.Wide.Input.w W.toFixed a.i).name G.N)).1) := by rw [← hx, Ground.written, add_assoc, Prod.fst_add, Prod.snd_sub]
    rw [← add_sum_erase _ _ (mem_sdiff.1 mem).1, Ground.seen, if_neg (mem_sdiff.1 mem).2, own, Option.getD_some, ← turn, ← low]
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
    have st : G.Steers _ W i (steerOf G.top G.T.A W.mu ((W.reply i).1 - ∑ k ∈ W.task.set, (y k).2)) := ⟨firm, by rw [sum]⟩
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
theorem waiting_steady (T) (x : Op C S) (t : Store S × Waiting C S) :
    Leaves (fun r => Steady G t.2.1 r.2.2.1) (waiting G.R G.N T x t) := by
  have lot (h st b) : Leaves (fun r => Steady G t.2.1 r.2) (t.2.1.lot (unif Dig) h st b : Middle C S _) := by
    by_cases ok : t.2.1.stage h = .new ∧ (seals C E).kind st = h.1
    · rw [lot_new ok.1 ok.2]
      exact fun _ _ => ⟨fun c => by simp [Commit.State.sealAt, c], fun n a => keeps_seal a ok.1 n⟩
    · rw [lot_no ok]; exact .refl
  have opens (h y) : Leaves (fun r => Steady G t.2.1 r.2) (t.2.1.opens h y : Middle C S _) := by
    by_cases e : ∃ st c, t.2.1.stage h = .sealed st c
    · obtain ⟨st, c, e⟩ := e
      rw [opens_sealed e]; exact fun n => ⟨id, fun _ a => ⟨keeps_open e y n, a.openAt e y n⟩⟩
    · rw [opens_no fun st c u => e ⟨st, c, u⟩]; exact .refl
  rcases x with (z | c) | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | ⟨st, c, n⟩ | ⟨a, B⟩ | ⟨a, W, m⟩ | _ | _ | _ <;> simp only [waiting]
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
theorem left_keeps {l} (h : Noted s l) (x) (t : Left C S) : ∀ r ∈ (lawWith G.HL (answering G.R G.N G.T x s) t).support,
    Steady G t.1.2.2.1 r.2.1.2.2.1 ∧ Noted r.1.1.2 (r.1.2 ++ l) := fun r m => by
  refine ⟨(kept_law (P := fun u => Steady G t.1.2.2.1 u.1.2.2.1) ?_ (Commit.leaves_true _) t .refl r m).1, ?_⟩
  · rintro (y | e) u k r m
    swap; · exact e.elim
    obtain ⟨q, mq, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact k.trans (kept_law (P := fun _ => True) (P' := fun r => Steady G u.1.2.2.1 r.2.2.2.1) (fun _ _ _ _ _ => trivial)
      (Commit.leaves_then (waiting_steady _ y u.1.2) fun _ => id) u.2 trivial q mq).2
  refine (fun u => h.next u.1 u.2) (Does.support (h := G.HL) ?_
    (answering_step G.R G.N (hashOf G.top) G.T.pk rfl x s) t r m)
  rintro (y | e) u r m
  swap; · exact e.elim
  rcases y with (z | c) | _ | _ | _ | _ | _ | _ | _ | _ <;> try trivial
  have e : G.HL (.inl (.ora (.inl z))) u = .pure (G.top z, u) := Sign.Once.pmf_ext fun F =>
    ((val_call G.HL (Sum.inl (Op.ora (.inl z))) (fun a t => F (a, t)) u).symm.trans (G.reads_left ..)).trans (avg_pure ..).symm
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e ▸ m)
  rcases z with (((y | _) | _) | _) | _ <;> try trivial
  exact fun _ => rfl
end Graupel.Release.Marks.Above
