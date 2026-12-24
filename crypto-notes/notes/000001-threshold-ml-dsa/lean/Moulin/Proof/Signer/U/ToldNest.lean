import Moulin.Proof.Chain.DitherCore
import Moulin.Proof.Chain.DitherEval
import Moulin.Proof.Chain.OneHold
import Moulin.Proof.Chain.SetLayer
import Moulin.Proof.Chain.TopBuilt
import Moulin.Proof.Signer.U.Plan
open Common Common.Hop Shared.Gauss Moulin.Proof.OneKey
noncomputable section
namespace Moulin.Proof.Firm
namespace Told
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Common (Nothing Game)
open Moulin.Proof.OneKey (fixed_second' lazy_second)
open Moulin.Proof.Chain.Dither (rd muOf pickOf fixed_digest fixed_steer)
open Moulin.Proof.Chain.Dither.OnCore (run run_f)
open scoped ENNReal
attribute [local irreducible] least moved first
variable {α : Type} (C : Caps) (m : Mode)

def jfirst : Mat → Up (Mat × Book) := judge.first
def jhost : (x : Proof.Chain.Ask) → Book → Up (x.Reply × Book) := judge.host
def jlast : Claim → Book → Up Bool := judge.last
abbrev two : (z : Empty ⊕ Bytes) → PMF (Two Nothing (fun _ => Out) z) := laws (fun e => e.elim) fun _ => unif Out
abbrev Tables := (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z
abbrev low (G : Tables) : Bytes → Out := fun y => G (.inr y)
variable (G : Tables)
theorem below_ask (x : Proof.Chain.Ask) (k : x.Reply → Up α) (σ : Pair × State) :
    fixed G ((Prog.ask (.inl x) k : Up α).serve (Hop.under Nothing (host C m)) σ) =
      (run C m (low G) x σ).bind fun r => fixed G ((k r.1).serve (Hop.under Nothing (host C m)) r.2) :=
  (fixed_bind G (second (host C m x σ)) _).trans (congrArg (PMF.bind · _) (fixed_second' ..))
theorem serve_ask (p : Common.P α) (σ : Pair × State) : fixed G ((p.via ask).serve (Hop.under Nothing (host C m)) σ) =
    (fixed (rd (low G) σ.2.set) p).map (·, σ) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, σ) a).symm
  | draw q k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih => exact (below_ask C m G (.f y) (fun v => (k v).via ask) σ).trans (by rw [run_f, PMF.pure_bind]; exact ih _)
theorem serve_digest (pk msg) (σ : Pair × State) : fixed G ((digest ask pk msg).serve (Hop.under Nothing (host C m)) σ) =
    PMF.pure (muOf (low G) pk msg σ.2.set, σ) := by
  rw [← Listed.via_digest, serve_ask]
  exact (congrArg _ (fixed_digest (rd (low G) σ.2.set) pk msg fun _ => none)).trans (PMF.pure_map ..)
theorem serve_steer (r A mu wt) (σ : Pair × State) : fixed G ((pickOffset r ask A mu wt).serve (Hop.under Nothing (host C m)) σ) =
    PMF.pure (pickOf (low G) r A σ.2.set mu wt, σ) := by
  rw [← SetAt.via_steer, serve_ask]
  exact (congrArg _ (fixed_steer (rd (low G) σ.2.set) r A (fun _ => none) mu wt)).trans (PMF.pure_map ..)
def book (g : Bytes → Out) (set set' : Cover) : (x : Proof.Chain.Ask) → x.Reply → Book → Book
  | .opens cls rho, some T, b => { b with named := some (cls, ⟨rho, b.A, high T⟩, T) }
  | .use (.commit no i msg aw sh), some w, b => match b.named with
    | some (cls, pk, _) => let mu := muOf g pk msg set
      { b with picks := ((pickOf g cls.row b.A set' mu (digits w aw sh)).map fun p =>
        ((no, i), picked b.A mu (digits w aw sh) p)).toList ++ b.picks }
    | none => b
  | .use (.release no i), some _, b => { b with done := (no, i) :: b.done }
  | _, _, b => b
attribute [local irreducible] pickOffset digest
theorem nest_eq (x : Proof.Chain.Ask) (b : Book) (σ : Pair × State) :
    fixed G (Law.nest jhost (Hop.under Nothing (host C m)) x (b, σ)) =
      (run C m (low G) x σ).map fun r => (r.1, book (low G) σ.2.set r.2.2.set x r.1 b, r.2) := by
  have plain (x : Proof.Chain.Ask) (k : x.Reply → Up (x.Reply × Book)) (e : jhost x b = .ask (.inl x) k)
      (h : ∀ v set', k v = .ret (v, book (low G) σ.2.set set' x v b)) :
      fixed G (Law.nest jhost (Hop.under Nothing (host C m)) x (b, σ)) =
      (run C m (low G) x σ).map fun r => (r.1, book (low G) σ.2.set r.2.2.set x r.1 b, r.2) := by
    rw [Law.nest, fixed_map]; dsimp only
    rw [e, below_ask, PMF.map_bind]
    exact congrArg _ (funext fun r => by rw [h r.1 r.2.2.set]; exact PMF.pure_map ..)
  rcases x with y | ⟨cls, rho⟩ | (⟨no, a⟩ | ⟨no, i, msg, aw, sh⟩ | ⟨no, i, c⟩ | ⟨no, i⟩)
  · exact plain _ _ rfl fun _ _ => rfl
  · exact plain _ _ rfl fun v _ => by cases v <;> rfl
  · exact plain _ _ rfl fun v _ => by cases v <;> rfl
  · obtain ⟨A, _ | ⟨cls, pk, T⟩, picks, done⟩ := b
    · exact plain _ _ rfl fun v _ => by cases v <;> rfl
    rw [Law.nest, fixed_map]
    refine (congrArg (fun p => PMF.map _ (fixed G p)) (Law.serve_bind ..)).trans ?_
    refine (congrArg (PMF.map _) (fixed_bind G _ _)).trans ?_
    rw [serve_digest, PMF.pure_bind]; dsimp only
    rw [below_ask, PMF.map_bind]
    refine congrArg _ (funext fun ⟨v, σ'⟩ => ?_)
    cases v with
    | none => exact PMF.pure_map ..
    | some w =>
      dsimp only
      rw [serve_map, fixed_map, serve_steer, PMF.pure_map, PMF.pure_map]; rfl
  · exact plain _ _ rfl fun v _ => by cases v <;> rfl
  · exact plain _ _ rfl fun v _ => by cases v <;> rfl
theorem via_spots {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (pk f) : (spots call pk f : Common.P _).via H = spots H pk f := by
  simp only [spots, point, verify, recompute, Hop.via_bind, Hop.via_pure, Listed.via_digest, via_call]
def spotted (h : Bytes → Out) (pk : PK) (o : Claim) : PMF (Option (Bytes × Bool)) :=
  fixed h (o.1.elim (pure none) (spots call pk) : Common.P _)
theorem spotted_none (h pk l) : spotted h pk (none, l) = PMF.pure none := rfl
theorem fixed_both (g : Bytes → Out) (set pk o) : fixed g (both set pk o) = spotted (rd g set) pk o := by
  obtain ⟨_ | f, l⟩ := o
  · rfl
  · exact (congrArg _ (via_spots (Proof.Chain.read set) pk f).symm).trans (fixed_via' g _ (Dither.fixed_read g set) _)
theorem pure_ind {u v : Bool} (k : u = true → v = true) : (PMF.pure u : PMF Bool) true ≤ indB v := by
  cases u <;> cases v <;> simp [indB] at k ⊢
def Said (o : Claim) (b : Book) (T : Vec 6 Fq) (x : Option (Bytes × Bool)) : Prop :=
  (∃ y ∈ x, (∀ e ∈ b.picks, e.2 = y.1 → e.1 ∉ b.done) ∨ y.2) ∨ ∃ g ∈ o.2, Finds b.A T g
def closing (good : Bool) (g : Bytes → Out) (o : Claim) (t : Book × Pair × State) : ℝ≥0∞ := t.1.named.elim 0 fun n =>
  avg (spotted (rd g t.2.2.set) n.2.1 o) fun x => indB (decide (Said o t.1 n.2.2 x) && t.2.2.named.isSome && decide (Guard good t.2))
theorem last_eq (good : Bool) (o : Claim) (t : Book × Pair × State) :
    fixed G ((jlast o t.1).serve (Hop.under Nothing (host C m)) t.2 >>= fun r =>
      second (pure (r.1 && r.2.2.named.isSome && decide (Guard good r.2)) : Common.P Bool)) true = closing good (low G) o t := by
  obtain ⟨⟨A, _ | n, picks, done⟩, σ⟩ := t
  · exact PMF.pure_apply_of_ne false true (by decide)
  have e : (o.1.elim (pure none) (spots ask n.2.1) : Up _) = (o.1.elim (pure none) (spots call n.2.1) : Common.P _).via ask := by
    cases o.1; exacts [rfl, (via_spots ..).symm]
  rw [fixed_bind, bind_true]
  refine (congrArg (fun p => avg (fixed G p) _) (Law.serve_bind ..)).trans ?_
  refine (congrArg (avg · _) (fixed_bind G _ _)).trans ?_
  rw [e, serve_ask, avg_bind', avg_map]
  refine congrArg _ (funext fun x => (avg_pure ..).trans ?_)
  refine ((avg_true _).symm.trans (avg_pure _ indB)).trans ?_
  exact congrArg (fun b => indB (b && σ.2.named.isSome && decide (Guard good σ))) (decide_eq_decide.2 Iff.rfl)
def joined (good : Bool) : Game Mat Proof.Chain.Ask.Reply Claim := .on two
  (second start >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (jfirst y.1).serve (Hop.under Nothing (host C m)) y.2)
  (Law.nest jhost (Hop.under Nothing (host C m))) fun o t => (jlast o t.1).serve (Hop.under Nothing (host C m)) t.2 >>= fun r =>
    second (pure (r.1 && r.2.2.named.isSome && decide (Guard good r.2)) : Common.P Bool)
theorem joined_eq (good B) : (told C m good).chance (judge.run B) = (joined C m good).chance B := comp_on ..
theorem second_eq (T : Tools) {σ : Type} (f : Common.P (Mat × σ)) (h : (x : Proof.Chain.Ask) → σ → Common.P (x.Reply × σ)) (l : Claim → σ → Common.P Bool) (B) :
    (Game.on two (second f) (fun x s => second (h x s)) fun a s => second (l a s)).chance B =
      (Game.on (fun _ : Bytes => unif Out) f h l).chance B := on_via _ (lazy_second T _ _) f h l B
theorem first_eq : fixed G (second start >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (jfirst y.1).serve (Hop.under Nothing (host C m)) y.2) =
    (fixed (low G) start).map fun y => (y.1, (⟨y.1, none, [], []⟩ : Book), y.2) := by
  rw [fixed_bind, fixed_second']; rfl
theorem start_support {g : Bytes → Out} {y} (h : y ∈ (fixed g start).support) : ∃ s, y.2 = (s, State.start y.1 (image y.1 s)) := by
  simp only [start, fixed_bind, fixed_sample', fixed_pure, PMF.mem_support_bind_iff] at h
  obtain ⟨A, -, s, -, h⟩ := h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  exact ⟨s, rfl⟩

theorem calls_spots {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1) (pk f) :
    Law.Calls c (spots H pk f) 14 := by
  have one (s) : Law.Calls c (point H pk f.1 s) 7 := calls_add (n := 4) (m := 3)
    (calls_add (n := 3) (m := 1) (Core.calls_recompute h ..) fun ⟨_, _, _⟩ => calls_add (m := 0) (h _) fun _ => trivial)
    fun _ => calls_add (m := 0) (Core.calls_recompute h ..) fun _ => trivial
  exact calls_add (n := 7) (m := 7) (one _) fun _ => calls_add (m := 0) (one _) fun _ => trivial
def forward (_ : Unit) : (x : Proof.Chain.Ask) → Up x.Reply | .f y => ask y | .opens .. => pure none | .use _ => pure none
end Told
open Shared.Games Common Moulin.Proof.Chain Moulin.Proof.Firm.Told in
theorem counts : Counts := by
  have one (y : Bytes) : Law.Calls (onBelow Ask.isOra) (ask y) 1 := calls_one _
  refine ⟨⟨forward, fun s x h => ?_, fun t x k h => ?_⟩, fun _ => trivial, fun x b h _ => spends_any ?_, fun o b _ => ?_⟩
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_below rfl le_rfl | cases h
  · rcases x with y | ⟨cls, rho⟩ | (⟨no, a⟩ | ⟨no, i, msg, aw, sh⟩ | ⟨no, i, c⟩ | ⟨no, i⟩)
    · exact (h rfl).elim
    · exact ⟨Nat.zero_le _, fun v => by cases v <;> trivial⟩
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · obtain ⟨A, _ | ⟨cls, pk, T⟩, picks, done⟩ := b
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · exact calls_add (n := 2) (m := 32) (calls_digest one ..) fun _ => ⟨Nat.zero_le _, fun
          | some _ => Core.calls_map _ (calls_steer one ..)
          | none => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun v => by cases v <;> trivial⟩
  · obtain ⟨A, _ | n, picks, done⟩ := b
    · trivial
    · refine calls_le (n := 14) (m := 0) ?_ (fun _ => trivial) (by omega)
      cases o.1; exacts [trivial, calls_spots one ..]
end Moulin.Proof.Firm
