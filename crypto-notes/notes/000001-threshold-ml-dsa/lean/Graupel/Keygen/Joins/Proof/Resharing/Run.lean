import Graupel.Keygen.Joins.Proof.Resharing.Goals
import Graupel.Keygen.Joins.Proof.Shares
import Graupel.Keygen.Joins.Proof.Staged.Over
import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Reshare.Strong.Witness.Generated
/-! # Resharing after key generation: from single stores to the game with one change -/
noncomputable section
namespace Graupel.Reshare.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Keygen.Links (Trim.Near)
open Graupel.Keygen.Links.Trim (leaves_via)
open Graupel.Keygen.Whole (honest)
open Graupel.Keygen.Links (Tools)
open Tamper (Change Short)
open IdealKeygen (Blind fill)
open IdealKeygen.Seeding (liftKeys liftState)
open AfterKeygen (Rings Phase machines title entries handles relog reevent changed picked)
open Strong (Win)
open Strong.Control.Generated (closing)
attribute [local irreducible] Short
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (Λ : Tools) (c : Count) {α : Type}
  (win : Win E L kem α) (out : α → α)

abbrev routing : Routing Oracles Oracles.Ans := .beside fun z => Oracles.dist (.inr z)
def sound : routing.Sound Oracles.dist := Routing.beside_sound (fun _ => rfl) fun _ => rfl
theorem calm_turn {β : Type} {P : β → Prop} {p : Prog Oracles Oracles.Ans β} (q : Trim.Near (Sum.elim NoHalves fun _ => True) P p) (s u) :
    p.via (sound.τ s u) = p := (Trim.Near.via q (sound.still s u)).trans (via_self p)
/-- The stores with no key of a share, for a key K of each pair of committee 0. -/
def Paired (k : Rings L kem) (K : Party × Party → Key) : Prop :=
  ∀ m j, (k.2 m).held j = if m.1 = 0 then K (min m.2 j, max m.2 j) else (k.2 m).hk
def bared (k : Rings L kem) : Rings L kem := (k.1, fun m => bare (k.2 m))
variable {Λ} in
def named (d : Naming Λ.Hist) : Change := { d.change with handle := Λ.digest d.origin }
variable {F Λ} in
/-- A new party stored under the first handle. -/
def Clash : Ideal.Stage Λ.Hist → Board F → Prop
  | .storing _ d _, b => ∃ x ∈ b.made, F.hash (.inr (.handle x.1 x.2)) = Λ.digest d.origin
  | _, _ => False
variable (s u : Key) (k : Rings L kem) (K : Party × Party → Key) (x₀ : Party → RQ)
abbrev Left := Ideal.Stage Λ.Hist × Board F
abbrev Right := (Turns.Keys.Stage × Finset Party) × Phase (rehashed F)
abbrev drawing := (keys L kem).map (Board.first F C)
def leftHost (b₀ : Board F) (x : Ideal.Call (later F C Λ c win out)) (a : Left F Λ) : Prog Oracles Oracles.Ans (x.Ans × Left F Λ) :=
  (((unover _ routing x).via (undrawn (moving F C Λ c win out) (drawing F C) b₀)).serve
    (Ideal.answer (L.t 0) (L.n 0) (bad C 0) ((moving F C Λ c win out).from b₀) routing.up K) a).via (sound.τ s u)
def rightHost (x : Ideal.Call (later F C Λ c win out)) (b : Right F) : Prog Oracles Oracles.Ans (x.Ans × Right F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (relay F C Λ c win out s u (issued C (bared k)) x b.1).serve
    (AfterKeygen.answer (rehashed F) C c.ideal.test k x₀) b.2
variable {F Λ} in
/-- After the change: machines that run agree up to the seed and the cut keys, and the others wait. -/
structure Tied (κ : Keys) (d : Naming Λ.Hist) (U : Finset Party) (b : Board F) (g : Config (scheme (rehashed F)))
    (l : List (Release.Entry L)) (f : List Digest) : Prop where
  (rings : b.rings = bared k) (stored : b.stored = U) (split : ¬ b.split) (good : U ⊆ honest (L.n 0) (bad C 0))
  events : b.g.log.events = (relog F g.log).events
  pub : g.log.pub = (d.change.table κ.table, k.1)
  live : U.Nonempty → b.g.log.pub = (IdealKeygen.seeded s g.log.pub.1, g.log.pub.2) ∧ b.formed = d.formed (L.n 0) (bad C 0) (liftKeys s κ)
  runs : ∀ m, Runs U m → b.g.state m = lift s m (g.state m) ∧ Fine s m (g.state m).1
  waits : ∀ m, ¬ Runs U m → g.state m = (changed (rehashed F) C (named d) κ x₀ k).state m
  record : (∀ x ∈ (d.formed (L.n 0) (bad C 0) (liftKeys s κ)).key (L.t 0) (L.n 0) (bad C 0), x = ringElement κ.ok) → b.record = l
  made : f = b.made.map fun v => F.hash (.inr (.handle v.1 v.2))
def Seeded (κ : Keys) : Prop := spread κ.table.ρ κ.table.seed = s
inductive Rel : Left F Λ → Right F → Prop
  | choosing (κ) (e : Seeded s κ) : Rel (.choosing (liftKeys s κ), .first F C (bared k)) ((.choosing, ∅), .dealt κ)
  | naming (κ) (e : Seeded s κ) : Rel (.naming (liftKeys s κ), .first F C (bared k)) ((.changing, ∅), .drawn κ)
  | storing (κ d U b g l f) (e : Seeded s κ) (t : Tied C s k x₀ κ d U b g l f) :
      Rel (.storing (liftKeys s κ) d U, b) ((.signing, U), .running ((named d).moved κ) (Λ.digest d.origin) g l f)
variable {F C Λ c win out s u k K x₀}
theorem mem_bad {j : Party} : j ∈ bad C 0 ↔ (0, j) ∈ C := by
  simp only [bad, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨p, e, m⟩ => (Fin.ext e : p = 0) ▸ m, fun m => ⟨0, rfl, m⟩⟩
theorem Tied.log {κ} {d : Naming Λ.Hist} {U} {b : Board F} {g l f} (t : Tied C s k x₀ κ d U b g l f) (n : U.Nonempty) :
    b.g.log = reseeded s (relog F g.log) := by
  obtain ⟨_, _, _, _, ⟨⟨_, _⟩, _⟩, _⟩ := b
  cases t.events; cases (t.live n).1; rfl
/-- A machine that has not run is fine, and it stands for the state that the store gives. -/
theorem fine_first {κ} {d : Naming Λ.Hist} (e : Seeded s κ) {m : Seat L} (h : m.1 = 0 → m.2.val < L.n 0) :
    Fine s m ((changed (rehashed F) C (named d) κ x₀ k).state m).1 := by
  refine ⟨rfl, e, ?_, fun _ => trivial, fun z => ?_⟩
  · unfold places; split_ifs with z; exacts [h z, m.2.2]
  · simp only [changed, machines, cores, if_pos z]
    exact ⟨_, rfl, rfl, rfl, fun _ => trivial, nofun⟩
theorem later_first (pair : Paired k K) {κ} {d : Naming Λ.Hist} {m : Seat L} (z : m.1 ≠ 0) :
    (machines F k.1 (IdealKeygen.seeded s (d.change.table κ.table)) 0 0 m, (bared k).2 m, k.1) =
      lift s m ((changed (rehashed F) C (named d) κ x₀ k).state m) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [changed, machines, cores, lift, liftCore, if_neg z]; rfl
  · refine congrArg (fun h => { k.2 m with held := h }) (funext fun j => Eq.symm ?_)
    rw [places, if_neg z, if_pos j.2]
    exact (if_neg fun p => z p.1).trans ((pair m j).trans (if_neg z))
theorem stored_first (pair : Paired k K) {κ} (e : Seeded s κ) {d : Naming Λ.Hist} {i : Party} (hi : (0, i) ∉ C) :
    let p := (d.stored (L.t 0) (L.n 0) (bad C 0) (liftKeys s κ) K i).secrets
    (machines F k.1 p.table (F.hash (title (some (Λ.digest d.origin)) p.table)) (fun _ => p.share) (0, i),
      { (bared k).2 (0, i) with held := p.keys }, k.1) = lift s (0, i) ((changed (rehashed F) C (named d) κ x₀ k).state (0, i)) := by
  have share : AfterKeygen.shares C (named d) κ x₀ i = d.share (bad C 0) (liftKeys s κ) i := by
    simp only [AfterKeygen.shares, Change.share, named, Naming.change, Naming.share, if_true, liftKeys]
  have name (t : Table) (e : spread t.ρ t.seed = s) (h) :
      (rehashed F).hash (title (some h) t) = F.hash (title (some h) (IdealKeygen.seeded s t)) := by subst e; rfl
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show machines F k.1 (IdealKeygen.seeded s (d.change.table κ.table)) (F.hash (title _ (IdealKeygen.seeded s (d.change.table κ.table))))
      (fun _ => d.share (bad C 0) (liftKeys s κ) i) (0, i) = liftCore s (machines (rehashed F) k.1 (d.change.table κ.table)
        ((rehashed F).hash (title (some (Λ.digest d.origin)) (d.change.table κ.table))) (AfterKeygen.shares C (named d) κ x₀) (0, i))
    rw [name (d.change.table κ.table) e]
    simp only [machines, cores, liftCore, if_true, Option.map, share, liftState]; rfl
  refine congrArg (fun h => { k.2 (0, i) with held := h }) (funext fun j => ?_)
  refine congrArg (fun y => if j.val < L.n 0 then y else 0) ?_
  exact if_congr (mem_bad.trans ⟨fun m => ⟨rfl, hi, m⟩, fun m => m.2.2⟩) rfl ((pair (0, i) j).trans (if_pos rfl)).symm
variable (c) in
def put (b : Board F) (m : Seat L) (run x) (y : (Move.step (S := scheme F) m run x).Reply) (v : Config (scheme F)) : Board F := { b with
  g := v, made := handled F (fun s => (b.g.state s).1) (.step m run x) y ++ b.made
  record := entries F (c.test (L.t 0) (L.n 0) (bad C 0) b.formed) (carrying 0) (fun s => (b.g.state s).1) (.step m run x) y ++ b.record }
theorem left_step (b₀ m run x σ b) : leftHost F C Λ c win out s u K b₀ (.later (.inl (m, run, x))) (σ, b) = if Runs b.stored m then
    (fun r => (r.1, σ, put (C := C) c b m run x r.1 r.2)) <$> ((model F).answer (.step m run x) b.g).via (sound.τ s u) else pure (none, σ, b) := by
  refine (congrArg (Prog.via _) (serve_call ..)).trans ?_
  by_cases go : Runs b.stored m
  · exact (congrArg (fun p => Prog.via _ (_ <$> p)) (if_pos go)).trans ((via_map ..).trans ((congrArg _ (via_map ..)).trans
      ((Functor.map_map ..).trans (if_pos go).symm)))
  · exact (congrArg (fun p => Prog.via _ (_ <$> p)) (if_neg go)).trans (if_neg go).symm
theorem left_oracle (b₀ z a) : leftHost F C Λ c win out s u K b₀ (.oracle z) a = (·, a) <$> (turn s u z).via routing.up :=
  (congrArg (Prog.via _) (serve_call ..)).trans ((via_map ..).trans (congrArg _ (sound.up ..)))
theorem left_store (b₀ i κ d U b) : leftHost F C Λ c win out s u K b₀ (.store i) (.storing κ d U, b) = pure ((),
    if i ∈ honest (L.n 0) (bad C 0) ∧ i ∉ U then (.storing κ d (insert i U),
      (moving F C Λ c win out).store (d.stored (L.t 0) (L.n 0) (bad C 0) κ K i) b) else (.storing κ d U, b)) := rfl
theorem right_still {m run x v t} (no : ¬ Runs v.2 m) :
    rightHost F C Λ c win out s u k x₀ (.later (.inl (m, run, x))) (v, t) = pure (none, v, t) :=
  congrArg (fun p => _ <$> Prog.serve _ (_ <$> p) t) (if_neg no)
theorem right_step {m run x v κ h g l f} (go : Runs v.2 m) :
    rightHost F C Λ c win out s u k x₀ (.later (.inl (m, run, x))) (v, .running κ h g l f) = (fun r => (r.1, v, .running κ h r.2
      (entries (rehashed F) c.ideal.test κ (fun s => (g.state s).1) (.step m run x) r.1 ++ l)
      (handles (rehashed F) (fun s => (g.state s).1) (.step m run x) r.1 ++ f))) <$> (model (rehashed F)).answer (.step m run x) g :=
  (congrArg (fun p => _ <$> Prog.serve _ (_ <$> p) _) (if_pos go)).trans ((congrArg _ ((serve_map ..).trans (congrArg _ (serve_call ..)))).trans
    ((Functor.map_map ..).trans (Functor.map_map ..)))
attribute [local irreducible] running in
theorem along (blind : Blind E) (fit : c.Fits (L.t 0) (L.n 0) (bad C 0)) (pair : Paired k K) (b₀) :
    Along (leftHost F C Λ c win out s u K b₀) (rightHost F C Λ c win out s u k x₀) (Rel F C Λ s k x₀) := by
  intro x a b φ φ' r next
  have still {v} (l : leftHost F C Λ c win out s u K b₀ x a = pure (v, a)) (l' : rightHost F C Λ c win out s u k x₀ x b = pure (v, b)) :
      (leftHost F C Λ c win out s u K b₀ x a >>= φ).Below (rightHost F C Λ c win out s u k x₀ x b >>= φ') := by
    rw [l, l']; exact next v a b r
  have same {p : Prog Oracles Oracles.Ans x.Ans} (l : leftHost F C Λ c win out s u K b₀ x a = (·, a) <$> p)
      (l' : rightHost F C Λ c win out s u k x₀ x b = (·, b) <$> p) :
      (leftHost F C Λ c win out s u K b₀ x a >>= φ).Below (rightHost F C Λ c win out s u k x₀ x b >>= φ') := by
    rw [l, l', bind_map_left, bind_map_left]; exact .right _ fun v => next v a b r
  have ora (z) (t : Phase (rehashed F)) : (tell F (.inl (.inl (.oracle z)))).serve (AfterKeygen.answer (rehashed F) C c.ideal.test k x₀) t =
      (·, t) <$> call z := by cases t <;> rfl
  have no (m : Seat L) : ¬ Runs ∅ m := fun q => not_nonempty_empty q.1
  rcases x with (⟨m, run, x⟩ | z | _) | z | ch | d | i
  · cases r with
    | choosing | naming =>
      refine still (v := none) ?_ ?_
      · exact (left_step ..).trans (if_neg (no m))
      · exact right_still (no m)
    | storing κ d U b g l f e t =>
      obtain rfl := t.stored
      by_cases go : Runs b.stored m
      swap
      · refine still (v := none) ?_ ?_
        · exact (left_step ..).trans (if_neg go)
        · exact right_still go
      obtain ⟨st, fine⟩ := t.runs m go
      have log := t.log go.1
      have free : Allowed F b.g.log m run x ↔ Allowed (rehashed F) g.log m run x := log ▸ allowed_lift ..
      let put' (y) (v : Config (scheme (rehashed F))) : Phase (rehashed F) := .running ((named d).moved κ) (Λ.digest d.origin) v
        (entries (rehashed F) c.ideal.test ((named d).moved κ) (fun s => (g.state s).1) (.step m run x) y ++ l)
        (handles (rehashed F) (fun s => (g.state s).1) (.step m run x) y ++ f)
      have tied (y v v') (ev : v.log.events = (relog F v'.log).events) (p : v.log.pub = b.g.log.pub) (p' : v'.log.pub = g.log.pub)
          (r : ∀ j, Runs b.stored j → v.state j = lift s j (v'.state j) ∧ Fine s j (v'.state j).1)
          (w : ∀ j, ¬ Runs b.stored j → v'.state j = g.state j) : Rel F C Λ s k x₀ (.storing (liftKeys s κ) d b.stored, put (C := C) c b m run x y v)
            ((.signing, b.stored), put' y v') := by
        refine .storing _ _ _ _ _ _ _ e ⟨t.rings, rfl, t.split, t.good, ev, p'.trans t.pub, fun n => ⟨p.trans (p' ▸ (t.live n).1), (t.live n).2⟩,
          r, fun j n => (w j n).trans (t.waits j n), fun key => congrArg₂ (· ++ ·) ?_ (t.record key), ?_⟩
        · refine entries_lift blind (fun p => ?_) (congrArg (·.1) st) ..
          rw [(t.live go.1).2]
          exact test_eq blind fit (κ := liftKeys s κ) (κ' := (named d).moved κ) rfl key p
        · exact (congrArg₂ (· ++ ·) (handles_lift (F := F) (s := s) (core := fun s => (b.g.state s).1) (core' := fun s => (g.state s).1)
            (congrArg (·.1) st) ..) t.made).trans List.map_append.symm
      rw [left_step, if_pos go, right_step go]
      erw [answer_step (F := F), answer_step (F := rehashed F), bind_map_left, bind_map_left]
      by_cases ok : Allowed (rehashed F) g.log m run x
      swap
      · rw [if_neg ok, if_neg (mt free.1 ok)]
        exact next _ _ _ (tied none _ _ t.events rfl rfl t.runs fun _ _ => rfl)
      rw [if_pos ok, if_pos (free.2 ok)]
      refine Prog.Below.right (sample (PMF.pure ())) fun _ => ?_
      show (Prog.via _ (_ <$> running F run x (b.g.state m)) >>= _).Below ((_ <$> running (rehashed F) run x (g.state m)) >>= _)
      have near := running_near (rehashed F) fine run x
      erw [st, running_lift F blind fine, via_map, via_map, calm_turn near, Functor.map_map, bind_map_left, bind_map_left]
      refine below_leaves near.leaves fun y q => ?_
      refine next (some y.1) _ _ (tied (some y.1)
        ⟨b.g.log.add (.step m run x y.1.1 y.1.2), update b.g.state m (lift s m y.2), b.g.shared⟩
        ⟨g.log.add (.step m run x y.1.1 y.1.2), update g.state m y.2, g.shared⟩        (congrArg (List.cons _) t.events) rfl rfl (fun j n => ?_) fun j n => ?_)
      · show update b.g.state m _ j = lift s j (update g.state m y.2 j) ∧ Fine s j (update g.state m y.2 j).1
        rcases eq_or_ne j m with rfl | ne
        · erw [update_self, update_self]; exact ⟨rfl, q⟩
        · erw [update_of_ne ne, update_of_ne ne]; exact t.runs j n
      · exact update_of_ne (fun q : j = m => n (q ▸ go)) ..
  · exact same (p := call (Sum.inr z)) rfl ((congrArg _ ((serve_map ..).trans (congrArg _ (ora ..)))).trans
      ((Functor.map_map ..).trans (Functor.map_map ..)))
  · refine still (v := issued C (bared k)) ?_ rfl
    cases r with
    | choosing | naming => rfl
    | storing _ _ _ _ _ _ _ _ t => rw [← t.rings]; rfl
  · refine same (p := (turn s u z).via routing.up) ?_ ?_
    · exact left_oracle ..
    · simp only [rightHost, relay, serve_map, serve_via, ora, serve_still, Functor.map_map]; rfl
  · cases r with
    | choosing κ e =>
      refine below_of (p' := sample (ch.draw κ) >>= fun κ => φ (some (κ.table.bodiesSk, κ.table.bodiesOk), .naming (liftKeys s κ), .first F C (bared k)))
        (.trans (.of_eq ?_) (Prog.Same.sample_map _ (liftKeys s) fun κ =>
          φ (some (κ.table.bodiesSk, κ.table.bodiesOk), .naming κ, .first F C (bared k)))) (.refl _) (below_draw _ fun κ m => next _ _ _ (.naming κ ?_))
      · rw [← draw_lift]; rfl
      · obtain ⟨b, Γ, w, -, rfl⟩ := IdealKeygen.of_draw m; exact e
    | naming | storing => exact still (v := none) rfl rfl
  · cases r with
    | choosing | storing => exact still (v := ()) rfl rfl
    | naming κ e =>
      exact next () _ _ (.storing κ d ∅ _ _ _ _ e ⟨rfl, rfl, not_false, empty_subset _,
        (List.map_map (f := Event.corrupt) (g := reevent F)).symm, rfl, fun n => absurd n not_nonempty_empty, fun m n => (no m n).elim,
        fun _ _ => rfl, fun _ => rfl, rfl⟩)
  · cases r with
    | choosing | naming => exact still (v := ()) rfl rfl
    | storing κ d U b g l f e t =>
      by_cases m : i ∈ honest (L.n 0) (bad C 0) ∧ i ∉ U
      swap
      · refine still (v := ()) ?_ ?_
        · exact (left_store ..).trans (congrArg (fun y => pure ((), y)) (if_neg m))
        · have : (if i ∈ honest (L.n 0) (bad C 0) then insert i U else U) = U := by
            split_ifs with q
            exacts [insert_eq_of_mem (not_not.1 fun n => m ⟨q, n⟩), rfl]
          simp only [rightHost, relay, this, serve_pure, map_pure]
      rw [left_store, if_pos m]
      simp only [rightHost, relay, if_pos m.1, serve_pure, map_pure, pure_bind]
      obtain rfl := t.stored
      have tab : ((d.stored (L.t 0) (L.n 0) (bad C 0) (liftKeys s κ) K i).secrets.table, b.rings.1) =
          (IdealKeygen.seeded s g.log.pub.1, g.log.pub.2) := by rw [t.pub, t.rings]; rfl
      have hi := (mem_filter.1 m.1).2
      refine next () _ _ (.storing κ d _ _ _ _ _ e ⟨t.rings, rfl,
        not_or.2 ⟨t.split, fun q => q.2 (congrArg (·.1) (tab.trans (t.live q.1).1.symm))⟩, insert_subset m.1 t.good, t.events, t.pub,
        fun _ => ⟨tab, rfl⟩, fun j n => ?_, fun j n => t.waits j fun q => n ⟨insert_nonempty .., fun z => mem_insert_of_mem (q.2 z)⟩,
        t.record, t.made⟩)
      by_cases own : j = (0, i)
      · subst own
        rw [t.waits _ fun q => m.2 (q.2 rfl)]
        exact ⟨(if_pos rfl).trans (t.rings ▸ stored_first pair e (mt mem_bad.2 hi.2)), fine_first e fun _ => hi.1⟩
      have mem (z : j.1 = 0) : j.2 ∈ b.stored := (mem_insert.1 (n.2 z)).resolve_left fun q => own (Prod.ext z q)
      by_cases first : b.stored = ∅
      · have z : j.1 ≠ 0 := fun z => notMem_empty _ (first ▸ mem z)
        rw [t.waits _ (first ▸ no j)]
        exact ⟨(if_neg own).trans ((if_pos first).trans (t.rings ▸ later_first pair z)), fine_first e fun q => (z q).elim⟩
      · have := t.runs j ⟨nonempty_iff_ne_empty.2 first, mem⟩
        exact ⟨(if_neg own).trans ((if_neg first).trans this.1), this.2⟩
variable (F C Λ c win out) in
/-- The last step, which a clash spoils. -/
def clean (r : α × Left F Λ) : Prog Oracles Oracles.Ans Prop :=
  (fun w => (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ w) ∧ ¬ Clash r.2.1 r.2.2) <$> (moving F C Λ c win out).last r.1 r.2.2
theorem last_below (blank : Blank win) (v : α) {a : Left F Λ} {b : Right F} (r : Rel F C Λ s k x₀ a b) :
    ((clean F C Λ c win out (v, a)).via (sound.τ s u)).Below (closing win (out v) b.2) := by
  rw [clean, via_map]
  cases r with
  | choosing | naming => exact below_false (fun _ q => q.1.1) _
  | storing κ d U b g l f e t =>
    by_cases ok : Ideal.Stage.Passes (L.t 0) (L.n 0) (bad C 0) (.storing (liftKeys s κ) d U) ∧ ¬ Clash (.storing (liftKeys s κ) d U) b
    swap; · exact below_false (fun _ q => ok ⟨q.1.1, q.2⟩) _
    have short : Short ((named d).moved κ) :=
      (show Short (d.change.moved (liftKeys s κ)) = Short ((named d).moved κ) by unfold Short; rfl) ▸ ok.1.2.1
    have apart : ∀ y ∈ some (Λ.digest d.origin), y ∉ f := by
      rintro _ ⟨⟩ m
      obtain ⟨x, a, b⟩ := List.mem_map.1 (t.made ▸ m)
      exact ok.2 ⟨x, a, b⟩
    simp only [moving, via_map, Functor.map_map, closing, if_pos (And.intro short apart), t.record ok.1.key, t.log ok.1.1, (blank F _ _).1]
    rw [calm_turn ((blank _ _ _).2 _)]
    exact (Prog.Below.map (B := id) _ fun w q => q.1.2.resolve_left t.split).trans (.of_same (.of_eq (id_map _)))
end Graupel.Reshare.Joins
