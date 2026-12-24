import Refine.MoulinMajority.Proof.OraclesFips
import Refine.MoulinMajority.Statement.CoordinatorRounds
import Shared.Games.Base.Mean
open Moulin MoulinMajority MoulinMajority.ByteBlame
/-! # Steps of the game's coordinator that call oracles alone -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.Moulin (Tables)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} (X : Tables)

theorem atTables_bind (p : Prog (ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) (Two ByteMove.Reply (Asks G)) α) (f : α → Prog _ _ β) :
    atTables X (p.bind f) = (atTables X p).bind fun a => atTables X (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask q k ih =>
    rcases q with q | q
    · cases q <;> first | exact ih _ | exact congrArg _ (funext ih)
    · exact congrArg _ (funext ih)
theorem coordinator_bind (p : ByteBlame.Coordinator G α) (f : α → ByteBlame.Coordinator G β) (μ : ByteBlame.CoordRuns G) :
    atTables X ((p >>= f) μ) = (atTables X (p μ)).bind fun y => atTables X (f y.1 y.2) := atTables_bind X _ _
/-- Two steps that go on alike after one step are alike. -/
theorem bind_congr' (p : ByteBlame.Coordinator G α) {f g : α → ByteBlame.Coordinator G β} (h : ∀ a μ, atTables X (f a μ) = atTables X (g a μ)) (μ : ByteBlame.CoordRuns G) :
    atTables X ((p >>= f) μ) = atTables X ((p >>= g) μ) := by
  rw [coordinator_bind, coordinator_bind]; exact congrArg _ (funext fun y => h _ _)
/-- The step p gives a at the tables, and changes nothing. -/
def Gives (p : ByteBlame.Coordinator G α) (a : α) : Prop := ∀ μ, atTables X (p μ) = .ret (a, μ)
variable {X}
theorem Gives.val {p : ByteBlame.Coordinator G α} {a d : α} (h : Gives X p a) : Coordinator.val X p d = a := by rw [Coordinator.val, h]
theorem Gives.then {p : ByteBlame.Coordinator G α} {a : α} (h : Gives X p a) (f : α → ByteBlame.Coordinator G β) (μ : ByteBlame.CoordRuns G) :
    atTables X ((p >>= f) μ) = atTables X (f a μ) := by rw [coordinator_bind, h]; rfl
theorem gives_pure (a : α) : Gives X (pure a : ByteBlame.Coordinator G α) a := fun _ => rfl
theorem Gives.bind {p : ByteBlame.Coordinator G α} {a : α} {f : α → ByteBlame.Coordinator G β} {b : β} (h : Gives X p a) (g : Gives X (f a) b) : Gives X (p >>= f) b :=
  fun μ => (h.then f μ).trans (g μ)
theorem Gives.map {p : ByteBlame.Coordinator G α} {a : α} (h : Gives X p a) (f : α → β) : Gives X (f <$> p) (f a) := by
  rw [map_eq_pure_bind]; exact h.bind (gives_pure _)
theorem Gives.of_eq {p : ByteBlame.Coordinator G α} {a b : α} (h : Gives X p a) (e : a = b) : Gives X p b := e ▸ h
theorem gives_gAt (w : String) (y : List Bytes) : Gives X (ByteBlame.gAt w y : ByteBlame.Coordinator G _) (X.gOf w y) := fun _ => rfl
theorem gives_hashAt (w : String) (y : List Bytes) : Gives X (ByteBlame.hashAt w y : ByteBlame.Coordinator G _) (List.ofFn (X.hashOf w y)) :=
  Gives.map (p := ByteBlame.move (.fn (.hash (encode (label w :: y))))) (fun _ => rfl) _
theorem gives_ite {c : Prop} [Decidable c] {p q : ByteBlame.Coordinator G α} {a b : α} (h : c → Gives X p a) (g : ¬ c → Gives X q b) :
    Gives X (if c then p else q) (if c then a else b) := by split_ifs with e; exacts [h e, g e]
theorem gives_mapM {f : α → ByteBlame.Coordinator G β} {g : α → β} (h : ∀ a, Gives X (f a) (g a)) (l : List α) : Gives X (l.mapM f) (l.map g) := by
  induction l with
  | nil => exact gives_pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind (ih.bind (gives_pure _))
theorem gives_filterM {f : α → ByteBlame.Coordinator G Bool} {g : α → Bool} (h : ∀ a, Gives X (f a) (g a)) (l : List α) :
    Gives X (l.filterM f) (l.filter g) := by
  have aux : ∀ (l accept : List α), Gives X (List.filterAuxM f l accept) ((l.filter g).reverse ++ accept) := by
    intro l
    induction l with
    | nil => exact fun _ => gives_pure _
    | cons a l ih =>
      intro accept
      refine (h a).bind ((ih _).of_eq ?_)
      cases e : g a <;> simp [e]
  exact (aux l []).bind ((gives_pure _).of_eq (by simp))
theorem gives_anyM {f : α → ByteBlame.Coordinator G Bool} {g : α → Bool} (h : ∀ a, Gives X (f a) (g a)) (l : List α) : Gives X (l.anyM f) (l.any g) := by
  induction l with
  | nil => exact gives_pure _
  | cons a l ih =>
    refine (h a).bind ?_
    cases e : g a
    · exact ih.of_eq (by simp [e])
    · exact (gives_pure _).of_eq (by simp [e])
theorem gives_each : ∀ (n : ℕ) {f : Fin n → ByteBlame.Coordinator G β} {g : Fin n → β}, (∀ i, Gives X (f i) (g i)) → Gives X (each n f) g
  | 0, _, _, _ => (gives_pure _).of_eq (funext fun i => i.elim0)
  | n + 1, _, g, h => (h 0).bind ((gives_each n fun i => h i.succ).bind ((gives_pure _).of_eq (Fin.cons_self_tail g)))
/-- The program makes no draw. -/
inductive Drawless {Q : Type} {R : Q → Type} : Prog Q R α → Prop
  | ret (a) : Drawless (.ret a) | ask (q : Q) (k : R q → Prog Q R α) : (∀ y, Drawless (k y)) → Drawless (.ask q k)
theorem Drawless.bind {Q : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} (h : Drawless p) (g : ∀ a, Drawless (f a)) :
    Drawless (p >>= f) := by
  induction h with
  | ret a => exact g a
  | ask q k _ ih => exact .ask _ _ ih
theorem drawless_pure {Q : Type} {R : Q → Type} (a : α) : Drawless (pure a : Prog Q R α) := .ret a
theorem Drawless.map {Q : Type} {R : Q → Type} {p : Prog Q R α} (h : Drawless p) (f : α → β) : Drawless (f <$> p) :=
  h.bind (f := fun a => .ret (f a)) fun _ => .ret _
theorem drawless_each {Q : Type} {R : Q → Type} : ∀ (n : ℕ) {f : Fin n → Prog Q R β}, (∀ i, Drawless (f i)) → Drawless (each n f)
  | 0, _, _ => .ret _
  | n + 1, _, h => (h 0).bind fun _ => (drawless_each n fun i => h i.succ).bind fun _ => .ret _
theorem gives_oracles {p : Box.X α} (h : Drawless p) : Gives X (ByteBlame.oracles p : ByteBlame.Coordinator G α) (Tables.ev X.ora p) := by
  intro μ
  induction h with
  | ret a => rfl
  | ask q k _ ih => exact ih _
theorem drawless_call {Q : Type} {R : Q → Type} (q : Q) : Drawless (call q : Prog Q R _) := .ask _ _ fun _ => .ret _
theorem drawless_hash (y : Bytes) : Drawless (MoulinMajority.hash y) := drawless_call _
theorem drawless_digest (pk : PK) (m : Bytes) : Drawless (digest MoulinMajority.hash pk m) :=
  (drawless_hash _).bind fun _ => (drawless_hash _).bind fun _ => .ret _
theorem drawless_steer (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) : Drawless (pickOffset r MoulinMajority.hash A mu wt) := by
  unfold pickOffset
  refine Drawless.bind (drawless_each _ fun _ => (drawless_hash _).map _) fun _ => ?_
  exact Drawless.bind (drawless_each _ fun _ => (drawless_hash _).map _) fun _ => drawless_pure _
theorem drawless_serve (s : State G) (a : OnlineRun G) (z : Ask) : Drawless (s.serve a z) := by
  cases z with
  | matrix | weights => exact (drawless_call _).map _
  | spend => exact (drawless_digest _ _).map _
  | offsets r A mu wt =>
    refine (drawless_each _ fun τ => ?_).map _
    cases wt τ
    · exact drawless_pure _
    · exact drawless_steer r A mu _
  | store | report => exact drawless_pure _
/-- The answer to a call of the steps. -/
theorem answer_eq (l : Link G) (z : Ask) :
    answer X l z = (Tables.ev X.ora (State.serve GameState.init.2 (⟨l.party, ⟨l.task, []⟩, 0, [], none, none⟩ : OnlineRun G) z)).1 := by
  rw [answer, (gives_oracles (drawless_serve _ _ z)).val]

/-- The link, the values and the pieces after a reply. -/
def tookAt (X : Tables) (l : Link G) (v : ByteBlame.View G) : Link G × Broadcast G × Cut G :=
  let x := (l.cut v.common (v.own l.party)).getD ⟨[], []⟩
  let sid := if l.n = 0 then List.ofFn (X.hashOf "rid" (l.parts ++ l.task.partyList.map x.bytes)) else l.sid
  let l' := { l with sid := sid, n := l.n + 1, digest := List.ofFn (X.hashOf "view" [if l.n = 0 then sid else l.digest, v.common]) }
  let r := l'.common x ⟨fun _ => [], [], [], [], []⟩ (if l'.n = 3 then X.gOf "audit" [sid, x.word] else 0) v.common
  ({ l' with ditherSalt := if l'.n = 2 then x.word else l'.ditherSalt, audited := if l'.n = 3 then r.audited else l'.audited }, r, x)
theorem gives_taking (l : Link G) (v : ByteBlame.View G) : Gives X (taking l v) (tookAt X l v) := by
  unfold taking tookAt
  by_cases h0 : l.n = 0 <;> by_cases h3 : l.n + 1 = 3 <;> simp only [h0, h3, if_true, if_false] <;>
    first
    | omega
    | exact (gives_hashAt _ _).bind ((gives_hashAt _ _).bind ((gives_pure _).bind (gives_pure _)))
    | exact (gives_pure _).bind ((gives_hashAt _ _).bind ((gives_gAt _ _).bind (gives_pure _)))
    | exact (gives_pure _).bind ((gives_hashAt _ _).bind ((gives_pure _).bind (gives_pure _)))
/-- The commitment to seed x of candidate c. -/
def seedCom (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (i : Party G) (c : ℕ) (x : Bytes) : Bytes :=
  (X.gOf "seed" [x, nonceOf h i, le 2 (t.number i), le 2 c]).read 0 192
theorem gives_fails (l : Link G) (h : ByteBlame.RoundLog G) (i : Party G) (seeds : List (ℕ × Bytes)) :
    Gives X (h.fails l i seeds) (seeds.any fun y => seedCom X l.task h i y.1 y.2 ≠ (h.octets 0 i).getD y.1 []) :=
  gives_anyM (fun _ => (gives_gAt _ _).bind (gives_pure _)) _
def ditherAt (X : Tables) (l : Link G) (i : Party G) (c : ℕ) (x : Bytes) : Pair := if l.ditherSalt = [] then 0 else
  ditherOf l.task.roundingRow (nth fun j : Fin 8 => X.gOf "dither" (x :: { l with party := i }.dither c ++ [le 2 j]))
theorem gives_dithers (l : Link G) (i : Party G) (c : ℕ) (x : Bytes) : Gives X (dithers l i c x) (ditherAt X l i c x) :=
  gives_ite (fun _ => gives_pure _) fun _ => (gives_each 8 fun _ => gives_gAt _ _).map _
/-- The streams that name a and then b under the session key with o. -/
def arcOf (X : Tables) (l : Link G) (keys : Party G → Bytes) (o a b : Party G) : PairStreams := fun u => (uses.map fun u =>
  let one (q : Bool) : MoulinMajority.Stream := (l.streamId a b u q).input.elim 0 fun y => X.gOf y.1 (keys o :: y.2)
  fun n : Fin (2 ^ 21) => (((one false).draw Moulin.P n : Fp), ((one true).draw q n : Fq))).getD (uses.idxOf u) 0
def ownOf (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (i : Party G) (seeds : List Bytes) (keys : Party G → Bytes) : PartyState G :=
  ⟨fun j => (((l.task.partners i).map fun j => (j, arcOf X l keys j i j, arcOf X l keys j j i)).lookup j).getD 0,
    h.zipIdx.foldl (fun x (y, n) => let li := { y.1 with party := i }
      l.task.receives n x (li.received ((li.cut y.2.2.1.common (y.2.2.1.own i)).getD ⟨[], []⟩))) 0,
    ((seeds.zipIdx.map fun y => ditherAt X l i y.2 y.1).getD · 0)⟩
theorem gives_own (l : Link G) (h : ByteBlame.RoundLog G) (i : Party G) (seeds : List Bytes) (keys : Party G → Bytes) :
    Gives X (h.own l i seeds keys) (ownOf X l h i seeds keys) := by
  have one (o a b : Party G) (u : Use) (q : Bool) : Gives X ((l.streamId a b u q).input.elim (pure 0) fun y => ByteBlame.gAt y.1 (keys o :: y.2) : ByteBlame.Coordinator G MoulinMajority.Stream)
      ((l.streamId a b u q).input.elim 0 fun y => X.gOf y.1 (keys o :: y.2)) := by
    cases (l.streamId a b u q).input
    exacts [gives_pure _, gives_gAt _ _]
  have seq {α β : Type} {p : ByteBlame.Coordinator G (α → β)} {q : ByteBlame.Coordinator G α} {f a} (hp : Gives X p f) (hq : Gives X q a) : Gives X (p <*> q) (f a) := by
    rw [seq_eq_bind_map]; exact hp.bind (hq.map _)
  have arc (o a b : Party G) := (gives_mapM (fun u => seq ((one o a b u false).map
    fun s s' (n : Fin (2 ^ 21)) => ((Stream.draw s Moulin.P n : Fp), (Stream.draw s' q n : Fq))) (one o a b u true)) uses).map
    fun (v : List (Fin (2 ^ 21) → Twin)) u => v.getD (uses.idxOf u) 0
  unfold RoundLog.own
  refine Gives.bind (gives_mapM (fun j => seq ((arc j i j).map fun x y => (j, x, y)) (arc j j i)) _) ?_
  refine Gives.bind (gives_mapM (fun y : Bytes × ℕ => gives_dithers l i y.2 y.1) _) ?_
  exact gives_pure _
end Refine.Moulin.Coordinator
