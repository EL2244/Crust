import Refine.GyreHelpedBatch.Proof.Play.Hashed.Plan
import GyreHelped.Engine.Proof.Carry.Step.Local
/-! # What the model's host reads of the table -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {ω ω' : Table c.p lock} {s : Rec c}

/-- The tables agree on all key generations. -/
def KeySame (ω ω' : Table c.p lock) : Prop := ∀ r, KeyAgree r ω ω'
/-- The tables agree where a process that has joined reads. -/
def Sees (ω ω' : Table c.p lock) (x : Proc c.p c.k) : Prop := ∀ j ns, x.party = .inl j → x.nonces = some ns → ∀ k < 2, ∀ b ∉ c.Ch, ∀ u < 3, ∀ i,
  ω.streams x.run (.inl (x.task, ns)) k (.inl j) (.inl b) (Nat.pair u i) = ω'.streams x.run (.inl (x.task, ns)) k (.inl j) (.inl b) (Nat.pair u i) ∧
  ω.streams x.run (.inl (x.task, ns)) k (.inl b) (.inl j) (Nat.pair u i) = ω'.streams x.run (.inl (x.task, ns)) k (.inl b) (.inl j) (Nat.pair u i)
/-- A batch process is an honest helper's, and has named streams for each dealing of its view. -/
def Shapely (x : Proc c.p c.k) : Prop := (∃ j, x.party = .inl j ∧ j ∉ c.Ch) ∧ x.dealNamed.length = dealsOf x.view
def Shape (s : Rec c) : Prop := ∀ x ∈ s.batches, Shapely x

section One
variable {x : Proc c.p c.k} {j : Fin c.M} {ns} (h : Sees ω ω' x) (hj : x.party = .inl j) (hn : x.nonces = some ns) (good : j ∉ c.Ch)
include h hj hn good
theorem Sees.near (y : Proc c.p c.k) (e : y.party = x.party ∧ y.run = x.run) {k} (hk : k < 2) :
    Out (g := c.g) j (y.streams ω (.inl (x.task, ns)) k) (y.streams ω' (.inl (x.task, ns)) k) ∧
      Into (g := c.g) j (y.streams ω (.inl (x.task, ns)) k) (y.streams ω' (.inl (x.task, ns)) k) := by
  refine ⟨fun b u i hu => ?_, fun b u i hu => ?_⟩ <;> simp only [Proc.streams, Proc.stream, e.1, e.2, hj] <;> split_ifs with h1 h2
  · rfl
  · rfl
  · exact (h j ns hj hn k hk b (fun t => h2 ⟨trivial, t⟩) u hu i).1
  · rfl
  · rfl
  · exact (h j ns hj hn k hk b (fun t => h1 ⟨trivial, t⟩) u hu i).2
theorem Sees.held (V) {k} (hk : k < 2) : x.held ω (.inl (x.task, ns)) V k = x.held ω' (.inl (x.task, ns)) V k := by
  obtain ⟨a, b⟩ := h.near hj hn good x ⟨rfl, rfl⟩ hk
  unfold Proc.held
  rw [hj]
  dsimp only
  split_ifs
  · exact Prod.ext (a.tape b _) (a.covers b _ _)
  · rfl
theorem Sees.signAt (V) : x.signAt GyreHelped.expand ω V = x.signAt GyreHelped.expand ω' V := by
  unfold Proc.signAt Proc.signPlan
  rw [hj, hn]
  dsimp only
  rw [h.held hj hn good V (k := 0) (by omega), h.held hj hn good V (k := 1) (by omega)]
end One
theorem signAt_skel {x : Proc c.p c.k} {j ns} (hj : x.party = .inl j) (hn : x.nonces = some ns) (V) :
    (x.signAt GyreHelped.expand ω V).map nil forget = (skel c x.task).run V := by
  rw [← plan_skel j x.task (GyreHelped.expand x.pk.1), Plan.run_map]
  unfold Proc.signAt Proc.signPlan
  rw [hj, hn]; rfl
variable {Q : Type} {R : Q → Type}
theorem stepPlan_congr {κ α} (mk : Marks c.p κ) (j) {cv cv' sent sent'} (K : Plan κ Fq α) (mv : Move c.p lock) (x : Proc c.p κ) (said)
    (h1 : ∀ v f, K = .show v f → cv (takesIn x.view - 1) = cv' (takesIn x.view - 1))
    (h2 : ∀ a b f nm, K = .deal a b f → sent x.dealNamed.length nm ⟨a, b⟩ = sent' x.dealNamed.length nm ⟨a, b⟩) :
    stepPlan (Q := Q) (R := R) mk j cv sent K mv x said = stepPlan mk j cv' sent' K mv x said := by
  unfold stepPlan
  dsimp only
  split
  · rfl
  split <;> first | rfl | (rw [h1 _ _ rfl]) | (rw [h2 _ _ _ _ rfl])
attribute [local irreducible] Proc.signAt Proc.held in
theorem batch_local (sh : Shape s) (sees : ∀ x ∈ s.batches, Sees ω ω' x) (mv : Move c.p lock) (n : ℕ) :
    procStep (Q := Q) (R := R) GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv (.inl n) s =
      procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω' mv (.inl n) s := by
  unfold procStep
  dsimp only
  split
  swap; · rfl
  rename_i x hx
  have mem := List.mem_of_getElem? hx
  split
  swap; · rfl
  rename_i j ns hj hn
  obtain ⟨⟨j', e, good⟩, len⟩ := sh x mem
  obtain rfl : j' = j := Sum.inl.inj (e.symm.trans hj)
  have h := sees x mem
  rw [h.signAt hj hn good]
  have sk := signAt_skel (ω := ω') hj hn x.view
  refine congrArg _ (stepPlan_congr _ _ _ _ _ _ (fun v f e => ?_) fun a b f nm e => ?_)
  · rw [e] at sk
    have := skel_takes (V := x.view) (t := x.task) (c := c) (by rw [← sk]; nofun)
    rw [h.held hj hn good _ (by omega)]
  · rw [e] at sk
    have := skel_deals sk.symm
    rw [((h.near hj hn good { x with dealNamed := x.dealNamed ++ [nm] } ⟨rfl, rfl⟩ (k := x.dealNamed.length) (by omega)).1).sent]
theorem proc_local (ks : KeySame ω ω') (sh : Shape s) (sees : ∀ x ∈ s.batches, Sees ω ω' x) (mv : Move c.p lock) (n : PId) :
    procStep (Q := Q) (R := R) GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s =
      procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω' mv n s := by
  rcases n with n | n
  · exact batch_local sh sees mv n
  · cases hx : s.keys[n]? with
    | none => unfold procStep; simp only [hx]
    | some x => exact (ks x.run).procStep_eq _ _ mv hx rfl fun _ => rfl
/-- **A move reads** key generation's part of the table, and the streams of joined processes with honest helpers. -/
theorem answer_local (ks : KeySame ω ω') (sh : Shape s) (sees : ∀ x ∈ s.batches, Sees ω ω' x) (mv : Move c.p lock) :
    answer (Q := Q) (R := R) H GyreHelped.expand slots ω mv s = answer H GyreHelped.expand slots ω' mv s := by
  have hk (j r) := (ks r).helperKey_eq GyreHelped.expand slots s j
  have ho (s i r) := (ks r).holderKey_eq GyreHelped.expand slots s i
  cases mv with
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n => exact proc_local ks sh sees _ n
  | handoff n rq named =>
    simp only [answer, answerWith]
    split
    swap; · rfl
    rename_i x hx
    have mem := List.mem_of_getElem? hx
    split
    swap; · rfl
    rename_i j ns hj hn
    obtain ⟨⟨j', e, good⟩, -⟩ := sh x mem
    obtain rfl : j' = j := Sum.inl.inj (e.symm.trans hj)
    rw [(sees x mem).signAt hj hn good, hk]
  | round3 a j psi psi' => simp only [answer, answerWith, ho, (ks _).key_eq]
  | _ => simp only [answer, answerWith, hk, ho]
theorem answerAt_local (ks : KeySame ω ω') (g a j psi psi') :
    answerAt g ω (.round3 a j psi psi') s = answerAt g ω' (.round3 a j psi psi') s := by
  simp only [answerAt, (ks _).holderKey_eq, (ks _).key_eq]

/-! ## What a move keeps -/
def Alike (x x' : Proc c.p c.k) : Prop := x'.party = x.party ∧ x'.run = x.run ∧ x'.task = x.task ∧ x'.nonces = x.nonces
/-- Each process after a move has its shape, and has not joined, or was there before, or is the one that joins. -/
def After (s : Rec c) (mv : Move c.p lock) (s' : Rec c) : Prop := Shape s' ∧ ∀ x' ∈ s'.batches,
  x'.nonces = none ∨ (∃ x ∈ s.batches, Alike x x') ∨ ∃ n ns, mv = .join n ns ∧ s'.batches[n]? = some x'
theorem After.same {s' : Rec c} {mv} (sh : Shape s) (e : s'.batches = s.batches) : After s mv s' :=
  ⟨fun x hx => sh x (e ▸ hx), fun x hx => .inr (.inl ⟨x, e ▸ hx, rfl, rfl, rfl, rfl⟩)⟩
theorem stepPlan_shape {α} (mk : Marks c.p c.k) (j cv sent) (K : Plan c.k Fq α) (mv : Move c.p lock) {x : Proc c.p c.k} (said) (h : Shapely x) :
    Leaves (fun y => Shapely y.2.1 ∧ Alike x y.2.1) (stepPlan (Q := Q) (R := R) mk j cv sent K mv x said) := by
  have next (i : Input c.k) (hi : i ≠ .dealt) : Shapely { x with view := x.view ++ [i] } :=
    ⟨h.1, by simpa [dealsOf, List.countP_append, hi] using h.2⟩
  unfold stepPlan
  dsimp only
  split
  · exact ⟨h, rfl, rfl, rfl, rfl⟩
  split
  all_goals first
    | exact leaves_map _ (leaves_all _ fun r => ⟨next _ nofun, rfl, rfl, rfl, rfl⟩)
    | skip
  · exact ⟨⟨h.1, by simpa [dealsOf, List.countP_append] using h.2⟩, rfl, rfl, rfl, rfl⟩
  all_goals (try split)
  all_goals (try dsimp only)
  all_goals (try split_ifs)
  all_goals first | exact ⟨h, rfl, rfl, rfl, rfl⟩ | exact ⟨next _ nofun, rfl, rfl, rfl, rfl⟩
theorem proc_after (sh : Shape s) (mv mv' : Move c.p lock) (n : PId) : Leaves (fun y => After s mv' y.2)
    (procStep (Q := Q) (R := R) GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s) := by
  rcases n with n | n
  swap; · exact leaves_mono (keyStep_untouched mv n) fun y h => .same sh h.batches
  unfold procStep
  dsimp only
  split
  swap; · exact After.same sh rfl
  rename_i x hx
  have mem := List.mem_of_getElem? hx
  split
  swap; · exact After.same sh rfl
  refine leaves_map _ (leaves_mono (stepPlan_shape _ _ _ _ _ _ _ (sh x mem)) fun y h => ⟨fun z hz => ?_, fun z hz => ?_⟩)
  · rcases List.mem_or_eq_of_mem_set hz with t | rfl
    exacts [sh z t, h.1]
  · rcases List.mem_or_eq_of_mem_set hz with t | rfl
    exacts [.inr (.inl ⟨z, t, rfl, rfl, rfl, rfl⟩), .inr (.inl ⟨x, mem, h.2⟩)]
theorem answer_after (sh : Shape s) (mv : Move c.p lock) :
    Leaves (fun y => After s mv y.2) (answer (Q := Q) (R := R) H GyreHelped.expand slots ω mv s) := by
  cases mv with
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n => exact proc_after sh _ _ n
  | coin x | oracle x => exact leaves_map _ (leaves_all _ fun _ => .same sh rfl)
  | start j r t =>
    simp only [answer, answerWith]
    split
    · split_ifs with h
      · refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> rcases List.mem_append.1 hz with t | t
        · exact sh z t
        · obtain rfl := List.mem_singleton.1 t; exact ⟨⟨j, rfl, h.1⟩, rfl⟩
        · exact .inr (.inl ⟨z, t, rfl, rfl, rfl, rfl⟩)
        · obtain rfl := List.mem_singleton.1 t; exact .inl rfl
      · exact After.same sh rfl
    · exact After.same sh rfl
  | join n ns =>
    simp only [answer, answerWith]
    split
    · rename_i x hx
      split_ifs
      · refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> rcases List.mem_or_eq_of_mem_set hz with t | rfl
        · exact sh z t
        · exact sh x (List.mem_of_getElem? hx)
        · exact .inr (.inl ⟨z, t, rfl, rfl, rfl, rfl⟩)
        · exact .inr (.inr ⟨n, ns, rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1⟩)
      · exact After.same sh rfl
    · exact After.same sh rfl
  | _ =>
    simp only [answer, answerWith]
    repeat' first
      | exact After.same sh rfl
      | (refine leaves_bind_all _ fun _ => ?_)
      | split
      | dsimp only
end Refine.GyreHelpedBatch.Play.Hashed
