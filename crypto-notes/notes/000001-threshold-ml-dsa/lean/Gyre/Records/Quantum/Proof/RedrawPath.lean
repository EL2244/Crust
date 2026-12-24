import Gyre.Records.Quantum.Proof.RedrawCode
/-! # Where honest code reads a gift

Only a newcomer and a giver read the stream of a gift. All other code of the parties reads none. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- A call that reads no gift. -/
def NoGive : Service p.N π ⊕ In p π → Prop
  | .inr (.give ..) => False
  | _ => True
abbrev PathQ {α : Type} (post : α → Prop) (c : Code p π α) : Prop := Path (NoGive (p := p) (π := π)) (fun _ _ => True) post c
abbrev PathN {α : Type} (c : Code p π α) : Prop := PathQ (fun _ => True) c

variable {enc : Use × Digest → Bytes}
theorem pq_ask {y : In p π} (h : NoGive (.inr y)) : PathN (ask y) := ⟨h, fun _ _ => by trivial⟩
theorem pq_use (y : Service p.N π) : PathN (use y) := ⟨trivial, fun _ _ => by trivial⟩
theorem pq_hash (x : Node p π) : PathN (hash x) := pq_ask trivial
theorem pq_elim {γ α : Type} {post : α → Prop} (o : Option γ) {a : Code p π α} {f : γ → Code p π α} (ha : PathQ post a)
    (hf : ∀ c, PathQ post (f c)) : PathQ post (o.elim a f) := by
  cases o
  · exact ha
  · exact hf _
theorem pq_signOn (i : Party p) (u : Use) (x : Node p π) : PathN (signOn enc i u x) := (pq_hash x).bind fun _ _ => pq_use _
theorem pq_checked (c : Record p π) (i : Party p) (u : Use) (d : Digest) (sg : Option π.sig.Sig) : PathN (checked enc c i u d sg) :=
  pq_elim _ (by trivial) fun _ => path_ite (fun _ => by trivial) fun _ => pq_use _
theorem pq_signedBy (c : Record p π) (i : Party p) (u : Use) (x : Node p π) (sg : Option π.sig.Sig) : PathN (signedBy enc c i u x sg) :=
  (pq_hash x).bind fun _ _ => pq_checked ..
theorem pq_tagsOn (x : Proc p π) (sid y : Digest) : PathN (tagsOn x sid y) :=
  Path.each' fun _ => pq_elim _ (by trivial) fun _ => (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).map fun _ _ => by trivial
theorem pq_valid (x : Proc p π) (b : Batch p π) (y : Party p → Digest) (τ : Proofs p π) : PathN (valid enc x b y τ) :=
  (Path.each' fun i => path_ite (fun _ => by trivial) fun _ => by
    split
    · exact (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).map fun _ _ => by trivial
    · exact pq_checked ..
    · trivial).map fun _ _ => by trivial
theorem pq_part (x : Proc p π) (sid g : Digest) (G : Finset (Party p)) (b : ℕ) (a : List Fq) : PathN (part x sid g G b a) :=
  Path.foldlM _ (fun _ _ _ => by
    exact (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => by trivial) _
theorem pq_masked (b : Bool) (c : π.kem.CT × Key) (sid : Digest) (i l : ℕ) (κ : Digest) (k : Key) :
    PathN (masked (p := p) b c sid i l κ k) := (pq_ask (by trivial)).map fun _ _ => by trivial
theorem pq_gamma (sid : Digest) (i : ℕ) (d : List Digest) : PathN (gamma (p := p) (π := π) sid i d) :=
  (pq_hash _).bind fun _ _ => pq_ask (by trivial)
theorem pq_linkTo (σ : Drawn p π) (a i u c ek) : PathN (linkTo σ a i u c ek) := by
  have h (g s) : PathN (linkAt (π := π) c i g s) := pq_elim _ (by trivial) fun _ => pq_use _
  unfold linkTo; split
  exacts [h .., h .., pq_use _]
theorem pq_named (c : Record p π) : PathN (named c) := (pq_hash _).bind fun _ _ => (pq_hash _).map fun _ _ => by trivial
theorem pq_sound (u : Digest) (c : Record p π) (links : Sigs p π) : PathN (sound enc u c links) :=
  (Path.each' fun _ => path_ite (fun _ => pq_signedBy ..) fun _ => by trivial).map fun _ _ => by trivial
theorem pq_vetted (c : Record p π) (task : Digest) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) : PathN (vetted enc c task M a o) :=
  (Path.each' fun _ => pq_elim _ (by trivial) fun _ => pq_signedBy ..).bind fun _ _ =>
    (Path.each' fun _ => Path.each' fun _ => pq_elim _ (by trivial) fun _ => (pq_signedBy ..).map fun _ _ => by trivial).bind fun _ _ => by trivial
/-- A dealing passes its checks only in a process with no batch, for a list of members. -/
theorem pq_checkList (σ : Drawn p π) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) :
    PathQ (fun r => r.isSome → x.batch = none ∧ ∀ i, (M i).isSome → i ∈ x.duty.who.com.members) (checkList enc σ x M a o) := by
  unfold checkList
  refine (pq_vetted ..).bind fun _ _ => path_ite (fun _ e => by cases e) fun h => ?_
  exact (pq_hash _).bind fun _ _ => (Path.each' fun _ => path_ite (fun _ => pq_linkTo ..) fun _ => by trivial).bind
    fun _ _ _ => ⟨(not_not.1 h).1, (not_not.1 h).2.2.1⟩
theorem pq_parcels (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (links) (k : (Party p → Key) × (Party p → Key))
    (u : Party p → Rows p Fq) : PathN (parcels x sid M o links k u) := by
  unfold parcels
  refine (Path.each' fun l => pq_elim _ (by trivial) fun _ => ?_).bind fun _ _ => (Path.mapM _ fun _ _ => pq_hash _).map fun _ _ => by trivial
  split
  · exact (pq_ask (by trivial)).bind fun _ _ => (pq_masked ..).bind fun _ _ => by trivial
  · trivial
theorem pq_unmask (x : Proc p π) (b : Batch p π) (i : Party p) (w : Parcel π) (a : Option (π.kem.CT × Key)) : PathN (unmask x b i w a) := by
  unfold unmask
  dsimp only
  split
  · exact (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => by trivial
  · exact (pq_use _).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => by trivial
theorem pq_signed (c : Record p π) (sid : Digest) (h : Party p → Option (Head p)) (sg : Sigs p π) : PathN (signed enc c sid h sg) :=
  (Path.each' fun _ => pq_elim _ (by trivial) fun _ => pq_signedBy ..).map fun _ _ => by trivial
theorem pq_opened (c : Committee p) (j : Party p) (r : ℕ) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) : PathN (opened c j r b D h w) :=
  (Path.each' fun _ => pq_hash _).bind fun _ _ =>
    (Path.each' fun _ => path_ite (fun _ => pq_elim _ (by trivial) fun _ => pq_gamma ..) fun _ => by trivial).bind fun _ _ => by trivial

variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem pq_test (x : Proc p π) (b : Batch p π) (D : Finset (Party p))
    (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) (sg : Sigs p π) (a : Party p → Option (π.kem.CT × Key)) :
    PathN (test enc mat x b D h w sg a) := by
  unfold test
  refine (pq_signed ..).bind fun v _ => path_ite (fun _ => by trivial) fun _ => (pq_opened ..).bind fun o _ => ?_
  obtain ⟨ok, γ⟩ := o
  refine path_ite (fun _ => by trivial) fun _ => (Path.each' fun i => pq_elim _ (by trivial) fun _ => pq_unmask ..).bind fun keys _ => ?_
  refine path_ite (fun _ => (Path.each' fun i => path_ite (fun _ => pq_signOn ..) fun _ => by trivial).bind fun _ _ => by trivial) fun _ => ?_
  refine (Path.each' fun i => ?_).bind fun _ _ => path_ite (fun _ => ?_) fun _ => by trivial
  · split
    · exact (pq_ask (by trivial)).map fun _ _ => by trivial
    · trivial
  · split
    · exact Path.bind (mid := fun _ => True) trivial fun _ _ => (pq_hash _).map fun _ _ => by trivial
    · exact Path.bind (mid := fun _ => True) ((pq_hash _).map (post := fun _ => True) fun _ _ => by trivial) fun _ _ => (pq_hash _).map fun _ _ => by trivial
theorem pq_vouching (locked : Bool) (sid V : Digest) : PathN (vouching (p := p) (π := π) locked sid V) := pq_hash _
theorem pq_sharing (locked : Bool) (shown : ℕ) (sid V : Digest) (v : List Fq) :
    PathN (sharing (p := p) (π := π) locked shown sid V v) := (pq_hash _).bind fun _ _ => pq_hash _
theorem pq_allowed (c : Record p π) (approved : Option Digest) (key : Digest × Digest) (m : Bytes) (σ : Option (Sigs p π)) :
    PathN (allowed enc c approved key m σ) := by
  cases σ with
  | none => exact (pq_hash _).map fun _ _ => by trivial
  | some σ => exact (pq_hash _).bind fun _ _ => (Path.each' fun _ => pq_checked ..).map fun _ _ => by trivial
theorem pq_reach (σ : Drawn p π) (x : Proc p π) : PathN (reach σ x) :=
  (Path.each' fun _ => path_ite (fun _ => pq_linkTo ..) fun _ => by trivial).map fun _ _ => by trivial
theorem pq_signGifts (i : Party p) (d : Duty p π) (sid V : Digest) (w) : PathN (signGifts enc i d sid V w) :=
  (Path.mapM _ fun _ _ => pq_elim _ (by trivial) fun _ => pq_hash _).bind fun _ _ => (pq_signOn ..).bind fun _ _ => by trivial

theorem pq_welcome (σ : Drawn p π) (disk j who key c links sid V gifts n) : PathN (welcome enc σ disk j who key c links sid V gifts n) := by
  unfold welcome
  refine (pq_named _).bind fun ⟨_, _⟩ _ => (pq_named _).bind fun ⟨_, _⟩ _ => ?_
  dsimp only
  split
  swap
  · trivial
  exact (pq_sound ..).bind fun _ _ => path_ite (fun _ => by trivial) fun _ => (pq_hash _).bind fun _ _ => (pq_hash _).bind fun _ _ =>
    (Path.each' fun _ => pq_elim _ (by trivial) fun _ => (pq_hash _).bind fun _ _ => (pq_signedBy ..).bind fun _ _ => by trivial).bind fun _ _ =>
    (pq_hash _).bind fun _ _ => by trivial

/-- After a read of a gift at an address, each result meets `post` for that address. -/
def Once {α : Type} (post : Address → α → Prop) : Code p π α → Prop
  | .ret _ => True
  | .draw _ k => ∀ v, Once post (k v)
  | .ask x k => (∀ K ct sid V i j, x = .inr (.give K ct sid V i j) → ∀ v, Leaves (post (sid, i)) (k v)) ∧ ∀ v, Once post (k v)
section
variable {α β : Type} {post : Address → α → Prop}
theorem Once.after' {c : Code p π β} {f : β → Code p π α} {mid : β → Prop} (h : PathQ mid c) (hf : ∀ v, mid v → Once post (f v)) :
    Once post (c >>= f) := by
  induction c with
  | ret v => exact hf v h
  | draw l k ih => exact fun v => ih v (h v)
  | ask x k ih => exact ⟨fun _ _ _ _ _ _ e => by subst e; exact h.1.elim, fun v => ih v (h.2 v trivial)⟩
theorem Once.after {c : Code p π β} {f : β → Code p π α} (h : PathN c) (hf : ∀ v, Once post (f v)) : Once post (c >>= f) :=
  .after' h fun v _ => hf v
theorem Once.of_path {a : Address} {c : Code p π α}
    (h : Path (fun x => ∀ K ct sid V i j, x = .inr (.give K ct sid V i j) → (sid, i) = a) (fun _ _ => True) (post a) c) : Once post c := by
  induction c with
  | ret v => trivial
  | draw l k ih => exact fun v => ih v (h v)
  | ask x k ih => exact ⟨fun _ _ _ _ _ _ e v => h.1 _ _ _ _ _ _ e ▸ leaves_of_path (h.2 v trivial), fun v => ih v (h.2 v trivial)⟩
theorem Once.plain {c : Code p π α} (h : PathN c) : Once post c := by
  simpa using Once.after (f := pure) (post := post) h fun _ => trivial
end
/-- The process has sent the gifts of a resharing from the address. -/
def HasGiven (s : State p π) (a : Address) : Prop := ∃ x, DealerAt s a x ∧ (∃ name n, x.duty.job = .reshare name n) ∧ Told x
theorem once_step {n : ℕ} {x : Proc p π} {b : Batch p π} (mv : Move p π) {t : State p π} (hx : t.procs[n]? = some x) (hb : x.batch = some b) :
    Once (fun a r => HasGiven r.2 a) (step enc mat Γ H E n x b mv t) := by
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · refine .plain ?_
    split
    · exact (pq_signedBy ..).bind fun _ _ => path_ite (fun _ => by trivial) fun _ => (pq_masked ..).bind fun _ _ => by trivial
    · trivial
  · exact .plain (path_ite (fun _ => (pq_use _).map fun _ _ => by trivial) fun _ => by trivial)
  · exact .plain ((pq_hash _).bind fun _ _ => path_ite (fun _ => by trivial) fun _ => (pq_tagsOn ..).map fun _ _ => by trivial)
  · exact .plain ((pq_hash _).bind fun _ _ => (pq_valid ..).bind fun _ _ => by trivial)
  · exact .plain (path_ite (fun _ => by trivial) fun _ => (pq_test mat ..).map fun _ _ => by trivial)
  split
  swap
  · trivial
  split
  · refine .plain ((Path.mapM _ fun _ _ => pq_elim _ (by trivial) fun _ => pq_hash _).bind fun _ _ => ?_)
    split
    · refine path_ite (fun _ => by trivial) fun _ => (Path.mapM _ fun _ _ => ?_).bind fun _ _ => by trivial
      split
      · exact path_ite (fun _ => pq_part ..) fun _ => by trivial
      · trivial
    · trivial
  · refine .plain ?_
    split
    · exact path_ite (fun _ => (pq_hash _).map fun _ _ => by trivial) fun _ => by trivial
    · trivial
  · refine .plain ?_
    split
    · exact (pq_ask (by trivial)).bind fun _ _ => (pq_hash _).map fun _ _ => by trivial
    · trivial
  · refine .plain ((pq_vouching ..).bind fun _ _ => ?_)
    split
    · exact (pq_tagsOn ..).map fun _ _ => by trivial
    · trivial
  · refine .plain ((pq_vouching ..).bind fun _ _ => ?_)
    split
    · exact (pq_valid ..).bind fun _ _ => path_ite (fun _ => (pq_hash _).map fun _ _ => by trivial) fun _ => by trivial
    · trivial
  · refine .plain ((pq_allowed ..).bind fun _ _ => ?_)
    split
    · exact path_ite (fun _ => (pq_hash _).map fun _ _ => by trivial) fun _ => by trivial
    · trivial
  · refine .after (pq_sharing ..) fun y => ?_
    split
    · exact .plain ((pq_tagsOn ..).bind fun _ _ => by trivial)
    · next name cs hj =>
      refine .after (pq_reach ..) fun links => ?_
      split
      swap
      · trivial
      have no {β : Type} {c : Code p π β} (h : PathN c) : Path (fun w => ∀ K ct sid V i j, w = .inr (.give K ct sid V i j) →
          (sid, i) = (b.sid, x.num x.party)) (fun _ _ => True) (fun _ => True) c :=
        h.mono (fun _ h _ _ _ _ _ _ e => by subst e; exact h.elim) fun _ => id
      refine .of_path (a := (b.sid, x.num x.party)) ((Path.each' fun l => ?_).bind fun _ _ => Path.bind_iff.2 (Path.map_iff.2 ((no (pq_hash _)).imp fun d _ =>
        (no (pq_signGifts ..)).bind fun _ _ => ?_)))
      · cases ‹Party p → Option (π.kem.CT × Key)› l with
        | none => trivial
        | some e => exact (Path.call fun _ _ _ _ _ _ e => by cases e; rfl).map fun _ _ => by trivial
      rw [Path.pure_iff]
      have lt := (List.getElem?_eq_some_iff.1 hx).1
      dsimp only
      split <;> exact ⟨_, ⟨⟨List.mem_of_getElem? (List.getElem?_set_self lt), rfl, congrArg (Option.map Batch.sid) hb⟩, rfl⟩, ⟨name, cs, hj⟩,
        _, rfl, List.mem_append_right _ List.mem_cons_self⟩
    · exact .plain ((pq_hash _).bind fun _ _ => by trivial)
    · trivial
  · refine .plain ((Path.each' fun _ => pq_sharing ..).bind fun _ _ => ?_)
    split
    · refine (pq_valid ..).bind fun _ _ => path_ite (fun _ => by trivial) fun _ => (pq_hash _).bind fun _ _ => ?_
      split
      · exact (pq_hash _).bind fun _ _ => (pq_hash _).bind fun _ _ => by trivial
      · trivial
    · trivial
  · trivial
theorem pq_enlist (σ : Drawn p π) (disk) (i : Party p) (job : Job) (c : Record p π) (links : Sigs p π) : PathN (enlist enc σ disk i job c links) := by
  unfold enlist
  dsimp only
  split
  · exact (pq_elim (post := fun _ => True) _ (by trivial) fun _ => (pq_hash _).bind fun _ _ => (pq_hash _).bind fun _ _ => by trivial).bind
      fun _ _ => by trivial
  · refine (pq_named _).bind fun ⟨_, _⟩ _ => (pq_sound ..).bind fun _ _ => path_ite (fun _ => ?_) fun _ => by trivial
    exact ((pq_hash _).map (post := fun _ => True) fun _ _ => by trivial).bind fun _ _ => by trivial
  · refine (pq_named _).bind fun ⟨_, _⟩ _ => (pq_sound ..).bind fun _ _ => path_ite (fun _ => ?_) fun _ => by trivial
    exact (pq_elim (post := fun _ => True) _ (by trivial) fun _ => (pq_hash _).bind fun _ _ => (pq_hash _).bind fun _ _ => by trivial).bind
      fun _ _ => by trivial
/-- The move is no dealing that runs. -/
def NoDeal (mv : Move p π) (t : State p π) : Prop := ∀ n M a o, mv = .deal n M a o → t.procs[n]? = none
variable [Inhabited π.kem.EK]
/-- A move other than a dealing or an arrival reads gifts only as a giver. -/
theorem once_drive (keys : Public p.N π) (mv : Move p π) (t : State p π) (hmv : NoDeal mv t)
    (hr : ∀ j who key c links sid V g n, mv ≠ .receive j who key c links sid V g n) :
    Once (fun a r => HasGiven r.2 a) (drive enc mat Γ H E keys mv t) := by
  unfold drive
  split
  · refine .plain (Path.bind (mid := fun _ => True) ?_ fun _ _ => ?_)
    · exact (pq_elim _ (by trivial) fun _ => pq_hash _).bind fun _ _ => pq_hash _
    · split
      · exact (pq_use _).bind fun _ _ => (pq_signOn ..).bind fun _ _ => by trivial
      · trivial
  · exact .plain ((pq_use _).map fun _ _ => by trivial)
  · exact .plain (path_ite (fun _ => by trivial) fun _ => (pq_hash _).bind fun _ _ => (pq_signOn ..).bind fun _ _ => by trivial)
  · refine .plain ((pq_enlist ..).bind fun _ _ => ?_)
    split
    · exact path_ite (fun _ => by trivial) fun _ => (Path.closed _).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ =>
        (pq_signOn ..).bind fun _ _ => by trivial
    · trivial
  · exact (hr _ _ _ _ _ _ _ _ _ rfl).elim
  · trivial
  · refine .plain ?_
    split
    · exact (pq_hash _).map fun _ _ => by trivial
    · trivial
  · next n M a o x e => exact absurd ((hmv n M a o rfl).symm.trans e) (by simp)
  · next x _ _ _ _ _ _ _ _ hx =>
    cases hb : x.batch with
    | none => trivial
    | some b => exact once_step mat Γ H E _ hx hb
  · trivial
omit [Inhabited π.kem.EK] in
/-- The sieve changes only proofs. -/
theorem pq_sieve (m : Mem p π) (mv : Move p π) :
    PathQ (fun mv' => mv' = mv ∨ (mv' matches .pass .. | .take .. | .disclose ..)) (sieve Γ H E m mv) := by
  unfold sieve
  split
  · split
    · split
      · exact .inl rfl
      · split
        · exact (pq_vouching ..).map fun _ _ => .inr rfl
        · exact (Path.each' fun _ => pq_sharing ..).map fun _ _ => .inr rfl
        · exact (pq_hash _).map fun _ _ => .inr rfl
        · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl
end Gyre.Records.Typed.Lifted.Redraw
