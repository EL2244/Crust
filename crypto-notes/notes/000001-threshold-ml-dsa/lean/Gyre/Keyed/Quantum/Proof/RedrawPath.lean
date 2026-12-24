import Gyre.Keyed.Quantum.Proof.RedrawBase
/-! # What honest code reads outside dealing

Outside a dealing, honest code reads the stream of an honest dealer only at a dealt address, and signs no header. A member reads
streams at its test, and only of dealers whose signed headers it has checked. Before a clash, the digest of such a header names a
dealt address, so the answers meet `AnsQ` until then. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- Some process of `i` has dealt in the batch `sid`. -/
def Dealt (s : State p π) (sid : Digest) (i : Party p) : Prop := ∃ x ∈ s.procs, x.party = i ∧ x.batch.map (·.sid) = some sid
variable (enc : Use × Digest → Bytes) (s : State p π) (l₀ : Log p π)
/-- The digests of the headers that the honest party `i` has made, as the list shows them. -/
def Heads (i : Party p) (d : Digest) : Prop :=
  ∃ x ∈ s.procs, x.party = i ∧ ∃ b ∈ x.batch, ∃ h ∈ x.own, (Node.head b.sid i h.1, d) ∈ l₀
/-- The calls of honest code outside dealing: streams only at dealt addresses, and no header signed. -/
def OkQ : Service p.N π ⊕ In p π → Prop
  | .inr (.stream _ sid i _) => i ∈ p.C ∨ Dealt s sid i
  | .inl (.sign _ m) => ∀ d, m ≠ enc (.header, d)
  | _ => True
/-- The answers before a clash: a header of an honest party verifies only on the digests of its own headers, and such a digest
is that of a header of a dealt address. -/
def AnsQ : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inl (.verify i m _), r => r → i ∈ p.C ∨ ∀ d, m = enc (.header, d) → Heads s l₀ i d
  | .inr (.hash (.head sid i _)), d => Heads s l₀ i d → Dealt s sid i
  | _, _ => True
abbrev PathQ {α : Type} (post : α → Prop) (c : Code p π α) : Prop := Path (OkQ enc s) (AnsQ enc s l₀) post c

variable {enc s l₀}
theorem pq_ask {y : In p π} (h : OkQ enc s (.inr y)) : PathQ enc s l₀ (fun _ => True) (ask y) := ⟨h, fun _ _ => trivial⟩
theorem pq_use {y : Service p.N π} (h : OkQ enc s (.inl y)) : PathQ enc s l₀ (fun _ => True) (use y) := ⟨h, fun _ _ => trivial⟩
theorem pq_hash (x : Node p π) : PathQ enc s l₀ (fun _ => True) (hash x) := pq_ask trivial
theorem header_ne (inj : Function.Injective enc) {u : Use} (hu : u ≠ .header) (d : Digest) : ∀ d', enc (u, d) ≠ enc (.header, d') :=
  fun _ e => hu (congrArg Prod.fst (inj e))
theorem pq_signOn (inj : Function.Injective enc) (i : Party p) {u : Use} (hu : u ≠ .header) (x : Node p π) :
    PathQ enc s l₀ (fun _ => True) (signOn enc i u x) :=
  (pq_hash x).bind fun d _ => pq_use (header_ne inj hu d)
theorem pq_checked (i : Party p) (u : Use) (d : Digest) (sg : Option π.sig.Sig) :
    PathQ enc s l₀ (fun r => r → i ∈ p.C ∨ (u = .header → Heads s l₀ i d)) (checked enc i u d sg) := by
  cases sg with
  | none => exact False.elim
  | some sg => exact (Path.call trivial).imp fun r h hr => (h hr).imp id fun h' e => h' d (by rw [e])
theorem pq_signedBy (i : Party p) (u : Use) (x : Node p π) (sg : Option π.sig.Sig) :
    PathQ enc s l₀ (fun _ => True) (signedBy enc i u x sg) :=
  (pq_hash x).bind fun d _ => (pq_checked i u d sg).imp fun _ _ => trivial
theorem pq_signedBy_head (i : Party p) (sid : Digest) (k : Head p) (sg : Option π.sig.Sig) :
    PathQ enc s l₀ (fun r => r → i ∈ p.C ∨ Dealt s sid i) (signedBy enc i .header (.head sid i k) sg) :=
  (Path.call (ok := OkQ enc s) (ans := AnsQ enc s l₀) (x := .inr (.hash (.head sid i k))) trivial).bind fun d hd =>
    (pq_checked i .header d sg).imp fun _ h hr => (h hr).imp id fun h' => hd (h' rfl)
theorem pq_tagsOn (x : Proc p π) (sid y : Digest) : PathQ enc s l₀ (fun _ => True) (tagsOn x sid y) :=
  Path.each' fun l => by
    cases x.keys l with
    | none => trivial
    | some k => exact (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).map fun _ _ => trivial
theorem pq_valid (x : Proc p π) (b : Batch p π) (y : Party p → Digest) (τ : Proofs p π) :
    PathQ enc s l₀ (fun _ => True) (valid enc x b y τ) :=
  (Path.each' fun i => by
    split
    · exact (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).map fun _ _ => trivial
    · exact (pq_checked ..).imp fun _ _ => trivial
    · trivial).map fun _ _ => trivial
theorem pq_part (x : Proc p π) (sid g : Digest) (G : Finset (Party p)) (b : ℕ) (a : List Fq) :
    PathQ enc s l₀ (fun _ => True) (part x sid g G b a) :=
  Path.foldlM _ (fun _ _ _ => by
    exact (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => trivial) _
theorem pq_masked (b : Bool) (c : π.kem.CT × Key) (sid : Digest) (i l : Party p) (κ : Digest) (k : Key) :
    PathQ enc s l₀ (fun _ => True) (masked b c sid i l κ k) := (pq_ask (by trivial)).map fun _ _ => trivial
theorem pq_gamma (sid : Digest) (i : Party p) (d : List Digest) : PathQ enc s l₀ (fun _ => True) (gamma sid i d) :=
  (pq_hash _).bind fun _ _ => pq_ask (by trivial)
theorem pq_unmask (x : Proc p π) (b : Batch p π) (i : Party p) (w : Parcel π) (a : Option (π.kem.CT × Key)) :
    PathQ enc s l₀ (fun _ => True) (unmask x b i w a) := by
  unfold unmask
  dsimp only
  split
  · exact (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => trivial
  · exact (pq_use (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ => trivial
theorem pq_signed (sid : Digest) (h : Party p → Option (Head p)) (sg : Sigs p π) :
    PathQ enc s l₀ (fun r => r → ∀ i, (h i).isSome → i ∈ p.C ∨ Dealt s sid i) (signed enc sid h sg) := by
  unfold signed
  refine (Path.each (P := fun i r => r → (h i).isSome → i ∈ p.C ∨ Dealt s sid i) fun i => ?_).map fun v hv hall i hi => hv i (hall i) hi
  cases e : h i with
  | none => exact fun _ hi => by cases hi
  | some k => exact (pq_signedBy_head i sid k (sg i)).imp fun r h' hr _ => h' hr
theorem pq_opened (j : Party p) (r : ℕ) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) : PathQ enc s l₀ (fun o => o.1 → ∀ i, (w i).isSome → (h i).isSome) (opened j r b D h w) := by
  unfold opened
  refine (Path.each' fun i => pq_hash _).bind fun d _ => (Path.each' fun i => ?_).bind fun γ _ => ?_
  · cases h i with
    | none => trivial
    | some k => exact pq_gamma ..
  · rw [Path.pure_iff]
    intro o i hw
    have := o.2.2.2 i
    cases e : h i with
    | none => rw [e] at this; simp [this.2] at hw
    | some k => rfl

variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem pq_test (inj : Function.Injective enc) (c : Record p π) (x : Proc p π) (b : Batch p π) (D : Finset (Party p))
    (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) (sg : Sigs p π) (a : Party p → Option (π.kem.CT × Key)) :
    PathQ enc s l₀ (fun _ => True) (test enc mat c x b D h w sg a) := by
  unfold test
  refine (pq_signed (enc := enc) (s := s) (l₀ := l₀) b.sid h sg).bind fun v hv => ?_
  try dsimp only
  split
  · trivial
  rename_i hsig
  have hd : ∀ i, (h i).isSome → i ∈ p.C ∨ Dealt s b.sid i := hv (not_not.1 hsig)
  refine (pq_opened x.party (rows x.job b.M) b D h w).bind fun o ho => ?_
  obtain ⟨ok, γ⟩ := o
  try dsimp only
  split
  · trivial
  rename_i hok
  have hw : ∀ i, (w i).isSome → (h i).isSome := ho (not_not.1 hok).1
  refine (Path.each' fun i => ?_).bind fun keys _ => ?_
  · cases w i with
    | none => trivial
    | some a' => exact pq_unmask ..
  try dsimp only
  split
  · refine (Path.each' fun i => ?_).bind fun _ _ => trivial
    split
    · exact pq_signOn inj _ (by intro e; cases e) _
    · trivial
  refine (Path.each' fun i => ?_).bind fun _ _ => ?_
  · split
    · next k a' e1 e2 => exact (pq_ask (y := .stream k b.sid i x.party) (hd i (hw i (by simp [e2])))).map fun _ _ => trivial
    · trivial
  split
  · split
    · exact Path.bind (mid := fun _ => True) trivial fun _ _ => (pq_hash _).map fun _ _ => trivial
    · exact Path.bind (mid := fun _ => True) ((pq_hash _).map (post := fun _ => True) fun _ _ => trivial) fun _ _ => (pq_hash _).map fun _ _ => trivial
  · trivial

theorem pq_elim {γ α : Type} {post : α → Prop} (o : Option γ) {a : Code p π α} {f : γ → Code p π α} (ha : PathQ enc s l₀ post a)
    (hf : ∀ c, PathQ enc s l₀ post (f c)) : PathQ enc s l₀ post (o.elim a f) := by
  cases o
  · exact ha
  · exact hf _
theorem pq_vouching (locked : Bool) (sid V : Digest) : PathQ enc s l₀ (fun _ => True) (vouching locked sid V) := pq_hash _
theorem pq_sharing (locked : Bool) (shown : ℕ) (sid V : Digest) (v : List Fq) :
    PathQ enc s l₀ (fun _ => True) (sharing locked shown sid V v) := (pq_hash _).bind fun _ _ => pq_hash _
theorem pq_allowed (approved : Option Digest) (key : Digest × Digest) (m : Bytes) (σ : Option (Sigs p π)) :
    PathQ enc s l₀ (fun _ => True) (allowed enc approved key m σ) := by
  cases σ with
  | none => exact (pq_hash _).map fun _ _ => trivial
  | some σ => exact (pq_hash _).bind fun _ _ => (Path.each' fun _ => (pq_checked ..).imp fun _ _ => trivial).map fun _ _ => trivial
theorem pq_step (inj : Function.Injective enc) (c₀ : Record p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (mv : Move p π)
    (t : State p π) : PathQ enc s l₀ (fun _ => True) (step enc mat Γ H E c₀ n x b mv t) := by
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · split
    · refine (pq_signedBy ..).bind fun _ _ => ?_
      split
      · trivial
      · exact (pq_masked ..).bind fun _ _ => trivial
    · trivial
  · split
    · exact Path.map (pq_use (by exact header_ne inj (u := .statement) (by intro e; cases e) _)) fun _ _ => trivial
    · trivial
  · refine (pq_hash _).bind fun _ _ => ?_
    split
    · trivial
    · exact (pq_tagsOn ..).map fun _ _ => trivial
  · exact (pq_hash _).bind fun _ _ => (pq_valid ..).bind fun _ _ => trivial
  · split
    · trivial
    · exact (pq_test mat inj ..).map fun _ _ => trivial
  split
  swap
  · trivial
  split
  · refine (Path.mapM _ fun _ _ => ?_).bind fun _ _ => ?_
    · exact pq_elim _ trivial fun _ => pq_hash _
    split
    · split
      · trivial
      refine (Path.mapM _ fun _ _ => ?_).bind fun _ _ => trivial
      split
      · split
        · exact pq_part ..
        · trivial
      · trivial
    · trivial
  · split
    · split
      · exact (pq_hash _).map fun _ _ => trivial
      · trivial
    · trivial
  · split
    · exact (pq_ask (by trivial)).bind fun _ _ => (pq_hash _).map fun _ _ => trivial
    · trivial
  · refine (pq_vouching ..).bind fun _ _ => ?_
    split
    · exact (pq_tagsOn ..).map fun _ _ => trivial
    · trivial
  · refine (pq_vouching ..).bind fun _ _ => ?_
    split
    · refine (pq_valid ..).bind fun _ _ => ?_
      split
      · exact (pq_hash _).map fun _ _ => trivial
      · trivial
    · trivial
  · refine (pq_allowed ..).bind fun _ _ => ?_
    split
    · split
      · exact (pq_hash _).map fun _ _ => trivial
      · trivial
    · trivial
  · refine (pq_sharing ..).bind fun _ _ => ?_
    split
    · exact (pq_tagsOn ..).bind fun _ _ => trivial
    · exact (pq_hash _).bind fun _ _ => trivial
    · trivial
  · refine (Path.each' fun _ => pq_sharing ..).bind fun _ _ => ?_
    split
    · refine (pq_valid ..).bind fun _ _ => ?_
      split
      · trivial
      refine (pq_hash _).bind fun _ _ => ?_
      split
      · exact (pq_hash _).bind fun _ _ => (pq_hash _).bind fun _ _ => trivial
      · trivial
    · trivial
  · trivial

theorem pq_drive (inj : Function.Injective enc) (keys : Public p.N π) (mv : Move p π) (t : State p π)
    (hmv : ∀ n M a o, mv = .deal n M a o → t.record = none ∨ t.procs[n]? = none) :
    PathQ enc s l₀ (fun _ => True) (drive enc mat Γ H E keys mv t) := by
  unfold drive
  split
  · split
    · exact (pq_signOn inj _ (by intro e; cases e) _).map fun _ _ => trivial
    · trivial
  · split
    · exact (Path.each' fun _ => by exact pq_use (by trivial)).map fun _ _ => trivial
    · trivial
  · exact Path.map (pq_use (by exact header_ne inj (u := .certificate) (by intro e; cases e) _)) fun _ _ => trivial
  · exact pq_elim _ trivial fun _ => (pq_hash _).bind fun _ _ => (pq_signOn inj _ (by intro e; cases e) _).bind fun _ _ => trivial
  · refine (Path.each' fun _ => pq_signedBy ..).bind fun _ _ => ?_
    try dsimp only
    split
    · split
      · trivial
      refine Path.bind (mid := fun _ => True) ?_ fun td _ => ?_
      · unfold naming
        split
        · exact (pq_hash _).map fun _ _ => trivial
        · exact (pq_hash _).bind fun _ _ => (pq_hash _).map fun _ _ => trivial
      · exact (Path.closed _).bind fun _ _ => (pq_ask (by trivial)).bind fun _ _ =>
          (pq_signOn inj _ (by intro e; cases e) _).bind fun _ _ => trivial
    · trivial
  · trivial
  · split
    · exact (pq_hash _).map fun _ _ => trivial
    · trivial
  · rename_i n M a o c x e1 e2
    rcases hmv n M a o rfl with e | e
    · simp [e] at e1
    · simp [Move.proc, e] at e2
  · exact pq_elim _ trivial fun _ => pq_step mat Γ H E inj ..
  · trivial
theorem pq_sieve (m : Mem p π) (mv : Move p π) :
    PathQ enc s l₀ (fun mv' => ∀ n M a o, mv' = .deal n M a o → mv = .deal n M a o) (sieve Γ H E m mv) := by
  unfold sieve
  split
  · split
    · split
      · exact fun _ _ _ _ e => e
      · split
        · exact (pq_vouching ..).map fun _ _ _ _ _ _ e => by cases e
        · exact (Path.each' fun _ => pq_sharing ..).map fun _ _ _ _ _ _ e => by cases e
        · exact (pq_hash _).map fun _ _ _ _ _ _ e => by cases e
        · exact fun _ _ _ _ e => e
    · exact fun _ _ _ _ e => e
  · exact fun _ _ _ _ e => e
end Gyre.Keyed.Typed.Lifted
