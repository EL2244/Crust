import Graupel.Proof.Top.OutMu
import Graupel.Turns.Crew.Proof.MasksBase
/-! # Graupel by turns: the keys of the masks as a box, and the game as its caller -/
noncomputable section
namespace Graupel.Turns.Crew.Masks
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β : Type}

/-! ## Keys from pieces -/
section
variable (p : Secrets) (g : Piece → Key)
def gatePiece (view : Digest) (j towards : Party) : Piece := .gate (min p.id j) (max p.id j) view towards
def approvalOf (rid : Digest) (S : Finset Party) (μ : Bytes) (j towards : Party) : Approval :=
  ⟨⟨min p.id j, max p.id j, p.handle, towards⟩, rid, S, μ⟩
def gateAt (view : Digest) (j towards : Party) : Key :=
  if j ∈ C then F.prf (p.keys j) (.gate (min p.id j) (max p.id j) view towards) else g (gatePiece p view j towards)
def approvalAt (rid : Digest) (S : Finset Party) (μ : Bytes) (j towards : Party) : Key := let x := approvalOf p rid S μ j towards
  if j ∈ C then F.approve (F.approvalKey (p.keys j) x.toDirection) x else g (.approval x)
def listed (D : Finset Party) (f : Party → Key) : ByParty Key := fun j => if j ∈ D then some (f j) else none
def keysAt (x : Session) : Key × Key := (xorAll (listed (x.crew.erase p.id) fun j => gateAt F C p g x.view j p.id),
  xorAll (listed (x.signers \ x.crew) fun j => approvalAt F C p g x.rid x.signers x.μ j p.id))
def pieces (x : Session) : List Piece := ((x.crew.erase p.id \ C).toList.map fun j => gatePiece p x.view j p.id) ++
  ((x.signers \ x.crew) \ C).toList.map fun j => .approval (approvalOf p x.rid x.signers x.μ j p.id)
theorem mem_pieces {x c} : c ∈ pieces C p x ↔ ∃ j ∉ C, j ∈ x.crew.erase p.id ∧ c = gatePiece p x.view j p.id ∨
    j ∈ x.signers \ x.crew ∧ c = .approval (approvalOf p x.rid x.signers x.μ j p.id) := by
  simp only [pieces, List.mem_append, List.mem_map, mem_toList, mem_sdiff (s := _ \ _), mem_sdiff (s := erase ..)]
  constructor
  · rintro (⟨j, a, rfl⟩ | ⟨j, a, rfl⟩); exacts [⟨j, a.2, .inl ⟨a.1, rfl⟩⟩, ⟨j, a.2, .inr ⟨a.1, rfl⟩⟩]
  · rintro ⟨j, a, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩; exacts [.inl ⟨j, ⟨b, a⟩, rfl⟩, .inr ⟨j, ⟨b, a⟩, rfl⟩]
theorem keysAt_reads {x g g'} (h : ∀ c ∈ pieces C p x, g c = g' c) : keysAt F C p g x = keysAt F C p g' x := by
  refine Prod.ext (congrArg xorAll (funext fun j => ?_)) (congrArg xorAll (funext fun j => ?_)) <;>
    simp only [listed, gateAt, approvalAt] <;> split_ifs with a b <;> try rfl
  · rw [h _ ((mem_pieces ..).2 ⟨j, b, .inl ⟨a, rfl⟩⟩)]
  · rw [h _ ((mem_pieces ..).2 ⟨j, b, .inr ⟨a, rfl⟩⟩)]
theorem pair_inj {i j k : Party} (a : min i j = min i k) (b : max i j = max i k) : j = k := by
  have := congrArg Fin.val a; have := congrArg Fin.val b
  simp only [Fin.coe_min, Fin.coe_max] at *; exact Fin.ext (by omega)
theorem listed_update {D : Finset Party} {f : Key → Party → Key} {j : Party} (m : j ∈ D) (at' : ∀ v, f v j = v)
    (off : ∀ v k, k ≠ j → f v k = f 0 k) (v : Key) : xorAll (listed D (f v)) = xor v (xorAll (update (listed D (f 0)) j none)) := by
  rw [xor_comm', ← xorAll_update]
  refine congrArg xorAll (funext fun k => ?_)
  by_cases e : k = j
  · subst e; rw [update_self, listed, if_pos m, at']
  · rw [update_of_ne e, listed, listed, off v k e]
theorem one_key {P : Key → Prop} {c k : Key} (h : ∀ v, P v → xor v c = k) : ((unif Key).map P) True ≤ .ofReal (1 / 2 ^ 256) := by
  rw [PMF.map_apply]
  refine (ENNReal.tsum_le_tsum fun v => ?_).trans ((tsum_ite_eq (xor k c) fun v => unif Key v).trans_le ?_)
  · split_ifs with a b
    exacts [le_rfl, (b (by rw [← h v (a ▸ trivial), xor_twice])).elim, zero_le, le_rfl]
  · rw [PMF.uniformOfFintype_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div]
    refine le_of_eq (congrArg _ ?_)
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
theorem keysAt_spread {x c} (mem : c ∈ pieces C p x) (k : Key × Key) :
    ((unif Key).map fun v => some (keysAt F C p (update g c v) x) = some k) True ≤ .ofReal (1 / 2 ^ 256) := by
  obtain ⟨j, no, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩ := (mem_pieces ..).1 mem
  · refine one_key (k := k.1) fun v e => (listed_update (f := fun v i => gateAt F C p (update g _ v) x.view i p.id) m
      (fun v => by rw [gateAt, if_neg no, update_self]) (fun v i ne => ?_) v).symm.trans (congrArg Prod.fst (Option.some.inj e))
    have : gatePiece p x.view i p.id ≠ gatePiece p x.view j p.id := fun e => ne (by
      injection e with a b; exact pair_inj a b)
    simp only [gateAt, update_of_ne this]
  · refine one_key (k := k.2) fun v e => (listed_update (f := fun v i => approvalAt F C p (update g _ v) x.rid x.signers x.μ i p.id) m
      (fun v => by simp only [approvalAt, if_neg no, update_self]) (fun v i ne => ?_) v).symm.trans (congrArg Prod.snd (Option.some.inj e))
    have : Piece.approval (approvalOf p x.rid x.signers x.μ i p.id) ≠ .approval (approvalOf p x.rid x.signers x.μ j p.id) :=
      fun e => ne (pair_inj (congrArg (·.lo) (Piece.approval.inj e)) (congrArg (·.hi) (Piece.approval.inj e)))
    simp only [approvalAt, update_of_ne this]
end

/-! ## The box -/
abbrev Start := Given E × Conf F Z
def Start.secrets {F : Primitives E} {Z : Sizes} (ω : Start F Z) (i : Party) : Secrets := (ω.2.state i : State E).secrets
abbrev box : Sealed.Setting where
  O := Cell ⊕ Name
  C := Piece
  N := Key
  K := Key × Key
  X := Spot
  Y := Opener
  Ω := Start F Z
  V := Two Cell.Ans fun _ => Opener
  ν | .inl c => c.dist | .inr _ => unif Opener
  start := opening F Z C fun z => call (Sum.inl (Sum.inl z))
  needs ω x := if x.1.party ∈ C then [] else pieces C (ω.secrets x.1.party) x.1
  key ω x g := if x.1.party ∈ C then none else some (keysAt F C (ω.secrets x.1.party) g x.1)
theorem box_fits : (box F Z C).Fits (1 / 2 ^ 256) where
  countable := by rintro (_ | _) <;> infer_instance
  reads ω x g g' h := by
    dsimp only at h ⊢
    split_ifs at h ⊢
    exacts [rfl, congrArg some (keysAt_reads F C _ h)]
  spread ω x g k c m := by
    dsimp only at m ⊢
    split_ifs at m ⊢
    · cases m
    · exact keysAt_spread F C _ g m k

/-! ## The caller -/
/-- A call of the box, or a request to mask an opener. -/
abbrev Ask := Sealed.Call (box F Z C) ⊕ Spot × Opener
abbrev Ask.Ans : Ask F Z C → Type := Two (Sealed.Call.Reply (box F Z C)) fun _ => Opener
abbrev Asking := Prog (Ask F Z C) (Ask.Ans F Z C)
variable {F Z C}
def other (z : Cell ⊕ Name) : Asking F Z C (Two Cell.Ans (fun _ => Opener) z) :=
  call (R := Ask.Ans F Z C) (Sum.inl (Sealed.Call.other (S := box F Z C) z))
def piece (c : Piece) : Asking F Z C Key := call (Sum.inl (Sealed.Call.piece c))
def oraD : (z : Oracle) → Asking F Z C z.Ans
  | .inl z => other (.inl (.inl z))
  | .inr q => call (Sum.inl (Sealed.Call.ask q.keys (q.session, q.attempt)))
def hiddenD : (c : PrfCall) → Asking F Z C c.Ans
  | (_, .gate lo hi view towards) => piece (.gate lo hi view towards)
  | (_, .coins i _ .wOpener x) => other (.inr (i, x.view, x.attempt))
  | c => other (.inl (.inr c))
def answersD (p : Secrets) := routed F C (oraD (F := F) (Z := Z) (C := C)) hiddenD (fun x => piece (.approval x)) p
def openD (r : ℕ) (S : Finset Party) (rid : Digest) (I : Finset Attempt) (msg : Bytes) (s : State E) :
    Asking F Z C (Output × State E) := match s.run r, s.batch rid with
  | .idle, some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
      let p := s.secrets; let A := t.signers
      let μ ← digest (fun y => oraD (.inl (.H y))) p.table.pk msg
      let session : Session := ⟨F.hash (.request view I (code S ++ μ)), p.id, rid, A, S, μ⟩
      let others ← (among (A.erase p.id) fun j => gateValue p session.view j j).via (answersD p)
      let taken a := if a ∈ I then kept a else none
      let masked ← each 56 fun a => (taken a).elim (pure none) fun k =>
        some <$> call (R := Ask.Ans F Z C) (Sum.inr ((session, a), k.opener))
      pure (.openers session.view A masked others, (s.put r (.opened t rid session.view μ x taken)).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a))
    else pure (.other .refused, s)
  | _, _ => pure (.other .refused, s)
def actD (r : ℕ) : Input → State E → Asking F Z C (Output × State E)
  | .opening S rid I msg, s => openD r S rid I msg s
  | .approval S rid D msg, s => (step Z s r (.approval S rid D msg)).via (answersD s.secrets)
  | .other x, s => (step Z s r (.other x)).via (answersD s.secrets)
def verdictD (aim : Aim F Z α) (a : α) (w : Log (scheme F Z)) : Asking F Z C Bool :=
  (fun b => decide b) <$> (aim a w).via fun y => oraD (.inl (.H y))
def hostD := hosting F Z (fun z _ (u : Unit) => (·, u) <$> oraD (F := F) (Z := Z) (C := C) z) fun r x s _ u => (·, u) <$> actD r x s
def caller (aim : Aim F Z α) (A : Adversary F Z α) (ω : Start F Z) : Asking F Z C Bool :=
  (A ω.1).serve hostD (ω.2, ()) >>= fun r => verdictD aim r.1 r.2.1.log
def down : (x : Ask F Z C) → Prog (Sealed.Call (box F Z C)) (Sealed.Call.Reply (box F Z C)) (x.Ans F Z C)
  | .inl c => call c
  | .inr (x, r) => xor r <$> call (R := Sealed.Call.Reply (box F Z C)) (Sealed.Call.eval x)

/-! ## Its calls -/
def counts : Ask F Z C → Bool | .inl c => c.counts | .inr _ => false
def Free (x : Ask F Z C) : Prop := counts x = false
theorem free_call {x : Ask F Z C} (h : counts x = false) : Only Free (call x : Asking F Z C _) := only_call h
theorem free_of {p : Asking F Z C β} (h : Only Free p) : Law.Calls counts p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by rw [show counts x = false from h.1]; rfl, fun r => by rw [show counts x = false from h.1]; exact ih r (h.2 r)⟩
/-- Calls that are no masks. -/
def NoMask : Call E ⊕ Extra → Prop | .inr (.mask _) => False | _ => True
theorem answersD_free (p : Secrets) (x) (h : NoMask x) : Only Free (answersD (F := F) (Z := Z) (C := C) p x) := by
  rcases x with (z | y | ⟨j, y⟩) | q | ⟨j, y⟩
  · exact free_call rfl
  · trivial
  · refine Only.ite trivial ?_
    rcases y with _ | _ | ⟨_, _, u, _⟩
    exacts [free_call rfl, free_call rfl, by cases u <;> exact free_call rfl]
  · exact h.elim
  · exact Only.ite trivial (free_call rfl)
theorem noMask_old (p : Graupel.Code E β) : Only NoMask (old p) := (only_true p).via fun _ _ => only_call trivial
theorem noMask_among {D f} (h : ∀ j, Only NoMask (f j)) : Only NoMask (among (E := E) D f) :=
  only_each fun j => Only.ite (h j).map trivial
theorem noMask_gate (p view j k) : Only NoMask (gateValue (E := E) p view j k) := only_call trivial
theorem noMask_approval (p rid S μ j k) : Only NoMask (approvalValue (E := E) p rid S μ j k) := only_call trivial
theorem actD_free (r x s) : Only Free (actD (F := F) (Z := Z) (C := C) r x s) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [actD, openD]
    split
    swap; · trivial
    refine Only.ite ?_ trivial
    refine (only_digest (fun _ => free_call rfl) ..).bind fun μ => ?_
    refine Only.bind ((noMask_among fun _ => noMask_gate ..).via (answersD_free _)) fun _ => ?_
    refine Only.bind (only_each fun a => ?_) fun _ => trivial
    dsimp only
    cases (if a ∈ I then _ else none : Option (Kept E))
    exacts [trivial, (free_call rfl).map]
  · refine Only.via (P := NoMask) ?_ (answersD_free _)
    rw [step]
    exact Only.ite ((noMask_old _).bind fun _ => (noMask_among fun _ => noMask_approval ..).map) trivial
  · exact Only.via (P := NoMask) (noMask_old _).map (answersD_free _)
theorem caller_calls (aim : Aim F Z α) {A : Adversary F Z α} {qH : ℕ} (h : ∀ x, Law.Calls Move.isOracle (A x) qH) (ω) :
    Law.Calls Sealed.Call.counts ((caller (C := C) aim A ω).via down) qH := by
  have one : Law.Calls counts (caller (C := C) aim A ω) qH := by
    refine calls_le (m := 0) (Out.Mu.calls_serveBy (fun x u => ?_) (h _) _) (fun r => free_of (Only.map
      ((only_true _).via fun _ _ => free_call rfl))) le_rfl
    obtain ⟨g, u⟩ := u
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · refine Law.calls_map.2 (Law.calls_map.2 ?_)
      cases z <;> exact calls_one _
    · rw [hostD, hosting_step]
      refine free_of (Only.ite (Only.map ?_) trivial)
      cases input Z (g.state i : State E).secrets x
      exacts [trivial, (actD_free ..).map]
    · trivial
    · exact x.elim
  have := calls_via (k := 1) (c' := Sealed.Call.counts) (r := down) one fun
    | .inl c => calls_call _ (one_mul _).ge
    | .inr _ => Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  rwa [one_mul] at this
end Graupel.Turns.Crew.Masks
