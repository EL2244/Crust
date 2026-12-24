import Aggregate.Counted.Proof.Planted.FlatDigest
import Aggregate.Counted.Witness.Flat
import Aggregate.Flat.Witness.DigestLive
import Aggregate.Flat3.Witness.Accepts
import Common.Laws
import Cost.Statement.Terms
/-! # Witnesses for the counted bounds on flat Moraine with a digest -/
noncomputable section
set_option maxRecDepth 20000
namespace Aggregate.Planted.Witness
open Classical Common Cost Form Fips204 Aggregate.Flat
open Cost.Data (code)
open Aggregate.Iop (Word)
variable {e : DigitReader Reader.Srt} {b : Bound}

/-! ## Claims -/
/-- The setting at 142 bits a round. -/
abbrev At (e : DigitReader Reader.Srt) (b : Bound) : Setting := flatDigest b (digestBy e) id
/-- A request for a signature, a read of a stream and the call of the hash on the empty list of keys. -/
def request : Move (At e b) 2 := .inl (.inl (.inl (0, [7])))
@[inherit_doc request] def reading : Move (At e b) 2 := .inl (.inr (fun _ => 0 : Addr))
@[inherit_doc request] def hashing : Move (At e b) 2 := .inr (none, .keys (none, Reader.cut []))
/-- A player that makes these three moves and outputs an empty claim. -/
def thrice : Player (At e b) 2 := fun _ => .ask request fun _ => .ask reading fun _ => .ask hashing fun _ => .ret (([], [], false, []), [])
/-- It meets the caps, and fails them with no move to honest parties, no request under a key, no read, no call of the hash, or too
few bits. -/
def DigestCapsMet : Prop := ∀ e b, let B := thrice (e := e) (b := b)
  Capped B ⟨1, 1, 1, 1, 128, 9, 0, 18⟩ ∧ ¬ Capped B ⟨0, 1, 1, 1, 128, 9, 0, 18⟩ ∧ ¬ Capped B ⟨1, 0, 1, 1, 128, 9, 0, 18⟩ ∧
  ¬ Capped B ⟨1, 1, 0, 1, 128, 9, 0, 18⟩ ∧ ¬ Capped B ⟨1, 1, 1, 0, 128, 9, 0, 18⟩ ∧ ¬ Capped B ⟨1, 1, 1, 1, 64, 9, 0, 18⟩
/-- At the stated prices no routine that is lent to a forger or a tester makes more calls than its fee, in either form. -/
def DigestPricesFair : Prop := ∀ b d ζ, (∀ e (ρ : Role (At e b)), (library ρ (digestPrices d ζ)).Fair) ∧
  ∀ e (ρ : Role (flatDigest b (wholeBy e) id)), (library ρ (digestPrices d ζ)).Fair
/-- Players lose nothing. If an adversary of the model lists keys that the code holds and at most 1,024 signers, some player has
the same advantage, with no more reads and no more calls of the hash. -/
def PlayersOf (S : ProofSystem (Table × Flat.Shown)) (words : List Word → S.Pf) [Data S.In] [Data S.Out] : Prop :=
  ∀ b U (A : Lazy.Reader (byDigest b S) U),
    (∀ pk s, Leaves (fun o => Forgers.Held (Flat.Shown.toClaim o.1).keys ∧ (Flat.Shown.toClaim o.1).signers.card ≤ 1024) (A pk s)) →
    ∃ B : Player (flatDigest b S words) U, advantage (reader B).whole.machine = advantage A.whole.machine ∧
      (∀ r, (∀ pk s, (A pk s).Calls (· matches .inl (.inr _)) r) → ∀ i, (B i).Calls (· matches .inl (.inr _)) r) ∧
      ∀ n, (∀ pk s, (A pk s).Calls (·.isRight) n) → ∀ i, (B i).Calls (·.isRight) n
@[inherit_doc PlayersOf] def DigestPlayers : Prop := (∀ e, PlayersOf (digestBy e) id) ∧ ∀ e, PlayersOf (wholeBy e) id
/-- Control: the game on the wire can be won. A player with no move meets caps and wins with a chance above 0. -/
def WonAt (S : ProofSystem (Table × Flat.Shown)) (words : List Word → S.Pf) [Data S.In] [Data S.Out] : Prop :=
  ∃ (B : Player (flatDigest Forgers.priced S words) 1) (o : ℕ), Capped B ⟨0, 0, 0, 0, 0, o, 0, 0⟩ ∧ 0 < advantage (reader B).whole.machine
@[inherit_doc WonAt] def DigestCanBeWon : Prop := (∀ e, WonAt (digestBy e) id) ∧ ∀ e, WonAt (wholeBy e) id
/-- The game does not turn on the extractor, in either form. -/
def DigestSameGame : Prop := ∀ b U, (∀ e e' (B : Player (At e b) U),
    advantage (reader (X := At e' b) B).whole.machine = advantage (reader B).whole.machine) ∧
  ∀ e e' (B : Player (flatDigest b (wholeBy e) id) U),
    advantage (reader (X := flatDigest b (wholeBy e') id) B).whole.machine = advantage (reader B).whole.machine
/-- A call on a node of a tree has at most 1,500 bits at 203 bits a round. -/
def NodeBits : Prop := ∀ e b U o p l r, (code (.inr (o, .node p l r) : Move (flatDigest b (wholeBy e) id) U)).size ≤ 1500

/-! ## Proofs -/
theorem digestCapsMet : DigestCapsMet := fun e b => by
  have a : (code (request : Move (At e b) 2)).size = 18 := by
    change 1 + (1 + (1 + (1 + (code ([7] : Bytes)).size + 1) + 1) + 1) + 1 = _; rw [Forgers.size_bytes]; rfl
  have c : (code (reading : Move (At e b) 2)).size = 71 := by
    change 1 + (Nat.size 1 + 1 + (code (List.ofFn (fun _ => 0 : Addr) : Bytes)).size + 1) + 1 = _
    rw [Forgers.size_bytes, List.length_ofFn, Nat.size_one]
  have d : (code (hashing : Move (At e b) 2)).size = 12 := by
    change Nat.size 1 + 1 + (1 + (Nat.size 2 + 1 + (1 + 1 + 1) + 1) + 1) + 1 = _; decide
  let i : (Fin 2 → (At e b).Γ.PK) × (At e b).F.Salt := (fun _ => ([] : Bytes), ())
  let z : (At e b).D.Entry := (fun _ => 0 : Ring.Stream)
  refine ⟨fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨by rw [a]; exact (by decide : 1 * 18 ≤ 128), fun _ => ⟨by rw [a, c]; exact (by decide : 1 * 71 ≤ 128 - 1 * 18), fun _ =>
      ⟨by rw [a, c, d]; exact (by decide : 1 * 12 ≤ 128 - 1 * 18 - 1 * 71), fun _ => trivial⟩⟩⟩,
    fun _ _ _ => show 9 ≤ 9 by decide, fun u => ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨by rw [a]; exact (by decide : 1 * 18 ≤ 18), fun _ =>
      ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _), fun _ => ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _), fun _ => trivial⟩⟩⟩⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact Nat.not_succ_le_zero 0 (h i).1.1
  · exact Nat.not_succ_le_zero 0 ((h i).2.2.2.2.2.1 0).1
  · exact Nat.not_succ_le_zero 0 ((h i).2.1.2 none).1
  · exact Nat.not_succ_le_zero 0 (((h i).2.2.1.2 none).2 z).1
  · have := ((h i).2.2.2.1.2 none).1
    rw [a, c] at this; exact absurd this (by decide : ¬ 1 * 71 ≤ 64 - 1 * 18)
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem more_calls {o : Q → Bool} : ∀ {p : Prog Q R α} {m n}, p.Calls o m → m ≤ n → p.Calls o n
  | .ret _, _, _, _, _ => trivial
  | .draw _ _, _, _, h, e => fun x => more_calls (h x) e
  | .ask _ _, _, _, h, e => ⟨h.1.trans e, fun r => more_calls (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem coded_calls [Data β] [Data Q] [∀ x, Data (R x)] : ∀ {p : Prog Q R β} {n},
    p.Calls (fun _ => true) n → (coded p).Calls (fun _ => true) n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun x => coded_calls (h x)
  | .ask _ _, _, h => ⟨h.1, fun w => by dsimp only; split_ifs; exacts [coded_calls (h.2 _), trivial]⟩
theorem boxed_calls [Data α] [Data β] [Data Q] [∀ x, Data (R x)] {f : α → Prog Q R β} {n}
    (h : ∀ a, (f a).Calls (fun _ => true) n) (v) : (boxed f v).Calls (fun _ => true) n := by
  unfold boxed; split_ifs; exacts [coded_calls (h _), trivial]
theorem closed_calls {n} : ∀ p : Closed α, p.Calls (fun _ => true) n
  | .ret _ => trivial | .draw _ k => fun x => closed_calls (k x) | .ask x _ => x.elim
theorem plain_calls [Data α] [Data β] (f : α → β) (v) {n} : (plain f v).Calls (fun _ => true) n :=
  boxed_calls (f := fun a => (pure (f a) : Closed β)) (fun _ => trivial) v
theorem map_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) : ∀ (p : Prog Q R α) s,
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s
  | .ret _, _ => rfl
  | .draw l k, s => congrArg (Prog.draw l) (funext fun x => map_serve h f (k x) s)
  | .ask x k, s => (congrArg (Prog.bind (h x s)) (funext fun r : R x × σ => map_serve h f (k r.1) r.2)).trans (Law.bind_assoc ..).symm
theorem map_via (h : (x : Q) → Prog Q' R' (R x)) (f : α → β) : ∀ p : Prog Q R α, (f <$> p).via h = f <$> p.via h
  | .ret _ => rfl
  | .draw _ k => congrArg _ (funext fun x => map_via h f (k x))
  | .ask x k => (congrArg (Prog.bind (h x)) (funext fun r => map_via h f (k r))).trans (Law.bind_assoc ..).symm
theorem congr_served {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {f g : α × σ → Prog Q' R' β}
    (e : ∀ r, P r.1 → f r = g r) : ∀ {p : Prog Q R α} s, Leaves P p → (p.serve h s).bind f = (p.serve h s).bind g
  | .ret _, _, u => e _ u
  | .draw l _, s, u => congrArg (Prog.draw l) (funext fun x => congr_served h e s (u x))
  | .ask x _, s, u => (Law.bind_assoc ..).trans
    ((congrArg (Prog.bind (h x s)) (funext fun r => congr_served h e r.2 (u r.1))).trans (Law.bind_assoc ..).symm)
theorem bind_leaves {G : β → Prop} {f : α → Prog Q R β} (h : ∀ a, Leaves G (f a)) : ∀ p : Prog Q R α, Leaves G (p.bind f)
  | .ret a => h a | .draw _ k => fun x => bind_leaves h (k x) | .ask _ k => fun r => bind_leaves h (k r)
theorem via_leaves {P : α → Prop} (h : (x : Q) → Prog Q' R' (R x)) : ∀ {p : Prog Q R α}, Leaves P p → Leaves P (p.via h)
  | .ret _, u => u | .draw _ _, u => fun x => via_leaves h (u x) | .ask x _, u => bind_leaves (fun r => via_leaves h (u r)) (h x)
end
theorem fair {X : Setting} {κ c s n : ℕ} (h : X.Fits κ c s n) (ρ : Role X) (p : Prices) (hc : c ≤ p.check) : (library ρ p).Fair := fun j v => by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · trivial
  · exact boxed_calls (f := fun _ : Unit => X.Γ.keygen) (fun _ => closed_calls _) v
  · exact boxed_calls (f := fun x : X.Γ.SK × Bytes => X.Γ.sign x.1 x.2) (fun _ => closed_calls _) v
  · exact boxed_calls (f := fun z : _ × _ => check z.1 (tableOf X v.fst.snd) z.2)
      (fun z => more_calls (h.calls _ _ _) (hc.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))) _
  · exact plain_calls (fun y => X.F.asserts (X.said y).1) v
  · exact plain_calls (fun z => ρ.finish z (tableOf X v.fst.snd) (logOf X v.snd)) _
  iterate 3 trivial
  exacts [plain_calls ρ.make v, plain_calls (fun y => X.names (X.said y).1) v, plain_calls X.addr v, plain_calls X.F.hashed v, trivial]
theorem digestPricesFair : DigestPricesFair := fun b d ζ =>
  ⟨fun e ρ => fair (digest_fits e b) ρ _ (show 2048 ≤ 2 ^ 64 by decide), fun e ρ => fair (whole_fits e b) ρ _ (show 4096 ≤ 2 ^ 64 by decide)⟩

/-! ## Players -/
section
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
/-- What the game reads of a machine's output. -/
def seenOf (z : F.Sub × Prop × F.proof.Wit) := (F.asserts z.1, z.2.1, fun T l => F.admitted T l z.1)
theorem seen_eq {M M' : F.Machine U} (h : ∀ pk T s, seenOf <$> M pk T s = seenOf <$> M' pk T s) : advantage M = advantage M' := by
  have one (M : F.Machine U) (keys T s) : (play M keys T s >>= fun r => pure (∃ u e, r.Forges (pub keys) u e) : Closed Prop) =
      (seenOf <$> M (pub keys) T s).serve (Form.host (fun u => (keys u).2) (fun u m => inside (Γ.sign (keys u).2 m))
        fun _ => sample (unif F.Salt)) ⟨[], [], []⟩ >>= fun r => pure (∃ u e, (r.1.2.1 ∧ r.1.2.2 T r.2.lists) ∧ e ∈ r.1.1 ∧
          e.1 = pub keys u ∧ u ∉ r.2.corrupt ∧ (u, e.2) ∉ r.2.signed) := by
    rw [map_serve]
    refine (Law.bind_assoc ..).trans (.trans ?_ (Law.map_bind ..).symm)
    rfl
  unfold advantage
  refine congrArg _ (congrArg (Prog.bind _) (funext fun keys => congrArg (Prog.bind _) (funext fun T =>
    congrArg (Prog.bind _) (funext fun s => (one M keys T s).trans ?_))))
  rw [h]; exact (one M' keys T s).symm
theorem advantage_map (A A' : F.Adversary U) (f : F.Sub × F.proof.Pf → F.Sub × F.proof.Pf) {P} (e : ∀ pk T s, A' pk T s = f <$> A pk T s)
    (hA : ∀ pk T s, Leaves P (A pk T s)) (h : ∀ o, P o → (∀ T s, F.proof.verify (F.stmt T s (f o).1) (f o).2 =
      F.proof.verify (F.stmt T s o.1) o.2) ∧ F.asserts (f o).1 = F.asserts o.1 ∧ (F.admitted · · (f o).1) = (F.admitted · · o.1)) :
    advantage A'.machine = advantage A.machine := seen_eq fun pk T s => by
  unfold Adversary.machine
  rw [e]
  refine (Law.bind_assoc ..).trans ((congrArg (Prog.bind · _) (map_serve ..)).trans
    ((Law.map_bind ..).trans (.trans ?_ (Law.bind_assoc ..).symm)))
  refine congr_served _ (fun r hr => ?_) _ (hA pk T s)
  obtain ⟨h1, h2, h3⟩ := h r.1 hr
  refine (Law.bind_assoc ..).trans (.trans ?_ (Law.bind_assoc ..).symm)
  change Prog.bind ((F.proof.verify (F.stmt T s (f r.1).1) (f r.1).2).serve _ _)
    (fun z => .ret (F.asserts (f r.1).1, z.1, (F.admitted · · (f r.1).1))) = Prog.bind ((F.proof.verify (F.stmt T s r.1.1) r.1.2).serve _ _)
    fun z => .ret (F.asserts r.1.1, z.1, (F.admitted · · r.1.1))
  rw [h1, h2, h3]
end
/-- The claim with other strings for those who do not sign. -/
abbrev withStrings (x : Flat.Shown) (m : ℕ → Bytes) : Flat.Shown := ⟨{ x.toClaim with message := m }, x.ct⟩
theorem mu_eq (x : Flat.Shown) (m : ℕ → Bytes) (h : ∀ i ∈ x.signers, m i = x.message i) (j : ℕ) (hj : j < x.signers.card) :
    Claim.mu (withStrings x m).toClaim (x.index j) = x.mu (x.index j) := by
  have : x.index j ∈ x.signers := by
    rw [Claim.index, List.getD_eq_getElem _ _ (by rwa [Finset.length_sort]), ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem _
  unfold Claim.mu; rw [← h _ this]; rfl
theorem pub_eq (y s key) {mu mu' : ℕ → Fin 8 → Word} (h : ∀ j < s, mu j = mu' j) : Flat.pub y s key mu = Flat.pub y s key mu' := by
  unfold Flat.pub
  congr 1
  funext j
  exact ite_congr rfl (h j) fun _ => rfl
theorem digest_strings (e T) (x : Flat.Shown) (m : ℕ → Bytes) (h : ∀ i ∈ x.signers, m i = x.message i) (π : List Word) :
    (digestBy e).verify (T, withStrings x m) π = (digestBy e).verify (T, x) π := by
  have known : (withStrings x m).known = x.known := funext fun id => congrArg (· ++ x.ct)
    (congrArg (fun l => _ ++ _ :: _ ++ _ :: l) (List.flatMap_congr fun j hj => mu_eq x m h j (List.mem_range.1 hj)))
  have data : (withStrings x m).data T = x.data T := funext fun y => congrArg (digestedOf T · x.rounded _ x.ct)
    (pub_eq y _ _ fun j hj => funext fun i => congrArg (·.getD i 0) (mu_eq x m h j hj))
  have rest : (withStrings x m).verify T π = x.verify T π := funext fun id => by
    unfold Flat.Shown.verify; rw [known, data]; rfl
  change Prog.ask _ _ = Prog.ask _ _
  simp only [known, rest]
  rfl
theorem whole_strings (e T) (x : Flat.Shown) (m : ℕ → Bytes) (h : ∀ i ∈ x.signers, m i = x.message i) (π : List Word) :
    (wholeBy e).verify (T, withStrings x m) π = (wholeBy e).verify (T, x) π := by
  have known : Flat3.known (withStrings x m) = Flat3.known x := funext fun id =>
    congrArg (fun l => _ :: _ ++ _ :: (_ ++ (l ++ x.ct))) (List.flatMap_congr fun j hj => mu_eq x m h j (List.mem_range.1 hj))
  have data (y) : Flat3.digestOf y T x.signers.card (fun j => x.key (x.index j))
      (fun j i => (Claim.mu (withStrings x m).toClaim (x.index j)).getD i 0) x.ct =
      Flat3.digestOf y T x.signers.card (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct := by
    unfold Flat3.digestOf
    rw [pub_eq _ _ _ fun j hj => funext fun i => congrArg (·.getD i 0) (mu_eq x m h j hj)]
  have rest : Flat3.verify T (withStrings x m) π = Flat3.verify T x π := funext fun id => by
    unfold Flat3.verify; rw [known]
    exact congrArg (Option.elim _ _) (funext fun y => ite_congr rfl (fun _ => congrArg (fun S => _ <$> Flat3.run y S _) (data y)) fun _ => rfl)
  change Prog.ask _ _ = Prog.ask _ _
  simp only [known, rest]
  rfl
theorem lookup_map (f : ℕ → Bytes) {i : ℕ} : ∀ {l : List ℕ}, i ∈ l → (l.map fun j => (j, f j)).lookup i = some (f i)
  | j :: l, h => by
    by_cases e : i = j
    · simp [e]
    · have : (i == j) = false := by simpa using e
      rw [List.map_cons, List.lookup_cons, this]; exact lookup_map f ((List.mem_cons.1 h).resolve_left e)
/-- The output on the wire. -/
def written (x : Flat.Shown) (π : List Word) : Forgers.Said × List Word :=
  ((x.keys, (x.signers.sort (· ≤ ·)).map fun i => (i, x.message i), x.small, π), x.ct)
theorem claimed_written (x : Flat.Shown) (π) (h : Forgers.Held x.keys) (h' : x.signers.card ≤ 1024) : ∃ m,
    (∀ i ∈ x.signers, m i = x.message i) ∧ (⟨Forgers.claimed (few (written x π).1), x.ct⟩ : Flat.Shown) = withStrings x m := by
  have e : few (written x π).1 = (written x π).1 := if_pos (by simpa [written] using h')
  refine ⟨fun i => ((written x π).1.2.1.lookup i).getD [], fun i hi =>
    congrArg (·.getD []) (lookup_map _ ((Finset.mem_sort (· ≤ ·)).2 hi)), congrArg (Flat.Shown.mk · x.ct) ?_⟩
  rw [e]
  refine (if_pos h).trans ?_
  congr 1
  simp [written, Function.comp_def]
section
variable {S : ProofSystem (Table × Flat.Shown)} {words : List Word → S.Pf} [Data S.In] [Data S.Out] {U : ℕ}
/-- The moves for the calls of the game. -/
def asMove : (c : ((byDigest b S).Call U ⊕ Addr) ⊕ S.In) → Prog (Move (flatDigest b S words) U) (Reply (flatDigest b S words) U)
    (Two (Two Call.Answer fun _ => streamed.Entry) (fun _ => S.Out) c)
  | .inl (.inl (.sign u m)) => call (R := Reply (flatDigest b S words) U) (.inl (.inl (.inl (u, m))))
  | .inl (.inl (.corrupt u)) => call (R := Reply (flatDigest b S words) U) (.inl (.inl (.inr (.inl u))))
  | .inl (.inl (.register l)) => l.elim
  | .inl (.inr β) => call (R := Reply (flatDigest b S words) U) (.inl (.inr β))
  | .inr c => call (R := Reply (flatDigest b S words) U) (.inr c)
theorem moved_calls {α : Type} {o : Move (flatDigest b S words) U → Bool} {o'} (e : ∀ x, o x = o' x.called) :
    ∀ {p : Prog _ (Two (Two Call.Answer fun _ => streamed.Entry) fun _ => S.Out) α} {n}, p.Calls o' n → (p.via asMove).Calls o n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun x => moved_calls e (h x)
  | .ask (.inl (.inl (.sign ..))) _, _, h => ⟨(e _).symm ▸ h.1, fun r => (e _).symm ▸ moved_calls e (h.2 r)⟩
  | .ask (.inl (.inl (.corrupt _))) _, _, h => ⟨(e _).symm ▸ h.1, fun r => (e _).symm ▸ moved_calls e (h.2 r)⟩
  | .ask (.inl (.inl (.register l))) _, _, _ => l.elim
  | .ask (.inl (.inr _)) _, _, h => ⟨(e _).symm ▸ h.1, fun r => (e _).symm ▸ moved_calls e (h.2 r)⟩
  | .ask (.inr _) _, _, h => ⟨(e _).symm ▸ h.1, fun r => (e _).symm ▸ moved_calls e (h.2 r)⟩
theorem players_of (back : S.Pf → List Word) (undo : ∀ π, words (back π) = π)
    (strings : ∀ T (x : Flat.Shown) m, (∀ i ∈ x.signers, m i = x.message i) → ∀ π, S.verify (T, withStrings x m) π = S.verify (T, x) π) :
    PlayersOf S words := fun b U A hA => by
  let out (o : Flat.Shown × S.Pf) : Forgers.Said × List Word := written o.1 (back o.2)
  refine ⟨fun i => out <$> (A i.1 i.2).via asMove, advantage_map _ _ (fun o => (flatDigest b S words).said (out o)) (fun pk T s => ?_)
    (fun pk T s => via_leaves _ (hA pk s)) fun o ho => ?_,
    fun r h i => Forgers.calls_map _ (moved_calls (by rintro (((_ | _ | _) | _) | _) <;> rfl) (h i.1 i.2)),
    fun n h i => Forgers.calls_map _ (moved_calls (by rintro (((_ | _ | _) | _) | _) <;> rfl) (h i.1 i.2))⟩
  · refine .trans (congrArg (Prog.via _) ?_) (map_via _ _ (A pk s))
    change (flatDigest b S words).said <$> Prog.via _ (out <$> (A pk s).via asMove) = _
    induction A pk s with
    | ret _ => rfl
    | draw _ _ ih => exact congrArg _ (funext ih)
    | ask x _ ih =>
      rcases x with ((_ | _ | l) | x) | x
      exacts [congrArg _ (funext ih), congrArg _ (funext ih), l.elim, congrArg _ (funext ih), congrArg _ (funext ih)]
  · obtain ⟨m, hm, e⟩ := claimed_written o.1 (back o.2) ho.1 ho.2
    have k : (flatDigest b S words).said (out o) = (withStrings o.1 m, o.2) := Prod.ext e (undo _)
    rw [k]
    exact ⟨fun T s => strings _ o.1 m hm o.2, List.map_congr_left fun i hi =>
      congrArg (Prod.mk (Claim.key _ i)) (hm i ((Finset.mem_sort (· ≤ ·)).1 hi)), rfl⟩
end
theorem digestPlayers : DigestPlayers :=
  ⟨fun e => players_of id (fun _ => rfl) (digest_strings e), fun e => players_of id (fun _ => rfl) (whole_strings e)⟩

/-! ## A node, and a win -/
theorem nodeBits : NodeBits := fun e b U o p l r => by
  have := Forgers.size_maybe (b := 8 * 66 + 1) o fun f _ => Forgers.size_words f
  have := Forgers.size_fin (k := 8) le_rfl p.tree; have := Forgers.size_fin (k := 8) le_rfl p.height
  have := Forgers.size_fin (k := 32) le_rfl p.index
  have := Forgers.size_words (n := 6) l; have := Forgers.size_words (n := 6) r
  have : (code (1 : ℕ)).size ≤ 2 := by decide
  change (code (1 : ℕ)).size + ((code (α := Option (Fin 8 → Word)) o).size +
    (code ((1 : ℕ), p.tree, p.height, p.index, (l : Fin 6 → Word), (r : Fin 6 → Word))).size + 1) + 1 ≤ _
  simp only [Forgers.size_pair]; omega
section
open Forgers.Witness (Can can_oracle noDraw_via noDraw_map noDraw_prog honestListed)
open Forgers (priced Held claimed)
theorem zeroStream : (Ring.source.read (fun _ => 0 : Ring.Stream)).isSome := by
  have d : Ring.draws (fun _ => 0) = List.replicate 8211 0 := by
    rw [← List.ofFn_const]; exact congrArg List.ofFn (funext fun i => by simp [Ring.pairAt])
  have k : ¬ (Ring.kept (fun _ => 0)).length < 8192 := by
    rw [Ring.kept, d, List.filter_replicate_of_pos (by decide), List.length_replicate]; decide
  have r : (Ring.read (fun _ => 0)).isSome := by rw [Ring.read, if_neg k, Option.isSome_some]
  unfold Ring.source; dsimp only; exact r

theorem won_of {S : ProofSystem (Table × Flat.Shown)} {words : List Word → S.Pf} [Data S.In] [Data S.Out]
    (plain : ∀ x π, NoDraw (S.verify x π)) (accepts : ∀ T (x : Flat.Shown), x.Sized → Set.InjOn (fun i => addr (x.key i)) x.signers →
      x.ct.length = (if x.rounded then 1920 else 5248) → ∃ D π, Outer.Ends D (S.verify (T, x) (words π)) True) : WonAt S words := by
  obtain ⟨pk, sk, hk, -⟩ := Fips204.Witness.keyGens.2.1
  replace hk : keyGenInternal ml65 real priced (List.ofFn fun i : Fin 32 => Fips204.Witness.key65.seed.getD i 0) = some (pk, sk) := by
    rw [show List.ofFn (fun i : Fin 32 => Fips204.Witness.key65.seed.getD i 0) = Fips204.Witness.key65.seed by decide]
    exact keyGenInternal_keeps _ Bound.least priced ⟨le_rfl, le_rfl, by decide, by decide⟩ _ hk
  have held : Held [pk] := honestListed priced _ _ le_rfl hk
  let ct : List Iop.Word := List.replicate 1920 0
  let x : Flat.Shown := ⟨⟨[pk], {0}, fun i => ([(0, [])].lookup i).getD [], false⟩, ct⟩
  have hx (π) : (⟨claimed (few ([pk], [(0, [])], false, π)), ct⟩ : Flat.Shown) = x := by
    rw [few, if_pos (by simp)]; exact congrArg (Flat.Shown.mk · ct) (if_pos held)
  let T : Addr → Ring.Stream := fun _ _ => 0
  have inj : Set.InjOn (fun i => addr (x.key i)) x.signers := by
    intro a ha b hb _; simp [x] at ha hb; omega
  obtain ⟨D, π, hD⟩ := accepts (x.cut (Streams.matrices Ring.source T)) x
    ⟨held.1, Finset.singleton_nonempty 0, by simp [x], fun k h => ⟨held.2.1 k h, _, held.2.2 k h⟩⟩ inj
    (show (List.replicate 1920 (0 : Iop.Word)).length = (if decide ((Finset.card {0} : ℕ) + 10 ≤ 1024) then 1920 else 5248) by
      rw [List.length_replicate, Finset.card_singleton]; rfl)
  refine ⟨fun _ => .ret (([pk], [(0, [])], false, π), ct), _,
    fun _ => ⟨trivial, trivial, trivial, trivial, le_rfl, fun _ => trivial, trivial, trivial⟩, Can.pos ?_⟩
  obtain ⟨log, hl⟩ := can_oracle (R := Call.Answer (F := byDigest priced S) (U := 1)) S D
    (p := S.verify (x.cut (Streams.matrices Ring.source T), x) (words π)) (plain _ _) hD (fun _ => none) nofun
  have one : Can (mldsa65 real priced).keygen (pk, sk) :=
    ⟨_, PMF.mem_support_uniformOfFintype _, congrArg (Option.getD · (([], []) : Bytes × Bytes)) hk⟩
  have all : Can (each 1 fun _ => (mldsa65 real priced).keygen) fun _ => (pk, sk) := by
    refine Can.bind ?_ one
    exact funext fun i => Fin.cases rfl (·.elim0) i
  have run : Can ((reader (X := flatDigest priced S words) (U := 1)
      fun _ => .ret (([pk], [(0, [])], false, π), ct)).whole.machine (fun _ => pk) T ())
      (x, True, S.extract log (x.cut (Streams.matrices Ring.source T), x) (words π)) := by
    have gen (y : Flat.Shown) (hy : y = x) : Can (Prog.bind (Prog.serve (R' := Call.Answer (F := byDigest priced S) (U := 1)) S.oracle
        (S.verify (y.cut (Streams.matrices Ring.source T), y) (words π)) fun _ => none) fun z => .ret (y, z.1,
        S.extract z.2 (y.cut (Streams.matrices Ring.source T), y) (words π)))
        (x, True, S.extract log (x.cut (Streams.matrices Ring.source T), x) (words π)) := by
      subst hy; refine Can.bind ?_ hl; rfl
    exact gen _ (hx π)
  refine Can.bind ?_ all
  refine ⟨T, PMF.mem_support_uniformOfFintype _, (), PMF.mem_support_uniformOfFintype _, ?_⟩
  change Can (Prog.bind (Prog.bind (Prog.serve _ _ _) _) _) _
  rw [Law.bind_assoc]
  refine Can.bind ?_ (run.serve _ _)
  refine eq_true ⟨0, (pk, []), ⟨trivial, by simp [x], inj, fun _ _ => zeroStream⟩, ?_, rfl, nofun, nofun⟩
  change (pk, []) ∈ List.map _ (Finset.sort x.signers _)
  exact List.mem_map.2 ⟨0, by simp [x], rfl⟩
/-- The step draws nothing. -/
def Quiet {A : Type} (a : Flat3.Act A) : Prop := ∀ t, NoDraw (a t)
namespace Quiet
open Flat3
variable {A B : Type}
theorem after {Q α β : Type} {R : Q → Type} {f : α → Prog Q R β} (h : ∀ a, NoDraw (f a)) : ∀ {p : Prog Q R α}, NoDraw p → NoDraw (p.bind f)
  | .ret a, _ => h a | .ask _ _, u => fun r => after h (u r)
theorem bind {a : Act A} {k : A → Act B} (h : Quiet a) (h' : ∀ x, Quiet (k x)) : Quiet (a >>= k) :=
  fun t => after (fun | none => trivial | some x => h' x.1 x.2) (h t)
theorem pure (a : A) : Quiet (Pure.pure a : Act A) := fun _ => trivial
theorem refuse : Quiet (refuse : Act A) := fun _ => trivial
theorem need (p) : Quiet (need p) := by unfold Flat3.need; split_ifs; exacts [pure _, refuse]
theorem hint (n) : Quiet (hint n) := fun _ => trivial
theorem absorb (w) : Quiet (absorb w) := fun _ => trivial
theorem recv (n) : Quiet (recv n) := bind (fun _ => trivial) fun _ => bind (fun _ => trivial) fun _ => pure _
theorem draws {C : Type} (g d) : Quiet (draws (C := C) g d) := bind (recv _) fun _ t => by
  split_ifs; exacts [fun _ => trivial, trivial]
theorem mapM {f : A → Act B} (h : ∀ a, Quiet (f a)) (l : List A) : Quiet (l.mapM f) := by
  have loop : ∀ (l : List A) acc, Quiet (List.mapM.loop f l acc) := fun l => by
    induction l with
    | nil => exact fun _ => pure _
    | cons a l ih => exact fun _ => bind (h a) fun _ => ih _
  exact loop l []
theorem foldlM {f : B → A → Act B} (h : ∀ b a, Quiet (f b a)) : ∀ (l : List A) b, Quiet (l.foldlM f b)
  | [], _ => pure _ | a :: l, b => bind (h b a) fun c => foldlM h l c
theorem beside (a) : Quiet (beside a) := bind (fun _ => trivial) fun _ => pure _
theorem paired : ∀ l, Quiet (paired l)
  | [] => pure _
  | [a] => bind (beside a) fun _ => pure _
  | a :: b :: l => by
    unfold Flat3.paired; split_ifs
    exacts [bind (paired l) fun _ => pure _, bind (beside a) fun _ => bind (paired (b :: l)) fun _ => pure _]
theorem leaf (tree x) : Quiet (hashLeaf tree x) := fun _ _ => trivial
theorem node (tree h x) : Quiet (hashNode tree h x) := fun _ _ => trivial
theorem climb (tree depth rows root) : Quiet (climb tree depth rows root) := bind (mapM (leaf _) _) fun _ =>
  bind (foldlM (fun _ _ => bind (paired _) fun _ => mapM (node _ _) _) _ _) fun _ => need _
theorem playOn (p) {next : A → (ℕ → Flat3.Dig) → Act B} (h : ∀ a r, Quiet (next a r)) (c ss gs roots) : Quiet (playOn p next c ss gs roots) := by
  fun_induction Flat3.playOn p next c ss gs roots
  all_goals first
    | exact refuse
    | (refine bind (mapM (fun _ => bind (hint _) fun _ => pure _) _) fun _ => bind (climb _ _ _ _) fun _ => ?_; apply_assumption)
    | exact bind (recv _) ‹_›
    | exact bind (draws _ _) ‹_›
    | (rename_i o _ _ _; cases o; exacts [refuse, h _ _])
theorem verify (T x π id) : NoDraw (Flat3.verify T x π id) := by
  unfold Flat3.verify
  cases Flat3.systems.lookup (byte x).val with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    split_ifs
    · exact noDraw_map _ (bind (recv _) (fun _ => bind (playOn _ (fun _ _ => pure _) _ _ _ _) fun _ => bind (absorb _) fun _ =>
        bind (playOn _ (fun _ _ => pure _) _ _ _ _) fun _ t => need _ t) _)
    · trivial
end Quiet
theorem digestCanBeWon : DigestCanBeWon :=
  ⟨fun _ => won_of (fun _ _ _ _ _ => noDraw_via _ (noDraw_via _ (noDraw_map _ (noDraw_prog _)))) fun T x h h' k => Flat.digestAccepts T x h h' k,
    fun _ => won_of (fun _ _ _ _ _ => noDraw_via _ (noDraw_via _ (Quiet.verify _ _ _ _))) fun T x h h' k => Flat3.accepts.2 T x ⟨h, h', k⟩⟩
end

/-! ## The game and the extractor -/
section
variable {S : ProofSystem (Table × Flat.Shown)} {words : List Word → S.Pf} [Data S.In] [Data S.Out] {U : ℕ}
  (keys : Fin U → Bytes × Bytes) (T : Addr → Ring.Stream)
/-- The system with another extractor. -/
abbrev other (S : ProofSystem (Table × Flat.Shown)) (x : (S.In → Option S.Out) → Table × Flat.Shown → S.Pf → S.Wit) :
    ProofSystem (Table × Flat.Shown) := { S with extract := x }
variable (x x' : (S.In → Option S.Out) → Table × Flat.Shown → S.Pf → S.Wit)
def hostOf : (c : (byDigest b (other S x)).Call U) → (byDigest b (other S x)).View U → Closed (c.Answer × (byDigest b (other S x)).View U) :=
  Form.host (fun u => (keys u).2) (fun u m => inside ((mldsa65 real b).sign (keys u).2 m)) fun _ => sample (unif (byDigest b (other S x)).Salt)
def verdict (r : ((byDigest b (other S x)).Sub × Prop × S.Wit) × (byDigest b (other S x)).View U) : Closed Prop :=
  .ret (∃ u z, Run.Forges (F := byDigest b (other S x)) ⟨r.1.1, r.1.2.1 ∧ (byDigest b (other S x)).admitted T r.2.lists r.1.1, r.1.2.2, r.2⟩
    (pub (Γ := mldsa65 real b) keys) u z)
def tail (o : Flat.Shown) (π : S.Pf) (q : Prog S.In (fun _ => S.Out) Prop) (log : S.In → Option S.Out) (sg : List (Fin U × Bytes))
    (cr : List (Fin U)) : Closed Prop :=
  (((q.serve (R' := Call.Answer (F := byDigest b (other S x)) (U := U)) (other S x).oracle log).bind fun z =>
    .ret ((o, z.1, x z.2 ((byDigest b S).stmt T () o) π) : (byDigest b (other S x)).Sub × Prop × S.Wit)).serve
      (hostOf (b := b) keys x) ⟨sg, cr, []⟩).bind (verdict keys T x)
omit [Data S.In] [Data S.Out] in
theorem tail_eq (o π sg cr) : ∀ q log, tail (b := b) keys T x o π q log sg cr = tail (b := b) keys T x' o π q log sg cr
  | .ret _, _ => rfl
  | .draw l k, log => congrArg (Prog.draw l) (funext fun a => tail_eq o π sg cr (k a) log)
  | .ask c k, log => by
    cases h : log c with
    | some v =>
      have one (x) : tail (b := b) keys T x o π (.ask c k) log sg cr = tail (b := b) keys T x o π (k v) log sg cr := by
        unfold tail; simp only [Prog.serve, ProofSystem.oracle, keeps]; erw [h]; rfl
      rw [one, one]; exact tail_eq o π sg cr (k v) log
    | none =>
      have one (x) : tail (b := b) keys T x o π (.ask c k) log sg cr =
          .draw (unif S.Out) fun v => tail (b := b) keys T x o π (k v) (Function.update log c (some v)) sg cr := by
        unfold tail; simp only [Prog.serve, ProofSystem.oracle, keeps]; erw [h]; rfl
      rw [one, one]; exact congrArg _ (funext fun v => tail_eq o π sg cr (k v) _)
variable (words) in
def whole (p : Prog (Move (flatDigest b S words) U) (Reply (flatDigest b S words) U) (flatDigest b S words).Y) (log : S.In → Option S.Out)
    (sg : List (Fin U × Bytes)) (cr : List (Fin U)) : Closed Prop :=
  (((((reader (X := flatDigest b (other S x) words) fun _ => p).whole (fun u => (keys u).1) T ()).serve (keeps fun _ => unif S.Out) log).bind
    fun z => ((S.verify ((byDigest b S).stmt T () z.1.1) z.1.2).serve (other S x).oracle z.2).bind fun y =>
      .ret ((z.1.1, y.1, x y.2 ((byDigest b S).stmt T () z.1.1) z.1.2) : (byDigest b (other S x)).Sub × Prop × S.Wit)).serve
        (hostOf (b := b) keys x) ⟨sg, cr, []⟩).bind (verdict keys T x)
theorem whole_eq : ∀ p log sg cr, whole (b := b) words keys T x p log sg cr = whole words keys T x' p log sg cr
  | .ret _, log, sg, cr => tail_eq keys T x x' _ _ sg cr _ log
  | .draw l k, log, sg, cr => congrArg (Prog.draw l) (funext fun a => whole_eq (k a) log sg cr)
  | .ask (.inl (.inl (.inl y))) k, log, sg, cr => congrArg (Prog.draw _) (funext fun a => whole_eq (k _) log (y :: sg) cr)
  | .ask (.inl (.inl (.inr (.inl u)))) k, log, sg, cr => whole_eq (k (keys u).2) log sg (u :: cr)
  | .ask (.inl (.inl (.inr (.inr l)))) _, _, _, _ => l.elim
  | .ask (.inl (.inr β)) k, log, sg, cr => whole_eq (k (T β)) log sg cr
  | .ask (.inr c) k, log, sg, cr => by
    cases h : log c with
    | some v =>
      have one (x) : whole (b := b) words keys T x (.ask (.inr c) k) log sg cr = whole words keys T x (k v) log sg cr := by
        change Prog.bind (Prog.serve _ (Prog.bind (Prog.bind (keeps _ (.inr c) log) _) _) _) _ = _
        simp only [keeps]; erw [h]; rfl
      rw [one, one]; exact whole_eq (k v) log sg cr
    | none =>
      have one (x) : whole (b := b) words keys T x (.ask (.inr c) k) log sg cr =
          .draw (unif S.Out) fun v => whole words keys T x (k v) (Function.update log c (some v)) sg cr := by
        change Prog.bind (Prog.serve _ (Prog.bind (Prog.bind (keeps _ (.inr c) log) _) _) _) _ = _
        simp only [keeps]; erw [h]; rfl
      rw [one, one]; exact congrArg _ (funext fun v => whole_eq (k v) _ sg cr)
theorem same_of (B : Player (flatDigest b S words) U) : advantage (reader (X := flatDigest b (other S x) words) B).whole.machine =
    advantage (reader (X := flatDigest b (other S x') words) B).whole.machine := by
  have one (x) (keys : Fin U → Bytes × Bytes) (T) : (play (reader (X := flatDigest b (other S x) words) B).whole.machine keys T () >>= fun r =>
      pure (∃ u z, r.Forges (pub keys) u z) : Closed Prop) = whole words keys T x (B (fun u => (keys u).1, ())) (fun _ => none) [] [] :=
    Law.bind_assoc ..
  unfold advantage
  refine congrArg _ (congrArg (Prog.bind _) (funext fun keys => congrArg (Prog.bind _) (funext fun T =>
    congrArg (Prog.bind _) (funext fun s => ?_))))
  exact (one x keys T).trans ((whole_eq keys T x x' _ _ _ _).trans (one x' keys T).symm)
end
theorem digestSameGame : DigestSameGame := fun _ _ =>
  ⟨fun e e' B => same_of (S := digestBy e) (digestBy e').extract (digestBy e).extract B,
    fun e e' B => same_of (S := wholeBy e) (wholeBy e').extract (wholeBy e).extract B⟩
end Aggregate.Planted.Witness
