import Aggregate.Counted.Witness.Trim
import Aggregate.Flat.Witness.Accepts
import Fips204.Witness.Main
import Cost.Statement.Terms
/-! # Witnesses for the counted bound on flat Moraine -/
noncomputable section
namespace Aggregate.Forgers.Witness
open Classical Common Cost Form Fips204 Aggregate.Flat
open Aggregate.Iop (Word)
open Cost.Data (code)
variable {e : Extractor} {b : Bound}

/-! ## Claims -/
/-- The call of the hash on the empty list of keys. -/
def empty : Move (formBy e b) 2 := .inr (.inr (none, .keys (none, Reader.cut [])))
/-- A player that asks for one signature, corrupts the other key, calls the hash once and outputs an empty claim. -/
def thrice : Player (formBy e b) 2 Said := fun _ =>
  .ask (.inl (0, [7])) fun _ => .ask (.inr (.inl 1)) fun _ => .ask empty fun _ => .ret ([], [], false, [])
/-- It meets the caps, and fails them with no call of the hash, with one move to honest parties, with no request under a key, or
with too few bits in all or in requests. -/
def CapsMet : Prop := ∀ e b, Capped (thrice (e := e) (b := b)) ⟨2, 1, 1, 64, 8, 16⟩ ∧ ¬ Capped (thrice (e := e) (b := b)) ⟨2, 1, 0, 64, 8, 16⟩ ∧
  ¬ Capped (thrice (e := e) (b := b)) ⟨1, 1, 1, 64, 8, 16⟩ ∧ ¬ Capped (thrice (e := e) (b := b)) ⟨2, 0, 1, 64, 8, 16⟩ ∧
  ¬ Capped (thrice (e := e) (b := b)) ⟨2, 1, 1, 8, 8, 16⟩ ∧ ¬ Capped (thrice (e := e) (b := b)) ⟨2, 1, 1, 64, 8, 8⟩
/-- At the stated prices no lent routine makes more calls than its fee. -/
def PricesFair : Prop := ∀ e b ζ, (library (said e b) (prices ζ)).Fair
/-- A player with one move. -/
def once (x : Move (formBy e b) 2) : Player (formBy e b) 2 Said := fun _ => .ask x fun _ => .ret ([], [], false, [])
/-- Control: a program that answers each move by 0 meets no bound around a player that calls the hash. -/
def Answers : Prop := ∀ e b p first ans last T, ¬ Runs (said e b) p ⟨first, ans, .num 0, last⟩ (once empty) T
/-- Control: the price of a request counts requests. A program that asks twice for one move meets no bound with one price. -/
def Counts : Prop := ∀ e b (p : Prices) T, ∃ ζ, ∀ first ans c last, ¬ Runs (said e b) { p with request := ζ }
  ⟨first, ans, .comp c (.pair (.comp .ask (.pair (.num 1) (.num 1))) (.comp .ask (.pair (.num 1) (.num 1)))), last⟩
  (once (.inl (0, [7]))) (T + 1 * ζ)
/-- Players lose nothing. If each list of an adversary of the model is one that the code holds, some player has a rival with the
same advantage and makes no more calls of the hash. -/
def Players : Prop := ∀ e b U (A : (formBy e b).Adversary U), (∀ pk T s, Leaves (fun o => Held (Claim.keys o.1)) (A pk T s)) →
  ∃ B : Player (formBy e b) U Said, advantage (rival (said e b) B).machine = advantage A.machine ∧
    ∀ n, Hashes A n → ∀ pk, (B pk).Calls hashes n
/-- The test on lists refuses no key that honest key generation gives within 1,024 draws for each entry of the matrix. -/
def HonestListed : Prop := ∀ b ξ k, b.ntt ≤ 1024 → keyGenInternal ml65 real b ξ = some k → Held [k.1]
section
variable {Γ : Scheme} {F : Form Γ (noDigest Γ.Sig)} {U : ℕ} {Y : Type} [Data Γ.PK] [Data Γ.SK] [Data Γ.Sig] [Data F.proof.In]
  [Data F.proof.Out] [Data Y]
/-- The player that ends with `y` at once at a key or a reply of more than `2^16` bits. -/
def trim (y : Y) (B : Player F U Y) : Player F U Y := fun pk =>
  if ∀ i, (code (pk i)).size ≤ 2 ^ 16 then cut (2 ^ 16) y (B pk) else .ret y
/-- The caps, on keys and replies of at most `2^16` bits alone. -/
def CappedShort (B : Player F U Y) (x : Caps) : Prop := ∀ pk, (∀ i, (code (pk i)).size ≤ 2 ^ 16) →
  Within (2 ^ 16) (fun y => (!hashes y).toNat) (B pk) x.q ∧ Within (2 ^ 16) (fun y => (hashes y).toNat) (B pk) x.n ∧
  Within (2 ^ 16) (fun y => true.toNat * (code y).size) (B pk) x.t ∧ Gives (2 ^ 16) (fun y => (code y).size ≤ x.o) (B pk) ∧
  (∀ u, Within (2 ^ 16) (fun y => (asks u y).toNat) (B pk) x.k) ∧ Within (2 ^ 16) (fun y => y.isLeft.toNat * (code y).size) (B pk) x.m
end
/-- A player that stops at a long key or reply loses nothing, and it meets the caps that the first player keeps on short ones. -/
def Trimmed : Prop := ∀ (Γ : Scheme) [Inhabited Γ.Sig] (F : Form Γ (noDigest Γ.Sig)) [Unique F.Salt] (Y : Type)
  (said : Y → F.Sub × F.proof.Pf) [Data Γ.PK] [Data Γ.SK] [Data Γ.Sig] [Data F.proof.In] [Data F.proof.Out] [Data Y] c s v,
  Fits said c s v → ∀ U (B : Player F U Y) y, advantage (rival said (trim y B)).machine = advantage (rival said B).machine ∧
    ∀ x, CappedShort B x → (code y).size ≤ x.o → Capped (trim y B) x
/-- A player that asks for a signature, asks for one on the string that it got, and lists the honest key. -/
def relay : Player (formBy e b) 1 Said := fun pk => .ask (.inl (0, [])) fun r => .ask (.inl (0, Option.getD (α := Bytes) r [])) fun _ =>
  .ret ([pk 0], [(0, [1])], false, [])
/-- It meets no caps as it stands, and its trimmed form does. -/
def Relays : Prop := ∀ e b, (∀ x, ¬ Capped (relay (e := e) (b := b)) x) ∧
  Capped (trim ([], [], false, []) (relay (e := e) (b := b))) ⟨2, 2, 0, 2 ^ 17, 2 ^ 17, 2 ^ 17⟩
/-- Control: the game on the wire can be won. A player with no move, which hopes for one key and for values of the hash, meets
caps and wins with a chance above 0. -/
def CanBeWon : Prop := ∀ e, ∃ (B : Player (formBy e priced) 1 Said) (o : ℕ), Capped B ⟨0, 0, 0, 0, o, 0⟩ ∧
  0 < advantage (rival (said e priced) B).machine
/-- The game does not turn on the extractor. -/
def SameGame : Prop := ∀ (e e' : Extractor) b U (B : Player (form b) U Said),
  advantage (rival (said e b) B).machine = advantage (rival (said e' b) B).machine

/-! ## Caps, prices and controls -/
theorem honestListed : HonestListed := fun b ξ k hb h => by
  refine ⟨by simp, fun pk hk => List.mem_singleton.1 hk ▸ (keyGen_length h).1, fun pk hk => ?_⟩
  obtain rfl := List.mem_singleton.1 hk
  simp only [keyGenInternal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨A, e, s, -, rfl⟩ := h
  have cut (x : Bytes) (t) (u : x.length = 32) : (pkDecode ml65 (pkEncode ml65 x t)).1 = x := by
    rw [pkDecode, pkEncode]; exact part_append_left _ _ u
  rw [cut _ _ (by rw [Fips204.part, List.length_take, List.length_drop, h_length]; decide)]
  have := expandA_keeps (p := ml65) (X := real) _ b { b with ntt := 1024 } ⟨le_rfl, le_rfl, hb, le_rfl⟩ A e
  exact Option.isSome_iff_exists.2 ⟨A, this⟩
theorem capsMet : CapsMet := fun e b => by
  have a : (code (.inl (0, [7]) : Move (formBy e b) 2)).size = 14 := by
    change 1 + (1 + (code ([7] : Bytes)).size + 1) + 1 = _; rw [size_bytes]; rfl
  have c : (code (.inr (.inl 1) : Move (formBy e b) 2)).size = 7 := by
    change Nat.size 1 + 1 + (1 + (Nat.size 1 + 1) + 1) + 1 = _; rw [Nat.size_one]
  have d : (code (empty : Move (formBy e b) 2)).size = 15 := by
    change Nat.size 1 + 1 + (Nat.size 1 + 1 + (1 + (Nat.size 2 + 1 + (1 + 1 + 1) + 1) + 1) + 1) + 1 = _; decide
  refine ⟨fun _ => ⟨⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨by rw [a]; exact (by decide : 1 * 14 ≤ 64), fun _ => ⟨by rw [a, c]; exact (by decide : 1 * 7 ≤ 64 - 1 * 14), fun _ =>
      ⟨by rw [a, c, d]; exact (by decide : 1 * 15 ≤ 64 - 1 * 14 - 1 * 7), fun _ => trivial⟩⟩⟩,
    fun _ _ _ => show 7 ≤ 8 by decide, fun u => ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    ⟨by rw [a]; exact (by decide : 1 * 14 ≤ 16), fun _ => ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _), fun _ =>
      ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _), fun _ => trivial⟩⟩⟩⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact Nat.not_succ_le_zero 0 (((h fun _ => []).2.1.2 none).2 ([] : Bytes)).1
  · exact Nat.not_succ_le_zero 0 ((h fun _ => []).1.2 none).1
  · exact Nat.not_succ_le_zero 0 ((h fun _ => []).2.2.2.2.1 0).1
  · have := (h fun _ => []).2.2.1.1
    rw [a] at this; exact absurd this (by decide : ¬ 1 * 14 ≤ 8)
  · have := (h fun _ => []).2.2.2.2.2.1
    rw [a] at this; exact absurd this (by decide : ¬ 1 * 14 ≤ 8)
theorem calls_le {Q α : Type} {R : Q → Type} {o : Q → Bool} : ∀ {p : Prog Q R α} {m n}, p.Calls o m → m ≤ n → p.Calls o n
  | .ret _, _, _, _, _ => trivial
  | .draw _ _, _, _, h, e => fun x => calls_le (h x) e
  | .ask _ _, _, _, h, e => ⟨h.1.trans e, fun r => calls_le (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem calls_coded {Q β : Type} {R : Q → Type} [Data β] [Data Q] [∀ x, Data (R x)] : ∀ {p : Prog Q R β} {n},
    p.Calls (fun _ => true) n → (coded p).Calls (fun _ => true) n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun x => calls_coded (h x)
  | .ask _ _, _, h => ⟨h.1, fun w => by dsimp only; split_ifs; exacts [calls_coded (h.2 _), trivial]⟩
theorem calls_boxed {Q α β : Type} {R : Q → Type} [Data α] [Data β] [Data Q] [∀ x, Data (R x)] {f : α → Prog Q R β} {n}
    (h : ∀ a, (f a).Calls (fun _ => true) n) (v) : (boxed f v).Calls (fun _ => true) n := by
  unfold boxed; split_ifs; exacts [calls_coded (h _), trivial]
theorem calls_closed {α : Type} {n} : ∀ p : Closed α, p.Calls (fun _ => true) n
  | .ret _ => trivial | .draw _ k => fun x => calls_closed (k x) | .ask x _ => x.elim
theorem pricesFair : PricesFair := fun e b ζ j v => by
  rcases j with _ | _ | _ | _ | _ | _ | j
  · trivial
  · exact calls_boxed (f := fun _ : Unit => (mldsa65 real b).keygen) (fun _ => calls_closed _) v
  · exact calls_boxed (f := fun x : (mldsa65 real b).SK × Bytes => (mldsa65 real b).sign x.1 x.2) (fun _ => calls_closed _) v
  · exact calls_boxed (f := check (said e b)) (fun y => calls_le (calls_map _ (verify_calls _ _)) ((show 2048 ≤ 2 ^ 64 by decide).trans (Nat.le_add_right _ _))) v
  · exact calls_boxed (f := fun y => (pure ((formBy e b).asserts (said e b y).1) : Closed _)) (fun _ => calls_closed _) v
  · exact calls_boxed (f := fun z : Said × _ => (pure (forged (said e b) z.1 z.2 (logOf (formBy e b) v.snd)) : Closed _))
      (fun _ => calls_closed _) v.fst
  · trivial
/-- Some path ends, and tolls only add. -/
theorem ends_some {β : Type} {E : Library} {P : β → ℕ → Prop} : ∀ {p : Run β} {m},
    Ends (Signs (mldsa65 real b)) E (2 ^ 16) P p m → ∃ r m', m ≤ m' ∧ P r m'
  | .ret _, _, h => ⟨_, _, le_rfl, h⟩
  | .draw l _, _, h => let ⟨x, hx⟩ := l.support_nonempty; ends_some (h x hx)
  | .ask (.inl _) _, _, h => by
    obtain ⟨_ | x, e⟩ := h.1
    · contradiction
    · obtain ⟨r, m, u, v⟩ := ends_some (h.2 (.inr x) e none (show 1 ≤ 2 ^ 16 by decide))
      exact ⟨r, m, (Nat.le_add_right _ _).trans u, v⟩
  | .ask (.inr z) _, _, h =>
    let ⟨x, hx⟩ := (E.law z.1 z.2).support_nonempty; let ⟨r, m, u, v⟩ := ends_some (h x hx); ⟨r, m, (Nat.le_add_right _ _).trans u, v⟩
theorem nil_fits : (code (α := (mldsa65 real b).PK) ([] : Bytes)).size ≤ 2 ^ 16 := (size_bytes []).trans_le (by decide)
theorem answers : Answers := fun e b p first ans last T h => by
  obtain ⟨r, m, -, -, -, -, u⟩ := ends_some (h _ nil_fits)
  obtain ⟨f, e⟩ := u.2.1.1
  have long (f : Fin 110 → Word) : code (List.ofFn f) ≠ .num 0 := by rw [List.ofFn_succ]; nofun
  exact long f e
theorem counts : Counts := fun _ b p T => ⟨T + 1, fun first ans c last h => by
  have e : code (.inr [] : Empty ⊕ Bytes) = .pair (.num 1) (.num 1) := rfl
  obtain ⟨r, m, -, -, -, -, one⟩ := ends_some (h _ nil_fits)
  obtain ⟨r', m', u, v, -⟩ := ends_some
    ((one.2 (.inr []) e none (show 1 ≤ 2 ^ 16 by decide)).2 (.inr []) e none (show 1 ≤ 2 ^ 16 by decide))
  change _ + (T + 1) + (T + 1) ≤ _ at u
  omega⟩

/-! ## Players -/
section
variable {Γ : Scheme} {F : Form Γ (noDigest Γ.Sig)} {U : ℕ} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem served_congr {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {f g : α × σ → Prog Q' R' β}
    (e : ∀ r, P r.1 → f r = g r) : ∀ {p : Prog Q R α} s, Leaves P p → (p.serve h s).bind f = (p.serve h s).bind g
  | .ret _, _, u => e _ u
  | .draw l _, s, u => congrArg (Prog.draw l) (funext fun x => served_congr h e s (u x))
  | .ask x _, s, u => (Law.bind_assoc ..).trans
    ((congrArg (Prog.bind (h x s)) (funext fun r => served_congr h e r.2 (u r.1))).trans (Law.bind_assoc ..).symm)
end
/-- What the game reads of a machine's output. -/
def seen (z : (formBy e b).Sub × Prop × (formBy e b).proof.Wit) : List (Bytes × Bytes) × Prop := ((formBy e b).asserts z.1, z.2.1)
theorem advantage_seen {U : ℕ} {M M' : (formBy e b).Machine U} (h : ∀ pk T s, seen (e := e) (b := b) <$> M pk T s = seen (e := e) (b := b) <$> M' pk T s) :
    advantage M = advantage M' := by
  have one (M : (formBy e b).Machine U) (keys T s) : (play M keys T s >>= fun r => pure (∃ u e, r.Forges (pub keys) u e) : Closed Prop) =
      (seen (e := e) (b := b) <$> M (pub keys) T s).serve (Form.host (fun u => (keys u).2) (fun u m => inside ((mldsa65 real b).sign (keys u).2 m))
        fun _ => sample (unif (formBy e b).Salt)) ⟨[], [], []⟩ >>= fun r => pure (∃ u e, (r.1.2 ∧ True) ∧ e ∈ r.1.1 ∧
          e.1 = pub keys u ∧ u ∉ r.2.corrupt ∧ (u, e.2) ∉ r.2.signed) := by
    rw [serve_map]
    refine (Law.bind_assoc ..).trans (.trans ?_ (Law.map_bind ..).symm)
    rfl
  unfold advantage
  refine congrArg _ (congrArg (Prog.bind _) (funext fun keys => congrArg (Prog.bind _) (funext fun T =>
    congrArg (Prog.bind _) (funext fun s => (one M keys T s).trans ?_))))
  rw [h]; exact (one M' keys T s).symm
/-- The check reads the strings of signers alone. -/
theorem verify_message (x : Claim) (m : ℕ → Bytes) (h : ∀ i ∈ x.signers, m i = x.message i) (π : List Word) :
    system.verify { x with message := m } π = system.verify x π := by
  have mu (j : ℕ) (hj : j < x.signers.card) : Claim.mu { x with message := m } (x.index j) = x.mu (x.index j) := by
    have : x.index j ∈ x.signers := by
      rw [Claim.index, List.getD_eq_getElem _ _ (by rwa [Finset.length_sort]), ← Finset.mem_sort (· ≤ ·)]
      exact List.getElem_mem _
    exact by unfold Claim.mu; rw [← h _ this]; rfl
  have known : Claim.known { x with message := m } = x.known := funext fun id =>
    congrArg (fun l => _ ++ _ :: _ ++ _ :: l) (List.flatMap_congr fun j hj => mu j (List.mem_range.1 hj))
  have data : Claim.data { x with message := m } = x.data := funext fun y => by
    unfold Claim.data Flat.pub
    congr 1
    funext j
    exact ite_congr rfl (fun hj => funext fun i => congrArg (·.getD i 0) (mu j hj)) fun _ => rfl
  have rest : Flat.verify { x with message := m } π = Flat.verify x π := funext fun id => by
    unfold Flat.verify; rw [known, data]; rfl
  change Prog.ask _ _ = Prog.ask _ _
  simp only [known, rest]
  rfl
/-- The output on the wire, and the moves for the calls of the game. -/
def wire (o : Claim × List Word) : Said := (o.1.keys, (o.1.signers.sort (· ≤ ·)).map fun i => (i, o.1.message i), o.1.small, o.2)
@[inherit_doc wire] def moved {U : ℕ} : (c : (formBy e b).Call U ⊕ (formBy e b).proof.In) →
    Prog (Move (formBy e b) U) (Reply (formBy e b) U) (Two Call.Answer (fun _ => (formBy e b).proof.Out) c)
  | .inl (.sign u m) => call (R := Reply (formBy e b) U) (.inl (u, m)) | .inl (.corrupt u) => call (R := Reply (formBy e b) U) (.inr (.inl u))
  | .inl (.register l) => l.elim | .inr c => call (R := Reply (formBy e b) U) (.inr (.inr c))
theorem lookup_wire (f : ℕ → Bytes) {i : ℕ} : ∀ {l : List ℕ}, i ∈ l → (l.map fun j => (j, f j)).lookup i = some (f i)
  | j :: l, h => by
    by_cases e : i = j
    · simp [e]
    · have : (i == j) = false := by simpa using e
      rw [List.map_cons, List.lookup_cons, this]; exact lookup_wire f ((List.mem_cons.1 h).resolve_left e)
theorem said_wire (o : Claim × List Word) (h : Held o.1.keys) :
    ∃ m, (∀ i ∈ o.1.signers, m i = o.1.message i) ∧ said e b (wire o) = ({ o.1 with message := m }, o.2) := by
  refine ⟨fun i => ((wire o).2.1.lookup i).getD [], fun i hi => ?_, Prod.ext ((if_pos h).trans ?_) rfl⟩
  · exact congrArg (·.getD []) (lookup_wire _ ((Finset.mem_sort (· ≤ ·)).2 hi))
  · congr 1
    simp [wire, Function.comp_def]
theorem players : Players := fun e b U A hA => by
  refine ⟨fun pk => wire <$> (A pk (fun _ => ()) ()).via moved, advantage_seen fun pk T s => ?_, fun n hn pk => calls_map _ ?_⟩
  · have back : rival (said e b) (fun pk => wire <$> (A pk (fun _ => ()) ()).via moved) pk T s =
        (fun o => said e b (wire o)) <$> A pk T s := by
      change said e b <$> Prog.via _ (wire <$> (A pk T s).via moved) = _
      rw [via_map, Functor.map_map]
      congr 1
      induction A pk T s with
      | ret _ => rfl
      | draw _ _ ih => exact congrArg _ (funext ih)
      | ask x _ ih =>
        rcases x with (_ | _ | l) | x
        exacts [congrArg _ (funext ih), congrArg _ (funext ih), l.elim, congrArg _ (funext ih)]
    unfold Adversary.machine
    rw [back]
    refine (Law.bind_assoc ..).trans ((congrArg (Prog.bind · _) (serve_map ..)).trans
      ((Law.map_bind ..).trans (.trans ?_ (Law.bind_assoc ..).symm)))
    refine served_congr _ (fun r hr => ?_) _ (hA pk T s)
    obtain ⟨m, hm, d⟩ := said_wire (e := e) (b := b) r.1 hr
    refine (Law.bind_assoc ..).trans (.trans ?_ (Law.bind_assoc ..).symm)
    change Prog.bind ((system.verify (said e b (wire r.1)).1 (said e b (wire r.1)).2).serve _ _)
      (fun z => .ret ((formBy e b).asserts (said e b (wire r.1)).1, z.1)) = Prog.bind ((system.verify r.1.1 r.1.2).serve _ _)
      fun z => .ret ((formBy e b).asserts r.1.1, z.1)
    rw [d, verify_message _ _ hm]
    have same : (formBy e b).asserts { r.1.1 with message := m } = (formBy e b).asserts r.1.1 := List.map_congr_left fun i hi =>
      congrArg (Prod.mk (Claim.key r.1.1 i)) (hm i ((Finset.mem_sort (· ≤ ·)).1 hi))
    exact congrArg (Prog.bind _) (funext fun z => congrArg (fun l => Prog.ret (l, z.1)) same)
  · have := hn pk (fun _ => ()) ()
    clear hn
    generalize A pk (fun _ => ()) () = p at this
    induction p generalizing n with
    | ret _ => trivial
    | draw _ _ ih => exact fun x => ih x _ (this x)
    | ask x _ ih =>
      rcases x with (_ | _ | l) | x
      exacts [⟨this.1, fun r => ih r _ (this.2 r)⟩, ⟨this.1, fun r => ih r _ (this.2 r)⟩, l.elim, ⟨this.1, fun r => ih r _ (this.2 r)⟩]

/-! ## Trimmed players, and a win -/
theorem trim_capped {Γ : Scheme} {F : Form Γ (noDigest Γ.Sig)} {U : ℕ} {Y : Type} [Data Γ.PK] [Data Γ.SK] [Data Γ.Sig] [Data F.proof.In]
    [Data F.proof.Out] [Data Y] {B : Player F U Y} {y : Y} (x : Caps) (h : CappedShort B x) (hy : (code y).size ≤ x.o) :
    Capped (trim y B) x := fun pk => by
  unfold trim
  split_ifs with k
  · have := h pk k
    exact ⟨cut_calls this.1, cut_calls this.2.1, cut_sends this.2.2.1, cut_leaves (P := fun y => (code y).size ≤ x.o) hy this.2.2.2.1,
      fun u => cut_calls (this.2.2.2.2.1 u), cut_sends this.2.2.2.2.2⟩
  · exact ⟨trivial, trivial, trivial, hy, fun _ => trivial, trivial⟩
theorem trimmed : Trimmed := fun Γ _ F _ Y said _ _ _ _ _ _ c s n fits U B y => ⟨by
  refine congrArg chance (bind_leaves (fun keys hk => congrArg (Prog.bind _) (funext fun T => congrArg (Prog.bind _) (funext fun s₀ =>
    congrArg (Prog.bind · _) (congrArg (Prog.bind · _) ?_)))) (leaves_each fits.keys U))
  have short : ∀ i, (code (pub keys i)).size ≤ 2 ^ 16 := fun i => (le_pair (hk i)).1
  change (((said <$> Prog.via _ (trim y B (pub keys))).serve _ _).bind _).serve _ _ = (((said <$> Prog.via _ (B (pub keys))).serve _ _).bind _).serve _ _
  rw [trim, if_pos short, serve_map, serve_map, Law.map_bind, Law.map_bind]
  refine cut_served _ _ _ (fun x T v => ?_) _ _ _ _
  rcases x with x | i | x
  · exact Ladder.leaves_bind (fun _ u => u) (Ladder.leaves_bind (fun _ u => u) (leaves_via (fits.signed _ _)))
  · exact (le_pair (hk i)).2
  · exact leaves_any (fun r => (fits.values.2 _).trans fits.values.1) _, trim_capped⟩
theorem relays : Relays := fun e b => by
  have out (k : Bytes) : (code (([k], [(0, [1])], false, []) : Said)).size = (code k).size + 21 := by
    change (code k).size + 1 + 1 + ((1 + (code ([1] : Bytes)).size + 1 + 1 + 1) + (1 + 1 + 1) + 1) + 1 = _
    rw [size_bytes [1], List.length_singleton]
  refine ⟨fun x h => ?_, trim_capped _ (fun pk hk => ?_) (show 7 ≤ 2 ^ 17 by decide)⟩
  · have := (h fun _ => List.replicate x.o 0).2.2.2.1 none none
    change (code (([List.replicate x.o 0], [(0, [1])], false, []) : Said)).size ≤ _ at this
    rw [out, size_bytes, List.length_replicate] at this; omega
  · have a : (code (.inl (0, []) : Move (formBy e b) 1)).size = 6 := by
      change 1 + (1 + (code ([] : Bytes)).size + 1) + 1 = _; rw [size_bytes]; rfl
    have two (r : Option Bytes) (hr : (code r).size ≤ 2 ^ 16) : 1 * (code (.inl (0, r.getD []) : Move (formBy e b) 1)).size ≤
        2 ^ 17 - 1 * (code (.inl (0, []) : Move (formBy e b) 1)).size := by
      rw [a, Nat.one_mul]
      change 1 + (1 + (code (Option.getD (α := Bytes) r [])).size + 1) + 1 ≤ _
      cases r with
      | none => change 1 + (1 + (code ([] : Bytes)).size + 1) + 1 ≤ _; rw [size_bytes]; decide
      | some r =>
        have := (le_pair hr).2
        change 1 + (1 + (code (α := Bytes) r).size + 1) + 1 ≤ _
        change (code (α := Bytes) r).size ≤ _ at this; omega
    have one : 1 * (code (.inl (0, []) : Move (formBy e b) 1)).size ≤ 2 ^ 17 := by rw [a]; decide
    refine ⟨⟨show 1 ≤ 2 by decide, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩, ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩,
      ⟨one, fun r hr => ⟨two r hr, fun _ _ => trivial⟩⟩, fun _ _ _ _ => (out _).trans_le ?_,
      fun u => ⟨(Bool.toNat_le _).trans (by decide), fun _ _ => ⟨(Bool.toNat_le _).trans ?_, fun _ _ => trivial⟩⟩,
      ⟨one, fun r hr => ⟨two r hr, fun _ _ => trivial⟩⟩⟩
    · have : (code (α := Bytes) (pk 0)).size ≤ 2 ^ 16 := hk 0
      change (code (α := Bytes) (pk 0)).size + 21 ≤ 2 ^ 17; omega
    · exact Nat.le_sub_of_add_le (Nat.add_le_add_left (Bool.toNat_le _) 1)
theorem canBeWon : CanBeWon := fun e => by
  obtain ⟨pk, sk, hk, -⟩ := Fips204.Witness.keyGens.2.1
  replace hk : keyGenInternal ml65 real priced (List.ofFn fun i : Fin 32 => Fips204.Witness.key65.seed.getD i 0) = some (pk, sk) := by
    rw [show List.ofFn (fun i : Fin 32 => Fips204.Witness.key65.seed.getD i 0) = Fips204.Witness.key65.seed by decide]
    exact keyGenInternal_keeps _ Bound.least priced ⟨le_rfl, le_rfl, by decide, by decide⟩ _ hk
  have held : Held [pk] := honestListed priced _ _ le_rfl hk
  let x : Claim := claimed ([pk], [(0, [])], false, [])
  have hx : x = ⟨[pk], {0}, fun i => ([(0, [])].lookup i).getD [], false⟩ := if_pos held
  obtain ⟨D, π, hD⟩ := Flat.accepts.2 x (by
    rw [hx]; exact ⟨held.1, Finset.singleton_nonempty 0, by simp, fun k h => ⟨held.2.1 k h, _, held.2.2 k h⟩⟩)
  refine ⟨fun _ => .ret ([pk], [(0, [])], false, π), _, fun _ => ⟨trivial, trivial, trivial, le_rfl, fun _ => trivial, trivial⟩, Can.pos ?_⟩
  obtain ⟨log, hl⟩ := can_oracle (R := Call.Answer (F := formBy e priced) (U := 1)) (formBy e priced).proof D
    (p := system.verify x π) (fun _ _ _ => noDraw_via _ (noDraw_via _ (noDraw_map _ (noDraw_prog _)))) hD (fun _ => none) nofun
  have one : Can (mldsa65 real priced).keygen (pk, sk) :=
    ⟨_, PMF.mem_support_uniformOfFintype _, congrArg (Option.getD · (([], []) : Bytes × Bytes)) hk⟩
  have all : Can (each 1 fun _ => (mldsa65 real priced).keygen) fun _ => (pk, sk) := by
    refine Can.bind ?_ one
    exact funext fun i => Fin.cases rfl (·.elim0) i
  have run : Can ((rival (said e priced) fun _ : Fin 1 → _ => .ret ([pk], [(0, [])], false, π)).machine (fun _ => pk) (fun _ => ()) ())
      (x, True, (formBy e priced).proof.extract log x π) := by
    change Can (Prog.bind (Prog.serve _ (system.verify x π) _) _) _
    refine Can.bind ?_ hl
    rfl
  refine Can.bind ?_ all
  refine ⟨fun _ => (), PMF.mem_support_uniformOfFintype _, (), PMF.mem_support_uniformOfFintype _, ?_⟩
  change Can (Prog.bind (Prog.bind (Prog.serve _ _ _) _) _) _
  rw [Law.bind_assoc]
  refine Can.bind ?_ (run.serve _ _)
  refine eq_true ⟨0, (pk, []), ⟨trivial, trivial⟩, ?_, rfl, nofun, nofun⟩
  change (pk, []) ∈ List.map _ (Finset.sort x.signers _)
  rw [hx]; exact List.mem_map.2 ⟨0, by simp, rfl⟩

/-! ## The game and the extractor -/
section
variable {U : ℕ}
abbrev LogAt (b : Bound) := (form b).proof.In → Option (form b).proof.Out
def hostOf (e : Extractor) (keys : Fin U → Bytes × Bytes) : (c : (formBy e b).Call U) → (formBy e b).View U → Closed (c.Answer × (formBy e b).View U) :=
  Form.host (fun u => (keys u).2) (fun u m => inside ((mldsa65 real b).sign (keys u).2 m)) fun _ => sample (unif (formBy e b).Salt)
def fin (e : Extractor) (keys : Fin U → Bytes × Bytes) (r : ((formBy e b).Sub × Prop × (formBy e b).proof.Wit) × (formBy e b).View U) : Closed Prop :=
  .ret (∃ u z, Run.Forges (F := formBy e b) ⟨r.1.1, r.1.2.1 ∧ True, r.1.2.2, r.2⟩ (pub (Γ := mldsa65 real b) keys) u z)
def tail (e : Extractor) (keys : Fin U → Bytes × Bytes) (x : Claim) (π : List Word)
    (q : Prog (form b).proof.In (fun _ => (form b).proof.Out) Prop) (log : LogAt b) (sg : List (Fin U × Bytes)) (cr : List (Fin U)) : Closed Prop :=
  (((q.serve (R' := Call.Answer (F := formBy e b) (U := U)) (formBy e b).proof.oracle log).bind fun z =>
    .ret ((x, z.1, (formBy e b).proof.extract z.2 x π) : (formBy e b).Sub × Prop × (formBy e b).proof.Wit)).serve (hostOf e keys) ⟨sg, cr, []⟩).bind (fin e keys)
theorem tail_eq (e e' : Extractor) (keys : Fin U → Bytes × Bytes) (x π sg cr) : ∀ q (log : LogAt b), tail e keys x π q log sg cr = tail e' keys x π q log sg cr
  | .ret _, _ => rfl
  | .draw l k, log => congrArg (Prog.draw l) (funext fun a => tail_eq e e' keys x π sg cr (k a) log)
  | .ask c k, log => by
    cases h : log c with
    | some v =>
      have one (e : Extractor) : tail e keys x π (.ask c k) log sg cr = tail e keys x π (k v) log sg cr := by
        unfold tail; simp only [Prog.serve, ProofSystem.oracle, keeps]; erw [h]; rfl
      rw [one, one]; exact tail_eq e e' keys x π sg cr (k v) log
    | none =>
      have one (e : Extractor) : tail e keys x π (.ask c k) log sg cr =
          .draw (unif (form b).proof.Out) fun v => tail e keys x π (k v) (Function.update log c (some v)) sg cr := by
        unfold tail; simp only [Prog.serve, ProofSystem.oracle, keeps]; erw [h]; rfl
      rw [one, one]; exact congrArg _ (funext fun v => tail_eq e e' keys x π sg cr (k v) _)
def whole (e : Extractor) (keys : Fin U → Bytes × Bytes) (p : Prog (Move (form b) U) (Reply (form b) U) Said) (log : LogAt b) (sg : List (Fin U × Bytes)) (cr : List (Fin U)) : Closed Prop :=
  ((((rival (said e b) (fun _ => p) (fun u => (keys u).1) (fun _ => ()) ()).serve (keeps fun _ => unif (formBy e b).proof.Out) log).bind fun z =>
    (((formBy e b).proof.verify z.1.1 z.1.2).serve (formBy e b).proof.oracle z.2).bind fun y =>
      .ret ((z.1.1, y.1, (formBy e b).proof.extract y.2 z.1.1 z.1.2) : (formBy e b).Sub × Prop × (formBy e b).proof.Wit)).serve
        (hostOf e keys) ⟨sg, cr, []⟩).bind (fin e keys)
theorem whole_eq (e e' : Extractor) (keys : Fin U → Bytes × Bytes) : ∀ p (log : LogAt b) sg cr, whole e keys p log sg cr = whole e' keys p log sg cr
  | .ret y, log, sg, cr => tail_eq e e' keys (claimed y) y.2.2.2 sg cr (system.verify (claimed y) y.2.2.2) log
  | .draw l k, log, sg, cr => congrArg (Prog.draw l) (funext fun a => whole_eq e e' keys (k a) log sg cr)
  | .ask (.inl x) k, log, sg, cr => congrArg (Prog.draw _) (funext fun a => whole_eq e e' keys (k _) log (x :: sg) cr)
  | .ask (.inr (.inl u)) k, log, sg, cr => whole_eq e e' keys (k (keys u).2) log sg (u :: cr)
  | .ask (.inr (.inr c)) k, log, sg, cr => by
    cases h : log c with
    | some v =>
      have one (e : Extractor) : whole e keys (.ask (.inr (.inr c)) k) log sg cr = whole e keys (k v) log sg cr := by
        change Prog.bind (Prog.serve _ (Prog.bind (Prog.bind (keeps _ (.inr c) log) _) _) _) _ = _
        simp only [keeps]; erw [h]; rfl
      rw [one, one]; exact whole_eq e e' keys (k v) log sg cr
    | none =>
      have one (e : Extractor) : whole e keys (.ask (.inr (.inr c)) k) log sg cr =
          .draw (unif (form b).proof.Out) fun v => whole e keys (k v) (Function.update log c (some v)) sg cr := by
        change Prog.bind (Prog.serve _ (Prog.bind (Prog.bind (keeps _ (.inr c) log) _) _) _) _ = _
        simp only [keeps]; erw [h]; rfl
      rw [one, one]; exact congrArg _ (funext fun v => whole_eq e e' keys (k v) _ sg cr)
end
theorem sameGame : SameGame := fun e e' b U B => by
  have one (e : Extractor) (keys : Fin U → Bytes × Bytes) : (play (rival (said e b) B).machine keys (fun _ => ()) () >>= fun r =>
      pure (∃ u z, r.Forges (pub keys) u z) : Closed Prop) = whole e keys (B fun u => (keys u).1) (fun _ => none) [] [] :=
    Law.bind_assoc ..
  unfold advantage
  refine congrArg _ (congrArg (Prog.bind _) (funext fun keys => congrArg (Prog.bind _) (funext fun T =>
    congrArg (Prog.bind _) (funext fun s => ?_))))
  exact (one e keys).trans ((whole_eq e e' keys _ _ _ _).trans (one e' keys).symm)
end Aggregate.Forgers.Witness
