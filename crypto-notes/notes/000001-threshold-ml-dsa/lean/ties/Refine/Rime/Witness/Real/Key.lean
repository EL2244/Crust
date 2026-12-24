import Refine.Rime.Witness.Real.Steps
import Fips204.Main
import Refine.Rime.Witness.Real.Run.Names
import Refine.Rime.Witness.Real.Run.Named
import Refine.Rime.Witness.Real.Run.Certify1
import Refine.Rime.Witness.Real.Run.Certify2
import Refine.Rime.Witness.Real.Run.Pieces
import Refine.Rime.Witness.Real.Run.Key
/-! # From the values of the run to Check and Recover of the model -/
noncomputable section
namespace RimeReal
open Classical Rime Rime.Tie Rime.Tie.Witness Rime.Tie.Witness.Whole Rime.Encoding Rime.Masked Finset RimeReal.Values
open Common hiding Dig Seed
open Fips204 (ml65 ml87 real toMat)
open Fips204.Keccak (shake256 shake128)
open Refine.Mldsa (used)
open RimeTwin (pieceOf rests blockOf pieceIs_spec checks_spec matrixT_spec)
attribute [local instance] form
attribute [local irreducible] gaussianSample keyCheck stockPiece cells Rime.choose Wide.intt Common.image Oracles.matrix wide
  Fips204.keyGen Fips204.sign
attribute [local irreducible] Values.xi1 Values.key1 Values.own1 Values.pieceKey1 Values.pieceLabel1 Values.piece1 Values.boxed1 Values.mac1
  Values.certified1 Values.token1 Values.sd1 Values.coin1 Values.xi2 Values.key2 Values.own2 Values.pieceKey2
  Values.pieceLabel2 Values.piece2 Values.boxed2 Values.mac2 Values.certified2 Values.token2 Values.sd2 Values.coin2 Values.pid
  Values.idLabel Values.shared Values.pub Values.gid Values.mu Values.handle Values.ssid Values.lb Values.keySum Values.sigSum
  Values.sum Values.column0 Values.column1 Values.label01 Values.nonce01 Values.label02 Values.nonce02 Values.score0
  Values.cells0 Values.opened0 Values.high0 Values.label11 Values.nonce11 Values.label12 Values.nonce12 Values.score1
  Values.cells1 Values.opened1 Values.high1 Values.label21 Values.nonce21 Values.label22 Values.nonce22 Values.score2
  Values.cells2 Values.opened2 Values.high2

open Fips204 in
/-- Verify accepts what Sign gives. -/
theorem sound (φ : Fns) (y : Key) (c m : Bytes) (r : Key) (s : B 4627) (h : φ.stock.sign y c m r = some s) :
    φ.stock.verify (φ.stock.pub y) c m s = true := by
  simp only [Fns.stock] at h ⊢
  cases e : keyGen ml87 real used y.bytes with
  | none => rw [e] at h; cases h
  | some x =>
    obtain ⟨pk, sk⟩ := x
    rw [e] at h
    have C := Fips204.Main.correct ml87 (.inr (.inr rfl)) real used pk sk
    obtain ⟨lp, ls, pr⟩ := C.1 _ e
    simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.join_eq_some_iff] at h
    obtain ⟨fit, z, hz, rfl⟩ := h
    have v := ((C.2 ls pr m r.bytes c [] z).2.2.1) hz
    have lz : z.length = 4627 := by
      by_contra n
      have l87 : ml87.sigLen = 4627 := congrArg (·.2.2) Fips204.Main.lengths.2.2
      unfold Fips204.verify Fips204.verifyInternal Fips204.verifyMu at v
      split at v
      · cases v
      · rw [if_pos (.inr (by rw [l87]; exact n))] at v; cases v
    have lp' : pk.length = 2592 := lp.trans (congrArg (·.1) Fips204.Main.lengths.2.2)
    simp only [Option.elim, B.bytes, Rust.ofFn_fix _ _ lz, Rust.ofFn_fix _ _ lp', decide_eq_true_eq]
    exact ⟨fit, v⟩
/-- A value for each party. -/
def two {α : Type} (a b : α) (j : Fin 2) : α := if j = 0 then a else b
theorem both {P : Fin 2 → Prop} (a : P 0) (b : P 1) : ∀ j, P j := Fin.forall_fin_two.2 ⟨a, b⟩
variable (φ : Fns) (κ : Caps 2)
abbrev GG := G (ρ := rowAt 3) φ.stock κ
abbrev std : Oracles (ρ := rowAt 3) φ.stock κ := ⟨shake256, shake128⟩
abbrev ww := wire (ρ := rowAt 3) φ.stock κ
def descr : Description (GG φ κ) := ⟨ascii "real", fun j => φ.stock.pub (hk (std φ κ) (.identity (seed j)))⟩
def setOf (j : Fin 2) : PieceSet (GG φ κ) := ⟨{j}, card_singleton j⟩
def publics : Public (GG φ κ) where
  rho := rho
  sid := sid
  img C := image ((std φ κ).matrix rho) (pieceOf (if (0 : Fin 2) ∈ C.1 then piece2 else piece1))
  ids j := (keyIdAt (std φ κ) (rootAt (std φ κ) (secret j)).1 sid j j, (above j).map (keyIdAt (std φ κ) pair sid j), none)
def keyName : Dig := keyNameAt (std φ κ) (descr φ κ) view (publics φ κ)
def box (j : Fin 2) : Box := boxAt (std φ κ) (seed j) j (keyName φ κ) (flat (secret j))
def signed (j : Fin 2) : Option (B 4627) := φ.stock.sign (hk (std φ κ) (.identity (seed j))) (context "certify")
  (hk (std φ κ) (.certify (keyName φ κ) (number (G := GG φ κ) j) (box φ κ j))).bytes fun _ => two rnd1 rnd2 j
def record : RecoveryData (GG φ κ) := ⟨view, publics φ κ, fun j => (box φ κ j, (signed φ κ j).getD 0)⟩
def grp : Group (GG φ κ) := groupOf (std φ κ) (keyName φ κ) (publics φ κ)
def share (j : Fin 2) : Held (GG φ κ) := heldAt (std φ κ) (publics φ κ) j (secret j)
def everyone : SignerSet (GG φ κ) := ⟨univ, rfl⟩

/-! ## Sets -/
theorem sets : pieceSets (GG φ κ) = [setOf φ κ 0, setOf φ κ 1] :=
  (by decide +kernel : ((List.range (2 ^ 2)).filterMap fun m => let C := univ.filter fun i : Fin 2 => m.testBit i
    if h : #C = 2 - 1 then some (⟨C, h⟩ : {C : Finset (Fin 2) // #C = 2 - 1}) else none) = [⟨{0}, rfl⟩, ⟨{1}, rfl⟩])
theorem held_is : held (G := GG φ κ) (0 : Fin 2) = [setOf φ κ 1] ∧ held (G := GG φ κ) (1 : Fin 2) = [setOf φ κ 0] := by
  constructor <;> rw [held, sets] <;> simp [setOf]
theorem sum_sets {M : Type} [AddCommMonoid M] (f : PieceSet (GG φ κ) → M) : ∑ C, f C = f (setOf φ κ 0) + f (setOf φ κ 1) := by
  rw [← sum_pair fun h => absurd (congrArg Subtype.val h) (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
  refine sum_congr (eq_univ_of_forall fun C => ?_).symm fun _ _ => rfl
  obtain ⟨j, hj⟩ := card_eq_one.1 C.2
  obtain rfl : C = setOf φ κ j := Subtype.ext hj
  revert j; exact fun j _ => both (P := fun j => setOf φ κ j ∈ ({setOf φ κ 0, setOf φ κ 1} : Finset _)) (by simp) (by simp) j
theorem all_sign (S : SignerSet (GG φ κ)) : S = everyone φ κ := Subtype.ext (eq_univ_of_card _ S.2)
theorem mem_all (j : Fin 2) : mem (everyone φ κ) j = j := by
  have := list_mem (everyone φ κ)
  rw [show listOf (everyone φ κ).1 = List.ofFn id from (by decide : listOf (univ : Finset (Fin 2)) = List.ofFn id)] at this
  exact (congrFun (List.ofFn_injective this) j).symm
theorem width_is : (GG φ κ).width = 4 := by rw [Setting.width, sets]; rfl
theorem numbers : ∀ i j : Fin 2, pairNumber (G := GG φ κ) i j = two (two 4097 8193 j) (two 8193 8194 j) i :=
  (by decide : ∀ i j : Fin 2, min (i.val + 1) (j.val + 1) + 2 ^ 12 * max (i.val + 1) (j.val + 1) = two (two 4097 8193 j) (two 8193 8194 j) i)
theorem pad_is (s : Key) (m : Dig) : (hk (std φ κ) (.box s m)).bytes =
    (Stream.cut (shake256 (frame "rime/keygen/box" [s.bytes, m.bytes])) 0 128).bytes := by
  have (o : Stream) {a b : ℕ} (h : a = b) : (o.cut 0 a).bytes = (o.cut 0 b).bytes := by subst h; rfl
  exact this _ (by rw [width_is])
theorem heads : pre = "rime/masked-65/" := if_neg (by decide)

/-! ## Hashes -/
theorem at_key {x : Point (GG φ κ)} {n head parts y} (e : input (ww φ κ) x = frame head parts) (h : gives n head parts y = true) :
    (Stream.cut (shake256 (input (ww φ κ) x)) 0 n).bytes = y := e ▸ gives_spec h
variable {φ κ}
theorem xi_is : ∀ j, (hk (std φ κ) (.identity (seed j))).bytes = two xi1 xi2 j :=
  both (at_key φ κ (x := .identity _) rfl xi1_is) (at_key φ κ (x := .identity _) rfl xi2_is)
theorem root_is : ∀ j, (rootAt (std φ κ) (secret j)).1.bytes = two key1 key2 j :=
  both (at_key φ κ (x := .rootKey _) (by simp only [input, heads, String.reduceAppend]; rfl) key1_is)
    (at_key φ κ (x := .rootKey _) (by simp only [input, heads, String.reduceAppend]; rfl) key2_is)
theorem id_is {K : Key} {k n y} (i j : Fin 2) (e : K.bytes = k) (c : 256 * pairNumber (G := GG φ κ) i j = n) (hn : n < 2 ^ 32)
    (h : starts k 1 n idLabel 64 y = true) : (keyIdAt (std φ κ) K sid i j).bytes = y := by
  have l : (hk (std φ κ) (.id sid)).bytes = idLabel := at_key φ κ (x := .id _) (by simp only [input, heads, String.reduceAppend]) idLabel_is
  rw [← starts_spec hn (by decide) h, ← l, ← e, ← c]; rfl
theorem pub_of {y : Key} {x k s} (e : y.bytes = x) (h : Fips204.keyGen ml87 real used x = some (k, s)) (l : k.length = 2592) :
    (φ.stock.pub y).bytes = k ∧ φ.stock.made y = true := by
  subst e
  simp only [Fns.stock, h, Option.elim_some, Option.isSome_some, and_true]
  exact Rust.ofFn_fix _ _ l
theorem listed : Names (descr φ κ) ∧ (∀ j, Lists (std φ κ) (descr φ κ) j (seed j)) ∧ (pid (std φ κ) (descr φ κ)).bytes = Values.pid ∧
    head <+: paramsBytes (ww φ κ) (descr φ κ) ∧ (paramsBytes (ww φ κ) (descr φ κ)).length = 5195 := by
  obtain ⟨k₁, s₁, k₂, s₂, e₁, e₂, l₁, l₂, ne, h⟩ := named_spec pid_is
  have a : B.bytes (n := 2592) ((descr φ κ).keys (0 : Fin 2)) = k₁ := (pub_of (φ := φ) (xi_is 0) e₁ l₁).1
  have b : B.bytes (n := 2592) ((descr φ κ).keys (1 : Fin 2)) = k₂ := (pub_of (φ := φ) (xi_is 1) e₂ l₂).1
  have p : paramsBytes (ww φ κ) (descr φ κ) = head ++ (k₁ ++ k₂) := by
    have f : (parties (GG φ κ)).flatMap (fun j => (ww φ κ).vk ((descr φ κ).keys j)) = k₁ ++ k₂ := by
      rw [show parties (GG φ κ) = [(0 : Fin 2), 1] from rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      dsimp only
      rw [a, b]
    rw [paramsBytes, f, show (ww φ κ).suite = 33 from (by decide : suite (rowAt 3) = 33), show (ww φ κ).attemptBytes = le16 3 from rfl,
      show (descr φ κ).name = ascii "real" from rfl]
    exact congrArg (· ++ (k₁ ++ k₂)) (by decide +kernel : ([1, 33, .ofNat 256 2, .ofNat 256 2] ++
      .ofNat 256 (ascii "real").length :: (le16 3 ++ ascii "real") : Bytes) = head)
  have c : (descr φ κ).keys (0 : Fin 2) ≠ (descr φ κ).keys (1 : Fin 2) := fun e => ne (a.symm.trans ((congrArg _ e).trans b))
  refine ⟨⟨(by decide : (ascii "real").length < 256), both (both (fun _ => rfl) fun e => absurd e c) (both (fun e => absurd e.symm c) fun _ => rfl)⟩,
    both ⟨(pub_of (φ := φ) (xi_is 0) e₁ l₁).2, rfl⟩ ⟨(pub_of (φ := φ) (xi_is 1) e₂ l₂).2, rfl⟩, ?_, p ▸ List.prefix_append .., by rw [p, List.length_append, List.length_append, l₁, l₂]; decide⟩
  rw [← h, ← p]; rfl
theorem keyed : ∃ B, Fips204.expandA ml65 real used rho.bytes = some B ∧ (std φ κ).matrix rho = toMat B ∧ (grp φ κ).key = rests q 6 23 sum ∧
    (keyName φ κ).bytes = gid ∧ real.h (grp φ κ).pk.encode 32 = keySum ∧ muAt (std φ κ) (grp φ κ) [] message = mu := by
  obtain ⟨B, f, e, hf, h⟩ := matrixT_spec key_check
  rw [Bool.and_eq_true] at h
  have m : (std φ κ).matrix rho = toMat B := (Combine.matrix_out (std φ κ) rho e).symm
  obtain ⟨h₁, h₂, h₃, h₄⟩ := keys_spec hf h.1
  rw [← m] at h₁ h₂ h₃ h₄
  have k : (grp φ κ).key = image ((std φ κ).matrix rho) (pieceOf piece2) + image ((std φ κ).matrix rho) (pieceOf piece1) := sum_sets φ κ _
  have pk : (grp φ κ).pk.encode = rho.bytes ++ bitPack 10 fun i => (high (image ((std φ κ).matrix rho) (pieceOf piece2) +
      image ((std φ κ).matrix rho) (pieceOf piece1)) i).val := by rw [← k, PK.encode_form]; rfl
  have pub : (hk (std φ κ) (.publicValues (publics φ κ))).bytes = Values.pub := by
    rw [← h₂, ← cut_bytes, ← id_is (φ := φ) (κ := κ) 0 0 (root_is 0) (by rw [numbers]; rfl) (by decide) own1_is,
      ← id_is (φ := φ) (κ := κ) 1 1 (root_is 1) (by rw [numbers]; rfl) (by decide) own2_is, ← id_is (φ := φ) (κ := κ) 0 1 rfl (by rw [numbers]; rfl) (by decide) shared_is]
    refine congrArg (fun x => (Stream.cut (shake256 (frame "rime/keygen/public" [x])) 0 64).bytes) (?_ : publicBytes (ww φ κ) _ = _)
    rw [publicBytes, sets, show parties (GG φ κ) = [(0 : Fin 2), 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, idsBytes, publics, digs, Option.elim_none,
      show above (G := GG φ κ) (0 : Fin 2) = [(1 : Fin 2)] from rfl, show above (G := GG φ κ) (1 : Fin 2) = [] from rfl, List.map_cons, List.map_nil]
    rfl
  refine ⟨B, e, m, k.trans h₁, at_key φ κ (x := .group ..) (by simp only [input, listed.2.2.1, pub]) gid_is, pk ▸ h₃, ?_⟩
  rw [← h₄, ← pk]
  exact (mu_same (deskOf (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ) 0 0 0)).trans (Combine.mu_eq ..)
theorem gid_eq : (keyName φ κ).bytes = gid := keyed.choose_spec.2.2.2.1

/-! ## Check -/
theorem box_is {j : Fin 2} {n m b c} (hn : number (G := GG φ κ) j = n) (h₁ : gives 64 "rime/keygen/mac" [(seed j).bytes, gid, le16 n, flat (secret j)] m = true)
    (h₂ : Fips204.Twin.hash (frame "rime/keygen/box" [(seed j).bytes, m]) 128 (fun x => decide (xorBytes (flat (secret j)) x = b)) = true)
    (h₃ : gives 64 "rime/keygen/certify" [gid, le16 n, b ++ m] c = true) :
    (hk (std φ κ) (.certify (keyName φ κ) (number (G := GG φ κ) j) (box φ κ j))).bytes = c := by
  subst hn
  have a : (hk (std φ κ) (.mac (seed j) (keyName φ κ) (number (G := GG φ κ) j) (flat (secret j)))).bytes = m :=
    at_key φ κ (x := .mac ..) (by simp only [input, gid_eq]) h₁
  rw [Fips204.Twin.hash_eq, decide_eq_true_eq, ← cut_bytes, ← a] at h₂
  exact at_key φ κ (x := .certify ..) (by simp only [input, gid_eq, boxBytes, box, boxAt]; rw [pad_is, h₂, a]) h₃
theorem signed_some : ∀ j, (signed φ κ j).isSome := by
  have {j : Fin 2} {x c r} (e₁ : two xi1 xi2 j = x) (e₂ : two rnd1 rnd2 j = r)
      (e₃ : (hk (std φ κ) (.certify (keyName φ κ) (number (G := GG φ κ) j) (box φ κ j))).bytes = c)
      (h : certifies x (ascii "rime/keygen/certify") c (.replicate 32 r) = true) : (signed φ κ j).isSome := by
    obtain ⟨k, sk, s, e, fit, es⟩ := certifies_spec h
    simp only [signed, Fns.stock]
    erw [xi_is j, e₁, e, e₃, e₂, Option.bind_some, if_pos fit, B.bytes, List.ofFn_const, show context "certify" = ascii "rime/keygen/certify" by
      simp only [context, String.reduceAppend], es]
    rfl
  exact both (this rfl rfl (box_is rfl mac1_is boxed1_is certified1_is) certifies1) (this rfl rfl (box_is rfl mac2_is boxed2_is certified2_is) certifies2)
theorem isRecord : IsRecord (descr φ κ) (recordBytes (descr φ κ) (record φ κ)) (record φ κ) := by
  refine ⟨fun j => ⟨⟨List.length_map _, by simp [record, publics]⟩, ?_⟩, rfl⟩
  have : secretLength (G := GG φ κ) j = 3 := both (P := fun j => secretLength (G := GG φ κ) j = 3)
    (by rw [secretLength, (held_is φ κ).1]; rfl) (by rw [secretLength, (held_is φ κ).2]; rfl) j
  simp only [record, box, boxAt, this]
  rw [xorBytes_length, pad_is, flat_length, length_B]; rfl
theorem record_short : (recordBytes (descr φ κ) (record φ κ)).length < 2 ^ 16 := by
  have b (j : Fin 2) : (box φ κ j).1.length = 96 := by rw [box, boxAt]; dsimp only; rw [xorBytes_length, pad_is, flat_length, length_B]; rfl
  rw [recordBytes, headBytes, publicBytes, sets, show parties (G (ρ := rowAt 3) φ.stock κ) = [(0 : Fin 2), 1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, idsBytes, record, publics, Option.elim_none, List.length_append, listed.2.2.2.2,
    show above (G := GG φ κ) (0 : Fin 2) = [(1 : Fin 2)] from rfl, show above (G := GG φ κ) (1 : Fin 2) = [] from rfl, digs_length,
    List.length_map, List.length_cons, List.length_nil, wide_length, length_B, certBytes, boxBytes, b, Rust.le_length]
  omega
theorem checks : run (std φ κ) () (check (descr φ κ) (record φ κ)) = some (grp φ κ) := by
  rw [run_check _ () _ _ isRecord, if_pos fun j => ?_]; · rfl
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (signed_some (φ := φ) (κ := κ) j)
  have := sound φ _ _ _ _ s e
  unfold Certified
  simp only [record, e, Option.getD_some]
  exact this

/-! ## Load -/
theorem piece_at {j : Fin 2} {C n k l S} (hn : setNo C.1 = n) (h₁ : gives 32 "rime/masked-65/piece/key" [(sown j).bytes, sid.bytes, le16 n] k = true)
    (h₂ : gives 64 "rime/masked-65/piece" [sid.bytes, le16 n, [0]] l = true) (h₃ : RimeTwin.pieceIs k l S = true) :
    pieceAt (std φ κ) (sown j) sid C = some (0, pieceOf S) := by
  subst hn
  have a : (hk (std φ κ) (.pieceKey (sown j) sid C)).bytes = k := at_key φ κ (x := .pieceKey ..) (by simp only [input, heads, String.reduceAppend]) h₁
  have b : (hk (std φ κ) (.piece sid C 0)).bytes = l := at_key φ κ (x := .piece ..) (by simp only [input, heads, String.reduceAppend]; rfl) h₂
  have t : tryAt (std φ κ) (hk (std φ κ) (.pieceKey (sown j) sid C)) sid C 0 = some (pieceOf S) := by rw [← pieceIs_spec h₃, ← a, ← b]; rfl
  rw [pieceAt, show List.finRange 64 = 0 :: (List.finRange 64).tail from rfl, triesAt, t, Option.bind_some, if_pos (.inr rfl)]
theorem drawn_at : drawnAt (std φ κ) (publics φ κ) (0 : Fin 2) (secret 0) (setOf φ κ 1) = some (0, pieceOf piece1) ∧
    drawnAt (std φ κ) (publics φ κ) (1 : Fin 2) (secret 1) (setOf φ κ 0) = some (0, pieceOf piece2) :=
  ⟨by rw [drawnAt, seedAt, (held_is φ κ).1, List.idxOf_cons_self]
      exact piece_at (j := 0) (by simp [setNo, setOf]) pieceKey1_is pieceLabel1_is piece1_drawn,
    by rw [drawnAt, seedAt, (held_is φ κ).2, List.idxOf_cons_self]
       exact piece_at (j := 1) (by simp [setNo, setOf]) pieceKey2_is pieceLabel2_is piece2_drawn⟩
theorem share_is : ∀ j, shareOf (share φ κ j).E j (everyone φ κ) = scaled (pieceOf (two piece1 piece2 j)) := by
  refine both ?_ ?_ <;> rw [shareOf, sum_sets]
  · rw [show (GG φ κ).weight (0 : Fin 2) (everyone φ κ).1 (setOf φ κ 0).1 = 0 from if_neg (c := (0 : Fin 2) ∉ ({0} : Finset (Fin 2))) (t := (rowAt 3).L / #((univ : Finset (Fin 2)) \ {0})) (by decide),
      show (GG φ κ).weight (0 : Fin 2) (everyone φ κ).1 (setOf φ κ 1).1 = 1 from Eq.trans (b := (rowAt 3).L / #((univ : Finset (Fin 2)) \ {1}))
        (if_pos (e := 0) (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))) (by decide), zero_smul, one_smul, zero_add]
    simp only [share, heldAt, (held_is φ κ).1, List.mem_singleton, if_true, pieceOr, drawn_at.1]; rfl
  · rw [show (GG φ κ).weight (1 : Fin 2) (everyone φ κ).1 (setOf φ κ 0).1 = 1 from Eq.trans (b := (rowAt 3).L / #((univ : Finset (Fin 2)) \ {0}))
        (if_pos (e := 0) (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))) (by decide),
      show (GG φ κ).weight (1 : Fin 2) (everyone φ κ).1 (setOf φ κ 1).1 = 0 from if_neg (c := (1 : Fin 2) ∉ ({1} : Finset (Fin 2))) (t := (rowAt 3).L / #((univ : Finset (Fin 2)) \ {1})) (by decide), zero_smul, one_smul, add_zero]
    simp only [share, heldAt, (held_is φ κ).2, List.mem_singleton, if_true, pieceOr, drawn_at.2]; rfl
theorem loads : ∀ j, Loads (std φ κ) (publics φ κ) j (secret j) := by
  have k (j : Fin 2) (h : RimeTwin.checks (two piece1 piece2 j) = true) (S : SignerSet (GG φ κ)) (_ : j ∈ S.1) :
      keyCheck (rowAt 3).nb (rowAt 3).nom (rowAt 3).tilt (rowAt 3).off (shareOf (heldAt (std φ κ) (publics φ κ) j (secret j)).E j S) := by
    rw [all_sign φ κ S]; exact (congrArg _ (share_is j)).trans (checks_spec h)
  refine both ⟨rfl, ?_, ?_, ?_, k 0 piece1_checks⟩ ⟨rfl, ?_, ?_, ?_, k 1 piece2_checks⟩
  · exact fun j hj => by obtain rfl : j = (1 : Fin 2) := List.mem_singleton.1 hj; rfl
  · exact fun C hC => by obtain rfl := List.mem_singleton.1 ((held_is φ κ).1 ▸ hC); rw [drawn_at.1]; rfl
  · exact fun C hC => by obtain rfl := List.mem_singleton.1 ((held_is φ κ).1 ▸ hC); rw [pieceOr, drawn_at.1]; rfl
  · exact fun j hj => by obtain rfl : j = (0 : Fin 2) := List.mem_singleton.1 hj; rfl
  · exact fun C hC => by obtain rfl := List.mem_singleton.1 ((held_is φ κ).2 ▸ hC); rw [drawn_at.2]; rfl
  · exact fun C hC => by obtain rfl := List.mem_singleton.1 ((held_is φ κ).2 ▸ hC); rw [pieceOr, drawn_at.2]; rfl
theorem recovers (j : Fin 2) : run (std φ κ) () (recover (descr φ κ) (seed j) j (record φ κ)) = some (grp φ κ, share φ κ j) := by
  unfold recover
  rw [run_bind, checks, Option.bind_some, run_bind]
  erw [unbox_boxAt _ _ _ _ _ (by rw [flat_length, width_is]; exact (by decide : 32 * 3 ≤ 32 * 4))]
  rw [Option.bind_some, run_bind, run_load, keys_flat]
  erw [if_pos (loads j)]; rfl
end RimeReal
