import Bridge.Attempt
import Leaky.Shows
/-! The loop of Twin.signing, generated keys, and key generation. -/
namespace Bridge
open MlDsa PQ.Spec Sig Classical
open PQ.Dsa (FullC FullA InRange commitHash firstRefused shortOf)

theorem none_after {G : Nat → Prop} {E : Nat → Bytes} {n : Nat} [∀ j, Decidable (∀ m < j, G m)] (h : ¬ G n) (N : Nat) :
    ((List.range' (n + 1) N).map fun j => if ∀ m < j, G m then E j else []) = .replicate N [] :=
  List.eq_replicate_iff.2 ⟨by simp, fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact if_neg fun a => h (a n (by have := (List.mem_range'_1.1 hj).1; omega))⟩

theorem loop {f : Nat → Orc (Option (Option Bytes))} {w : Nat → Orc (List Bytes)} {c : Nat → List Byte} {i : Nat → Option Nat}
    {a : Nat → Option (Option (List Byte))}
    (h : ∀ n x r, Gives keccakOracle (w (n * P.l)) x → Gives keccakOracle (f (n * P.l)) r → x[0]! = nat (c n) ∧ first x < 256 ∧
      ((∃ b, Gives keccakOracle (Fips.sampleInBall x[0]!) b ∧ 256 ≤ b.2) → r ≠ none ∧ i n = some (first x)) ∧
      ∀ t, r = some t → (a n).map (·.map nat) = some t) :
    ∀ N n v r, (∀ m < n, a m = some none ∧ FullC P (c m)) → Gives keccakOracle (View.attempts f w N (n * P.l)) v →
      Gives keccakOracle (Fips.passes f N (n * P.l)) r →
      (∀ x ∈ v, ∀ ct, x[0]! = nat ct → FullC P ct → ∃ b, Gives keccakOracle (Fips.sampleInBall x[0]!) b ∧ 256 ≤ b.2) →
      ((List.range' n N).map fun j => if ∀ m < j, a m = some none ∧ FullC P (c m) then
        nat (c j ++ if FullC P (c j) then Dsa.integerToBytes ((i j).getD 0) 1 ++ (a j).join.getD [] else []) else []) =
      (Twin.entries P (r.getD []) v).rightpad N []
  | 0, _, _, _, _, g, _, _ => by cases g; rfl
  | N + 1, n, v, r, before, g, p, full => by
    obtain ⟨x, gx, t, gt, g⟩ : ∃ x, Gives keccakOracle (w (n * P.l)) x ∧ ∃ t, Gives keccakOracle (f (n * P.l)) t ∧ _ := by
      obtain ⟨x, gx, g⟩ := gives_bind.1 g
      obtain ⟨t, gt, g⟩ := gives_bind.1 g
      exact ⟨x, gx, t, gt, g⟩
    obtain ⟨t', gt', p⟩ := gives_bind.1 p
    cases gt.unique gt'
    obtain ⟨h0, h1, h2, h3⟩ := h n x t gx gt
    have hb : x[0]!.map (.ofNat 8) = c n := by rw [h0]; exact byt_nat _
    obtain ⟨u, rfl⟩ : ∃ u, v = x :: u := by
      split at g
      · obtain ⟨u, -, e⟩ := Gives.bind_iff.1 g; exact ⟨u, e⟩
      · exact ⟨[], g⟩
    rw [List.range'_succ, List.map_cons, if_pos before, Twin.entries, hb]
    by_cases k : FullC P (c n)
    case neg => rw [if_neg k, if_neg k, none_after (G := fun m => a m = some none ∧ FullC P (c m)) fun e => k e.2, List.append_nil, h0]; simp [List.rightpad]
    obtain ⟨h4, h5⟩ := h2 (full x List.mem_cons_self _ h0 k)
    have byte : nat (Dsa.integerToBytes (first x) 1) = [first x] := by
      generalize first x = y at h1
      simp only [nat, Dsa.integerToBytes, List.map_cons, List.map_nil, BitVec.toNat_ofNat, List.cons.injEq, and_true]; omega
    rw [if_pos k, if_pos k, h5, Option.getD_some, nat_append, nat_append, byte, h0]
    match t, h4, h3, g, p with
    | some none, _, h3, g, p =>
      obtain ⟨u', gu, e⟩ := Gives.bind_iff.1 g
      cases e
      have an : a n = some none := by
        obtain ⟨s, e, z⟩ := Option.map_eq_some_iff.1 (h3 _ rfl)
        rw [e, Option.map_eq_none_iff.1 z]
      have step : n * P.l + P.l = (n + 1) * P.l := (Nat.succ_mul ..).symm
      erw [step] at gu p
      rw [loop h N (n + 1) u r (fun m hm => (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (before m) (· ▸ ⟨an, k⟩)) gu p
        fun y hy => full y (List.mem_cons_of_mem _ hy), an]
      have last : (if u = [] then r.getD [] else []) = [] := by
        split
        · next e =>
          cases N with
          | zero => cases p; rfl
          | succ N =>
            obtain ⟨_, -, gu⟩ := gives_bind.1 gu
            obtain ⟨_, -, gu⟩ := gives_bind.1 gu
            subst e
            split at gu
            · obtain ⟨_, -, e⟩ := Gives.bind_iff.1 gu; cases e
            · cases gu
        · rfl
      rw [last]
      simp [List.rightpad, nat]
    | some (some σ), _, h3, g, p =>
      cases g; cases p
      obtain ⟨s, e, z⟩ := Option.map_eq_some_iff.1 (h3 _ rfl)
      obtain ⟨s, rfl, rfl⟩ := Option.map_eq_some_iff.1 z
      rw [none_after (G := fun m => a m = some none ∧ FullC P (c m)) (fun b => nomatch e.symm.trans b.1), e]
      simp [List.rightpad, Twin.entries]

theorem triples_eq : ∀ z : List Byte, PQ.Math.Dsa.triples z = triples z
  | _ :: _ :: _ :: z => by rw [triples, PQ.Math.Dsa.triples, triples_eq z]
  | [] | [_] | [_, _] => rfl
theorem halves_range (η : Nat) (z : List Byte) (x : Int) (h : x ∈ halves η z) : x.natAbs ≤ η := by
  obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h <;> replace h := Option.mem_toList.1 h <;> unfold Dsa.coeffFromHalfByte at h <;>
    (repeat' split at h) <;> cases h <;> omega
set_option maxRecDepth 20000 in
theorem fullA {ρ : List Byte} {A} (g : Gives keccakOracle (Fips.expandA (nat ρ)) A) : FullA P ρ ↔ ¬ ∃ a ∈ A, a.length < 256 := by
  let v (n : Nat) := (Fips.coeffs (nat (take (shake128 (byt (nat ρ ++ [n % P.l, n / P.l]))) 1008))).take 256
  have e : A = (List.range (P.k * P.l)).map v := (gives_mapM (fun n y => by
    simp only [Fips.rejNTTPoly_eq, gives_bind, hash128, gives_pure, exists_eq_left]; rfl) _ _).1 (Fips.expandA_eq _ ▸ g)
  have one (n : Nat) : (v n).length = min 256 (PQ.Math.Dsa.triples (take (shake128 (ρ ++ Dsa.integerToBytes (n % P.l) 1 ++
      Dsa.integerToBytes (n / P.l) 1)) 1008)).length := by
    simp only [v, byt_append, byt_nat, List.length_take, triples_eq, ← coeffs_eq, List.length_map]
    simp only [byt, Dsa.integerToBytes, byte_mod, List.append_assoc]; rfl
  have l0 : 0 < P.l := by decide
  subst e
  refine ⟨fun h ⟨a, ha, s⟩ => ?_, fun h r hr s hs => Nat.le_of_not_lt fun b => h ⟨v (P.l * r + s), List.mem_map_of_mem (List.mem_range.2 ?_), ?_⟩⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    have := h (n / P.l) (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ List.mem_range.1 hn)) (n % P.l) (Nat.mod_lt _ l0)
    rw [one] at s; omega
  · have := Nat.mul_le_mul_left P.l (Nat.succ_le_of_lt hr); rw [Nat.mul_succ, Nat.mul_comm _ P.k] at this; omega
  · rw [one, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div l0, Nat.div_eq_of_lt hs, Nat.add_zero]; omega

attribute [local irreducible] Fips.nttInv Dsa.ntt Dsa.nttInv Fips.poly Dsa.poly Sig.sumTo dot MlDsa.hash Dsa.H
  Fips.expandA Fips.expandMask Fips.sampleInBall Dsa.expandA Dsa.expandS Dsa.expandMask Dsa.sampleInBall
  Dsa.bitPack matrix product Fips.pass View.attempt Fips.passes View.attempts commitHash firstRefused Dsa.attempt Twin.entries take

set_option maxRecDepth 20000 in
theorem attempts {sk μ rnd v r} (ok : InRange P sk) (g : Gives keccakOracle (View.signMu (nat sk) (nat μ) (nat rnd)) v)
    (f : Gives keccakOracle (Fips.signMu (nat sk) (nat μ) (nat rnd)) r)
    (full : ∀ x ∈ v, ∀ ct, x[0]! = nat ct → FullC P ct → ∃ b, Gives keccakOracle (Fips.sampleInBall x[0]!) b ∧ 256 ≤ b.2) :
    (PQ.Dsa.attempts P sk μ rnd).map nat = (Twin.entries P (r.getD []) v).rightpad 1024 [] := by
  have part (c a b o n : Nat) (b' : Int) (hc : c = Dsa.bitlen (a + b)) (hb : b' = b) :
      ((List.range n).map fun i => Fips.ntt (Fips.poly (Encode.bitUnpack c b' (nat ((sk.drop (o + 32 * c * i)).take (32 * c)))))) =
      (List.range n).map fun i => (Dsa.ntt (Dsa.bitUnpack (part sk (o + 32 * c * i) (32 * c)) a b)).toArray :=
    tab_congr fun i _ => ntt_eq (near_poly fun j hj => by rw [bitUnpack_eq hc hb _ hj]; rfl)
  simp only [Fips.signMu, Fips.secrets_eq, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, View.signMu, gives_bind, take_nat, drop_nat] at f g
  obtain ⟨A, gA, g⟩ := g
  obtain ⟨A', gA', f⟩ := f
  cases gA.unique gA'
  have fa := fullA gA
  rw [PQ.Dsa.attempts, List.map_map]
  split at g
  · next short =>
    cases g
    rw [Twin.entries]
    refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
    dsimp only [Function.comp]
    cases Dsa.expandA P (PQ.Math.Dsa.part sk 0 32) with
    | none => rfl
    | some B => rw [Option.map_some, Option.getD_some, if_neg fun h => fa.1 h.2.1 short]; rfl
  rename_i long
  rw [if_neg long] at f
  simp only [gives_bind, hash256, exists_eq_left, byt_append, byt_nat] at f g
  rw [part 13 4095 4096 _ _ 4096 rfl rfl, part _ P.η P.η _ _ _ (by rfl) (by rfl), part _ P.η P.η _ _ _ (by rfl) (by rfl)] at f g
  erw [expandA_eq gA long, skDecode_eq P sk rfl]
  rw [← loop (fun n x r gx gr => let h := view gx gr; ⟨h.1, h.2.1, h.2.2, fun t e => pass (e ▸ gr)⟩) 1024 0 v r (fun _ h => nomatch h) g f full,
    List.range_eq_range']
  refine List.map_congr_left fun n _ => ?_
  have fb : FullA P (PQ.Math.Dsa.part sk 0 32) := fa.2 long
  simp only [Function.comp, Option.map_some, Option.getD_some, ok, fb, true_and]
  exact (apply_ite nat ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)

attribute [local irreducible] Encode.bitPack Encode.simpleBitPack Fips.halves PQ.Dsa.attempts in
theorem keys {ξ pk sk} (g : Gives keccakOracle (Fips.keyGen (nat ξ)) (some (pk, nat sk))) :
    InRange P sk ∧ (PQ.Dsa.opening P sk).map nat = [pk.take 32, .replicate (P.l + P.k) 1] := by
  simp only [Fips.keyGen_eq, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, hash256, exists_eq_left] at g
  obtain ⟨A, -, s, gs, g⟩ := g
  split at g
  · cases g
  simp only [gives_bind, hash256, exists_eq_left, gives_pure, Option.some.injEq, Prod.mk.injEq] at g
  obtain ⟨e1, e2⟩ := g
  have len (x : List Byte) (n : Nat) : (nat (Dsa.H x n)).length = n := by
    have := (hash256 (nat x) n _).2 rfl
    rw [byt_nat] at this
    exact (this.unique (Lang.hash_gives ..)) ▸ Lang.length_stream ..
  have lx := len (byt (nat ξ ++ [P.k, P.l])) 128
  have lt := len (byt pk) 64
  rw [← e1] at e2
  generalize nat (Dsa.H (byt pk) 64) = tr at e2 lt
  let v (n : Nat) := (Fips.halves (nat (Dsa.H (byt (((nat (Dsa.H (byt (nat ξ ++ [P.k, P.l])) 128)).drop 32).take 64 ++ [n, 0])) 512))).take 256
  have e : s = (List.range (P.l + P.k)).map v := (gives_mapM (fun n y => by
    simp only [gives_bind, hash256, gives_pure, exists_eq_left]; rfl) _ _).1 (Fips.expandS_eq _ ▸ gs)
  change pk = Codec.pkEncode ((nat (Dsa.H (byt (nat ξ ++ [P.k, P.l])) 128)).take 32) _ at e1
  change nat sk = (nat (Dsa.H (byt (nat ξ ++ [P.k, P.l])) 128)).take 32 ++ (nat (Dsa.H (byt (nat ξ ++ [P.k, P.l])) 128)).drop 96 ++ tr ++
    s.flatMap (fun a => Encode.bitPack (Dsa.bitlen (P.η + P.η)) P.η (a[·]!)) ++ _ at e2
  have small (n j : Nat) : ((v n)[j]!).natAbs ≤ P.η := by
    rw [List.getElem!_eq_getElem?_getD]
    cases h : (v n)[j]? with
    | none => exact Nat.zero_le _
    | some x => exact halves_range _ _ x (half_eq _ ▸ List.mem_of_mem_take (List.mem_of_getElem? h))
  clear_value v
  have bx := nat_lt (Dsa.H (byt (nat ξ ++ [P.k, P.l])) 128)
  generalize nat (Dsa.H (byt (nat ξ ++ [P.k, P.l])) 128) = x at e1 e2 lx bx
  have l1 : (x.take 32).length = 32 := by rw [List.length_take]; omega
  have ok : InRange P sk := fun n hn j hj => by
    have b := Encode.block_of_flatMap (List.range (P.l + P.k)) (fun n => Encode.bitPack (Dsa.bitlen (P.η + P.η)) P.η ((v n)[·]!))
      (32 * Dsa.bitlen (P.η + P.η)) (fun _ => by unfold Encode.bitPack; exact Encode.length_simpleBitPack ..)
    rw [shortOf, ← bitUnpack_eq rfl rfl _ hj, PQ.Math.Dsa.part, ← take_nat, ← drop_nat, e2, ← List.drop_drop, List.append_assoc (_ ++ tr),
      List.drop_left' (by simp only [List.length_append, List.length_drop]; omega), e, List.flatMap_map, Nat.mul_comm]
    erw [b _ n (by simpa using hn), List.getElem_range]
    unfold Encode.bitUnpack Encode.bitPack
    rw [Encode.simpleBitUnpack_pack _ _ _ hj]
    dsimp only
    have := small n j
    have : 2 * P.η < 2 ^ Dsa.bitlen (P.η + P.η) := by decide
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨ok, ?_⟩
  rw [PQ.Dsa.opening, List.map_cons, List.map_cons, List.map_nil, tab_congr fun n hn => if_pos (ok n hn), PQ.Math.Dsa.part, List.drop_zero, ← take_nat,
    e2, e1, Codec.pkEncode_eq l1 fun b m => bx b (List.mem_of_mem_take m), List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' l1, List.take_left' l1]
  rfl

theorem complete {l} (h : P = Dsa.mldsa87 ∨ Twin.Complete P l) : ∀ x ∈ View.parts (View.reveals l), ∀ ct, x[0]! = nat ct → FullC P ct →
    ∃ b, Gives keccakOracle (Fips.sampleInBall x[0]!) b ∧ 256 ≤ b.2 := fun x hx ct e f =>
  h.elim (fun h => e ▸ complete87 h f) fun h => h x hx (by rw [e]; show FullC P (byt (nat ct)); rwa [byt_nat])

theorem pattern_eq (z : List Byte) :
    nat (PQ.Dsa.verdicts P.η z) = (Signer.Spec.pattern (nat z)).flatMap fun b => [b % 2, b / 2] := by
  simp only [PQ.Dsa.verdicts, Signer.Spec.pattern, nat, List.map_flatMap, List.flatMap_map, List.map_map]
  congr; funext b
  simp only [Dsa.coeffFromHalfByte, List.map_cons, List.map_nil, Function.comp, P, Dsa.mldsa44, Dsa.mldsa65, Dsa.mldsa87]
  generalize b.toNat % 16 = x, b.toNat / 16 = y
  by_cases x < 9 <;> by_cases x < 15 <;> by_cases y < 9 <;> by_cases y < 15 <;> simp [*]
theorem verdicts_take (s : Nat → Byte) : (PQ.Dsa.verdicts P.η (take s 544)).take 1024 = PQ.Dsa.verdicts P.η (take s 512) := by
  rw [← bytesAt_zero, ← bytesAt_zero, bytesAt_add s 0 512 32, PQ.Dsa.verdicts, List.flatMap_append]
  have two (f : Byte → List Byte) (h : ∀ b, (f b).length = 2) (z : List Byte) : (z.flatMap f).length = 2 * z.length := by
    induction z with
    | nil => rfl
    | cons b z ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; omega
  exact List.take_left' ((two _ (fun _ => rfl) _).trans (by rw [bytesAt, List.length_map, List.length_range']))
theorem reveals_map (l : List Bytes) (u : Signer.Events) :
    View.reveals ((l.map Ev.reveal ++ u).map outside) = l ++ View.reveals (u.map outside) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

attribute [local irreducible] PQ.Dsa.verdicts Signer.Spec.pattern Signer.Spec.pkOf Signer.Spec.skOf Signer.reply in
theorem generated (ξ l) (h : Gives keccakOracle (Signer.Leaky.exec .keygen [[], [], [], nat ξ]) l) :
    ((PQ.Dsa.keygen P).seen [ξ]).map (nat <| ·.take 1024) = Twin.generating P (l.map outside) := by
  obtain ⟨u, g, e⟩ := Gives.bind_iff.1 h
  obtain rfl : l = _ := e
  simp only [Signer.Spec.keygen, gives_bind, hash256, exists_eq_left, gives_mapM fun _ => hash256 _ _] at g
  obtain ⟨A, -, g⟩ := g
  have e : byt (nat ξ ++ [P.k, P.l]) = ξ ++ Dsa.integerToBytes P.k 1 ++ Dsa.integerToBytes P.l 1 := by
    rw [byt_append, byt_nat, List.append_assoc]; rfl
  obtain ⟨t, rfl⟩ : ∃ t, u = (nat ((PQ.Dsa.seeds P ξ).take 32) :: (List.range (P.l + P.k)).map fun n => Signer.Spec.pattern
      (nat (Dsa.H (((PQ.Dsa.seeds P ξ).drop 32).take 64 ++ Dsa.integerToBytes n 2) 512))).map Ev.reveal ++ t := by
    have s : ((List.range (P.l + P.k)).map fun n => nat (Dsa.H (byt (((nat (PQ.Dsa.seeds P ξ)).drop 32).take 64 ++ [n, 0])) 512)) =
        (List.range (P.l + P.k)).map fun n => nat (Dsa.H (((PQ.Dsa.seeds P ξ).drop 32).take 64 ++ Dsa.integerToBytes n 2) 512) :=
      tab_congr fun n hn => by
        have : P.l + P.k ≤ 256 := by decide
        rw [← byt_two, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), drop_nat, take_nat]
    erw [e, s, take_nat] at g
    rw [List.map_cons, List.map_map]
    split at g
    · exact ⟨_, by rw [List.map_map] at g; exact g⟩
    · obtain ⟨_, -, g⟩ := gives_bind.1 g
      exact ⟨_, by rw [List.map_map] at g; exact g⟩
  dsimp only
  rw [Twin.generating, ← List.cons_append, ← List.map_cons (f := Ev.reveal), reveals_map]
  show ((PQ.Dsa.generating P ξ).map _) = nat _ :: ((_ ++ _ : List Bytes).take _).map _
  rw [List.take_left' (by simp), PQ.Dsa.generating, List.map_cons, List.take_take, List.map_map, List.map_map]
  refine congrArg _ (tab_congr fun n _ => ?_)
  simp only [Function.comp]
  rw [verdicts_take, pattern_eq]
  unfold Dsa.H
  rfl

attribute [local irreducible] PQ.Dsa.attempts PQ.Dsa.opening View.signMu Fips.signMu View.reveals View.answer in
theorem revealsTwin : Twin.Reveals P where
  keyGen := generated
  signMu ξ pk sk μ rnd quick l k hμ g c := by
    obtain ⟨r, a, b, e⟩ := View.read _ g
    rw [if_pos rfl, if_pos (by simpa using hμ)] at a
    rw [View.sign, if_neg (by simp [View.refused, hμ]), if_pos rfl] at b
    show (PQ.Dsa.opening P sk ++ PQ.Dsa.attempts P sk μ rnd).map nat = _
    rw [List.map_append, (keys k).2, attempts (keys k).1 b a (complete c), Twin.signing, e]
    rfl
  sign ξ pk sk M x ctx y rnd quick l k hc g c := by
    obtain ⟨r, a, b, e⟩ := View.read _ g
    have ne : nat (Dsa.formatted ctx M) ≠ [] := by simp [nat, Dsa.formatted, Dsa.integerToBytes]
    rw [if_neg (by decide), Fips.sign] at a
    rw [View.sign, if_neg (by simp [View.refused, ne]), if_neg (by decide)] at b
    simp only [ne, if_false, gives_bind, hash256, exists_eq_left, take_nat, drop_nat, byt_append, byt_nat] at a b
    show nat x :: nat y :: nat x :: nat y :: (PQ.Dsa.opening P sk ++ PQ.Dsa.attemptsOn P sk ctx M rnd).map nat = _
    rw [PQ.Dsa.attemptsOn, if_pos hc, List.map_append, (keys k).2]
    erw [attempts (keys k).1 b a (complete c), Twin.signing, e]
    rfl

end Bridge
