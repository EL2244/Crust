import Refine.Nunatak.Proof.Keygen.Valid
/-! # On valid calls, the bytes that the crate hashes name the call -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

variable {H : Hashes}
theorem label_length : (label "held").length = 19 ∧ (label "echo").length = 19 ∧ (label "seal").length = 19 := by decide +kernel
theorem pairBytes_injective : Injective fun d : ModPair => packQ (pairVals d) := fun a b e => by
  rw [← valsPair_pairVals a, packQ_injective (by norm_num) e, valsPair_pairVals]
theorem pair_inj {a b : ModPair} (e : packQ (pairVals a) = packQ (pairVals b)) : a = b := pairBytes_injective e
theorem rhoBytes_injective : Injective rhoBytes := fun _ _ e => List.ofFn_injective e
theorem small_inj {n : ℕ} (h : n ≤ 256) {a b : Fin n} (e : Fin.ofNat 256 a.val = Fin.ofNat 256 b.val) : a = b := by
  have := congrArg Fin.val e
  have := a.2
  have := b.2
  simp only [Fin.val_ofNat] at *
  exact Fin.ext (by omega)
theorem levelBytes_inj {p : Fin 3} {k : ℕ} {v w : Vals field} (hv : ∀ i : Fin 128, levelCount p k ≤ i.val → v i = 0)
    (hw : ∀ i : Fin 128, levelCount p k ≤ i.val → w i = 0) (e : levelBytes p k v = levelBytes p k w) : v = w := by
  funext i
  by_cases h : i.val < levelCount p k
  · have a := valsBytes_read (seq v) [] h
    have b := valsBytes_read (seq w) [] h
    exact (seq_lt v i.2).symm.trans ((Option.some.inj (a.symm.trans ((congrArg
      (fun x => fqRead (((x ++ []).drop (33 * i.val)).take 33)) e).trans b))).trans (seq_lt w i.2))
  · rw [hv i (by omega), hw i (by omega)]
/-- The length of what a digest hashes, by its kind. -/
theorem hashBytes_length (x : HashIn field) : (hashBytes x).length = match x with
    | .statement _ _ (.inl _) => 32450 | .statement _ _ (.inr _) => 8162
    | .level _ p i _ => 66 + 33 * levelCount p (i.val - 1) | .held _ => 32403 | .echo .. => 12627 | .pieceHash _ => 8115 := by
  obtain ⟨a, b, c⟩ := label_length
  rcases x with ⟨_, _, _ | _⟩ | _ | _ | _ | _ <;>
    simp only [hashBytes, List.length_append, str64_length, List.length_cons, List.length_nil, Sum.elim_inl, Sum.elim_inr,
      packDealt_length, packPair_length, packT_length, levelBytes_length, rhoBytes_length, a, b, c]
theorem level_small (p : Fin 3) (i : Fin 6) : levelCount p (i.val - 1) ≤ 15 := levelCount_le p (by have := i.2; omega)
theorem named_inj {s s' : Str64} {a b a' b' : Fin 256} {x x' : Bytes} (e : str64 s ++ [a, b] ++ x = str64 s' ++ [a', b'] ++ x') :
    s = s' ∧ a = a' ∧ b = b' ∧ x = x' := by
  obtain ⟨u, v⟩ := List.append_inj e (by simp)
  obtain ⟨w, z⟩ := List.append_inj u (by simp)
  simp only [List.cons.injEq, and_true] at z
  exact ⟨str64_injective w, z.1, z.2, v⟩
/-- **Digests.** Under one key, valid inputs with the same bytes are equal. -/
theorem hashBytes_inj {k k' : Str32} {x y : HashIn field} (hx : Valid (H := H) (.digest k x))
    (hy : Valid (H := H) (.digest k' y)) (e : hashBytes x = hashBytes y) : x = y := by
  have l := (hashBytes_length x).symm.trans ((congrArg List.length e).trans (hashBytes_length y))
  rcases x with ⟨s, p, o | d⟩ | ⟨s, p, i, v⟩ | o | ⟨s, ρ, t, d⟩ | d <;>
    rcases y with ⟨s', p', o' | d'⟩ | ⟨s', p', i', v'⟩ | o' | ⟨s', ρ', t', d'⟩ | d' <;>
    dsimp only at l <;> (try have := level_small p i) <;> (try have := level_small p' i') <;> (try omega)
  · simp only [hashBytes, Sum.elim_inl] at e
    obtain ⟨rfl, a, -, b⟩ := named_inj e
    rw [small_inj (by omega) a, packQ_injective (by norm_num) b]
  · simp only [hashBytes, Sum.elim_inr] at e
    obtain ⟨rfl, a, -, b⟩ := named_inj e
    rw [small_inj (by omega) a, pair_inj b]
  · obtain ⟨rfl, a, b, c⟩ := named_inj e
    obtain rfl := small_inj (by omega) a
    obtain rfl := small_inj (by omega) b
    rw [levelBytes_inj hx.2 hy.2 c]
  · simp only [hashBytes, List.append_cancel_left_eq] at e
    rw [packQ_injective (by norm_num) e]
  · simp only [hashBytes, List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨a, e⟩ := List.append_inj e (by simp)
    obtain ⟨b, e⟩ := List.append_inj e (by simp)
    obtain ⟨c, e⟩ := List.append_inj e (by rw [packT_length, packT_length])
    rw [str64_injective a, rhoBytes_injective b, packQ_injective (by norm_num) c, pair_inj e]
  · simp only [hashBytes, List.append_cancel_left_eq] at e
    rw [pair_inj e]
/-- The input of a salt is no input of a digest. -/
theorem hashBytes_ne_salt (x : HashIn field) (δ : Str64) : hashBytes x ≠ str64 δ := fun e => by
  have l := (hashBytes_length x).symm.trans ((congrArg List.length e).trans (str64_length δ))
  rcases x with ⟨_, _, _ | _⟩ | _ | _ | _ | _ <;> dsimp only at l <;> omega
/-- The keyed hashes of pieces of ρ and of t read other bytes. -/
theorem rho_ne_t (x : Rho) (t : Vec 6 Fq) : rhoBytes x ≠ packQ t := fun e => by
  have := congrArg List.length e
  rw [rhoBytes_length, packT_length] at this
  omega
theorem packT_injective : Injective fun t : Vec 6 Fq => packQ t := packQ_injective (by norm_num)
theorem pair_bytes (x : FqE) (g : Str64) (r : List (ChainItem field)) :
    (ChainItem.pt (G := field) x :: .dg g :: r).flatMap itemBytes = fqBytes x ++ (str64 g ++ r.flatMap itemBytes) := rfl
theorem pairs_inj (n : ℕ) {a b : List (ChainItem field)} (l : a.length ≤ n) (ha : Pairs a) (hb : Pairs b)
    (e : a.flatMap itemBytes = b.flatMap itemBytes) : a = b := by
  induction n generalizing a b with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 l)
    rcases pairs_cases hb with rfl | ⟨x, g, r, rfl, -⟩
    · rfl
    · have := congrArg List.length e
      rw [pair_bytes] at this
      simp at this
  | succ n ih =>
    rcases pairs_cases ha with rfl | ⟨x, g, r, rfl, pr⟩ <;> rcases pairs_cases hb with rfl | ⟨x', g', r', rfl, pr'⟩
    · rfl
    · have := congrArg List.length e
      rw [pair_bytes] at this
      simp at this
    · have := congrArg List.length e
      rw [pair_bytes] at this
      simp at this
    · rw [pair_bytes, pair_bytes] at e
      obtain ⟨u, e⟩ := List.append_inj e (by simp)
      obtain ⟨v, e⟩ := List.append_inj e (by simp)
      rw [fqBytes_injective u, str64_injective v, ih (by simp at l; omega) pr pr' e]
/-- **Chains** of the valid shape with the same bytes are equal. -/
theorem chain_inj {a b : List (ChainItem field)} (ha : Shaped a) (hb : Shaped b)
    (e : a.flatMap itemBytes = b.flatMap itemBytes) : a = b := by
  rcases shape_cases (shape_iff.2 ha) with ⟨g, rfl⟩ | ⟨g, w, k, r, rfl, pr⟩ <;>
    rcases shape_cases (shape_iff.2 hb) with ⟨g', rfl⟩ | ⟨g', w', k', r', rfl, pr'⟩ <;>
    simp only [List.flatMap_cons, List.flatMap_nil, itemBytes] at e <;> obtain ⟨u, e⟩ := List.append_inj e (by simp)
  · rw [str64_injective u]
  · have := congrArg List.length e
    simp at this
  · have := congrArg List.length e
    simp at this
  · obtain ⟨v, e⟩ := List.append_inj e (by simp)
    obtain ⟨z, e⟩ := List.append_inj e (by simp)
    rw [str64_injective u, str32_injective v, str64_injective z, pairs_inj _ le_rfl pr pr' e]
/-- The request whose hash names a run. -/
def requestBytes (ρ : Roles) (b₀ : Party → Hello (kem H)) (b₁ : Party → Cts (kem H)) : Bytes :=
  ascii "nunatak/keygen" ++ [.ofNat 256 (3 * ρ 0 + ρ 1)] ++ (List.finRange 3).flatMap (helloBytes H <| b₀ ·) ++
    (List.finRange 3).flatMap (ctsBytes H <| b₁ ·)
theorem oracle_sha (ρ b₀ b₁) : oracle H (.sha ρ b₀ b₁) = read64 (H.sha (requestBytes ρ b₀ b₁)) := rfl
theorem roles_inj {ρ ρ' : Roles} (e : Fin.ofNat 256 (3 * ρ 0 + ρ 1) = Fin.ofNat 256 (3 * ρ' 0 + ρ' 1)) : ρ = ρ' := by
  have v := congrArg Fin.val e
  have := (ρ 0).2; have := (ρ 1).2; have := (ρ' 0).2; have := (ρ' 1).2
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
  have a : ρ 0 = ρ' 0 := Fin.ext (by omega)
  have b : ρ 1 = ρ' 1 := Fin.ext (by omega)
  have last : ∀ x y z z' : Party, x ≠ y → x ≠ z → y ≠ z → x ≠ z' → y ≠ z' → z = z' := by decide
  refine Equiv.ext fun k => ?_
  fin_cases k
  exacts [a, b, last (ρ 0) (ρ 1) _ _ (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
    (a ▸ ρ'.injective.ne (by decide)) (b ▸ ρ'.injective.ne (by decide))]
theorem three_inj {α : Type} {f g : Party → α} {enc : α → Bytes} (len : ∀ j, (enc (f j)).length = (enc (g j)).length)
    (inj : ∀ j, enc (f j) = enc (g j) → f j = g j) {x y : Bytes}
    (e : (List.finRange 3).flatMap (enc <| f ·) ++ x = (List.finRange 3).flatMap (enc <| g ·) ++ y) : f = g ∧ x = y := by
  change enc (f 0) ++ (enc (f 1) ++ (enc (f 2) ++ [])) ++ x = enc (g 0) ++ (enc (g 1) ++ (enc (g 2) ++ [])) ++ y at e
  simp only [List.append_nil, List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e (len 0)
  obtain ⟨b, e⟩ := List.append_inj e (len 1)
  obtain ⟨c, e⟩ := List.append_inj e (len 2)
  refine ⟨funext fun j => ?_, e⟩
  fin_cases j
  exacts [inj 0 a, inj 1 b, inj 2 c]
/-- **Requests.** Valid requests with the same bytes are equal. -/
theorem request_inj {ρ ρ' : Roles} {b₀ b₀' : Party → Hello (kem H)} {b₁ b₁' : Party → Cts (kem H)}
    (h : Valid (H := H) (.sha ρ b₀ b₁)) (h' : Valid (H := H) (.sha ρ' b₀' b₁'))
    (e : requestBytes ρ b₀ b₁ = requestBytes ρ' b₀' b₁') : ρ = ρ' ∧ b₀ = b₀' ∧ b₁ = b₁' := by
  simp only [requestBytes, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨a, b⟩ := three_inj (f := b₀) (g := b₀') (enc := helloBytes H)
    (fun j => by rw [helloBytes_length, helloBytes_length, (h j).1, (h' j).1])
    (fun j x => by rw [← read_hello _ (h j).1, x, read_hello _ (h' j).1]) e.2
  obtain ⟨c, -⟩ := three_inj (f := b₁) (g := b₁') (enc := ctsBytes H) (x := []) (y := [])
    (fun j => by rw [ctsBytes_length, ctsBytes_length, (h j).2, (h' j).2])
    (fun j x => by rw [← read_cts _ (h j).2, x, read_cts _ (h' j).2]) (congrArg (· ++ []) b)
  exact ⟨roles_inj e.1, a, c⟩
/-- The hash of the crate that answers a call, with its key or name and its input: 0 is SHA3-512, 1 the digest, 2 the MAC
under the label of openings, and 3 the hash of chains. -/
def callBytes : Call field (kem H) → Fin 4 × Bytes × Bytes
  | .sha ρ b₀ b₁ => (0, [], requestBytes ρ b₀ b₁)
  | .digest k x => (1, str32 k, hashBytes x)
  | .salt k δ => (1, str32 k, str64 δ)
  | .macRho k x => (2, str32 k, rhoBytes x)
  | .macT k x => (2, str32 k, packQ x)
  | .chain s h => (3, str64 s, h.flatMap itemBytes)
/-- **On valid calls the bytes name the call.** -/
theorem callBytes_inj {x y : Call field (kem H)} (hx : Valid x) (hy : Valid y) (e : callBytes x = callBytes y) : x = y := by
  cases x <;> cases y <;> simp only [callBytes, Prod.mk.injEq] at e <;> obtain ⟨a, b, c⟩ := e <;> (try exact absurd a (by decide))
  · obtain ⟨rfl, rfl, rfl⟩ := request_inj hx hy c; rfl
  · rw [str32_injective b, hashBytes_inj hx hy c]
  · exact absurd c (hashBytes_ne_salt _ _)
  · exact absurd c.symm (hashBytes_ne_salt _ _)
  · rw [str32_injective b, str64_injective c]
  · rw [str32_injective b, rhoBytes_injective c]
  · exact absurd c (rho_ne_t _ _)
  · exact absurd c.symm (rho_ne_t _ _)
  · rw [str32_injective b, packT_injective c]
  · rw [str64_injective b, chain_inj hx hy c]

end Refine.Nunatak.Keygen
