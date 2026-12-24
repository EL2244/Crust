import Rime.Correctness.Proof.Claims
import Rime.Correctness.Witness.Small
import Rime.Witness.Live.KeyZero
/-! # A run that signs under a matrix, a key and nonces that are not 0 -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Common.Hop Shared.Games Rime.Model Rime.Masked
open Rime.Witness.Honest (must Kind ceremony Made Agreed drawn)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf sampleInBall w1Encode PieceDist.draw first second
variable {ρ : Row} {W : World ρ.n} {α β : Type} {τ : (z : Ora (Model.signer ρ W)) → z.Ans}

/-! ## The pieces of a key generation that ends -/
theorem some_bind {p : Y (Model.signer ρ W) α} {f : α → Y (Model.signer ρ W) β} {b} (h : May τ (p >>= f).run (some b)) :
    ∃ a, May τ p.run (some a) ∧ May τ (f a).run (some b) := by
  obtain ⟨_ | a, u, v⟩ := (may_bind (p := p.run)).1 h
  · cases may_pure.1 v
  · exact ⟨a, u, v⟩
theorem some_mapM {ι : Type} {f : ι → Y (Model.signer ρ W) α} {Q : α → Prop} (h : ∀ i a, May τ (f i).run (some a) → Q a) :
    ∀ {l : List ι} {r}, May τ (l.mapM f).run (some r) → r.length = l.length ∧ ∀ a ∈ r, Q a
  | [], _, e => by cases may_pure.1 e; simp
  | i :: l, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨a, u, e⟩ := some_bind e
    obtain ⟨r, v, e⟩ := some_bind e
    cases may_pure.1 e
    exact ⟨congrArg (· + 1) (some_mapM h v).1, List.forall_mem_cons.2 ⟨h i a u, (some_mapM h v).2⟩⟩
theorem tries_drawn {key sid C} : ∀ {l a}, May τ (pieceTries (T := Model.signer ρ W) key sid C l).run (some a) →
    ∃ lab, ρ.dist.draw (W.prf.use key (.piece lab)) = some a.2
  | [], _, e => nomatch may_pure.1 e
  | _ :: l, _, e => by
    rw [pieceTries] at e
    obtain ⟨lab, -, e⟩ := some_bind e
    obtain ⟨E, u, e⟩ := some_bind e
    split at e
    · cases may_pure.1 e; exact ⟨lab, (may_pure.1 u).symm⟩
    · exact tries_drawn e
theorem piece_drawn {seed sid C a} (e : May τ (piece (T := Model.signer ρ W) seed sid C).run (some a)) :
    ∃ key lab, ρ.dist.draw (W.prf.use key (.piece lab)) = some a.2 := by
  rw [piece] at e
  obtain ⟨key, -, e⟩ := some_bind e
  exact ⟨key, tries_drawn e⟩
theorem pieces_drawn {x p seed} {m : Made ρ W} (h : May τ (ceremony x p seed).run (.ok m)) (C) :
    ∃ key lab, ρ.dist.draw (W.prf.use key (.piece lab)) = some (m.E C) := by
  iterate 5 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨E, u, h⟩ := ok_bind h
  iterate 8 obtain ⟨_, -, h⟩ := ok_bind h
  cases may_pure.1 h
  obtain ⟨_, -, u⟩ := some_bind (ok_must u)
  obtain ⟨l, ul, v⟩ := some_bind u
  obtain ⟨_, -, v⟩ := some_bind v
  cases may_pure.1 v
  have all := fun h => some_mapM (Q := fun a : Fin 64 × Pair => ∃ key lab, ρ.dist.draw (W.prf.use key (.piece lab)) = some a.2) h ul
  obtain ⟨len, all⟩ := all fun C a e => by
    iterate 2 obtain ⟨_, -, e⟩ := some_bind e
    exact piece_drawn e
  have lt : (pieceSets _).idxOf C < l.length := len ▸ List.idxOf_lt_length_iff.2 (Live.mem_parts C)
  simpa only [List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some] using all _ (List.getElem_mem lt)

/-! ## The world and the table -/
/-- An identity scheme whose signature lists the key, the context and the message. -/
abbrev listing : Scheme := ⟨Key, Key, Key × Bytes × Bytes, fun k => (k, k), fun k c m _ => some (k, c, m), fun k c m s => decide (s = (k, c, m))⟩
/-- A KEM whose ciphertext is its key. -/
abbrev plain : Kem := ⟨Unit, Unit, Key, fun _ => ((), ()), fun _ => true, fun _ m => (m, m), fun _ c => c⟩
/-- F gives the strings X for pieces, Y n for nonces under a label that begins with n, coins 0, masks from bytes 1, and
elsewhere bytes of its key and counter. -/
def keyed (X : Strings) (Y : ℕ → Strings) : Prf := fun K p c d => if p = 7 then X (.ofNat _ c) else if p = 2 then Y (d 0) (.ofNat _ c) else
  if p = 5 then 0 else if p = 3 then fun _ => 1 else fun b => K (.ofNat _ b) + .ofNat _ c
abbrev world (h : Fin ρ.n) (X : Strings) (Y : ℕ → Strings) : World ρ.n := ⟨∅, h, listing, plain, keyed X Y, 0, 0, 0, 0, 0⟩
/-- A hash that carries the seed of a key, a mark for the rest t of the key and a mark for the empty message into μ and c~.
The high bits w alone get a challenge that passes the filter. -/
def choosy (t : Bytes) (w : Vec 6 (ZMod 16)) (y : Bytes) : Out :=
  if y.length = 48 then (if y.getD 47 0 = 0 then Live.fine else fun _ => 255)
  else if y.length = 832 then fun i => if i.val = 47 then (if y.drop 64 = w1Encode w then 0 else 1) else y.getD i 0
  else if y.length = 1952 then fun i => if i.val < 32 then y.getD i 0 else if i.val = 32 ∧ y.drop 32 = t then 1 else 0
  else fun i => if i.val = 33 then (if y.drop 64 = [0, 0] then 1 else 0) else y.getD i 0
abbrev piece₀ : Pair := spikes 768 0 1 1
abbrev nonce (ρ : Row) (i : ℕ) : Pair := spikes (1024 + i) i (first ρ.V) (second ρ.V)
abbrev mat (ρ : Row) : Mat := matrix (first ρ.V)
def opened (S : SignerSet (Model.setting ρ W)) : Vec 6 Fq := openSum ρ.t (∑ i ∈ S.1, (cellOf (Common.image (mat ρ) (nonce ρ i))).wrap)
def high₀ (S : SignerSet (Model.setting ρ W)) : Vec 6 (ZMod 16) := (cells (mat ρ) ρ.hidden (opened S)).w1 0
def rest (ρ : Row) : Bytes := bitPack 10 fun _ : Fin (6 * 256) => ρ.n.choose (ρ.t - 1)
def table (S : SignerSet (Model.setting ρ W)) : (z : Ora (Model.signer ρ W)) → z.Ans
  | .a _ => mat ρ | .f y => choosy (rest ρ) (high₀ S) y | .h (.identity s) => s | .s (.token _ i _ _) => fun _ => .ofNat _ i
  | .s (.nonce d _) => d | .s (.commit ..) => (0, fun _ _ => 1) | z => z.law.support_nonempty.some
theorem getD_take {n : ℕ} (o : Out) (i : Fin 256) (l : i.val < n) : (take n o).getD i 0 = o i := by
  unfold take
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos l, List.getElem?_ofFn, dif_pos i.2]; rfl
variable {t : Bytes} {w w' : Vec 6 (ZMod 16)} {mu : Bytes}
theorem choosy_point (l : mu.length = 64) (i : Fin 256) : choosy t w (mu ++ w1Encode w') i =
    if i.val = 47 then (if w' = w then 0 else 1) else (mu ++ w1Encode w').getD i 0 := by
  have e : (mu ++ w1Encode w').length = 832 := by rw [List.length_append, l, length_w1Encode]
  simp only [choosy, e, List.drop_left' l, w1Encode_injective.eq_iff]; rfl
theorem choosy_pick (l : mu.length = 64) : admissible (pickOf (choosy t w) mu w').c ↔ w' = w := by
  have n : ∀ k, sampleInBall (fun _ => 255) k = 0 := by decide +kernel
  have b := (getD_take (n := 48) _ 47 (by decide)).trans (choosy_point (t := t) (w := w) (w' := w') l 47)
  show admissible (sampleInBall (choosy t w (take 48 (choosy t w (mu ++ w1Encode w'))))) ↔ _
  rw [choosy, if_pos (length_take48 _), show (take 48 _).getD 47 0 = _ from b, if_pos (show (47 : Fin 256).val = 47 from rfl)]
  by_cases e : w' = w
  · rw [if_pos e, if_pos rfl]; exact iff_of_true Live.fine_admissible e
  · rw [if_neg e, if_neg (by decide)]
    refine iff_of_false ?_ e
    unfold admissible
    simp [n]
theorem mu_byte (k : PK) (m : Bytes) (i : Fin 256) (l : i.val ≤ 33) : (i.val = 33 ∨ m = [0, 0]) → (muAt (choosy t w) k m).getD i 0 =
    if i.val < 32 then k.encode.getD i 0 else if i.val = 32 ∧ k.encode.drop 32 = t ∨ i.val = 33 ∧ m = [0, 0] then 1 else 0 := by
  have tr (j : Fin 256) (l : j.val < 64) : (take 64 (choosy t w k.encode) ++ m).getD j 0 =
      if j.val < 32 then k.encode.getD j 0 else if j.val = 32 ∧ k.encode.drop 32 = t then 1 else 0 := by
    rw [List.getD_append _ _ _ _ (by rw [length_take64]; exact l), getD_take _ j l]
    simp only [choosy, k.length_encode]; rfl
  have len : (take 64 (choosy t w k.encode) ++ m).length = 64 + m.length := by rw [List.length_append, length_take64]
  intro h
  have u := tr i (by omega)
  rw [muAt, getD_take _ i (by omega)]
  have d := List.drop_left' (l₂ := m) (length_take64 (choosy t w k.encode))
  generalize take 64 (choosy t w k.encode) ++ m = y at u len d
  rcases h with h | rfl
  · have m₂ : m = [0, 0] → m.length = 2 := fun e => e ▸ rfl
    simp only [choosy, len, d, h] at u ⊢
    split_ifs <;> simp_all <;> omega
  · simp only [choosy, len, d]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    split
    · next e => simp [e]
    · next e => rw [u]; simp [e]
/-- Equal values of c~ come from one key and the empty message. -/
theorem choosy_binds {k k' : PK} {m : Bytes} (ht : k.encode.drop 32 = t) (e : take 48 (choosy t w (muAt (choosy t w) k [0, 0] ++ w1Encode w)) =
    take 48 (choosy t w (muAt (choosy t w) k' m ++ w1Encode w'))) : (k'.encode, m) = (k.encode, [0, 0]) := by
  have byte (i : Fin 256) (l : i.val ≤ 33) : (muAt (choosy t w) k [0, 0]).getD i 0 = (muAt (choosy t w) k' m).getD i 0 := by
    have := congrArg (·.getD i 0) e
    simp only [getD_take _ i (show i.val < 48 by omega), choosy_point (length_take64 _), if_neg (show ¬ i.val = 47 by omega), muAt] at this
    rwa [List.getD_append _ _ _ _ (by rw [length_take64]; omega), List.getD_append _ _ _ _ (by rw [length_take64]; omega)] at this
  have a := byte 33 le_rfl
  rw [mu_byte k _ 33 le_rfl (.inl rfl), mu_byte k' _ 33 le_rfl (.inl rfl)] at a
  obtain rfl : m = [0, 0] := by by_contra u; simp [u] at a
  have b := byte 32 (by decide)
  rw [mu_byte k _ 32 (by decide) (.inr rfl), mu_byte k' _ 32 (by decide) (.inr rfl)] at b
  have b : k'.encode.drop 32 = k.encode.drop 32 := by
    rw [← ht] at b
    generalize k.encode = y at b ⊢
    generalize k'.encode = y' at b ⊢
    by_contra u; simp [u] at b
  have c (i : ℕ) (l : i < 32) : k'.encode.getD i 0 = k.encode.getD i 0 := by
    have c := byte ⟨i, by omega⟩ (by show i ≤ 33; omega)
    rw [mu_byte k _ _ (by show i ≤ 33; omega) (.inr rfl), mu_byte k' _ _ (by show i ≤ 33; omega) (.inr rfl), if_pos l, if_pos l] at c
    exact c.symm
  have l := k.length_encode
  have l' := k'.length_encode
  generalize k.encode = y at b c l ⊢
  generalize k'.encode = y' at b c l' ⊢
  refine Prod.ext (List.ext_getElem (l'.trans l.symm) fun i h₁ h₂ => ?_) rfl
  by_cases u : i < 32
  · simpa only [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using c i u
  · have := congrArg (·[i - 32]?) b
    simp only [List.getElem?_drop, show 32 + (i - 32) = i by omega] at this
    simpa only [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.some.injEq] using this
theorem steer_choosy (A key n w) (l : mu.length = 64) : steerAt (choosy t ((cells A n w).w1 0)) A key n mu w =
    some (pickOf (choosy t ((cells A n w).w1 0)) mu ((cells A n w).w1 0)) := by
  cases e : steerAt (choosy t ((cells A n w).w1 0)) A key n mu w with
  | some y =>
    obtain ⟨j, rfl, a, -⟩ := pick_facts e
    rw [(choosy_pick l).1 a]
  | none =>
    rw [steerAt, Option.map_eq_none_iff] at e
    unfold choose at e
    rw [List.finRange_succ, List.filter_cons_of_pos (by exact (choosy_pick l).2 rfl)] at e
    obtain ⟨j, u⟩ := Live.least_some _ _ _
    exact nomatch e.symm.trans u

section
variable (hρ : ρ ∈ allowed) {h : Fin ρ.n} {X : Strings} {Y : ℕ → Strings} (hX : ρ.dist.draw X = some piece₀)
  (hY : ∀ n < 64, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (Y n) = some (nonce ρ n)) {S : SignerSet (Model.setting ρ (world h X Y))}
theorem use_piece (K lab) : (keyed X Y).use K (.piece lab) = X := by funext i; simp [Prf.use, keyed]
theorem use_nonce (K lab) : (keyed X Y).use K (.nonce lab) = Y (lab 0) := by funext i; simp [Prf.use, keyed]
theorem card_pieces : Fintype.card (PieceSet (Model.setting ρ (world h X Y))) = ρ.n.choose (ρ.t - 1) := by
  show Fintype.card {D : Finset (Fin ρ.n) // #D = ρ.t - 1} = _; simp
theorem smul_spikes (j j') (a : ℕ) (b c : ℤ) : a • spikes j j' b c = spikes j j' (a * b) (a * c) :=
  Prod.ext (funext fun i => by simp [spikes]) (funext fun i => by simp [spikes])
theorem share_spikes {E : PieceSet (Model.setting ρ (world h X Y)) → Pair} {i} (e : ∀ C, i ∉ C.1 → E C = piece₀) :
    ∃ a ≤ most ρ, shareOf E i S = spikes 768 0 a (4 * a) := by
  have s : scaled piece₀ = spikes 768 0 1 4 := Prod.ext rfl (funext fun i => by simp [scaled, spikes])
  refine ⟨∑ C : PieceSet (Model.setting ρ (world h X Y)), (Model.setting ρ (world h X Y)).weight i S.1 C.1,
    (sum_le_card_nsmul _ _ ρ.L fun C _ => ?_).trans (by rw [card_univ, card_pieces]; rfl), ?_⟩
  · show (if i ∉ C.1 then ρ.L / _ else 0) ≤ _
    split
    exacts [Nat.div_le_self _ _, Nat.zero_le _]
  · rw [shareOf, sum_congr rfl fun C _ => show _ = (Model.setting ρ (world h X Y)).weight i S.1 C.1 • spikes 768 0 1 4 from ?_, ← sum_smul,
      smul_spikes, mul_one, mul_comm]
    by_cases m : i ∈ C.1
    · simp [m]
    · rw [e C m, s]
include hρ hX
/-- Key generation ends, and Offer gives an input on the table. -/
theorem starts (w : Kind (world h X Y)) : ∃ x : Input ρ (world h X Y), Started x ∧ x.τ = table S ∧ x.S = S ∧ x.ctx = [] ∧ x.msg = [] ∧
    x.E = fun _ => piece₀ := by
  let seed (i : Fin ρ.n) : Key := fun _ => .ofNat _ i
  have inj : Injective seed := fun i j e => by
    have := congrArg Fin.val (congrFun e 0); have := allowed_sizes ρ hρ; have := i.2; have := j.2
    exact Fin.ext (by simp only [seed, Fin.val_ofNat] at *; omega)
  obtain ⟨o, run⟩ := (fixed (table S) (ceremony ⟨false, true⟩ ⟨[], seed⟩ seed).run).support_nonempty
  rcases Witness.Honest.claims.1 ρ hρ _ w (table S) true ⟨[], seed⟩ seed (fun _ => rfl) o run with ⟨-, u⟩ | ⟨m₀, -, rfl, -⟩
  · refine (u ⟨fun _ _ => piece₀, fun _ _ => (congrArg _ (use_piece ..)).trans hX, fun E i S _ e => ?_⟩).elim
    obtain ⟨a, l, s⟩ := share_spikes (S := S) fun C m => let ⟨_, _, e⟩ := e C m; e
    rw [s]; exact checks_pass ρ hρ a l
  obtain ⟨m, g, made, run, b, c⟩ := keygen_made hρ w.opens run
  have offer (i) : ∃ hd s, Store.offered s hd ∧ May (hand (table S) (m.got i).2) (session g (m.got i).2.toShare .offer default) (some hd, s, [.offer]) :=
    ⟨_, _, update_self .., may_bind.2 ⟨_, (PMF.support_nonempty _).some_mem, may_pure.2 rfl⟩⟩
  choose hd s off may using offer
  refine ⟨⟨table S, g, m.E, fun i => (m.got i).2, S, [], [], hd, 0, s, fun _ _ => none, c, b, fun i _ => off i, by simp⟩,
    ⟨⟨[], seed⟩, seed, by simp, inj, inj, fun _ => rfl, made, rfl, fun i => may_step.2 (may i)⟩, rfl, rfl, rfl, rfl, funext fun C => ?_⟩
  obtain ⟨_, _, e⟩ := pieces_drawn run C
  exact Option.some.inj (e.symm.trans ((congrArg _ (use_piece ..)).trans hX))
omit hX
include hY
/-- In suite 1 the session ends, and all signers answer each attempt. -/
theorem runs {x : Input ρ (world h X Y)} (e : x.τ = table x.S) (E : x.E = fun _ => piece₀) : ∃ r, Gives x false (.ok r) ∧ Closed x r ∧
    (∀ i ∈ x.S.1, ∀ k, r.nonce i k = nonce ρ i) ∧ ∀ k, (r.steer k).1 = opened x.S ∧ Answered x r k := by
  have small (i : Fin ρ.n) : i.val < 64 := by have := allowed_sizes ρ hρ; omega
  have A : x.g.A = mat ρ := x.matrix.trans (by rw [e]; rfl)
  have φ : x.φ = choosy (rest ρ) (high₀ x.S) := funext fun y => by rw [Input.φ, e]; rfl
  have nv (i k) : (x.v i).nonce k = some (nonce ρ i) := by
    have := small i
    rw [vals_label, e, (x.agreed.2 i).1, ← hY i this]
    exact congrArg _ ((use_nonce ..).trans (congrArg Y (Nat.mod_eq_of_lt (by omega))))
  have op {y : Fin ρ.n → Pair} (u : ∀ i ∈ x.S.1, y i = nonce ρ i) : openedAt x y = opened x.S := by
    rw [openedAt, A]; exact congrArg _ (sum_congr rfl fun i a => by rw [u i a])
  have pk : pickAt x (opened x.S) = some (pickOf x.φ (muAt x.φ x.g.pk (format x.ctx x.msg)) (high₀ x.S)) := by
    rw [pickAt, A, φ]; exact steer_choosy _ _ _ _ (length_take64 _)
  obtain ⟨o, run⟩ := (fixed x.τ (whole x false).run).support_nonempty
  rcases whole_upto o run with ⟨_ | _ | _, -, u⟩ | ⟨r, rfl, c⟩
  · obtain ⟨i, -, k, u⟩ := u; exact nomatch (nv i k).symm.trans u
  · have := u ⟨0, by have := allowed_sizes ρ hρ; omega⟩
    rw [op fun i _ => by rw [nv]; rfl, pk] at this
    exact nomatch this
  · exact u.elim
  have n (i) (a : i ∈ x.S.1) (k) : r.nonce i k = nonce ρ i := Option.some.inj ((c.nonce i a k).symm.trans (nv i k))
  refine ⟨r, run, c, n, fun k => ?_⟩
  have w : (r.steer k).1 = opened x.S := (congrArg Prod.fst (c.steer k)).trans (op fun i a => n i a k)
  refine ⟨w, fun i a => ?_⟩
  obtain ⟨ssid, lb, sg⟩ := c.signed
  obtain ⟨b, l, s⟩ := share_spikes (S := x.S) (E := (x.a i).E) (i := i) fun C m => ((x.agreed.2 i).2.1 C m).trans (congrFun E C)
  have coins (K lab) : (fun j : Fin 64 => (keyed X Y).use K (.coins lab) (.ofNat _ j)) = 0 := by
    funext j b; simp [Prf.use, keyed, Block.cut]
  rw [(sg i a).2.1 k, w, pk, Option.bind_some, share_eq, if_pos]
  · rfl
  simp only [Flags.flag, eval_bind, eval_pure, own, eval_call, hand, coins, (x.agreed.2 i).1, nv]
  erw [s]
  exact accepts_spikes hρ (φ ▸ (choosy_pick (length_take64 _)).2 rfl) l (small i)
end
end Rime.Correctness
