import Refine.OgiveGame.Proof.Readable.Owns
import Ogive.Main
/-! # Bytes for each value of a stream -/
noncomputable section
namespace Refine.Ogive.Play.Reading
open Classical Finset Function Common
open Rust (le number fix le_length)
open Refine.Mldsa (read)
open _root_.Ogive (Use Bits Hash Key Word Bodies)
variable {f : Shape} {Y : Setup f}

theorem plain {m k : ℕ} {x : Stream} {v : Bits m} (h : x = flowOf (bits v)) (e : (m + 7) / 8 = k := by rfl) : read x 0 k = bits v :=
  h ▸ read_all _ ((bits_length v).trans e)
/-- The stream of the words w. -/
def words (w : ℕ → Word) : Stream := cells 8 fun m => bits (w m)
theorem read_words {x : Stream} {w : ℕ → Word} (h : x = words w) (m : ℕ) : number (read x (8 * m) 8) = wordNat (w m) := by
  rw [h, words, read_cells _ _ (by simp), number_bits]
theorem coins_bytes (ρ : _root_.Ogive.Row) (D : Ogive.Draws) (h : D = ρ.draws) (v : D.Coins) :
    ∃ (a : Rime.Strings) (b : Fin 1024 → ρ.DrawBytes), ∀ A,
      D.nonce A v = if ρ.L = 0 then Rime.gaussianSample (32 * ρ.V, 1) (ρ.V, 1) a else ρ.gridNonce A b := by
  unfold _root_.Ogive.Row.draws at h
  split at h <;> subst h
  · exact ⟨v, fun _ => (fun _ _ => 0, fun _ _ => 0), fun _ => by simp only [if_pos ‹_›, _root_.Ogive.Row.drawsOn]⟩
  · exact ⟨fun _ _ => 0, v, fun _ => by simp only [if_neg ‹_›, _root_.Ogive.Row.drawsOn]⟩
theorem noise_bytes (ρ : _root_.Ogive.Row) (D : Ogive.Draws) (h : D = ρ.draws) (v : Option D.Noise) (hv : v ∈ D.noise.support) :
    ∃ b d, Option.Rel (fun e ξ => ∀ y c X, ρ.count e y c X = D.count ξ y c X) (_root_.Ogive.noise b d) v := by
  unfold _root_.Ogive.Row.draws at h
  split at h <;> subst h <;> obtain ⟨⟨b, d⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv <;> refine ⟨b, d, ?_⟩ <;>
    show Option.Rel _ _ (_root_.Ogive.noise b d) <;> cases _root_.Ogive.noise b d <;> constructor <;> intros <;> rfl
theorem trim_holds {b c : Bytes} {s : ℕ} (h : HoldsBits b s) : trimBits (b ++ c) s = b ++ c := by
  unfold trimBits
  split
  · rfl
  · have l : s / 8 < b.length := by rw [h.1]; omega
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_modify]
    split
    · subst i
      refine Fin.ext (Nat.eq_of_testBit_eq fun e => ?_)
      have big := h.2 (8 * (s / 8) + e)
      have lt := ((b ++ c)[s / 8]).2
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt lt), Nat.testBit_mod_two_pow]
      by_cases k : e < s % 8
      · simp [k]
      · by_cases k' : e < 8
        · have := big (by omega)
          rw [bitAt, show (8 * (s / 8) + e) / 8 = s / 8 by omega, show (8 * (s / 8) + e) % 8 = e by omega, List.getD_eq_getElem _ _ l] at this
          simp [k, List.getElem_append_left l, this]
        · simp [k, Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 k') : 2 ^ 8 ≤ _))]
    · rfl
theorem flat_bits {m k s : ℕ} (x : Fin m → Bits k) (h : s ≤ m) : ((first s x).flatMap bits).length = (k + 7) / 8 * s := by
  rw [List.flatMap_def, flat_length (n := (k + 7) / 8) (by simp), List.length_map, first_length _ h]
theorem body_take {n w : ℕ} (hn : n ≤ 64) (hw : w ≤ 8) (v : Bodies) :
    (n + 7) / 8 + 32 * n + 1600 * w ≤ (bodyBytes n 8 v).length ∧ (bodyBytes n 8 v).take ((n + 7) / 8 + 32 * n + 1600 * w) = bodyBytes n w v := by
  have split : first 8 v.2.2 = first w v.2.2 ++ (first 8 v.2.2).drop w := by
    conv_lhs => rw [← List.take_append_drop w (first 8 v.2.2)]
    simp only [first, List.take_take, min_eq_left hw]
  have l : (bodyBytes n w v).length = (n + 7) / 8 + 32 * n + 1600 * w := by
    simp only [bodyBytes, List.length_append, bitString_length, first_length _ hn, flat_bits _ hn, flat_bits _ hw]
  have e : bodyBytes n 8 v = bodyBytes n w v ++ ((first 8 v.2.2).drop w).flatMap bits := by
    simp only [bodyBytes, List.append_assoc, ← List.flatMap_append, ← split]
  rw [e, ← l]
  exact ⟨by simp, List.take_left' rfl⟩
theorem body_trim {n w : ℕ} (hn : n ≤ 64) (v : Bodies) : trimBits (bodyBytes n w v) n = bodyBytes n w v := by
  rw [bodyBytes, List.append_assoc]
  refine trim_holds ⟨by simp [first_length _ hn], fun e he => ?_⟩
  rw [bitAt_bitString, List.getD_eq_default _ _ (by rwa [first_length _ hn])]

/-- The streams that hold the strings a and the draws b. -/
def nonceFlow {w : ℕ} (a : Rime.Strings) (b : Fin 1024 → (Fin w → Rime.B 8) × Vec 6 (Rime.B 14)) : Tag → List Bytes → Stream
  | .tFirst, p => cells 8 fun m => List.ofFn (if h : m < w then (b (.ofNat _ (number p[2]!))).1 ⟨m, h⟩ else 0)
  | .tRound, p => cells 14 fun m => List.ofFn ((b (.ofNat _ (number p[2]!))).2 (.ofNat _ (256 * number p[3]! + m)))
  | _, _ => cells 136 fun m => List.ofFn (a (.ofNat _ m))
theorem nonce_cells {w : ℕ} (a : Rime.Strings) (b : Fin 1024 → (Fin w → Rime.B 8) × Vec 6 (Rime.B 14)) {x : Tag → List Bytes → Stream} (u v : Bytes)
    (h1 : x .tNonce [u, v] = nonceFlow a b .tNonce [u, v]) (h2 : ∀ k < 1024, x .tFirst [u, v, le 2 k] = nonceFlow a b .tFirst [u, v, le 2 k])
    (h3 : ∀ k c, k < 1024 → c < 6 → x .tRound [u, v, le 2 k, le 1 c] = nonceFlow a b .tRound [u, v, le 2 k, le 1 c]) :
    (fun m : Fin 320 => cell (x .tNonce [u, v]) 136 m) = a ∧ (fun r : Fin 1024 => (fun m : Fin w => cell (x .tFirst [u, v, le 2 r]) 8 m,
      fun p : Fin (6 * 256) => cell (x .tRound [u, v, le 2 r, le 1 (p / 256)]) 14 (p % 256))) = b := by
  have at' (k : Fin 1024) : Fin.ofNat 1024 (number (le 2 k)) = k := by
    have := k.2
    rw [number_le_of_lt (by omega), Fin.ofNat_val_eq_self]
  refine ⟨funext fun m => ?_, funext fun k => Prod.ext (funext fun m => ?_) (funext fun p => ?_)⟩
  · rw [h1, nonceFlow, cell_cells (fun m => a (.ofNat _ m)), Fin.ofNat_val_eq_self] <;> simp
  · dsimp only
    rw [h2 k k.2, nonceFlow, cell_cells (fun m => if h : m < w then _ else 0), dif_pos m.2]
    exact congrArg (fun r => (b r).1 m) (at' k)
  · have := p.2
    dsimp only
    rw [h3 k _ k.2 (by omega), nonceFlow, cell_cells (fun m => (b _).2 (.ofNat _ (_ + m)))]
    show (b (.ofNat _ (number (le 2 k)))).2 (.ofNat _ (256 * number (le 1 (p / 256)) + p % 256)) = _
    rw [at', number_le_of_lt (by omega), Nat.div_add_mod, Fin.ofNat_val_eq_self]
theorem coins_cells {φ : Fns} {G : Link} {j : ℕ} (v : Fin 64 → Rime.B 8)
    (h : G.flow φ "accept" [le 2 j] = cells 8 fun m => List.ofFn (v (.ofNat _ m))) : coins φ G j = v := funext fun m => by
  rw [coins, h, read_cells _ _ (List.length_ofFn ..), Rust.fix_ofFn, Fin.ofNat_val_eq_self]
theorem nonces (hD : Draws) (fit : Y.Fit) (n : ℕ) (toss j) (v : (.nonce toss j : Use Y.Γ).Ans) :
    ∃ X : Tag → List Bytes → Stream, ∀ φ (G : Link), (∀ t p, Uses (Y := Y) (.nonce toss j) t p → G.flow φ t.s p = X t p) → Streams φ n G (.nonce toss j) v := by
  obtain ⟨a, b, e⟩ := coins_bytes _ _ rfl v
  refine ⟨nonceFlow a b, fun φ G h hj A => ?_⟩
  obtain ⟨e1, e2⟩ := nonce_cells a b (x := fun t p => G.flow φ t.s p) (bits toss) (le 2 j) (h _ _ (.nonce toss j _ hj rfl) :)
    (fun k hk => h _ _ (.first toss j k _ hj hk rfl)) fun k c hk hc => h _ _ (.round toss j k c _ hj hk hc rfl)
  rw [((hD φ _ fit.row).2 A G (bits toss) j).1, e, ← e1, ← e2]
  rfl
theorem noises (hR : Rows) (hD : Draws) (fit : Y.Fit) (n : ℕ) (toss j) (v : (.noise toss j : Use Y.Γ).Ans) (hv : v ∈ (.noise toss j : Use Y.Γ).law.support) :
    ∃ X : Tag → List Bytes → Stream, ∀ φ (G : Link), (∀ t p, Uses (Y := Y) (.noise toss j) t p → G.flow φ t.s p = X t p) → Streams φ n G (.noise toss j) v := by
  obtain ⟨b, d, e⟩ := noise_bytes _ _ rfl v hv
  refine ⟨fun t _ => match t with
    | .tDither => cells 8 fun _ => List.ofFn d
    | _ => cells 8 fun m => List.ofFn (if h : m < _ then b ⟨m, h⟩ else 0), fun φ G h three hj => ?_⟩
  have c := (hR.2 _ fit.row (fit.three.1 three)).2
  have e1 : (fun m : Fin _ => cell (G.flow φ "score-pad" ([bits toss, le 2 j] ++ [])) 8 m) = b := funext fun m =>
    (congrArg (cell · 8 m) (h _ _ (.pad toss j _ hj rfl) :)).trans ((cell_cells (fun m => if h : m < _ then b ⟨m, h⟩ else 0) m).trans (dif_pos m.2))
  have e2 : cell (G.flow φ "dither" ([bits toss, le 2 j] ++ [])) 8 0 = d :=
    (congrArg (cell · 8 0) (h _ _ (.dither toss j _ hj rfl) :)).trans (cell_cells (fun _ => d) 0)
  rw [((hD φ _ fit.row).2 0 G (bits toss) j).2]
  dsimp only
  rw [e1, e2]
  generalize _root_.Ogive.noise b d = o at e
  cases e with
  | none => exact .none
  | some k => exact .some fun y u X => (c ..).trans (k ..)
theorem stages (n : ℕ) (d) (v : (.stage d : Use Y.Γ).Ans) :
    ∃ X : Tag → List Bytes → Stream, ∀ φ (G : Link), (∀ t p, Uses (Y := Y) (.stage d) t p → G.flow φ t.s p = X t p) → Streams φ n G (.stage d) v := by
  have pos : 0 < Y.ρ.G := Nat.two_pow_pos _
  refine ⟨fun t _ => match t with
    | .tHide => words fun m => v.1 (.ofNat _ m)
    | .tCancel => words fun m => v.2.1 (.ofNat _ m)
    | .tZero => words fun m => v.2.2.1 (.ofNat _ (m / (Y.ρ.G + 1))) (if m % (Y.ρ.G + 1) = Y.ρ.G then none else some (m % (Y.ρ.G + 1) : ℕ))
    | _ => words fun m => v.2.2.2 (.ofNat _ (m / Y.ρ.G)) (m % Y.ρ.G : ℕ), fun φ G h k => ⟨?_, ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact (read_words (h _ _ (.hide d _ rfl) :) k).trans (by simp)
  · exact (read_words (h _ _ (.cancel d _ rfl) :) k).trans (by simp)
  · refine (read_words (h _ _ (.zero d _ rfl) :) _).trans ?_
    have lt : x.elim Y.ρ.G ZMod.val < Y.ρ.G + 1 := by cases x; exacts [Nat.lt_succ_self _, (circle_lt _).trans (Nat.lt_succ_self _)]
    rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
    rcases x with _ | x
    · rw [show (none : Option Y.Γ.ρ.Circle).elim Y.ρ.G ZMod.val = Y.ρ.G from rfl, if_pos rfl]; simp
    · have := circle_lt x
      simp only [Option.elim_some, if_neg this.ne, ZMod.natCast_zmod_val, add_zero, Fin.ofNat_val_eq_self]
  · refine (read_words (h _ _ (.row d _ rfl) :) _).trans ?_
    have := circle_lt x
    rw [Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
    simp only [ZMod.natCast_zmod_val, add_zero, Fin.ofNat_val_eq_self]
/-- For each value that the oracle can give, some streams give it. -/
theorem streams (hR : Rows) (hD : Draws) (fit : Y.Fit) (n : ℕ) (x : Use Y.Γ) (v : x.Ans) (hv : v ∈ x.law.support) :
    ∃ X : Tag → List Bytes → Stream, ∀ φ (G : Link), (∀ t p, Uses x t p → G.flow φ t.s p = X t p) → Streams φ n G x v := by
  cases x with
  | nonce toss j => exact nonces hD fit n toss j v
  | noise toss j => exact noises hR hD fit n toss j v hv
  | stage d => exact stages n d v
  | accept j =>
    exact ⟨fun _ _ => cells 8 fun m => List.ofFn (v (.ofNat _ m)), fun φ G h hj => coins_cells v (h _ _ (.accept j _ hj rfl) :)⟩
  | half d i => exact ⟨fun _ _ => flowOf (bits v), fun φ G h => plain (h _ _ (.half d i _ rfl) :)⟩
  | link j => exact ⟨fun _ _ => flowOf (bits v), fun φ G h => plain (h _ _ (.link j _ rfl) :)⟩
  | cover lb => exact ⟨fun _ _ => flowOf (bits v), fun φ G h => plain (h _ _ (.cover lb _ rfl) :)⟩
  | mate d j => exact ⟨fun _ _ => flowOf (bits v), fun φ G h => plain (h _ _ (.mate d j _ rfl) :)⟩
  | veil d k m =>
    refine ⟨fun _ _ => flowOf (le 1 (ZMod.val v)), fun φ G h hk hm => ?_⟩
    show number (read (G.flow φ Tag.tVeil.s _) 0 1) % _ = _
    rw [h _ _ (.veil d k m _ hk hm rfl), read_all _ (le_length ..), number_le_of_lt (byte_lt fit v), Nat.mod_eq_of_lt (circle_lt v)]
  | fill d j x =>
    refine ⟨fun _ _ => flowOf (bodyBytes n 8 v), fun φ G h hn w hw => ?_⟩
    show trimBits (read (G.flow φ Tag.tFill.s _) 0 _) n = _
    rw [h _ _ (.fill d j x _ rfl), read_flow _ (body_take hn hw v).1, (body_take hn hw v).2, body_trim hn]
end Refine.Ogive.Play.Reading
