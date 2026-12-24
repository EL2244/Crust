import Proof.Port.BitsSound
import Proof.Port.Wrap
import Proof.Top.Sound
import Witness.Top.Witness
import Proof.Top.Backs
/-! # Soundness of the translation of an execution to a function on words -/
namespace PQ.Port
open Isa Isa.Sym PQ.Top
open Spec.Keccak (little)

variable {C : Isa.Calls} {τ : Nat → W} {σ : List Bytes} {S : St} {o : List Atom}

structure Inv (τ : Nat → W) (σ : List Bytes) (S : St) : Prop where
  atoms : S.atoms = σ.length
  vals : ∀ a l, S.vals.get a = some l → a < σ.length ∧ σ.getD a [] = word (catNat τ l)
  strs : ∀ a x, S.strs.get a = some x → a < σ.length ∧ ∀ i < x.2,
    (σ.getD a []).getD i 0 = BitVec.ofNat 8 ((τ (x.1 + i / 8)).toNat >>> (8 * (i % 8)))

theorem Inv.next (h : Inv τ σ S) (n) : Inv τ σ { S with next := n } := ⟨h.1, h.2, h.3⟩

theorem Inv.name (h : Inv τ σ S) (l : Bits) : Inv τ (σ ++ [word (catNat τ l)]) (S.name l) := by
  refine ⟨by simp [St.name, h.atoms], fun a l' e => ?_, fun a x e => ?_⟩
  · rw [St.name, Trie.get_set, h.atoms] at e
    split at e
    · rename_i c; cases e; subst c; simp
    · obtain ⟨a1, a2⟩ := h.vals a l' e
      exact ⟨by simp; omega, by rw [getD_ext a1, a2]⟩
  · obtain ⟨a1, a2⟩ := h.strs a x e
    exact ⟨by simp; omega, by rw [getD_ext a1]; exact a2⟩

theorem byte_bit (v k i : Nat) : (BitVec.ofNat 8 (v >>> (8 * k))).getLsbD (i % 8) = v.testBit (8 * k + i % 8) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.testBit_shiftRight]

theorem piece_bits (I : Inv τ σ S) {p : Piece} {b} (h : pieceBits S p = some b) : width b ≤ 8 * p.len ∧ ∀ i < 8 * p.len,
    (catNat τ b).testBit i = ((p.byte σ (i / 8)).getD 0).getLsbD (i % 8) := by
  cases p <;> simp only [pieceBits, Bool.cond_eq_ite, reduceCtorEq, Nat.ble_eq, Bool.and_eq_true] at h
  · split at h <;> cases h
    refine ⟨width_push _ _, fun i hi => ?_⟩
    simp only [Piece.len] at hi
    rw [cat_push, cat_bit, ite_eq_left hi, Piece.byte, Option.getD_some, byte_bit, Nat.div_add_mod, Atom.eval, BitVec.toNat_ofNat,
      Nat.testBit_mod_two_pow, Nat.zero_add, decide_eq_true (by omega), Bool.true_and]
  · rename_i s
    split at h
    · rename_i l _ e
      split at h <;> cases h
      refine ⟨width_low _ _, fun i hi => ?_⟩
      simp only [Piece.len] at hi
      have lt : s.lo + i / 8 < 8 := by omega
      rw [cat_low, cat_high, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and, Piece.byte, Option.getD_some,
        (I.vals _ _ e).2, word, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some, byte_bit]
      congr 1; omega
    · rename_i x _ e
      split at h <;> cases h
      refine ⟨width_low _ _, fun i hi => ?_⟩
      simp only [Piece.len] at hi
      rw [cat_low, cat_high, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and, Piece.byte, Option.getD_some,
        (I.strs _ _ e).2 _ (by omega), byte_bit, cat_bit, cat_bit]
      simp only [Atom.eval, Nat.zero_add]
      split
      · rw [show (s.lo + i / 8) / 8 = s.lo / 8 by omega]; congr 1; omega
      · rw [ite_eq_left (by omega), show (s.lo + i / 8) / 8 = s.lo / 8 + 1 by omega, Nat.add_assoc x.1]; congr 1; omega
    · cases h

theorem width_beside : ∀ (a : Bits) (n : Nat) (b : Bits), width a ≤ n → width (beside a n b) ≤ n + width b
  | [], n, b, _ => width_push _ _
  | s :: r, n, b, h => by
    rw [width] at h
    have := width_push s (beside r (n - s.len) b); have := width_beside r (n - s.len) b (by omega)
    rw [beside]; omega

theorem str_bits (I : Inv τ σ S) : ∀ {l : Str} {b}, strBits S l = some b → width b ≤ 8 * l.len ∧ ∀ i < 8 * l.len,
    (catNat τ b).testBit i = ((l.byte σ (i / 8)).getD 0).getLsbD (i % 8)
  | [], _, h => by cases h; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | p :: r, _, h => by
    rw [strBits] at h
    split at h <;> cases h
    rename_i a b e1 e2
    obtain ⟨w1, b1⟩ := piece_bits I e1
    obtain ⟨w2, b2⟩ := str_bits I e2
    refine ⟨by have := width_beside a _ b w1; rw [Str.len]; omega, fun i hi => ?_⟩
    rw [Str.len] at hi
    rw [beside_bit _ _ _ w1, Str.byte]
    split
    · rw [b1 _ ‹_›, ite_eq_left (by omega)]
    · rw [b2 _ (by omega), ite_eq_right (by omega), show (i - 8 * p.len) / 8 = i / 8 - p.len by omega, show (i - 8 * p.len) % 8 = i % 8 by omega]

theorem number_eq (I : Inv τ σ S) {l : Str} {b} (h : number S l = some b) : catNat τ b = l.nat σ := by
  rw [number, Bool.cond_eq_ite] at h
  split at h
  case isFalse => cases h
  obtain ⟨w, e⟩ := str_bits I h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < 8 * l.len
  · have := congrArg (·.getLsbD (i % 8)) (little_byte (l.bytes σ) (i / 8))
    simp only [byte_bit, Nat.div_add_mod] at this
    have lt : i / 8 < l.len := by omega
    rw [e i c, Str.nat, this, Str.bytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]; rfl
  · have := nat_lt (σ := σ) l
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
    rw [Nat.testBit_lt_two_pow (cat_le (by omega)),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem byte_front : ∀ (l : Str) (k i : Nat), i < k → (l.front k).byte σ i = l.byte σ i
  | [], _, _, _ => rfl
  | p :: r, k, i, h => by
    simp only [Str.front, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
    rw [ite_eq_right (by omega)]
    split
    · simp only [Str.byte]; split
      · rfl
      · exact byte_front r _ _ (by omega)
    · simp only [Str.byte, Piece.len_front]
      rw [ite_eq_left h, ite_eq_left (by omega)]
      cases p <;> simp only [Piece.front, Piece.byte]
      rw [byte_mod _ _ _ h]

theorem byte_back : ∀ (l : Str) (k i : Nat), (l.back k).byte σ i = l.byte σ (k + i)
  | [], _, _ => rfl
  | p :: r, k, i => by
    simp only [Str.back, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
    split
    · rename_i c; rw [c, Nat.zero_add]
    split
    · rw [byte_back r, Str.byte, ite_eq_right (by omega)]; congr 1; omega
    · simp only [Str.byte, Piece.len_back]
      by_cases c : i < p.len - k
      · rw [ite_eq_left c, ite_eq_left (by omega)]
        cases p <;> simp only [Piece.back, Piece.byte, Nat.add_assoc]
        rw [← Nat.shiftRight_add, ← Nat.mul_add]
      · rw [ite_eq_right c, ite_eq_right (by omega)]; congr 1; omega

theorem words_runs : ∀ (n : Nat) (l : Str) {S : St} {k}, Inv τ σ S → Runs C τ o S (words l n S k) → ∃ xs m, xs.length = n ∧
    (∀ i < 8 * n, i < l.len → Isa.Core.byteOf (xs.map (·.eval τ)) i = (l.byte σ i).getD 0) ∧
    Runs C τ o { S with next := m } (k xs { S with next := m })
  | 0, _, _, _, _, h => ⟨[], _, rfl, fun _ h => (nomatch h), h⟩
  | n + 1, l, S, k, I, h => by
    rw [words] at h
    split at h
    case h_2 => exact (not_runs h).elim
    rename_i b e
    obtain ⟨x, m, ex, h⟩ := atom_runs (Nat.le_refl _) h
    obtain ⟨xs, m', len, by', h⟩ := words_runs n _ (I.next m) h
    refine ⟨x :: xs, m', by simp [len], fun i h1 h2 => ?_, h⟩
    by_cases c : i < 8
    · rw [number_eq I e] at ex
      have lt : i < (l.front 8).len := by rw [len_front]; omega
      have := little_byte ((l.front 8).bytes σ) i
      rw [List.getD_eq_getElem?_getD, Str.bytes, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some, byte_front _ _ _ c] at this
      rw [← this, Isa.Core.byteOf, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, List.map_cons, List.getD_cons_zero,
        ← byte_mod _ 8 _ c, ← byte_mod (little _) 8 _ c]
      exact congrArg (fun v => BitVec.ofNat 8 (v >>> (8 * i))) ex
    · have := by' (i - 8) (by omega) (by rw [len_back]; omega)
      rw [byte_back, show 8 + (i - 8) = i by omega] at this
      rw [← this, Isa.Core.byteOf, Isa.Core.byteOf, show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]; rfl

theorem results_runs : ∀ (vals : List Str) {S : St} {o}, Inv τ σ S → Runs C τ o S (results vals S) →
    vals.map (·.bytes σ) = cut (vals.map (·.len)) (o.map (·.eval τ))
  | [], _, _, _, _ => rfl
  | l :: r, S, o, I, h => by
    obtain ⟨xs, m, len, by', st, e, sat⟩ := words_runs _ l I h
    rw [Option.map_eq_some_iff] at e
    obtain ⟨⟨a, b⟩, e, f⟩ := e
    cases f
    rw [List.map_cons, List.map_cons, cut, List.map_append, List.drop_left' (by simp [len]), results_runs r (I.next m) ⟨_, e, sat⟩]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    rw [← by' i (by omega) this, Isa.Core.byteOf, Isa.Core.byteOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [len]; omega)]

theorem byte_data : ∀ (l : Str) (j : Nat), l.all Piece.data = true → j < l.len → ∃ v, l.byte σ j = some v
  | p :: r, j, h, k => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [Str.byte]; split
    · cases p <;> first | exact ⟨_, rfl⟩ | cases h.1
    · exact byte_data r _ h.2 (by rw [Str.len] at k; omega)

/-- The callee computes function 0. -/
def callee (C : Isa.Calls) : Meaning := onWords stateSig fun x y => y = (List.range 25).map ((C.fn 0 x).getD · 0)

theorem flat_calm {sizes} {Φ : Nat → List Bytes → Nat → Prop} (hΦ : ∀ q, Φ 0 (cut sizes (o.map (·.eval τ))) q) :
    ∀ (T : Tree) {σ S p}, Inv τ σ S → Runs C τ o S (flat sizes T S) → Calm (fun _ => callee C) (some fun _ => ([], [0])) T σ p Φ := by
  intro T
  induction T with
  | leaf c vals =>
    intro σ S p I h
    cases c with
    | succ => exact (not_runs h).elim
    | zero =>
      obtain ⟨e, h⟩ := Runs.guard h
      rw [Calm, results_runs vals I h, of_decide_eq_true e]; exact hΦ p
  | bin op t a b rest ih =>
    intro σ S p I h r ev _
    rw [flat, follow, onBin] at h
    split at h
    case h_2 => exact (not_runs h).elim
    rename_i e1 e2
    rw [← number_eq I e1, ← number_eq I e2] at ev
    obtain ⟨c, l, n, rfl, h⟩ := binary_runs ev h
    exact ⟨fun x => by simp [c] at x, ih ((I.next n).name l) h⟩
  | cast s t a rest ih =>
    intro σ S p I h
    rw [flat, follow, onCast] at h
    split at h
    case h_2 => exact (not_runs h).elim
    rename_i e
    obtain ⟨l, n, el, -, h⟩ := convert_runs h
    rw [Calm, ← number_eq I e, ← el]
    exact ih ((I.next n).name l) h
  | call tag ins rest ih =>
    intro σ S p I h
    rw [flat, follow] at h
    unfold onCall at h
    split at h
    case h_2 => exact (not_runs h).elim
    obtain ⟨g, h⟩ := Runs.guard h
    simp only [Bool.and_eq_true, Nat.beq_eq] at g
    obtain ⟨xs, m, len, by', st, e, sat⟩ := words_runs _ _ I h
    replace e := Option.map_eq_some_iff.1 e
    obtain ⟨⟨a, b⟩, e, f⟩ := e
    cases f
    intro i hi
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hi.1.symm
    obtain ⟨lx, bx⟩ : x.length = 200 ∧ _ := hi.2 0 (by simp)
    have ex : x = bytesOf (xs.map (·.eval τ)) 200 := List.ext_getElem? fun j => by
      by_cases c : j < 200
      · obtain ⟨v, hv⟩ := byte_data (σ := σ) _ j g.2 (by omega)
        have := by' j (by omega) (by omega)
        rw [show x[j]? = _ from bx j v c (by simpa [shift] using hv), bytesOf, List.getElem?_map, List.getElem?_range c, Option.map_some, this, hv]; rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [bytesOf]; omega)]
    have tw : toWords [x].flatten = xs.map (·.eval τ) := by
      have := Worded.words (g := stateSig) (by constructor <;> decide) (xs.map (·.eval τ))
      have w : stateSig.words (xs.map (·.eval τ)) = xs.map (·.eval τ) := List.ext_getElem (by simp [Sig.words, len]; rfl) fun j _ h2 => by
        simp [Sig.words, List.getElem?_eq_getElem (show j < xs.length by simpa using h2)]
      rw [w] at this; rw [ex]; exact this
    refine ⟨trivial, fun _ e => by cases e; rfl, fun out ⟨y, hy, ho⟩ _ => ?_⟩
    rw [tw] at hy
    obtain rfl : out = [bytesOf y 200] := ho
    refine ih ⟨by simp [I.atoms], fun a l' e => ?_, fun a z e => ?_⟩ ⟨a, e, sat.2⟩
    · obtain ⟨a1, a2⟩ := I.vals a l' e
      exact ⟨by simp; omega, by rw [getD_ext a1, a2]⟩
    · rw [Trie.get_set, I.atoms] at e
      split at e
      · rename_i c; cases e; subst c
        refine ⟨by simp, fun j hj => ?_⟩
        have k : j / 8 < 25 := by omega
        simp [bytesOf, hj, Isa.Core.byteOf, hy, k, sat.1 (j / 8) k]
      · obtain ⟨a1, a2⟩ := I.strs a z e
        exact ⟨by simp; omega, by rw [getD_ext a1]; exact a2⟩
  | _ => intro _ _ _ _ h; exact (not_runs h).elim

theorem kept_get : ∀ (d : List (Option Nat)) (l : List Nat) (j w a : Nat) (x) (y : List W), (kept d l j w).get a = some x → j ≤ a ∧ a - j < l.length ∧
    x.1 + (x.2 + 7) / 8 ≤ w + (l.map fun n => (n + 7) / 8).sum ∧ w ≤ x.1 ∧
    (cut l (y.drop w)).getD (a - j) [] = bytesOf (y.drop x.1) x.2 ∧ d[a - j]? = some none
  | [], _, _, _, _, _, _, h | none :: _, [], _, _, _, _, _, h | some _ :: _, [], _, _, _, _, _, h => nomatch h
  | e :: d, n :: r, j, w, a, x, y, h => by
    have next (h : (kept d r (j + 1) (w + (n + 7) / 8)).get a = some x) : j ≤ a ∧ a - j < (n :: r).length ∧
        x.1 + (x.2 + 7) / 8 ≤ w + ((n :: r).map fun n => (n + 7) / 8).sum ∧ w ≤ x.1 ∧
        (cut (n :: r) (y.drop w)).getD (a - j) [] = bytesOf (y.drop x.1) x.2 ∧ (e :: d)[a - j]? = some none := by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := kept_get d r _ _ a x y h
      refine ⟨by omega, by simp; omega, by simp; omega, by omega, ?_⟩
      rw [cut, show a - j = (a - (j + 1)) + 1 by omega, List.getD_cons_succ, List.drop_drop, a5]
      exact ⟨rfl, a6⟩
    cases e with
    | some => exact next h
    | none =>
      rw [kept, Trie.get_set] at h
      split at h
      · rename_i c; cases h; subst c; simp [cut]
      · exact next h

theorem steady_calling {P : NistP.Edge.Program} {X Λ name c} {μ : Meaning} {f : Fn} {globs fs F} (hg : globsOf P.data 0 = globs)
    (found : fs.map (fun e : String × NistP.Edge.Func => List.lookup e.1 (wrapped P).funcs) = fs.map (fun e => some e.2))
    (own : List.lookup name (wrapped P).funcs = some F) (hc : ∀ f, c = some f → Steady (wrapped P) X Λ f (callee C))
    (flat : runTight c globs μ.sig fs F = some (f.body, f.outs))
    (side : sized μ.sig f.nIn = true) (wf : wfBody f.nIn f.body = true)
    (h : ∀ x, μ.pre (cut μ.sig.inSizes x) → μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes (f.eval C x))) :
    Steady (wrapped P) X Λ name μ.tight := by
  simp only [sized, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Bool.not_eq_true'] at side
  have sane := side.2
  simp only [Sig.sane, Bool.and_eq_true, beq_iff_eq] at sane
  have hE : (plainEnv globs μ.sig.tight c).Ok (wrapped P) X Λ (fun _ => callee C) True :=
    ⟨fun _ _ e => by rw [← hg] at e; exact e, fun _ _ _ _ => ⟨rfl, rfl⟩, fun f _ _ e => by
      have s := hc f (Classical.byContradiction fun n => by simp [plainEnv, n] at e)
      refine ⟨fun _ => id, fun g like => ?_⟩
      obtain ⟨sh, s⟩ : Steady (wrapped P) X Λ f { callee C with sig := g } := by
        obtain ⟨a, ps, st, u, mx⟩ := g
        obtain ⟨h1, h2, h3⟩ := like
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h2
        cases (h3 (_, x) (List.mem_singleton.2 rfl) : x = _)
        cases (h1 : u = false)
        exact s
      exact ⟨fun m a i h1 h2 h3 h4 h5 => let ⟨v, m', l, x, _, y⟩ := s m a i h1 h2 h3 h4 h5; ⟨v, m', l, x, trivial, y⟩, fun _ => .inl ⟨sh, s⟩⟩⟩
  refine whole_steady (μ := μ.tight) (g := μ.sig.tight) hE (fun e he => List.map_inj_left.1 found e he) own
    ⟨rfl, rfl, fun x hx => ?_⟩ (fun _ _ => ([], [0])) fun ins len pre => ?_
  · have e : x.2 = x.1 := by
      rw [show μ.tight.sig = μ.sig.tight from rfl, List.zip_eq_zipWith, List.zipWith_self] at hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; rfl
    rw [side.1.2 _ (List.of_mem_zip hx).1]; exact e
  · have len' := pad_sizes sane.1.1.1 len
    have li : ins.length = μ.sig.inSizes.length := by rw [← len', List.length_map, pad_length]
    generalize hj : pad μ.sig.dropped ins = j at len'
    have e : cut μ.sig.inSizes (packed j) = j := by
      have := cut_packed j []; rwa [len', List.append_nil] at this
    have post := h (packed j) (by rw [e, ← hj]; exact pre)
    rw [e] at post
    refine flat_calm (τ := f.nodes C.fn (packed j)) (o := f.outs) (fun _ => show μ.post _ _ from hj ▸ post) _ ⟨li.symm, fun _ _ x => by simp at x, fun a x hx => ?_⟩
      ⟨_, flat, side.1.1.1 ▸ f.nodes_sat C _ wf⟩
    obtain ⟨-, a2, a3, -, a5, a6⟩ := kept_get _ _ _ _ a x (packed j) hx
    rw [List.drop_zero, e, ← hj, pad_get a6, hj, Nat.sub_zero] at a5
    refine ⟨li ▸ a2, fun i hi => ?_⟩
    rw [a5, f.nodes_in _ _ _ (by omega), bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [Isa.Core.byteOf]

theorem Steady.untight {P X Λ f} {μ : Meaning} (h : Steady P X Λ f μ.tight) (e : μ.sig.tight = μ.sig) (d : μ.sig.dropped.all (·.isNone) = true) :
    Steady P X Λ f μ := by
  simp only [Meaning.tight, e, pad_none _ d] at h
  obtain ⟨s, h⟩ := h
  refine ⟨s, fun m a i h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨v, m', l, k1, k2, k3, k4⟩ := h m a i h1 h2 h3 h4 h5
  exact ⟨v, m', l, k1, k2, k3.imp_right fun x => x.2.1.elim, k4⟩

theorem steady_of_flat {P : NistP.Edge.Program} {X Λ name} {μ : Meaning} {f : Fn} {globs fs F} (hg : globsOf P.data 0 = globs)
    (found : fs.map (fun e : String × NistP.Edge.Func => List.lookup e.1 (wrapped P).funcs) = fs.map (fun e => some e.2))
    (own : List.lookup name (wrapped P).funcs = some F) (flat : runFlat globs μ.sig fs F = some (f.body, f.outs))
    (side : sized μ.sig f.nIn = true) (wf : wfBody f.nIn f.body = true)
    (h : ∀ x, μ.pre (cut μ.sig.inSizes x) → μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes (f.eval noCalls x))) :
    Steady (wrapped P) X Λ name μ.tight :=
  steady_calling hg found own (fun _ e => by cases e) flat side wf h

end PQ.Port
