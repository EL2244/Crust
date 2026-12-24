import HashSignerSecurity.GroundDigestBound
import LedgerRules.SigWordsCompression
import LedgerRules.SigWordsAddress
/-! The table of the signature scheme: addresses, the cells that form an honest message, the words of a call, what is hidden. -/
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds
open ChainSigSet (kL ad low low_n low_bits)
open WordSigSet (L lo flat tg digit cut slack sumOk win grind adW adF tweak untag adx ady adc untag_tg)
inductive Addr
  | ch (l : ℕ) (b : List Bool) (i p : ℕ) | lf (l : ℕ) (b : List Bool) | nd (l j : ℕ) (b : List Bool) | dg (l : ℕ) (b : List Bool) (t : K)
  | fn (ib : List Bool) (i j : ℕ) (b : List Bool) | fk (ib : List Bool) (r : Bool)
inductive Sc | st (l : ℕ) (b : List Bool) (i : ℕ) | fs (ib : List Bool) (i : ℕ) (b : List Bool)
abbrev Ce := Addr ⊕ Sc
variable (c : Cf) (S : WordSigSet.Set)
structure Fit : Prop extends S.Ok where
  d : 0 < S.d
  n : S.hs.length ≤ 1024
  a : 0 < S.a ∧ S.a ≤ 10
  k : S.k ≤ 32
  h : ∀ l < S.hs.length, 0 < S.hs.getD l 0
def xc (l : ℕ) (b : List Bool) (i p : ℕ) : Ce := if p < 3 then .inl (.ch l b i p) else .inr (.st l b i)
def endsA (l : ℕ) (b : List Bool) : List Ce := (List.range S.v).map fun i => .inl (.ch l b i 0)
def duo (F : List Bool → Addr) (b : List Bool) : List Ce := [.inl (F (false :: b)), .inl (F (true :: b))]
def prsA (ib : List Bool) : List (List Ce) := (List.range S.k).map fun i => duo (.fn ib i (S.a - 1)) []
def kids : Addr → List Ce
  | .ch l b i p => [xc l b i (p + 1)]
  | .lf l b => (endsA S l b).take 39
  | .nd l 0 b => .inl (.lf l b) :: (endsA S l b).drop 39
  | .nd l (j + 1) b => duo (.nd l j) b
  | .dg l b _ => if l + 1 = S.hs.length then [.inl (.fk b false), .inl (.fk b true)] else duo (.nd (l + 1) (S.hs.getD (l + 1) 0 - 1)) b
  | .fn ib i 0 b => [.inr (.fs ib i b)]
  | .fn ib i (j + 1) b => duo (.fn ib i j) b
  | .fk ib r => (if r then (prsA S ib).drop 13 else (prsA S ib).take 13).flatten
def rank : Addr → ℕ
  | .ch _ _ _ p => 3 - p | .lf .. => 4 | .nd _ j _ => 5 + j | .dg l .. => 6 + S.hs.getD (l + 1) 0 + S.a | .fn _ _ j _ => j | .fk .. => S.a + 1
def nl (l : ℕ) : ℕ := (S.hs.take (l + 1)).sum
def ok : Addr → Prop
  | .ch l b i p => l < S.hs.length ∧ b.length = nl S l ∧ i < S.v ∧ p < 3
  | .lf l b => l < S.hs.length ∧ b.length = nl S l
  | .nd l j b => l < S.hs.length ∧ j + b.length = nl S l
  | .dg l b t => l < S.hs.length ∧ b.length = nl S l ∧ (t &&& 0xffffffff == 0)
  | .fn ib i j b => ib.length = S.hs.sum ∧ i < S.k ∧ j + b.length = S.a
  | .fk ib _ => ib.length = S.hs.sum
def leafA : Sc → Addr | .st l b i => .ch l b i 2 | .fs ib i b => .fn ib i 0 b
def okC : Ce → Prop := Sum.elim (ok S) fun s => ok S (leafA s)
def top : Addr := .nd 0 (S.hs.getD 0 0) []
def hd : Addr → K × K
  | .ch l b _ p => ((kL c).n 0 b, ad (kL c) 1 l 0 ^^^ (kL c).n 14 [p == 1, p == 2])
  | .lf l b => ((kL c).n 0 b, ad (kL c) 2 l 0)
  | .nd l 0 b => ((kL c).n 0 b, ad (kL c) 2 l 1)
  | .nd l (j + 1) b => adW c l (j + 1) b
  | .dg l b t => ((kL c).n 0 b, (kL c).x (ad (kL c) 4 l 0) t)
  | .fn ib i 0 b => ((kL c).n 0 ib, ad (kL c) 5 0 (1024 * i) ^^^ (kL c).n 14 b)
  | .fn ib i (j + 1) b => adF c ib i (j + 1) b
  | .fk ib r => ((kL c).n 0 ib, ad (kL c) 7 0 r.toNat)
def tl : Addr → List K | .ch _ _ i _ => [(tg i).1, (tg i).2] | _ => []
/-- the words of the call at T on the values M -/
def enc (T : Addr) (M : List (L K)) : List K := (hd c T).1 :: (hd c T).2 :: (flat M ++ tl T)
def dec (w : List K) : Addr := let a := (w.getD 0 0).toNat; let y := (w.getD 1 0).toNat % 2 ^ 32; let l := y / 16 % 1024; let r := y / 2 ^ 14; let b := low (nl S l) a; let ib := low S.hs.sum a
  match y % 16 with
  | 1 => .ch l b (untag (w.getD 5 0, w.getD 6 0)) r
  | 2 => if r = 0 then .lf l b else .nd l 0 b
  | 3 => .nd l r (low (nl S l - r) a)
  | 4 => .dg l b (ad (kL c) 4 l 0 ^^^ w.getD 1 0)
  | 5 => .fn ib (r / 1024) 0 (low S.a (r % 1024))
  | 6 => .fn ib (r / 1024) l (low (S.a - l) (r % 1024))
  | _ => .fk ib (r = 1)
variable (V : Addr → Dg) (Z : Sc → L K)
def cv : Ce → L K := Sum.elim (fun T => lo (V T)) Z
def ms (T : Addr) : List (L K) := (kids S T).map (cv V Z)
def gs (l : ℕ) (b : List Bool) : Option K := grind fun t => let y := slack S.v S.d (cut S.v (V (.dg l b t))); sumOk S.d y && win S.v S.d y 0 0 S.v
def dgt (l : ℕ) (b : List Bool) : ℕ → ℕ := digit (((gs S V l b).map fun t => slack S.v S.d (cut S.v (V (.dg l b t)))).getD Leaf.Z)
def hid : Ce → Prop
  | .inl (.ch l b i p) => dgt S V l b i < p ∧ p < 3
  | .inr (.st l b i) => dgt S V l b i < 3
  | .inr (.fs ..) => True
  | _ => False
def hit : Addr → Dg → Prop
  | .dg l b _, o => ∃ t, gs S V l b = some t ∧ cut S.v o = cut S.v (V (.dg l b t))
  | T, o => (T = top S → o = V T) ∧ lo o = lo (V T)
variable {c S V Z} (F : Fit S)
theorem hid_xc {l b i p} (h : p ≤ 3) : hid S V (xc l b i p) ↔ dgt S V l b i < p := by
  unfold xc; split
  · simp [hid, *]
  · obtain rfl : p = 3 := by omega
    rfl
theorem nl_succ {l} (h : l + 1 < S.hs.length) : nl S (l + 1) = nl S l + S.hs.getD (l + 1) 0 := by
  rw [nl, List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem nl_le (l) : nl S l ≤ S.hs.sum := ChainSigSet.take_le (S := S.toSet) _
/-- all that is used of the kids -/
theorem kid_cases {T x} (h : x ∈ kids S T) : (∀ T', x = .inl T' → rank S T' < rank S T) ∧ (Fit S → ok S T → okC S x) ∧
    ∀ V, hid S V x → (∃ l b i p, T = .ch l b i p ∧ x = xc l b i (p + 1)) ∨ ∃ ib i b, T = .fn ib i 0 b ∧ x = .inr (.fs ib i b) := by
  have en : ∀ {l b}, x ∈ endsA S l b → ∃ i < S.v, x = .inl (.ch l b i 0) := fun h => by simpa [endsA, eq_comm] using h
  rcases T with ⟨l, b, i, p⟩ | ⟨l, b⟩ | ⟨l, _ | j, b⟩ | ⟨l, b, t⟩ | ⟨ib, i, _ | j, b⟩ | ⟨ib, r⟩
  · cases List.mem_singleton.1 h
    refine ⟨fun _ e => ?_, fun _ o => ?_, fun _ _ => .inl ⟨_, _, _, _, rfl, rfl⟩⟩
    · unfold xc at e; split at e <;> cases e; simp only [rank]; omega
    · unfold xc; split <;> exact ⟨o.1, o.2.1, o.2.2.1, by omega⟩
  · obtain ⟨i, a, rfl⟩ := en (List.mem_of_mem_take h)
    exact ⟨by simp [rank], fun _ o => ⟨o.1, o.2, a, by omega⟩, by simp [hid]⟩
  · rcases List.mem_cons.1 h with rfl | h
    · exact ⟨by simp [rank], fun _ o => ⟨o.1, by simpa using o.2⟩, by simp [hid]⟩
    · obtain ⟨i, a, rfl⟩ := en (List.mem_of_mem_drop h)
      exact ⟨by simp [rank], fun _ o => ⟨o.1, by simpa using o.2, a, by omega⟩, by simp [hid]⟩
  · simp only [kids, duo, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨by simp [rank], fun _ o => ⟨o.1, by have := o.2; simp; omega⟩, by simp [hid]⟩
  · simp only [kids, duo] at h; split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl
    iterate 2 exact ⟨by simp [rank]; omega, fun _ o => o.2.1.trans (by rw [nl, ‹l + 1 = _›, List.take_length]), by simp [hid]⟩
    all_goals exact ⟨by simp [rank]; omega, fun F o => by have := o.1; have := o.2.1; have := F.h (l + 1) (by omega); exact ⟨by omega, by rw [nl_succ (by omega), List.length_cons]; omega⟩, by simp [hid]⟩
  · cases List.mem_singleton.1 h
    exact ⟨nofun, fun _ o => o, fun _ _ => .inr ⟨_, _, _, rfl, rfl⟩⟩
  · simp only [kids, duo, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨by simp [rank], fun _ o => ⟨o.1, o.2.1, by have := o.2.2; simp; omega⟩, by simp [hid]⟩
  · obtain ⟨u, a, h⟩ := List.mem_flatten.1 h
    obtain ⟨i, a', rfl⟩ := List.mem_map.1 (show u ∈ prsA S ib by split at a; exact List.mem_of_mem_drop a; exact List.mem_of_mem_take a)
    simp only [duo, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨by simp [rank], fun F o => ⟨o, List.mem_range.1 a', by have := F.a; simp; omega⟩, by simp [hid]⟩
theorem flat_len : ∀ M : List (L K), (flat M).length = 3 * M.length
  | [] => rfl
  | _ :: M => by have := flat_len M; simp only [flat, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *; omega
include F
theorem ok_top : ok S (top S) := by
  have := F.ne; cases e : S.hs with
  | nil => contradiction
  | cons => simp [ok, top, nl, e]
attribute [local irreducible] ad in
/-- One address a call, one chunk, no digest -/
theorem dec_enc {T M} (o : ok S T) (n : M.length = (kids S T).length) : dec c S (enc c T M) = T ∧ (enc c T M).length ≤ 120 ∧ ((enc c T M).getD 1 0).toNat % 2 ^ 32 % 16 ≠ 8 := by
  have := F.ix; have := F.v; have := F.n; have := F.a; have := F.k
  have b0 : ∀ {l b}, List.length b = nl S l → low (nl S l) ((kL c).n 0 b).toNat = b := fun {l _} e => low_n e (by have := nl_le (S := S) l; omega)
  have d : ∀ t j i (e : List Bool), t < 16 → j < 1024 → i < 256 → e.length ≤ 10 → let y := (ad (kL c) t j (1024 * i) ^^^ (kL c).n 14 e).toNat % 2 ^ 32
      y % 16 = t ∧ y / 16 % 1024 = j ∧ y / 2 ^ 14 / 1024 = i ∧ y / 2 ^ 14 % 1024 = LedgerRules.ChainCircuits.ofBits e := fun t j i e u v x w => by have := adx (c := c) u v x w; omega
  simp only [enc, List.length_cons, List.length_append, flat_len, n]
  rcases T with ⟨l, b, i, p⟩ | ⟨l, b⟩ | ⟨l, _ | j, b⟩ | ⟨l, b, t⟩ | ⟨ib, i, _ | j, b⟩ | ⟨ib, r⟩ <;> simp only [ok] at o <;> simp only [dec, hd, adW, adF, List.getD_cons_zero, List.getD_cons_succ]
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 n
    have e := adx (c := c) (t := 1) (l := l) (i := 0) (e := [p == 1, p == 2]) (by omega) (by omega) (by omega) (by simp)
    have f : 1024 * 0 + LedgerRules.ChainCircuits.ofBits [p == 1, p == 2] = p := by rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> rfl
    simp only [show ad (kL c) 1 l 0 = ad (kL c) 1 l (1024 * 0) from rfl, e, f, b0 o.2.1]
    exact ⟨congrArg (Addr.ch l b · p) (untag_tg (by omega)), by simp [kids, tl], by omega⟩
  · simp only [ady (c := c) (t := 2) (l := l) (r := 0) (by omega) (by omega) (by omega), b0 o.2]; simp [kids, tl]; omega
  · simp only [ady (c := c) (t := 2) (l := l) (r := 1) (by omega) (by omega) (by omega), b0 (show b.length = _ by simpa using o.2)]; simp [kids, tl, endsA]; omega
  · have := nl_le (S := S) l
    simp only [ady (c := c) (t := 3) (l := l) (r := j + 1) (by omega) (by omega) (by omega), low_n (c := c) (show b.length = nl S l - (j + 1) by omega) (by omega)]; simp [kids, tl, duo]
  · simp only [adc _ o.2.2, ady (c := c) (t := 4) (l := l) (r := 0) (by omega) (by omega) (by omega), b0 o.2.1]
    exact ⟨congrArg _ (ChainSigSet.xc ..), by simp only [kids, tl, duo]; split <;> simp, by omega⟩
  · simp only [d 5 0 i b (by omega) (by omega) (by omega) (by omega), low_n (c := c) o.1 (by omega), show S.a = b.length by omega, low_bits]; simp [kids, tl]
  · simp only [d 6 (j + 1) i b (by omega) (by omega) (by omega) (by omega), low_n (c := c) o.1 (by omega), show S.a - (j + 1) = b.length by omega, low_bits]; simp [kids, tl, duo]
  · simp only [ady (c := c) (t := 7) (l := 0) (r := r.toNat) (by omega) (by omega) (by cases r <;> decide), low_n (c := c) o (by omega)]
    cases r <;> simp [kids, tl, prsA, duo, List.length_flatten, ← List.map_take, ← List.map_drop, Function.comp_def] <;> omega
end QuantumVerifier
