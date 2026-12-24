import NistP.GoSmall.Seam.Glue
import NistP.GoSmall.Seam.Tidy
import Isa.AbiLemmas
import NistP.GoSmall.Asm.Lemmas
/-! # Bytes on the processor, and what units are given -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link

theorem seen_some {m : Isa.Core.Mem} {a : At} {b} (h : seen m a = some b) : a.1 = 0 ∧ a.2 < 2 ^ 64 ∧ m (.ofNat 64 a.2) = b.toBitVec := by
  unfold seen at h; split at h
  · cases h; exact ⟨‹_ ∧ _›.1, ‹_ ∧ _›.2, rfl⟩
  · cases h

theorem peek_seen (m : Isa.Core.Mem) : ∀ (u a : ℕ), a + u ≤ 2 ^ 64 → peek (seen m) (0, a) u = m.readNat (.ofNat 64 a) u
  | 0, _, _ => rfl
  | u + 1, a, h => by
    rw [peek, Isa.Core.Mem.readNat, At.plus, peek_seen m u (a + 1) (by omega), seen, if_pos ⟨rfl, by omega⟩, BitVec.ofNat_add]; rfl

theorem peek_lies {μ : Bytes'} : ∀ (u : ℕ) (a : At) (x : ℕ), (∀ j < u, μ (a.plus j) = some (.ofNat (x >>> (8 * j)))) → peek μ a u = x % 256 ^ u
  | 0, _, _, _ => by simp [peek, Nat.mod_one]
  | u + 1, a, x, h => by
    have z := h 0 (by omega)
    rw [peek, peek_lies u (a.plus 1) (x >>> 8) fun j hj => by
      have := h (j + 1) (by omega); rw [← Nat.shiftRight_add, show 8 + 8 * j = 8 * (j + 1) by ring, ← this]; simp [At.plus, Nat.add_assoc, Nat.add_comm 1]]
    rw [show a.plus 0 = a from rfl] at z
    rw [z, Nat.pow_succ', Nat.mod_mul, Nat.shiftRight_eq_div_pow x 8]; simp

/-- Element i of what lies at a. -/
theorem Lies.read {m : Isa.Core.Mem} {a : At} {u l i x} (h : Lies (seen m) a u l) (e : l[i]? = some x) (hu : 0 < u) :
    a.1 = 0 ∧ a.2 + u * i + u ≤ 2 ^ 64 ∧ m.readNat (.ofNat 64 (a.2 + u * i)) u = x % 256 ^ u := by
  have last := seen_some (h i x e (u - 1) (by omega))
  simp only [At.plus] at last
  have b : a.2 + u * i + u ≤ 2 ^ 64 := by omega
  refine ⟨last.1, b, ?_⟩
  rw [← peek_seen m u _ b]
  refine peek_lies u _ x fun j hj => ?_
  rw [← h i x e j hj]; simp [At.plus, last.1, Nat.add_assoc]

theorem word_nat (m : Isa.Core.Mem) (a i : ℕ) : Asm.word m (.ofNat 64 a) i = .ofNat 64 (m.readNat (.ofNat 64 (a + 8 * i)) 8) := by
  simp [Asm.word, Isa.Core.Mem.word, BitVec.ofNat_add]

theorem Lies.word {m : Isa.Core.Mem} {a : At} {l i x} (h : Lies (seen m) a 8 l) (e : l[i]? = some x) : Asm.word m (.ofNat 64 a.2) i = .ofNat 64 x := by
  rw [word_nat, (h.read e (by omega)).2.2]; exact BitVec.eq_of_toNat_eq (by simp)

/-- Parameter by parameter. -/
def giveAll (k : Call) : List T → List Trace.Arg → Option (List Given)
  | [], r => if r = [] then some [] else none
  | t :: ts, r => (give true k t t r).bind fun x => (giveAll k ts x.2).map (x.1 :: ·)

theorem giveAll_length {k} : ∀ {ts r gs}, giveAll k ts r = some gs → gs.length = ts.length
  | [], r, gs, h => by unfold giveAll at h; split at h <;> cases h; rfl
  | t :: ts, r, gs, h => by
    simp only [giveAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, -, y, e, rfl⟩ := h
    simp [giveAll_length e]

theorem hand_unit {P p k s n} (w : p.written = []) (r0 : p.result = "") (o : p.over = none) (c : s.code = true) : ∀ {ts i r gs}, (∀ j t, ts[j]? = some t → s.params[i + j]? = some t) → giveAll k ts r = some gs →
    hand P p k s ((ts.zipIdx i).map fun x => (Form.param x.2 x.1, x.2)) r n = some ((gs.zipIdx i).map fun x => (x.2, x.1), n)
  | [], i, r, gs, _, h => by unfold giveAll at h; split at h <;> cases h; simp [hand, *]
  | t :: ts, i, r, gs, q, h => by
    simp only [giveAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, e, y, e', rfl⟩ := h
    have := hand_unit (P := P) (n := n) w r0 o c (i := i + 1) (fun j t hj => by rw [Nat.add_assoc, Nat.add_comm 1]; exact q (j + 1) t hj) e'
    simp [hand, show s.params[i]? = some t from q 0 t rfl, w, r0, c, e, this]

theorem lookup_idx {α} : ∀ (l : List α) (i j : ℕ), ((l.zipIdx i).map fun x => (x.2, x.1)).lookup (i + j) = l[j]?
  | [], _, _ => rfl
  | a :: l, i, 0 => by simp
  | a :: l, i, j + 1 => by
    have := lookup_idx l (i + 1) j
    rw [List.zipIdx_cons, List.map_cons, List.lookup_cons, show (i + (j + 1) == i) = false by simp, show i + (j + 1) = i + 1 + j by omega]; exact this
theorem mapM_get {α} : ∀ (l : List α), (List.range l.length).mapM (l[·]?) = some l
  | [] => rfl
  | a :: l => by rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]; simp [Function.comp_def, mapM_get l]

theorem bind_unit {c P d p k gs} (b : d.body = .none) (r : d.receiver = []) (z : d.results = []) (n : d.name = k.name) (w : p.written = []) (r0 : p.result = "") (o : p.over = none) (k0 : k.count = 0)
    (h : giveAll k (d.params.map (·.2)) k.args = some gs) : bind c P d none p k = some (gs, none) := by
  have s : site P d none k.name = some ⟨d.params.map (·.2), ((d.params.map (·.2)).zipIdx.map fun x => Form.param x.2 x.1), none, false, true⟩ := by
    simp [site, r, z, n, b, Words.hidden, List.zipIdx_map, Function.comp_def]
  have f : ((d.params.map (·.2)).zipIdx.map fun x => Form.param x.2 x.1).zipIdx = (d.params.map (·.2)).zipIdx.map fun x => (Form.param x.2 x.1, x.2) :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  have g := hand_unit (P := P) (n := k.first) (s := ⟨d.params.map (·.2), ((d.params.map (·.2)).zipIdx.map fun x => Form.param x.2 x.1), none, false, true⟩) w r0 o rfl (i := 0) (fun j t e => by simpa using e) h
  have l := giveAll_length h
  have m := mapM_get gs
  rw [← show (fun j => (gs.zipIdx.map fun x => (x.2, x.1)).lookup j) = (gs[·]?) from funext fun j => by simpa using lookup_idx gs 0 j, l] at m
  simp only [bind, s, Option.bind_eq_bind, Option.bind_some, f, g]
  simp [guard, r0, k0, l, List.filterMap_map, Function.comp_def] at m ⊢
  simp [m]

end NistP.GoSmall.Seam
