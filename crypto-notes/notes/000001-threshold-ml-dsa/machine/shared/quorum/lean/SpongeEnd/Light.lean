import SpongeEnd.Count
import SpongeEnd.Red
import Sponge.FullSpendC
import SpongeEnd.Sound
import MoulinBinary.Facts
/-! Static facts on the program in which ML-KEM asks oracles. -/
namespace Threshold.Moulin.Perm
open Lang Processor Sponge Sponge.Full KCode.Ora On

theorem told_asks (c : Stmt) : told (asks c) = told c := by
  induction c with
  | seq a b iha ihb => simp only [asks, told, iha, ihb]
  | ite c a b iha ihb => simp only [asks, told, iha, ihb]
  | «for» i lo hi b ih => simp only [asks, told, ih]
  | call g b res x args arrs ih => rw [asks]; split <;> rfl
  | _ => rfl
theorem light_of {p : Lang.Proc} (k : light p = true) : p.head.name ≠ "kem_sha" ∧ p.head.params.length = 6 ∧
    ∃ x y, spent5 (p.head.sizes sizes) p.body = some (x, y) ∧ x + y * (2 ^ 31 / 136) ≤ 2 ^ 33 := by
  simp only [light, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨a, b⟩, y, c, d⟩ := k
  exact ⟨a, b, y.1, y.2, c, d⟩
theorem shas {p : Lang.Proc} (h : p ∈ Small.srcMoulin.E.map (·.2)) : p.body.Shas := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact Small.shas_of Small.MoulinSrc.ok Small.MoulinSrc.sha fun q m => (Small.MoulinSrc.ok.calls x (List.mem_append_left _ hx) q m).2
/-- What the join asks of the released text. -/
structure Light (code : Entry → Lang.Proc) : Prop where
  tidy : Tidy code
  count : ∀ e, light (code e) = true
  shas : ∀ e, (code e).body.Shas
theorem entry_ok : Light JCode.entry := ⟨tidy, entry_light, fun e => shas (entry_mem e)⟩
theorem under_sizes {n m : Nat} {a b c d x y : Bytes} (h : Upto n a ∧ Upto n b ∧ Upto n c ∧ Upto m d ∧ Upto m x ∧ Upto n y) (hn : n ≤ m) :
    (∀ v ∈ [a, b, c, d, x, y], Upto m v) ∧
    ∀ j v, [a, b, c, d, x, y][j]? = some v → v.length ≤ ([none, none, none, some m, some m, none].getD j none).getD n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by simp only [List.forall_mem_cons]; exact ⟨h1.mono hn, h2.mono hn, h3.mono hn, h4, h5, h6.mono hn, nofun⟩, fun j v k => ?_⟩
  match j, k with
  | 0, k | 1, k | 2, k | 3, k | 4, k | 5, k => cases k; exact And.left ‹Upto _ _›
  | j + 6, k => cases k
theorem words_of {ins : List Bytes} (h : ∀ v ∈ ins, Upto (2 ^ 32) v) : ∀ v ∈ ins, v.length < 2 ^ 64 ∧ IsBytes v :=
  fun v hv => ⟨by have := (h v hv).1; omega, (h v hv).2⟩
variable {code : Entry → Lang.Proc} (L : Light code)
include L
theorem Light.eq (e : Entry) : asking (code e) = { code e with body := asks (code e).body } := if_neg (light_of (L.count e)).1
theorem Light.formed (e : Entry) : Formed (code e) :=
  ⟨(L.tidy.head e).1, (L.tidy.head e).2.1, by rw [(light_of (L.count e)).2.1]; decide, (L.tidy.body e).1⟩
theorem Light.asking : Tidy fun e => asking (code e) := by
  refine ⟨fun e => by rw [L.eq]; exact L.tidy.head e, fun e => ?_⟩
  obtain ⟨⟨sc, a⟩, b⟩ := L.tidy.body e
  rw [L.eq]
  exact ⟨⟨sc, Small.asks_wf _ (L.shas e) a⟩, (told_asks _).trans b⟩
variable (O : Oracle) (e : Entry)
theorem Light.few {ins : List Bytes} (h : ∀ v ∈ ins, Upto (2 ^ 32) v) : Few (trace O (KCode.Ora.asking (code e)) ins) := by
  obtain ⟨n, six, _, _, c, -⟩ := light_of (L.count e)
  by_cases l : ins.length = 6
  · match ins, l, h with
    | [_, _, _, _, _, _], _, h =>
      simp only [List.forall_mem_cons] at h
      have k := under_sizes ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩ (Nat.le_refl _)
      exact few_static n (words_of k.1) O c rfl k.2 (L.formed e)
  · rw [trace_of_not_fits O _ ins (by rw [L.eq]; simp [Head.fits, six, l])]
    exact few_one nofun
/-- The calls of the permutation that a call needs. -/
theorem Light.spends {a b c d x y : Bytes} (l : Nat)
    (h : Upto (2 ^ 31) a ∧ Upto (2 ^ 31) b ∧ Upto (2 ^ 31) c ∧ Upto (2 ^ 32) d ∧ Upto (2 ^ 32) x ∧ Upto (2 ^ 31) y) :
    Five.Spends (Five.Upto (depth l)) O (· = trace O (text code e) [a, b, c, d, x, y]) ((text code e).events [a, b, c, d, x, y]) [] (2 ^ 33) := by
  obtain ⟨n, six, _, _, s, le⟩ := light_of (L.count e)
  have k := under_sizes h (by omega)
  exact (events_static5 n (words_of k.1) O s rfl k.2 (formed_opened (L.formed e) six) (Nat.le_refl _) (Nat.le_add_right ..)).mono le fun _ z => z
omit L
/-- **On strings of at most 2^32 bytes, the premise Few of InPlaceOn holds.** -/
theorem few (ins : List Bytes) (h : ∀ v ∈ ins, v.length ≤ 2 ^ 32 ∧ ∀ z ∈ v, z < 256) : Few (trace O (asking (JCode.entry e)) ins) :=
  entry_ok.few O e h
end Threshold.Moulin.Perm
