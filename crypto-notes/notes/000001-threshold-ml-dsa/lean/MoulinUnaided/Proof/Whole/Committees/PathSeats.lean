import MoulinUnaided.Proof.Whole.Committees.PathTake
open MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise (Given Keyed Kem)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Host Notes peers)
open MoulinUnaided.Whole.DigestLayer (chained)
open MoulinUnaided.Whole.SeedLayer (place)
open MoulinUnaided.Whole.KeyStore (Covered)
open MoulinUnaided.Whole.Parts.Shapes (Shaped)
variable {G : Setup} {k : Kit G} {ρ : ℕ} {j : Party G} {e : Given (eng G)} {p : Public k.N} {b : Bytes} {r : Committee}

theorem lead_mem {P : Finset (Party G)} {h} (e : lead P = some h) : h ∈ P \ G.C := (mem_sort _).1 (List.mem_of_mem_head? e)
theorem lead_some (hj : j ∈ G.on ρ \ G.C) : ∃ h, lead (G.on ρ) = some h := by
  unfold lead
  rcases e : (G.on ρ \ G.C).sort (· ≤ ·) with _ | ⟨u, l⟩
  · exact absurd ((mem_sort (· ≤ ·)).2 hj) (by rw [e]; simp)
  · exact ⟨u, rfl⟩
theorem spot_val (ok : G.Ok) {h} (e : lead (G.on ρ) = some h) : (spot G ρ).val = G.point h - 1 := by
  have := ok.1 h
  rw [spot, e, Option.elim_some, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem covered (ok : G.Ok) (hj : j ∈ G.on ρ \ G.C) (m c) {l} (hl : (every G m c).route 0 ρ = some l) :
    KeyStore.Covered (G := eng G) ((every G m c).D l) false ρ := by
  obtain ⟨h, e⟩ := lead_some hj
  have at' (i : Party G) : (place (G := eng G) false i).val = G.point i - 1 := by
    have := ok.1 i
    exact (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt (show G.point i - 1 + 0 < 256 by omega))
  have gap : (((Fin.ofNat 128 l).castLE (by decide) : Fin 256) : ℕ) = G.point h - 1 := by
    cases hl
    have := (spot G ρ).2
    rw [Fin.val_castLE, Fin.val_ofNat, ← spot_val ok e]
    show (128 * _ + _) % 128 = _
    omega
  obtain ⟨h1, h2⟩ := mem_sdiff.1 (lead_mem e)
  refine ⟨fun i hi => mem_erase.2 ⟨fun c => ?_, mem_univ _⟩, fun _ u hu hD => (mem_erase.1 hD).1 ?_⟩
  · have := (at' i).symm.trans ((congrArg Fin.val c).trans gap)
    have := ok.1 i; have := ok.1 h
    exact h2 ((ok.2 ρ).1.injOn (mem_inter.1 hi).1 h1 (by omega) ▸ (mem_inter.1 hi).2)
  · cases Option.mem_unique hu (show h ∈ lead (G.on ρ) from e)
    exact Fin.ext ((at' _).trans gap.symm)

theorem mem_shape {H : Type} {p : H → Bytes} {i} : i ∈ (r.shape p).C ↔ i < r.size ∧ r.keys.getD i [] ∉ Set.range p := by
  unfold Committee.shape
  rw [mem_filter, mem_range]
theorem read_keys {w : ℕ} (h : readCommittee w b = some r) : r.keys.length = r.size ∧ r.keys.Nodup := by
  match b, h with
  | t :: n :: mark :: rest, h =>
    simp only [readCommittee, Option.bind_eq_some_iff] at h
    obtain ⟨c, -, h⟩ := h
    split_ifs at h with hc
    cases h
    exact ⟨by simp, hc.2.2.2.2.2⟩
def hosts (p : Public k.N) (ρ : ℕ) (keys : List Bytes) (j : Party G) : Option (Host k.N) :=
  if j ∈ G.on ρ \ G.C then (List.finRange k.N.count).find? (p · = keys.getD (G.point j - 1) []) else none
section
variable (pass : Passes k p b r) (sh : Shaped G ρ (r.shape p))
include pass sh
theorem listed_at {i} (hi : i ∈ G.on ρ) : 1 ≤ G.point i ∧ ∃ h : G.point i - 1 < r.keys.length,
    r.keys.getD (G.point i - 1) [] = r.keys[G.point i - 1] := by
  have : 1 ≤ G.point i ∧ G.point i ≤ r.size := mem_Icc.1 (sh.2.2.1.le (mem_image_of_mem _ hi))
  have len := (read_keys pass.1).1
  exact ⟨this.1, by omega, List.getD_eq_getElem _ _ (by omega)⟩
theorem hosted {i} (hi : i ∈ G.on ρ \ G.C) : ∃ c ∈ hosts p ρ r.keys i, p c = r.keys.getD (G.point i - 1) [] := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
  obtain ⟨-, lt, -⟩ := listed_at pass sh h1
  rw [hosts, if_pos hi]
  refine found p (by_contra fun c => h2 ((sh.2.2.2 i h1).2 (mem_shape.2 ⟨?_, c⟩)))
  exact (read_keys pass.1).1 ▸ lt
theorem passes_key {i} (hi : i ∈ G.on ρ) : k.K.key (r.keys.getD (G.point i - 1) []) := by
  obtain ⟨-, lt, e⟩ := listed_at pass sh hi
  exact pass.2.2 _ (e ▸ List.getElem_mem lt)
theorem apart (ok : G.Ok) {i i' d} (hi : i ∈ G.on ρ \ G.C) (hi' : i' ∈ G.on ρ \ G.C) (e : hosts p ρ r.keys i = some d)
    (e' : hosts p ρ r.keys i' = some d) : i = i' := by
  obtain ⟨c, hc, pc⟩ := hosted pass sh hi
  obtain ⟨c', hc', pc'⟩ := hosted pass sh hi'
  cases Option.mem_unique hc e
  cases Option.mem_unique hc' e'
  obtain ⟨a, lt, x⟩ := listed_at pass sh (mem_sdiff.1 hi).1
  obtain ⟨a', lt', x'⟩ := listed_at pass sh (mem_sdiff.1 hi').1
  have := ((read_keys pass.1).2.getElem_inj_iff (hi := lt) (hj := lt')).1 (x.symm.trans (pc.symm.trans (pc'.trans x')))
  exact (ok.2 ρ).1.injOn (mem_sdiff.1 hi).1 (mem_sdiff.1 hi').1 (by omega)
end
theorem facts (room : Room k) (pass : Passes k p b r) : let ρ := k.number (k.index b) (r.shape p)
    Shaped G ρ (r.shape p) ∧ (make (G := G) ρ).Ok ∧ ∀ key : Party G → Bytes,
      (∀ i ∈ G.on ρ ∩ G.C, key i = r.keys.getD (G.point i - 1) []) → Listed [(ρ, r.keys)] (make ρ) (0, 0) key := by
  have sh := room.2.1.1.2.2.1.1 _ (room.2.1.1.2.2.2.1 _ (by rw [pass.1]; rfl)) _ pass.2.1
  refine ⟨sh, ⟨?_, trivial⟩, fun key he => ⟨rfl, fun i hi => ?_⟩⟩
  · rintro _ ⟨⟩
    exact (sh.1.le.trans pass.2.1.2.1).trans (sh.counts (room.1.2 _).1).1.ge
  · have hi : i ∈ G.on _ := union_self (G.on _) ▸ hi
    exact ⟨_, by rw [(mem_filter.1 hi).2]; exact List.lookup_cons_self, fun hc => he i (mem_inter.2 ⟨hi, hc⟩)⟩

abbrev toy : Kem :=
  ⟨fun w => ([if w 0 = 0 then 0 else if w 1 = 0 then 1 else 2], []), fun _ m => ([], m), fun _ _ => 0, fun _ => True, fun _ => True⟩
theorem readied : ∃ (G : Setup) (k : Kit G), Room k ∧ 1 ≤ G.R ∧ 3 ≤ k.nb ∧ 3 ≤ k.N.cap ∧ k.K = toy ∧ ∀ u < 3,
    ∃ (w : Host k.N → Wide) (b : Bytes) (r : Committee), let p : Public k.N := fun a => (k.K.gen (w a)).1
    Passes k p b r ∧ r.t = 3 ∧ r.size = 3 ∧ #(r.shape p).C = u ∧ (u = 2 → r.shape p = middle) := by
  obtain ⟨G, k, ok, hc, hk, -, h1, h2, h3, h4, h6, -⟩ := fits ⟨1, 1, 1, 1, 1⟩ 3 3 3 1 toy
    (fun _ _ => Classical.arbitrary _) (fun _ _ => []) fun _ => 0
  refine ⟨G, k, ⟨ok, hk, by omega, hc.2.2.2.2.ge, by omega⟩, hc.1.ge, h1.ge, h3.ge, h6, fun u hu => ?_⟩
  let w (a : Host k.N) : Wide := fun i => if i.val < a.val then 1 else 0
  let p : Public k.N := fun a => (k.K.gen (w a)).1
  have clean (x : Fin 256) : [x] ∈ Set.range p ↔ x.val < 3 := by
    refine ⟨?_, fun hx => ⟨⟨x, by omega⟩, ?_⟩⟩
    · rintro ⟨a, e⟩
      simp only [p, h6, List.cons.injEq, and_true] at e
      split_ifs at e <;> subst e <;> decide
    · obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      all_goals simp [p, h6, w]
  have each (x y : Fin 256) (C : Finset ℕ) (hd : [[x], [1], [y]].Nodup) (hC : #C < 3 ∧ C ⊆ range 3)
      (e : ∀ i < 3, i ∈ C ↔ 3 ≤ ([x, 1, y].getD i 0).val) : Passes k p (trio [x] [1] [y]) ⟨3, 3, .c32, [[x], [1], [y]]⟩ ∧
      Committee.shape ⟨3, 3, .c32, [[x], [1], [y]]⟩ p = ⟨3, 3, .c32, C⟩ := by
    have sh : Committee.shape ⟨3, 3, .c32, [[x], [1], [y]]⟩ p = ⟨3, 3, .c32, C⟩ := by
      refine congrArg (Parts.Shapes.Shape.mk 3 3 .c32) (Finset.ext fun i => (mem_shape (r := ⟨3, 3, .c32, _⟩)).trans ?_)
      refine ⟨fun ⟨(hi : i < 3), h⟩ => (e i hi).2 ?_, fun hi => ?_⟩
      · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        all_goals exact not_lt.1 (mt (clean _).2 h)
      · have lt := mem_range.1 (hC.2 hi)
        have := (e i lt).1 hi
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        all_goals exact ⟨lt, fun h => not_lt.2 this ((clean _).1 h)⟩
    exact ⟨⟨read_trio h4.symm h4.symm h4.symm hd, sh ▸ ⟨show 2 ≤ 3 by decide, le_rfl, show 3 ≤ 128 by decide, show 3 ≤ most .c32 by decide, hC.2, hC.1⟩, by simp [h6]⟩, sh⟩
  obtain rfl | rfl | rfl : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  · have := each 0 2 ∅ (by decide) (by decide) (by decide)
    exact ⟨w, _, _, this.1, rfl, rfl, by rw [this.2]; rfl, nofun⟩
  · have := each 0 9 {2} (by decide) (by decide) (by decide)
    exact ⟨w, _, _, this.1, rfl, rfl, by rw [this.2]; rfl, nofun⟩
  · have := each 8 9 {0, 2} (by decide) (by decide) (by decide)
    exact ⟨w, _, _, this.1, rfl, rfl, by rw [this.2]; rfl, fun _ => this.2⟩
end MoulinUnaided.Whole.Committees.Wit
