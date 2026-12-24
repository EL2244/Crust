import Proof.Dsa.C.Base
/-! # spread -/
namespace PQ.Dsa.C
open NistP.Edge Math.Dsa

def mark (c : List UInt8) (o : Nat) : List UInt8 := c.set ((65536 - o) % 256) (if o > 256 then 255 else 1)

theorem length_marks {n : Nat} : ∀ (l : List Nat) (c : List UInt8), c.length = n → (l.foldl mark c).length = n
  | [], _, h => h
  | _ :: l, c, h => length_marks l _ (by rw [mark, List.length_set, h])

theorem neg32 {o : Nat} (h : o < 65536) : Op.eval .sub ⟨32, true, false⟩ 0 o = some ((4294967296 - o) % 4294967296) := by
  by_cases z : o = 0
  · subst z; rfl
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact Ar.sub_below (N := 4294967296) rfl rfl (by omega)

theorem spread_ran {P X} (hP : Program.Extends P plain) {m : Mem} {p r : Ptr} {τ : Nat} {d : List UInt8} (hτ : τ ≤ 64)
    (hp : m.room p 256 1 = true) (hr : m.ok r (2 * τ) 2 = true) (hd : m.Holds r d) (hl : d.length = 2 * τ)
    (ha : p.apart 256 r (2 * τ) = true) :
    Ran P X "spread" [.ptr p, .ptr r, .int τ] m .unset
      (m.write p (bytes (((List.range τ).map fun j => unle (slice d (2 * j) 2)).foldl mark (.replicate 256 0)))) := by
  have ha := Ly.apart_iff.1 ha
  edge_enter hP
  edge
  edge_loop (fun i : Nat => [(3, .int i)])
    (fun i : Nat => m.write p (bytes (((List.range i).map fun j => unle (slice d (2 * j) 2)).foldl mark (.replicate 256 0))))
    (fun i => i ≤ τ) (fun i => τ - i)
  · edge_again 0
    rfl
  edge_turn i hi
  generalize hc : ((List.range i).map fun j => unle (slice d (2 * j) 2)).foldl mark (.replicate 256 0) = c
  have len : c.length = 256 := hc ▸ length_marks _ _ (List.length_replicate ..)
  edge
  edge_split h0
  · have hb : unle (slice d (2 * i) 2) < 65536 := by
      have := unle_lt (slice d (2 * i) 2); rwa [length_slice_le (by omega)] at this
    edge
    refine Opt.intro (neg32 hb) ?_
    edge
    edge_again (i + 1)
    have e : (4294967296 - unle (slice d (2 * i) 2)) % 4294967296 &&& 255 = (65536 - unle (slice d (2 * i) 2)) % 256 := by
      rw [show 255 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [List.range_succ, List.map_append, List.foldl_append, hc, e, splice_one (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, mark]
    split <;> rfl
  · edge
    rw [← hc, show i = τ by omega]

/-- A byte as a signed integer. -/
def signed (x : UInt8) : Int := if 256 ≤ 2 * x.toNat then (x.toNat : Int) - 256 else x.toNat

theorem small_cooked (l : List UInt8) {k : Nat} (hk : k < 256) : (small (cooked l)).at k = signed (l.getD k 0) := by
  rw [small, at_poly _ hk, field, Lanes.bits, ← unle_raw, raw_cooked, Nat.shiftRight_eq_div_pow, Nat.pow_mul, show 2 ^ 8 = 256 from rfl, unle_byte]
  simp [signed]

theorem marks_at {k : Nat} (hk : k < 256) (os : List Nat) : (∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) → (os.map fun o => (512 - o) % 256).Nodup →
    signed ((os.foldl mark (.replicate 256 0)).getD k 0) = (os.map (termAt · k)).sum := by
  induction os using List.reverseRecOn with
  | nil => intro _ _; rw [List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hk]; rfl
  | append_singleton os o ih =>
    intro r nd
    have ro := r o (by simp)
    rw [List.map_append, List.nodup_append] at nd
    have ih := ih (fun x hx => r x (by simp [hx])) nd.1
    have len := length_marks os _ (List.length_replicate (n := 256) (a := (0 : UInt8)))
    rw [List.foldl_append, List.map_append, List.sum_append, List.foldl_cons, List.foldl_nil, mark, List.getD_eq_getElem?_getD, List.getElem?_set]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases e : (65536 - o) % 256 = k
    · have z : (os.map (termAt · k)).sum = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := nd.2.2 _ (List.mem_map_of_mem hy) ((512 - o) % 256) (by simp)
        have := r y (by simp [hy])
        rw [termAt, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [ite_eq_left e, ite_eq_left (by omega), z, termAt]
      by_cases c : o > 256
      · rw [ite_eq_left c, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right c, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right e, ← List.getD_eq_getElem?_getD, ih, termAt, ite_eq_right (by omega), ite_eq_right (by omega), Int.add_zero]

theorem offsets_raw (τ : Nat) (i : Bytes) : offsetsOf τ i = (List.range τ).map fun j => unle (slice (raw i) (2 * j) 2) :=
  List.map_congr_left fun j _ => by
    rw [field, Lanes.bits, unle_slice, unle_raw, Nat.shiftRight_eq_div_pow, show 16 * j = 8 * (2 * j) by omega, Nat.pow_mul]
    rfl

theorem spread_serves {P X Λ} (hP : Program.Extends P plain) {T s τ} (hτ : τ ≤ 64) (g : Sig) (like : Like (spreadC T s τ).sig g) :
    
    Serves P X Λ "spread" { spreadC T s τ with sig := g } ∧ Steady P X Λ "spread" { spreadC T s τ with sig := g } :=
  steady (cs := [τ]) (status := false) hP (like_params like (by simp [spreadC, sig, Param.output, Param.input, Param.free])) like.1 (fun _ => rfl) fun m p r i hp hr hd hl ha _ =>
    ⟨cooked (((List.range τ).map fun j => unle (slice (raw i) (2 * j) 2)).foldl mark (.replicate 256 0)), 0, by rw [length_cooked]; exact length_marks _ _ (List.length_replicate ..), by decide,
      by rw [raw_cooked]; exact spread_ran (.refl _) hτ hp hr hd (by simp [hl]) ha, fun h1 h2 => poly_ext fun k hk => by
        rw [List.getElem!_cons_zero, small_cooked _ hk, ← offsets_raw, ofOffsets, at_poly _ hk]; exact marks_at hk _ h1 h2⟩

end PQ.Dsa.C
