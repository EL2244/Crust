import Refine.Freshet.Proof.Bridge.Points
/-! # The rows of an honest dealing -/
noncomputable section
namespace Refine.Freshet.Prepare.Sharing
open Common Rust Classical Spec Polynomial _root_.Freshet Finset
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length unpack_pack)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok)
open Refine.RangeKeys.Spec (Vals cut zeros inner lagrange points blend seedBytes pack packedLen addVals subVals)
variable {O : Oracles} {g : Group} {sh : Shape}

section
variable {α : Type} {n m : ℕ} {f : ℕ → List α}
theorem flat_length (h : ∀ a < n, (f a).length = m) : ((List.range n).flatMap f).length = m * n := by
  rw [flatMap_range, flatten_length _ fun a : Fin n => h a a.isLt]
theorem flat_get [Inhabited α] (h : ∀ a < n, (f a).length = m) {a k : ℕ} (ha : a < n) (hk : k < m) :
    ((List.range n).flatMap f)[m * a + k]! = (f a)[k]! := by
  rw [flatMap_range]; exact flatten_get _ (fun a : Fin n => h a a.isLt) ⟨a, ha⟩ hk
theorem flat_cut [Inhabited α] (h : ∀ a < n, (f a).length = m) {a : ℕ} (ha : a < n) : cut ((List.range n).flatMap f) (m * a) m = f a := by
  rw [flatMap_range]; exact cut_flatten _ (fun a : Fin n => h a a.isLt) ⟨a, ha⟩
end
theorem valsG_length (lab : String) (x : Bytes) (a n : ℕ) : (valsG O lab x a n).length = n := by simp [valsG]
theorem bytesG_length (lab : String) (x : Bytes) (n : ℕ) : (bytesG O lab x n).length = n := by simp [bytesG]
theorem stream_length (sid : Bytes) (i l : ℕ) (k : Bytes) (n : ℕ) : (stream O sid i l k n).length = n := valsG_length ..
theorem lot_lengths (sid : Bytes) (i a : ℕ) (σ : Bytes) :
    (form O g sh sid i a σ).vals.length = 17 ∧ (form O g sh sid i a σ).digest.length = 64 := by
  unfold form
  split
  · exact ⟨valsG_length .., List.length_ofFn⟩
  · exact ⟨valsG_length .., List.length_replicate⟩
theorem atSlot_length (t : Lot) (s : Setting) (u : ℕ) : (t.atSlot s u).length = s.width := by
  rw [Lot.atSlot, List.length_map, List.length_range]

theorem foldl_addStream (v : ℕ → Vals) (S : List ℕ) (d : Dealing) (h : 0 < d.low.length) :
    S.foldl (fun d l => d.addStream (v l)) d = ⟨d.low ++ S.map fun l => (v l).take d.low[0]!.length,
      d.high ++ S.map fun l => (v l).drop d.low[0]!.length, d.digests, d.back⟩ := by
  induction S generalizing d with
  | nil => simp
  | cons a S ih =>
    have e : (d.addStream (v a)).low[0]! = d.low[0]! := by rw [Dealing.addStream, append_get!, if_pos h]
    rw [List.foldl_cons, ih _ (by simp [Dealing.addStream]), e]
    simp [Dealing.addStream]

/-- The form of the rows that a dealer draws: their sizes, the lots at the slots and the streams of the followers. -/
structure Shared (O : Oracles) (g : Group) (s : Session) (secrets : List Bytes) (d : Dealing) : Prop where
  lowLen : d.low.length = g.s.f + 1
  highLen : d.high.length = g.s.degree + 1
  lowRow : ∀ j < g.s.f + 1, d.low[j]!.length = s.shape.low g
  highRow : ∀ j < g.s.degree + 1, d.high[j]!.length = s.shape.high g
  digests : d.digests.length = 64 * s.shape.keyLots
  slots : ∀ u < g.s.slots, ∀ b < s.shape.lots g, ∀ k < g.s.width, (d.high[u]!)[g.s.width * b + k]! =
    ((form O g s.shape s.sid s.me b (seedBytes (cut d.low[0]! (17 * b) 17))).atSlot g.s u)[k]!
  streams : ∀ j < g.s.f, d.low[j + 1]! ++ d.high[g.s.slots + j]! = stream O s.sid s.me (g.followers s.me)[j]!
    secrets[(g.followers s.me)[j]! - 1]! (s.shape.low g + s.shape.high g)

theorem shared_new (hs : g.s.Ok) (s : Session) (secrets : List Bytes) {fresh : Vals} (hf : fresh.length = s.shape.fresh g) :
    Shared O g s secrets ((g.followers s.me).foldl (fun d l => d.addStream (stream O s.sid s.me l secrets[l - 1]!
      (s.shape.low g + s.shape.high g))) (Dealing.new O g s.shape s.sid s.me fresh)) := by
  obtain ⟨fl, -, -⟩ := followers_facts hs s.me
  obtain ⟨-, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
  generalize e : Dealing.new O g s.shape s.sid s.me fresh = d
  have sizes : s.shape.fresh g = s.shape.openingsAt g + (s.shape.low g - s.shape.masterAt g) + 10 * g.s.slots ∧
      s.shape.low g = s.shape.openingsAt g + 17 * s.shape.keyLots + (s.shape.low g - s.shape.masterAt g) ∧
      s.shape.openingsAt g = 17 * s.shape.lots g := by
    refine ⟨?_, ?_, rfl⟩ <;> simp only [Shape.fresh, Shape.low, Shape.locksAt, Shape.masterAt, Shape.openingsAt] <;> omega
  have l1 : d.low.length = 1 := by rw [← e]; rfl
  have l0 : d.low[0]!.length = s.shape.low g := by
    rw [← e, Dealing.new, List.getElem!_cons_zero, List.length_append, List.length_append,
      flat_length fun _ _ => (lot_lengths ..).1, List.length_take, cut_length]
    omega
  have h1 : d.high.length = g.s.slots := by rw [← e, Dealing.new, List.length_map, List.length_range]
  have seeds : ∀ b < s.shape.lots g, cut d.low[0]! (17 * b) 17 = cut fresh (17 * b) 17 := fun b hb => by
    refine list_ext! (by rw [cut_length, cut_length]; omega) fun k hk => ?_
    have hk : k < 17 := by rw [cut_length] at hk; omega
    rw [cut_get _ _ _ _ hk, cut_get _ _ _ _ hk, ← e, Dealing.new, List.getElem!_cons_zero, List.append_assoc, append_get!,
      if_pos (by rw [List.length_take]; omega), take_get! _ _ _ (by omega)]
  have first : ∀ {A B : List Vals} {j}, j < A.length → (A ++ B)[j]! = A[j]! := fun h => by rw [append_get!, if_pos h]
  have later : ∀ (A : List Vals) (f : ℕ → Vals) (m j : ℕ), j < g.s.f → m = A.length + j →
      (A ++ (g.followers s.me).map f)[m]! = f (g.followers s.me)[j]! := fun A f m j h e => by
    rw [e, append_get!, if_neg (by omega), Nat.add_sub_cancel_left]
    simp [fl, h]
  rw [foldl_addStream _ _ _ (by omega), l0]
  refine ⟨by simp [l1, fl, add_comm], by simp [h1, fl]; omega, fun j hj => ?_, fun j hj => ?_, ?_, fun u hu b hb k hk => ?_, fun j hj => ?_⟩
  · rcases j with _ | j
    · rw [first (by omega), l0]
    · rw [later _ _ _ j (by omega) (by omega), List.length_take, stream_length]; omega
  · by_cases c : j < g.s.slots
    · rw [first (by omega), ← e, Dealing.new, range_map_get _ c, List.length_append, flat_length fun _ _ => atSlot_length ..,
        cut_length, Shape.high]
      omega
    · rw [later _ _ _ (j - g.s.slots) (by omega) (by omega), List.length_drop, stream_length]; omega
  · rw [← e, Dealing.new, flat_length fun _ _ => (lot_lengths ..).2]
  · have := Nat.mul_le_mul_left g.s.width (Nat.succ_le_of_lt hb)
    rw [first (by omega), first (by omega), seeds b hb, ← e, Dealing.new, range_map_get _ hu, append_get!,
      if_pos (by rw [flat_length fun _ _ => atSlot_length ..]; rw [Nat.mul_succ] at this; omega),
      flat_get (fun _ _ => atSlot_length ..) hb hk]
  · rw [later _ _ _ j hj (by omega), later _ _ _ j hj (by omega), List.take_append_drop]

/-- A draw gives rows of this form, and a ciphertext for each party that joined. -/
theorem drew_facts {y : Drawn} (h : Drew O g y) : Shared O g y.joined.session y.keys.secrets y.dealing ∧
    ∀ l ∈ y.present, l ∈ g.s.parties ∧ l ≠ y.joined.session.me ∧ ∃ k r, ∃ z ∈ O.encaps k r, y.keys.ciphertexts[l - 1]! = z.1 := by
  obtain ⟨hs, -, -, req, seed, lasting, e⟩ := h
  obtain ⟨P, hP, e⟩ := bind_ok e
  obtain ⟨K, hK, e⟩ := bind_ok e
  have e := Except.ok.inj e
  have e1 : y.present = P := by rw [← e]
  have e2 : y.keys = K := by rw [← e]
  refine ⟨?_, fun l hl => ?_⟩
  · have := shared_new (O := O) hs y.joined.session K.secrets (valsG_length (O := O) "freshet/dealer" (seed ++ lasting ++
      y.joined.session.sid ++ bytesG O "freshet/request" req 64) (32 * (g.s.n + 1)) _)
    rw [e2]; exact (congrArg Drawn.dealing e) ▸ this
  · rw [e1] at hl
    obtain ⟨-, -, hP⟩ := bind_ok hP
    have m : l ∈ g.s.parties ∧ l ≠ y.joined.session.me := by
      dsimp only at hP
      split_ifs at hP
      cases hP
      have := List.mem_filter.1 hl
      exact ⟨this.1, (of_decide_eq_true this.2).1⟩
    have := mem_parties.1 m.1
    unfold sealAll at hK
    dsimp only at hK
    split_ifs at hK with c
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (c l hl)
    refine ⟨m.1, m.2, _, _, z, hz, ?_⟩
    rw [e2, ← Except.ok.inj hK, getElem!_pos _ _ (by simp [Setting.parties]; omega), List.getElem_map,
      show g.s.parties[l - 1]'(by simp [Setting.parties]; omega) = l by simp [Setting.parties]; omega, if_pos hl, hz]
    rfl
/-- What a seal gives. -/
theorem seal_ok {y : Drawn} {x : Dealt} {out : Deal} (e : y.«seal» O g = .ok (x, out)) : ∃ once σ m r,
    once ∈ O.keygen 87 (fix 32 y.joined.once) ∧ σ ∈ O.sign 87 once.2 m r ∧
    out.front = y.header O g ++ (once.1 ++ σ ++ y.dealing.digests) ∧ out.parcels = g.s.parties.map (y.parcel O g) ∧
    x.held.rows = coefficients y.dealing.low (g.lowBase y.joined.session.me) (y.joined.session.shape.locksAt g)
      (36 * y.joined.session.shape.views) := by
  obtain ⟨-, -, e⟩ := bind_ok e
  obtain ⟨once, ho, e⟩ := bind_ok e
  split at e <;> cases e
  unfold oneTime at ho
  split at ho <;> cases ho
  exact ⟨_, _, _, _, ‹_›, ‹_›, by simp only [List.append_assoc], rfl, rfl⟩

end Refine.Freshet.Prepare.Sharing
