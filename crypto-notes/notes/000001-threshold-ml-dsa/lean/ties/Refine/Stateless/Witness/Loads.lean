import Refine.Stateless.Witness.Skip
import Refine.Stateless.Witness.Stored
/-! # Keys that meet the premises of the game can be loaded at each party -/
noncomputable section
namespace Refine.Stateless.Witness
open Code Common _root_.Stateless _root_.Stateless.Sessions Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Function
open nunatak_stateless

/-- For each MAC, some dealt values meet Fair, and each party's keys decode from some bytes. -/
def Loaded : Prop := Words64 → ∀ [nunatak_stateless.Ext] (O : Oracles) (T : Streams), Runs O → Draws T → ∀ mac,
  ∃ M L, M.mac = mac ∧ Fair M L ∧ ∀ e, ∃ b, keys.Keys.decode b = ok (.Ok (L.stored e))

theorem zero_rep {n : Usize} (v : Std.Array U8 n) : (∀ x ∈ v.val, x.val = 0) ↔ bytes v.val = List.replicate n.val 0 := by
  refine ⟨fun h => List.eq_replicate_iff.2 ⟨by simp [bytes], fun b hb => ?_⟩, fun p x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := h x hx
    first | exact Fin.ext this | (apply Fin.ext; simp [this]) | (simp [this])
  · have m1 : _ ∈ bytes v.val := List.mem_map_of_mem hx
    rw [p] at m1
    have m2 := congrArg Fin.val (List.eq_of_mem_replicate m1)
    first | exact m2 | (simp at m2; scalar_tac) | (have := x.hBounds; simp [Fin.ofNat] at m2; omega)
/-- Each key of the game under no later version, with pair keys and names other than zero, has stored keys that decode, at each party. -/
theorem loads [nunatak_stateless.Ext] (En : Encodes) {K : Keys} (hA : K.a.2 = expand K.a.1) (kd : K.Z.kd.length = 64)
    (seed : ∀ j, (K.seed j).length = 32) (cookie : ∀ e, (K.Z.cookie e).length = 32) (pair : ∀ i l, (K.Z.pair i l).length = 32)
    (rules : U32) (hr : K.rules = rules.val) (early : NoLater rules) {named} (hw : K.M = .full named) (h : Expands K.a.1) (e : Party)
    (nz : ∀ j < 4, j ≠ e.val → K.Z.pair e j ≠ List.replicate 32 0)
    (nn : ∀ j < 4, List.ofFn (named e j) = List.replicate 64 0 ↔ j = e.val) :
    ∃ k b, HoldsKeys K e k ∧ keys.Keys.decode b = ok (.Ok k) := by
  obtain ⟨pk, epk⟩ := exists_slice (PK.of K.a K.t).encode (by rw [PK.length_encode]; norm_num)
  obtain ⟨r, er, h1, h2⟩ := spec_imp_exists (Refine.Mldsa.expands .MlDsa65 pk).1
  have l : pk.val.length = 1952 := by rw [← bytes_length, epk, PK.length_encode]
  have : r.isSome := h1.2 ⟨l, by
    have r : Fips204.part (PK.of K.a K.t).encode 0 32 = .ofFn K.a.1 := (Eq.trans (by rw [Fips204.pkDecode_form]) (rho_of K.a K.t))
    rw [epk, r]; exact h⟩
  obtain ⟨pub, rfl⟩ := Option.isSome_iff_exists.1 this
  have hp : Refine.Nunatak.IsKey pub K.a K.t := by
    obtain ⟨s, p⟩ := h2 pub rfl
    rw [epk] at p
    refine ⟨s, p, ?_⟩
    obtain ⟨-, ⟨A, eA, m⟩, -⟩ := p
    revert A; rw [s]; intro A eA m
    exact ⟨A, m, by rw [hA, expand, ← rho_of K.a K.t]; exact congrArg _ (Refine.Mldsa.expandA_total eA)⟩
  obtain ⟨d, hd⟩ := exists_bytes 64#usize _ kd
  obtain ⟨c, hc⟩ := exists_bytes 32#usize _ (cookie e)
  obtain ⟨t0, ht⟩ := exists_ints (low K.t) (Refine.Nunatak.low_small K.t) (by norm_num)
  obtain ⟨s, hs⟩ := exists_array 4#usize fun j => exists_bytes 32#usize (if j.val = e.val then List.replicate 32 0 else K.seed j)
    (by split; exacts [List.length_replicate, seed j])
  obtain ⟨p, hpair⟩ := exists_array 4#usize fun j => exists_bytes 32#usize (if j.val = e.val then List.replicate 32 0 else K.Z.pair e j)
    (by split; exacts [List.length_replicate, pair e j])
  obtain ⟨x, hx⟩ := exists_array 4#usize (P := fun j (v : alloc.vec.Vec U32) => if j.val = e.val then v.val = [] else IsPiece v.val (K.piece j))
    fun j => by split; exacts [⟨.new _, rfl⟩, exists_piece (K.piece j)]
  obtain ⟨u, hu⟩ := exists_array 4#usize fun j => exists_array 4#usize (P := fun g (v : alloc.vec.Vec Refine.Nunatak.RustTag) =>
    if j.val = e.val ∨ g.val = e.val ∨ g.val = j.val then v.val = [] else IsLasting v.val (K.U e j g))
    fun g => by split; exacts [⟨.new _, rfl⟩, exists_lasting (K.U e j g)]
  obtain ⟨n, hn⟩ := exists_array 4#usize fun j => exists_bytes 64#usize (.ofFn (named e j)) List.length_ofFn
  obtain ⟨f, hf⟩ := exists_array 4#usize (P := fun _ x => x = false) fun _ => ⟨false, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Usize, m.val = e.val := ⟨.ofNatCore e.val (by have := e.isLt; scalar_tac), by simp⟩
  let k : keys.Keys := { me := m, kd := d, seeds := s, pair := p, lacks := f, names := n, cookie := c, pieces := x,
                         pk := .from pk.val pk.property, «public» := pub, t0 := t0, key_tags := u, rules := rules }
  have kp : k.pk.val = pk.val := alloc.vec.Vec.from_val ..
  have pd : k.pk.deref = pk := Slice.ext _ _ (by rw [← kp]; simp [alloc.vec.Vec.deref])
  have hk : HoldsKeys K e k := ⟨⟨hm, hd, hr.symm, hc⟩, ⟨hp, ht⟩, fun j hj => by
      have ne : j.val ≠ e.val := fun c => hj (Fin.ext c)
      refine ⟨(hs j).trans (if_neg ne), (hpair j).trans (if_neg ne), (if_neg ne).mp (hx j), fun g a b => ?_⟩
      rw [hw]
      exact (if_neg (by simp only [Fin.ext_iff, ne_eq] at a b; intro c; rcases c with c | c | c; exacts [ne c, a c, b c])).mp (hu j g),
    fun l => by rw [hw]; exact ⟨hf l, hn l⟩⟩
  obtain ⟨v, -, ev⟩ := spec_imp_exists (En k (.inr ⟨K, e, hk, early, by rw [kp, epk], pd ▸ er,
    (zero_rep _).2 ((hs e).trans (if_pos rfl)), (if_pos rfl).mp (hx e), hf e, fun j hj =>
    ⟨fun g hg c => (if_pos c).mp (hu ⟨j, hj⟩ ⟨g, hg⟩), by
      have a : bytes (k.pair.val[j]!).val = if j = e.val then List.replicate 32 0 else K.Z.pair e j := hpair ⟨j, hj⟩
      have b : k.lacks.val[j]! = false := hf ⟨j, hj⟩
      refine (zero_rep _).trans ?_
      rw [a, b]
      by_cases c : j = e.val
      · rw [if_pos c]; exact iff_of_true rfl (.inl c)
      · rw [if_neg c]; exact iff_of_false (nz j hj c) (by simp [c]), by
      have a : bytes (k.names.val[j]!).val = .ofFn (named e j) := hn ⟨j, hj⟩
      have b : k.lacks.val[j]! = false := hf ⟨j, hj⟩
      rw [a, b, nn j hj]; simp⟩⟩))
  exact ⟨k, _, hk, ev⟩
theorem loaded : Loaded := by
  intro W _ O T R D mac
  obtain ⟨now, early, -⟩ := present D
  let M : Names := ⟨fun j => List.replicate 32 (j.castLE (by norm_num)), List.replicate 64 0, now, mac, fun e j _ => if j = e then 0 else 1⟩
  have hM : M.Ok := ⟨fun i j e => by simpa [M, Fin.ext_iff] using congrArg (·[0]!) e, by simp [M], by simp [M]⟩
  have one {n : ℕ} : List.ofFn (fun _ : Fin (n + 1) => (1 : Fin 256)) ≠ List.replicate (n + 1) 0 := fun c =>
    absurd (List.eq_of_mem_replicate (c ▸ List.mem_ofFn.2 ⟨0, rfl⟩ : (1 : Fin 256) ∈ List.replicate (n + 1) 0)) (by decide)
  choose k b hk hb using fun e : Party => loads (calls W O T R D).2.2.2.1
    (K := (dealtAt (0, expand 0) 0 M (seals M 0 (fun _ _ => 1) (fun _ _ => 1, fun _ _ _ => 1)) 0 (twice 0) 0).K) rfl hM.2.2 hM.2.1
    (fun _ => List.length_ofFn) (fun _ _ => List.length_ofFn) M.rules rfl early (named := M.named) rfl Refine.Nunatak.Witness.seed_zero e
    (fun j _ _ => by
      show List.ofFn (ite _ _ (ite _ _ _)) ≠ _
      rw [ite_self, ite_self]; exact one)
    (fun j _ => by
      show List.ofFn (fun _ : Fin 64 => if j = e.val then (0 : Fin 256) else 1) = _ ↔ _
      by_cases c : j = e.val
      · simp only [if_pos c]; exact iff_of_true (List.ofFn_const ..) c
      · simp only [if_neg c]; exact iff_of_false one c)
  exact ⟨M, _, rfl, fair_zero hM 0 _ _ _ k hk, fun e => ⟨b e, hb e⟩⟩

end Refine.Stateless.Witness
