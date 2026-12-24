import Refine.Glaze.Witness.Apart
import Refine.Glaze.Witness.Stream
import Refine.Glaze.Proof.Top
/-! # A signer replies to Pool1 and Pool2 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

namespace Witness
theorem need_pos {p : Prop} (h : p) (e : Abort) : need p e = .ok () := if_pos h
theorem ok_bind {α β} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl

theorem row5 : ∃ r, IsRow r ∧ r.signers.val = 5 ∧ r.n.val = 5 := by
  refine ⟨⟨.MlDsa87, 5#usize, 5#usize, 5#usize, params.WIDTHS_RIME_87, 105000#i64, 18500#i64, 388#i64, 856#i64, 9#usize, 11#u32,
    3#usize, 0#u8, 0#i64, 0#i64⟩, .inr (.inl ⟨_, by unfold params.ROWS_87 params.row87; simp only [bind_tc_ok]; rfl, ?_⟩), ?_⟩
  · simp only [Array.make, Array.from_val]; exact List.mem_cons_self
  · exact ⟨rfl, rfl⟩
/-- A call whose step has a value returns that value. -/
theorem go [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (h : Reached g K s) (a : Ask) (ha : a.Ok) {r σ}
    (e : (signerOf s).step O (setting g) (keyOf K) a.call = some (r, σ)) :
    ∃ s', a.run s = .ok (r, s') ∧ signerOf s' = σ ∧ Reached g K s' := by
  have := ask_runs S (h.stands S) a ha
  rw [e] at this
  obtain ⟨⟨r', s'⟩, e', rfl, rfl, -⟩ := spec_imp_exists this
  exact ⟨s', e', rfl, h.step ha e'⟩

def zero32 : Bytes := .replicate 32 0
def request : Bytes := zero32 ++ [5, 0] ++ [0, 0, 1, 0, 2, 0, 3, 0, 4, 0] ++ [1, 0]
theorem admit_ok {O Γ κ} (c : Coins) (x) (h5 : Γ.signers = 5) (hn : 5 ≤ Γ.n) (hp : Γ.perBlock = 1) (fit : κ.Fits O Γ) (sound : κ.Sound Γ) (hi : κ.id = 0)
    (hs : κ.set = List.range 5) (hc : c = ⟨zero32, List.range 5, 0, κ.group, Γ.chain, Γ.far, Γ.tag, [x]⟩) :
    admit O Γ κ ⟨some c, none, none⟩ request = .ok (zero32, List.range 5, 1, [x]) := by
  have p : Parse.all (do
      let id ← Parse.take 32
      let t ← Parse.num 2
      guard (t = 5)
      let set ← Parse.many 2 t
      pure (id, set.map number, ← Parse.num 2)) request = .ok (zero32, List.range 5, 1) := by decide +kernel
  unfold admit
  rw [h5, p]
  simp only [ok_bind]
  rw [need_pos ⟨List.pairwise_lt_range, fun j hj => (List.mem_range.1 hj).trans_le hn⟩, need_pos hs.symm, need_pos fit, need_pos sound,
    need_pos (by rw [hi]; decide)]
  subst hc
  simp only [ok_bind, orElse, Option.elim]
  rw [need_pos (by simp [hi]), need_pos (by simp [hp])]
  rfl
theorem make_ok {g A L K Γ κ} (x) (hi : κ.id = 0) : ∃ p, (Pool.make (own g A L K prover) Γ κ zero32 (List.range 5) 0 1 [x] zero32).Gives p ∧
    p.set = List.range 5 ∧ p.place = 0 ∧ p.link = .started ∧ (root p.tree).length = 64 ∧ p.tossCommit.length = 64 ∧
    p.checkCommit.length = 64 := by
  obtain ⟨y, j, e⟩ := fix_ends
  have d : draws (Sample.fix flow) 1 0 = some ([y], j) := by simp only [draws, Option.bind_eq_bind, Option.bind_some, e]; rfl
  unfold Pool.make
  simp only [own, hi, List.length_singleton, List.range_one, List.mapM_cons, List.mapM_nil, run_bind, run_pure, run_option, run_call,
    prover]
  refine ⟨_, ⟨_, d, _, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, ?_, by simp [digest, Mldsa.read],
    by simp [digest, Mldsa.read]⟩
  have root2 (H : Hash) (a b : Bytes) : (root (levels H ([a] ++ [b]))).length = 64 := by
    have c : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by omega)
    simp [root, levels, depth, c, up, node, Mldsa.read, List.range_succ]
  exact root2 _ _ _
theorem echo_ok (p : Pool) (h1 : p.set = List.range 5) (h2 : p.place = 0) (h3 : p.link = .started) (a : (root p.tree).length = 64)
    (b : p.tossCommit.length = 64) (c : p.checkCommit.length = 64) : ∃ m y, m.length = 960 ∧ p.echo m = .ok y := by
  let m := root p.tree ++ (p.tossCommit ++ (p.checkCommit ++ List.replicate 768 0))
  have lm : m.length = 960 := by simp only [m, List.length_append, List.length_replicate, a, b, c]
  have e : (Parse.many 64 (3 * p.set.length)).all m = .ok ((List.range 15).map fun i => (m.drop (64 * i)).take 64) := by
    rw [h1, Parse.all_ok, Parse.many, Parse.map_some]
    exact ⟨m, Parse.take_some.2 ⟨by simp [lm], List.take_of_length_le (by simp [lm]), List.drop_of_length_le (by simp [lm])⟩, rfl⟩
  refine ⟨m, ?_⟩
  unfold Pool.echo
  rw [h3]
  simp only [e, ok_bind]
  rw [need_pos]
  · exact ⟨_, lm, rfl⟩
  · rw [h1, h2]
    simp only [List.range_succ_eq_map, List.map_cons, List.getElem!_cons_succ, m]
    refine ⟨List.take_left' a, ?_, ?_⟩
    · rw [List.drop_left' (by simpa using a)]; exact List.take_left' b
    · rw [← List.append_assoc, List.drop_left' (by simp [a, b])]; exact List.take_left' c

end Witness
open Witness in
theorem replies : Replies := fun hw => by
  let _ := zeros
  have big := big
  obtain ⟨r, hr, h5, hn⟩ := row5
  obtain ⟨g, A, K₀, w₀⟩ := world r hr Argument.level192 List.mem_cons_self
  obtain ⟨K, w, sound, -⟩ := w₀.sound (by have := w₀.few.2; rw [w₀.row.1] at this; omega)
  have S := joined g A _ K prover hw w.made w.ok w.inside (proves _)
  refine ⟨zeros, g, A, _, K, prover, w.made, S, ?_⟩
  let z := glaze_proof.field.Fp.ZERO
  let x : session.Coin := ⟨z, .repeat _ z, .repeat _ z, .repeat _ (.repeat _ z)⟩
  have hx : CoinWords x := fun v hv => by
    have : v = z := by
      simp only [x, Std.Array.repeat_val, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_flatMap] at hv
      rcases hv with ((h | h) | h) | ⟨a, ⟨-, rfl⟩, h⟩
      exacts [h, h.2, h.2, by rw [Std.Array.repeat_val] at h; exact (List.mem_replicate.1 h).2]
    exact this ▸ zero_canon
  obtain ⟨far, ef⟩ : ∃ far : U64, far.val = (setting g).far :=
    ⟨.ofNatCore (setting g).far ((Nat.mod_lt _ (by decide)).trans (by decide)), UScalar.ofNatCore_val_eq _⟩
  let c : session.Coins := ⟨.repeat _ 0#u8, K.set, K.id, K.group, g.row.chain, far, g.«name», .from [x] (by simp; omega)⟩
  have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = zero32 := by rw [Std.Array.repeat_val]; decide
  have hi : (keyOf K).id = 0 := by show K.id.val = 0; rw [w.party.1]; rfl
  have hs : (keyOf K).set = List.range 5 := h5 ▸ w.party.2
  obtain ⟨s₀, -, e₀, r₀⟩ := go S (Reached.new rfl) (.takeCoins c) (fun y hy => by
    rw [alloc.vec.Vec.from_val, List.mem_singleton] at hy; exact hy ▸ hx) rfl
  obtain ⟨p, ep, p1, p2, p3, p4, p5, p6⟩ := Witness.make_ok (g := g) (A := A) (L := Argument.level192) (K := K) (Γ := setting g) (coinOf x) hi
  let m₁ : Slice U8 := .from (unbytes request) (by simp [request, zero32]; omega)
  have a := Witness.admit_ok (O := own g A Argument.level192 K prover) (coinsOf c) (coinOf x) (by show g.row.signers.val = 5; rw [w.row.1, h5])
    (by show 5 ≤ g.row.n.val; rw [w.row.1, hn]) (by show g.per_block.val = 1; rw [w.row.2]; rfl) w.fits sound hi hs (by
      simp only [coinsOf, c, z32, ef, alloc.vec.Vec.from_val, List.map_singleton]
      rw [show nats K.set.val = _ from hs, show K.id.val = _ from hi]; rfl)
  obtain ⟨s₁, t₁, e₁, r₁⟩ := go S r₀ (.start m₁ (.repeat _ 0#u8)) (by simp [Ask.Ok, m₁, request, zero32])
    (r := .ok (root p.tree ++ p.tossCommit ++ p.checkCommit)) (σ := ⟨none, some p, some zero32⟩) (by
      rw [e₀]
      simp only [Ask.call, Signer.step, Signer.start, m₁, Slice.from_val, bytes_unbytes, z32]
      rw [show ({ signerOf _ with coins := some (coinsOf c) } : Signer) = ⟨some (coinsOf c), none, none⟩ from rfl, a]
      dsimp only
      rw [hi, show (List.range 5).idxOf 0 = 0 from rfl, Run.keep, ExceptT.run_bind, show ExceptT.run _ = _ from ep]
      rfl)
  obtain ⟨m, ⟨y, p'⟩, lm, em⟩ := Witness.echo_ok p p1 p2 p3 p4 p5 p6
  let m₂ : Slice U8 := .from (unbytes m) (by simp [lm]; omega)
  obtain ⟨s₂, t₂, -, -⟩ := go S r₁ (.echo m₂) (by simp [Ask.Ok, m₂, lm]) (r := .ok y) (σ := ⟨none, some p', some zero32⟩) (by
    rw [e₁]
    simp only [Ask.call, Signer.step, Signer.onPool, m₂, Slice.from_val, bytes_unbytes, em]
    rfl)
  exact ⟨s₀, m₁, _, _, s₁, m₂, _, s₂, r₀, t₁, t₂⟩

end Refine.Glaze
