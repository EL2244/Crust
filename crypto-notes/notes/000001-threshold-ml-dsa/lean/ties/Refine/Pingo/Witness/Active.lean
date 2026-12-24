import Refine.Pingo.Proof.Plays.Chunks
import Refine.Pingo.Witness.World
import Fips204.Witness.Ring
/-! # An active signer commits, reveals and scores -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)
open Fips204.Keccak Fips204.Twin
namespace Witness
open Pl

/-- What cSHAKE256 absorbs for the draw of the score. -/
def scoreInput : Bytes := bytepad (encodeString [] ++ encodeString (label "pingo/draw")) 136 ++
  Glaze.strings [.replicate 32 0, .replicate 64 0, two 2, two 4, [7], .replicate 32 0]
def scoreFlow : Flow := stream cshake "pingo/draw" [.replicate 32 0, .replicate 64 0, two 2, two 4, [7], .replicate 32 0]
theorem scoreFlow_eq : scoreFlow = sponge 136 4 scoreInput := by
  have n : ¬ (([] : Bytes) = [] ∧ label "pingo/draw" = []) := by decide +kernel
  rw [scoreFlow, Glaze.stream, cshake, cshake256, cshake256N, if_neg n, scoreInput]
set_option maxRecDepth 100000 in
theorem first_word : now (Fips204.Twin.stream 136 4 scoreInput 1) (fun N =>
    Nat.blt 0 (N % 256 ^ 9 % 2 ^ 70 / 2 ^ 44) && Nat.blt (N % 256 ^ 9 % 2 ^ 70 / 2 ^ 44) (2 ^ 26 - 1)) = true := by
  rewrite [scoreInput, Glaze.strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem score_ends : ∃ u, dither scoreFlow 0 = some u := by
  have r : (read scoreFlow 0 28).take 9 = le 9 (Fips204.Twin.stream 136 4 scoreInput 1) := by
    refine List.ext_getElem (by simp only [List.length_take, Mldsa.read, List.length_ofFn, le_length]; rfl) fun i h h' => Fin.ext ?_
    have hi : i < 9 := by simpa using h'
    simp only [Mldsa.read, le, List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range, scoreFlow_eq, Fin.val_ofNat, Nat.zero_add]
    exact sponge_eq 136 (by omega) _ (by decide) scoreInput 1 _ (by omega)
  have k := first_word
  rw [now_eq, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, ← number_le, ← r] at k
  refine ⟨_, Glaze.firstKept_first (if_pos ?_)⟩
  generalize read scoreFlow 0 28 = b at k
  simp only [Kept, tried, ne_eq, Prod.mk.injEq]
  constructor <;> rintro ⟨e, -⟩ <;> omega

def pick₀ : Pick := ⟨(0#usize, 0#usize), none, .new _, zeros _, .repeat _ 0#i64⟩
theorem at_two {f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)} {x : Pool} {tr m u body y u' t} (hx : x.blocks = [.used, .used, u])
    (h : (f x tr m 2 u body).run = some (.ok ((y, u'), t))) :
    blocking f (two 2 ++ body) (.ready x tr m) = some (.ok y, .ready { x with blocks := [.used, .used, u'] } tr m) := by
  obtain ⟨s1, s2, s3⟩ := split_two (2 : Serial) body
  replace s1 : ¬ (two 2 ++ body).length < 2 := s1
  replace s2 : number ((two 2 ++ body).take 2) = 2 := s2
  replace s3 : (two 2 ++ body).drop 2 = body := s3
  simp only [blocking, if_neg s1, s2, s3, hx]
  rw [if_neg (by simp), show [Block.used, .used, u][2]! = u from rfl, h]; rfl

section One
variable {Γ : Family} (K : Signer Γ) (x : Pool) (tr : Bytes) (b : ℕ) (fresh : Bytes) (l : List Dig) {s : Slot Γ} (hs : K.size = 1)
  (hp : K.part (b % Γ.turns) = some (0, 0)) (slot : K.slot b = some s)
def picking (c : Core) : Outside := constant c fun _ _ => some pick₀
variable {c : Core}
include hs hp slot
theorem commit_one (seed : Bytes) : ∃ y t z, z.void = false ∧ z.latent = latent₀ ∧ (K.commit (picking c) x tr b fresh (.rooted seed l) []).run =
    some (.ok ((y, .committed l [z] (read (K.draws x.pid b 5 fresh) 0 48)
      (commitment (input x.pid [b, K.party K.j]) (read (K.draws x.pid b 5 fresh) 0 48))), t)) := by
  have fx : K.fixes (picking c) x.pid b seed = some [(fixed₀, read (K.draws x.pid b 4 seed) 0 32)] := by rw [Signer.fixes, hs]; rfl
  rw [Signer.commit, done_nil, hp, some_next, slot, some_next, fx, ends_next]
  exact ⟨_, _, ⟨fixed₀, _, false, latent₀, 0⟩, rfl, rfl, rfl⟩
omit hp in
theorem reveal_one (a sd) (cm : Slot Γ → Dig) (padded : Bytes) (h : padded.length = 1920) : ∃ y ct mu t,
    (K.reveal x tr b [] [] (.committed l a sd (ofFn (cm s))) ((ofFn fun a => ofFn (cm a)).flatten ++ padded)).run =
      some (.ok ((y, .bound l a ct mu (ofFn fun a => ofFn (cm a)).flatten padded), t)) := by
  rw [Signer.reveal, need_yes (show ([] : Bytes).length ≤ 255 from Nat.zero_le _), (fwd_take (chunks_length cm)).next]
  dsimp only
  rw [(fwd_take (n := K.size * 1920) (by rw [h, hs])).last, done_nil, slot, some_next, need_yes (chunk_fn cm s)]
  exact ⟨_, _, _, _, run_pure _ _⟩
omit hs in
theorem score_one (z : Attempt) (hz : z.void = false ∧ z.latent = latent₀) (ct mu) (sd : Sd) (cm : Slot Γ → Dig) (padded : Bytes) (w)
    (h : padded.length = 1920) (hw : getBits (.replicate 1536 10) padded = some w) (u) (hu : dither (K.draws x.pid b 7 fresh) 0 = some u)
    (hc : ∀ a, ofFn (cm a) = commitment (input x.pid [b, K.party (Γ.seat K.j b a)]) (ofFn sd)) : ∃ y d sent t,
    (K.score (picking c) x b fresh (.bound l [z] ct mu (ofFn fun a => ofFn (cm a)).flatten padded) (ofFn fun _ : Slot Γ => ofFn sd).flatten).run =
      some (.ok ((y, .scored l [z] ct [some d] sent), t)) := by
  obtain ⟨cells, ec⟩ : ∃ cells, opened x.pid b (ofFn fun a => K.party (Γ.seat K.j b a)) (ofFn fun a => ofFn (cm a)).flatten
      padded (ofFn fun _ : Slot Γ => ofFn sd) = .ok cells := by
    unfold opened
    simp only [h, show 1920 / 1920 * 1536 = 1536 from rfl, hw, formed, Option.elim, List.length_ofFn]
    refine ⟨_, if_pos fun a ha => ?_⟩
    rw [ofFn_bang _ ⟨a, ha⟩, ofFn_bang _ ⟨a, ha⟩, chunk_fn cm ⟨a, ha⟩, hc]
  obtain ⟨n, es⟩ : ∃ n, Signer.scoreOf Γ 0 pick₀ latent₀ (K.draws x.pid b 7 fresh) 0 = some (some n, u.2) := by
    have : Relation.whole (0 : Fin 128 → ℤ) = 0 := funext fun m => by simp [Relation.whole]
    rw [Signer.scoreOf, if_pos, hu]
    · exact ⟨_, rfl⟩
    simp only [this, Relation.spin, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [zero_pow two_ne_zero, Finset.sum_const_zero]; exact sq_nonneg _
  rw [Signer.score, hp, some_next, (fwd_manyFn (take 48) (fun _ => ofFn sd) (fun x => x) fun _ => fwd_take List.length_ofFn).last, done_nil]
  simp only [ec, slot, List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, hz.1, hz.2, picking, constant, Bool.false_eq_true, if_false, es]
  exact ⟨_, (pick₀, n), _, _, rfl⟩
end One

/-- Under the premises on the key and the engine, and with fixed draws, a fixed rotation and a steering that always picks, a signer that is
active in a rooted block of a ready pool replies to Commit, Reveal and Score in turn, and its scored block holds a pick. -/
theorem active (hw : Words64) : ∃ (Γ : Family) (key : key.Key) (K : Signer Γ) (O : Outside) (live : _), IsKey key K ∧
    MeetsEngine key O live ∧ ∃ (x x' : Pool) (tr : Bytes) (m : List Roots) (b : ℕ) (seed fresh r₁ r₂ r₃ y₁ y₂ y₃ ct : Bytes) (l : List Dig) (s₁ s₂ : Stage)
      (a : List Attempt) (c : Pick × ℤ) (sent : List ℕ), Γ.Active b K.j ∧ x.blocks[b]? = some (.rooted seed l) ∧ fresh.length = 32 ∧
      blocking (fun x tr _ b => K.commit O x tr b fresh) r₁ (.ready x tr m) = some (.ok y₁, s₁) ∧
      blocking (fun x tr _ b => K.reveal x tr b [] []) r₂ s₁ = some (.ok y₂, s₂) ∧
      blocking (fun x _ _ b => K.score O x b fresh) r₃ s₂ = some (.ok y₃, .ready x' tr m) ∧
      x'.blocks[b]? = some (.scored l a ct [some c] sent) := by
  obtain ⟨key, σ, h, -⟩ := signer_key hw
  obtain ⟨core, hc⟩ := exists_core hw h
  let K : Signer family := { signer σ with blocks := 3, size := 1 }
  obtain ⟨s, slot⟩ := Option.isSome_iff_exists.1 (show (K.slot 2).isSome from List.find?_isSome.2 ⟨(2 : Fin 3), List.mem_finRange _, decide_eq_true rfl⟩)
  have es : family.seat K.j 2 s = K.j := by simpa using List.find?_some slot
  obtain ⟨u, hu⟩ := score_ends
  obtain ⟨pid, fresh, lf, ef⟩ : ∃ pid fresh : Bytes, fresh.length = 32 ∧ K.draws pid 2 7 fresh = scoreFlow := by
    refine ⟨.replicate 64 0, .replicate 32 0, List.length_replicate, ?_⟩
    have e : K.pair K.j = .replicate 32 0 := by
      show bytes (zeros 32#usize).val = _
      rw [zeros, Array.repeat_val, bytes, List.map_replicate]; rfl
    rw [Signer.draws, scoreFlow, e, show K.party K.j = 4 from rfl]
  rw [← ef] at hu
  obtain ⟨padded, lp, w, ew⟩ : ∃ padded : Bytes, padded.length = 1920 ∧ ∃ w, getBits (.replicate 1536 10) padded = some w := by
    have e : (List.replicate 1536 10).sum = 8 * 1920 := by rw [List.sum_replicate]; rfl
    exact ⟨putBits (.replicate 1536 10) [], by rw [putBits_length, e], _,
      if_pos ⟨putBits_length .., by rw [e, ← pow256]; exact (number_lt _).trans_eq (by rw [putBits_length, e])⟩⟩
  let x (u : Block) : Pool := ⟨pid, [], [], [.used, .used, u], []⟩
  let sd : Sd := fix 48 (read (K.draws pid 2 5 fresh) 0 48)
  let cm (a : Slot family) : Dig := fix 64 (commitment (input pid [2, K.party (family.seat K.j 2 a)]) (ofFn sd))
  have ecm (a) : ofFn (cm a) = commitment (input pid [2, K.party (family.seat K.j 2 a)]) (ofFn sd) := ofFn_digest ..
  obtain ⟨y₁, t₁, z, c1, c2, e1⟩ := commit_one (c := core) K (x (.rooted [] [])) [] 2 fresh [] rfl rfl slot []
  replace e1 : _ = some (Except.ok ((y₁, Block.committed [] [z] (ofFn sd) (ofFn (cm s))), t₁)) :=
    e1.trans (by rw [ecm, show ofFn sd = _ from ofFn_read .., es])
  obtain ⟨y₂, ct, mu, t₂, e2⟩ := reveal_one K (x (.committed [] [z] (ofFn sd) (ofFn (cm s)))) [] 2 [] rfl slot [z] (ofFn sd) cm padded lp
  obtain ⟨y₃, c, sent, t₃, e3⟩ := score_one (c := core) K (x (.bound [] [z] ct mu (ofFn fun a => ofFn (cm a)).flatten padded)) 2 fresh [] rfl slot z ⟨c1, c2⟩
    ct mu sd cm padded w lp ew u hu ecm
  exact ⟨family, key, K, picking core, core.live, ⟨h.row, h.names, h.set, h.seeds, h.pairs, h.turns⟩,
    hc.1 (picking core),
    x (.rooted [] []), _, [], [], 2, [], fresh, two 2 ++ [], _, _, y₁, y₂, y₃, ct, [], _, _, [z], c, sent, ⟨s, es⟩, rfl, lf,
    at_two rfl e1, at_two rfl e2, at_two rfl e3, rfl⟩
end Witness

end Refine.Pingo
