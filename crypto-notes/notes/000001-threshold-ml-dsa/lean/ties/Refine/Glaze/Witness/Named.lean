import Refine.Glaze.Witness.Listed
import Refine.Glaze.Witness.Apart
import Refine.Glaze.Witness.Named.Values
import Refine.Glaze.Proof.Honest.Local
/-! # A signer replies up to the toss under the name of an installed file -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Mldsa (read par)
namespace Witness.Named

theorem row1 : ∃ r, IsListed r ∧ Wide.shown r = (Wide.c65, [1, 5, 7, 5, 11, 112500, 24000, 45000, 798, 1751, 11, 6, 4038]) := by
  obtain ⟨a, e, h⟩ := spec_imp_exists Wide.tabled
  have : (Wide.c65, [1, 5, 7, 5, 11, 112500, 24000, 45000, 798, 1751, 11, 6, 4038]) ∈ a.val.map Wide.shown := by
    rw [h]; exact List.mem_cons_self
  obtain ⟨r, hr, p⟩ := List.mem_map.1 this
  exact ⟨r, ⟨a, e, hr⟩, p⟩
theorem first_pool {O Γ κ} (x) (hi : κ.id = 0) (hH : O.H = cshake) (hf : O.fix = Sample.fix) (hb : O.blockCommit = prover.blockCommit)
    (hl : O.leaf = prover.leaf) (hd : O.leafDigest = Argument.leafDigest cshake Argument.level192) (hs : Γ.salt = 24)
    (hp : Γ.perBlock = 1) : ∃ p, (Pool.make O Γ κ zero32 (List.range 5) 0 1 [x] zero32).Gives p ∧ p.id = zero32 ∧ p.set = List.range 5 ∧
      p.place = 0 ∧ p.link = .started ∧ root p.tree = roots 0 ∧ p.tossCommit = commit 0 ∧ p.checkCommit.length = 64 := by
  obtain ⟨z, e⟩ := normals 257 le_rfl
  obtain ⟨y, e⟩ : ∃ y, Sample.fix flow 0 = some (y, 6184) := by unfold Sample.fix; rw [e]; exact ⟨_, rfl⟩
  have d : draws (Sample.fix flow) 1 0 = some ([y], 6184) := by simp only [draws, Option.bind_eq_bind, Option.bind_some, e]; rfl
  unfold Pool.make
  simp only [hi, hH, hf, hb, hl, hd, hs, hp, List.length_singleton, List.range_one, List.mapM_cons, List.mapM_nil, run_bind, run_pure,
    run_option, run_call, prover]
  refine ⟨_, ⟨_, d, _, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_, by simp [digest, Mldsa.read]⟩
  · have root2 (H : Hash) (a b : Bytes) : root (levels H ([a] ++ [b])) = node H a b := by
      have c : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by omega)
      simp [root, levels, depth, c, up, List.range_succ]
    rw [root2, ← root_eq, ← leaf_eq, ← salt_eq]
    rfl
  · rw [← commit_eq 0 (by omega), ← secret_eq]
    rfl
theorem tossed_ends {O Γ} {p : Pool} {m lam} {a b x : ℕ → Bytes} (hl : p.link = .echoed) (hs : p.set = List.range 5)
    (ha : p.roots = (List.range 5).map a) (hb : p.tossCommits = (List.range 5).map b)
    (sec : p.secrets O "glaze/toss-commit" p.tossCommits m = .ok ((List.range 5).map x)) (el : linkChallenge O.H (digest O.H "glaze/toss"
      (Γ.tr :: Γ.tag.toList ++ [p.id] ++ (List.range 5).flatMap fun i => [two i, a i, b i, x i])) = some lam) :
    ∃ y, (p.tossed O Γ m).run = some (.ok y) := by
  rw [Pool.tossed, hl]
  simp only [sec, Honest.lift_bind]
  rw [hs, ha, hb, show ((List.range (List.range 5).length).flatMap fun i => [two (List.range 5)[i]!, ((List.range 5).map a)[i]!,
    ((List.range 5).map b)[i]!, ((List.range 5).map x)[i]!]) = (List.range 5).flatMap fun i => [two i, a i, b i, x i] from rfl, el]
  exact ⟨_, rfl⟩
theorem fields (g A L K Z F) {O} (e : ownWith g A L K Z F = O) : O.fix = Sample.fix ∧ O.blockCommit = Z.blockCommit ∧ O.leaf = Z.leaf ∧
    O.leafDigest = Argument.leafDigest cshake L ∧ ∀ κ Γ, Key.Fits (own g A L K Z) Γ κ → Key.Fits O Γ κ := by
  have h : O.H = (own g A L K Z).H := by simp only [← e, ownWith]
  refine ⟨?_, ?_, ?_, ?_, fun κ Γ f => by rwa [Key.Fits, h]⟩ <;> simp only [← e, ownWith, own]
end Witness.Named
open Witness Witness.Named

theorem repliesListed : RepliesListed := fun hw => by
  let _ := zeros
  have big := big
  obtain ⟨r, hr, p⟩ := row1
  simp only [Wide.shown, Wide.c65, Prod.mk.injEq, List.cons.injEq, and_true] at p
  obtain ⟨⟨f65, wd⟩, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := p
  obtain ⟨g, A, file, K₀, w₀⟩ := listing hw r hr Argument.level192 List.mem_cons_self
  have few : (setting g).n ≤ 25 := by show g.row.n.val ≤ 25; rw [w₀.row.1]; omega
  obtain ⟨K, w, sound⟩ : ∃ K, Listing r Argument.level192 g A file K ∧ (keyOf K).Sound (setting g) :=
    ⟨moved K₀ 0#usize _ few, ⟨w₀.row, w₀.made, w₀.file, w₀.ok, w₀.inside, by rw [own_moved]; exact moved_fits w₀.fits, ⟨rfl, w₀.party.2⟩, w₀.scale, w₀.pk, w₀.tag⟩,
      moved_sound (by decide) w₀.party.2 w₀.scale⟩
  obtain _ | b := file
  · have := w.file.1 rfl; omega
  have S := (joinedListed g A _ _ K prover hw w.made).2 w.ok w.inside (proves _)
  refine ⟨zeros, g, A, _, b, K, prover, w.made, S, ?_⟩
  have D : Derives r g.derived := (of_ok (P := fun d => Derives r d ∧ Sized r d) (Wide.rowsHold.1 r hr) (w.row.1 ▸ w.made.derived)).1
  have etag : (setting g).tag = some tag := by
    obtain ⟨n, hn, e⟩ := w.tag (by omega)
    have rec' : Centred.record r g.derived = record := by
      simp only [Centred.record, f65, wd, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, D.scale.1, D.scale.2.2.1, D.half.2,
        D.window.1, D.window.2.1]
      decide +kernel
    rw [e, Centred.steeringName, rec', show zero32 = .replicate 32 0 from rfl, basis_zero hn, show r.number.val = 1 by omega, tag_eq]
  have etr : (setting g).tr = tr := by
    rw [w.made.key.1.tr, w.pk, f65, ← tr_eq]
    exact congrArg (Fips204.real.h · 64) (by
      rewrite [Fips204.pkEncode_fun, Fips204.simpleBitPack_fun, Fips204.bitsToBytes_fun, Fips204.bitsToInteger_fun, Fips204.integerToBits_fun]
      decide +kernel)
  generalize eO : ownWith g A Argument.level192 K prover _ = O at S
  obtain ⟨f1, f2, f3, f4, fits⟩ := fields _ _ _ _ _ _ eO
  replace fits := fits _ _ w.fits
  have hH : O.H = cshake := S.computes.H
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
  have hs : (keyOf K).set = List.range 5 := (show r.signers.val = 5 by omega) ▸ w.party.2
  have pb : (setting g).perBlock = 1 := by show g.per_block.val = 1; rw [w.row.2]; rfl
  obtain ⟨s₀, -, e₀, r₀⟩ := go S (Reached.new rfl) (.takeCoins c) (fun y hy => by
    rw [alloc.vec.Vec.from_val, List.mem_singleton] at hy; exact hy ▸ hx) rfl
  obtain ⟨p, ep, q0, q1, q2, q3, q4, q5, q6⟩ := first_pool (O := O) (Γ := setting g) (coinOf x) hi hH f1 f2 f3 f4 w.made.proof.2.salt pb
  let m₁ : Slice U8 := .from (unbytes request) (by simp [request, zero32]; omega)
  have a := Witness.admit_ok (O := O) (coinsOf c) (coinOf x) (by show g.row.signers.val = 5; rw [w.row.1]; omega)
    (by show 5 ≤ g.row.n.val; rw [w.row.1]; omega) pb fits sound hi hs (by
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
  have em := Honest.echo_eq (p := p) roots commit (fun _ => p.checkCommit) q1 q3 (fun _ _ => ⟨le_length .., le_length .., q6⟩) (i := 0)
    (by decide) q2 ⟨q4.symm, q5.symm, rfl⟩
  generalize e2 : List.flatten _ = m at em
  have lm : m.length = 960 := by
    have a (i) : (roots i).length = 64 := le_length ..
    have b (i) : (commit i).length = 64 := le_length ..
    simp [← e2, List.range_succ, a, b, q6]
  let m₂ : Slice U8 := .from (unbytes m) (by simp [lm]; omega)
  generalize eP : ({ p with roots := _, tossCommits := _, checkCommits := _, link := .echoed } : Pool) = p' at em
  obtain ⟨s₂, t₂, e₂, r₂⟩ := go S r₁ (.echo m₂) (by simp [Ask.Ok, m₂, lm]) (r := .ok p.tossSecret) (σ := ⟨none, some p', some zero32⟩) (by
    rw [e₁]
    simp only [Ask.call, Signer.step, Signer.onPool, m₂, Slice.from_val, bytes_unbytes, em]
    rfl)
  have sec := Honest.secrets_eq (O := O) (p := p') "glaze/toss-commit" secret (set := List.range 5) (by rw [← eP]; exact q1) fun _ _ => le_length ..
  have hid : p'.id = .replicate 32 0 := by rw [← eP]; exact q0
  rw [hH, hid, List.map_congr_left fun i hi => commit_eq i (List.mem_range.1 hi),
    show (List.range 5).map commit = p'.tossCommits by rw [← eP]] at sec
  generalize e3 : List.flatten _ = m' at sec
  have lm' : m'.length = 160 := by
    have a (i) : (secret i).length = 32 := le_length ..
    simp [← e3, List.range_succ, a]
  let m₃ : Slice U8 := .from (unbytes m') (by simp [lm']; omega)
  obtain ⟨lam, el⟩ := link_ends
  obtain ⟨⟨y, p''⟩, ey⟩ := tossed_ends (Γ := setting g) (a := roots) (b := commit) (by rw [← eP]) (by rw [← eP]; exact q1) (by rw [← eP])
    (by rw [← eP]) sec (by
      rw [hH, etag, etr, hid, Option.toList_some, seed_eq, el])
  obtain ⟨s₃, t₃, -, -⟩ := go S r₂ (.toss m₃) (by simp [Ask.Ok, m₃, lm']) (r := .ok y) (σ := ⟨none, some p'', some zero32⟩) (by
    rw [e₂]
    simp only [Ask.call, Signer.step, Signer.onPool, m₃, Slice.from_val, bytes_unbytes, Run.keep, ey]
    rfl)
  exact ⟨s₀, m₁, _, _, s₁, m₂, _, s₂, m₃, _, s₃, r₀, t₁, t₂, t₃⟩

end Refine.Glaze
