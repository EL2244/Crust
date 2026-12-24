import Refine.Pingo.Witness.Active
import Refine.PingoHelped.Witness.Replies
/-! # An active keeper commits, reveals under covers and scores -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)
open Pl

section One
variable {Γ : Family} (K : Signer Γ) (x : Pool) (tr : Bytes) (b : ℕ) (fresh : Bytes) (l : List Dig) {s : Slot Γ} (hs : K.size = 1)
  (hp : K.part (K.turn b) = some (0, 0)) (slot : K.slot b = some s)
variable {c : Core}
include hs hp slot
theorem commit_one (seed : Bytes) : ∃ y t z, z.void = false ∧ z.latent = latent₀ ∧ (K.commit (picking c) x tr b fresh (.rooted seed l) []).run =
    some (.ok ((y, .committed l [z] (read (K.draws x.pid b 5 fresh) 0 48)
      (commitment (input x.pid [b, K.party K.j]) (read (K.draws x.pid b 5 fresh) 0 48))), t)) := by
  have fx : K.fixes (picking c) x.pid b seed = some [(fixed₀, read (K.draws x.pid b 4 seed) 0 32)] := by rw [Pingo.Signer.fixes, hs]; rfl
  rw [Signer.commit, done_nil, hp, some_next, slot, some_next, fx, ends_next]
  exact ⟨_, _, ⟨fixed₀, _, false, latent₀, 0⟩, rfl, rfl, rfl⟩
omit hp in
theorem reveal_one (a sd) (cm : Slot Γ → Dig) (padded : Bytes) (h : padded.length = 1920) (V : ℕ) (hV : V < 2 ^ 64)
    (role : K.Admits V ∧ V.testBit (K.party K.j) = true) (mu : Bytes) : ∃ y ct t,
    (K.reveal x tr b true (some mu) (.committed l a sd (ofFn (cm s))) (le 8 V ++ ((ofFn fun a => ofFn (cm a)).flatten ++ padded))).run =
      some (.ok ((y, .bound l a ct mu (ofFn fun a => ofFn (cm a)).flatten padded), t)) := by
  have eV : Fwd (number <$> take 8) V (le 8 V) := by
    have := (Eats.take (le_length 8 V)).last (f := number)
    rwa [number_le, Nat.mod_eq_of_lt (by omega), bind_pure_comp] at this
  rw [Signer.reveal, eV.next, need_yes role, (fwd_take (chunks_length cm)).next]
  dsimp only
  rw [(fwd_take (n := K.size * 1920) (by rw [h, hs])).last, run_bind, show (Signer.message true (some mu) []).run = some (.ok (mu, [])) from by
    unfold Signer.message; simp only [if_true]; rw [some_next, done_nil]; rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [slot, some_next, need_yes (chunk_fn cm s)]
  exact ⟨_, _, _, run_pure _ _⟩
omit hs in
theorem score_one (z : Attempt) (hz : z.void = false ∧ z.latent = latent₀) (ct mu) (sd : Sd) (cm : Slot Γ → Dig) (padded : Bytes) (w)
    (h : padded.length = 1920) (hw : getBits (.replicate 1536 10) padded = some w) (u) (hu : dither (K.draws x.pid b 7 fresh) 0 = some u)
    (hc : ∀ a, ofFn (cm a) = commitment (input x.pid [b, K.party (K.seat b a)]) (ofFn sd)) : ∃ y d sent t,
    (K.score (picking c) x b fresh (.bound l [z] ct mu (ofFn fun a => ofFn (cm a)).flatten padded) (ofFn fun _ : Slot Γ => ofFn sd).flatten).run =
      some (.ok ((y, .scored l [z] ct [some d] sent), t)) := by
  obtain ⟨cells, ec⟩ : ∃ cells, opened x.pid b (ofFn fun a => K.party (K.seat b a)) (ofFn fun a => ofFn (cm a)).flatten
      padded (ofFn fun _ : Slot Γ => ofFn sd) = .ok cells := by
    unfold opened
    simp only [h, show 1920 / 1920 * 1536 = 1536 from rfl, hw, formed, Option.elim, List.length_ofFn]
    refine ⟨_, if_pos fun a ha => ?_⟩
    rw [ofFn_bang _ ⟨a, ha⟩, ofFn_bang _ ⟨a, ha⟩, chunk_fn cm ⟨a, ha⟩, hc]
  obtain ⟨n, es⟩ : ∃ n, Pingo.Signer.scoreOf Γ 0 pick₀ latent₀ (K.draws x.pid b 7 fresh) 0 = some (some n, u.2) := by
    have : Relation.whole (0 : Fin 128 → ℤ) = 0 := funext fun m => by simp [Relation.whole]
    rw [Pingo.Signer.scoreOf, if_pos, hu]
    · exact ⟨_, rfl⟩
    simp only [this, Relation.spin, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [zero_pow two_ne_zero, Finset.sum_const_zero]; exact sq_nonneg _
  rw [Signer.score, hp, some_next, (fwd_manyFn (take 48) (fun _ => ofFn sd) (fun x => x) fun _ => fwd_take List.length_ofFn).last, done_nil]
  simp only [ec, slot, List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, hz.1, hz.2, picking, constant, Bool.false_eq_true, if_false, es]
  exact ⟨_, (pick₀, n), _, _, rfl⟩
end One


/-- Six teams among 25 holders, by the remainder modulo 6. -/
def sixTeams : alloc.vec.Vec U64 := .from [17043521#u64, 532610#u64, 1065220#u64, 2130440#u64, 4260880#u64, 8521760#u64] (fits _ (by simp))
/-- Under the premises on the key and the engine, and with fixed draws, a fixed rotation and a steering that always picks, a keeper in a
rooted block of a ready pool replies to Commit, to Reveal as an approver, where it waits for an approver outside the signer set, and to
Score in turn, and its scored block holds a pick. -/
theorem active (hw : Words64) : ∃ (Γ : Family) (key : glaze_helped.key.Key) (K : Signer Γ) (O : Outside) (live : _), IsKey key K ∧
    MeetsEngine (partsOf key) O live ∧ ∃ (x x' : Pool) (tr : Bytes) (m : List Roots) (b : ℕ) (seed fresh r₁ r₂ r₃ y₁ y₂ y₃ ct : Bytes) (l : List Dig)
      (s₁ s₂ : Stage) (a : List Attempt) (c : Pingo.Pick × ℤ) (sent : List ℕ), x.blocks[b]? = some (.rooted seed l) ∧ fresh.length = 32 ∧
      (∃ s ∈ K.slot b, Keeps s) ∧ (∃ i, K.Waits b (number ((r₂.drop 2).take 8)) i ∧ i.val ∉ K.signers) ∧
      blocking (fun x tr _ b => K.commit O x tr b fresh) r₁ (.ready x tr m) = some (.ok y₁, s₁) ∧
      K.approve K.kid K.signers (K.party K.j) [] [] r₂ s₁ = some (.ok y₂, s₂) ∧
      blocking (fun x _ _ b => K.score O x b fresh) r₃ s₂ = some (.ok y₃, .ready x' tr m) ∧
      x'.blocks[b]? = some (.scored l a ct [some c] sent) := by
  obtain ⟨π, hπ⟩ := exists_places (T := 9) (by norm_num)
  let Γ := familyOn rows[17] π
  obtain ⟨key, σ, h, -⟩ := exists_key (Γ := Γ) hw (List.getElem_mem _) hπ (Fin.castLEEmb (show 9 ≤ 25 by norm_num)) (4 : Fin 9) true 5
    (by norm_num) .Teams nofun sixTeams public₁ (.new _)
  obtain ⟨c1, c2, c3, c4, hc, -⟩ := Eng.ownEngine hw Γ _ _ _ h.parts
  let core : Core := ⟨c1, c2, c3, c4⟩
  let K : Signer Γ := { signer (Γ := Γ) (Fin.castLEEmb (show 9 ≤ 25 by norm_num)) (4 : Fin 9) σ true 5 with blocks := 3, size := 1 }
  have inj (a : Fin 6) : (K.seat 2 a).val = a := by
    have t : K.turn 2 = 0 := Nat.mod_one 2
    show (K.turn 2 % _ + a.val) % 9 = a.val
    rw [t, Nat.zero_mod]; omega
  obtain ⟨s, slot⟩ := Option.isSome_iff_exists.1 (show (K.slot 2).isSome from List.find?_isSome.2 ⟨(4 : Fin 6), List.mem_finRange _, decide_eq_true (Fin.ext (inj 4))⟩)
  have es : K.seat 2 s = K.j := by simpa using List.find?_some slot
  have s4 : s.val = 4 := (inj s).symm.trans (congrArg Fin.val es)
  obtain ⟨u, hu⟩ := score_ends
  obtain ⟨pid, fresh, lf, ef⟩ : ∃ pid fresh : Bytes, fresh.length = 32 ∧ K.draws pid 2 7 fresh = scoreFlow :=
    ⟨.replicate 64 0, .replicate 32 0, List.length_replicate, rfl⟩
  rw [← ef] at hu
  obtain ⟨padded, lp, w, ew⟩ : ∃ padded : Bytes, padded.length = 1920 ∧ ∃ w, getBits (.replicate 1536 10) padded = some w := by
    have e : (List.replicate 1536 10).sum = 8 * 1920 := by rw [List.sum_replicate]; rfl
    exact ⟨putBits (.replicate 1536 10) [], by rw [putBits_length, e], _,
      if_pos ⟨putBits_length .., by rw [e, ← pow256]; exact (number_lt _).trans_eq (by rw [putBits_length, e])⟩⟩
  let x (u : Block) : Pool := ⟨pid, [], [], [.used, .used, u], []⟩
  let sd : Sd := fix 48 (read (K.draws pid 2 5 fresh) 0 48)
  let cm (a : Slot Γ) : Dig := fix 64 (commitment (input pid [2, K.party (K.seat 2 a)]) (ofFn sd))
  have ecm (a) : ofFn (cm a) = commitment (input pid [2, K.party (K.seat 2 a)]) (ofFn sd) := ofFn_digest ..
  obtain ⟨y₁, t₁, z, d1, d2, e1⟩ := commit_one (c := core) K (x (.rooted [] [])) [] 2 fresh [] rfl rfl slot []
  replace e1 : _ = some (Except.ok ((y₁, Block.committed [] [z] (ofFn sd) (ofFn (cm s))), t₁)) :=
    e1.trans (by rw [ecm, show ofFn sd = _ from ofFn_read .., es])
  obtain ⟨mu, emu⟩ : ∃ mu, muOf K.tr [] [] = some mu := ⟨_, if_pos (by simp)⟩
  obtain ⟨y₂, ct, t₂, e2⟩ := reveal_one K (x (.committed [] [z] (ofFn sd) (ofFn (cm s)))) [] 2 [] rfl slot [z] (ofFn sd) cm padded lp 535 (by norm_num)
    ⟨admits (n := 25) (by norm_num) (fun i hi => hi) (show _ = 5 by decide), show Nat.testBit 535 4 = true by decide⟩ mu
  obtain ⟨y₃, c, sent, t₃, e3⟩ := score_one (c := core) K (x (.bound [] [z] ct mu (ofFn fun a => ofFn (cm a)).flatten padded)) 2 fresh [] rfl slot z ⟨d1, d2⟩
    ct mu sd cm padded w lp ew u hu ecm
  refine ⟨Γ, key, K, picking core, core.live, ⟨⟨h.group.row, h.group.plan, h.group.engine, h.group.names⟩, h.set, h.seeds, h.pairs, h.turns⟩,
    hc (picking core), x (.rooted [] []), _, [], [], 2, [], fresh, two 2 ++ [], two 2 ++ (le 8 535 ++ _), _, y₁, y₂, y₃, ct, [], _, _, [z], c, sent,
    rfl, lf, ⟨s, slot, s4.le⟩, ⟨(9 : Fin 25), ⟨.inl ?_, fun ⟨a, e⟩ => ?_⟩, fun k => ?_⟩, at_two rfl e1,
    by rw [Signer.approve, if_pos ⟨rfl, rfl, rfl⟩, emu]; exact at_two rfl e2, at_two rfl e3, rfl⟩
  · rw [List.drop_left' (two_length 2), List.take_left' (le_length 8 535), number_le]
    exact (by decide : (535 % 256 ^ 8).testBit 9 = true)
  · have : (K.seat 2 a).val = 9 := congrArg Fin.val e
    have := (K.seat 2 a).2
    have : (K.seat 2 a).val < 9 := this
    omega
  · obtain ⟨p, e⟩ := of_decide_eq_true (List.mem_filter.1 k).2
    have : p.val = 9 := e
    have : p.val < 9 := p.2
    omega

end Refine.PingoHelped.Witness
