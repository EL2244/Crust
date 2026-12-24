import Refine.GyreHelpedBatch.Proof.RelayHands
import Refine.GyreHelpedBatch.Proof.KeyJoinRun
/-! # What the parties of key generation send and read -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open KeyJoin
set_option maxRecDepth 100000

variable {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256}
theorem macs_form (w : Member) (y : Party w.c) (s d body) : ∃ t, y.Tags O w t s d body ∧ y.macs O w s d body = (List.range w.c.M).flatMap t :=
  ⟨fun b => if b = w.me then List.replicate 32 0 else y.mac O w w.me b s d body,
    ⟨fun b => by beta_reduce; split_ifs; exacts [List.length_replicate, List.length_ofFn], fun _ h => if_neg h⟩, rfl⟩
theorem first_form {y : Linking} {z} (h : y.first O K = .ok z) : (z.2.n = y.n ∧ z.2.me = y.me) ∧ ∃ x : ℕ → Bytes, (∀ q, (x q).length = 1568) ∧
    z.2.freshKey y.me = K.key y.fresh ∧ (∀ q ∈ y.peers, y.enclose O K 0 (y.keys q) q = some (x q, z.2.sent q)) ∧
    z.1 = K.key y.fresh ++ (others y.n y.me).flatMap x := by
  unfold Linking.first at h
  dsimp only at h
  split_ifs at h with c1
  cases h
  refine ⟨⟨rfl, rfl⟩, fun q => if q ∈ y.peers then ((y.enclose O K 0 (y.keys q) q).getD ([], [])).1 else List.replicate 1568 0, fun q => ?_,
    Function.update_self .., fun q hq => ?_, ?_⟩
  · beta_reduce
    split_ifs with hq
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c1 q hq)
      rw [hx]; exact K.enc_length _ _ _ hx
    · exact List.length_replicate
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c1 q hq)
    simp only [Linking.put, if_pos hq, hx, Option.getD_some]
  · exact congrArg _ (List.flatMap_congr fun q hq => by rw [if_pos (show q ∈ y.peers from hq)])
theorem second_form {y : Linking} {b z} (h : y.second O K b = .ok z) : (z.2.n = y.n ∧ z.2.me = y.me) ∧ ∃ x t : ℕ → Bytes,
    (∀ q, (x q).length = 1568 ∧ (t q).length = 32) ∧ (∀ q ∈ y.peers, y.enclose O K 1 (z.2.freshKey q) q = some (x q, z.2.freshSent q) ∧
      t q = z.2.mac O (z.2.lasting q) y.me q (z.2.freshKey y.me) (z.2.freshKey q) (x q)) ∧
    z.1 = (others y.n y.me).flatMap fun q => x q ++ t q := by
  unfold Linking.second at h
  dsimp only at h
  split_ifs at h with c1
  cases h
  refine ⟨⟨rfl, rfl⟩, fun q => if q ∈ y.peers then ((y.enclose O K 1 (y.part b 3136 0 1568 q) q).getD ([], [])).1 else List.replicate 1568 0,
    fun p => y.mac O (y.ordered O "pair" p (y.sent p) ((K.dec y.own (y.part b 3136 1568 1568 p)).getD [])) y.me p (y.freshKey y.me)
      (y.part b 3136 0 1568 p) ((y.enclose O K 1 (y.part b 3136 0 1568 p) p).getD ([], [])).1, fun q => ⟨?_, List.length_ofFn⟩, fun q hq => ?_, ?_⟩
  · beta_reduce
    split_ifs with hq
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c1.2 q hq).2
      rw [hx]; exact K.enc_length _ _ _ hx
    · exact List.length_replicate
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c1.2 q hq).2
    have me : y.me ∉ y.peers := fun h => (Service.mem_peers.1 h).2 rfl
    simp only [Linking.put, if_pos hq, if_neg me, hx, Option.getD_some, true_and]
    rfl
  · exact List.flatMap_congr fun q hq => by beta_reduce; rw [if_pos (show q ∈ y.peers from hq)]
/-- Between the batches a helper stands at lists of 16 or 32 values, at an echo, or at sealed lists of 32 or 1,536 values. -/
theorem middle_form {w : Member} {j : Fin w.c.M} {y : Party w.c} (g : Good O w j y) (hp : y.phase = .middle) :
    (∃ u k, y.node O w j = .list u k ∧ (u.length = 16 ∨ u.length = 32)) ∨ (∃ k, y.node O w j = .echo k) ∨
      ∃ u k, y.node O w j = .sealed u k ∧ (u.length = 32 ∨ u.length = 1536) := by
  unfold Good at g
  rw [hp] at g
  obtain ⟨-, o, -, ⟨-, hs | ⟨δ, hs⟩ | ⟨δ, hs⟩ | hs⟩ | ⟨-, hs⟩⟩ := g
  · exact .inl ⟨_, _, hs 0, .inl (by simp)⟩
  · exact .inr (.inl ⟨_, hs 0⟩)
  · exact .inl ⟨_, _, hs 0, .inr (by simp)⟩
  · exact .inr (.inr ⟨_, _, hs 0, .inl (by simp)⟩)
  · exact .inr (.inr ⟨_, _, hs 0, .inr (by rw [List.length_map, List.length_ofFn])⟩)
theorem spoken_form {w : Member} {j : Fin w.c.M} {y z : Party w.c} {r} (s : y.speak O w j = .ok (r, z)) (g : Good O w j z)
    (hp : z.phase = .middle) : (∃ u k, z.node O w j = .list u k ∧ u.length ≤ 32 ∧ r = 19 :: wire (u.map (·.1))) ∨
    ∃ v s t, ((∃ k, z.node O w j = .echo k ∧ v = [] ∧ s = 4) ∨ ∃ u k, z.node O w j = .sealed u k ∧ v = u.map (·.1) ∧ s = z.seals w) ∧
      v.length ∈ [0, 32, 1536] ∧ z.Tags O w t s z.dg (three v) ∧ r = 20 :: wire v ++ (List.range w.c.M).flatMap t := by
  have m := middle_form g hp
  rcases speaks s with ⟨v, k, n, rfl, rfl⟩ | ⟨k, n, rfl, rfl⟩ | ⟨v, k, n, -, rfl, rfl⟩ | ⟨_, _, _, -, rfl⟩
  · rw [n] at m
    rcases m with ⟨u, _, e, hu⟩ | ⟨_, e⟩ | ⟨_, _, e, -⟩ <;> cases e
    exact .inl ⟨_, _, n, by omega, rfl⟩
  · obtain ⟨t, ht, e⟩ := macs_form (O := O) w z 4 z.dg (three [])
    exact .inr ⟨[], 4, t, .inl ⟨k, n, rfl, rfl⟩, by simp, ht, by rw [e]⟩
  · rw [n] at m
    rcases m with ⟨u, _, e, hu⟩ | ⟨_, e⟩ | ⟨_, _, e, hu⟩ <;> cases e
    obtain ⟨t, ht, e⟩ := macs_form (O := O) w z (z.seals w) z.dg (three (v.map (·.1)))
    exact .inr ⟨v.map (·.1), _, t, .inr ⟨_, _, n, rfl, rfl⟩, by rw [List.length_map]; rcases hu with hu | hu <;> simp [hu], ht, by rw [e]⟩
  · cases hp
theorem received {w : Member} {y : Party w.c} {i b z} (h : y.receive O w i b = .ok z) : z.2.link = y.link ∧ z.2.phase = .done := by
  unfold Party.receive at h
  split at h
  · dsimp only at h; split_ifs at h; cases h; exact ⟨rfl, rfl⟩
  · cases h
/-- A round keeps the number of parties and the party's own number in the links. -/
theorem round_link (w : Member) (y : Party w.c) (b) : (y.round O K w b).2.link.n = y.link.n ∧ (y.round O K w b).2.link.me = y.link.me := by
  by_cases early : y.phase = .start ∨ y.phase = .keys ∨ y.phase = .ciphers
  · unfold Party.round
    rcases early with hp | hp | hp <;> simp only [hp]
    · split_ifs
      · cases e : y.link.first O K
        exacts [⟨rfl, rfl⟩, (first_form e).1]
      · exact ⟨rfl, rfl⟩
    · cases e : y.link.second O K b
      exacts [⟨rfl, rfl⟩, (second_form e).1]
    · cases y.link.third O K b <;> exact ⟨rfl, rfl⟩
  by_cases hm : w.me < w.c.M
  · have t := KeyJoin.turn (O := O) (j := ⟨w.me, hm⟩) rfl K y b
    generalize y.round O K w b = z at t
    cases t with
    | early _ _ _ _ _ hp => exact absurd hp early
    | drawn _ _ _ _ _ _ s => rcases spoken s with rfl | rfl <;> exact ⟨rfl, rfl⟩
    | middle _ y₁ _ _ e s =>
      have a : (y₁.toss O w ⟨w.me, hm⟩).link = y.link := by
        have : y₁.link = y.link := by
          rcases hears e with ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, rfl⟩
          iterate 2 rfl
          unfold sealedAs; dsimp only; split_ifs <;> rfl
        rcases tosses (O := O) (j := ⟨w.me, hm⟩) y₁ with ⟨_, _, _, -, q⟩ | q <;> rw [q] <;> exact this
      rcases spoken s with rfl | rfl <;> exact ⟨congrArg _ a, congrArg _ a⟩
    | _ => exact ⟨rfl, rfl⟩
  · unfold Party.round
    cases hp : y.phase <;> simp only [hp, dif_neg hm, reduceCtorEq, or_false, false_or, not_true] at early ⊢ <;> try exact ⟨trivial, trivial⟩
    all_goals
      split_ifs
      · split
        · rename_i e; exact ⟨congrArg _ (received e).1, congrArg _ (received e).1⟩
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
theorem after_link (w : Member) (l) : (w.after O K raw l).link.n = w.c.parties ∧ (w.after O K raw l).link.me = w.me := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton l b ih => rw [after_snoc']; exact ⟨(round_link ..).1.trans ih.1, (round_link ..).2.trans ih.2⟩
/-- A party that is no helper never stands between the batches, and leaves batch 2 for no last reply. -/
theorem holder_phase {w : Member} (hm : ¬ w.me < w.c.M) (y : Party w.c) (b) {r} (h : (y.round O K w b).1 = .ok r) :
    (y.round O K w b).2.phase ≠ .middle ∧ (y.phase = .products → (y.round O K w b).2.phase ≠ .final) := by
  unfold Party.round at h ⊢
  cases hp : y.phase <;> simp only [hp, dif_neg hm, if_neg hm] at h ⊢
  · split_ifs
    · cases y.link.first O K <;> exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩
  · cases y.link.second O K b <;> exact ⟨nofun, nofun⟩
  · cases y.link.third O K b <;> exact ⟨nofun, nofun⟩
  any_goals cases h
  all_goals
    split_ifs
    · split
      · rename_i e; rw [(received e).2]; exact ⟨nofun, fun _ => nofun⟩
      · exact ⟨nofun, fun _ => nofun⟩
    · exact ⟨nofun, nofun⟩
theorem partiesSend_hold : PartiesSend := by
  intro O K raw w l b r c y z h
  have lk : y.link.n = c.parties ∧ y.link.me = w.me := after_link w l
  refine ⟨lk, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hz => ?_, fun hp hz => ?_⟩
  · simp only [z, Party.round, hp] at h ⊢
    split_ifs at h ⊢
    cases e : y.link.first O K <;> rw [e] at h <;> cases h
    obtain ⟨-, x, hx, q₁, q₂, q⟩ := first_form e
    exact ⟨x, hx, lk.2 ▸ q₁, q₂, by beta_reduce; rw [q, lk.1, lk.2]; rfl⟩
  · simp only [z, Party.round, hp] at h ⊢
    cases e : y.link.second O K b <;> rw [e] at h <;> cases h
    obtain ⟨-, x, t, hx, q₁, q⟩ := second_form e
    exact ⟨x, t, hx, lk.2 ▸ q₁, by beta_reduce; rw [q, lk.1, lk.2]⟩
  · simp only [z, Party.round, hp] at h ⊢
    cases e : y.link.third O K b <;> rw [e] at h <;> cases h
    exact ⟨rfl, _, (forms_hold (B := fun _ => []) O w _).1, fun j => by beta_reduce; rw [(helper_iff ..).2 rfl]; rfl, rfl⟩
  · by_cases hm : w.me < w.c.M
    swap; · exact absurd hz (holder_phase hm y b h).1
    have g : Good O w ⟨w.me, hm⟩ z := by
      have := after_good (O := O) (w := w) (j := ⟨w.me, hm⟩) K raw rfl (l ++ [b])
      rwa [after_snoc'] at this
    have t : Turn O w ⟨w.me, hm⟩ y b (y.round O K w b) := KeyJoin.turn rfl K y b
    refine ⟨⟨w.me, hm⟩, rfl, ?_⟩
    simp only [z] at g hz ⊢
    generalize y.round O K w b = z at *
    cases t with
    | drawn _ _ _ _ _ _ s | middle _ _ _ _ _ s => cases h; exact spoken_form s g hz
    | same | fails => cases h
    | early _ _ _ _ _ _ q => rcases q with rfl | rfl | rfl <;> cases hz
    | one _ q | two _ q => cases q.symm.trans hz
    | deals | finish | ends => cases hz
  · by_cases hm : w.me < w.c.M
    swap; · exact absurd hz ((holder_phase hm y b h).2 hp)
    have t : Turn O w ⟨w.me, hm⟩ y b (y.round O K w b) := KeyJoin.turn rfl K y b
    simp only [z] at hz ⊢
    generalize y.round O K w b = z at *
    cases t with
    | same | fails => cases h
    | early _ _ _ _ _ q => rcases q with q | q | q <;> cases q.symm.trans hp
    | deals _ _ q | one _ q | drawn _ _ _ q | middle _ _ _ q | ends q => cases q.symm.trans hp
    | two _ q => cases q.symm.trans hz
    | finish =>
      cases h
      generalize e : Party.finish O w _ _ = f
      have ⟨e1, d, e2⟩ : f.1 = f.2.last O w ∧ ∃ d : Dig, f.2.dg = ofFn d := by subst e; exact ⟨rfl, _, rfl⟩
      obtain ⟨t, ht, q⟩ := macs_form (O := O) w f.2 2 (ofFn f.2.kid) (keyImage f.2.rho f.2.t)
      refine ⟨t, ht, ?_⟩
      dsimp only
      rw [e1, Party.last, q, e2]
      split_ifs with sh
      · rw [List.append_nil]
      · refine ⟨d, _, _, _, ⟨?_, fun i => ?_⟩, ⟨rfl, rfl, fun i => ⟨rfl, rfl⟩⟩, rfl⟩
        · rw [List.length_map, List.length_range]
        unfold Deal.maskSent; split_ifs with g
        · rfl
        · rw [List.length_map, List.length_range]

theorem handed_small (w : Member) (i : Fin w.c.N) (x : Party.Handed w.c i) : x.bytes.length < 2 ^ 31 := by
  obtain ⟨⟨-, -, v1⟩, -, ⟨-, v2⟩, -⟩ := w.valid
  have hh : w.c.handed ≤ 2884864 := by unfold Committee.handed; omega
  have : ((ofFn fun a => wire (x.v a) ++ wire (x.m a) ++ ofFn (x.tag a)).flatten).length ≤ w.c.M * 16588008 := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    refine le_trans (Finset.sum_le_card_nsmul _ _ 16588008 fun a _ => ?_) (by simp)
    obtain ⟨h1, h2⟩ := x.lengths a
    simp only [Function.comp, List.length_append, wire_length, List.length_ofFn, h1, h2]
    split_ifs <;> omega
  simp only [Party.Handed.bytes, List.length_append, wire_length, List.length_ofFn]
  omega
theorem helped {w : Member} {y : Party w.c} {j : Fin w.c.M} {b z} (hj : j.val = w.me) (hp : y.phase = .deals ∨ y.phase = .final)
    (h : y.helps O w j b = .ok z) : y.round O K w b = (.ok z.1, z.2) := by
  have hm : w.me < w.c.M := hj ▸ j.2
  obtain rfl : j = ⟨w.me, hm⟩ := Fin.ext hj
  unfold Party.round
  rcases hp with hp | hp <;> simp only [hp, dif_pos hm, h]
theorem takes {w : Member} {y : Party w.c} {j : Fin w.c.M} {b v} (hj : j.val = w.me) (hp : y.phase = .deals) (h : readDealings O w y j b = some v) :
    (y.round O K w b).1.isOk ∧ ∀ p : Fin w.c.parties, (y.round O K w b).2.got p = v p := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [helped hj (.inl hp) (by
    unfold Party.helps
    simp only [hp]
    erw [hx]
    simp only [Party.relay, Helper.round, Helper.new, if_true]
    rfl)]
  exact ⟨rfl, fun p => dif_pos p.2⟩
theorem partiesRead_hold : PartiesRead := by
  intro O K w y b k z
  refine ⟨fun e x hp h ok => ?_, fun x t hp h ok => ?_, fun j hj => ⟨fun v => takes hj, fun u n L nd rd own fit => ?_,
    fun n L τ nd rd e ok => ?_, fun u n L τ nd rd e ok fit => ?_, fun t hp h ok => ?_⟩, fun i x hx => ⟨?_, fun hm hp he ht => ?_⟩⟩
  · have e : y.link.second O K b = _ := if_pos ⟨h.1, fun p hp => by beta_reduce; rw [(h.2 p hp).1, (h.2 p hp).2]; exact ok p hp⟩
    simp only [z, Party.round, hp, e, Except.map]
    refine ⟨rfl, fun p hp => ?_⟩
    simp only [Linking.put, if_pos (show p ∈ y.link.peers from hp)]
    exact ⟨(h.2 p hp).1, by rw [(h.2 p hp).2]⟩
  · have e : y.link.third O K b = _ := (if_neg (not_not.2 h.1)).trans ((if_neg (not_not.2 fun p hp => by
      rw [(h.2 p hp).1, (h.2 p hp).2]; exact (ok p hp).1)).trans (if_pos fun p hp => by rw [(h.2 p hp).1]; exact (ok p hp).2))
    simp only [z, Party.round, hp, e, Except.map]
    refine ⟨rfl, rfl, fun p hp => ?_⟩
    simp only [Linking.put, if_pos (show p ∈ y.link.peers from hp)]
    rw [(h.2 p hp).1]
  · exact ⟨_, by rw [Party.hear, nd]; dsimp only; rw [rd]; dsimp only; rw [if_neg (not_not.2 own), if_pos fit], rfl⟩
  · have s : y.unsealed O w j 4 [] b = .ok (L, y.absorb O w ((ofFn L).flatMap three)) := by rw [Party.unsealed]; erw [rd]; exact if_pos ⟨e, ok⟩
    exact ⟨_, by rw [Party.hear, nd]; dsimp only; rw [s]; rfl, rfl⟩
  · have s : y.unsealed O w j (y.seals w) (u.map (·.1)) b = .ok (L, y.absorb O w ((ofFn L).flatMap three)) := by
      rw [Party.unsealed, List.length_map, rd]; exact if_pos ⟨e, ok⟩
    refine ⟨_, by rw [Party.hear, nd]; dsimp only; rw [s]; exact if_pos fit, ?_⟩
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · exact helped hj (.inr hp) (z := ([], _)) (by
      rw [Party.helps, hp]
      exact (if_neg (not_not.2 h.1)).trans (if_pos fun a ha => (h.2 a).trans (ok a ha)))
  · have e : x.bytes = b := by
      rw [Option.mem_def, GyreHelped.read] at hx
      split_ifs at hx with g
      cases hx; exact g.choose_spec
    exact e ▸ handed_small w i x
  · obtain ⟨y', e, e1, e2, e3⟩ : ∃ y' : Party w.c, y.receive O w i b = .ok ([], y') ∧ y'.phase = .done ∧ y'.rho = x.rho ∧ y'.t = x.t :=
      ⟨_, by rw [Party.receive, Option.mem_def.1 hx]; exact (if_neg he).trans (if_pos ht), rfl, rfl, rfl⟩
    have h2 : w.me - w.c.M < w.c.N := by have := i.2; omega
    have ei : (⟨w.me - w.c.M, h2⟩ : Fin w.c.N) = i := Fin.ext (by simp [hm])
    simp only [z, Party.round, hp, dif_neg (show ¬ w.me < w.c.M by omega), dif_pos h2, ei, e, e1, e2, e3, and_self]
theorem dealtAsSent_holds : DealtAsSent := by
  intro O K c v task own seed keys y B w hB j q hq hp
  let V (p b : ℕ) : List Fq := if h : p < c.parties then
    ((c.helper b).map (Party.sent O (w ⟨p, h⟩) (y ⟨p, h⟩) p (Member.values O (w ⟨p, h⟩)))).getD [] else []
  obtain ⟨l, b, e, n, g, rd⟩ := (forms_hold (B := B) O (w q) (y q)).2 V j fun p hp => ⟨fun b => by
      simp only [V, dif_pos (show p < c.parties from hp)]
      exact (forms_hold (B := B) O (w ⟨p, hp⟩) (y ⟨p, hp⟩)).1 b, by
      rw [show B p = _ from hB ⟨p, hp⟩]
      simp only [V, dif_pos (show p < c.parties from hp)]
      rfl⟩
  obtain ⟨ok, got⟩ := takes (K := K) (w := w q) hq.symm hp rd
  refine ⟨l, b, e, n, g, ok, fun p => (got p).trans ?_⟩
  simp only [V, dif_pos p.2]
  rw [(helper_iff c j j).2 rfl]
  rfl
end Refine.GyreHelpedBatch.Relay
