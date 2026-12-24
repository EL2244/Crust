import Refine.Pingo.Proof.Plays.Chunks
/-! # Reveal -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ}

theorem cells_length (x : Cells) : (W.putCells x).length = W.L.size * 1536 := by
  simp only [World.putCells, List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
theorem padded_length (n : ℕ) (l) : (putBits (.replicate (n * 1536) 10) l).length = n * 1920 := by
  rw [putBits_length, List.sum_replicate, smul_eq_mul]; omega
theorem filter_flat {α : Type} {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → List α) :
    ((List.finRange n).filter fun a => p a).flatMap f = (ofFn fun a => if p a then f a else []).flatten := by
  rw [List.ofFn_eq_map]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => by_cases q : p a <;> simp [q, ih]
theorem xor_zero (s : Bytes) (h : s.length = 48) : List.zipWith (· ^^^ ·) s (ofFn (0 : Sd)) = s :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by
    rw [List.getElem_zipWith, List.getElem_ofFn]
    exact Fin.ext (by show (s[i].val ^^^ 0) % 256 = _; rw [Nat.xor_zero, Nat.mod_eq_of_lt s[i].2])
theorem cover_yes {b ct p} (q : W.K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p) : W.cover b ct p =
    fix 48 (read (stream cshake "pingo/cover" [ofFn ct, two (W.L.S p), two (W.L.S W.K.j), ofFn (fix 32 (W.K.gate p (ofFn ct) p W.K.j))]) 0 48) := if_pos q
theorem cover_no {b ct p} (q : ¬ (W.K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p)) : W.cover b ct p = 0 := if_neg q
theorem fold_covers (A : W.Agree) (b : ℕ) (ct : Dig) : ∀ (l : List (Place Γ)) (s : Bytes), s.length = 48 →
    (l.filter fun p => W.K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p).foldl
      (fun sd p => covered (ofFn ct) (W.K.party p) (W.K.party W.K.j) (W.K.gate p (ofFn ct) p W.K.j) sd) s =
    l.foldl (fun s p => List.zipWith (· ^^^ ·) s (ofFn (W.cover b ct p))) s := by
  intro l
  induction l with
  | nil => intro _ _; rw [List.filter_nil, List.foldl_nil, List.foldl_nil]
  | cons p l ih =>
    intro s h
    rw [List.filter_cons, List.foldl_cons]
    by_cases q : W.K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p
    · have e : covered (ofFn ct) (W.K.party p) (W.K.party W.K.j) (W.K.gate p (ofFn ct) p W.K.j) s = List.zipWith (· ^^^ ·) s (ofFn (W.cover b ct p)) := by
        rw [cover_yes q, ofFn_read, covered, party_eq A, party_eq A, Signer.gate, ofFn_read]
      rw [if_pos (decide_eq_true q), List.foldl_cons, e]
      exact ih _ (by simp [h])
    · rw [if_neg (by simpa using q), cover_no q, xor_zero s h]
      exact ih s h
theorem does_mu (A : W.Agree) {b res v} (m : Bytes) :
    Act' W b res (fips (Common.digest call W.key.pk m)) v (Fips204.real.h (W.K.tr ++ m) 64) v := by
  have t (y : Bytes) : Common.take 64 (fun i => Fips204.real.H y i.val) = Fips204.real.h y 64 :=
    List.ext_getElem (by rw [Common.take, Fips204.Xof.h, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i h1 h2 => by
      simp only [Common.take, Fips204.Xof.h, List.getElem_take, List.getElem_ofFn]
  refine does_fips ((Can.ask _).seq ((Can.ask _).seq ((Can.ret _).to ?_)))
  rw [t, t, A.tr]
theorem can_gate (A : W.Agree) {b res} (ct : Dig) (o i k : Place Γ) (G) (hG : {W.L.S W.K.j, W.L.S o} = G) :
    Can (W.table b res) (ask (.read G (.gate ct (W.L.S i) (W.L.S k)))) (fix 32 (W.K.gate o (ofFn ct) i k)) := by
  obtain ⟨s, e⟩ := read_pair (b := b) (res := res) o G hG (.gate ct (W.L.S i) (W.L.S k))
  refine (can_ask _).to (e.trans ?_)
  rw [Signer.gate, party_eq A, party_eq A]; rfl

theorem follows_reveal : FollowsAt Γ (fun y => ∃ n b c s, y = .reveal n b c s) := by
  rintro W ok fresh s z v _ x ⟨n, b, cm, sum, rfl⟩ A hs ⟨r0, hr, h1, h2⟩ ⟨rfl, hz⟩
  have hr : ok n = some r0 := hr
  rw [World.request, List.append_assoc, World.step]
  refine block_follows (b := b) hs rfl fun x u m tr _ hR r hq => ?_
  simp only [hr, Option.elim] at hq
  have size := A.layout.2.2.2
  set mu := Fips204.real.h (W.K.tr ++ format (r0.2.1, r0.2.2)) 64
  rw [Signer.reveal, Option.mem_def, need_yes (by omega), (fwd_take (chunks_length cm)).next] at hq
  have lead {out y' v'} (d : Act' W b none (Pingo.reveal W.L W.K.j u tr b mu cm sum (u.block b)) v (out, y') v') :
      Act' W b none (_root_.Pingo.blocking W.key W.L W.K.j u m tr b ok (.reveal n b cm sum) (u.block b)) v (out, y') v' := by
    simp only [_root_.Pingo.blocking, hr, Option.elim, if_pos h1]
    exact (does_mu A _).seq d
  have hb := hR.block
  generalize x.blocks[b.val]! = blk at hq hb
  generalize eb : u.block b = y at hb lead
  cases blk <;> cases y <;> try exact hb.elim
  case idle.idle =>
    rcases sum with c | g
    · dsimp only [Sum.elim] at hq
      have l := padded_length W.L.size (W.putCells c)
      rw [A.layout.2.2.1] at size
      rw [← List.take_append_drop 64 (putBits _ _), (fwd_take (by rw [List.length_take]; omega)).next,
        done_more _ (fun e => by have := congrArg List.length e; rw [List.length_drop, List.length_nil] at this; omega)] at hq
      cases hq
      exact Matches.refuse (eb ▸ lead (Does.ret _ _))
    · dsimp only [Sum.elim] at hq
      rw [(fwd_take List.length_ofFn).last, done_nil] at hq
      cases hq
      let ct : Dig := fix 64 (W.point (.content tr b mu cm g))
      have ec : content (ofFn tr) b mu (ofFn fun a => ofFn (cm a)).flatten (ofFn g) = ofFn ct := (ofFn_digest _ _).symm
      let gs (a : Slot Γ) : Option Salt := if Keeps a then some (fix 32 (W.K.gate (Γ.seat W.K.j b a) (ofFn ct) W.K.j (Γ.seat W.K.j b a))) else none
      refine ⟨some (.gates gs), .approved ct, v, eb ▸ lead ((does_dig (.content tr b mu cm g)).seq ((Does.forAll _ gs _ fun a => ?_).seq (Does.ret _ _))),
        Apart.rfl, ⟨hb, ec⟩, ?_⟩
      · simp only [gs]
        split
        · exact (does_act (x := .gate ct _) ((can_gate A ct _ _ _ _ rfl).on _)).on _
        · exact Does.ret _ _
      · show _ = (ofFn fun a => (gs a).elim [] ofFn).flatten
        rw [ec, filter_flat]
        dsimp only
        congr 2; funext a
        simp only [gs]
        split
        · exact (ofFn_read _ _ _).symm
        · rfl
  case committed.committed l a sd own y own' =>
    obtain ⟨act, hl, ha, rfl, rfl⟩ := hb
    rcases sum with c | g
    · dsimp only [Sum.elim] at hq
      obtain ⟨t, ht⟩ := act
      rw [(fwd_take (by rw [padded_length, A.layout.2.2.1])).last, done_nil, (slot_iff A b t).2 ht, some_next, chunk_fn] at hq
      have own_iff : (∀ a, Γ.seat W.K.j b a = W.K.j → cm a = own') ↔ ofFn (cm t) = ofFn own' := by
        rw [List.ofFn_injective.eq_iff]
        exact ⟨fun h => h t ht, fun h a e => seat_inj A _ b (e.trans ht.symm) ▸ h⟩
      by_cases q : ofFn (cm t) = ofFn own'
      · rw [need_yes q] at hq
        cases hq
        let sm : Dig := fix 64 (W.point (.sum u.pid b c))
        let ct : Dig := fix 64 (W.point (.content tr b mu cm sm))
        have ec : content (ofFn tr) b mu (ofFn fun a => ofFn (cm a)).flatten
            (sumName x.pid b (putBits (.replicate (W.L.size * 1536) 10) (W.putCells c))) = ofFn ct := by
          rw [hR.pid, sumName, ← ofFn_digest]; exact (ofFn_digest _ _).symm
        refine ⟨some (.sd (v.sd b + ∑ p, W.cover b ct p)), .bound y ct mu cm c, v, eb ▸ lead ?_, Apart.rfl, ⟨⟨t, ht⟩, hl, ha, ec, rfl, rfl, rfl⟩,
          _, m, tr, y, ct, mu, cm, c, rfl, ?_, ?_⟩
        · rw [Pingo.reveal, if_pos ⟨own_iff.2 q, hz c rfl⟩]
          refine (does_dig (.sum u.pid b c)).seq ((does_dig (.content tr b mu cm sm)).seq
            ((does_act (x := .reply ct b) ((Can.forAll _ (W.cover b ct) fun p => ?_).on _)).seq (Does.ret _ _)))
          split
          · exact ((can_gate A ct p p W.K.j _ (Finset.pair_comm _ _)).seq (can_ora _)).to (cover_yes ‹_›).symm
          · exact (Can.ret _).to (cover_no ‹_›).symm
        · rw [show Fin.ofNat (2 ^ 16) b.val = b from Fin.ext (Nat.mod_eq_of_lt b.2)]; exact Function.update_self ..
        · rw [add_sub_cancel_right, ← fold_covers A b ct _ _ List.length_ofFn, ← ec]
      · rw [need_no q] at hq
        cases hq
        refine Matches.refuse (eb ▸ lead ?_)
        rw [Pingo.reveal, if_neg fun h => q (own_iff.1 h.1)]; exact Does.ret _ _
    · dsimp only [Sum.elim] at hq
      rw [run_bind, run_take, if_neg (by rw [List.length_ofFn]; omega)] at hq
      cases hq
      exact Matches.refuse (eb ▸ lead (Does.ret _ _))
  all_goals (cases hq; exact Matches.refuse (by rw [eb]; exact lead (by rcases sum with _ | _ <;> exact Does.ret _ _)))

theorem cells_of (l : List ℕ) (hl : l.length = W.L.size * 1536) (h : ∀ i < l.length, l[i]! < 2 ^ 10) :
    ∃ c : Cells, W.putCells c = l ∧ ∀ k, W.L.size ≤ k → c k = 0 := by
  refine ⟨fun k => if k < W.L.size then fun i => (l[k.val * 1536 + i.val]! : ℕ) else 0, ?_, fun k hk => if_neg (not_lt.2 hk)⟩
  refine List.ext_getElem (by rw [cells_length, hl]) fun i h1 h2 => ?_
  have d : i / 1536 < W.L.size := by omega
  have e : (Fin.ofNat (2 ^ 16) (i / 1536)).val = i / 1536 := Nat.mod_eq_of_lt (d.trans W.L.size.2)
  have s : i / 1536 * 1536 + i % 1536 = i := by omega
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2]
  conv_lhs => rw [← s, World.putCells, flat_bang _ 1536 (fun _ => List.length_ofFn) _ _ _ d (Nat.mod_lt _ (by norm_num))]
  refine (ofFn_bang _ (⟨i % 1536, Nat.mod_lt _ (by norm_num)⟩ : Fin (6 * 256))).trans ?_
  rw [if_pos (show _ < W.L.size from (e.symm ▸ d : (Fin.ofNat (2 ^ 16) (i / 1536)).val < W.L.size.val)), e]
  dsimp only
  rw [s]; exact ZMod.val_cast_of_lt (h i h2)
theorem decodes_reveal : DecodesAt Γ (fun y => ∃ n b c s, y = .reveal n b c s) := by
  rintro W ok fresh s z v _ x r s' ⟨n, b0, cm0, sum0, rfl⟩ A hs h
  rw [World.step] at h
  obtain ⟨b, body, p, u, m, tr, q, rfl, rfl, -, g0⟩ := block_ok hs h
  generalize p.blocks[b.val]! = blk at g0
  obtain ⟨_, _, h1, g1⟩ := bind_ok g0
  obtain ⟨-, rfl⟩ := need_ok h1
  obtain ⟨cms, s1, h1, g2⟩ := bind_ok g1
  obtain ⟨l, rfl⟩ := take_ok h1
  obtain ⟨cm, rfl⟩ := chunks 64 _ cms l
  cases blk <;> try cases g2
  · obtain ⟨g, _, h1, g3⟩ := bind_ok g2
    obtain ⟨_, _, h2, -⟩ := bind_ok g3
    obtain ⟨rfl, -⟩ := done_ok h2
    obtain ⟨lg, rfl⟩ := take_ok h1
    exact ⟨.reveal n b cm (.inr (fix 64 g)), rfl, id, by rw [World.request, Sum.elim_inr, ofFn_fix _ _ lg]; simp, fun _ e => by cases e⟩
  · obtain ⟨g, _, h1, g3⟩ := bind_ok g2
    obtain ⟨_, _, h2, -⟩ := bind_ok g3
    obtain ⟨rfl, -⟩ := done_ok h2
    obtain ⟨lg, rfl⟩ := take_ok h1
    rw [A.layout.2.2.1] at lg
    have sm : (List.replicate (W.L.size * 1536) 10).sum = 8 * g.length := by rw [List.sum_replicate, smul_eq_mul]; omega
    obtain ⟨w, hw⟩ : ∃ w, getBits (.replicate (W.L.size * 1536) 10) g = some w :=
      ⟨_, if_pos ⟨by rw [sm]; omega, by rw [sm, ← pow256]; exact number_lt g⟩⟩
    obtain ⟨w1, w2, rfl⟩ := (getBits_iff ..).1 hw
    rw [List.length_replicate] at w1 w2
    obtain ⟨c, rfl, hc⟩ := cells_of (W := W) w w1 fun i hi => by
      have := w2 i (w1 ▸ hi)
      rwa [getElem!_pos (List.replicate _ 10) i (by simpa [w1] using hi), List.getElem_replicate] at this
    exact ⟨.reveal n b cm (.inl c), rfl, id, by rw [World.request, Sum.elim_inl]; simp, fun _ e => by cases e; exact hc⟩
end Pl

end Refine.Pingo
