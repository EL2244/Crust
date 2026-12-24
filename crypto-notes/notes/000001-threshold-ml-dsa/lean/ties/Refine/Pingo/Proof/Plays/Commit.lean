import Refine.Pingo.Proof.Plays.Folds
/-! # Commit -/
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
variable {Γ : Family}
open _root_.JointTest (parts)
open Bk
namespace Bk

theorem padded (x : Common.Pad 10) (g : ℕ → ℕ) : (ofFn fun c => (x c).val).mapIdx (fun c y => (g c + y) % 1024) =
    ofFn fun c => (x c + (g c.val : ZMod (2 ^ 10))).val := by
  refine List.ext_getElem (by rw [List.length_mapIdx, List.length_ofFn, List.length_ofFn]) fun i h1 h2 => ?_
  rw [List.getElem_mapIdx, List.getElem_ofFn, List.getElem_ofFn, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.add_comm]
  rfl

theorem does_cells {W : World Γ} {b₀ res} {v : Vault Γ} (pid : Dig) (b k : Serial) (w) {q : Secret Γ} (hq : v.att b k = some q) {y h}
    (hy : (y, h) ∈ (Γ.draws.commit W.key.1.2 (W.part (W.L.team b)) w q.leaf q.held).support) :
    Act' W b₀ res (act (.cells pid b k w)) v (JointTest.cells (Common.image W.key.1.2 (parts y)) + padOf pid b (W.L.S W.K.j) (v.sd b) k)
      (v.put b k { q with nonce := y, held := h }) := by
  refine does_act ?_
  rw [Vault.answer, hq, Option.elim]
  refine (Can.draw hy).seq ?_
  dsimp only
  refine Can.seq (can_pad pid b (W.L.S W.K.j) (v.sd b) k) ?_
  exact Can.ret _

end Bk
theorem follows_commit : FollowsAt Γ (fun y => ∃ b, y = .commit b) := by
  rintro W ok fresh s z v _ x ⟨b, rfl⟩ A hs - he
  obtain rfl : x = two b.val ++ [] := he.trans (List.append_nil _).symm
  rw [World.step]
  refine block_follows hs rfl fun p u m tr _ R r hr => ?_
  have hb := R.block
  generalize p.blocks[b.val]! = blk at hb hr
  rcases e : u.block b with _ | _ | y | _ | _ | _ | _ | _ <;> rw [e] at hb <;> cases blk <;> try exact hb.elim
  case rooted.rooted seed leaves =>
    obtain ⟨act, hl, fx, hfx, fl, hf⟩ := hb
    obtain ⟨s, hs⟩ := act
    rw [Option.mem_def, Signer.commit, done_nil, A.part b ⟨s, hs⟩, some_next, (slot_iff A b s).2 hs, some_next, R.pid, Option.mem_def.1 hfx,
      ends_next] at hr
    dsimp only at hr
    generalize hY : List.foldlM (m := Option) _ _ fx.zipIdx = Y at hr
    rcases Y with _ | Y
    · cases hr
    rw [ends_next] at hr
    cases hr
    generalize W.K.draws (ofFn u.pid) b 5 fresh = f at hY ⊢
    obtain ⟨E, e1, hE⟩ := fold_opt _ (fun z a => ∃ w l i i' n i'', W.O.twist (ofFn tr) b z.2 (W.K.party W.K.j) = some w ∧
        W.O.latent z.1.1 w f i = some (l, i') ∧ W.O.nonce (b.val % Γ.turns) l f i' = some (n, i'') ∧
        a = ((⟨z.1.1, z.1.2, W.O.void w, l, n.1⟩ : Attempt), n.2)) (fun Y i z r h => by
      obtain ⟨w, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨n, h3, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨_, rfl, w, l.1, i, l.2, n.1, n.2, h1, h2, h3, rfl⟩) _ _ _ _ hY
    rw [List.nil_append] at e1
    obtain ⟨el, hE⟩ := zip_at hE
    rw [fl] at el
    have each (k : Serial) (hk : k < W.L.size) : ∃ (q : Secret Γ) (w : latent.Twist) (n : Pingo.Nonce) (h' : Γ.draws.Held) (a : Attempt),
        v.att b k = some q ∧ W.O.twist (ofFn tr) b k (W.K.party W.K.j) = some w ∧
        (n, h') ∈ (Γ.draws.commit W.key.1.2 (W.part (W.L.team b)) (W.toW w) q.leaf q.held).support ∧
        E[k.val]? = some (a, ofFn fun c => (JointTest.cells (Common.image W.key.1.2 (parts n)) c).val) ∧
        q.leaf = leafOf a.fixed ∧ ofFn q.salt = a.salt ∧ W.kept a.latent h' ∧ a.nonce = Common.modq (parts n).1 ∧ a.void = W.O.void w := by
      have k1 : k.val < fx.length := fl ▸ hk
      have k2 : k.val < E.length := el ▸ hk
      obtain ⟨q, hq, q1, q2, q3⟩ := hf k _ (List.getElem?_eq_getElem k1)
      obtain ⟨w, l, i, i', n, i'', h1, h2, h3, h4⟩ := hE k k1 k2
      obtain ⟨n', h', c1, c2, c3⟩ := A.commit _ _ w f i l i' b n i'' ⟨s, hs⟩ ⟨_, _, _, _, h1⟩ q3 h2 h3
      rw [← q1] at c1
      refine ⟨q, w, n', h', ⟨fx[k.val].1, fx[k.val].2, W.O.void w, l, n.1⟩, hq, h1, c1, ?_, q1, q2, c2, congrArg Prod.fst c3, rfl⟩
      have c4 := (Prod.ext_iff.1 c3).2
      dsimp only at c4
      rw [List.getElem?_eq_getElem k2, h4, ← c4]
    choose q w n h' a c1 c2 c3 c4 c5 c6 c7 c8 c9 using each
    let sd : Sd := fix 48 (read f 0 48)
    have esd : ofFn sd = read f 0 48 := ofFn_fix _ _ (read_len ..)
    let cells (k : Serial) : Common.Pad 10 := if hk : k < W.L.size then JointTest.cells (Common.image W.key.1.2 (parts (n k hk))) +
      padOf u.pid b (W.L.S W.K.j) sd k else 0
    let v1 : Vault Γ := { v with sd := Function.update v.sd b sd }
    let cm : Dig := fix 64 (W.point (.commit u.pid b (W.L.S W.K.j) sd))
    have ecm : commitment (input (ofFn u.pid) [b.val, W.K.party W.K.j]) (read f 0 48) = ofFn cm := by
      rw [← esd, party_eq A]; exact (commit_fix _ _).symm
    obtain ⟨v', d, i1, i2, i3⟩ := Does.upTo (g' := W.table b none) (h := Vault.serve W.key.1.2 W.part W.L W.K.j)
      (Moved b W.L.size v sd q fun k hk => { q k hk with nonce := n k hk, held := h' k hk }) W.L.size 0
      (fun k => do act (.cells u.pid b k (← Pingo.hash (.twist tr b k (W.L.S W.K.j))))) cells v1
      ⟨fun c hc => ⟨rfl, Function.update_of_ne hc ..⟩, Function.update_self .., fun k hk => by simpa using c1 k hk⟩
      (fun k hk => dif_neg (not_lt.2 hk)) fun k hk v2 hv => ⟨_, ((does_hash _).to (twist_eq A (c2 k hk))).seq ((does_cells u.pid b k _ (hv.now hk) (c3 k hk)).to (by
        rw [hv.2.1]; simp only [cells, dif_pos hk])), hv.put hk⟩
    have flat : E.flatMap (·.2) = (List.range W.L.size).flatMap fun k => ofFn fun c => if hk : Fin.ofNat _ k < W.L.size then
        (JointTest.cells (Common.image W.key.1.2 (parts (n _ hk))) c).val else 0 := by
      rw [← el]
      refine flat_range _ _ _ fun k hk => ?_
      obtain ⟨o1, o2⟩ := ofNat_val (n := W.L.size) (el ▸ hk)
      have := c4 _ o2
      rw [o1, List.getElem?_eq_getElem hk, Option.some.injEq] at this
      simp only [this, dif_pos o2]
    have ec : (E.flatMap (·.2)).mapIdx (fun i c => (cellPad (input (ofFn u.pid) [b.val, W.K.party W.K.j]) (read f 0 48) i + c) % 1024) =
        W.putCells cells := by
      rw [flat, mapIdx_flat _ _ 1536 (fun _ => List.length_ofFn), World.putCells]
      refine flat_congr fun k hk => ?_
      obtain ⟨o1, o2⟩ := ofNat_val hk
      simp only [dif_pos o2, cells]
      rw [padded _ fun c => cellPad _ _ (k * 1536 + c), ← esd, party_eq A]
      simp only [padOf, o1, Pi.add_apply]; rfl
    refine ⟨some (.commit cm cells), .committed y cm, v', ?_, i1, ⟨⟨s, hs⟩, hl, ⟨by rw [e1, List.length_map, el], fun k z hz => ?_⟩,
      by rw [i2, esd], ecm⟩, ?_⟩
    · rw [e]
      exact (does_act (r := cm) (v' := v1) ((Can.draw (a := sd) (PMF.mem_support_uniformOfFintype _)).seq
        ((can_ora (.digest (.commit u.pid b (W.L.S W.K.j) sd))).on _))).seq (d.seq (Does.ret _ _))
    · rw [e1, List.getElem?_map] at hz
      have hk : k < W.L.size := by
        obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 hz
        exact show k.val < W.L.size.val from el ▸ (List.getElem?_eq_some_iff.1 hx).1
      rw [c4 k hk] at hz; cases hz
      exact ⟨{ q k hk with nonce := n k hk, held := h' k hk }, (i3 k hk).trans (congrArg some (if_pos hk)), c5 k hk, c6 k hk, c7 k hk, c8 k hk, _, c2 k hk, c9 k hk⟩
    · show _ = _
      rw [e1, ec, ecm, World.putCells, flat_length _ 1536 _ fun _ => List.length_ofFn]
  all_goals (cases hr; exact Matches.refuse (by rw [e]; exact Does.ret _ _))

theorem decodes_commit : DecodesAt Γ (fun y => ∃ b, y = .commit b) := by
  rintro W ok fresh s z v _ x r s' ⟨_, rfl⟩ A hs h
  rw [World.step] at h
  obtain ⟨b, body, p, u, m, tr, q, rfl, -, -, h⟩ := block_ok hs h
  generalize p.blocks[b.val]! = blk at h
  cases blk <;> try cases h
  obtain ⟨_, _, h0, -⟩ := bind_ok h
  obtain ⟨rfl, -⟩ := done_ok h0
  exact ⟨.commit b, rfl, fun _ => trivial, by simp [World.Encodes, World.request]⟩
end Pl

end Refine.Pingo
