import Refine.Pingo.Proof.Plays.Folds
/-! # Score -/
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
open Bk
namespace Bk

theorem cells_length (x : Cells) : (W.putCells x).length = W.L.size * 1536 := flat_length _ 1536 _ fun _ => List.length_ofFn
theorem cells_at (x : Cells) {k : ℕ} (hk : k < W.L.size) (c : Fin 1536) : (W.putCells x)[k * 1536 + c.val]! = (x (.ofNat _ k) c).val := by
  rw [World.putCells, flat_bang _ 1536 (fun _ => List.length_ofFn) _ _ _ hk c.2]
  exact ofFn_bang (n := 6 * 256) _ c
theorem cells_slice (x : Cells) (k : Serial) (hk : k < W.L.size) : ((W.putCells x).drop (1536 * k)).take 1536 = ofFn fun c => (x k c).val := by
  rw [World.putCells, List.flatMap_def, slice_flat 1536 _ _ (by rw [List.length_map, List.length_range]; exact hk) fun y hy => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact List.length_ofFn, List.getElem_map, List.getElem_range, Fin.ofNat_val_eq_self]
theorem cells_read (x : Cells) : getBits (.replicate (W.L.size * 1536) 10) (putBits (.replicate (W.L.size * 1536) 10) (W.putCells x)) =
    some (W.putCells x) := by
  refine (getBits_iff ..).2 ⟨by rw [cells_length, List.length_replicate], fun i hi => ?_, rfl⟩
  rw [List.length_replicate] at hi
  rw [getElem!_pos (List.replicate _ _) _ (by rwa [List.length_replicate]), List.getElem_replicate, ← Nat.div_add_mod' i 1536,
    cells_at x (k := i / 1536) (by omega) ⟨i % 1536, Nat.mod_lt _ (by norm_num)⟩]
  exact ZMod.val_lt _
theorem opened_eq (A : W.Agree) (pid : Dig) (b : Serial) (cm : Slot Γ → Dig) (sum : Cells) (sd : Slot Γ → Sd) :
    opened (ofFn pid) b (ofFn fun s => W.K.party (Γ.seat W.K.j b s)) (ofFn fun s => ofFn (cm s)).flatten
      (putBits (.replicate (W.L.size * 1536) 10) (W.putCells sum)) (ofFn fun a => ofFn (sd a)) =
    if (fun a => fix 64 (W.point (.commit pid b (W.L.S (Γ.seat W.K.j b a)) (sd a)))) = cm then
      .ok (W.putCells fun k => sum k - ∑ p, padOf pid b (W.L.S (Γ.seat W.K.j b p)) (sd p) k) else .error .Test := by
  have n : (putBits (.replicate (W.L.size * 1536) 10) (W.putCells sum)).length / 1920 * 1536 = W.L.size * 1536 := by
    rw [putBits_length, List.sum_replicate, smul_eq_mul]; omega
  have one (a : Slot Γ) : commitment (input (ofFn pid) [b.val, (ofFn fun s => W.K.party (Γ.seat W.K.j b s))[a.val]!])
      (ofFn fun a => ofFn (sd a))[a.val]! = ((ofFn fun s => ofFn (cm s)).flatten.drop (64 * a.val)).take 64 ↔
      fix 64 (W.point (.commit pid b (W.L.S (Γ.seat W.K.j b a)) (sd a))) = cm a := by
    rw [ofFn_bang, ofFn_bang, slice_flat 64 _ _ (by simp) fun y hy => by
      obtain ⟨_, rfl⟩ := (List.mem_ofFn' _ _).1 hy; exact List.length_ofFn, List.getElem_ofFn, party_eq A, ← commit_fix]
    exact List.ofFn_injective.eq_iff
  unfold opened
  simp only [n, cells_read, formed, Option.elim, List.length_ofFn]
  refine if_congr ⟨fun h => funext fun a => (one a).1 (h a a.2), fun h a ha => (one ⟨a, ha⟩).2 (congrFun h _)⟩ ?_ rfl
  refine congrArg Except.ok ?_
  rw [range_mul]
  conv_rhs => rw [World.putCells]
  refine flat_congr fun k hk => congrArg ofFn (funext fun c => ?_)
  rw [cells_at sum hk c, ZMod.natCast_zmod_val, Finset.sum_range, Pi.sub_apply, Finset.sum_apply]
  simp only [ofFn_bang, padOf, (ofNat_val hk).1, party_eq A, Nat.cast_sum, World.named]
theorem lift_next {β γ : Type} (X : Except Abort β) (f : β → P γ) (s) :
    ((liftM (m := ExceptT Abort Option) (ExceptT.mk (some X)) >>= f) s).run = match X with | .ok a => (f a s).run | .error e => some (.error e) := by
  cases X <;> rfl
theorem does_score (A : W.Agree) {b₀ res} {v : Vault Γ} (pid : Dig) (b k : Serial) (c) {q : Secret Γ} (hq : v.att b k = some q) {n h} {s : Slot Γ}
    (hs : Γ.seat W.K.j b s = W.K.j) (hy : (n, h) ∈ (Γ.draws.score (W.part (W.L.team b)) c q.held).support) :
    Act' W b₀ res (act (.score pid b k c)) v (Coin.shown n (Coin.mask W.K.j (W.K.bit (ofFn pid) b k s) : ℕ))
      (v.put b k { q with held := h, score := n }) := by
  refine does_act ?_
  rw [Vault.answer, hq, Option.elim]
  refine (Can.draw hy).seq ?_
  have := can_bits (b := b₀) (res := res) A pid b k s
  rw [hs] at this
  exact this.seq (Can.ret _)
end Bk

theorem follows_score : FollowsAt Γ (fun y => ∃ b s, y = .score b s) := by
  rintro W ok fresh s z v _ x ⟨b, sd, rfl⟩ A hs - he
  obtain rfl : x = two b.val ++ (ofFn fun a => ofFn (sd a)).flatten := he
  rw [World.step]
  refine block_follows hs rfl fun p u m tr _ R r hr => ?_
  have hb := R.block
  generalize p.blocks[b.val]! = blk at hb hr
  rcases e : u.block b with _ | _ | _ | _ | ⟨y, ct, mu, cm, sum⟩ | _ | _ | _ <;> rw [e] at hb <;> cases blk <;> try exact hb.elim
  case bound.bound leaves a ct' mu' cms padded =>
    obtain ⟨⟨s, hs⟩, hl, ⟨ha, hh⟩, rfl, rfl, rfl, rfl⟩ := hb
    have model : _root_.Pingo.blocking W.key W.L W.K.j u m tr b ok (.score b sd) (u.block b) =
      Pingo.score W.key W.L W.K.j u tr b sd y ct mu' cm sum := by rw [e]; rfl
    have digs : Act' W b none (every fun a => _root_.Pingo.dig (.commit u.pid b (W.L.S (Γ.seat W.K.j b a)) (sd a))) v
      (fun a => fix 64 (W.point (.commit u.pid b (W.L.S (Γ.seat W.K.j b a)) (sd a)))) v := Does.forAll _ _ _ fun a => does_dig _
    rw [Option.mem_def, Signer.score, A.part b ⟨s, hs⟩, some_next,
      (fwd_manyFn (take 48) (fun a => ofFn (sd a)) (fun x => x) fun a => fwd_take List.length_ofFn).last, done_nil, lift_next, R.pid, opened_eq A] at hr
    split_ifs at hr with c0
    swap
    · cases hr
      exact Matches.refuse (by rw [model, Pingo.score]; exact digs.seq (by rw [if_neg c0]; exact Does.ret _ _))
    generalize hX : (fun k => sum k - ∑ p, padOf u.pid b (W.L.S (Γ.seat W.K.j b p)) (sd p) k) = X at hr
    dsimp only at hr
    rw [(slot_iff A b s).2 hs, some_next, run_bind] at hr
    obtain ⟨r0, h0, hr⟩ := Option.bind_eq_some_iff.1 hr
    generalize W.K.draws (ofFn u.pid) b 7 fresh = f at h0
    obtain ⟨E, i1, rfl, hE⟩ := fold_p _ (fun z e => let pk := if z.1.void then none else W.O.steer mu' (((W.putCells X).drop (1536 * z.2)).take 1536)
        (pk = none ∧ e = (none, 0)) ∨ ∃ c n i i', pk = some c ∧ Signer.scoreOf Γ (W.part (W.L.team b)).kappa c z.1.latent f i = some (some n, i') ∧
          e = (some (c, n), (Coin.shown n (Coin.mask W.K.j (W.K.bit (ofFn u.pid) b z.2 s) : ℕ)).val)) [] _ (fun z _ Y i r h => by
      dsimp only at h ⊢
      generalize hp : (if z.1.void then none else W.O.steer mu' (((W.putCells X).drop (1536 * z.2)).take 1536)) = pk at h
      rcases pk with _ | c
      · cases h; exact ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩
      · have room := A.room mu' (((W.putCells X).drop (1536 * z.2)).take 1536) c (by
          by_cases q : z.1.void = true
          · rw [if_pos q] at hp; cases hp
          · rw [if_neg q] at hp; exact hp) b ⟨s, hs⟩
        dsimp only at h
        rcases hc : Signer.scoreOf Γ (W.part (W.L.team b)).kappa c z.1.latent f i with _ | ⟨_ | n, i'⟩ <;> rw [hc] at h
        · cases h
        · replace hc := (if_pos room).symm.trans hc
          obtain ⟨_, -, q⟩ := Option.map_eq_some_iff.1 hc
          cases q
        · cases h; exact ⟨_, _, rfl, .inr ⟨c, n, i, i', rfl, hc, rfl⟩⟩) _ _ _ h0
    cases hr
    rw [List.nil_append]
    obtain ⟨el, hE⟩ := zip_at hE
    rw [ha] at el
    let body (k : Serial) : Acts Γ (Option (MPick × Coin.Score)) := do
      let pad ← every fun p => Pingo.hash (.pad u.pid b (W.L.S (Γ.seat W.K.j b p)) (sd p) k)
      let pick ← fips (steer Γ.rules W.key mu' (sum k - ∑ p, pad p))
      let w ← Pingo.hash (.twist tr b k (W.L.S W.K.j))
      (if Γ.tw.void w then none else pick).elim (pure none) fun c => (fun o => some (c, o)) <$> act (.score u.pid b k c.c)
    have each (k : Serial) (hk : k < W.L.size) : ∃ (q q' : Secret Γ) (out : Option (MPick × Coin.Score)) (z : Attempt) (x : Option (Pick × ℤ) × ℕ),
        v.att b k = some q ∧ a[k.val]? = some z ∧ E[k.val]? = some x ∧ x.2 = (out.elim 0 (·.2)).val ∧
        (∀ v2 : Vault Γ, v2.att b k = some q → Act' W b none (body k) v2 out v2 ∧ q' = q ∨ Act' W b none (body k) v2 out (v2.put b k q')) ∧
        (q'.leaf = leafOf z.fixed ∧ ofFn q'.salt = z.salt ∧ W.kept z.latent q'.held ∧ z.nonce = Common.modq (JointTest.parts q'.nonce).1 ∧
          ∃ w ∈ W.O.twist (ofFn tr) b k (W.K.party W.K.j), z.void = W.O.void w) ∧
        match x.1, out with
        | some c, some c' => c'.1 = World.pickOf c.1 ∧ q'.score = c.2 ∧ z.void = false
        | none, none => True
        | _, _ => False := by
      have k1 : k.val < a.length := ha ▸ hk
      have k2 : k.val < E.length := el ▸ hk
      obtain ⟨q, hq, q1, q2, q3, q4, w, hw, q5⟩ := hh k _ (List.getElem?_eq_getElem k1)
      have pk : (if Γ.tw.void (W.toW w) then none else (W.O.steer mu' (ofFn fun c => (X k c).val)).map World.pickOf) =
          (if a[k.val].void then none else W.O.steer mu' (((W.putCells X).drop (1536 * k)).take 1536)).map World.pickOf := by
        rw [cells_slice X k hk, q5, apply_ite (Option.map _)]
        exact if_congr (A.twist _ _ _ _ w hw).2.2 rfl rfl
      have head {v2 out v3} (h : Act' W b none (((if a[k.val].void then none else W.O.steer mu' (((W.putCells X).drop (1536 * k)).take 1536)).map
          World.pickOf).elim (pure none) fun c => (fun o => some (c, o)) <$> act (.score u.pid b k c.c)) v2 out v3) : Act' W b none (body k) v2 out v3 :=
        by
        rw [← pk] at h
        have ex : sum k - ∑ p, padOf u.pid b (W.L.S (Γ.seat W.K.j b p)) (sd p) k = X k := congrFun hX k
        refine Does.seq (Does.forAll _ (fun p => padOf u.pid b (W.L.S (Γ.seat W.K.j b p)) (sd p) k) _ fun p => does_pad u.pid b _ (sd p) k) ?_
        dsimp only
        rw [ex]
        refine Does.seq (does_fips (Can.ofPure (A.steer mu' (X k)))) ?_
        exact Does.seq ((does_hash _).to (twist_eq A hw)) h
      rcases hE k k1 k2 with ⟨p1, p2⟩ | ⟨c, n, i, i', p1, p2, p3⟩ <;> dsimp only at p1
      · exact ⟨q, q, none, _, _, hq, List.getElem?_eq_getElem k1, List.getElem?_eq_getElem k2, by rw [p2]; rfl,
          fun v2 _ => .inl ⟨head (by rw [p1]; exact Does.ret _ _), rfl⟩, ⟨q1, q2, q3, q4, w, hw, q5⟩, by rw [p2]; trivial⟩
      · obtain ⟨h', c1, c2⟩ := A.score _ _ b c f i n i' ⟨s, hs⟩ ⟨mu', _, by
          by_cases q : a[k.val].void = true
          · rw [if_pos q] at p1; cases p1
          · rw [if_neg q] at p1; exact p1⟩ q3 p2
        refine ⟨q, { q with held := h', score := n }, some (World.pickOf c, _), _, _, hq, List.getElem?_eq_getElem k1, List.getElem?_eq_getElem k2,
          by rw [p3]; rfl, fun v2 h2 => .inr (head (by rw [p1]; exact (does_score A u.pid b k _ h2 hs c1).on _)), ⟨q1, q2, c2, q4, w, hw, q5⟩, ?_⟩
        rw [p3]
        refine ⟨rfl, rfl, ?_⟩
        by_contra q
        rw [if_pos (by simpa using q)] at p1; cases p1
    choose q q' out z x c1 c2 c3 c4 c5 c6 c7 using each
    let r (k : Serial) := if hk : k < W.L.size then out k hk else none
    obtain ⟨v', d, i1, -, i3⟩ := Does.upTo (g' := W.table b none) (h := Vault.serve W.key.1.2 W.part W.L W.K.j)
      (Moved b W.L.size v (v.sd b) q q') W.L.size none body r v ⟨Apart.rfl, rfl, fun k hk => by simpa using c1 k hk⟩
      (fun k hk => dif_neg (not_lt.2 hk)) fun k hk v2 hv => by
        have er : r k = out k hk := dif_pos hk
        rw [er]
        exact (c5 k hk v2 (hv.now hk)).elim (fun h => ⟨v2, h.1, hv.stay hk h.2⟩) fun h => ⟨_, h, hv.put hk⟩
    have now (k hk) : v'.att b k = some (q' k hk) := (i3 k hk).trans (congrArg some (if_pos hk))
    refine ⟨some (.scores fun k => (r k).elim 0 (·.2)), .scored y ct r, v', ?_, i1, ⟨⟨s, hs⟩, hl, ⟨ha, fun k z' hz => ?_⟩, rfl, fun k => ?_⟩, ?_⟩
    · rw [model, Pingo.score]
      exact digs.seq (by rw [if_pos c0]; exact d.seq (Does.ret _ _))
    · have hk : k < W.L.size := show k.val < W.L.size.val from ha ▸ (List.getElem?_eq_some_iff.1 hz).1
      cases (c2 k hk).symm.trans hz
      exact ⟨_, now k hk, c6 k hk⟩
    · by_cases hk : k < W.L.size
      · have er : r k = out k hk := dif_pos hk
        have e1 : (E.map (·.1))[k.val]! = (x k hk).1 := by rw [getElem!_def, List.getElem?_map, c3 k hk]; rfl
        have e2 : (E.map (·.2))[k.val]! = (x k hk).2 := by rw [getElem!_def, List.getElem?_map, c3 k hk]; rfl
        have h7 := c7 k hk
        have h4 := c4 k hk
        rw [er, e1, e2]
        rcases f1 : (x k hk).1 with _ | c <;> rcases f2 : out k hk with _ | c' <;> rw [f1, f2] at h7 <;> try exact h7
        rw [f2] at h4
        exact ⟨hk, h7.1, h4.symm, fun t ht => by cases (now k hk).symm.trans ht; exact h7.2.1,
          fun t ht => by cases (c2 k hk).symm.trans ht; exact h7.2.2⟩
      · have er : r k = none := dif_neg hk
        rw [er, getElem!_neg _ _ (by rw [List.length_map, el]; exact hk)]
        trivial
    · show _ = _
      rw [← el]
      refine flat_range _ _ _ fun k hk => ?_
      obtain ⟨o1, o2⟩ := ofNat_val (n := W.L.size) (el ▸ hk)
      have h3 := c3 _ o2
      have er : r (.ofNat _ k) = out _ o2 := dif_pos o2
      rw [o1, List.getElem?_eq_getElem hk, Option.some.injEq] at h3
      simp only [er, h3, c4 _ o2]
  all_goals (cases hr; exact Matches.refuse (by rw [e]; exact Does.ret _ _))

theorem decodes_score : DecodesAt Γ (fun y => ∃ b s, y = .score b s) := by
  rintro W ok fresh s z v _ x r s' ⟨_, _, rfl⟩ A hs h
  rw [World.step] at h
  obtain ⟨b, body, p, u, m, tr, q, rfl, -, -, h⟩ := block_ok hs h
  generalize p.blocks[b.val]! = blk at h
  cases blk <;> try cases h
  obtain ⟨_, _, h0, h⟩ := bind_ok h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h2, -⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := orElse_ok h0
  obtain ⟨a, -, c, rfl⟩ := many_ok (take 48) (·.length = 48) (fun x => x) (fun _ _ _ => take_ok) h1
  obtain ⟨rfl, -⟩ := done_ok h2
  exact ⟨.score b fun i => fix 48 (a i), rfl, fun _ => trivial, by simp only [World.Encodes, World.request, ofFn_fix _ _ (c _), List.append_nil]⟩
end Pl

end Refine.Pingo
