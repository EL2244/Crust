import Refine.Pingo.Proof.Plays.Frame
/-! # Prove -/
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

namespace Bk
/-- The model's vault proves as the text does. -/
theorem can_prove (A : W.Agree) {b₀ res} (pid ct : Dig) (b k : Serial) (pick) (s : Slot Γ) (hs : Γ.seat W.K.j b s = W.K.j)
    (P : Relation.Public) (a : Secret Γ) (ϱ : ℤ) (hϱ : ϱ ∈ (Γ.draws.radius a.held).support)
    (r) (hr : Relation.masks W.K.j (W.K.masks (ofFn pid) b (ofFn ct) k s) = r) :
    let x : Squares.Secrets := ⟨(W.part (W.L.team b)).kappa, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, r.sums⟩
    let run := Can (W.table b₀ res) (Pingo.prove W.part W.L W.K.j ⟨pid, b, W.L.S W.K.j, ct, k, pick⟩ P a)
    (x.entries Γ.row P = none → run none) ∧ ∀ val, x.entries Γ.row P = some val → ∀ v, val.masked r = v →
      (¬ v.Lengths Γ.row → run none) ∧ (v.Lengths Γ.row → ∃ tv tx, run (some ⟨a.salt, [], v.leaf, v.later, tv, tx⟩) ∧
        listed tv tx = folding Γ.row P (statement (World.named pid b (W.L.S W.K.j)) (ofFn ct) k (ofFn pick)) (val.map Int.cast)
          (order (Sum.elim v.leaf v.later)) ((List.range 19).map fun i => value (without W.K.j (W.K.foldPieces (ofFn ct) k W.K.j i)))) := by
  intro x run
  have hm := can_masks (b := b₀) (res := res) A pid ct b k pick s
  dsimp only at hm
  rw [hs] at hm
  have head {out} (h : Can (W.table b₀ res) ((x.entries Γ.row P).elim (pure none) fun val => do
      let v := val.masked r
      if v.Lengths Γ.row then
        let h : Dig × (Fin 37 → F) ← onOracles (call (R := Ora.Ans) (.first ⟨⟨pid, b, W.L.S W.K.j, ct, k, pick⟩, P.sent, v.leaf, v.later⟩))
        let u ← foldsOf W.L ⟨pid, b, W.L.S W.K.j, ct, k, pick⟩; let μ m := value (without W.K.j (u m))
        let g := Pingo.claim (Γ := Γ) P (val.map Int.cast) (μ none) h.2
        let (t, _) ← onOracles ((Folding.fold 9 g.X g.Y (Pingo.levels μ)).serve (Folding.chain (S := Γ.shape)) (0, h.1))
        pure (some (⟨a.salt, [], v.leaf, v.later, t.v, t.x⟩ : MProof))
      else pure none) out) : run out := by subst hr; exact (Can.draw hϱ).seq (hm.seq h)
  refine ⟨fun e => head (by rw [e]; exact Can.ret _), fun val e v hv => ?_⟩
  subst hv
  refine ⟨fun c => head (by rw [e]; simp only [Option.elim, if_neg c]; exact Can.ret _), fun c => ?_⟩
  let μ (i : ℕ) := value (without W.K.j (W.K.foldPieces (ofFn ct) k W.K.j i))
  let h : Dig × (Fin 37 → F) := folds 0 (.first ⟨statement (World.named pid b (W.L.S W.K.j)) (ofFn ct) k (ofFn pick), P.sent.val,
    order (Sum.elim (val.masked r).leaf (val.masked r).later)⟩)
  let g := Folding.claimOf Γ.row P (val.map (Int.cast : ℤ → F)) (μ 18) h.2
  obtain ⟨t, st, e1, e2⟩ := fold_both (W := W) 9 0 g.X g.Y (Pingo.levels fun m => μ (at19 m)) h.1
  refine ⟨t.v, t.x, head ?_, ?_⟩
  · rw [e]; simp only [Option.elim, if_pos c]
    exact (can_oracles (Can.ask (g := W.oracle) (.first _))).seq ((can_folds A pid ct b k pick W.K.j).seq ((can_oracles e2).seq (Can.ret _)))
  · have q : sure (Common.fixed (folds 0) (Prod.fst <$> (Folding.fold 9 g.X g.Y (Pingo.pairs ((List.range 19).map μ))).serve
        (Folding.chain (S := shape 0)) (0, h.1))) = t := by
      rw [← (levels_list μ).1]
      exact sure_of (by rw [fixed_map, e1]; exact PMF.pure_map _ _)
    rw [← q]; rfl

theorem hash_take (c : Pick) : ofFn (World.pickOf c).ct = (bytes c.c_tilde.val).take 48 := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < 48 := by simpa using h1
  simp only [World.pickOf, List.getElem_ofFn, fix, List.getElem_take]
  exact List.getD_eq_getElem _ _ (by simp; omega)
theorem twist_eq (A : W.Agree) {tr : Dig} {b k : Serial} {p w} (h : W.O.twist (ofFn tr) b k (W.K.party p) = some w) :
    W.oracle (.other (.twist tr b k (W.L.S p))) = W.toW w := by
  rw [party_eq A] at h
  simp only [World.oracle, h, Option.elim]; rfl
theorem public_eq (A : W.Agree) {tr b k i w} (h : W.O.twist tr b k i = some w) (c) (o : Coin.Score) : Signer.publicOf W.O c w o.val = Pingo.publicOf c (W.toW w) o := by
  simp only [Signer.publicOf, Pingo.publicOf, (A.twist _ _ _ _ w h).1, (A.twist _ _ _ _ w h).2.1, ZMod.natCast_zmod_val]
/-- The own kappa of the block's turn fits under its masks. -/
theorem own_fits (A : W.Agree) {v x u m tr b} (R : Ready W v x u m tr b) (h : Γ.Active b W.K.j) (t : Fin 128) :
    Relation.Fits (Relation.kappaSize + Γ.row.extra)
      ((W.part (W.L.team b)).kappa t + value (without W.K.j (W.K.kappaPieces (ofFn u.pid) (b.val % Γ.turns) W.K.j t))) := by
  have e := turnOf_val A b
  obtain ⟨h1, h2⟩ := R.own.1.1 (turnOf W.K.j b)
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 (h1.2 ⟨⟨e ▸ Nat.mod_lt _ (turns_le A).1, e ▸ (Nat.mod_le _ _).trans_lt R.lt⟩,
    by rw [e, active_mod]; exact h⟩)
  have := h2 κ hκ t
  rwa [R.own.2 _ κ hκ, e, team_mod] at this

end Bk
open Bk
theorem follows_prove : FollowsAt Γ (fun y => ∃ b k o, y = .prove b k o) := by
  rintro W ok fresh s z v _ x ⟨b, k, o, rfl⟩ A hs - he
  obtain rfl : x = two b.val ++ (two k.val ++ World.scores o) := he.trans (List.append_assoc ..)
  refine block_follows hs rfl fun p u m tr _ R r hr => ?_
  have hb := R.block
  generalize p.blocks[b.val]! = blk at hb hr
  rcases e : u.block b with _ | _ | _ | _ | _ | ⟨y, ct, picked⟩ | _ | _ <;> rw [e] at hb <;> cases blk <;> try exact hb.elim
  case scored.scored leaves a ct' picks sent =>
    obtain ⟨act, hl, ⟨ha, hh⟩, rfl, hp⟩ := hb
    have hp := hp k
    have no (c : picked k = none) {er} : Matches W ok v u m tr b (.prove b k o) (.error er) :=
      Matches.refuse (by rw [e]; simp only [_root_.Pingo.blocking, c, Option.elim]; exact Does.ret _ _)
    rw [Option.mem_def, Signer.prove, A.part b act, some_next] at hr
    by_cases hk : k < W.L.size
    swap
    · rw [attempt_no A k hk] at hr; cases hr
      refine no ?_
      rcases e1 : picks[k.val]! with _ | c <;> rcases e2 : picked k with _ | c' <;> rw [e1, e2] at hp <;> first | rfl | exact hp.elim | exact (hk hp.1).elim
    obtain ⟨s, hs⟩ := act
    rw [(fwd_attempt A k hk).next, (fwd_scores o).last, done_nil, (slot_iff A b s).2 hs, some_next] at hr
    rcases e1 : picks[k.val]! with _ | ⟨c, n⟩ <;> rcases e2 : picked k with _ | ⟨c', own⟩ <;> rw [e1, e2] at hp <;> try exact hp.elim
    · rw [e1, none_next] at hr; cases hr; exact no e2
    obtain ⟨-, rfl, hsent, hn, hv⟩ := hp
    dsimp only at hsent hn
    rw [e1, some_next] at hr
    dsimp only at hr
    have model : _root_.Pingo.blocking W.key W.L W.K.j u m tr b ok (.prove b k o) (u.block b) =
        proving W.L W.K.j u tr b k o y ct (World.pickOf c) own := by rw [e]; simp only [_root_.Pingo.blocking, e2, Option.elim]
    have cond : ((ofFn fun a => (o a).val)[s.val]! = sent[k.val]! ∧ W.K.Window p b k (ofFn fun a => (o a).val)) ↔
        (∀ q, Γ.seat W.K.j b q = W.K.j → o q = own) ∧ Pingo.Passes u b k o := by
      rw [window_iff A R k hk, ofFn_bang, ← hsent]
      exact and_congr_left' ⟨fun h q hq => by rw [seat_inj A _ b (hq.trans hs.symm)]; exact ZMod.val_injective _ h, fun h => by rw [h s hs]⟩
    by_cases c1 : (∀ q, Γ.seat W.K.j b q = W.K.j → o q = own) ∧ Pingo.Passes u b k o
    swap
    · rw [need_no (mt cond.1 c1)] at hr; cases hr
      exact Matches.refuse (by rw [model, proving, if_neg c1]; exact Does.ret _ _)
    have kl : k.val < a.length := ha ▸ hk
    obtain ⟨q, hq, q1, q2, q3, q4, w, hw, q5⟩ := hh k a[k.val] (List.getElem?_eq_getElem kl)
    rw [need_yes (cond.2 c1), Option.mem_def.1 hw, ends_next, List.getElem?_eq_getElem kl, some_next, ← hsent, public_eq A hw, R.pid,
      ← q1, ← hn q hq, ← q2, ← hash_take] at hr
    generalize hr0 : Relation.masks W.K.j (W.K.masks (ofFn u.pid) b (ofFn ct) k s) = r0 at hr
    obtain ⟨p1, p2⟩ := can_prove (b₀ := b) (res := none) A u.pid ct b k (World.pickOf c).ct s hs
      (Pingo.publicOf (World.pickOf c).c (W.toW w) own) q _ (A.radius _ _ q3) r0 hr0
    have tw : Act' W b none (Pingo.hash (.twist tr b k (W.L.S W.K.j))) v (W.toW w) v := (does_hash _).to (twist_eq A hw)
    have ac {out} (h : Can (W.table b none) (Pingo.prove W.part W.L W.K.j ⟨u.pid, b, W.L.S W.K.j, ct, k, (World.pickOf c).ct⟩
        (Pingo.publicOf (World.pickOf c).c (W.toW w) own) q) out) : Act' W b none (act (.prove ⟨u.pid, b, W.L.S W.K.j, ct, k, (World.pickOf c).ct⟩
        (Pingo.publicOf (World.pickOf c).c (W.toW w) own))) v out v :=
      does_act (by simp only [Vault.answer, Option.mem_def.1 hq, Option.elim]; exact h.on _)
    have stop (h : Can (W.table b none) (Pingo.prove W.part W.L W.K.j ⟨u.pid, b, W.L.S W.K.j, ct, k, (World.pickOf c).ct⟩
        (Pingo.publicOf (World.pickOf c).c (W.toW w) own) q) none) {er} : Matches W ok v u m tr b (.prove b k o) (.error er) :=
      Matches.refuse (by rw [model, proving, if_pos c1]; exact tw.seq ((ac h).seq (Does.ret _ _)))
    generalize ev : Squares.Secrets.entries _ Γ.row _ = ent at hr
    rcases ent with _ | val
    · rw [none_next] at hr; cases hr; exact stop (p1 ev)
    rw [some_next] at hr
    have kap : val.kappa = (W.part (W.L.team b)).kappa := by
      unfold Squares.Secrets.entries at ev
      split at ev <;> cases ev; rfl
    generalize hv' : val.masked r0 = mv at hr
    obtain ⟨p3, p4⟩ := p2 val ev mv hv'
    have fit (t) : Relation.Fits (Relation.kappaSize + Γ.row.extra) (mv.kappa t) := by
      have : r0.kappa t = value (without W.K.j (W.K.kappaPieces (ofFn u.pid) (b.val % Γ.turns) (Γ.seat W.K.j b s) t)) := hr0 ▸ rfl
      rw [← hv', show (val.masked r0).kappa t = val.kappa t + r0.kappa t from rfl, kap, this, hs]
      exact own_fits A R ⟨s, hs⟩ t
    by_cases c2 : (∀ e, Relation.Fits (e.size + Γ.row.extra) (mv.leaf e)) ∧ ∀ e, Relation.Fits (e.size + Γ.row.extra) (mv.later e)
    swap
    · rw [need_no c2] at hr; cases hr; exact stop (p3 fun h => c2 ⟨h.leaf, h.later⟩)
    obtain ⟨tv, tx, p5, p6⟩ := p4 ⟨fit, c2.1, c2.2⟩
    rw [need_yes c2] at hr
    cases hr
    let pa := pathF (World.named u.pid b (W.L.S W.K.j)) (placed W.L y) W.L.depth 0 (2 ^ W.L.depth + k)
    have bytes : ofFn q.salt ++ (W.K.pathOf (input (ofFn u.pid) [b.val, W.K.party W.K.j]) leaves k).flatMap ofFn ++
        putSigned (entryWidths Γ) (order (Sum.elim mv.leaf mv.later)) ++
        (folding Γ.row (Pingo.publicOf (World.pickOf c).c (W.toW w) own)
          (statement (input (ofFn u.pid) [b.val, W.K.party W.K.j]) (ofFn ct) k (ofFn (World.pickOf c).ct)) (val.map Int.cast)
          (order (Sum.elim mv.leaf mv.later)) ((List.range 19).map fun i => value (without W.K.j (W.K.foldPieces (ofFn ct) k W.K.j i)))).flatMap putF =
        World.putProof (Γ := Γ) ⟨q.salt, pa, mv.leaf, mv.later, tv, tx⟩ := by
      rw [World.putProof, pathOf_eq, depth_eq A, leaves_placed hl, party_eq A]
      dsimp only
      rw [p6]; rfl
    refine ⟨some (.proof ⟨q.salt, pa, mv.leaf, mv.later, tv, tx⟩), .proved ct k (World.pickOf c) own ⟨q.salt, pa, mv.leaf, mv.later, tv, tx⟩, v, ?_,
      Apart.rfl, ⟨⟨s, hs⟩, rfl, rfl, rfl, rfl, bytes, ⟨pathF_length .., c2⟩, hw, ?_, q, hq, q4⟩, bytes⟩
    · rw [model, proving, if_pos c1]
      exact tw.seq ((ac p5).seq ((does_path u.pid b _ _ _ _ _).seq (Does.ret _ _)))
    · rw [← q5]; exact hv _ (List.getElem?_eq_getElem kl)
  all_goals (cases hr; exact Matches.refuse (by rw [e]; exact Does.ret _ _))

theorem decodes_prove : DecodesAt Γ (fun y => ∃ b k o, y = .prove b k o) := by
  rintro W ok fresh s z v _ x r s' ⟨_, _, _, rfl⟩ A hs h
  obtain ⟨b, body, p, u, m, tr, q, rfl, -, -, h⟩ := block_ok hs h
  generalize p.blocks[b.val]! = blk at h
  cases blk <;> try cases h
  obtain ⟨_, _, h0, h⟩ := bind_ok h
  obtain ⟨k, _, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h2, h⟩ := bind_ok h
  obtain ⟨_, _, h3, -⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := orElse_ok h0
  obtain ⟨hk, rfl⟩ := attempt_ok h1
  obtain ⟨o, -, rfl⟩ := scores_ok h2
  obtain ⟨rfl, -⟩ := done_ok h3
  exact ⟨.prove b ⟨k, hk⟩ o, rfl, fun _ => trivial, by simp [World.Encodes, World.request]⟩
end Pl

end Refine.Pingo
