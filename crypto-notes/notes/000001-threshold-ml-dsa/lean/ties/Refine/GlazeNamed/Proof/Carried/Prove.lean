import Refine.GlazeNamed.Proof.Carried.ProveSteps
/-! # Prove -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}
attribute [local irreducible] Sealed.commit Sealed.keyed Made.prove

theorem handles_prove : Handles (· matches .prove _) := by
  intro Y K g pub dealt hg keys i a x hx hi
  obtain ⟨m, rfl⟩ : ∃ m, x = .prove m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  refine coupled_plain K hi rfl fun s t c sim id B ep seed => ?_
  intro B₀
  have P := (sim.signers i a hi).2
  rw [Pooled, ep] at P
  obtain ⟨h, r, M, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := P
  have eo : a.order 0 (s.file i a) = B₀ := (sim.order hi ep).1
  rw [eo] at z
  have nt (y) : noted t i id (.prove m) y = t := if_neg fun c => Bool.false_ne_true c.1
  generalize hO : programsFor (K.X g B₀) (dealt i) i a.1 B₀ (fun _ => 0) = O
  generalize hΓ : Y.numbers (K.X g B₀) (dealt i).1 B₀ = Γ
  generalize hκ : keyFor (K.X g B₀) (dealt i) i a.1 B₀ = κ
  have pK : Γ.perBlock = B.K := hΓ ▸ rfl
  have ts (σ : Signer) : textStep K g dealt i a.1 B₀ (.prove m) seed σ = σ.onPool fun p => p.prove O Γ κ m (str seed) := by
    rw [← hO, ← hΓ, ← hκ]; rfl
  have refused (w : ∀ p, (s.signers i a).pool = some p → ∃ e, p.called Γ m = .error e) :
      ∃ e, textStep K g dealt i a.1 B₀ (.prove m) seed (s.signers i a) = some (.error e, s.signers i a) := by
    rw [ts, Signer.onPool]
    rcases e : (s.signers i a).pool with _ | p
    · exact ⟨_, rfl⟩
    · obtain ⟨x, ha⟩ := w p e
      exact ⟨x, by simp only [Pool.prove, ha, Option.map_some, ← e]⟩
  refine ⟨fun e => refused fun p hp => ?_, fun y e => ?_⟩
  · rw [hp] at z
    rcases ec : p.called Γ m with x | ⟨b, k, sent, drawn, bd⟩
    · exact ⟨x, rfl⟩
    obtain ⟨c1, c2, hb, hk, c3, -⟩ := called_ok ec
    refine (any_of.2 (Option.map_eq_none_iff.1 e) (.prove id b k fun j => field.symm sent[Late.placeOf a.1 j]!) ⟨?_, rfl,
      ⟨z.named.2.2.2 ▸ hb, fun w => ?_⟩, pK ▸ hk⟩).elim
    · show m = _
      simp only [RingEquiv.apply_symm_apply]
      rw [Late.across_get (c2.trans (z.place hi).1), ← z.named.1]; exact prove_request c1
    · rw [z.retired b w] at c3; cases c3
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨b, k, os, rfl, hm, ⟨hb, nr⟩, hk⟩ : ∃ b k os, y = .prove id b k os ∧
      m = str id ++ two b ++ two k ++ putF (across a.1 fun j => field (os j)) ∧ (b < B.blocks ∧ (id, i, b) ∉ t.retired) ∧ k < B.K := by
    obtain ⟨u, v⟩ := any_of.1 y hy
    cases y <;> first | exact u.elim | skip
    obtain ⟨rfl, v⟩ := v
    exact ⟨_, _, _, rfl, u, v⟩
  have lt : b * B.K + k < B.blocks * B.K := by nlinarith
  have bl : b < 2 ^ 16 := by have : B.blocks * B.K < 2 ^ 16 := a11; nlinarith
  show Alike K g pub dealt s t c i a id B (.prove m) (.prove id b k os, fun _ => none) seed
  have stay (st : ∀ ct picks o, h.stage b ≠ .scored ct picks o) (w : ∀ p, (s.signers i a).pool = some p → ∃ e, p.called Γ m = .error e) :
      Alike K g pub dealt s t c i a id B (.prove m) (.prove id b k os, fun _ => none) seed := by
    obtain ⟨x, ha⟩ := refused w
    refine ⟨.inner .refused, none, _, _, _, _, _, _, _, (game_prove (c.state i) id b k os seed c.shared (y := .refused) (l := (c.state i).1.1.1.1.2.1)
      ?_).trans (by rw [if_pos rfl]), rfl, ha, rfl, ?_⟩
    · simp only [Glaze.Game.control, a1]
      cases e : h.stage b <;> first | rfl | exact (st _ _ _ e).elim
    · rw [nt]
      exact sim.onPool hi ep (.inl nofun) (.refl _ _) (.refl ..) rfl (sim.signers i _ hi).1 (sim.signers i _ hi).2
  rcases hp : (s.signers i a).pool with _ | p <;> rw [hp] at z
  · exact stay (fun _ _ _ e => by rw [z.2.2.1 b hb] at e; cases e) fun p e => by rw [hp] at e; cases e
  have hb' : b < p.blocks := z.named.2.2.2 ▸ hb
  have ct := called_text (Γ := Γ) (k := k) (sent := across a.1 fun j => field (os j)) z.named.1 hb' bl (hk.trans_eq pK.symm)
    (lt_of_le_of_lt (Nat.le_add_left ..) (lt.trans a11))
    ((across_length _).trans (z.place hi).1.symm)
  rw [← hm] at ct
  have st := z.stages b hb'
  by_cases sc : ∃ ct picks o, h.stage b = .scored ct picks o
  swap
  · refine stay (fun _ _ _ e => sc ⟨_, _, _, e⟩) fun p' e => ?_
    cases hp.symm.trans e
    rw [ct]
    revert st sc
    cases p.state[b]! <;> try exact fun _ _ => ⟨_, rfl⟩
    cases h.stage b <;> intro u w <;>
      first | exact (show False from u).elim | exact (w ⟨_, _, _, rfl⟩).elim | exact ⟨_, if_neg fun n => n (show _ ∧ _ ∧ _ ∧ _ from u).2.2.1⟩
  obtain ⟨ct', picks, o, hst⟩ := sc
  rw [hst] at st
  obtain ⟨drawn, bd, hs, stored, sampled, ne, hct, pk, so, -, viewed⟩ : ∃ drawn bd, p.state[b]! = .bound drawn bd ∧
      Stored g i B (Y.Δ.shape B.row (Y.Δ.rest (c.state i).1.1.1.1.2.2.key a.1 i)) p id r (c.state i).1.2 M b ∧ Sampled B id (c.state i).1.2 b drawn ∧
      bd.picks ≠ [] ∧ str ct' = bd.content ∧ Picked g (K.X g B₀).H B bd picks o := by
    revert st; cases p.state[b]! <;> first | exact fun w => ⟨_, _, rfl, w⟩ | exact fun w => w.elim | skip
    rintro (w | w); exacts [(nr w).elim, nomatch w]
  rw [hs] at ct
  replace ct := ct.trans (if_pos ne)
  have toss : p.toss.isSome := by
    by_contra n
    rw [z.early (Option.not_isSome_iff_eq_none.1 n) b hb'] at hs; cases hs
  have done {x y' said out} {sh : Named.Shelf} (hx : x matches .proved .. | .used) (s1 : sh.files = (c.state i).2.files)
      (s2 : sh.centred = (c.state i).2.centred) (s3 : ∀ w ≠ (id, b), sh.views w = (c.state i).2.views w) (s4 : a.2 = none → sh.views (id, b) = none)
      (at' : AtStage g (K.X g B₀).H i B (Y.Δ.shape B.row (Y.Δ.rest (c.state i).1.1.1.1.2.2.key a.1 i)) p id r (c.state i).1.1.1.1.2.2 (c.state i).1.2 M sh
        (c.state i).1.1.1.1.1 False b x y') : Sim K g pub dealt (placed s i a { s.signers i a with pool := some ((p.put b x).wipe Γ b) })
        (noted t i id (.prove m) out)
        (stepped c i 0 (.inr (.other (.prove id b k os, fun _ => none))) said
          ((((((c.state i).1.1.1.1.1, (c.state i).1.1.1.1.2.1.staged id h b y', (c.state i).1.1.1.1.2.2), (c.state i).1.1.1.2), (c.state i).1.1.2),
            (c.state i).1.2), sh) c.shared) := by
    rw [nt]
    refine sim.onPool hi ep (.inl nofun) ⟨⟨rfl, rfl, rfl⟩, s1, fun id' n => ⟨update_of_ne n .., rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
      by rw [s2], fun _ => s3 _ fun e => n (congrArg Prod.fst e)⟩⟩ (.refl ..) rfl (sim.signers i _ hi).1 ?_
    rw [Pooled, ep]
    refine ⟨_, r, M, update_self .., a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, s2 ▸ a13, fun e b' => ?_, ?_⟩
    · by_cases w : b' = b
      · exact w ▸ s4 e
      · exact (s3 _ fun e => w (congrArg Prod.snd e)).trans (a14 e b')
    dsimp only
    rw [eo]
    refine Live.wiped (z.put hb' toss nr ?_ ?_ ?_ (fun _ _ => ?_) (fun _ _ _ _ => ?_) (fun _ n => s3 _ fun e => n (congrArg Prod.snd e)) ?_) pK ?_
    iterate 5 rfl
    · exact at'
    rwa [History.put_same p (z.lengths.2.2.2.2 ▸ hb')]
  have text : textStep K g dealt i a.1 B₀ (.prove m) seed (s.signers i a) = Option.map (fun x => (x.1, { s.signers i a with pool := some x.2 }))
      (Run.keep ((p.put b .used).wipe Γ b) do
        let (out, links) ← p.openLeaf O Γ κ b k drawn[k]!.1.rho bd (across a.1 fun j => field (os j)) (str seed)
        pure (out, (p.wipe Γ b).put b (.proved drawn[k]!.2.y links bd k (across a.1 fun j => field (os j))))) := by
    rw [ts, Signer.onPool, hp]; simp only [Pool.prove, ct]
  generalize hu : supplied g i seed (widths (c.state i).1) (.inr (.prove id b k os)) = u
  have game {y l op} := game_prove (g := g) (i := i) (c.state i) id b k os seed c.shared (y := y) (l := l) (o := op)
  simp only [hu, Glaze.Game.control, a1, a2, a5, a7, a9, hst, Option.elim_some] at game
  have spent {e} (eo' : (p.openLeaf O Γ κ b k drawn[k]!.1.rho bd (across a.1 fun j => field (os j)) (str seed)).run = some (.error e))
      (eg) : Alike K g pub dealt s t c i a id B (.prove m) (.prove id b k os, fun _ => none) seed :=
    ⟨.inner .refused, none, _, _, _, _, _, .error e, _, (game (y := .refused) (l := (c.state i).1.1.1.1.2.1.staged id h b .used) eg).trans
      (by rw [if_pos rfl]), rfl, by rw [text, Run.keep, ExceptT.run_bind, eo']; rfl, rfl,
      done (x := .used) rfl rfl rfl (fun _ _ => rfl) (a14 · b) (.inr rfl)⟩
  have sk : bd.scores[k]! = field (o k) := by rw [so]; exact Late.ofFn_at (fun k : Fin B.K => field (o k)) ⟨k, hk⟩
  have len : bd.picks.length = B.K := by simpa using congrArg List.length pk
  have pkk : (bd.picks[k]!).map (·.c) = (picks k).map chal := by
    have := congrArg (·[k]!) pk
    rwa [getElem!_pos _ k (by rw [List.length_map, len]; exact hk), List.getElem_map, ← getElem!_pos bd.picks k (hk.trans_eq len.symm),
      show (List.ofFn _)[k]! = _ from Late.ofFn_at (fun k : Fin B.K => (picks k).map chal) ⟨k, hk⟩] at this
  rcases ek : picks k with _ | cc <;> rw [ek] at pkk <;> simp only [ek] at game spent
  · exact spent (e := .coordinator) (by rw [Pool.openLeaf, Option.map_eq_none_iff.1 pkk]; rfl) rfl
  obtain ⟨pick, ep', ce⟩ := Option.map_eq_some_iff.1 pkk
  have vw : Viewed g (K.X g B₀).H pick := viewed pick (by
    rw [← ep', getElem!_pos bd.picks k (hk.trans_eq len.symm)]; exact List.getElem_mem _)
  have cond : ((across a.1 fun j => field (os j))[p.place]! = bd.scores[k]! ∧ InWindow Γ (across a.1 fun j => field (os j))) ↔
      (os i = o k ∧ (Y.Δ.row B.row).InWindow (∑ j ∈ a.1, os j)) := by
    rw [(z.place hi).2.get, sk, Late.inWindow (G := Y.G) (σ := Y.Δ.row B.row) (by rw [← hΓ]; exact ⟨rfl, rfl⟩), field.injective.eq_iff]
  by_cases ok : os i = o k ∧ (Y.Δ.row B.row).InWindow (∑ j ∈ a.1, os j)
  swap
  · refine spent (e := .coordinator) ?_ (by rw [if_neg ok]; rfl)
    rw [Pool.openLeaf, ep', need, if_neg (cond.not.2 ok)]; rfl
  obtain ⟨T, eT⟩ := Option.isSome_iff_exists.1 toss
  have lk := z.link
  rw [z.tag.2.1.1 toss] at lk
  obtain ⟨⟨seedE, lamE⟩, -⟩ := lk.2 T eT
  obtain ⟨⟨sd, f, s1, s2, s3, s4, s5⟩, s6⟩ := stored
  obtain ⟨co, sa, e, d, -, eκ, fit, val, fx, -⟩ := s6 k hk
  obtain ⟨dr, -, r0, r1⟩ := sampled k hk
  have R := K.reads g B₀ hg
  have dv : (b * B.K + k) / B.K = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  let cl : FullClaim Y.G := ⟨b * B.K + k, ct', cc, g (.inl (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * B.K + k))))))), r.lam, o k,
    (r.coins (b * B.K + k)).link r.lam, B.row⟩
  obtain ⟨rad, hr, hr'⟩ : ∃ rad : ℕ, (drawn[k]!.1.rho + 2 ^ 53) / 2 ^ 54 = rad ∧
      ((drawn[k]!.1.rho + 2 ^ 53) / 2 ^ 54 % 2 ^ 32).toNat = rad := ⟨((drawn[k]!.1.rho + 2 ^ 53) / 2 ^ 54).toNat, by omega, by omega⟩
  obtain ⟨op, ho⟩ := fixed_still (argued g) _ (still_fed (fun _ => u.start) _ (only_prove M id i cl rad) 0)
  have kid : κ.id = i := hκ ▸ rfl
  have be : κ.before p.fixed[b * B.K + k]! p.coins[b * B.K + k]! = before (M.values (b * B.K + k)) := by
    rw [fx, ← co, val, Key.before, ← hκ, show (keyFor (K.X g B₀) (dealt i) i a.1 B₀).kappa.toList.take 128 = _ from kappa_take _,
      ← (sim.keys i).2.2.1, ← eκ]
    simp only [before, coin]
  have xκ : (M.values (b * B.K + k)).1.κ = Y.Δ.shape B.row (Y.Δ.rest (c.state i).1.1.1.1.2.2.key a.1 i) := by rw [val]; exact eκ
  have fns : O.leaf = (K.X g B₀).leaf ∧ O.prove = (K.X g B₀).prove ∧ O.expand = Rotation.expand (K.X g B₀).H ∧
      (O.rounded = fun r => some (Rotation.matrix (K.X g B₀).H r)) ∧ ∀ x y z, shifts O.H x y z = shifts (K.X g B₀).H x y z := by
    rw [← hO]
    refine ⟨by simp only [programsFor], by simp only [programsFor], by simp only [programsFor], by simp only [programsFor], fun _ _ _ => ?_⟩
    rw [shifts, shifts, stream_other _ _ _ _ _ _ (by decide)]
  have lnk : p.coins[b * B.K + k]!.link T.lambda = four ((r.coins (b * B.K + k)).link r.lam) := by rw [Late.link_eq, co, lamE]
  have leaf : O.leaf (context p.id κ.id b) p.seeds[b]! (before (M.values (b * B.K + k))) = some (some (leafList (M.leaf (b * B.K + k)).1)) := by
    rw [fns.1, z.named.1, kid, s1, s5 k hk, ← xκ]
    exact (R.opens (id, i, b) sd _ bl).trans (by rw [if_pos (val ▸ fit)])
  have stm : p.statement O Γ T κ.id b k pick.c bd.content bd.scores[k]! (four ((r.coins (b * B.K + k)).link r.lam)) p.digests[b]!
      (leafList (M.leaf (b * B.K + k)).1) = some (statement Γ (id, i, r.own.1) cl (str (widen f.digest)) (leafList (M.leaf (b * B.K + k)).1)) := by
    obtain ⟨w1, rot, w2, -, w3⟩ := R.gives (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * B.K + k))))))
      ((lt.trans a11).trans (by norm_num))
    unfold Pool.statement
    dsimp only
    rw [fns.2.2.1, fns.2.2.2.1, fns.2.2.2.2, pK, kid, ← seedE, show Rotation.expand _ _ _ _ = _ from w2, ← w1]
    simp only [Option.bind_eq_bind, Option.bind_some, w3, statement, cl, pK, dv, ce, Late.chal_list, ← hct, sk, ← lamE, s4, z.named.1]
    rfl
  have prv : O.prove (statement Γ (id, i, r.own.1) cl (str (widen f.digest)) (leafList (M.leaf (b * B.K + k)).1))
      (before (M.values (b * B.K + k))) rad p.seeds[b]! (str seed) = some (op.map fun o => K.φ.enc o.proof) := by
    have := R.proves (dealt i).1 (id, i, r.own.1) cl sd seed M f rad op
    dsimp only [cl] at this
    rw [show B₀.K = B.K from rfl, dv, xκ, show (b * B.K + k) % B.K = k by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]] at this
    rw [fns.2.1, s1, ← hΓ]
    rw [← hu] at ho
    exact this bl rfl (by rw [a8]) (a8 ▸ lt) s2 s3 (s5 k hk) ho
  have opn : (p.openLeaf O Γ κ b k drawn[k]!.1.rho bd (across a.1 fun j => field (os j)) (str seed)).run =
      some ((op.map fun o => K.φ.enc o.proof).elim (.error .nobody) fun π => .ok (Pool.view (Pool.head O Γ bd.content pick) k bd.scores[k]! ++
        putF (List.ofFn (four ((r.coins (b * B.K + k)).link r.lam))) ++ putF (leafList (M.leaf (b * B.K + k)).1) ++ p.salts[b * B.K + k]! ++
        (path p.tree (p.blocks + (b * B.K + k))).flatten ++ p.digests[b]! ++ (path p.tree b).flatten ++ le 4 π.length ++ π,
        four ((r.coins (b * B.K + k)).link r.lam))) := by
    rw [Pool.openLeaf, ep', need, if_pos (cond.2 ok), eT, pK]
    dsimp only
    rw [be, leaf, hr']
    show ExceptT.run (liftM (p.statement O Γ T κ.id b k pick.c bd.content bd.scores[k]! (p.coins[b * B.K + k]!.link T.lambda) _ _) >>= _) = _
    rw [lnk, stm]
    show ExceptT.run (Run.call (O.prove _ _ _ _ _) _ >>= _) = _
    rw [prv]
    cases op <;> rfl
  have gm := op_prove (g := g) (i := i) (c.state i).1 u id (B.number b k) ct' cc (o k) c.shared a2 a4 (o := op)
    (by rw [show (c.state i).1.2.drawn (id, B.number b k) = _ from dr, a9]; rw [← hr] at ho; exact ho)
  rcases op with _ | op
  · exact spent opn (by rw [a7, if_pos ok, ev₀_bind, gm, PMF.pure_bind]; rfl)
  obtain ⟨o1, o2, o3, o4, o5⟩ := opening_of ho s2 (by rw [a8]; exact dv)
  have nm : B.name.isSome = a.2.isSome := by rw [a12, Seat.order]; cases a.2 <;> rfl
  obtain ⟨v, sh, hv, hs, s1', s2', s3', s4', s5'⟩ : ∃ v, ∃ sh : Named.Shelf, Pool.head O Γ bd.content pick = str v ∧
      fixed (publicly g) ((c.state i).2.outward (Γ := Y.G) (.other (.prove id b k os, fun _ => none))
        (.proved (.proved ct' k cc (o k)) ((r.coins (b * B.K + k)).link r.lam), some op)) =
        .pure ((.proved (.proved v k cc (o k)) ((r.coins (b * B.K + k)).link r.lam), some op), sh) ∧ sh.files = (c.state i).2.files ∧
      sh.centred = (c.state i).2.centred ∧ (∀ w ≠ (id, b), sh.views w = (c.state i).2.views w) ∧ (a.2 = none → sh.views (id, b) = none) ∧
      (B.name.isSome → sh.views (id, b) = some (g (.inr (.view ct' cc)), ct')) := by
    have tag : Γ.tag = B.name.map fun d => nameBytes (B.row, d) := by rw [← hΓ]; exact Option.map_map ..
    by_cases ce' : id ∈ (c.state i).2.centred
    · have some' := a13.1 ce'
      refine ⟨g (.inr (.view ct' cc)), { (c.state i).2 with views := update (c.state i).2.views (id, b) (some (g (.inr (.view ct' cc)), ct')) }, ?_,
        by rw [Named.Shelf.outward, if_pos ce']; rfl, rfl, rfl, fun w n => update_of_ne n .., fun e => (by rw [e] at some'; cases some'),
        fun _ => update_self ..⟩
      rw [Pool.head, if_neg (by rw [tag, Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none, nm, not_not]; exact some'), ← hct, ← vw ct' cc ce,
        ← hO, ← hΓ, digest, digest, stream_other _ _ _ _ _ _ (by decide)]
      rfl
    · have none' : a.2 = none := Option.not_isSome_iff_eq_none.1 fun w => ce' (a13.2 w)
      refine ⟨ct', (c.state i).2, ?_, by rw [Named.Shelf.outward, if_neg ce']; rfl, rfl, rfl, fun _ _ => rfl, (a14 · b), fun w => ?_⟩
      · rw [Pool.head, if_pos (by rw [tag, Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none, nm, none']; nofun), hct]
      · rw [nm, none'] at w; cases w
  refine ⟨.proved (.proved ct' k cc (o k)) ((r.coins (b * B.K + k)).link r.lam), some op, _, _, _, _, sh, .ok _, _,
    (game (y := .proved ct' k cc (o k)) (l := (c.state i).1.1.1.1.2.1.staged id h b (.proved ct' k cc os))
      (by rw [a7, if_pos ok, ev₀_bind, gm, PMF.pure_bind]; rfl)).trans (by rw [if_neg nofun]; rfl), hs,
    by rw [text, Run.keep, ExceptT.run_bind, opn]; rfl, ?_,
    done (x := .proved drawn[k]!.2.y (four ((r.coins (b * B.K + k)).link r.lam)) bd k (across a.1 fun j => field (os j))) (y' := .proved ct' k cc os) rfl
      s1' s2' s3' s4' ⟨rfl, hk, hct, ⟨pick, ep', ce, vw⟩, by rw [a6], rfl, ⟨_, dr, fun _ => rfl, fun _ => rfl⟩, s5'⟩⟩
  show some _ = some _
  rw [viewBytes, openingBytes, o1, o2, o3, o4, o5, a8, ← (z.paths _ (Nat.add_lt_add_left lt _)).1,
    ← (z.paths _ (hb.trans_le (Nat.le_add_right ..))).1, sa, s4, sk, hv, z.named.2.2.2]
  simp only [List.append_assoc]
  rfl

end Refine.Glaze.Play
