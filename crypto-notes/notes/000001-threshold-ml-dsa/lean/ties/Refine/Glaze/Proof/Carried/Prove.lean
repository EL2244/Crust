import Refine.Glaze.Proof.Carried.ProveSteps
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}
attribute [local irreducible] Sealed.commit Sealed.keyed Made.prove

theorem handles_prove : Handles (· matches .prove _) := by
  intro Y K g pub dealt hg keys i S x hx hi
  obtain ⟨m, rfl⟩ : ∃ m, x = .prove m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  refine coupled_plain K hi rfl fun s t c sim id B ep seed => ?_
  have P := (sim.signers i S hi).2
  rw [Pooled, ep] at P
  obtain ⟨h, r, M, a1, a2, a3, a4, rfl, a6, rfl, a8, a9, a10, a11, z⟩ := P
  have nt (y) : noted t i id (.prove m) y = t := if_neg fun c => Bool.false_ne_true c.1
  have KK := row_facts keys.row
  generalize hO : programsFor (K.X g 0) (dealt i) i h.set (fun _ => 0) = O
  generalize hΓ : Y.numbers (K.X g 0) (dealt i).1 = Γ
  generalize hκ : keyFor (K.X g 0) (dealt i) i h.set = κ
  have pK : Γ.perBlock = Y.ρ.K := hΓ ▸ rfl
  have ts (σ : Signer) : textStep K g dealt i h.set (.prove m) seed σ = σ.onPool fun p => p.prove O Γ κ m (str seed) := by
    rw [← hO, ← hΓ, ← hκ]; rfl
  have refused (w : ∀ p, (s.signers i h.set).pool = some p → ∃ e, p.called Γ m = .error e) :
      ∃ e, textStep K g dealt i h.set (.prove m) seed (s.signers i h.set) = some (.error e, s.signers i h.set) := by
    rw [ts, Signer.onPool]
    rcases e : (s.signers i h.set).pool with _ | p
    · exact ⟨_, rfl⟩
    · obtain ⟨a, ha⟩ := w p e
      exact ⟨a, by simp only [Pool.prove, ha, Option.map_some, ← e]⟩
  refine ⟨fun e => refused fun p hp => ?_, fun y e => ?_⟩
  · rw [hp] at z
    rcases ec : p.called Γ m with x | ⟨b, k, sent, drawn, bd⟩
    · exact ⟨x, rfl⟩
    obtain ⟨c1, c2, hb, hk, c3, -⟩ := called_ok ec
    refine (any_of.2 (Option.map_eq_none_iff.1 e) (.prove id b ⟨k, pK ▸ hk⟩ fun j => field.symm sent[Late.placeOf h.set j]!) ⟨?_, rfl,
      z.named.2.2.2 ▸ hb, fun a => ?_⟩).elim
    · show m = _
      simp only [RingEquiv.apply_symm_apply]
      rw [Late.across_get (c2.trans (z.place hi).1), ← z.named.1]; exact prove_request c1
    · rw [z.retired b a] at c3; cases c3
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨b, k, os, rfl, hm, hb, nr⟩ : ∃ b k os, y = .prove id b k os ∧
      m = str id ++ two b ++ two k.val ++ putF (across h.set fun j => field (os j)) ∧ b < h.blocks ∧ (id, i, b) ∉ t.retired := by
    obtain ⟨u, v⟩ := any_of.1 y hy
    cases y <;> first | exact u.elim | skip
    obtain ⟨rfl, v⟩ := v
    exact ⟨_, _, _, rfl, u, v⟩
  have lt : b * Y.ρ.K + k < h.blocks * Y.ρ.K := by have := k.isLt; nlinarith
  have bl : b < 2 ^ 16 := by nlinarith
  show Alike K g pub dealt s t c i h.set id (.prove m) (.prove id b k os, fun _ => none) seed
  have stay (st : ∀ ct picks o, h.stage b ≠ .scored ct picks o) (w : ∀ p, (s.signers i h.set).pool = some p → ∃ e, p.called Γ m = .error e) :
      Alike K g pub dealt s t c i h.set id (.prove m) (.prove id b k os, fun _ => none) seed := by
    obtain ⟨a, ha⟩ := refused w
    refine ⟨.inner .refused, none, _, _, _, _, _, (game_prove (c.state i) id b k os seed c.shared (y := .refused) (l := (c.state i).1.1.1.2.1)
      ?_).trans (by rw [if_pos rfl]), ha, rfl, ?_⟩
    · simp only [Glaze.Game.control, a1]
      cases e : h.stage b <;> first | rfl | exact (st _ _ _ e).elim
    · rw [nt]
      exact sim.onPool hi ep nofun (.inl nofun) (.refl _ _) (.refl ..) rfl (sim.signers i _ hi).1 (sim.signers i _ hi).2
  rcases hp : (s.signers i h.set).pool with _ | p <;> rw [hp] at z
  · exact stay (fun _ _ _ e => by rw [z.2.2.1 b hb] at e; cases e) fun p e => by rw [hp] at e; cases e
  have hb' : b < p.blocks := z.named.2.2.2 ▸ hb
  have ct := called_text (Γ := Γ) (k := k) (sent := across h.set fun j => field (os j)) z.named.1 hb' bl (k.isLt.trans_eq pK.symm)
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
  obtain ⟨drawn, bd, hs, stored, sampled, ne, hct, pk, so⟩ : ∃ drawn bd, p.state[b]! = .bound drawn bd ∧
      Stored g i (Y.Δ.shape (Y.Δ.rest (c.state i).1.1.1.2.2.key h.set i)) p id r (c.state i).2 M b ∧ Sampled id (c.state i).2 b drawn ∧
      bd.picks ≠ [] ∧ str ct' = bd.content ∧ Picked bd picks o := by
    revert st; cases p.state[b]! <;> first | exact fun a => ⟨_, _, rfl, a⟩ | exact fun a => a.elim | skip
    rintro (a | a); exacts [(nr a).elim, nomatch a]
  rw [hs] at ct
  replace ct := ct.trans (if_pos ne)
  have toss : p.toss.isSome := by
    by_contra n
    rw [z.early (Option.not_isSome_iff_eq_none.1 n) b hb'] at hs; cases hs
  have done {x y' said op out} (hx : x matches .proved .. | .used)
      (at' : AtStage g i (Y.Δ.shape (Y.Δ.rest (c.state i).1.1.1.2.2.key h.set i)) p id r (c.state i).1.1.1.2.2 (c.state i).2 M (c.state i).1.1.1.1
        False b x y') : Sim g pub dealt (placed s i h.set { s.signers i h.set with pool := some ((p.put b x).wipe Γ b) })
        (noted t i id (.prove m) out)
        (stepped c i 0 (.inr (.prove id b k os, fun _ => none)) (said, op)
          (((((c.state i).1.1.1.1, (c.state i).1.1.1.2.1.staged id h b y', (c.state i).1.1.1.2.2), (c.state i).1.1.2), (c.state i).1.2),
            (c.state i).2) c.shared) := by
    rw [nt]
    refine sim.onPool hi ep nofun (.inl nofun) ⟨⟨rfl, rfl, rfl⟩, fun id' n => ⟨update_of_ne n .., rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
      (.refl ..) rfl (sim.signers i _ hi).1 ?_
    rw [Pooled, ep]
    refine ⟨_, r, M, update_self .., a2, a3, a4, rfl, a6, rfl, a8, a9, a10, a11, ?_⟩
    dsimp only
    refine Live.wiped (z.put hb' toss nr ?_ ?_ ?_ (fun _ _ => ?_) (fun _ _ _ _ => ?_) ?_) pK ?_
    iterate 5 rfl
    · exact at'
    rwa [History.put_same p (z.lengths.2.2.2.2 ▸ hb')]
  have text : textStep K g dealt i h.set (.prove m) seed (s.signers i h.set) = Option.map (fun x => (x.1, { s.signers i h.set with pool := some x.2 }))
      (Run.keep ((p.put b .used).wipe Γ b) do
        let (out, links) ← p.openLeaf O Γ κ b k drawn[k.val]!.1.rho bd (across h.set fun j => field (os j)) (str seed)
        pure (out, (p.wipe Γ b).put b (.proved drawn[k.val]!.2.y links bd k (across h.set fun j => field (os j))))) := by
    rw [ts, Signer.onPool, hp]; simp only [Pool.prove, ct]
  generalize hu : supplied g i seed (.inr (.prove id b k os)) = u
  have game {y l op} := game_prove (g := g) (i := i) (c.state i) id b k os seed c.shared (y := y) (l := l) (o := op)
  simp only [hu, Glaze.Game.control, a1, a2, hst, Option.elim_some] at game
  have spent {e} (eo : (p.openLeaf O Γ κ b k drawn[k.val]!.1.rho bd (across h.set fun j => field (os j)) (str seed)).run = some (.error e))
      (eg) : Alike K g pub dealt s t c i h.set id (.prove m) (.prove id b k os, fun _ => none) seed :=
    ⟨.inner .refused, none, _, _, _, .error e, _, (game (y := .refused) (l := (c.state i).1.1.1.2.1.staged id h b .used) eg).trans
      (by rw [if_pos rfl]), by rw [text, Run.keep, ExceptT.run_bind, eo]; rfl, rfl, done (x := .used) rfl (.inr rfl)⟩
  have sk : bd.scores[k.val]! = field (o k) := by rw [so]; exact Late.ofFn_at (fun k => field (o k)) k
  have pkk : (bd.picks[k.val]!).map (·.c) = (picks k).map chal := by
    have len : bd.picks.length = Y.ρ.K := by simpa using congrArg List.length pk
    have := congrArg (·[k.val]!) pk
    rwa [getElem!_pos _ k.val (by rw [List.length_map, len]; exact k.isLt), List.getElem_map, ← getElem!_pos bd.picks k.val (k.isLt.trans_eq len.symm),
      show (List.ofFn _)[k.val]! = _ from Late.ofFn_at (fun k => (picks k).map chal) k] at this
  rcases ek : picks k with _ | cc <;> rw [ek] at pkk <;> simp only [ek] at game spent
  · exact spent (e := .coordinator) (by rw [Pool.openLeaf, Option.map_eq_none_iff.1 pkk]; rfl) rfl
  obtain ⟨pick, ep', ce⟩ := Option.map_eq_some_iff.1 pkk
  have cond : ((across h.set fun j => field (os j))[p.place]! = bd.scores[k.val]! ∧ InWindow Γ (across h.set fun j => field (os j))) ↔
      (os i = o k ∧ Y.ρ.InWindow (∑ j ∈ h.set, os j)) := by
    rw [(z.place hi).2.get, sk, Late.inWindow (G := Y.G) (hΓ ▸ ⟨rfl, rfl⟩), field.injective.eq_iff]
  by_cases ok : os i = o k ∧ Y.ρ.InWindow (∑ j ∈ h.set, os j)
  swap
  · refine spent (e := .coordinator) ?_ (by rw [if_neg ok]; rfl)
    rw [Pool.openLeaf, ep', need, if_neg (cond.not.2 ok)]; rfl
  obtain ⟨T, eT⟩ := Option.isSome_iff_exists.1 toss
  have lk := z.link
  rw [z.tag.2.1.1 toss] at lk
  obtain ⟨⟨seedE, lamE⟩, -⟩ := lk.2 T eT
  obtain ⟨⟨sd, f, s1, s2, s3, s4, s5⟩, s6⟩ := stored
  obtain ⟨co, sa, e, d, -, eκ, fit, val, fx, -⟩ := s6 k k.isLt
  obtain ⟨dr, -, r0, r1⟩ := sampled k k.isLt
  have R := K.reads g 0 hg
  have dv : (b * Y.ρ.K + k) / Y.ρ.K = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  let cl : FullClaim Y.G := ⟨b * Y.ρ.K + k, ct', cc, g (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * Y.ρ.K + k)))))), r.lam, o k,
    (r.coins (b * Y.ρ.K + k)).link r.lam⟩
  obtain ⟨rad, hr, hr'⟩ : ∃ rad : ℕ, (drawn[k.val]!.1.rho + 2 ^ 53) / 2 ^ 54 = rad ∧
      ((drawn[k.val]!.1.rho + 2 ^ 53) / 2 ^ 54 % 2 ^ 32).toNat = rad := ⟨((drawn[k.val]!.1.rho + 2 ^ 53) / 2 ^ 54).toNat, by omega, by omega⟩
  obtain ⟨op, ho⟩ := fixed_still (argued g) _ (still_fed (fun _ => u.start) _ (only_prove M id i cl rad) 0)
  have kid : κ.id = i := hκ ▸ rfl
  have be : κ.before p.fixed[b * Y.ρ.K + k]! p.coins[b * Y.ρ.K + k]! = before (M.values (b * Y.ρ.K + k)) := by
    rw [fx, ← co, val, Key.before, ← hκ, show (keyFor (K.X g 0) (dealt i) i h.set).kappa.toList.take 128 = _ from kappa_take _,
      ← (sim.keys i).2.2.1, ← eκ]
    simp only [before, coin]
  have xκ : (M.values (b * Y.ρ.K + k)).1.κ = Y.Δ.shape (Y.Δ.rest (c.state i).1.1.1.2.2.key h.set i) := by rw [val]; exact eκ
  have fns : O.leaf = (K.X g 0).leaf ∧ O.prove = (K.X g 0).prove ∧ O.expand = Rotation.expand (K.X g 0).H ∧
      (O.rounded = fun r => some (Rotation.matrix (K.X g 0).H r)) ∧ ∀ x y z, shifts O.H x y z = shifts (K.X g 0).H x y z := by
    rw [← hO]
    refine ⟨by simp only [programsFor], by simp only [programsFor], by simp only [programsFor], by simp only [programsFor], fun _ _ _ => ?_⟩
    rw [shifts, shifts, stream_other _ _ _ _ _ (by decide)]
  have lnk : p.coins[b * Y.ρ.K + k]!.link T.lambda = four ((r.coins (b * Y.ρ.K + k)).link r.lam) := by rw [Late.link_eq, co, lamE]
  have leaf : O.leaf (context p.id κ.id b) p.seeds[b]! (before (M.values (b * Y.ρ.K + k))) = some (some (leafList (M.leaf (b * Y.ρ.K + k)).1)) := by
    rw [fns.1, z.named.1, kid, s1, s5 k k.isLt, ← xκ]
    exact (R.opens (id, i, b) sd _ bl).trans (by rw [if_pos (val ▸ fit)])
  have stm : p.statement O Γ T κ.id b k pick.c bd.content bd.scores[k.val]! (four ((r.coins (b * Y.ρ.K + k)).link r.lam)) p.digests[b]!
      (leafList (M.leaf (b * Y.ρ.K + k)).1) = some (statement Γ (id, i, r.own.1) cl (str (widen f.digest)) (leafList (M.leaf (b * Y.ρ.K + k)).1)) := by
    obtain ⟨w1, rot, w2, -, w3⟩ := R.gives (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * Y.ρ.K + k)))))) (by omega)
    unfold Pool.statement
    dsimp only
    rw [fns.2.2.1, fns.2.2.2.1, fns.2.2.2.2, pK, kid, ← seedE, show Rotation.expand _ _ _ _ = _ from w2, ← w1]
    simp only [Option.bind_eq_bind, Option.bind_some, w3, statement, cl, pK, dv, ce, Late.chal_list, ← hct, sk, ← lamE, s4, z.named.1]
    rfl
  have prv : O.prove (statement Γ (id, i, r.own.1) cl (str (widen f.digest)) (leafList (M.leaf (b * Y.ρ.K + k)).1))
      (before (M.values (b * Y.ρ.K + k))) rad p.seeds[b]! (str seed) = some (op.map fun o => K.φ.enc o.proof) := by
    have := R.proves (dealt i).1 (id, i, r.own.1) cl sd seed M k f rad op
    dsimp only [cl] at this
    rw [dv, xκ] at this
    rw [fns.2.1, s1, ← hΓ]
    rw [← hu] at ho
    exact this bl (by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]) (a8 ▸ lt) s2 s3 (s5 k k.isLt) ho
  have opn : (p.openLeaf O Γ κ b k drawn[k.val]!.1.rho bd (across h.set fun j => field (os j)) (str seed)).run =
      some ((op.map fun o => K.φ.enc o.proof).elim (.error .nobody) fun π => .ok (Pool.view bd.content k bd.scores[k.val]! ++
        putF (List.ofFn (four ((r.coins (b * Y.ρ.K + k)).link r.lam))) ++ putF (leafList (M.leaf (b * Y.ρ.K + k)).1) ++ p.salts[b * Y.ρ.K + k]! ++
        (path p.tree (p.blocks + (b * Y.ρ.K + k))).flatten ++ p.digests[b]! ++ (path p.tree b).flatten ++ le 4 π.length ++ π,
        four ((r.coins (b * Y.ρ.K + k)).link r.lam))) := by
    rw [Pool.openLeaf, ep', need, if_pos (cond.2 ok), eT, pK]
    dsimp only
    rw [be, leaf, hr']
    show ExceptT.run (liftM (p.statement O Γ T κ.id b k pick.c bd.content bd.scores[k.val]! (p.coins[b * Y.ρ.K + k]!.link T.lambda) _ _) >>= _) = _
    rw [lnk, stm]
    show ExceptT.run (Run.call (O.prove _ _ _ _ _) _ >>= _) = _
    rw [prv, show Pool.head O Γ bd.content pick = bd.content from if_pos (hΓ ▸ rfl)]
    cases op <;> rfl
  have gm := op_prove (g := g) (i := i) (c.state i) u id (Glaze.Game.number b k) ct' cc (o k) c.shared a2 a4 (o := op)
    (by rw [show (c.state i).2.drawn (id, Glaze.Game.number b k) = _ from dr]; rw [← hr] at ho; exact ho)
  rcases op with _ | op
  · exact spent opn (by rw [if_pos ok, ev₀_bind, gm, PMF.pure_bind]; rfl)
  obtain ⟨o1, o2, o3, o4, o5⟩ := opening_of ho s2 dv
  refine ⟨.proved (.proved ct' k (o k)) ((r.coins (b * Y.ρ.K + k)).link r.lam), some op, _, _, _, .ok _, _,
    (game (y := .proved ct' k (o k)) (l := (c.state i).1.1.1.2.1.staged id h b (.proved ct' k cc os))
      (by rw [if_pos ok, ev₀_bind, gm, PMF.pure_bind]; rfl)).trans (by rw [if_neg nofun]; rfl),
    by rw [text, Run.keep, ExceptT.run_bind, opn]; rfl, ?_,
    done (x := .proved drawn[k.val]!.2.y (four ((r.coins (b * Y.ρ.K + k)).link r.lam)) bd k (across h.set fun j => field (os j))) (y' := .proved ct' k cc os) rfl
      ⟨rfl, hct, ⟨pick, ep', ce⟩, by rw [a6], rfl, _, dr, fun _ => rfl, fun _ => rfl⟩⟩
  show some _ = some _
  rw [viewBytes, openingBytes, o1, o2, o3, o4, o5, a8, ← (z.paths _ (Nat.add_lt_add_left (lt.trans_eq a9.symm) _)).1,
    ← (z.paths _ (hb.trans_le (Nat.le_add_right ..))).1, sa, s4, sk, hct, z.named.2.2.2]
  simp only [List.append_assoc]
  rfl

end Refine.Glaze.Play
