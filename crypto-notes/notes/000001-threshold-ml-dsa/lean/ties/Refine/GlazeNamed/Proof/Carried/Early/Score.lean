import Refine.GlazeNamed.Proof.Carried.Early.Fold
/-! # Score -/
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
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)} {a : Seat Y}

theorem keep_error {O : Outside} {Γ : Setting} {κ : Key} {σ : Signer} {x : Pool → Run (Bytes × Pool)}
    (h : ∀ p ∈ σ.pool, ∃ e, (x p).run = some (.error e)) : ∃ e, σ.onPool (fun p => Run.keep p (x p)) = some (.error e, σ) := by
  unfold Signer.onPool
  rcases hp : σ.pool with _ | p
  · exact ⟨_, rfl⟩
  · obtain ⟨e, he⟩ := h p hp
    exact ⟨e, by simp only [Run.keep, he, Option.map_some, ← hp]⟩
theorem opened_eq {X : Outer} {φ} {B : Order Y.G} (hX : ReadsAll X g φ B) (hK : B.K < 2 ^ 64) (d f k) {id : B32} {b} (hb : b < 2 ^ 16) (w : ℕ → Pad 11)
    (hw : w = B.read w) (sd : Party Y.ρ → B32) :
    openSums (programsFor X d i S B f).H (Y.numbers X k B) (str id) (across (G := Y.G) S (·.val)) b (padded B w) (across (G := Y.G) S fun j => str (sd j)) =
    some (List.ofFn fun n : Fin B.K => padList B.rules.ten (w n - ∑ l ∈ S, JointTest.trim B.rules.ten
      (if l ∈ S then g (.inl (.inl (.inr (.inl (.inl (.cellPad id l b (sd l) n)))))) else 0))) := by
  unfold openSums
  rw [show (Y.numbers X k B).perBlock = B.K from rfl, show (Y.numbers X k B).cells = 6 * 256 from rfl,
    show (Y.numbers X k B).bits = width B.rules.ten from rfl, unpack_padded]
  simp only [Option.bind_eq_bind, Option.bind_some, across_length, guard, if_true, Option.pure_def, Option.some.injEq]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun k a _ => ?_
  have hk : k < B.K := by rwa [List.length_map, List.length_range] at a
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine eq_padList (by rw [List.length_map, List.length_range]) fun t => ?_
  rw [getElem!_pos _ _ (by rw [List.length_map, List.length_range]; exact t.isLt), List.getElem_map, List.getElem_range,
    Honest.flat_get B.K (6 * 256) _ (fun k hk => (cells_ok B w k hk).1) hk t.isLt, padList_get,
    Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe,
    range_across (G := Y.G) (S := S) (g := fun l => (cellVal B.rules.ten
      ((if l ∈ S then g (.inl (.inl (.inr (.inl (.inl (.cellPad id l b (sd l) k)))))) else 0 : Pad 11) t) : ℤ)),
    across_sum, val_sub_sum, ← read_lt B w hk, ← hw]
  intro l u a
  have z : padList _ _ = cellPad X.H (str id) u b (str (sd u)) k 1536 (width B.rules.ten) :=
    hX.gives (.inl (.inr (.inl (.inl (.cellPad id u b (sd u) k))))) hb (hk.trans hK)
  rw [a.get, a.get, cellPad, stream_other _ _ _ _ _ _ (by decide), ← cellPad, ← z, padList_get, if_pos a.mem]

theorem handles_score : Handles (· matches .score _) := by
  intro Y K g pub dealt hg hk i a x hx hi
  obtain ⟨m, rfl⟩ : ∃ m, x = .score m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  refine coupled_plain K hi rfl fun s t c h id B ep seed => ?_
  intro B₀
  obtain ⟨eo, ew⟩ := h.order hi ep
  have X := K.reads g B₀ hg
  have P := (h.signers i a hi).2
  have P' := P
  rw [Pooled, ep] at P'
  obtain ⟨h', r, mm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := P'
  obtain ⟨K0, -⟩ := rows_K (hk.rows B.row)
  replace K0 : 0 < B.K := K0
  have small {b} (hb : b < B.blocks) : b < 2 ^ 16 := by have : B.blocks * B.K < 2 ^ 16 := a11; nlinarith
  refine ⟨fun ec => keep_error (O := programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0) (Γ := Y.numbers (K.X g B₀) (dealt i).1 B₀)
    (κ := keyFor (K.X g B₀) (dealt i) i a.1 B₀) fun p hp => score_stays ?_, fun y ec => ?_⟩
  · rintro ⟨b, seeds, drawn, bd, e1, hb, hs, -⟩
    rw [hp] at z
    have sh := Parse.all_ok.1 e1
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at sh
    obtain ⟨_, _, -, _, _, -, _, _, b3, ⟨-, -, rfl⟩, -⟩ := sh
    obtain ⟨sd, hsd⟩ := exists_strs (G := Y.G) (S := a.1) ((Parse.many_shape b3).1.trans (z.place hi).1) (Parse.many_shape b3).2.1
    refine anyOf_none (Option.map_eq_none_iff.1 ec) (.score id b sd) ⟨?_, rfl, by rw [← z.named.2.2.2]; exact hb, fun w => ?_⟩
    · show m = _
      rw [score_request e1, z.named.1, hsd]
    · rw [z.retired b w] at hs; cases hs
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ec
  replace hy := anyOf_some hy
  cases y <;> try exact hy.1.elim
  rename_i id' b sd
  obtain ⟨hm, rfl, hb, nr⟩ := hy
  replace hm : m = str id' ++ two b ++ (across (G := Y.G) a.1 fun j => str (sd j)).flatten := hm
  have parse {p : Pool} {H} (L : Live g H i a.1 B t (c.state i) id' h' r mm p) : Parse.all (do
      pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) m = .ok (p.id, b, across (G := Y.G) a.1 fun j => str (sd j)) := by
    rw [hm, L.named.1]
    refine Honest.head_app (f := fun id b => do pure (id, b, ← Parse.many 32 p.set.length)) (str_length _) (small hb) ?_
    simp only [Parse.bind_some, Parse.pure_some]
    exact ⟨_, _, by simpa using Honest.many_app (s := []) (by simp [(L.place hi).1]) (fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_across.1 hx; exact str_length _), rfl, rfl⟩
  have pc (l : Party Y.ρ) : padCommit (programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0).H (str id') l b (str (sd l)) =
      str (g (.inl (.inl (.inr (.inl (.inl (.padCommit id' l b (sd l)))))))) := by
    rw [padCommit, digest, stream_other _ _ _ _ _ _ (by decide)]
    exact (X.gives (.inl (.inr (.inl (.inl (.padCommit id' l b (sd l)))))) (small hb)).symm
  have refuse (hgm : gameStep g i 0 (.score id' b sd, fun _ => none) seed (c.state i) c.shared =
        .pure ((((.inner .refused, (c.state i).1.1.1), (c.state i).1.2), (c.state i).1.1.2, none), c.shared))
      (ht : ∀ p ∈ (s.signers i a).pool, ∀ drawn bd, b < p.blocks → p.state[b]! = .bound drawn bd → bd.picks = [] →
        p.opens ((List.range p.set.length).map fun l => padCommit (programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0).H p.id p.set[l]! b
          (across (G := Y.G) a.1 fun j => str (sd j))[l]!) bd.cms ≠ .ok ()) :
      ∃ said o st u kept out sh r σ', gameStep g i 0 (.score id' b sd, fun _ => none) seed (c.state i) c.shared =
        .pure ((((said, st), u), kept, o), c.shared) ∧
        fixed (publicly g) ((c.state i).2.outward (Γ := Y.G) (.other (.score id' b sd, fun _ => none)) (said, o)) = .pure (out, sh) ∧
        textStep K g dealt i a.1 B₀ (.score m) seed (s.signers i a) = some (r, σ') ∧
        r.toOption = spoken K.φ B out ∧ Sim K g pub dealt (placed s i a σ') (noted t i id' (.score m) r.toOption)
          (stepped c i 0 (.inr (.other (.score id' b sd, fun _ => none))) (.inner out) (((st, kept), u), sh) c.shared) := by
    obtain ⟨e, he⟩ := keep_error (O := programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0) (Γ := Y.numbers (K.X g B₀) (dealt i).1 B₀)
      (κ := keyFor (K.X g B₀) (dealt i) i a.1 B₀) (σ := s.signers i a) (x := fun p => p.score (programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0)
        (Y.numbers (K.X g B₀) (dealt i).1 B₀) (keyFor (K.X g B₀) (dealt i) i a.1 B₀) m (str seed)) fun p hp => score_stays (by
          rintro ⟨b', seeds, drawn, bd, e1, c1, c2, c3, c4⟩
          rw [hp] at z
          obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ((parse z).symm.trans e1)) |>.imp_right Prod.mk.inj
          exact ht p hp drawn bd c1 c2 c3 c4)
    exact ⟨_, _, _, _, _, _, _, _, _, hgm, rfl, he, rfl, h.onPool hi ep (.inl Bool.false_ne_true) (.refl ..) (.refl ..) rfl
      (h.signers i a hi).1 P⟩
  let U := supplied g i seed (widths (c.state i).1) (.inr (.score id' b sd))
  have start := ev₂_map g i U (fun _ => none) (inner₅ i U 0 (fun _ => none) (.inr (.score id' b sd)) (c.state i).1.1.1 (c.state i).1.2)
    (fun r => ((Said₂.inner r.1.1, r.1.2), r.2)) ((c.state i).1.1.2, none) c.shared
  subst a7
  set B := h'.order
  rw [← step₂_score, ev₂_inner] at start
  simp only [Glaze.Game.control, a1] at start
  rcases hst : h'.stage b with _ | _ | ⟨w, ct⟩ | _ | _ | _ <;> simp only [hst] at start
  case bound =>
    rcases hp : (s.signers i a).pool with _ | p <;> rw [hp] at z
    · rw [show h'.stage b = .fresh by first | exact z.2.2.1 b hb | exact z.2.2.1 b] at hst; cases hst
    have hb' : b < p.blocks := by rw [z.named.2.2.2]; exact hb
    have st := z.stages b hb'
    rw [hst] at st
    rcases hs : p.state[b]! with _ | _ | ⟨drawn, bd⟩ | _ | _ <;> rw [hs] at st <;> try exact st.elim
    swap
    · rcases st with st | st
      · exact (nr st).elim
      · cases st
    obtain ⟨k1, k2, k0, k3, k4, k5, k6, k7⟩ := st
    obtain ⟨n, pl⟩ := z.place hi
    rw [a6] at k5
    rw [ev₀_bind, ev₀_members (v := fun l => g (.inl (.inl (.inr (.inl (.inl (.padCommit id' l b (sd l)))))))) (h := fun _ _ => rfl), PMF.pure_bind, a5] at start
    have opn : p.opens ((List.range p.set.length).map fun l => padCommit (programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0).H p.id p.set[l]! b
        (across (G := Y.G) a.1 fun j => str (sd j))[l]!) bd.cms = .ok () ↔
        ∀ j ∈ a.1, (if j ∈ a.1 then g (.inl (.inl (.inr (.inl (.inl (.padCommit id' j b (sd j))))))) else 0) = w.cms j := by
      have one {l j} (e : At (G := Y.G) a.1 l j) : ((List.range p.set.length).map fun l => padCommit (programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0).H
          p.id p.set[l]! b (across (G := Y.G) a.1 fun j => str (sd j))[l]!)[l]! = bd.cms[l]! ↔
          (if j ∈ a.1 then g (.inl (.inl (.inr (.inl (.inl (.padCommit id' j b (sd j))))))) else 0) = w.cms j := by
        rw [getElem!_pos _ _ (by simpa [n] using e.lt), List.getElem_map, List.getElem_range, k5, e.get, z.named.2.1, e.get, e.get, z.named.1,
          pc, if_pos e.mem, str_inj]
      refine ⟨fun e j hj => ?_, fun e => Honest.opens_ok p fun l hl => ?_⟩
      · obtain ⟨l, x⟩ := at_of_mem (G := Y.G) hj
        exact (one x).1 (History.opens_each e l (n ▸ x.lt))
      · obtain ⟨j, x⟩ := at_of_lt (G := Y.G) (n ▸ hl)
        exact (one x).2 (e j x.mem)
    by_cases ok : ∀ j ∈ a.1, (if j ∈ a.1 then g (.inl (.inl (.inr (.inl (.inl (.padCommit id' j b (sd j))))))) else 0) = w.cms j
    swap
    · rw [if_neg ok] at start
      refine refuse (start.trans (by simp only [ev₀_pure, PMF.pure_map])) fun p' hp' _ _ _ e _ x => ?_
      obtain rfl := Option.some.inj (hp.symm.trans hp')
      cases hs.symm.trans e
      exact ok (opn.1 x)
    rw [if_pos ok] at start
    have kk := h.keys i
    set k := (c.state i).1.1.1.1.1
    set κ := Y.Δ.shape B.row (Y.Δ.rest (c.state i).1.1.1.1.2.2.key a.1 i)
    let W (n : ℕ) : Pad 11 := w.sums n - ∑ l ∈ a.1, JointTest.trim B.rules.ten
      (if l ∈ a.1 then g (.inl (.inl (.inr (.inl (.inl (.cellPad id' l b (sd l) n)))))) else 0)
    let C (n : ℕ) : Option Chal := if n < B.K then picked g B.rules k bd.mu (W n) else none
    let cnt (n : ℕ) : ℕ := (List.range n).countP fun j => (C j).isSome
    let V := g (.inl (.inr (.score seed (id', i, b) B.K)))
    have hU : U.dithers = Streams.along V := by simp only [U, V, supplied]; rw [ew]
    let o (n : ℕ) : Score := (C n).elim 0 fun x => (r.coins (b * B.K + n)).1 + (roundedUp (Score.inUnits
      (Spec.padded (Y.Δ.row B.row) κ (fn drawn[n]!.1.g) x) ((series (Y.shape B.row)).normal (Streams.along V (cnt n)))) 56 : ℤ)
    have step (n) : cnt (n + 1) = cnt n + if (C n).isSome then 1 else 0 := by
      simp only [cnt, List.range_succ, List.countP_append, List.countP_singleton]
    rw [ev₀_bind, ev₀_digest, PMF.pure_bind, ← k4, ev₀_bind] at start
    have all := ev₀_count (g := g) (i := i) U (fun _ => none) (c.state i).1.1.1.1.2.2.pair (fun _ => none)
      (c.state i).1.1.1.2 ((c.state i).1.1.2, none) c.shared k ((c.state i).1.1.1.1.2.2, (c.state i).1.2) B.K (fun n => do
        let pads ← forMembers (Γ := Y.G) a.1 0 fun j => op (.ora (.cellPad id' j b (sd j) n))
        let c ← steer (Γ := Y.G) B.rules k bd.mu (w.sums n - ∑ j ∈ a.1, JointTest.trim B.rules.ten (pads j))
        (c, ·) <$> c.elim (pure 0) fun c => op (.score id' a.1 B (B.number b n) c)) (fun n => (C n, o n)) cnt fun n => by
      rw [ev₀_bind, ev₀_members (v := fun l => g (.inl (.inl (.inr (.inl (.inl (.cellPad id' l b (sd l) n))))))) (h := fun _ _ => rfl), PMF.pure_bind,
        ev₀_bind, ev₀_steer, PMF.pure_bind, ev₀_map, step]
      have ec : picked g B.rules k bd.mu (W n) = C n := by simp only [C, if_pos n.isLt]
      simp only [W] at ec
      simp only [ec, o]
      rcases C n with _ | x
      · exact PMF.pure_map _ _
      obtain ⟨-, -, e, d, l1, l2, -⟩ := k1.2 n n.isLt
      obtain ⟨d1, -⟩ := k2 n n.isLt
      refine (congrArg _ (ev₀_score _ _ _ _ _ _ _ _ (_, cnt n) a2 l1 d1)).trans ((PMF.pure_map _ _).trans ?_)
      simp only [l2, hU, Option.elim_some, Option.isSome_some, if_true]
      rw [← round_up _ _ (by norm_num)]
      rfl
    rw [show cnt 0 = 0 from rfl] at all
    rw [all, PMF.pure_bind, ev₀_pure, PMF.pure_map, PMF.pure_map] at start
    obtain ⟨j, hj⟩ := X.gives (.inr (.score seed (id', i, b) B.K)) (small hb) rfl
    obtain ⟨pos, p0, -, -, p3⟩ := draws_chain hj
    let picks := (List.ofFn fun n : Fin B.K => padList B.rules.ten (W n)).map fun x => (K.X g B₀).steer (dealt i).1 bd.mu x
    have pk (n) (x : n < B.K) : picks[n]!.map (·.c) = (C n).map chal := by
      rw [getElem!_pos _ _ (by simpa [picks] using x), List.getElem_map, List.getElem_ofFn]
      refine (X.steers ..).trans ?_
      simp only [C, if_pos x, kk.1.trans kk.2.1.symm]
      rfl
    have fold := scoreFold_eq (O := programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0) (Γ := Y.numbers (K.X g B₀) (dealt i).1 B₀)
      (κ := keyFor (K.X g B₀) (dealt i) i a.1 B₀) (p := p) (picks := picks) (drawn := drawn) (b := b)
      (f := stream (K.X g B₀).H "glaze/score" [str seed, str id', two i, two b]) (fun n => field (o n)) (fun n => pos (cnt n)) B.K p0 fun n hn => by
      have e := pk n hn
      rw [step]
      rcases hp : picks[n]! with _ | x <;> rcases hc : C n with _ | y <;> rw [hp, hc] at e
      · simp [o, hc]
      · simp at e
      · simp at e
      have le : cnt n < B.K := (List.countP_le_length.trans_eq List.length_range).trans_lt hn
      have ex : x.c = chal y := Option.some.inj e
      have kp : (keyFor (K.X g B₀) (dealt i) i a.1 B₀).kappa = .ofFn (selfAdjoint κ) := by simp only [keyFor, κ, kk.2.2.1]; rfl
      have fit : JointTest.Fit y := picked_fit (by simpa only [C, if_pos hn] using hc)
      have er : a.row = B.row := congrArg Order.row eo
      have room := Prem.room (hk.rows B.row) (er ▸ kk.2.2.1 ▸ (hk.passes i a hi).2) fit
      obtain ⟨co, -⟩ := k1.2 n hn
      obtain ⟨-, len, -⟩ := k2 n hn
      have dz : (programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0).dithered ((programsFor (K.X g B₀) (dealt i) i a.1 B₀ fun _ => 0).padded
          (Mldsa.intProduct (.ofFn (selfAdjoint κ)) (chal y)) drawn[n]!.1) (stream (K.X g B₀).H "glaze/score" [str seed, str id', two i, two b])
          (pos (cnt n)) = some (roundedUp (Score.inUnits (Spec.padded (Y.Δ.row B.row) κ (fn drawn[n]!.1.g) y)
            ((series (Y.shape B.row)).normal (Streams.along V (cnt n)))) 56, pos (cnt n + 1)) := by
        have := p3 _ le
        rw [at_ofFn V ⟨_, le⟩] at this
        rw [Streams.along, dif_pos le]
        exact dither_eq (Y.Δ.row B.row) (Y.shape B.row) κ y len this
      simp only [Pool.sentScore, kp, ex, dz, Option.isSome_some, if_true]
      rw [show (Y.numbers (K.X g B₀) (dealt i).1 B₀).b = (Y.Δ.row B.row).b from rfl, Honest.need_true ((room_eq κ y).trans_le room), Honest.lift_bind]
      simp only [o, hc, Option.elim_some, map_add, map_intCast, show (Y.numbers (K.X g B₀) (dealt i).1 B₀).perBlock = B.K from rfl, ← co]
      rfl
    have eo' : (List.range B.K).map (fun n => field (o n)) = List.ofFn fun n : Fin B.K => field (o n) :=
      List.ext_getElem (by simp) fun n _ _ => by simp
    have text : textStep K g dealt i a.1 B₀ (.score m) seed (s.signers i a) = some (.ok (putF (List.ofFn fun n : Fin B.K => field (o n))),
        { s.signers i a with pool := some (p.put b (.bound drawn { bd with picks, scores := List.ofFn fun n : Fin B.K => field (o n) })) }) := by
      have oe := opened_eq (i := i) (S := a.1) X (by have : B.blocks * B.K < 2 ^ 16 := a11; show B.K < _; nlinarith) (dealt i) (fun _ => 0)
        (dealt i).1 (id := id') (small hb) w.sums k7 sd
      rw [← z.named.1, ← z.named.2.1, show padded B₀ w.sums = bd.sums from k6.symm] at oe
      simp only [textStep, Request.call, Signer.step, Signer.onPool, hp, Pool.score, parse z, Honest.lift_bind, Pool.names,
        Honest.need_true (⟨trivial, hb'⟩ : _ ∧ _), hs, Honest.need_true k0, opn.2 ok, oe, orElse, Option.elim]
      rw [stream_other _ _ _ _ _ _ (by decide), z.named.1]
      refine congrArg (Option.map _) (show Run.keep p _ = some (_, _) from ?_)
      unfold Run.keep
      refine (congrArg (Option.map _) (History.run_bind.2 ⟨(_, _), fold, rfl⟩)).trans ?_
      rw [eo']; rfl
    have pad : (fun n : Fin B.K => field (o n)) = fun n : Fin B.K => field (padWith 0 (fun n : Fin B.K => o n) n) :=
      funext fun n => by rw [padWith_fin]
    refine ⟨_, _, _, _, _, _, _, _, _, start, rfl, text, congrArg (fun f => some (putF (List.ofFn f))) pad, h.onPool hi ep (.inl Bool.false_ne_true)
      (.inner ⟨rfl, rfl, rfl⟩ fun x e => ⟨update_of_ne e .., rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩) (.refl ..) rfl (h.signers i a hi).1 ?_⟩
    show Pooled K g i a _ t _ _
    rw [Pooled, ep]
    refine ⟨_, r, mm, update_self .., a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13, a14,
      z.put hb' ?_ nr rfl rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) ⟨k1, k2, fun e => ?_, k3, ?_, ?_, fun n hn => ?_, fun x hx => ?_⟩⟩
    · by_contra e
      rw [z.early (by simpa using e) b hb'] at hs; cases hs
    · have := congrArg List.length e
      simp [picks] at this; omega
    · exact List.ext_getElem (by simp [picks]) fun n x _ => by
        have x : n < B.K := by simpa [picks] using x
        rw [List.getElem_map, List.getElem_ofFn, ← getElem!_pos picks n (by simpa [picks] using x), pk n x, padWith_fin]
    · exact congrArg List.ofFn pad
    · exact dif_neg (Nat.not_lt.2 hn)
    · obtain ⟨y, -, e⟩ := List.mem_map.1 hx
      rw [eo]
      exact X.views _ _ _ x e
  all_goals
    refine refuse (start.trans (by simp only [ev₀_pure, PMF.pure_map])) fun p hp drawn bd hb' e e0 _ => ?_
    rw [hp] at z
    have st := z.stages b hb'
    rw [hst, e] at st
    first | exact st.elim | exact st.2.2.1 e0

end Refine.Glaze.Play
