import Refine.Glaze.Proof.Carried.Early.Fold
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}

theorem keep_error {O : Outside} {Γ : Setting} {κ : Key} {σ : Signer} {x : Pool → Run (Bytes × Pool)}
    (h : ∀ p ∈ σ.pool, ∃ e, (x p).run = some (.error e)) : ∃ e, σ.onPool (fun p => Run.keep p (x p)) = some (.error e, σ) := by
  unfold Signer.onPool
  rcases hp : σ.pool with _ | p
  · exact ⟨_, rfl⟩
  · obtain ⟨e, he⟩ := h p hp
    exact ⟨e, by simp only [Run.keep, he, Option.map_some, ← hp]⟩
theorem opened_eq {X : Outer} {φ B₀} (hX : ReadsAll X g φ B₀) (d f k) {id : B32} {b} (hb : b < 2 ^ 16) (w : Glaze.Game.Block Y.G (Pad 10))
    (sd : Party Y.ρ → B32) :
    openSums (programsFor X d i S f).H (Y.numbers X k) (str id) (across (G := Y.G) S (·.val)) b (padded w) (across (G := Y.G) S fun j => str (sd j)) =
    some (List.ofFn fun n => padList (w n - ∑ l ∈ S, if l ∈ S then g (.inl (.inr (.inl (.inl (.cellPad id l b (sd l) n))))) else 0)) := by
  unfold openSums
  rw [show (Y.numbers X k).perBlock = Y.G.ρ.K from rfl, show (Y.numbers X k).cells = 6 * 256 from rfl, show (Y.numbers X k).bits = 10 from rfl,
    unpack_padded]
  simp only [Option.bind_eq_bind, Option.bind_some, across_length, guard, if_true, Option.pure_def, Option.some.injEq]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun k a _ => ?_
  have hk : k < Y.G.ρ.K := by rwa [List.length_map, List.length_range] at a
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine eq_padList (by rw [List.length_map, List.length_range]) fun t => ?_
  rw [getElem!_pos _ _ (by rw [List.length_map, List.length_range]; exact t.isLt), List.getElem_map, List.getElem_range,
    Honest.flat_get Y.G.ρ.K (6 * 256) _ (fun k hk => (rowOf_ok _ k hk).1) hk t.isLt, rowOf, dif_pos hk, padList_get,
    Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe,
    range_across (G := Y.G) (S := S) (g := fun l => (((if l ∈ S then g (.inl (.inr (.inl (.inl (.cellPad id l b (sd l) ⟨k, hk⟩))))) else 0 : Pad 10) t).val : ℤ)),
    across_sum, val_sub_sum]
  · simp only [Pi.sub_apply, Finset.sum_apply]
  · intro l u a
    have z : padList _ = cellPad X.H (str id) u b (str (sd u)) k 1536 10 := hX.gives (.inl (.inr (.inl (.inl (.cellPad id u b (sd u) ⟨k, hk⟩))))) hb
    rw [a.get, a.get, cellPad, stream_other _ _ _ _ _ (by decide), ← cellPad, ← z, padList_get, if_pos a.mem]

theorem handles_score : Handles (· matches .score _) := by
  intro Y K g pub dealt hg hk i S x hx hi
  obtain ⟨m, rfl⟩ : ∃ m, x = .score m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  refine coupled_plain K hi rfl fun s t c h id B ep seed => ?_
  have X := K.reads g 0 hg
  have P := (h.signers i S hi).2
  have P' := P
  rw [Pooled, ep] at P'
  obtain ⟨h', r, mm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z⟩ := P'
  obtain ⟨K0, -⟩ := rows_K hk.row
  have small {b} (hb : b < B) : b < 2 ^ 16 := by nlinarith
  refine ⟨fun ec => keep_error (O := programsFor (K.X g 0) (dealt i) i S fun _ => 0) (Γ := Y.numbers (K.X g 0) (dealt i).1)
    (κ := keyFor (K.X g 0) (dealt i) i S) fun p hp => score_stays ?_, fun y ec => ?_⟩
  · rintro ⟨b, seeds, drawn, bd, e1, hb, hs, -⟩
    rw [hp] at z
    have sh := Parse.all_ok.1 e1
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at sh
    obtain ⟨_, _, -, _, _, -, _, _, a3, ⟨-, -, rfl⟩, -⟩ := sh
    obtain ⟨sd, hsd⟩ := exists_strs (G := Y.G) (S := S) ((Parse.many_shape a3).1.trans (z.place hi).1) (Parse.many_shape a3).2.1
    refine anyOf_none (Option.map_eq_none_iff.1 ec) (.score id b sd) ⟨?_, rfl, by rw [← a7, ← z.named.2.2.2]; exact hb, fun a => ?_⟩
    · show m = _
      rw [score_request e1, z.named.1, hsd]
    · rw [z.retired b a] at hs; cases hs
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ec
  replace hy := anyOf_some hy
  cases y <;> try exact hy.1.elim
  rename_i id' b sd
  obtain ⟨hm, rfl, hb, nr⟩ := hy
  replace hm : m = str id' ++ two b ++ (across (G := Y.G) S fun j => str (sd j)).flatten := hm
  have parse {p : Pool} (L : Live g i S t (c.state i) id' h' r mm p) : Parse.all (do
      pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) m = .ok (p.id, b, across (G := Y.G) S fun j => str (sd j)) := by
    rw [hm, L.named.1]
    refine Honest.head_app (f := fun id b => do pure (id, b, ← Parse.many 32 p.set.length)) (str_length _) (small hb) ?_
    simp only [Parse.bind_some, Parse.pure_some]
    exact ⟨_, _, by simpa using Honest.many_app (s := []) (by simp [(L.place hi).1]) (fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_across.1 hx; exact str_length _), rfl, rfl⟩
  have pc (l : Party Y.ρ) : padCommit (programsFor (K.X g 0) (dealt i) i S fun _ => 0).H (str id') l b (str (sd l)) =
      str (g (.inl (.inr (.inl (.inl (.padCommit id' l b (sd l))))))) := by
    rw [padCommit, digest, stream_other _ _ _ _ _ (by decide)]
    exact (X.gives (.inl (.inr (.inl (.inl (.padCommit id' l b (sd l)))))) (small hb)).symm
  have refuse (hgm : gameStep g i 0 (.score id' b sd, fun _ => none) seed (c.state i) c.shared =
        .pure ((((.inner .refused, (c.state i).1.1), (c.state i).2), (c.state i).1.2, none), c.shared))
      (ht : ∀ p ∈ (s.signers i S).pool, ∀ drawn bd, b < p.blocks → p.state[b]! = .bound drawn bd → bd.picks = [] →
        p.opens ((List.range p.set.length).map fun l => padCommit (programsFor (K.X g 0) (dealt i) i S fun _ => 0).H p.id p.set[l]! b
          (across (G := Y.G) S fun j => str (sd j))[l]!) bd.cms ≠ .ok ()) :
      ∃ said o st u kept r σ', gameStep g i 0 (.score id' b sd, fun _ => none) seed (c.state i) c.shared =
        .pure ((((said, st), u), kept, o), c.shared) ∧ textStep K g dealt i S (.score m) seed (s.signers i S) = some (r, σ') ∧
        r.toOption = spoken K.φ (said, o) ∧ Sim g pub dealt (placed s i S σ') (noted t i id' (.score m) r.toOption)
          (stepped c i 0 (.inr (.score id' b sd, fun _ => none)) (said, o) ((st, kept), u) c.shared) := by
    obtain ⟨e, he⟩ := keep_error (O := programsFor (K.X g 0) (dealt i) i S fun _ => 0) (Γ := Y.numbers (K.X g 0) (dealt i).1)
      (κ := keyFor (K.X g 0) (dealt i) i S) (σ := s.signers i S) (x := fun p => p.score (programsFor (K.X g 0) (dealt i) i S fun _ => 0)
        (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) m (str seed)) fun p hp => score_stays (by
          rintro ⟨b', seeds, drawn, bd, e1, c1, c2, c3, c4⟩
          rw [hp] at z
          obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ((parse z).symm.trans e1)) |>.imp_right Prod.mk.inj
          exact ht p hp drawn bd c1 c2 c3 c4)
    exact ⟨_, _, _, _, _, _, _, hgm, he, rfl, h.onPool hi ep Bool.false_ne_true (.inl Bool.false_ne_true) (.refl ..) (.refl ..) rfl
      (h.signers i S hi).1 P⟩
  have start := ev₂_map g i (supplied g i seed (.inr (.score id' b sd))) (fun _ => none)
    (inner₅ i (supplied g i seed (.inr (.score id' b sd))) 0 (fun _ => none) (.inr (.score id' b sd)) (c.state i).1.1 (c.state i).2)
    (fun r => ((Said₂.inner r.1.1, r.1.2), r.2)) ((c.state i).1.2, none) c.shared
  rw [← step₂_score, ev₂_inner] at start
  simp only [Glaze.Game.control, a1] at start
  rcases hst : h'.stage b with _ | _ | ⟨w, ct⟩ | _ | _ | _ <;> simp only [hst] at start
  case bound =>
    rcases hp : (s.signers i S).pool with _ | p <;> rw [hp] at z
    · rw [show h'.stage b = .fresh by first | exact z.2.2.1 b hb | exact z.2.2.1 b] at hst; cases hst
    have hb' : b < p.blocks := by rw [z.named.2.2.2, a7]; exact hb
    have st := z.stages b hb'
    rw [hst] at st
    rcases hs : p.state[b]! with _ | _ | ⟨drawn, bd⟩ | _ | _ <;> rw [hs] at st <;> try exact st.elim
    swap
    · rcases st with st | st
      · exact (nr st).elim
      · cases st
    obtain ⟨k1, k2, k0, k3, k4, k5, k6⟩ := st
    obtain ⟨n, pl⟩ := z.place hi
    rw [a6] at k5
    rw [ev₀_bind, ev₀_members (v := fun l => g (.inl (.inr (.inl (.inl (.padCommit id' l b (sd l))))))) (h := fun _ _ => rfl), PMF.pure_bind, a5] at start
    have opn : p.opens ((List.range p.set.length).map fun l => padCommit (programsFor (K.X g 0) (dealt i) i S fun _ => 0).H p.id p.set[l]! b
        (across (G := Y.G) S fun j => str (sd j))[l]!) bd.cms = .ok () ↔
        ∀ j ∈ S, (if j ∈ S then g (.inl (.inr (.inl (.inl (.padCommit id' j b (sd j)))))) else 0) = w.cms j := by
      have one {l j} (a : At (G := Y.G) S l j) : ((List.range p.set.length).map fun l => padCommit (programsFor (K.X g 0) (dealt i) i S fun _ => 0).H
          p.id p.set[l]! b (across (G := Y.G) S fun j => str (sd j))[l]!)[l]! = bd.cms[l]! ↔
          (if j ∈ S then g (.inl (.inr (.inl (.inl (.padCommit id' j b (sd j)))))) else 0) = w.cms j := by
        rw [getElem!_pos _ _ (by simpa [n] using a.lt), List.getElem_map, List.getElem_range, k5, a.get, z.named.2.1, a.get, a.get, z.named.1,
          pc, if_pos a.mem, str_inj]
      refine ⟨fun e j hj => ?_, fun e => Honest.opens_ok p fun l hl => ?_⟩
      · obtain ⟨l, a⟩ := at_of_mem (G := Y.G) hj
        exact (one a).1 (History.opens_each e l (n ▸ a.lt))
      · obtain ⟨j, a⟩ := at_of_lt (G := Y.G) (n ▸ hl)
        exact (one a).2 (e j a.mem)
    by_cases ok : ∀ j ∈ S, (if j ∈ S then g (.inl (.inr (.inl (.inl (.padCommit id' j b (sd j)))))) else 0) = w.cms j
    swap
    · rw [if_neg ok] at start
      refine refuse (start.trans (by simp only [ev₀_pure, PMF.pure_map])) fun p' hp' _ _ _ e _ a => ?_
      obtain rfl := Option.some.inj (hp.symm.trans hp')
      cases hs.symm.trans e
      exact ok (opn.1 a)
    rw [if_pos ok] at start
    have kk := h.keys i
    set k := (c.state i).1.1.1.1
    set κ := Y.Δ.shape (Y.Δ.rest (c.state i).1.1.1.2.2.key S i)
    let W (n : Fin Y.ρ.K) : Pad 10 := w.sums n - ∑ l ∈ S, if l ∈ S then g (.inl (.inr (.inl (.inl (.cellPad id' l b (sd l) n))))) else 0
    let C (n : ℕ) : Option Chal := if a : n < Y.ρ.K then picked g k bd.mu (W ⟨n, a⟩) else none
    let cnt (n : ℕ) : ℕ := (List.range n).countP fun j => (C j).isSome
    let V := g (.inr (.score seed (id', i, b)))
    let o (n : ℕ) : Score := (C n).elim 0 fun x => (r.coins (b * Y.ρ.K + n)).1 + (roundedUp (Score.inUnits
      (Spec.padded Y.ρ κ (fn drawn[n]!.1.g) x) ((series Y.shape).normal (Streams.along V (cnt n)))) 56 : ℤ)
    have step (n) : cnt (n + 1) = cnt n + if (C n).isSome then 1 else 0 := by
      simp only [cnt, List.range_succ, List.countP_append, List.countP_singleton]
    rw [ev₀_bind, ev₀_digest, PMF.pure_bind, ← k4, ev₀_bind] at start
    have all := ev₀_count (g := g) (i := i) (supplied g i seed (.inr (.score id' b sd))) (fun _ => none) (c.state i).1.1.1.2.2.pair (fun _ => none)
      (c.state i).1.1.2 ((c.state i).1.2, none) c.shared k ((c.state i).1.1.1.2.2, (c.state i).2) Y.ρ.K (fun n => do
        let pads ← forMembers (Γ := Y.G) S 0 fun j => op (.ora (.cellPad id' j b (sd j) n))
        let c ← steer (Γ := Y.G) k bd.mu (w.sums n - ∑ j ∈ S, pads j)
        (c, ·) <$> c.elim (pure 0) fun c => op (.score id' S (Glaze.Game.number (Γ := Y.G) b n) c)) (fun n => (C n, o n)) cnt fun n => by
      rw [ev₀_bind, ev₀_members (v := fun l => g (.inl (.inr (.inl (.inl (.cellPad id' l b (sd l) n)))))) (h := fun _ _ => rfl), PMF.pure_bind,
        ev₀_bind, ev₀_steer, PMF.pure_bind, ev₀_map, step]
      have ec : picked g k bd.mu (W n) = C n := by simp only [C, dif_pos n.isLt]
      simp only [W] at ec
      simp only [ec, o]
      rcases C n with _ | x
      · exact PMF.pure_map _ _
      obtain ⟨-, -, e, d, l1, l2, -⟩ := k1.2 n n.isLt
      obtain ⟨d1, -⟩ := k2 n n.isLt
      refine (congrArg _ (ev₀_score _ _ _ _ _ _ _ _ (_, cnt n) a2 l1 d1)).trans ((PMF.pure_map _ _).trans ?_)
      simp only [l2, Option.elim_some, Option.isSome_some, if_true]
      rw [← round_up _ _ (by norm_num)]
      rfl
    rw [show cnt 0 = 0 from rfl] at all
    rw [all, PMF.pure_bind, ev₀_pure, PMF.pure_map, PMF.pure_map] at start
    obtain ⟨j, hj⟩ := X.gives (.inr (.score seed (id', i, b))) (small hb)
    obtain ⟨pos, p0, -, -, p3⟩ := draws_chain hj
    let picks := (List.ofFn fun n => padList (W n)).map fun x => (K.X g 0).steer (dealt i).1 bd.mu x
    have pk (n) (a : n < Y.ρ.K) : picks[n]!.map (·.c) = (C n).map chal := by
      rw [getElem!_pos _ _ (by simpa [picks] using a), List.getElem_map, List.getElem_ofFn, X.steers]
      simp only [C, dif_pos a, kk.1.trans kk.2.1.symm]
    have fold := scoreFold_eq (O := programsFor (K.X g 0) (dealt i) i S fun _ => 0) (Γ := Y.numbers (K.X g 0) (dealt i).1)
      (κ := keyFor (K.X g 0) (dealt i) i S) (p := p) (picks := picks) (drawn := drawn) (b := b)
      (f := stream (K.X g 0).H "glaze/score" [str seed, str id', two i, two b]) (fun n => field (o n)) (fun n => pos (cnt n)) Y.ρ.K p0 fun n a => by
      have e := pk n a
      rw [step]
      rcases hp : picks[n]! with _ | x <;> rcases hc : C n with _ | y <;> rw [hp, hc] at e
      · simp [o, hc]
      · simp at e
      · simp at e
      have le : cnt n < Y.ρ.K := (List.countP_le_length.trans_eq List.length_range).trans_lt a
      have ex : x.c = chal y := Option.some.inj e
      have kp : (keyFor (K.X g 0) (dealt i) i S).kappa = .ofFn (selfAdjoint κ) := by simp only [keyFor, κ, kk.2.2.1]
      have fit : JointTest.Fit y := picked_fit (by simpa only [C, dif_pos a] using hc)
      have room := Prem.room hk.row (kk.2.2.1 ▸ (hk.passes i S hi).2) fit
      obtain ⟨co, -⟩ := k1.2 n a
      obtain ⟨-, len, -⟩ := k2 n a
      have dz : (programsFor (K.X g 0) (dealt i) i S fun _ => 0).dithered ((programsFor (K.X g 0) (dealt i) i S fun _ => 0).padded
          (Mldsa.intProduct (.ofFn (selfAdjoint κ)) (chal y)) drawn[n]!.1) (stream (K.X g 0).H "glaze/score" [str seed, str id', two i, two b])
          (pos (cnt n)) = some (roundedUp (Score.inUnits (Spec.padded Y.ρ κ (fn drawn[n]!.1.g) y)
            ((series Y.shape).normal (Streams.along V (cnt n)))) 56, pos (cnt n + 1)) := by
        have := p3 _ le
        rw [at_ofFn V ⟨_, le⟩] at this
        rw [Streams.along, dif_pos le]
        exact dither_eq Y.ρ Y.shape κ y len this
      simp only [Pool.sentScore, kp, ex, dz, Option.isSome_some, if_true]
      rw [show (Y.numbers (K.X g 0) (dealt i).1).b = Y.ρ.b from rfl, Honest.need_true ((room_eq κ y).trans_le room), Honest.lift_bind]
      simp only [o, hc, Option.elim_some, map_add, map_intCast, show (Y.numbers (K.X g 0) (dealt i).1).perBlock = Y.ρ.K from rfl, ← co]
      rfl
    have eo : (List.range Y.ρ.K).map (fun n => field (o n)) = List.ofFn fun n : Fin Y.ρ.K => field (o n) :=
      List.ext_getElem (by simp) fun n _ _ => by simp
    have text : textStep K g dealt i S (.score m) seed (s.signers i S) = some (.ok (putF (List.ofFn fun n : Fin Y.ρ.K => field (o n))),
        { s.signers i S with pool := some (p.put b (.bound drawn { bd with picks, scores := List.ofFn fun n : Fin Y.ρ.K => field (o n) })) }) := by
      have oe := opened_eq (i := i) (S := S) X (dealt i) (fun _ => 0) (dealt i).1 (id := id') (small hb) w.sums sd
      rw [← z.named.1, ← z.named.2.1, ← k6] at oe
      simp only [textStep, Request.call, Signer.step, Signer.onPool, hp, Pool.score, parse z, Honest.lift_bind, Pool.names,
        Honest.need_true (⟨trivial, hb'⟩ : _ ∧ _), hs, Honest.need_true k0, opn.2 ok, oe, orElse, Option.elim]
      rw [stream_other _ _ _ _ _ (by decide), z.named.1]
      refine congrArg (Option.map _) (show Run.keep p _ = some (_, _) from ?_)
      unfold Run.keep
      refine (congrArg (Option.map _) (History.run_bind.2 ⟨(_, _), fold, rfl⟩)).trans ?_
      rw [eo]; rfl
    refine ⟨_, _, _, _, _, _, _, start, text, rfl, h.onPool hi ep Bool.false_ne_true (.inl Bool.false_ne_true)
      ⟨⟨rfl, rfl, rfl⟩, fun x a => ⟨update_of_ne a .., rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩ (.refl ..) rfl (h.signers i S hi).1 ?_⟩
    show Pooled g i S t _ _
    rw [Pooled, ep]
    refine ⟨_, r, mm, update_self .., a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z.put hb' ?_ nr rfl rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨k1, k2, fun e => ?_, k3, ?_, rfl⟩⟩
    · by_contra e
      rw [z.early (by simpa using e) b hb'] at hs; cases hs
    · have := congrArg List.length e
      simp [picks] at this; omega
    · exact List.ext_getElem (by simp [picks]) fun n a _ => by
        have a : n < Y.ρ.K := by simpa [picks] using a
        rw [List.getElem_map, List.getElem_ofFn, ← getElem!_pos picks n (by simpa [picks] using a), pk n a]
  all_goals
    refine refuse (start.trans (by simp only [ev₀_pure, PMF.pure_map])) fun p hp drawn bd hb' e e0 _ => ?_
    rw [hp] at z
    have st := z.stages b hb'
    rw [hst, e] at st
    first | exact st.elim | exact st.2.2.1 e0

end Refine.Glaze.Play
