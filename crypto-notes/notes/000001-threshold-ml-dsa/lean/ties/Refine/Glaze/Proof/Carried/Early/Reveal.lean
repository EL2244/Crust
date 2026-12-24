import Refine.Glaze.Proof.Carried.Early.Score
/-! # Reveal -/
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

/-- The relation after an approval in a new run. -/
theorem Sim.approve (h : Sim g pub dealt s t c) (hi : HasSigner i S) {id B} (ep : t.pool i S = some (id, B)) (M : Bytes) :
    let st := c.state i
    let st' : Y.S.State := ((((st.1.1.1.1, { st.1.1.1.2.1 with approved := update st.1.1.1.2.1.approved t.run (some ([0, 0] ++ M)) },
      st.1.1.1.2.2), st.1.1.2), st.1.2), st.2)
    let x : Command (types Y.G) ⊕ Y.S.In := .inl (.sign ⟨Glaze.Game.holding pub.1, S, [0, 0] ++ M, ()⟩)
    below g (stepAt i t.run x) c = .pure (some (.inner .done, none), stepped c i t.run x (.inner .done, none) st' c.shared) ∧
    Sim g pub dealt { s with approved := M :: s.approved } { t with run := t.run + 1 } (stepped c i t.run x (.inner .done, none) st' c.shared) := by
  intro st st' x
  refine ⟨?_, ?_⟩
  · rw [below_step g c h.corrupt i hi.1 t.run x trivial (fun _ y a => (h.started i _ y a).1.false) Bool.false_ne_true]
    refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
    have e : Glaze.Game.holding (Γ := Y.G) pub.1 = Glaze.Game.holding (c.state i).1.1.1.1 := by rw [(h.keys i).2.1]
    simp only [x, Sum.map_inl, id_eq, step₂_sign, ev₂_map, ev₂_inner, Glaze.Game.control, if_pos e, ev₀_pure, PMF.pure_map]
    rfl
  · have P := h.signers i S hi
    refine h.frame hi (h.noted hi ep).1 (σ' := s.signers i S) (by rw [update_eq_self, update_eq_self]) h.sound h.public
      (fun j => Iff.trans (by simp [stepped, Log.add, Log.Corrupt]) (h.corrupt j)) h.ideal h.asked h.answered ?_
      (fun j hj => stepped_other c hj ..) (by rw [stepped_self]; exact ⟨⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
      ⟨fun _ _ _ => rfl, fun _ _ _ => .rfl, fun _ _ _ _ => .rfl, Nat.le_succ _⟩ h.sizes (fun _ _ a => a) (h.noted hi ep).2 (.inl rfl) P.1 ?_
    · rintro j run y ⟨o, n, e⟩
      rcases List.mem_cons.1 e with e | e
      · simp only [x] at e; cases e; exact ⟨Nat.lt_succ_self _, S, M, List.mem_cons_self, rfl⟩
      · obtain ⟨a, S', M', b, d⟩ := h.started j run y ⟨o, n, e⟩
        exact ⟨a.trans (Nat.lt_succ_self _), S', M', List.mem_cons_of_mem _ b, d⟩
    · rw [stepped_self]
      have := P.2
      unfold Pooled at this ⊢
      rw [ep] at this
      simp only [ep]
      obtain ⟨h', r, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z⟩ := this
      refine ⟨h', r, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, ?_⟩
      rcases e : (s.signers i S).pool with _ | p <;> rw [e] at z
      · exact z
      · exact ⟨z.named, z.lengths, z.own, z.paths, z.lines, z.link, z.sent, z.tag, z.early, z.retired, z.stages⟩

theorem handles_reveal : Handles (· matches .reveal ..) := by
  intro Y K g pub dealt hg hk i S x hx hi s t c h
  obtain ⟨m, M, rfl⟩ : ∃ m M, x = .reveal m M := by cases x <;> first | exact ⟨_, _, rfl⟩ | cases hx
  have X := K.reads g 0 hg
  let O := programsFor (K.X g 0) (dealt i) i S fun _ => 0
  let Γ := Y.numbers (K.X g 0) (dealt i).1
  have wide : Γ.perBlock * (Γ.cells * Γ.bits / 8) = Y.G.ρ.K * 1920 := by simp only [Γ, Setup.numbers, Setting.cells]
  let s₁ : Hosted Y := { s with approved := M :: s.approved }
  have hh {y σ'} (e : (s.signers i S).onPool (fun p => Run.keep p (p.reveal O Γ m M : Except _ _)) = some (y, σ')) :
      host K g dealt (.inr (.send i S (.reveal m M))) s = .pure (y.toOption, placed s₁ i S σ') := by
    rw [host, if_neg (not_not.2 hi)]
    refine (congrArg _ (funext fun seed => (PMF.pure_map _ _).trans ?_)).trans (PMF.bind_const _ _)
    exact congrArg _ (by simp only [Request.call, Signer.step]; rw [e]; rfl)
  have no (n : ∀ p ∈ (s.signers i S).pool, ∀ a, p.reveal O Γ m M ≠ .ok a) :
      host K g dealt (.inr (.send i S (.reveal m M))) s = .pure (none, placed s₁ i S (s.signers i S)) := by
    obtain ⟨e, he⟩ := keep_error (O := O) (Γ := Γ) (κ := keyFor (K.X g 0) (dealt i) i S) (σ := s.signers i S)
      (x := fun p => (p.reveal O Γ m M : Except _ _)) fun p hp => by
        rcases e : p.reveal O Γ m M with e' | a
        · exact ⟨e', rfl⟩
        · exact (n p hp a e).elim
    exact hh he
  have P := (h.signers i S hi).2
  rcases ep : t.pool i S with _ | ⟨id, B⟩
  · rw [Pooled, ep] at P
    refine couple_pure (none, placed s₁ i S (s.signers i S), t, c) (no fun p hp => by rw [P] at hp; cases hp) ?_ (h.same i S [M])
    unfold front
    simp only [if_neg (not_not.2 hi), ep]; rfl
  rw [Pooled, ep] at P
  obtain ⟨h', r, mm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z⟩ := P
  obtain ⟨K0, -⟩ := rows_K hk.row
  have small {b} (hb : b < B) : b < 2 ^ 16 := by nlinarith
  have ff : below g (front K.φ pub.1 (.inr (.send i S (.reveal m M))) t) c = (carried K.φ t i S id B (.reveal m M)).elim (.pure ((none, t), c))
      fun y => (below g (stepAt i t.run (.inl (.sign ⟨Glaze.Game.holding pub.1, S, [0, 0] ++ M, ()⟩))) c).bind fun a =>
        (below g (stepAt i t.run (.inr y)) a.2).map fun r => ((r.1.bind (spoken K.φ), { t with run := t.run + 1 }), r.2) := by
    unfold front
    simp only [if_neg (not_not.2 hi), ep]
    cases carried K.φ t i S id B _
    · rfl
    · exact (below_bind ..).trans (congrArg _ (funext fun a => below_bind ..))
  rcases ec : carried K.φ t i S id B (.reveal m M) with _ | y
  · refine couple_pure (none, placed s₁ i S (s.signers i S), t, c) (no fun p hp a e => ?_) (by rw [ff, ec]; rfl) (h.same i S [M])
    obtain ⟨b, cms, sums, _, _, _, h1, h2, -, hb, -, h3, -⟩ := reveal_ok (r := a.1) (p' := a.2) e
    rw [hp] at z
    have sh := Parse.all_ok.1 h1
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at sh
    obtain ⟨_, _, -, _, _, -, _, _, b3, _, _, b4, _, _, b5, ⟨-, -, rfl, rfl, rfl⟩, -⟩ := sh
    obtain ⟨cs, hc⟩ := exists_strs (G := Y.G) (S := S) (h2.trans (z.place hi).1) (Parse.many_shape b4).2.1
    obtain ⟨w, hw⟩ := exists_padded (G := Y.G) (b := _) ((Parse.take_le b5).1.trans wide)
    refine anyOf_none (Option.map_eq_none_iff.1 ec) (.reveal id b cs w) ⟨?_, rfl, ⟨by rw [← a7, ← z.named.2.2.2]; exact hb, fun a => ?_⟩, ?_⟩
    · show m = _
      rw [reveal_request h1, z.named.1, ← hc, hw]
    · rw [z.retired b a] at h3; cases h3
    · obtain ⟨n, _, c1, c2⟩ := Parse.bind_some.1 b3
      have := Parse.num_lt c1
      rw [(Parse.take_le c2).1]; omega
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ec
  replace hy := anyOf_some hy
  cases y <;> try exact hy.1.elim
  rename_i id' b cs w
  obtain ⟨hm, rfl, ⟨hb, nr⟩, hM⟩ := hy
  replace hm : m = str id' ++ two b ++ le 4 M.length ++ M ++ (across (G := Y.G) S fun j => str (cs j)).flatten ++ padded w := hm
  obtain ⟨e1, h₁⟩ := h.approve hi ep M
  set st := c.state i
  set c₁ := stepped c i t.run _ _ _ c.shared
  have s1 : c₁.state i = _ := stepped_self ..
  have parse {p : Pool} (L : Live g i S t st id' h' r mm p) : Parse.all (do
      pure (← Parse.take 32, ← Parse.num 2, ← Parse.string, ← Parse.many 64 p.set.length, ← Parse.take (Γ.perBlock * (Γ.cells * Γ.bits / 8)))) m =
      .ok (p.id, b, M, across (G := Y.G) S (fun j => str (cs j)), padded w) := by
    have := Honest.head_app (f := fun id b => do
        pure (id, b, ← Parse.string, ← Parse.many 64 p.set.length, ← Parse.take (Γ.perBlock * (Γ.cells * Γ.bits / 8))))
      (s := le 4 M.length ++ M ++ ((across (G := Y.G) S fun j => str (cs j)).flatten ++ padded w))
      (y := (str id', b, M, across (G := Y.G) S (fun j => str (cs j)), padded w)) (str_length id') (small hb) (by
        simp only [Parse.bind_some, Parse.pure_some]
        refine ⟨_, _, Honest.string_app hM, _, _, Honest.many_app (by simp [(L.place hi).1]) (fun x hx => ?_), _, _, ?_, rfl, rfl⟩
        · obtain ⟨j, -, rfl⟩ := mem_across.1 hx; exact str_length _
        · have := Honest.take_app (s := []) (n := Y.ρ.K * 1920) (a := padded w) (by
            rw [padded_eq, pack_length, (Honest.pack_flatMap 10 Y.G.ρ.K (rowOf w) (rowOf_ok w)).2.1]
            show (Y.ρ.K * (6 * 256) * 10 + 7) / 8 = _
            omega)
          rwa [List.append_nil, ← show _ = Y.ρ.K * 1920 from wide] at this)
    simp only [← List.append_assoc] at this
    rw [hm, L.named.1]; exact this
  rw [ff, ec, Option.elim_some, e1, PMF.pure_bind, below_step g c₁ h₁.corrupt i hi.1 t.run
    (.inr (.reveal id' b cs w, fun _ => none)) trivial (fun a => (Bool.false_ne_true a).elim) Bool.false_ne_true, s1]
  simp only [Sum.map_inr, step₂_reveal, ev₂_map, ev₂_inner, Glaze.Game.control, a1, update_self, supplied]
  by_cases ok : h'.stage b = .committed (cs i)
  swap
  · simp only [if_neg ok, ev₀_pure, PMF.pure_map, PMF.bind_const]
    refine couple_pure (none, placed s₁ i S (s.signers i S), _, _) (no fun p hp a e => ok ?_) rfl
      (h₁.onPool (t' := { t with run := t.run + 1 }) hi ep Bool.false_ne_true (.inl Bool.false_ne_true) (s1 ▸ .refl ..) (.refl ..) rfl
        (h.signers i S hi).1 (s1 ▸ (h₁.signers i S hi).2))
    obtain ⟨b', cms, sums, _, _, _, h1, -, -, hb', -, h3, h4, -⟩ := reveal_ok (r := a.1) (p' := a.2) e
    rw [hp] at z
    cases (parse z).symm.trans h1
    have sg := z.stages b hb'
    rw [h3] at sg
    cases hst : h'.stage b <;> rw [hst] at sg <;> try exact sg.elim
    rw [(z.place hi).2.get] at h4
    exact congrArg _ (str_inj.1 (sg.2.2.1.trans h4.symm))
  rcases hp : (s.signers i S).pool with _ | p <;> rw [hp] at z
  · rw [show h'.stage b = .fresh by first | exact z.2.2.1 b hb | exact z.2.2.1 b] at ok; cases ok
  have hb' : b < p.blocks := by rw [z.named.2.2.2, a7]; exact hb
  have sg := z.stages b hb'
  rw [ok] at sg
  rcases hs : p.state[b]! with _ | ⟨drawn, sd, cm⟩ | _ | _ | _ <;> rw [hs] at sg <;> try exact sg.elim
  swap
  · rcases sg with sg | sg
    · exact (nr sg).elim
    · cases sg
  obtain ⟨k1, k2, k3, k4⟩ := sg
  have ts : p.toss.isSome := by
    by_contra e
    rw [z.early (by simpa using e) b hb'] at hs; cases hs
  obtain ⟨tt, ht⟩ := Option.isSome_iff_exists.1 ts
  obtain ⟨d, hd, ed⟩ := Option.map_eq_some_iff.1 (z.tag.1.trans (congrArg _ ht))
  let mu := Common.take 64 (g (.inl (.inl (Common.take 64 (g (.inl (.inl st.1.1.1.1.pk.encode))) ++ ([0, 0] ++ M)))))
  let ct : Dig := g (.inl (.inr (.inl (.inl (.content id' (h'.tag.getD 0) b mu (fun j => if j ∈ h'.set then some (cs j) else none) w)))))
  have emu : read (O.shake (Γ.tr ++ [0, 0] ++ M)) 0 64 = mu := by
    simp only [mu, shake_take X, List.append_assoc, (h.keys i).2.1.trans (h.keys i).1.symm, st]; rfl
  have ect : digest O.H "glaze/content" ([p.id, tt.seed, two b] ++ p.set.map two ++ [mu] ++ across (G := Y.G) S (fun j => str (cs j)) ++ [padded w]) =
      str ct := by
    have gv : given (G := Y.G) (fun j => if j ∈ h'.set then some (cs j) else none) = _ := given_onSet cs
    have := X.gives (.inl (.inr (.inl (.inl (.content id' (h'.tag.getD 0) b mu (fun j => if j ∈ h'.set then some (cs j) else none) w))))) (small hb)
      (by rw [gv, across_length, a5]; exact hi.2.2.1) (by simp only [mu, shake_take X, Honest.read_length])
    rw [digest, stream_other _ _ _ _ _ (by decide), ← digest, this, gv, across_map, across_map, a5, hd, Option.getD_some, ed, z.named.1,
      z.named.2.1, across_map]
  have text : p.reveal O Γ m M = .ok (sd, p.put b (.bound drawn ⟨str ct, mu, padded w, across (G := Y.G) S fun j => str (cs j), [], []⟩)) := by
    unfold Pool.reveal
    rw [parse z]
    simp only [Honest.ok_bind, Pool.names, Honest.need_true (⟨trivial, hb'⟩ : _ ∧ _), Honest.need_true trivial, hs, ht, orElse, Option.elim,
      (z.place hi).2.get, k3, emu, ect]
    rfl
  have o2 (u os pair sent pk p k z id b v) (w : (Vault Y.G × Draws.Store (Γ := Y.G) (routine Y.ρ Y.shape).draws) × ℕ) :
      ev₀ (α := B32) g i u os pair sent pk (op (.open id b v)) w p k z = .pure ((((w.1.1.seed (id, b), w), p), k), z) := rfl
  have o3 (u os pair sent pk w p k z id tag b mu cms sums) : ev₀ (α := Dig) g i u os pair sent pk (op (.ora (.content id tag b mu cms sums))) w p k z =
      .pure ((((g (.inl (.inr (.inl (.inl (.content id tag b mu cms sums))))), w), p), k), z) := rfl
  simp only [if_pos ok, ev₀_bind, ev₀_digest, o2, o3, PMF.pure_bind, ev₀_pure, PMF.pure_map, PMF.bind_const]
  refine couple_pure (some sd, placed s₁ i S { s.signers i S with pool := some (p.put b (.bound drawn ⟨str ct, mu, padded w,
    across (G := Y.G) S fun j => str (cs j), [], []⟩)) }, { t with run := t.run + 1 }, stepped c₁ i t.run (.inr (.reveal id' b cs w, fun _ => none))
      (.inner (.seed (st.1.1.1.2.2.seed (id', b))), none) ((((st.1.1.1.1, Ledger.staged { st.1.1.1.2.1 with
        approved := update st.1.1.1.2.1.approved t.run (some ([0, 0] ++ M)) } id' h' b (.bound ⟨[0, 0] ++ M, cs, w⟩ ct), st.1.1.1.2.2), st.1.1.2),
        st.1.2), st.2) c₁.shared) (hh (y := .ok sd) (by simp only [Signer.onPool, hp, text]; rfl))
    (by rw [← k4]; rfl) (h₁.onPool (t' := { t with run := t.run + 1 }) hi ep Bool.false_ne_true (.inl Bool.false_ne_true) ?_ (.refl ..) rfl
      (h.signers i S hi).1 ?_)
  · rw [s1]; exact ⟨⟨rfl, rfl, rfl⟩, fun x a => ⟨update_of_ne a .., rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  · unfold Pooled
    simp only [ep]
    have z' : Live g i S { t with run := t.run + 1 } st id' h' r mm p :=
      ⟨z.named, z.lengths, z.own, z.paths, z.lines, z.link, z.sent, z.tag, z.early, z.retired, z.stages⟩
    exact ⟨_, r, mm, update_self .., a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z'.put hb' ts nr rfl rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨k1, k2, rfl, rfl, by simp only [mu], by rw [a6], rfl⟩⟩

end Refine.Glaze.Play
