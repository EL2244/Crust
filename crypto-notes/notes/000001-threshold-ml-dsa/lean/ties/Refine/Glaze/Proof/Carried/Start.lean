import Refine.Glaze.Proof.Carried.StartLive
/-! # Pool1 -/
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
variable {Y : Setup} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}

theorem couple_map {γ A B D : Type} (μ : PMF γ) {x : γ → PMF A} {y : γ → PMF B} {f : D → A} {f' : D → B} {P : D → Prop}
    (h : ∀ a ∈ μ.support, ∃ p : PMF D, x a = p.map f ∧ y a = p.map f' ∧ ∀ d ∈ p.support, P d) :
    ∃ p : PMF D, μ.bind x = p.map f ∧ μ.bind y = p.map f' ∧ ∀ d ∈ p.support, P d := by
  obtain ⟨a₀, h₀⟩ := μ.support_nonempty
  choose q hq using h
  let q' (a : γ) := if c : a ∈ μ.support then q a c else q a₀ h₀
  have same {E : Type} {u v : γ → PMF E} (e : ∀ a ∈ μ.support, u a = v a) : μ.bind u = μ.bind v := by
    ext z
    refine tsum_congr fun a => ?_
    by_cases c : a ∈ μ.support
    · rw [e a c]
    · simp [(PMF.apply_eq_zero_iff _ _).2 c]
  refine ⟨μ.bind q', ?_, ?_, fun d hd => ?_⟩
  · rw [PMF.map_bind]; exact same fun a c => by simp only [q', dif_pos c]; exact (hq a c).1
  · rw [PMF.map_bind]; exact same fun a c => by simp only [q', dif_pos c]; exact (hq a c).2.1
  · obtain ⟨a, c, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hd
    simp only [q', dif_pos c] at e
    exact (hq a c).2.2 d e
theorem couple_one {A B D : Type} {x : PMF A} {y : PMF B} {f : D → A} {f' : D → B} {P : D → Prop} (d : D) (h : x = .pure (f d))
    (h' : y = .pure (f' d)) (hd : P d) : ∃ p : PMF D, x = p.map f ∧ y = p.map f' ∧ ∀ d ∈ p.support, P d :=
  ⟨.pure d, by rw [h, PMF.pure_map], by rw [h', PMF.pure_map], fun a ha => by rwa [(PMF.mem_support_pure_iff _ _).1 ha]⟩
theorem below_empty (hc : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C) (hi : i ∉ Y.C) (x : Y.S.In) (ok : Y.model.allows c.log i 0 (.inr x))
    (e : Empty₃ (Γ := Y.G) (.inr x)) : below g (stepAt i 0 (.inr x)) c = (Common.unif B32).bind fun _ =>
      .pure (some (.inner .refused, none), stepped c i 0 (.inr x) (.inner .refused, none) (c.state i) c.shared) := by
  rw [stepAt, below_map, below, Common.serve_call, Common.Threshold.Model.answer, if_pos ⟨fun h => hi ((hc i).1 h), ok, nofun⟩, fix_bind,
    PMF.map_bind]
  refine (congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun seed => ?_))
  rw [fix_bind]
  show PMF.map _ ((fixed g (Prog.serve _ (if Empty₃ (.inr x) then _ else _) _)).bind _) = _
  rw [if_pos e]
  exact (congrArg _ (PMF.pure_bind _ _)).trans (PMF.pure_map _ _)
/-- A request for a pool that is logged and refused with no change. -/
theorem Sim.asks (h : Sim g pub dealt s t c) (i S id B os) :
    Sim g pub dealt (placed { s with ideal := s.ideal, asked := (id, B) :: s.asked } i S (s.signers i S)) t
      (stepped c i 0 (.inr (.pool1 id S B, os)) (.inner .refused, none) (c.state i) c.shared) := by
  obtain ⟨a, b, -, e, f⟩ := h.logged i 0 (.pool1 id S B, os) (.inner .refused, none) (c.state i) c.shared
  have st : (stepped c i 0 (.inr (.pool1 id S B, os)) (.inner .refused, none) (c.state i) c.shared).state = c.state := by
    funext j
    by_cases n : j = i
    · rw [n, stepped_self]
    · rw [stepped_other c n]
  have sg : (placed { s with ideal := s.ideal, asked := (id, B) :: s.asked } i S (s.signers i S)).signers = s.signers := by
    simp only [placed, update_eq_self]
  exact ⟨h.sound, a, b, h.ideal, congrArg (_ :: ·) h.asked, e (.inl nofun), fun j r x w => h.started j r x (f j r x w), by rw [st]; exact h.keys, h.sizes,
    by rw [st, sg]; exact h.took, by rw [sg]; exact h.last, by rw [st, sg]; exact h.signers⟩

attribute [local irreducible] Sealed.commit grown Sealed.keyed in
theorem handles_start : Handles (· matches .start _) := by
  intro Y K g pub dealt hg keys i S x hx hi s t c h
  obtain ⟨m, rfl⟩ : ∃ m, x = .start m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  have none' := (h.signers i S hi).1
  have refuse (seed B) (s' : Hosted Y) : runs K g dealt i S (.start m) seed B (s.signers i S) s' = .pure (none, placed s' i S (s.signers i S)) := by
    unfold runs
    dsimp only
    rw [if_neg nofun, PMF.pure_map]
    obtain ⟨e, he⟩ := admit_none (O := programsFor (K.X g B) (dealt i) i S fun _ => 0) (Γ := Y.numbers (K.X g B) (dealt i).1)
      (κ := keyFor (K.X g B) (dealt i) i S) none' m (str seed)
    rw [Request.call, Signer.step, he]; rfl
  have same : ({ s.signers i S with coins := none } : Signer) = s.signers i S := by rw [← none']
  rw [host, front, if_neg (not_not.2 hi), if_neg (not_not.2 hi)]
  dsimp only
  rcases eo : opening₁ S m with _ | ⟨id, B⟩
  · exact couple_one (none, placed s i S (s.signers i S), t, c) ((congrArg _ (funext fun seed => refuse seed 0 s)).trans (PMF.bind_const _ _))
      rfl (h.same i S [])
  obtain ⟨hB, rfl⟩ : B < 2 ^ 16 ∧ m = _ := by
    unfold opening₁ anyOf at eo
    split at eo
    · rename_i w
      have := w.choose_spec
      rwa [Option.some.inj eo] at this
    · cases eo
  dsimp only [Option.elim_some]
  rw [below_bind]
  by_cases caps : ∑ p ∈ insert (id, B) s.asked.toFinset, p.2 * Y.ρ.K ≤ Y.n.Qa ∧ s.asked.length < Y.Qr
  swap
  · simp only [if_neg caps]
    rw [below_away g c i 0 _ (by rwa [allows_pool1, h.asked]), PMF.pure_bind]
    exact couple_one (none, s, t, c) (PMF.bind_const _ _) rfl h
  simp only [if_pos caps]
  have ok : Y.model.allows c.log i 0 (.inr (.pool1 id S B, fun _ => none)) := by rwa [allows_pool1, h.asked]
  by_cases z : B = 0
  · subst z
    rw [below_empty h.corrupt hi.1 _ ok rfl, PMF.bind_bind]
    refine couple_map _ fun seed _ => couple_one (none, _, t, _) ?_ (PMF.pure_bind _ _) (h.asks i S id 0 _)
    rw [if_pos rfl, PMF.pure_bind]; exact (congrArg (runs K g dealt i S _ seed 0 · _) same).trans (refuse ..)
  have pos : 0 < B := Nat.pos_of_ne_zero z
  have KK := row_facts keys.row
  rw [below_step g c h.corrupt i hi.1 0 _ ok nofun (by cases B; exact (z rfl).elim; exact nofun), PMF.bind_bind]
  refine couple_map _ fun seed _ => ?_
  simp only [if_neg z, Sum.map_inr, Sum.elim_inr]
  have stay : (runs K g dealt i S (.start _) seed B { s.signers i S with coins := (none : Option _).map (delivered g dealt (K.X g B) i S id B) }
      { s with ideal := s.ideal, asked := (id, B) :: s.asked }) = _ := (congrArg (runs K g dealt i S _ seed B · _) same).trans (refuse ..)
  by_cases new : (c.state i).1.1.1.2.1.pools id = none
  swap
  · rw [game_old _ _ _ _ _ _ _ _ _ new, take_again i id S B (h.took i hi.1 id (.inl new)), PMF.pure_bind, PMF.pure_map, PMF.pure_bind]
    exact couple_one (none, _, t, _) stay rfl (h.asks i S id B _)
  generalize hu : supplied g i seed (.inr (.pool1 id S B)) = u
  choose f hf using fun b => fixed_still (argued g) _ (still_commit (blockAt g i u (c.state i) id S b) (id, i, b))
  rw [game_pool1 g i u _ _ id S B hf _ ⟨hi.2.1, hi.2.2.2⟩ new (Nat.mul_pos pos (by omega)), h.ideal, PMF.map_comp, PMF.bind_map]
  refine couple_map _ fun r hr => ?_
  rcases take_support i id S B hr with rfl | ⟨p, v, hp, pB, fresh, rfl⟩
  · exact couple_one (none, _, t, _) stay (by rw [← h.ideal]; rfl) (h.asks i S id B _)
  have small : B * Y.ρ.K < 2 ^ 16 := pB ▸ h.sizes id p hp
  have untaken (a : Took s.ideal i id) : False := by
    obtain ⟨p', e, a⟩ := a
    rw [Option.mem_def, hp] at e; cases e; exact fresh a
  obtain ⟨k1, k2, k3, k4⟩ := h.keys i
  obtain ⟨drawn, make⟩ := make_text i u (c.state i) id S B (K.reads g B hg) keys.row (dealt i) k3 (keys.passes i S hi).1 seed hu.symm small (v · i) hf fun _ => 0
  generalize hP : poolAt (g := g) i u (c.state i) id S B (v · i) f (programsFor (K.X g B) (dealt i) i S fun _ => 0).H = P at make
  have pc : (delivered g dealt (K.X g B) i S id B (v · i)).shares = P.coins := by
    rw [← hP]
    exact List.map_congr_left fun n hn => by
      rw [← k4]; exact congrArg coin (if_pos (List.mem_range.1 hn)).symm
  have adm := admit_text i id S B (K.X g B) keys.row (dealt i) (fun _ => 0) hi hB pos
    (σ := { s.signers i S with coins := some (delivered g dealt (K.X g B) i S id B (v · i)) }) (c := P.coins)
    (by rw [← hP]; exact (List.length_map _).trans List.length_range)
    (fun a => untaken (h.took i hi.1 id (.inr (.inr (.inr ⟨S, a⟩))))) (by rw [← pc]; simp only [delivered])
  have pid : P.id = str id ∧ P.set = across (G := Y.G) S (·.val) ∧ P.place = (across (G := Y.G) S (·.val)).idxOf i.val := hP ▸ ⟨rfl, rfl, rfl⟩
  rw [pid.1, pid.2.1, pid.2.2] at make
  let z' : Ideal Y.G := { s.ideal with coins := update s.ideal.coins id (some { p with taken := insert i p.taken, shares := some v }) }
  have fr {σ' t' y st} (b : Beside id (c.state i) st) (n : Renoted i S id t t')
      (l : σ'.last = (s.signers i S).last ∨ σ'.last = some (str id)) (cn : σ'.coins = none) (here : Pooled g i S t' st σ') :
      Sim g pub dealt (placed { s with ideal := z', asked := (id, B) :: s.asked } i S σ') t'
        (stepped c i 0 (.inr (.pool1 id S B, fun _ => none)) (y, none) st z') := by
    obtain ⟨a1, a2, -, a4, a5⟩ := h.logged i 0 (.pool1 id S B, fun _ => none) (y, none) st z'
    refine h.frame hi (fun S' B' hi' e => (untaken (h.noted hi' e).2).elim) rfl h.sound a1 a2 rfl (congrArg (_ :: ·) h.asked) (a4 (.inl nofun))
      (fun j r x w => (h.started j r x (a5 j r x w)).imp_left fun l => l.trans_le n.run) (fun j hj => stepped_other c hj ..)
      (by rwa [stepped_self]) n (fun id' q hq => ?_) (fun j id' ⟨q, hq, a⟩ => ?_) ⟨_, update_self .., Finset.mem_insert_self ..⟩ l cn
      (by rwa [stepped_self])
    · by_cases e : id' = id
      · subst e; cases (update_self ..).symm.trans hq; exact h.sizes _ p hp
      · exact h.sizes id' q ((update_of_ne e ..).symm.trans hq)
    · by_cases e : id' = id
      · subst e; cases hp.symm.trans hq; exact ⟨_, update_self .., Finset.mem_insert_of_mem a⟩
      · exact ⟨q, (update_of_ne e ..).trans hq, a⟩
  dsimp only [Function.comp_apply, Option.map_some]
  unfold runs
  dsimp only
  rw [if_neg nofun, PMF.pure_map, Request.call, Signer.step, Signer.start, adm]
  dsimp only
  rw [Run.keep, ExceptT.run_bind]
  erw [make]
  by_cases fits : ∀ n < B * Y.ρ.K, (entryAt i u (c.state i) S n).1.Fits
  · simp only [if_pos fits]
    have L := live_start (t := { t with pool := update t.pool i (update (t.pool i) S (some (id, B))) }) i u (c.state i) id S B (K.reads g B hg)
      (dealt i) (fun _ => 0) (v · i) hf fits drawn (fun a => untaken (h.took i hi.1 id (.inr (.inl a))))
      fun b a => untaken (h.took i hi.1 id (.inr (.inr (.inl ⟨b, a⟩))))
    rw [hP] at L
    generalize hM : madeOf g id i B (leafAt g i u (c.state i) id S B (v · i)) (blockAt g i u (c.state i) id S) f u.salts = M at L ⊢
    refine couple_one (some (root P.tree ++ P.tossCommit ++ P.checkCommit), _, _, _) rfl ?_
      (fr (σ' := ⟨none, some P, some (str id)⟩) (t' := { t with pool := update t.pool i (update (t.pool i) S (some (id, B))) })
        (y := .line (round₂ g i u (c.state i) id S B (v · i) M).own) (st := joined g i u (c.state i) id S B (v · i) M) ⟨⟨rfl, rfl, rfl⟩, fun id' e => ?_⟩
        ⟨fun j S' e => ?_, fun _ _ _ => .rfl, fun _ _ _ _ => .rfl, le_rfl⟩ (.inr rfl) rfl ?_)
    · rw [← L.own.1, ← L.own.2.1, ← L.own.2.2.1]; rfl
    · exact ⟨update_of_ne e .., update_of_ne e .., update_of_ne e .., update_of_ne e .., fun n => ⟨rfl, if_neg e, rfl⟩⟩
    · by_cases a : j = i
      · subst a; simp only [update_self]; exact update_of_ne (fun b => e (by rw [b])) ..
      · exact congrFun (update_of_ne a ..) _
    · unfold Pooled
      simp only [update_self]
      exact ⟨_, _, _, update_self .., update_self .., update_self .., update_self .., rfl, rfl, rfl, hM ▸ rfl, rfl, pos, small, L⟩
  · simp only [if_neg fits]
    have b : Beside id (c.state i) (unfitAt g i (c.state i) id S B (v · i)) :=
      ⟨⟨rfl, rfl, rfl⟩, fun id' e => ⟨rfl, update_of_ne e .., update_of_ne e .., rfl, fun n => ⟨rfl, rfl, rfl⟩⟩⟩
    refine couple_one (none, _, t, _) ?_ rfl (fr (σ' := s.signers i S) (y := .inner .refused) b (.refl ..) (.inl rfl) none' ?_)
    · exact congrArg (fun σ => PMF.pure ((none : Option Bytes), placed { s with ideal := z', asked := (id, B) :: s.asked } i S σ)) same
    · exact (h.signers i S hi).2.beside (.refl i ∅ id t) (fun e => by cases e; cases hi.2.1) b fun B' e => (untaken (h.noted hi e).2).elim

end Refine.Glaze.Play
