import Refine.GlazeNamed.Proof.Carried.StartLive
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Named (Sn Shelf)
variable {Y : Setup} {K : Funs Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S}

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
/-- A request for a pool that is logged and refused with no change. -/
theorem Sim.asks (h : Sim K g pub dealt s t c) (i) (a : Seat Y) (id b) :
    Sim K g pub dealt { s with asked := (id, b, Named.rowOf (Γ := Y.G) a.1 a.2, a.2) :: s.asked } t
      (stepped c i 0 (.inr (.request id a.1 b a.2)) (.inner (.inner .refused, none)) (c.state i) c.shared) := by
  obtain ⟨x, y, -, e, f⟩ := h.logged i 0 (.request id a.1 b a.2) (.inner (.inner .refused, none)) (c.state i) c.shared
  have st : (stepped c i 0 (.inr (.request id a.1 b a.2)) (.inner (.inner .refused, none)) (c.state i) c.shared).state = c.state := by
    funext j
    by_cases n : j = i
    · rw [n, stepped_self]
    · rw [stepped_other c n]
  exact ⟨h.sound, x, y, h.ideal, congrArg (_ :: ·) h.asked, e (.inl nofun), fun j r x w => h.started j r x (f j r x w), by rw [st]; exact h.keys,
    by rw [st]; exact h.files, h.sizes, by rw [st]; exact h.took, h.last, by rw [st]; exact h.signers⟩
theorem placed_same (s : Hosted Y) (i a) : placed s i a (s.signers i a) = s := by simp only [placed, update_eq_self]
theorem outward_refused (sh : Shelf) (id S b sn o) : fixed (publicly g) (sh.outward (Γ := Y.G) (.request id S b sn) (.inner .refused, o)) =
    .pure ((.inner .refused, o), sh) := by cases sn <;> rfl
theorem outward_line (sh : Shelf) (id S b sn x o) : fixed (publicly g) (sh.outward (Γ := Y.G) (.request id S b sn) (.line x, o)) =
    .pure ((.line x, o), if sn.isSome then { sh with centred := insert id sh.centred } else sh) := by cases sn <;> rfl

attribute [local irreducible] Sealed.commit grown Sealed.keyed in
theorem handles_start : Handles (· matches .start _) := by
  intro Y K g pub dealt hg keys i a x hx hi s t c h
  obtain ⟨m, rfl⟩ : ∃ m, x = .start m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  have none' := (h.signers i a hi).1
  have refuse (seed B) (s' : Hosted Y) (e : s'.signers = s.signers) : runs K g dealt i a (.start m) seed B (s.signers i a) s' = .pure (none, s') := by
    unfold runs
    dsimp only
    rw [if_neg nofun, PMF.pure_map]
    obtain ⟨e', he⟩ := admit_none (O := programsFor (K.X g B) (dealt i) i a.1 B fun _ => 0) (Γ := Y.numbers (K.X g B) (dealt i).1 B)
      (κ := keyFor (K.X g B) (dealt i) i a.1 B) none' m (str seed)
    rw [Request.call, Signer.step, he, ← e]
    exact congrArg (fun x => PMF.pure ((none : Option Bytes), x)) (placed_same s' i a)
  have same : ({ s.signers i a with coins := none } : Signer) = s.signers i a := by rw [← none']
  rw [host, front, if_neg (not_not.2 hi), if_neg (not_not.2 hi)]
  dsimp only
  rcases eo : opening₁ a.1 m with _ | ⟨id, b⟩
  · exact couple_one (none, s, t, c) ((congrArg _ (funext fun seed => refuse seed _ s rfl)).trans (PMF.bind_const _ _)) rfl h
  obtain ⟨hB, rfl⟩ : b < 2 ^ 16 ∧ m = _ := by
    unfold opening₁ anyOf at eo
    split at eo
    · rename_i w
      have := w.choose_spec
      rwa [Option.some.inj eo] at this
    · cases eo
  dsimp only [Option.elim_some]
  rw [below_bind]
  by_cases caps : ∑ p ∈ insert (id, b, Named.rowOf (Γ := Y.G) a.1 a.2, a.2) s.asked.toFinset,
    p.2.1 * p.2.2.1.elim 0 (fun r => (Y.Δ.row r).K) ≤ Y.n.Qa ∧ s.asked.length < Y.Qr
  swap
  · simp only [if_neg caps]
    rw [below_away g c i 0 _ (by rwa [allows_request, h.asked]), PMF.pure_bind]
    exact couple_one (none, s, t, c) (PMF.bind_const _ _) rfl h
  simp only [if_pos caps]
  have ok : Y.model.allows c.log i 0 (.inr (.request id a.1 b a.2)) := by rwa [allows_request, h.asked]
  obtain ⟨-, mem, r, er, -, listed, -⟩ := _root_.id hi
  have er : Named.rowOf (Γ := Y.G) a.1 a.2 = some r := er
  obtain ⟨ft, fs⟩ := h.files i hi.1
  rcases ef : a.2.elim (some []) (s.files i) with _ | file
  · rw [below_refused g c h.corrupt i hi.1 0 ok (.inl (by simp only [Shelf.order, er, fs, ef]; rfl)), PMF.pure_bind]
    exact couple_one (none, _, t, _) (PMF.bind_const _ _) rfl (h.asks i a id b)
  dsimp only
  have fe : (a.2.bind (t.files i)).getD [] = file := by
    rw [ft]; rcases e : a.2 with _ | x <;> rw [e] at ef
    · cases ef; rfl
    · exact congrArg (·.getD []) ef
  rw [fe]
  obtain ⟨B, eB⟩ : ∃ B, B = a.order b file := ⟨_, rfl⟩
  have row : B.row = r := by rw [eB, Seat.order, er]; rfl
  have bl : B.blocks = b := eB ▸ rfl
  have fl : B.file = file := eB ▸ rfl
  have ord : (c.state i).2.order a.1 b a.2 = some B := by simp only [Shelf.order, eB, Seat.order, er, fs, ef]; rfl
  rw [← eB]
  have stay (seed) : runs K g dealt i a (.start (str id ++ two a.1.card ++ (across (G := Y.G) a.1 (two ·)).flatten ++ two b)) seed B
      { s.signers i a with coins := (none : Option _).map (delivered g dealt (K.X g B) i a.1 id B) }
      { s with ideal := s.ideal, asked := (id, b, Named.rowOf (Γ := Y.G) a.1 a.2, a.2) :: s.asked } =
      .pure (none, { s with asked := (id, b, Named.rowOf (Γ := Y.G) a.1 a.2, a.2) :: s.asked }) := by
    rw [Option.map_none, same]; exact refuse _ _ _ rfl
  by_cases z : b = 0
  · rw [below_refused g c h.corrupt i hi.1 0 ok (.inr z), PMF.pure_bind]
    refine couple_one (none, _, t, _) ((congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)) rfl (h.asks i a id b)
    rw [if_pos z, PMF.pure_bind]; exact stay seed
  have pos : 0 < b := Nat.pos_of_ne_zero z
  have KK : 2 ≤ B.K := (row_facts (keys.rows B.row)).1
  rw [below_step g c h.corrupt i hi.1 0 (y := (.pool1 id a.1 B, fun _ => none)) ok (by simp only [Shelf.inward, ord]; rfl)
    (by obtain ⟨_ | _, _, _, _⟩ := B; exact (z bl.symm).elim; exact nofun), PMF.bind_bind]
  refine couple_map _ fun seed _ => ?_
  simp only [if_neg z, innerStep, Sum.map_inr, Sum.elim_inr]
  by_cases new : (c.state i).1.1.1.1.2.1.pools id = none
  swap
  · rw [game_old _ _ _ _ _ _ _ _ _ new, take_again i id a.1 _ (h.took i hi.1 id (.inl new)), PMF.pure_bind, PMF.pure_bind, outward_refused,
      PMF.pure_map, PMF.pure_bind]
    exact couple_one (none, _, t, _) (stay seed) rfl (h.asks i a id b)
  generalize hu : supplied g i seed (widths (c.state i).1) (.inr (.pool1 id a.1 B)) = u
  choose f hf using fun b => fixed_still (argued g) _ (still_commit (blockAt g i u (c.state i).1 id a.1 B b) (id, i, b))
  rw [game_pool1 g i u _ _ id a.1 B hf _ ⟨mem, row ▸ listed⟩ new (Nat.mul_pos (bl ▸ pos) (by omega)), h.ideal, PMF.bind_map, PMF.bind_bind]
  refine couple_map _ fun r hr => ?_
  rcases take_support i id a.1 _ hr with rfl | ⟨p, v, hp, pB, fresh, rfl⟩
  · refine couple_one (none, _, t, _) (stay seed) ?_ (h.asks i a id b)
    dsimp only [Function.comp_apply]
    rw [outward_refused, PMF.pure_map, PMF.pure_bind, ← h.ideal]; rfl
  have small : B.size < 2 ^ 16 := by have := h.sizes id p hp; rwa [pB] at this
  have untaken (a : Took s.ideal i id) : False := by
    obtain ⟨p', e, a⟩ := a
    rw [Option.mem_def, hp] at e; cases e; exact fresh a
  obtain ⟨k1, k2, k3, k4⟩ := h.keys i
  obtain ⟨drawn, make⟩ := make_text i u (c.state i).1 id a.1 B (K.reads g B hg) (keys.rows _) (dealt i) k3
    (by rw [eB]; exact (keys.passes i a hi).1) seed hu.symm small (v · i) hf fun _ => 0
  generalize hP : poolAt (g := g) i u (c.state i).1 id a.1 B (v · i) f (programsFor (K.X g B) (dealt i) i a.1 B fun _ => 0).H = P at make
  have pc : (delivered g dealt (K.X g B) i a.1 id B (v · i)).shares = P.coins := by
    rw [← hP]
    exact List.map_congr_left fun n hn => by
      rw [← k4]; exact congrArg coin (if_pos (List.mem_range.1 hn)).symm
  have adm := admit_text i id B (K.X g B) keys.row keys.rows (dealt i) (fun _ => 0) hi hB pos
    (σ := { s.signers i a with coins := some (delivered g dealt (K.X g B) i a.1 id B (v · i)) }) (c := P.coins) eB
    (by rw [← hP]; exact (List.length_map _).trans List.length_range)
    (fun x => untaken (h.took i hi.1 id (.inr (.inr (.inr (.inl ⟨a, x⟩)))))) (by rw [← pc]; simp only [delivered])
  have pid : P.id = str id ∧ P.set = across (G := Y.G) a.1 (·.val) ∧ P.place = (across (G := Y.G) a.1 (·.val)).idxOf i.val := hP ▸ ⟨rfl, rfl, rfl⟩
  rw [pid.1, pid.2.1, pid.2.2, bl] at make
  let z' : Ideal Y.G := { s.ideal with coins := update s.ideal.coins id (some { p with taken := insert i p.taken, shares := some v }) }
  have fr {σ' t' y st fi} (bs : Beside id (c.state i) st) (n : Renoted i a id t t') (hf : ∀ j a', (j, a') ≠ (i, a) → fi j a' = s.file j a')
      (l : σ'.last = (s.signers i a).last ∨ σ'.last = some (str id)) (cn : σ'.coins = none) (here : Pooled K g i a (fi i a) t' st σ') :
      Sim K g pub dealt (placed { s with file := fi, ideal := z', asked := (id, b, Named.rowOf (Γ := Y.G) a.1 a.2, a.2) :: s.asked } i a σ') t'
        (stepped c i 0 (.inr (.request id a.1 b a.2)) y st z') := by
    obtain ⟨a1, a2, -, a4, a5⟩ := h.logged i 0 (.request id a.1 b a.2) y st z'
    refine h.frame hi (fun S' B' hi' e => (untaken (h.noted hi' e).2).elim) rfl rfl hf h.sound a1 a2 rfl (congrArg (_ :: ·) h.asked) (a4 (.inl nofun))
      (fun j r x w => (h.started j r x (a5 j r x w)).imp_left fun l => l.trans_le n.run) (fun j hj => stepped_other c hj ..)
      (by rwa [stepped_self]) n (fun id' q hq => ?_) (fun j id' ⟨q, hq, a⟩ => ?_) ⟨_, update_self .., Finset.mem_insert_self ..⟩ l cn
      (by rwa [stepped_self])
    · by_cases e : id' = id
      · subst e; cases (update_self ..).symm.trans hq; exact h.sizes _ p hp
      · exact h.sizes id' q ((update_of_ne e ..).symm.trans hq)
    · by_cases e : id' = id
      · subst e; cases hp.symm.trans hq; exact ⟨_, update_self .., Finset.mem_insert_of_mem a⟩
      · exact ⟨q, (update_of_ne e ..).trans hq, a⟩
  have away {β : Type} (F : Party Y.ρ → Seat Y → β) (x : β) (j a') (e : (j, a') ≠ (i, a)) : update F i (update (F i) a x) j a' = F j a' := by
    by_cases w : j = i
    · subst w; simp only [update_self]; exact update_of_ne (fun b => e (by rw [b])) ..
    · exact congrFun (update_of_ne w ..) _
  dsimp only [Function.comp_apply, Option.map_some]
  unfold runs
  dsimp only
  rw [if_neg nofun, PMF.pure_map, Request.call, Signer.step, Signer.start, adm]
  dsimp only
  rw [Run.keep, ExceptT.run_bind]
  erw [make]
  by_cases fits : ∀ n < B.size, (entryAt i u (c.state i).1 a.1 B n).1.Fits
  · simp only [if_pos fits]
    rw [outward_line, PMF.pure_map, PMF.pure_bind]
    generalize hs : (if a.2.isSome then { (c.state i).2 with centred := insert id (c.state i).2.centred } else (c.state i).2 : Shelf) = sh
    have sf : sh.files = (c.state i).2.files ∧ sh.views = (c.state i).2.views ∧
        ∀ id', id' ∈ sh.centred ↔ id' = id ∧ a.2.isSome ∨ id' ∈ (c.state i).2.centred := by
      rw [← hs]; split <;> simp [*]
    have L := live_start (t := { t with pool := update t.pool i (update (t.pool i) a (some (id, B))) }) i u (c.state i).1 id a.1 B (K.reads g B hg)
      (dealt i) (fun _ => 0) (v · i) (K.X g (a.order 0 B.file)).H sh hf fits drawn (fun a => untaken (h.took i hi.1 id (.inr (.inl a))))
      fun b a => untaken (h.took i hi.1 id (.inr (.inr (.inl ⟨b, a⟩))))
    rw [hP] at L
    generalize hM : madeOf g id i B.shape (leafAt g i u (c.state i).1 id a.1 B (v · i)) (blockAt g i u (c.state i).1 id a.1 B) f u.salts = M at L ⊢
    refine couple_one (some (root P.tree ++ P.tossCommit ++ P.checkCommit), _, _, _) rfl ?_
      (fr (σ' := ⟨none, some P, some (str id)⟩) (t' := { t with pool := update t.pool i (update (t.pool i) a (some (id, B))) })
        (y := .inner (.line (round₂ g i u (c.state i).1 id a.1 B (v · i) M).own, none)) (st := (joined g i u (c.state i).1 id a.1 B (v · i) M, sh))
        (fi := update s.file i (update (s.file i) a B.file)) ⟨⟨rfl, rfl, rfl⟩, sf.1, fun id' e => ?_⟩
        ⟨away _ _, rfl, fun _ _ _ => .rfl, fun _ _ _ _ => .rfl, le_rfl⟩ (away _ _) (.inr rfl) rfl ?_)
    · rw [← L.own.1, ← L.own.2.1, ← L.own.2.2.1]; rfl
    · exact ⟨update_of_ne e .., update_of_ne e .., update_of_ne e .., update_of_ne e .., fun n => ⟨rfl, if_neg e, rfl⟩,
        (sf.2.2 id').trans (by simp [e]), fun n => congrFun sf.2.1 _⟩
    · unfold Pooled
      simp only [update_self]
      refine ⟨_, _, _, update_self .., update_self .., update_self .., update_self .., rfl, rfl, rfl, hM ▸ rfl, rfl, bl ▸ pos, small,
        by rw [bl, fl]; exact eB, (sf.2.2 id).trans ⟨fun w => w.elim (·.2) fun w => ?_, fun w => .inl ⟨rfl, w⟩⟩, fun _ k => ?_, L⟩
      · exact (untaken (h.took i hi.1 id (.inr (.inr (.inr (.inr (.inl w))))))).elim
      · rw [sf.2.1]
        exact by_contra fun w => untaken (h.took i hi.1 id (.inr (.inr (.inr (.inr (.inr ⟨k, w⟩))))))
  · simp only [if_neg fits]
    rw [outward_refused, PMF.pure_map, PMF.pure_bind]
    have bs : Beside id (c.state i) (unfitAt g i (c.state i).1 id a.1 B (v · i), (c.state i).2) :=
      .inner ⟨rfl, rfl, rfl⟩ fun id' e => ⟨rfl, update_of_ne e .., update_of_ne e .., rfl, fun n => ⟨rfl, rfl, rfl⟩⟩
    refine couple_one (none, _, t, _) ?_ rfl (fr (σ' := s.signers i a) (y := .inner (.inner .refused, none)) (fi := s.file) bs (.refl ..)
      (fun _ _ _ => rfl) (.inl rfl) none' ?_)
    · exact congrArg (fun σ => PMF.pure ((none : Option Bytes),
        placed { s with ideal := z', asked := (id, b, Named.rowOf (Γ := Y.G) a.1 a.2, a.2) :: s.asked } i a σ)) same
    · exact (h.signers i a hi).2.beside (.refl i (∅, none) id t) (fun e => by cases e; cases mem) bs fun B' e => (untaken (h.noted hi e).2).elim

end Refine.Glaze.Play
