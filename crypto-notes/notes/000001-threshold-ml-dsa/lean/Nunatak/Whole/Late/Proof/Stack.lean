import Nunatak.Whole.Late.Proof.Early
/-! # The simulated run before round 2 -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)
open Nunatak.Engine.Keygen.Bind (wireOn host_eq)

theorem lower_eq (x : Bytes.ByteCall G κ L) (u) :
    lower c D nm Mac prf expandA pk x u = lowerOn c D nm Mac prf expandA pk draws x u := by
  rcases x with x | ρ | _ | _ | _ | _
  case inr.start =>
    simp only [lowerOn]
    split
    · subst_vars; rfl
    · rfl
  all_goals rfl
theorem front_eq (x t) : front c D nm Mac prf expandA dg k x t = (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k) x (trim c k x t)).via
    fun y => call (R := Bytes.RunReply G κ L L') (.inl y) := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> rfl
theorem planting_eq (x u) : planting c D nm Mac prf expandA dg pk k x u = plantOn c D nm Mac prf expandA dg pk k draws x u := by
  rw [planting, plantOn, front_eq, serve_via, serve_serve_pair, Functor.map_map, ← funext₂ (lower_eq c D nm Mac prf expandA pk)]
  simp only [serve_call]
  rfl
theorem waiting_eq (j spare x t) : waiting c D nm Mac prf expandA dg pk j spare x t =
    waitingOn c D nm Mac prf expandA dg pk j spare (fun _ => draws) x t := by
  rcases t with s | ⟨k, u⟩
  · simp only [waiting, waitingOn]
    cases partner c j s x
    · dsimp only
      rw [host_eq, Keygen.Bind.via_oracle _ fun _ => rfl]
    · dsimp only
      rw [planting_eq]
  · simp only [waiting, waitingOn, planting_eq]
theorem lower_grows (x : Bytes.ByteCall G κ L) (u : Simulated G κ L L') :
    Leaves (fun y => y.2.1.1.length = u.1.1.length + (Bytes.isStart (L := L) (.inl x)).toNat) (lower c D nm Mac prf expandA pk x u) :=
  leaves_map _ (leaves_served (P := fun r : _ × List (Keygen.Run G κ (Both L L')) × List (Keygen.Wire.Note G κ) =>
    r.2.1.length = u.1.1.length + (Bytes.isStart (L := L) (.inl x)).toNat)
    (leaves_map _ (leaves_served (Bytes.others_length c D nm Mac prf expandA 0 (.inl x) u.1.1) _ _)) _ _)
theorem lowerOn_started (new) (x : Bytes.ByteCall G κ L) {u : Simulated G κ L L'} (h : u.1.1 ≠ []) :
    lowerOn c D nm Mac prf expandA pk new x u = lower c D nm Mac prf expandA pk x u := by
  rcases x with x | ρ | _ | _ | _ | _
  case inr.start => exact if_neg fun e => h (by rw [e])
  all_goals rfl
theorem serve_started (new) (p : Bytes.ByteProg G κ L α) {u : Simulated G κ L L'} (h : u.1.1 ≠ []) :
    p.serve (lowerOn c D nm Mac prf expandA pk new) u = p.serve (lower c D nm Mac prf expandA pk) u ∧
      Leaves (fun y => y.2.1.1 ≠ []) (p.serve (lower c D nm Mac prf expandA pk) u) := by
  have keep (x) (u : Simulated G κ L L') (h : u.1.1 ≠ []) : Leaves (fun y => y.2.1.1 ≠ []) (lower c D nm Mac prf expandA pk x u) :=
    leaves_mono (lower_grows c D nm Mac prf expandA pk x u) fun y hy e => h (List.length_eq_zero_iff.1 (by rw [e] at hy; simp at hy; omega))
  exact ⟨(Bound.serve_congr_inv (fun x u h => (lowerOn_started c D nm Mac prf expandA pk new x h).symm) keep p h).symm,
    leaves_serve keep p h⟩
/-- Once the simulated run has started, the draws of its start are not read. -/
theorem plantOn_started (new new' x) {u : Kept G κ L L' × Simulated G κ L L'} (h : u.2.1.1 ≠ []) :
    plantOn c D nm Mac prf expandA dg pk k new x u = plantOn c D nm Mac prf expandA dg pk k new' x u ∧
      Leaves (fun y => y.2.2.1.1 ≠ []) (plantOn c D nm Mac prf expandA dg pk k new x u) := by
  simp only [plantOn, (serve_started c D nm Mac prf expandA pk _ _ h).1]
  exact ⟨trivial, leaves_map _ (serve_started c D nm Mac prf expandA pk new _ h).2⟩
theorem trim_start (ρ) (t : Kept G κ L L') : trim c k (.inr (.start ρ)) t = t := rfl
theorem trim_link (j i) (t : Kept G κ L L') : trim c k (.inr (.link j i)) t = t := rfl
theorem trim_length (x) (t : Kept G κ L L') : (trim c k x t).1.length = t.1.length := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | rfl | exact List.length_mapIdx
/-- The start of the first run of the pair: the start below, and the rest. -/
theorem low_eq (ρ : Roles) {t : Kept G κ L L'} (l : t.1.length = low c (pairAt c k)) :
    Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k) (.inr (.start ρ)) t = Keygen.outerCall (Keygen.Wire.Ask.start ρ) >>= fun _ =>
      Keygen.outerCall (Keygen.Wire.Ask.deliver 0 (c + 1) none false fun _ => none) >>= fun o₁ =>
        Keygen.outerCall (Keygen.Wire.Ask.deliver 0 (c + 2) none false fun _ => none) >>= fun o₂ =>
          (fun y => (y.1, y.2, fun i => if i = c + 1 then o₁ else o₂)) <$>
            (Keygen.Bind.hostOn c D nm Mac prf expandA dg (fun _ => draws) (.inr (.start ρ)) t.1).via Keygen.oracle := by
  obtain ⟨s, z⟩ := t
  simp only [Keygen.Bind.others, if_pos (show s.length = min _ _ from l), host_eq, Functor.map_map]
/-- The draws of the simulated run may be made first. -/
theorem plant_early (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) (p : Keygen.Bind.Adversary G κ (Raw L) α) (u) :
    (p.serve (plantOn c D nm Mac prf expandA dg pk k draws) u).Same
      (sample (unif (Draws κ)) >>= fun w => p.serve (plantOn c D nm Mac prf expandA dg pk k (pure w)) u) := by
  refine Keygen.Bind.early_run _ (fun u => u.2.1.1 = []) (fun x u h => ?_) (fun x u _ => ?_) p u
  · exact ⟨fun w => (plantOn_started c D nm Mac prf expandA dg pk k (pure w) draws x (u := u) h).1,
      (plantOn_started c D nm Mac prf expandA dg pk k draws draws x (u := u) h).2⟩
  obtain ⟨⟨s, z⟩, ζ⟩ := u
  by_cases a : Keygen.Bind.isStart x ∧ s.length = low c (pairAt c k)
  swap
  · refine .inl fun w => ?_
    rw [plantOn, plantOn]
    refine congrArg _ ?_
    have := Keygen.Bind.others_calls c D nm Mac prf expandA dg (pairAt c k) (o := fun y => y matches .inr (.start _)) (l := 0) (a := 1)
      (b := 0) one (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) x
      (trim c k x (s, z)).1 (trim c k x (s, z)).2
    rw [if_neg (by rw [trim_length]; exact a)] at this
    have e := serve_abs_clear id (Inv := fun _ => True) (h := lowerOn c D nm Mac prf expandA pk (pure w))
      (h' := lowerOn c D nm Mac prf expandA pk draws) (fun y ζ hy _ => ?_) (fun _ _ _ _ => leaves_all (fun _ => trivial) _)
      (this.mono (by simp)) (s := ζ) trivial
    · simpa only [id_eq, Prod.mk.eta, id_map'] using e
    · rcases y with y | _ | _ | _ | _ | _ <;> first | exact id_map' _ | cases hy
  obtain ⟨e, l⟩ := a
  obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases e
  have form := low_eq c D nm Mac prf expandA dg k ρ (t := (s, z)) l
  by_cases i : ζ = (([], []), [], fun _ => .init)
  · have go (new : OProg G κ (Draws κ)) : plantOn c D nm Mac prf expandA dg pk k new (.inr (.start ρ)) ((s, z), ζ) = new >>= fun w =>
        (fun r => (r.1.1, r.1.2, r.2)) <$> (Keygen.outerCall (Keygen.Wire.Ask.deliver 0 (c + 1) none false fun _ => none) >>= fun o₁ =>
          Keygen.outerCall (Keygen.Wire.Ask.deliver 0 (c + 2) none false fun _ => none) >>= fun o₂ =>
            (fun y => (y.1, y.2, fun i => if i = c + 1 then o₁ else o₂)) <$>
              (Keygen.Bind.hostOn c D nm Mac prf expandA dg (fun _ => draws) (.inr (.start ρ)) s).via Keygen.oracle).serve
          (lower c D nm Mac prf expandA pk) (simulated c (Keygen.Bind.started ρ w)) := by
      rw [plantOn, trim_start, form, serve_seq, Keygen.outerCall, serve_call, lowerOn, if_pos i, bind_map_left, map_bind]
      exact congrArg _ (funext fun w => congrArg _ (serve_started c D nm Mac prf expandA pk new _ (List.cons_ne_nil _ _)).1)
    refine .inr ⟨?_, fun w => ?_⟩
    · simp only [go, pure_bind]
      exact Keygen.Bind.draws_same _
    · rw [go, pure_bind]
      exact leaves_map _ (serve_started c D nm Mac prf expandA pk draws _ (List.cons_ne_nil _ _)).2
  · refine .inl fun w => ?_
    rw [plantOn, plantOn, trim_start, form, serve_seq, serve_seq, Keygen.outerCall, serve_call, serve_call, lowerOn, lowerOn, if_neg i,
      if_neg i]
    refine congrArg _ (bind_congr_leaves (lower_grows c D nm Mac prf expandA pk (.inr (.start ρ)) ζ) fun y hy => ?_)
    have ne : y.2.1.1 ≠ [] := fun e => by rw [e] at hy; simp at hy
    rw [(serve_started c D nm Mac prf expandA pk _ _ ne).1, (serve_started c D nm Mac prf expandA pk _ _ ne).1]
variable (w : Draws κ)
theorem oracle_lower (new) (p : OProg G κ α) (u) : (p.via Keygen.oracle : Bytes.ByteProg G κ L α).serve
    (lowerOn c D nm Mac prf expandA pk new) u = (·, u) <$> p := by
  rw [serve_via]
  exact (serve_still call p u).trans (by rw [via_self])
theorem plain_started (ρ : Roles) : Plain c w (Keygen.Bind.started ρ w : Keygen.Run G κ (Both L L')) :=
  ⟨fun _ => rfl, fun _ => Nat.zero_le _, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ _ _ => by simp only [Keygen.Bind.started, ite_self]⟩
/-- A quiet delivery below. -/
theorem lower_pass {W : Keygen.Run G κ (Both L L')} (hp : Plain c w W) {i : Party} (hi : i ≠ c) (live : ¬ (W.party i).stopped)
    (bad honest xs) (h : (W.party i).stage = 0 ∧ bad = none ∨ (W.party i).stage = 1 ∨ (W.party i).stage = 2 ∧ bad = none ∧ honest = false) :
    ∃ o W', Keygen.Bind.pass c D nm Mac prf expandA i bad honest xs [W] = pure (o, [W']) ∧ Plain c w W' ∧
      (∀ j ≠ i, W'.party j = W.party j) ∧ ∀ {β : Type} (f : _ → OProg G κ β),
        (lower c D nm Mac prf expandA pk (.inr (.deliver 0 i bad honest xs)) (simulated c W) >>= f).Same (f (o, simulated c W')) ∧
        ∀ P, Leaves P (f (o, simulated c W')) →
          Leaves P (lower c D nm Mac prf expandA pk (.inr (.deliver 0 i bad honest xs)) (simulated c W) >>= f) := by
  obtain ⟨o, a, p, β, l, e⟩ := lower_deliver c D nm Mac prf expandA pk w hp hi live bad honest xs h
  have st := hp.early i
  refine ⟨o.map (plain c i ·.1), _, ?_, p, fun j hj => Keygen.Bind.after_party_ne _ hj _ _, fun f => ?_⟩
  · simp only [Keygen.Bind.pass, wireOn, List.getElem?_cons_zero]
    rw [if_neg (by rintro (x | x | x); exacts [hi x, live x, by omega]), if_pos st, pure_bind, a]
    rfl
  · rcases e with e | e <;> rw [e]
    · rw [bind_assoc]
      exact ⟨Prog.Same.sample_const _ _, fun _ h _ => h⟩
    · exact ⟨.refl _, fun _ h => h⟩
theorem start_low (ρ : Roles) {t : Kept G κ L L'} (l : t.1.length = low c (pairAt c k)) :
    let z (i : Party) := if i = c + 1 then some (plain c (c + 1) (ahead w ρ (c + 1)).1) else some (plain c (c + 2) (ahead w ρ (c + 2)).1)
    let p := (fun y => (y.1, (y.2, z), simulated c (Keygen.Bind.greeted c w ρ))) <$>
      Keygen.Bind.hostOn c D nm Mac prf expandA dg (fun _ => draws) (.inr (.start ρ)) t.1
    Plain c w (Keygen.Bind.greeted c w ρ : Keygen.Run G κ (Both L L')) ∧
      (plantOn c D nm Mac prf expandA dg pk k (pure w) (.inr (.start ρ)) (t, image' c [])).Same p ∧
      ∀ P, Leaves P p → Leaves P (plantOn c D nm Mac prf expandA dg pk k (pure w) (.inr (.start ρ)) (t, image' c [])) := by
  intro z p
  obtain ⟨n₁, n₂, n₃⟩ := (by decide : ∀ c : Party, c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1) c
  have go (i : Party) (hi : i ≠ c) (W : Keygen.Run G κ (Both L L')) (p : W.party i = .init i ρ (w.1 i))
      (q : W.coins i = w.2.1 i) : Keygen.Bind.pass c D nm Mac prf expandA i none false (fun _ => none) [W] =
      pure (some (plain c i (ahead w ρ i).1), [W.after i 0 (some (ahead w ρ i))]) := by
    have z : (W.party i).stage = 0 := by rw [p]; rfl
    simp only [Keygen.Bind.pass, wireOn, List.getElem?_cons_zero]
    rw [if_neg (by rw [p]; simp [hi, Keygen.PState.done, Keygen.PState.init]), if_pos (by omega), pure_bind,
      Keygen.Bind.act_zero c D nm Mac prf expandA _ z, z, p, q]
    rfl
  obtain ⟨o₁, W₁, a₁, p₁, k₁, f₁⟩ := lower_pass c D nm Mac prf expandA pk w (plain_started c w ρ) n₁ nofun none false (fun _ => none)
    (.inl ⟨rfl, rfl⟩)
  rw [go _ n₁ _ rfl rfl] at a₁
  obtain ⟨rfl, ⟨⟩⟩ := Prod.mk.inj (Prog.ret.inj a₁)
  obtain ⟨o₂, W₂, a₂, p₂, -, f₂⟩ := lower_pass c D nm Mac prf expandA pk w p₁ n₂ (by rw [k₁ _ n₃]; nofun) none false (fun _ => none)
    (.inl ⟨by rw [k₁ _ n₃]; rfl, rfl⟩)
  rw [go _ n₂ _ (k₁ _ n₃) rfl] at a₂
  obtain ⟨rfl, ⟨⟩⟩ := Prod.mk.inj (Prog.ret.inj a₂)
  have e : plantOn c D nm Mac prf expandA dg pk k (pure w) (.inr (.start ρ)) (t, image' c []) =
      lower c D nm Mac prf expandA pk (.inr (.deliver 0 (c + 1) none false fun _ => none)) (simulated c (Keygen.Bind.started ρ w)) >>=
        fun y₁ => lower c D nm Mac prf expandA pk (.inr (.deliver 0 (c + 2) none false fun _ => none)) y₁.2 >>= fun y₂ =>
          (fun y => (y.1, (y.2, fun i => if i = c + 1 then y₁.1 else y₂.1), y₂.2)) <$>
            Keygen.Bind.hostOn c D nm Mac prf expandA dg (fun _ => draws) (.inr (.start ρ)) t.1 := by
    rw [plantOn, trim_start, low_eq c D nm Mac prf expandA dg k ρ l]
    simp only [Keygen.outerCall, serve_seq, serve_call, lowerOn, image', if_true, map_pure, pure_bind, serve_map, oracle_lower, map_bind,
      Functor.map_map]
  rw [e]
  exact ⟨p₂, (f₁ _).1.trans (f₂ _).1, fun P h => (f₁ _).2 P ((f₂ _).2 P h)⟩
/-- The start of the first run of the pair. -/
theorem plant_low (ρ : Roles) {t : Kept G κ L L'} (l : t.1.length = low c (pairAt c k)) :
    Leaves (fun y => ∀ i ≠ c, ∀ ρ', y.2.1.2 i = some (plain c i (ahead w ρ' i).1))
      (plantOn c D nm Mac prf expandA dg pk k (pure w) (.inr (.start ρ)) (t, image' c [])) := by
  refine (start_low c D nm Mac prf expandA dg pk k w ρ l).2.2 _ (leaves_map _ (leaves_all (fun _ i hi ρ' => ?_) _))
  rcases Keygen.Bind.honest_cases c i hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact if_pos rfl
  · exact if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)
/-- On a quiet ask the simulated run answers as the byte game does. -/
theorem plant_side (x) (hx : Bound.isRead x = false) (t : Kept G κ L L') (l : Wired G κ (Raw L) L') (h₀ : t.1.length ≤ low c (pairAt c k) → l = [])
    (h₁ : low c (pairAt c k) < t.1.length → ∃ W, l = [W] ∧ ∀ i ≠ c, ∀ r, t.1[pairAt c k i]? = some r → (r.run.party i).stage ≠ 0 →
      (W.party i).stage = (r.run.party i).stage ∧ (W.party i).stopped = (r.run.party i).stopped)
    (hp : ∀ W ∈ l, Plain c w W) (q : Quiet c k (trim c k x t).1 x) :
    (plantOn c D nm Mac prf expandA dg pk k (pure w) x (t, image' c l)).Same ((fun y => (y.1, y.2.1, image' c y.2.2)) <$>
        sideOn c D nm Mac prf expandA dg (pairAt c k) (pure w) x (trim c k x t, l)) ∧
      Leaves (fun y => ∀ W ∈ y.2.2, Plain c w W) (sideOn c D nm Mac prf expandA dg (pairAt c k) (pure w) x (trim c k x t, l)) := by
  have own (x) (t : Kept G κ L L') : ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun y => (y.1, y.2, t.2)) <$>
      Keygen.Bind.host (X := Keygen.Wire.Ask G κ (Raw L)) (RX := Keygen.Wire.Ask.Reply) c D nm Mac prf expandA dg x t.1).serve
        (lowerOn c D nm Mac prf expandA pk (pure w)) (image' c l)).Same
      ((fun y => (y.1, y.2.1, image' c y.2.2)) <$> Keygen.Bind.alone c D nm Mac prf expandA dg x (t, l)) ∧
      Leaves (fun y => ∀ W ∈ y.2.2, Plain c w W) (Keygen.Bind.alone c D nm Mac prf expandA dg x (t, l)) :=
    ⟨.of_eq (by rw [host_eq, serve_map, oracle_lower, Keygen.Bind.alone]; simp only [Functor.map_map]), leaves_map _ (leaves_all (fun _ => hp) _)⟩
  obtain ⟨s, z⟩ := t
  rcases x with x | ρ | ⟨j, i, bad, peer, d, src, xs⟩ | ⟨j, i⟩ | ⟨j, i, p, x⟩ | ⟨j, i⟩ | ⟨j, i⟩
  · exact own _ (s, z)
  · by_cases a : s.length = low c (pairAt c k)
    · obtain rfl := h₀ a.le
      obtain ⟨p, e, -⟩ := start_low c D nm Mac prf expandA dg pk k w ρ (t := (s, z)) a
      rw [trim_start, Keygen.Bind.start_low D nm Mac prf expandA dg ρ (u := ((s, z), [])) a rfl, Keygen.Bind.alone]
      exact ⟨e.trans (.of_eq (by rw [Functor.map_map]; rfl)), leaves_map _ (leaves_all (fun _ W h => List.mem_singleton.1 h ▸ p) _)⟩
    · simp only [plantOn, trim_start]
      simp only [Keygen.Bind.others, sideOn]
      rw [if_neg (show ¬ s.length = min _ _ from a), if_neg a]
      exact own _ (s, z)
  · have len : (trim c k (.inr (.deliver j i bad peer d src xs)) (s, z)).1.length = s.length := trim_length ..
    have get : ∀ r', (trim c k (.inr (.deliver j i bad peer d src xs)) (s, z)).1[j]? = some r' →
        ∃ r, s[j]? = some r ∧ r' = forget c (pairAt c k) j r := fun r' e => by
      rw [trim, List.getElem?_mapIdx] at e
      obtain ⟨r, a, b⟩ := Option.map_eq_some_iff.1 e
      exact ⟨r, a, b.symm⟩
    rw [plantOn]
    generalize trim c k (.inr (.deliver j i bad peer d src xs)) (s, z) = t' at q len get ⊢
    obtain ⟨s', z'⟩ := t'
    simp only [Keygen.Bind.others, sideOn]
    rcases e : s'[j]? with _ | r'
    · exact ⟨.refl _, hp⟩
    dsimp only
    by_cases n : j ≠ pairAt c k i ∨ i = c ∨ (r'.run.party i).done
    · rw [if_pos n, if_pos n]; exact own _ (s', z')
    rw [if_neg n, if_neg n]
    simp only [not_or, not_not] at n
    obtain ⟨rfl, hi, live⟩ := n
    by_cases zero : (r'.run.party i).stage = 0
    · simp only [if_pos zero, pure_bind, serve_map, oracle_lower, Functor.map_map]
      exact ⟨.refl _, leaves_map _ (leaves_all (fun _ => hp) _)⟩
    obtain ⟨r, er, rfl⟩ := get _ e
    have st : ((forget c (pairAt c k) (pairAt c k i) r).run.party i).stage = (r.run.party i).stage ∧
        ((forget c (pairAt c k) (pairAt c k i) r).run.party i).stopped = (r.run.party i).stopped := by
      simp only [forget, ne_eq, not_true, and_false, if_false, if_neg hi, and_self]
    obtain ⟨W, rfl, tie⟩ := h₁ ((Keygen.Bind.low_le hi).trans_lt (List.getElem?_eq_some_iff.1 er).1)
    obtain ⟨t₁, t₂⟩ := tie i hi r er (st.1 ▸ zero)
    generalize forget c (pairAt c k) (pairAt c k i) r = r' at *
    have qq := q i bad peer d src xs r' rfl e hi live
    obtain ⟨o, W', a, p, -, f⟩ := lower_pass c D nm Mac prf expandA pk w (hp W List.mem_cons_self) hi
      (fun x => live (.inl (by rw [st.2, ← t₂]; exact x)))
      (if (r'.run.party i).stage = 2 ∧ ¬ Keygen.Bind.Checks c s' r' i d src then none else bad)
      (¬ ((r'.run.party i).stage = 2 ∧ ¬ Keygen.Bind.Checks c s' r' i d src) ∧ ((r'.run.party i).stage = 1 → peer.isSome)) xs (by
        rw [t₁, ← st.1]
        rcases qq with x | x
        · exact .inr (.inl (by omega))
        · exact .inr (.inr ⟨x.1, if_pos x, by simp [x.1, x.2]⟩))
    simp only [if_neg zero, a, pure_bind, Keygen.outerCall, serve_seq, serve_call, map_bind, serve_map, oracle_lower, Functor.map_map]
    exact ⟨(f _).1, leaves_map _ (leaves_all (fun _ V h => List.mem_singleton.1 h ▸ p) _)⟩
  · cases hx
  · cases hx
  · simp only [plantOn, trim_link]
    simp only [Keygen.Bind.others, sideOn]
    by_cases a : j = pairAt c k i ∧ j < s.length
    · rw [if_pos a, if_pos a]
      refine ⟨.of_eq ?_, hp⟩
      have lo : low c (pairAt c k) < s.length := by
        by_cases hi : i = c
        · refine (min_le_right _ _).trans_lt ?_
          have := a.1 ▸ a.2
          simpa only [hi, pairAt, Keygen.Bind.pair, if_neg ((by decide : ∀ c : Party, c ≠ c + 1) c),
            if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)] using this
        · exact (Keygen.Bind.low_le hi).trans_lt (a.1 ▸ a.2)
      obtain ⟨W, rfl, -⟩ := h₁ lo
      rfl
    · rw [if_neg a, if_neg a]
      exact own _ (s, z)
  · exact own _ (s, z)
end Nunatak.Whole.Late
