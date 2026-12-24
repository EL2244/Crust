import Nunatak.Whole.Late.Proof.Planted
import Nunatak.Whole.Late.Proof.Waiting
/-! # The two reductions in step -/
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
open Nunatak.Engine.Keygen.Bind (Checks Twins Tied greeting note_at at_note honest_cases third_facts low_le)
namespace Steps
variable {c k} {w : Draws κ} {s : Instances G κ L L'}
theorem pair_first : pairAt c k (c + 1) = k.unpair.1 := if_pos rfl
theorem pair_second : pairAt c k (c + 2) = k.unpair.2 := if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)
theorem checks_some {r : Keygen.Bind.Run G κ (Both L L')} {i d src} (h : Checks c s r i d src) :
    ∃ a r', src = some a ∧ s[a]? = some r' ∧ r'.note.digest (third i c) = some d := by
  have := h.2
  rcases src with _ | a
  · cases this
  obtain ⟨r', e, x⟩ := Option.bind_eq_some_iff.1 this
  exact ⟨a, r', rfl, e, x⟩
/-- A quiet ask lets no instance of the pair pass its check. -/
theorem quiet_keeps (new x) (q : Quiet c k s x) (h : ∀ i ≠ c, ∀ r, s[pairAt c k i]? = some r → r.note.passed i = none) :
    Leaves (fun y => ∀ i ≠ c, ∀ r, y.2[pairAt c k i]? = some r → r.note.passed i = none)
      (Keygen.Bind.hostOn c D nm Mac prf expandA dg new x s) := by
  rcases x with x | ρ | ⟨m, i, bad, peer, d, src, xs⟩ | ⟨m, i⟩ | ⟨m, i, p, x⟩ | ⟨m, i⟩ | ⟨m, i⟩
  · exact fun _ => h
  · refine leaves_map _ (leaves_all (fun _ j hj r e => ?_) _)
    rcases Keygen.Bind.getElem?_snoc e with a | ⟨-, rfl⟩
    exacts [h j hj r a, rfl]
  · simp only [Keygen.Bind.hostOn]
    rcases e : s[m]? with _ | r
    · exact h
    dsimp only
    split
    · exact h
    next n =>
    refine any _ fun y => ?_
    rw [Keygen.Bind.mark_eq, Functor.map_map]
    refine leaves_map _ (leaves_all (fun g j hj v ev => ?_) _)
    rcases Keygen.Bind.getElem?_set_cases ev with ⟨a, rfl⟩ | ⟨-, a⟩
    swap
    · exact h j hj v a
    subst a
    have old := h j hj r e
    dsimp only
    by_cases x : j = i
    swap
    · exact (Keygen.Bind.noteAfter_ne c bad peer src y.1 x _ _ r.note g).2.2.2.2.trans old
    subst x
    unfold Keygen.Bind.noteAfter
    split_ifs with a b f
    exacts [old, old, absurd (q _ _ _ _ _ _ r rfl e hj fun z => n (.inr z)) (by simp [f.1, f.2]), old]
  iterate 3 exact h
  simp only [Keygen.Bind.hostOn]
  rcases e : s[m]? with _ | r
  · exact h
  dsimp only
  split
  · exact h
  · intro j hj v ev
    rcases Keygen.Bind.getElem?_set_cases ev with ⟨a, rfl⟩ | ⟨-, a⟩
    exacts [h j hj r (a ▸ e), h j hj v a]
/-- An instance of the pair that holds a digest has sent the planted broadcast. -/
theorem digest_facts (l : Left c (pairAt c k) w s) (v : Keygen.Bind.Inv c s) {i r g} (hi : i ≠ c) (e : s[pairAt c k i]? = some r)
    (h : r.note.digest i = some g) : r.note.own i = some (greeting w i) ∧ (r.run.party i).stage ≠ 0 := by
  have m := ((v r (List.mem_of_getElem? e)).2 i).1.mine (by rw [h]; rfl)
  refine ⟨by rw [m, l.owns i hi _ _ (at_note e) m], fun z => ?_⟩
  have st := (l.seeded i hi r e).2 z
  have := ((l.tidy r (List.mem_of_getElem? e) i (by rw [st]; exact Bool.false_ne_true)).2.1 (by omega)).2
  rw [h] at this
  cases this
/-- When both instances of the pair hold a digest, the state of the reduction for the pair is made from the real instances. -/
theorem resume_eq (v : Draws κ) (hv : w.1 c = v.1 c ∧ w.2.1 c = v.2.1 c ∧ w.2.2 = v.2.2) {u : Kept G κ L L' × Simulated G κ L L'} {l}
    (hu : Planted c k w u) (hl : Left c (pairAt c k) w s) (hi : Keygen.Bind.Inv c s) (n : Near c (pairAt c k) w s (u.1, l))
    (e : u.2 = image' c l) (hp : ∀ W ∈ l, Plain c w W)
    (both : ∀ i ≠ c, ∃ r g, s[pairAt c k i]? = some r ∧ r.note.digest i = some g) :
    update u.1.2 c none = update (resume c (pairAt c k) (Keygen.Bind.started 1 v) s).1.2 c none ∧
      u.2 = (resume c (pairAt c k) (Keygen.Bind.started 1 v) s).2 ∧ u.2.1.1 ≠ [] := by
  obtain ⟨h₁, h₂⟩ := (by decide : ∀ c : Party, c + 1 ≠ c ∧ c + 2 ≠ c) c
  obtain ⟨r₁, g₁, e₁, d₁⟩ := both _ h₁
  have lo : low c (pairAt c k) < s.length := (low_le h₁).trans_lt (List.getElem?_eq_some_iff.1 e₁).1
  obtain ⟨W, eW, t⟩ := n.2 lo
  dsimp only at eW
  subst eW
  have p := hp W List.mem_cons_self
  refine ⟨funext fun i => ?_, e.trans (congrArg (simulated c) ?_), by rw [e]; exact List.cons_ne_nil _ _⟩
  · by_cases x : i = c
    · rw [x, update_self, update_self]
    obtain ⟨r, g, er, d⟩ := both i x
    rw [update_of_ne x, update_of_ne x, hu.kept (n.1.1 ▸ lo) i x 1]
    simp only [resume, er, Option.bind_some, (digest_facts hl hi x er d).1, Option.map_some, plain, ahead, Keygen.Bind.zeroth,
      Keygen.PState.init, greeting]
    erw [if_neg (Ne.symm x), if_neg (third_facts i c x).2.1]
    rfl
  obtain ⟨roles, coins, party, key, sent, tables⟩ := W
  have ro : r₁.note.roles = roles := ((t _ h₁).2.2.2.1 r₁ e₁).1
  simp only [resume, e₁, Option.map_some, Option.getD_some, Keygen.Run.mk.injEq]
  refine ⟨ro.symm, funext fun i => ?_, funext fun i => ?_, p.key.trans hv.2.2, funext fun m => funext fun i => funext fun j => ?_,
    p.tables⟩
  · split
    · next x => subst x; exact p.coins.trans hv.2.1
    · next x =>
      obtain ⟨r, g, er, d⟩ := both i x
      rw [er]
      exact (t i x).1.trans (hl.seeded i x r er).1.symm
  · split
    · next x => subst x; exact p.idle.trans (by rw [ro, hv.1]; rfl)
    · next x =>
      obtain ⟨r, g, er, d⟩ := both i x
      rw [er]
      exact ((t i x).2.2.2.1 r er).2 (digest_facts hl hi x er d).2
  · refine (p.sent m i j).trans ?_
    split
    · rfl
    next y =>
    have x : i ≠ c := fun a => y (.inl a)
    obtain ⟨r, g, er, d⟩ := both i x
    rw [er]
    by_cases m₀ : m = 0
    · subst m₀
      rw [if_pos (Nat.zero_le _), if_pos rfl, Option.bind_some, (digest_facts hl hi x er d).1]
      exact (t i x).2.1
    rw [if_neg m₀]
    by_cases m₁ : m = 1
    · subst m₁
      rw [if_pos le_rfl, if_pos rfl, if_neg x]
      exact (t i x).2.2.1.trans (by rw [er]; rfl)
    · rw [if_neg m₁, if_neg (by omega)]
theorem led_map {Q β γ : Type} {R : Q → Type} {P : β → Prop} {Rel : β → γ → Prop} {Dead : β → Prop} {q : Prog Q R β} (hq : Leaves P q)
    {f : β → γ} (h : ∀ y, P y → Rel y (f y)) : Led Rel Dead q (f <$> q) := by
  have := Keygen.Bind.Lock.maps (Rel := Rel) hq (f := id) (g := f) h
  rw [id_map] at this
  exact .of_lock this
end Steps
open Steps
variable (w : Draws κ)
theorem planted_next (x) {u : Kept G κ L L' × Simulated G κ L L'} (h : Planted c k w u) :
    Leaves (fun y => Planted c k w y.2 ∧ (Lost c k w u → Lost c k w y.2)) (plantOn c D nm Mac prf expandA dg pk k (pure w) x u) :=
  Steps.planted_next D nm Mac prf expandA dg pk x h
theorem waits_next (j spare x) {t : Waiting G κ L L'} (h : Waits c k w t) :
    Leaves (fun y => Waits c k w y.2) (waitingOn c D nm Mac prf expandA dg pk j spare (plant c (pairAt c k) w) x t) :=
  Steps.waits_next c D nm Mac prf expandA dg pk k j spare w x h
theorem level_step (v : Draws κ) (hv : w.1 c = v.1 c ∧ w.2.1 c = v.2.1 c ∧ w.2.2 = v.2.2) (x) (hx : Bound.isRead x = false)
    {u : Kept G κ L L' × Simulated G κ L L'} {t : Waiting G κ L L'} (hu : Planted c k w u) (ht : Waits c k w t) (n : Level c k w u t) :
    Led (fun y y' => y.1 = y'.1 ∧ Level c k w y.2 y'.2) (fun y => Lost c k w y.2) (plantOn c D nm Mac prf expandA dg pk k (pure w) x u)
      (waitingOn c D nm Mac prf expandA dg pk k.unpair.1 (Keygen.Bind.started 1 v) (plant c (pairAt c k) w) x t) := by
  have post {u : Kept G κ L L' × Simulated G κ L L'} (ne : u.2.1.1 ≠ []) :
      Led (fun y y' => y.1 = y'.1 ∧ Level c k w y.2 y'.2) (fun y => Lost c k w y.2) (plantOn c D nm Mac prf expandA dg pk k (pure w) x u)
        ((fun y => (y.1, .inr (k, y.2))) <$> plantOn c D nm Mac prf expandA dg pk k draws x u) := by
    obtain ⟨a, b⟩ := plantOn_started c D nm Mac prf expandA dg pk k draws (pure w) x ne
    rw [← a]
    exact led_map b fun y hy => ⟨rfl, .inr ⟨rfl, hy⟩⟩
  rcases n with ⟨s, l, rfl, n, e, hp, np⟩ | ⟨rfl, ne⟩
  swap
  · exact post ne
  obtain ⟨hl, hi⟩ := ht s rfl
  obtain ⟨h₁, h₂, h₃, t₁, t₂⟩ := (by decide : ∀ c : Party, c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧ third (c + 1) c = c + 2 ∧
    third (c + 2) c = c + 1) c
  have tw : Twins c (pairAt c k) s (u.1.1.mapIdx (forget c (pairAt c k))) := twins_forget n.1
  have across {m : ℕ} {i r d src} (x : i ≠ c) (er : s[m]? = some r) (live : ¬ (r.run.party i).done) :
      ∃ r', (u.1.1.mapIdx (forget c (pairAt c k)))[m]? = some r' ∧ ¬ (r'.run.party i).done ∧
        (r'.run.party i).stage = (r.run.party i).stage ∧ (Checks c (u.1.1.mapIdx (forget c (pairAt c k))) r' i d src ↔ Checks c s r i d src) := by
    obtain ⟨r', er', no, al⟩ := tw.get er
    exact ⟨r', er', by rwa [Keygen.PState.done, (al i x).2.1, (al i x).2.2.1], (al i x).2.1, (tw.checks no i d src).to_iff⟩
  simp only [waitingOn]
  split
  next hpart =>
    by_cases q : Quiet c k s x
    · have r₀ : Right c (pairAt c k) w (u.1, l) := by
        refine ⟨hu.tidy, hu.owns, fun a => ?_, hu.kept⟩
        rcases l with _ | ⟨W, l⟩
        · rfl
        · cases congrArg (·.1.1) (e.symm.trans (hu.before a))
      have q' : Quiet c k (trim c k x u.1).1 x := by
        rintro i bad peer d src xs r' rfl er' x live
        rcases er : s[pairAt c k i]? with _ | r
        · cases er'.symm.trans (tw.none er)
        obtain ⟨r'', er'', no, al⟩ := tw.get er
        obtain rfl := Option.some.inj (er'.symm.trans er'')
        have := q i bad peer d src xs r rfl er x (by rwa [Keygen.PState.done, ← (al i x).2.1, ← (al i x).2.2.1])
        rw [(al i x).2.1]
        exact this.imp_right (And.imp_right fun a b => a ((tw.checks no i d src).to_iff.1 b))
      obtain ⟨t, ζ⟩ := u
      dsimp only at e
      subst e
      obtain ⟨sa, pl⟩ := plant_side c D nm Mac prf expandA dg pk k w x hx t l r₀.before (fun a => by
        obtain ⟨W, eW, ti⟩ := n.2 (n.1.1 ▸ a)
        refine ⟨W, eW, fun i x r' er' z => ?_⟩
        rcases er : s[pairAt c k i]? with _ | r
        · cases er'.symm.trans (n.1.none er)
        obtain ⟨r'', er'', -, al⟩ := n.1.get er
        obtain rfl := Option.some.inj (er'.symm.trans er'')
        rw [((ti i x).2.2.2.1 r er).2 ((al i x).2.1 ▸ z)]
        exact ⟨(al i x).2.1.symm, (al i x).2.2.1.symm⟩) hp q'
      refine Led.same sa (.refl _) ?_
      rcases Keygen.Bind.in_step D nm Mac prf expandA dg hl (right_trim x r₀) (near_trim x n) x with a | a
      · refine Led.map (.of_lock ((a.flip.and pl (quiet_keeps D nm Mac prf expandA dg _ x q np)).mono ?_))
        rintro y y' ⟨⟨a, b⟩, p, q⟩
        exact ⟨a.symm, .inl ⟨_, _, rfl, b, rfl, p, q⟩⟩
      · exact .of_dead (leaves_map _ (leaves_mono a.2 fun _ => Or.inl))
    simp only [Quiet, not_forall] at q
    obtain ⟨i, bad, peer, d, src, xs, r, rfl, er, x, live, q⟩ := q
    have le : (r.run.party i).stage ≤ 2 := (((hi r (List.mem_of_getElem? er)).2 i).1.gate.resolve_left (by rw [np i x r er]; simp)).1
    have two : (r.run.party i).stage = 2 := by omega
    have ck : Checks c s r i d src := by_contra fun z => q (.inr ⟨two, z⟩)
    obtain ⟨a, r₂, rfl, -, -⟩ := checks_some ck
    obtain ⟨r', er', live', st, ck'⟩ := across (d := d) (src := some a) x er live
    rw [partner, if_pos ⟨r, er, live, two, ck⟩] at hpart
    refine .of_dead (plant_breaks D nm Mac prf expandA dg pk _ x er' live' (.inr ⟨st.trans two, ck'.2 ck, a, rfl, ?_⟩))
    rcases honest_cases c i x with ⟨rfl, -⟩ | ⟨rfl, b⟩
    · rw [if_pos ⟨rfl, pair_first⟩] at hpart; cases hpart
    · rintro rfl
      rw [if_neg fun z => h₃ z.1, if_pos ⟨rfl, by rw [b, pair_first]⟩] at hpart
      cases hpart
  next a hpart =>
  obtain ⟨m, i, bad, peer, d, src, xs, rfl⟩ : ∃ m i bad peer d src xs, x = .inr (.deliver m i bad peer d src xs) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | cases hpart
  rw [partner] at hpart
  split at hpart
  swap
  · cases hpart
  next y =>
  obtain ⟨r, er, live, two, ck⟩ := y
  obtain ⟨b, r₂, rfl, er₂, d₂⟩ := checks_some ck
  have met (x : i ≠ c) (hm : m = pairAt c k i) (hb : b = pairAt c k (third i c)) (ha : a = k.unpair.2) :
      Led (fun y y' => y.1 = y'.1 ∧ Level c k w y.2 y'.2) (fun y => Lost c k w y.2)
        (plantOn c D nm Mac prf expandA dg pk k (pure w) (.inr (.deliver m i bad peer d (some b) xs)) u)
        ((fun y => (y.1, .inr (Nat.pair k.unpair.1 a, y.2))) <$> plantOn c D nm Mac prf expandA dg pk (Nat.pair k.unpair.1 a) draws
          (.inr (.deliver m i bad peer d (some b) xs)) (resume c (pairAt c (Nat.pair k.unpair.1 a)) (Keygen.Bind.started 1 v) s)) := by
    rw [ha, Nat.pair_unpair]
    obtain ⟨z₁, z₂, z₃⟩ := resume_eq v hv hu hl hi n e hp fun j hj => by
      by_cases o : j = i
      · exact ⟨r, d, o ▸ hm ▸ er, o ▸ ck.1⟩
      · obtain rfl := Keygen.Bind.peer_of i j c x hj o
        exact ⟨r₂, d, hb ▸ er₂, d₂⟩
    have same : plantOn c D nm Mac prf expandA dg pk k draws (.inr (.deliver m i bad peer d (some b) xs))
        (resume c (pairAt c k) (Keygen.Bind.started 1 v) s) =
        plantOn c D nm Mac prf expandA dg pk k draws (.inr (.deliver m i bad peer d (some b) xs)) u := by
      simp only [plantOn, trim, z₁, z₂, forget_twins n.1]
      rfl
    rw [same]
    exact post z₃
  split at hpart
  next o =>
    obtain ⟨rfl, rfl⟩ := o
    obtain rfl := Option.some.inj hpart
    by_cases z : b = k.unpair.2
    · exact met h₁ pair_first.symm (by rw [t₁, pair_second, z]) z
    rw [← pair_first (c := c)] at er ⊢
    obtain ⟨r', er', live', st, ck'⟩ := across (d := d) (src := some b) h₁ er live
    exact .of_dead (plant_breaks D nm Mac prf expandA dg pk _ h₁ er' live'
      (.inr ⟨st.trans two, ck'.2 ck, b, rfl, by rw [t₁, pair_second]; exact z⟩))
  split at hpart
  swap
  · cases hpart
  next o =>
  obtain ⟨rfl, o⟩ := o
  obtain rfl := Option.some.inj o
  obtain rfl := Option.some.inj hpart
  by_cases z : m = k.unpair.2
  · exact met h₂ (z.trans pair_second.symm) (by rw [t₂, pair_first]) z
  obtain ⟨r', er', live', st, ck'⟩ := across (d := d) (src := some k.unpair.1) h₂ er live
  rw [← pair_first (c := c)] at ck ck' ⊢
  exact .of_dead (plant_rival D nm Mac prf expandA dg pk _ (by rw [pair_second]; exact z) er' live' (st.trans two) (ck'.2 ck))
theorem not_met {u : Kept G κ L L' × Simulated G κ L L'} (h : Planted c k w u) (l : Lost c k w u) :
    ¬ Met c (pairAt c k) (u.1.1.map (·.note)) := fun m =>
  l.elim (fun b => b.unclean h.owns m.1) fun ⟨a, n, e, p, ne⟩ => ne (m.2.2 a n e p)
theorem level_met {u : Kept G κ L L' × Simulated G κ L L'} {t : Waiting G κ L L'} (n : Level c k w u t)
    (m : Met c (pairAt c k) (u.1.1.map (·.note))) : t = .inr (k, u) := by
  rcases n with ⟨s, l, -, n, -, -, np⟩ | n
  swap
  · exact n.1
  obtain ⟨i, hi, y, e, p⟩ := m.2.1
  rw [show u.1.1.map (·.note) = s.map (·.note) from n.1.notes] at e
  obtain ⟨r, er, rfl⟩ := note_at e
  rw [np i hi r er] at p
  cases p
/-- The draws of the pair's instances may be made first. -/
theorem waiting_early (j spare) (p : Keygen.Bind.Adversary G κ (Raw L) α) :
    (p.serve (waitingOn c D nm Mac prf expandA dg pk j spare fun _ => draws) (.inl [])).Same (sample (unif (Draws κ)) >>= fun w =>
      p.serve (waitingOn c D nm Mac prf expandA dg pk j spare (plant c (pairAt c k) w)) (.inl [])) :=
  Steps.waiting_early c D nm Mac prf expandA dg pk j spare _ p
end Nunatak.Whole.Late
