import Nunatak.Engine.Keygen.Proof.Coupling.Step
/-! # A delivery in both games -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat}
  {x : ℕ → Ctx G} {T T' U U' : Table G κ Yb} {i : Party} {k : ℕ} {r : Run G κ Yb} {sr : SRun G κ Yb} {ir : IRun Yb}

/-- The pieces that the simulator named, and zero before. -/
def namedIn (ir : IRun Yb) : Party → ModPair := (ir.named.map (·.1)).getD 0

variable (F c expandA) in
/-- A run of the simulator's game against the simulator's run and the functionality's run of the ideal game, before a step of
party `i` if there is one. -/
structure RunRel (y : Ctx G) (k : ℕ) (T T' : Table G κ Yb) (r : Run G κ Yb) (sr : SRun G κ Yb) (ir : IRun Yb)
    (i : Option Party) : Prop where
  core : Core F c expandA y k (namedIn ir) T T' r sr.run
  unset : ¬ sr.fixed → ir.named = none ∧ (∀ j, j ≠ c → (r.party j).stage ≤ 5) ∧ ∀ j, i = some j → (r.party j).stage ≤ 4
  set : sr.fixed → ∃ v v' a, Set c expandA k T T' r sr.ext ir v v' a (namedIn ir) ∧
    (Named F c r sr.run v v' (namedIn ir) ∨ Stuck c r i)
  kept : ∀ j, j ≠ c → ir.kept j = (r.party j).kept.isSome ∧ (r.party j).kept = idealShare c ir j

theorem RunRel.mono {y : Ctx G} {o} (R : RunRel F c expandA y k T T' r sr ir o) (e : Extends T U) (e' : Extends T' U') :
    RunRel F c expandA y k U U' r sr ir o :=
  ⟨R.core.mono e e', R.unset, fun h => by
    obtain ⟨v, v', a, s, n⟩ := R.set h
    exact ⟨v, v', a, { s with drawn := s.drawn.mono e e' }, n⟩, R.kept⟩
theorem idealShare_none (h : ir.kept i = false) : idealShare c ir i = none := by
  unfold idealShare; rcases ir.key with _ | ⟨a, s⟩
  · rfl
  rcases ir.named with _ | ⟨n, ks⟩
  · rfl
  simp [h]
theorem Core.rename {y : Ctx G} {N : Party → ModPair} {r' : Run G κ Yb} (C : Core F c expandA y k N T T' r r')
    (h : ∀ j, j ≠ c → (r.party j).stage ≤ 5) (N' : Party → ModPair) : Core F c expandA y k N' T T' r r' :=
  { C with
    sent := fun j hj ρ hρ => by
      have := C.sent j hj ρ hρ
      rcases e : r.sent ρ (third j c) j with _ | m
      · rw [e] at this; generalize r'.sent ρ (third j c) j = o at this; cases this; exact .none
      have l := C.good.sent_lt ρ _ j (by rw [e]; simp)
      have l' := h _ (third_ne hj).2.1
      rw [← e]
      exact optRel_mono this fun _ _ ⟨v, v', a, d, hd, b, b', e1, e2, e3⟩ => ⟨v, v', a, d, hd, b, b', e1, e2,
        e3.named (by omega) N'⟩ }

variable [Fintype Yb] [Nonempty Yb]

/-- The fix reads values that are drawn already. -/
theorem RunRel.fix (R : RunRel F c expandA (x k) k T T' r sr ir none) (RT : TabRel F c x T T') (f : Fits c (x k) r) (hi : i ≠ c) :
    ∃ sr₁ ir₁, lawWith table (if 5 ≤ (sr.run.party i).stage ∧ ¬ sr.fixed then pFix F c expandA k sr ir else pure (sr, ir)) T' =
      .pure ((sr₁, ir₁), T') ∧ sr₁.run = sr.run ∧ RunRel F c expandA (x k) k T T' r sr₁ ir₁ (some i) := by
  have C := R.core
  rw [C.stage]
  split_ifs with h
  swap
  · refine ⟨sr, ir, rfl, rfl, C, fun h' => ⟨(R.unset h').1, (R.unset h').2.1, fun j e => ?_⟩, fun h' => ?_, R.kept⟩
    · cases e; by_contra l; exact h ⟨by omega, h'⟩
    · obtain ⟨v, v', a, s, n⟩ := R.set h'
      exact ⟨v, v', a, s, n.imp id fun ⟨a, b, d⟩ => ⟨a, b, Or.inl (d.resolve_right fun e => by cases e.1)⟩⟩
  obtain ⟨e1, -, l1, l2, hd⟩ := C.good.linked hi h.1
  obtain ⟨v, v', a, d⟩ := RT.drawn hd
  have m := (RT.at d).1
  obtain ⟨-, h5, -⟩ := R.unset h.2
  have hk : ∀ j, j ≠ c → 3 ≤ (r.party j).stage := fun j hj => both_of_succ (P := fun j => 3 ≤ (r.party j).stage) l1 l2 hj
  refine ⟨{ sr with fixed := true, ext := extOf F c expandA sr.run v' a },
    { ir with
      key := some ((a.1, expandA a.1), a.2)
      named := some (namedOf F c sr.run v', fun i => (sr.run.party i).keys (third i c)) }, ?_, rfl,
    C.rename h5 _, fun h => absurd rfl h, fun _ => ⟨v, v', a, ⟨d, fun j hj => ⟨hk j hj, ?_⟩, rfl,
      ⟨_, rfl, fun j hj => by rw [(C.keyed j (hk j hj)).2]⟩, ?_⟩, (C.named f hi h.1 d m).imp id fun hab => ?_⟩, fun j hj => ?_⟩
  · rw [pFix, (C.keyed _ l1).1, at', lawWith_call_seq, table, seen_some _ _ d.key, PMF.pure_bind, at', lawWith_call_seq,
      seen_some _ _ d.right, PMF.pure_bind]; rfl
  · exact both_of_succ (P := fun j => (r.party j).sid = (r.party (c + 1)).sid) rfl e1.symm hj
  · have kn : ∀ j p, j ≠ c → p ≠ c → p ≠ j → known F (sr.run.party j) p = (x k).known F c p := fun j p hj hp h =>
      known_of_formed hj (by rw [(C.keyed j (hk j hj)).1, (C.keyed j (hk j hj)).2]; exact f.formed j hj (hk j hj)) hp h
    obtain ⟨n1, n2, n3, -⟩ := succ_ne c
    show extOf F c expandA sr.run v' a = _
    rw [extOf, kn _ _ n2 n1 n3, kn _ _ n1 n2 n3.symm, ← m.rho]; rfl
  · obtain ⟨a, b⟩ := hab
    have e : i = r.roles 0 := by
      rcases role_cases (r.roles.symm i) with e | e | e <;> rw [Equiv.symm_apply_eq] at e
      exacts [e, by rw [← e] at b; omega, absurd (e.trans a.symm) hi]
    exact ⟨a, by have := h5 i hi; rw [← e]; omega, Or.inr ⟨by rw [e], b⟩⟩
  · have h0 : (r.party j).kept = none := by
      have := C.good.kept j; have := h5 j hj
      rcases e : (r.party j).kept with _ | s
      · rfl
      · simp_all
    have hk := (R.kept j hj).1
    rw [h0] at hk ⊢
    exact ⟨hk, (idealShare_none (by exact hk)).symm⟩

omit [Fintype Yb] [Nonempty Yb] in
theorem Set.later {r₁ : Run G κ Yb} {ext : Over} {v v' a N} {ir₁ : IRun Yb} (s : Set c expandA k T T' r ext ir v v' a N)
    (l : Later r r₁) (h1 : ir₁.key = ir.key) (h2 : ir₁.named = ir.named) : Set c expandA k T T' r₁ ext ir₁ v v' a N := by
  have e := fun j hj => l.keyed j (s.formed j hj).1
  obtain ⟨ks, n1, n2⟩ := s.named
  exact ⟨(e _ (succ_ne c).1).1 ▸ s.drawn, fun j hj => ⟨(s.formed j hj).1.trans (l.stage j), by
    rw [(e j hj).1, (e _ (succ_ne c).1).1, (s.formed j hj).2]⟩, h1.trans s.key,
    ⟨ks, h2.trans n1, fun j hj => by rw [(e j hj).2, n2 j hj]⟩, s.ext⟩

omit [Fintype Yb] [Nonempty Yb] in
/-- The relation after the step. -/
theorem RunRel.after (R : RunRel F c expandA (x k) k T T' r sr ir (some i)) (hi : i ≠ c) (hst : ¬ (r.party i).done)
    {bad : Option (Msg G κ)} {honest : Bool} {o o' : Option (Outbox G κ × PState G κ)}
    (n : ∀ a, o = some a → Next (r.party i) (inboxOf c r i bad honest) a.2)
    (n' : ∀ a, o' = some a → Next (sr.run.party i) (inboxOf c sr.run i bad honest) a.2)
    (g : Good c T k (r.after i (r.party i).stage o)) (g' : Good c T' k (sr.run.after i (sr.run.party i).stage o'))
    (h : Option.Rel (StepRel F c expandA x k (namedIn ir) T T' i (r.party i).stage) o o') :
    RunRel F c expandA (x k) k T T' (r.after i (r.party i).stage o)
      { sr with run := sr.run.after i (sr.run.party i).stage o' } (keepIf ir i o') none := by
  have C := R.core
  have hk : (keepIf ir i o').key = ir.key ∧ (keepIf ir i o').named = ir.named := by unfold keepIf; split_ifs <;> exact ⟨rfl, rfl⟩
  have hN : namedIn (keepIf ir i o') = namedIn ir := by rw [namedIn, hk.2]; rfl
  have l := Later.after C.good n (r.party i).stage
  have l' := Later.after C.good' n' (sr.run.party i).stage
  have h10 : (r.party i).stage < 10 := by by_contra h; exact hst (Or.inr (by omega))
  have hk0 : (r.party i).kept = none := by
    have := C.good.kept i
    rcases e : (r.party i).kept with _ | s
    · rfl
    · simp_all
  refine ⟨?_, fun hf => ⟨hk.2.trans (R.unset hf).1, fun j hj => ?_, nofun⟩, fun hf => ?_, fun j hj => ?_⟩
  · rw [hN]
    cases h with
    | none => exact C.stop i (r.party i).stage (sr.run.party i).stage
    | some h => exact C.next hi (n _ rfl) (n' _ rfl) g g' h.early h.keyed h.sent
  · obtain ⟨-, h5, h4⟩ := R.unset hf
    rcases o with _ | ⟨out, st⟩
    · rw [stop_party]; exact h5 j hj
    rw [after_party]; split_ifs
    · rw [(n _ rfl).stage]; have := h4 i rfl; omega
    · exact h5 j hj
  · obtain ⟨v, v', a, s, hn⟩ := R.set hf
    refine ⟨v, v', a, hN ▸ s.later l hk.1 hk.2, hN ▸ hn.imp (fun hn p hp => ?_) fun hs => ?_⟩
    · have h3 := (s.formed _ (third_ne hp).2.1).1
      exact ⟨piece_later l h3 v (hn p hp).1, piece_later l' (C.stage _ ▸ h3) v' (hn p hp).2⟩
    obtain ⟨a, b, d⟩ := hs
    rcases o with _ | ⟨out, st⟩
    · refine ⟨a, by rw [stop_party]; exact b, Or.inl ?_⟩
      show (r.after i _ none).party (r.roles 0) |>.stopped
      rw [stop_party]; rcases d with d | d
      · simp [d]
      · cases d.1; simp
    · have hD : r.roles 0 ≠ i := by
        rintro rfl
        rcases d with d | d
        · exact hst (Or.inl d)
        have he := ((n _ rfl).sid (by omega)).2.2
        have h3 : third (r.roles 0) c = r.roles 1 := ((cases₀ hi).resolve_left fun h => by simp [a] at h).2
        have := (C.good.of_expects hi (by omega) he (by simp [b, h3, sendersAt, C.good.role, C.good.roles])).1
        rw [h3] at this; omega
      refine ⟨a, ?_, Or.inl ?_⟩ <;> rw [after_party, l.roles, if_neg hD]
      · exact b
      · exact d.resolve_right fun e => hD (Option.some.inj e.1).symm
  · have hj' := R.kept j hj
    cases h with
    | none => rw [stop_party]; exact hj'
    | @some a a' h =>
      obtain ⟨out, st⟩ := a; obtain ⟨out', st'⟩ := a'
      have n := n _ rfl; have n' := n' _ rfl
      rw [after_party]
      by_cases h9 : (r.party i).stage = 9
      · have hk' : keepIf ir i (some (out', st')) = { ir with kept := update ir.kept i true } := by
          rw [keepIf, if_pos (by simpa using n'.keeps (C.stage i ▸ h9))]
        rw [hk']
        split_ifs with e
        · subst e
          have hf : sr.fixed := by by_contra hf; have := (R.unset hf).2.2 j rfl; omega
          obtain ⟨v, v', a, s, -⟩ := R.set hf
          obtain ⟨ks, n1, -⟩ := s.named
          rw [h.kept h9 v v' a (by rw [(n.sid (by omega)).1, (s.formed j hj).2]; exact s.drawn)]
          refine ⟨by simp, ?_⟩
          simp only [idealShare, s.key, n1, update_self]; rfl
        · refine ⟨by simpa [update_of_ne e] using hj'.1, hj'.2.trans ?_⟩
          simp only [idealShare, update_of_ne e]
      · have hk' : keepIf ir i (some (out', st')) = ir := by
          have := C.good'.kept i
          rw [keepIf, if_neg]
          intro e
          have e : st'.kept.isSome = true := Option.some.inj e
          rw [n'.kept (by rw [C.stage]; omega), this, C.stage] at e; omega
        rw [hk']
        split_ifs with e
        · subst e; rw [n.kept (by omega)]; exact hj'
        · exact hj'

theorem until_deliver (hE : 2 ^ 16 < Fintype.card G.E) (R : RunRel F c expandA (x k) k T T' r sr ir none)
    (RT : TabRel F c x T T') (f : Fits c (x k) r) (hh : r.Passed c → HoldsIn F c T k r) (hi : i ≠ c) (hst : ¬ (r.party i).done)
    (bad : Option (Msg G κ)) (honest : Bool) {α β : Type} (g : Option (Outbox G κ × PState G κ) → α)
    (g' : SRun G κ Yb × IRun Yb → Option (Outbox G κ × PState G κ) → β) :
    Until table table (DeadT F c x) (fun o o' => ∃ a a' b, o.1 = g a ∧ o'.1 = g' b a' ∧
      (¬ Fits c (x k) (r.after i (r.party i).stage a) ∨ (TabRel F c x o.2 o'.2 ∧
        (a.map fun x => showAll c x.1) = (a'.map fun x => showAll c x.1) ∧ RunRel F c expandA (x k) k o.2 o'.2
          (r.after i (r.party i).stage a) { b.1 with run := sr.run.after i (sr.run.party i).stage a' } (keepIf b.2 i a') none)))
      (do pure (g (← pStep F c expandA false k r i (fun _ => none) (inboxOf c r i bad honest)))) T
      (do
        let b ← if 5 ≤ (sr.run.party i).stage ∧ ¬ sr.fixed then pFix F c expandA k sr ir else pure (sr, ir)
        pure (g' b (← pStep F c expandA true k sr.run i b.1.ext (inboxOf c sr.run i bad honest)))) T' := by
  obtain ⟨sr₁, ir₁, e, er, R₁⟩ := R.fix RT f hi
  refine Until.of_law (q' := do pure (g' (sr₁, ir₁) (← pStep F c expandA true k sr₁.run i sr₁.ext (inboxOf c sr₁.run i bad honest))))
    ?_ rfl ?_
  swap
  · have : ∀ (p : TProg G κ Yb (SRun G κ Yb × IRun Yb)) (f : SRun G κ Yb × IRun Yb → TProg G κ Yb β),
        lawWith table p T' = .pure ((sr₁, ir₁), T') → lawWith table (p >>= f) T' = lawWith table (f (sr₁, ir₁)) T' :=
      fun p f h => by rw [lawWith_seq, h, PMF.pure_bind]
    rw [er]
    split_ifs at e ⊢ <;> exact this _ _ e
  have hs := until_pStep hE (ext := sr₁.ext) RT R₁.core f hi hst bad honest (fun h5 => by
    have hf : sr₁.fixed := by by_contra hf; have := (R₁.unset hf).2.2 i rfl; omega
    obtain ⟨v, v', a, s, n⟩ := R₁.set hf
    exact ⟨ir₁, v, v', a, s, n⟩) hh
  refine (hs.mono_support (Rel' := fun o o' => ¬ Fits c (x k) (r.after i (r.party i).stage o.1) ∨ (TabRel F c x o.2 o'.2 ∧
      (o.1.map fun x => showAll c x.1) = (o'.1.map fun x => showAll c x.1) ∧ RunRel F c expandA (x k) k o.2 o'.2
        (r.after i (r.party i).stage o.1) { sr₁ with run := sr₁.run.after i (sr₁.run.party i).stage o'.1 }
        (keepIf ir₁ i o'.1) none)) fun o ho o' ho' _ h => h.imp id fun ⟨RT₁, h⟩ => ⟨RT₁, ?_, ?_⟩).bind
    (deadT_sticky F c x) fun o o' _ h => Until.pure ⟨o.1, o'.1, (sr₁, ir₁), rfl, rfl, er ▸ h⟩
  · obtain ⟨o, U⟩ := o; obtain ⟨o', U'⟩ := o'
    cases h with
    | none => rfl
    | some h => exact congrArg some h.shown
  · exact (R₁.mono (run_extends _ _ _ _ o ho) (run_extends _ _ _ _ o' ho')).after hi hst
      (lawWith_leaves (leaves_pStep F c expandA false k r i _ _) _ o ho)
      (lawWith_leaves (leaves_pStep F c expandA true k sr₁.run i _ _) _ o' ho')
      (R₁.core.good.step F expandA hi false _ bad honest o ho) (R₁.core.good'.step F expandA hi true _ bad honest o' ho') h

end Nunatak.Engine.Keygen.Couple
