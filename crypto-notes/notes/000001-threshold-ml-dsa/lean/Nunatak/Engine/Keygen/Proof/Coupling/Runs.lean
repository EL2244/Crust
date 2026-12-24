import Nunatak.Engine.Keygen.Proof.Coupling.Rounds
import Nunatak.Engine.Keygen.Proof.Coupling.Records
/-! # A run in both games

`Core` relates a run of the simulator's game to the run of the ideal game, and `Fits` says that the run has not left the
values that the coupling was chosen for. From these an honest party's states and inputs are related as its step needs. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}
variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The run has the roles, names, keys and dealing of `y`, as far as it has gone. -/
structure Fits (y : Ctx G) (r : Run G κ Yb) : Prop where
  roles : r.roles = y.roles
  formed : ∀ i, i ≠ c → 3 ≤ (r.party i).stage → y.formed i = some ((r.party i).sid, (r.party i).keys)
  dealt : c = r.roles 0 → ∀ o, A.dealtTwoAtE₂ (r.party (r.roles 2)) = some o → y.dealt = some o

/-- The runs of the two games, with `N` the pieces that the simulator names. -/
structure Core (y : Ctx G) (k : ℕ) (N : Party → ModPair) (T T' : Table G κ Yb) (r r' : Run G κ Yb) : Prop where
  good : Good c T k r
  good' : Good c T' k r'
  roles : r'.roles = r.roles
  coins : r'.coins = r.coins
  key : r'.key = r.key
  stage : ∀ i, (r'.party i).stage = (r.party i).stage
  stopped : ∀ i, (r'.party i).stopped = (r.party i).stopped
  early : ∀ i, (r.party i).stage ≤ 2 → r'.party i = r.party i
  keyed : ∀ i, 3 ≤ (r.party i).stage → (r'.party i).sid = (r.party i).sid ∧ (r'.party i).keys = (r.party i).keys
  gotc : ∀ i ρ, (r.party i).got ρ c = (r'.party i).got ρ c
  goth : ∀ i ρ j, ((r.party i).got ρ j).isSome = ((r'.party i).got ρ j).isSome
  sent₀ : ∀ i, i ≠ c → ∀ ρ < 2, r.sent ρ (third i c) i = r'.sent ρ (third i c) i
  sent : ∀ i, i ≠ c → ∀ ρ, 2 ≤ ρ → Option.Rel (fun m m' => ∃ v v' a, Drawn T T' k (r.party (third i c)).sid v v' a ∧
    MsgRel F c expandA y T k (r.party (third i c)).sid v v' a N ρ (third i c) i m m')
    (r.sent ρ (third i c) i) (r'.sent ρ (third i c) i)

variable {F c expandA} {y : Ctx G} {k : ℕ} {N : Party → ModPair} {T T' U U' : Table G κ Yb} {r r' : Run G κ Yb} {i : Party}

theorem MsgRel.mono {s v v' a ρ j} {m m' : Msg G κ} (h : MsgRel F c expandA y T k s v v' a N ρ j i m m') (e : Extends T U) :
    MsgRel F c expandA y U k s v v' a N ρ j i m m' := by
  obtain ⟨hd, b, b', e1, e2, e3⟩ := h; exact ⟨hd, b, b', e1, e2, e3.mono e⟩
theorem Core.mono (C : Core F c expandA y k N T T' r r') (e : Extends T U) (e' : Extends T' U') :
    Core F c expandA y k N U U' r r' :=
  { C with
    good := C.good.mono e, good' := C.good'.mono e'
    sent := fun i hi ρ hρ => optRel_mono (C.sent i hi ρ hρ) fun _ _ ⟨v, v', a, d, m⟩ => ⟨v, v', a, d.mono e e', m.mono e⟩ }
theorem Drawn.unique {s v v' a w w' b} (d : Drawn T T' k s v v' a) (d' : Drawn T T' k s w w' b) : w = v ∧ w' = v' ∧ b = a :=
  ⟨Option.some.inj (d'.left.symm.trans d.left), Option.some.inj (d'.right.symm.trans d.right),
    Option.some.inj (d'.key.symm.trans d.key)⟩

theorem Fits.sid (f : Fits c y r) (hi : i ≠ c) (h3 : 3 ≤ (r.party i).stage) : y.sid i = (r.party i).sid := by
  rw [Ctx.sid, f.formed i hi h3]; rfl
theorem known_of_formed {st : PState G κ} (hi : i ≠ c) (h : y.formed i = some (st.sid, st.keys)) {p : Party} (hc : p ≠ c)
    (hp : p ≠ i) : known F st p = y.known F c p := by
  have : third p c = i := by rw [eq_third hi hp hc]; exact (third_ne hi).2.2
  rw [Ctx.known, Ctx.sid, this, h]; rfl
theorem vals_of_formed {st : PState G κ} (hi : i ≠ c) (h : y.formed i = some (st.sid, st.keys)) (v : Plain G) {p : Party}
    (hp : p ≠ i) : valsAt F c st v p = y.val F c v p := by
  unfold valsAt Ctx.val; split_ifs with hc
  · rfl
  · rw [known_of_formed hi h hc hp]

section Step
variable {x : ℕ → Ctx G} {v v' : Plain G} {a : Rho × Pair}
/-- The run and name at which honest party `i` steps. -/
def envAt (F : Str32 → Name → Yb × KRec G) (k : ℕ) (st : PState G κ) (v v' : Plain G) (a : Rho × Pair) : Env G :=
  ⟨k, st.sid, v, v', a, fun p => keysOf (known F st p)⟩
theorem side_of_formed {st : PState G κ} (hi : i ≠ c) (h : (x k).formed i = some (st.sid, st.keys)) :
    Side F c x (envAt F k st v v' a) i :=
  ⟨hi, by show st.sid = (x k).sid i; rw [Ctx.sid, h]; rfl, fun p hc hp => congrArg keysOf (known_of_formed hi h hc hp)⟩

theorem Core.twin (C : Core F c expandA (x k) k N T T' r r') (f : Fits c (x k) r) (hi : i ≠ c) (h3 : 3 ≤ (r.party i).stage)
    (d : Drawn T T' k (r.party i).sid v v' a) :
    Twin F c expandA x (envAt F k (r.party i) v v' a) N T i (r.party i) (valsAt F c (r.party i) v) (r'.party i)
      (valsAt F c (r'.party i) v') := by
  have hf := f.formed i hi h3
  have hk := C.keyed i h3
  have link : ∀ ρ, (r.party i).got ρ (third i c) ≠ none → (x k).sid (third i c) = (r.party i).sid := fun ρ h => by
    obtain ⟨e1, e2, e3⟩ := C.good.linked_of_got hi h
    rw [f.sid (third_ne hi).2.1 (by omega), e1]
  refine ⟨⟨(C.good.roles i).trans f.roles, rfl⟩, ⟨(C.good'.roles i).trans (C.roles.trans f.roles), hk.1⟩, C.good.me i,
    C.good'.me i, fun p hp => vals_of_formed hi hf v hp, fun p hp => vals_of_formed hi (by rw [hk.1, hk.2]; exact hf) v' hp,
    C.gotc i, fun ρ => ?_, link⟩
  have hs := C.goth i ρ (third i c)
  rcases e : (r.party i).got ρ (third i c) with _ | b <;> rcases e' : (r'.party i).got ρ (third i c) with _ | b' <;>
    rw [e, e'] at hs <;> cases hs
  · exact .none
  obtain ⟨⟨hd, s1⟩, s2⟩ := C.good.got_sent i hi ρ b e
  obtain ⟨⟨hd', s1'⟩, -⟩ := C.good'.got_sent i hi ρ b' e'
  have := C.sent i hi ρ (C.good.got_lt i ρ _ (by rw [e]; simp)).2
  rw [s1, s1', ← s2] at this
  cases this with
  | some m =>
    obtain ⟨w, w', a', d', _, _, _, e1, e2, hb⟩ := m
    obtain ⟨rfl, rfl, rfl⟩ := d.unique d'
    cases e1; cases e2; exact .some hb

theorem inboxOf_other (r : Run G κ Yb) (bad : Option (Msg G κ)) (honest : Bool) {j : Party} (h : j ≠ third i c) :
    inboxOf c r i bad honest j = if j = c then bad else none := by simp [inboxOf, h]
theorem Core.inRel (C : Core F c expandA (x k) k N T T' r r') (f : Fits c (x k) r) (hi : i ≠ c) {ρ : ℕ}
    (hρ : (r.party i).stage = ρ + 1) (h2 : 2 ≤ ρ) (d : Drawn T T' k (r.party i).sid v v' a) (bad : Option (Msg G κ))
    (honest : Bool) : InRel F c expandA x (envAt F k (r.party i) v v' a) N T i ρ (inboxOf c r i bad honest)
      (inboxOf c r' i bad honest) := by
  refine ⟨fun j hj => by rw [inboxOf_other _ _ _ hj, inboxOf_other _ _ _ hj], ?_⟩
  have hh := (third_ne hi).2.1
  have hs := C.sent i hi ρ h2
  simp only [inboxOf, if_neg hh, if_true, C.stage, hρ, Nat.add_sub_cancel, (C.keyed i (by omega)).1]
  rcases e : r.sent ρ (third i c) i with _ | m
  · rw [e] at hs; generalize r'.sent ρ (third i c) i = o at hs; cases hs; simp
  have l := C.good.sent_lt ρ _ i (by rw [e]; simp)
  rw [(C.keyed _ (by omega)).1]
  split_ifs with h
  · have hsid := h.2.2.resolve_left (by omega)
    rw [← e]
    refine optRel_mono hs fun m m' ⟨w, w', a', d', hm⟩ => ?_
    rw [← hsid] at d' hm
    obtain ⟨rfl, rfl, rfl⟩ := d.unique d'
    exact ⟨(f.sid hh (by omega)).trans hsid.symm, hm⟩
  · exact .none
end Step

/-! ## After a step -/

theorem after_party (r : Run G κ Yb) (i : Party) (s : ℕ) (out : Outbox G κ) (st : PState G κ) (j : Party) :
    (r.after i s (some (out, st))).party j = if j = i then st else r.party j := by
  simp [Run.after, update_apply]
theorem after_sent (r : Run G κ Yb) (i : Party) (s : ℕ) (out : Outbox G κ) (st : PState G κ) (ρ : ℕ) (h j : Party) :
    (r.after i s (some (out, st))).sent ρ h j = if ρ = s ∧ h = i then out j else r.sent ρ h j := by
  by_cases e : ρ = s
  · subst e; by_cases e' : h = i
    · subst e'; simp [Run.after]
    · simp [Run.after, e']
  · simp [Run.after, e]
theorem stop_party (r : Run G κ Yb) (i : Party) (s : ℕ) (j : Party) :
    (r.after i s none).party j = { r.party j with stopped := if j = i then true else (r.party j).stopped } := by
  by_cases h : j = i
  · subst h; simp [Run.after, PState.stop]
  · simp [Run.after, h]

theorem Core.stop (C : Core F c expandA y k N T T' r r') (i : Party) (s s' : ℕ) :
    Core F c expandA y k N T T' (r.after i s none) (r'.after i s' none) := by
  refine ⟨C.good.stop i s, C.good'.stop i s', C.roles, C.coins, C.key, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, C.sent₀, fun j hj ρ hρ => ?_⟩
  all_goals simp only [stop_party]
  · exact C.stage j
  · rw [C.stopped]
  · intro h; rw [C.early j h]
  · exact C.keyed j
  · exact C.gotc j
  · exact C.goth j
  · exact C.sent j hj ρ hρ

theorem Core.next (C : Core F c expandA y k N T T' r r') (hi : i ≠ c) {bad : Option (Msg G κ)} {honest : Bool}
    {out out' : Outbox G κ} {st st' : PState G κ} (n : Next (r.party i) (inboxOf c r i bad honest) st)
    (n' : Next (r'.party i) (inboxOf c r' i bad honest) st')
    (g : Good c T k (r.after i (r.party i).stage (some (out, st))))
    (g' : Good c T' k (r'.after i (r'.party i).stage (some (out', st'))))
    (h₁ : (r.party i).stage ≤ 1 → out = out' ∧ st' = st) (h₂ : (r.party i).stage = 2 → st'.sid = st.sid ∧ st'.keys = st.keys)
    (h₃ : 2 ≤ (r.party i).stage → Option.Rel (fun m m' => ∃ v v' a, Drawn T T' k st.sid v v' a ∧
      MsgRel F c expandA y T k st.sid v v' a N (r.party i).stage i (third i c) m m') (out (third i c)) (out' (third i c))) :
    Core F c expandA y k N T T' (r.after i (r.party i).stage (some (out, st)))
      (r'.after i (r'.party i).stage (some (out', st'))) := by
  have hs := C.stage i
  have hsend : sendersAt (r'.party i) (r'.party i).stage = sendersAt (r.party i) (r.party i).stage := by
    rw [hs]; exact sendersAt_congr ((C.good'.me i).trans (C.good.me i).symm)
      ((C.good'.roles i).trans (C.roles.trans (C.good.roles i).symm)) _
  refine ⟨g, g', C.roles, C.coins, C.key, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j ρ => ?_, fun j ρ j' => ?_,
    fun j hj ρ hρ => ?_, fun j hj ρ hρ => ?_⟩
  all_goals simp only [after_party, after_sent]
  · split_ifs; exacts [by rw [n.stage, n'.stage, hs], C.stage j]
  · split_ifs; exacts [by rw [n.stopped, n'.stopped, C.stopped], C.stopped j]
  · split_ifs; exacts [fun h => (h₁ (by rw [n.stage] at h; omega)).2, C.early j]
  · split_ifs
    · intro h
      by_cases e : (r.party i).stage = 2
      · exact h₂ e
      · have l : 3 ≤ (r.party i).stage := by rw [n.stage] at h; omega
        rw [(n.sid l).1, (n.sid l).2.1, (n'.sid (hs ▸ l)).1, (n'.sid (hs ▸ l)).2.1]; exact C.keyed i l
    · exact C.keyed j
  · split_ifs
    · by_cases e : ρ + 1 = (r.party i).stage ∧ c ∈ sendersAt (r.party i) (r.party i).stage
      · obtain ⟨hd, b, e1, e2⟩ := n.new c e.2
        obtain ⟨hd', b', e1', e2'⟩ := n'.new c (hsend ▸ e.2)
        rw [inboxOf_other _ _ _ (third_ne hi).2.1.symm] at e1 e1'
        rw [e1] at e1'; cases e1'
        rw [hs] at e2'
        rw [show ρ = (r.party i).stage - 1 by omega, e2, e2']
      · rw [n.old ρ c (by tauto), n'.old ρ c (by rw [hsend, hs]; tauto)]; exact C.gotc i ρ
    · exact C.gotc j ρ
  · split_ifs
    · by_cases e : ρ + 1 = (r.party i).stage ∧ j' ∈ sendersAt (r.party i) (r.party i).stage
      · obtain ⟨hd, b, -, e2⟩ := n.new j' e.2
        obtain ⟨hd', b', -, e2'⟩ := n'.new j' (hsend ▸ e.2)
        rw [hs] at e2'
        rw [show ρ = (r.party i).stage - 1 by omega, e2, e2']; rfl
      · rw [n.old ρ j' (by tauto), n'.old ρ j' (by rw [hsend, hs]; tauto)]; exact C.goth i ρ j'
    · exact C.goth j ρ j'
  · rw [hs]; split_ifs with e
    · rw [(h₁ (by omega)).1]
    · exact C.sent₀ j hj ρ hρ
  · rw [hs]
    by_cases e : third j c = i
    · have ej : j = third i c := by rw [← e]; exact (third_ne hj).2.2.symm
      rw [if_pos e]
      by_cases e' : ρ = (r.party i).stage
      · rw [if_pos ⟨e', e⟩, if_pos ⟨e', e⟩, e, e', ej]; exact h₃ (by omega)
      rw [if_neg (fun h => e' h.1), if_neg (fun h => e' h.1)]
      have := C.sent j hj ρ hρ
      rcases e₁ : r.sent ρ (third j c) j with _ | m
      · rw [e₁] at this; generalize r'.sent ρ (third j c) j = o at this; cases this; exact .none
      · have l := C.good.sent_lt ρ _ j (by rw [e₁]; simp)
        rw [e] at l; rw [(n.sid (by omega)).1, ← e₁]; rwa [e] at this ⊢
    · rw [if_neg e, if_neg (fun h => e h.2), if_neg (fun h => e h.2)]; exact C.sent j hj ρ hρ

/-! ## A run goes on -/

/-- The run `r₁` comes after `r`: stages have not fallen, and names, keys and bodies stay once formed or taken. -/
structure Later (r r₁ : Run G κ Yb) : Prop where
  roles : r₁.roles = r.roles
  me : ∀ i, (r₁.party i).me = (r.party i).me ∧ (r₁.party i).roles = (r.party i).roles
  stage : ∀ i, (r.party i).stage ≤ (r₁.party i).stage
  keyed : ∀ i, 3 ≤ (r.party i).stage → (r₁.party i).sid = (r.party i).sid ∧ (r₁.party i).keys = (r.party i).keys
  got : ∀ i ρ j, (r.party i).got ρ j ≠ none → (r₁.party i).got ρ j = (r.party i).got ρ j
theorem Later.refl (r : Run G κ Yb) : Later r r := ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => le_rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩
theorem Later.after (g : Good c T k r) {ib : Outbox G κ} {o : Option (Outbox G κ × PState G κ)}
    (n : ∀ a, o = some a → Next (r.party i) ib a.2) (s : ℕ) : Later r (r.after i s o) := by
  rcases o with _ | ⟨out, st⟩
  · refine ⟨rfl, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> simp [stop_party]
  have n := n _ rfl
  refine ⟨rfl, fun j => ?_, fun j => ?_, fun j h => ?_, fun j ρ j' h => ?_⟩ <;> rw [after_party] <;> split_ifs with e <;>
    try subst e
  exacts [⟨n.me, n.roles⟩, ⟨rfl, rfl⟩, by rw [n.stage]; omega, le_rfl, ⟨(n.sid h).1, (n.sid h).2.1⟩, ⟨rfl, rfl⟩,
    n.old ρ j' (Or.inl (by have := (g.got_lt j ρ j' h).1; omega)), rfl]

theorem dealt_later {st st₁ : PState G κ} (h1 : st₁.roles = st.roles) (h : ∀ ρ j, st.got ρ j ≠ none → st₁.got ρ j = st.got ρ j) :
    (∀ o, A.dealtTwoAtE₂ st = some o → A.dealtTwoAtE₂ st₁ = some o) ∧ (∀ o, A.dOneAtE₂ st = some o → A.dOneAtE₂ st₁ = some o) ∧
      ∀ o, A.dTwoAtE₁ st = some o → A.dTwoAtE₁ st₁ = some o := by
  unfold A.dealtTwoAtE₂ A.dOneAtE₂ A.dTwoAtE₁
  refine ⟨fun o e => ?_, fun o e => ?_, fun o e => ?_⟩ <;> rw [h1, h _ _ (fun e' => by rw [e'] at e; cases e)] <;> exact e
theorem Fits.earlier {r₁ : Run G κ Yb} (f : Fits c y r₁) (l : Later r r₁) : Fits c y r :=
  ⟨l.roles.symm.trans f.roles, fun i hi h => by
    rw [f.formed i hi (h.trans (l.stage i)), (l.keyed i h).1, (l.keyed i h).2], fun hc o e =>
    f.dealt (hc.trans (by rw [l.roles])) o (by rw [l.roles]; exact (dealt_later (l.me _).2 (l.got _)).1 o e)⟩
theorem piece_later {r₁ : Run G κ Yb} (l : Later r r₁) (h3 : 3 ≤ (r.party i).stage) (v : Plain G) {p : Party} {P : ModPair}
    (h : A.piece (r.party i) (valsAt F c (r.party i) v) p = some P) :
    A.piece (r₁.party i) (valsAt F c (r₁.party i) v) p = some P := by
  have hv : valsAt F c (r₁.party i) v = valsAt F c (r.party i) v := by
    unfold valsAt known; rw [(l.keyed i h3).1, (l.keyed i h3).2]
  obtain ⟨d1, d2, d3⟩ := dealt_later (l.me i).2 (l.got i)
  rw [hv]
  unfold A.piece A.pieceCAt A.dOneAtE₁ A.at' PState.letter PState.role PState.lacker at *
  rw [(l.me i).1, (l.me i).2]
  split_ifs at h ⊢
  · obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 h; rw [d3 d e]; rfl
  · obtain ⟨d, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o, e', rfl⟩ := Option.map_eq_some_iff.1 h
    rw [d2 d e, d1 o e']; rfl
  · exact h

theorem lacking_eq : lacking 0 = 2 ∧ lacking 1 = 1 ∧ lacking 2 = 0 := ⟨rfl, rfl, rfl⟩
/-- A false statement that passed stays so. -/
theorem false_later {r₁ : Run G κ Yb} (g : Good c T k r) (l : Later r r₁) (e : Extends T U) (hp : r.Passed c)
    (hh : ¬ HoldsIn F c T k r) : r₁.Passed c ∧ ¬ HoldsIn F c U k r₁ := by
  refine ⟨?_, fun h => hh ?_⟩
  · unfold Run.Passed at *; rw [l.roles]; dsimp only at hp ⊢
    split_ifs at hp ⊢ <;> exact hp.imp (fun h => ⟨h.1, h.2.trans_le (l.stage _)⟩) fun h => ⟨h.1, h.2.trans_le (l.stage _)⟩
  have hv : ∀ j p, 3 ≤ (r.party j).stage → (p ≠ c ∨ T (.vals k (r.party j).sid) ≠ none) →
      valuesIn F c U k r₁ j p = valuesIn F c T k r j p := fun j p h3 h => by
    unfold valuesIn valsAt known; rw [(l.keyed j h3).1, (l.keyed j h3).2]
    split_ifs with hc
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (h.resolve_left fun h => h hc); rw [e _ _ hw, hw]
    · rfl
  have h2 := g.got_some (r.roles 2) 2
  simp only [sendersAt, g.role, g.roles, Equiv.symm_apply_apply] at h2
  unfold HoldsIn at h ⊢; rw [l.roles] at h; dsimp only at h ⊢
  split_ifs at h ⊢ with h0 h1
  · rcases e₁ : (r.party (r.roles 2)).got 2 (r.roles 0) with _ | b
    · trivial
    have l2 := (g.got_lt _ _ _ (by rw [e₁]; simp)).1
    have l1 := (g.linked_of_got (i := r.roles 2) (by simp [h0]) (ρ := 2)
      (by rw [← roles_third (roles := r.roles) (by simp [h0]) 1 (by simp) (by simp [h0])]; exact h2 l2 _ (by simp))).2.1
    rw [← roles_third (roles := r.roles) (by simp [h0]) 1 (by simp) (by simp [h0])] at l1
    rwa [l.got _ _ _ (by rw [e₁]; simp), e₁, hv _ _ (by omega) (Or.inl (by simp [h0, lacking_eq])),
      hv _ _ (by omega) (Or.inl (by simp [h0, lacking_eq]))] at h
  · rcases e₁ : (r.party (r.roles 2)).got 2 (r.roles 1) with _ | b
    · trivial
    have l2 := (g.got_lt _ _ _ (by rw [e₁]; simp)).1
    have l1 := (g.linked_of_got (i := r.roles 2) (by simp [h1]) (ρ := 2)
      (by rw [← roles_third (roles := r.roles) (by simp [h1]) 0 (by simp) (by simp [h1])]; exact h2 l2 _ (by simp))).2.1
    rw [← roles_third (roles := r.roles) (by simp [h1]) 0 (by simp) (by simp [h1])] at l1
    rwa [l.got _ _ _ (by rw [e₁]; simp), e₁, hv _ _ (by omega) (Or.inl (by simp [h1, lacking_eq])),
      hv _ _ (by omega) (Or.inl (by simp [h1, lacking_eq]))] at h
  · have hc : c = r.roles 2 := ((cases₀ (Ne.symm h0)).resolve_left fun h => h1 h.1).1
    rcases e₁ : (r.party (r.roles 1)).got 3 (r.roles 2) with _ | b
    · trivial
    have l2 := (g.got_lt _ _ _ (by rw [e₁]; simp)).1
    obtain ⟨ρ, -, h3⟩ := g.got_third (Ne.symm h1) l2
    have l1 := g.linked_of_got (Ne.symm h1) h3
    rw [← roles_third (roles := r.roles) (Ne.symm h1) 0 (by simp) (by simp [hc])] at l1
    have hd := g.drawn (r.roles 0) (by omega) (Or.inl (by simp))
    rwa [l.got _ _ _ (by rw [e₁]; simp), e₁, hv _ _ (by omega) (Or.inr hd), hv _ _ (by omega) (Or.inr hd),
      hv _ _ (by omega) (Or.inl (by simp [hc, lacking_eq]))] at h

end Nunatak.Engine.Keygen.Couple
