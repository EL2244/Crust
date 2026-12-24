import SeedEngine.Proof.Game.MidPlainFrame
/-! The answers of the helper to calls that draw nothing. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Plain

variable {V : Vault G} {Tp : Tape G}

theorem lift_pure {β : Type} (a : β) : lift (pure a : Prog G.Hash (Hash.Ans G) β) = pure a := rfl

theorem inner_adv_pure {c : G.Adv} {a : Adv.Ans G c} {F : G.Func} (e : adversary M c V.F = pure (a, F))
    (hf : Fair M V (.inl (.inr c))) :
    inner X M true (.inl (.inr c)) (V, Tp) = .pure (a, { V with F := F }, Tp) := by
  have : vault X M true (.inl (.inr c)) V = pure (a, { V with F := F }) := by
    unfold vault vault₀
    simp only [e, lift_pure, hf, not_true, or_false]
    rfl
  unfold inner under
  simp only [this]
  exact PMF.pure_map _ _

theorem inner_usr_pure {c : G.User} {a : User.Ans G c} {F : G.Func} (hc : ∀ i, c ≠ .draw i) (e : user X c V.F = pure (a, F))
    (hp : ∀ rid, (V.pin rid).or ((F.records rid).map fun B => (M B.req.prog).rest (F.streams B.req.prog rid)) = V.pin rid) :
    inner X M true (.inl (.inl c)) (V, Tp) = .pure (a, { V with F := F }, Tp) := by
  have hp' : (fun rid => (V.pin rid).or ((F.records rid).map fun B => (M B.req.prog).rest (F.streams B.req.prog rid))) = V.pin := funext hp
  have : vault X M true (.inl (.inl c)) V = pure (a, { V with F := F }) := by
    cases c with
    | draw i => exact absurd rfl (hc i)
    | _ =>
      unfold vault vault₀
      simp only [e, lift_pure, Fair, not_true, or_false]
      show Prog.ret _ = Prog.ret _
      simp only [hp']
  unfold inner under
  simp only [this]
  exact PMF.pure_map _ _

/-- The pins stay if the records stay. -/
theorem pins (hs : Inv X M m Γ pend) {F : G.Func} (e : F.records = m.2.1.F.records) (rid : G.Dg) :
    (m.2.1.pin rid).or ((F.records rid).map fun B => (M B.req.prog).rest (F.streams B.req.prog rid)) = m.2.1.pin rid := by
  rw [e]
  cases hB : m.2.1.F.records rid with
  | none => simp
  | some B =>
    obtain ⟨T, -, hn⟩ := hs.name rid B hB
    rw [hn.pin]; rfl

theorem law_adv {β : Type} (c : G.Adv) (k : Adv.Ans G c → Plays G β) (s : Vault G × Tape G) :
    lawWith (inner X M true) (adv c >>= k) s =
      (inner X M true (.inl (.inr c)) s).bind fun r => lawWith (inner X M true) (k r.1) r.2 := rfl

theorem law_usr {β : Type} (c : G.User) (k : User.Ans G c → Plays G β) (s : Vault G × Tape G) :
    lawWith (inner X M true) (usr c >>= k) s =
      (inner X M true (.inl (.inl c)) s).bind fun r => lawWith (inner X M true) (k r.1) r.2 := rfl

theorem mid_eq (c : G.Call) (m : Mid G) : mid X M true c m = onInner X M (front₀ X M c m.1) m.2 := rfl

/-- A call of honest parties that the simulator does not see. -/
theorem onInner_usr {β : Type} (c : G.User) (f : User.Ans G c → β) (s : G.Sim) (t : Vault G × Tape G) :
    onInner X M ((fun a => (f a, s)) <$> usr c) t = (inner X M true (.inl (.inl c)) t).map fun r => (f r.1, s, r.2) := by
  unfold onInner
  show PMF.map _ ((inner X M true (.inl (.inl c)) t).bind fun r => PMF.pure ((f r.1, s), r.2)) = _
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rfl

theorem onInner_adv {β : Type} (c : G.Adv) (f : Adv.Ans G c → β × G.Sim) (t : Vault G × Tape G) :
    onInner X M (f <$> adv c) t = (inner X M true (.inl (.inr c)) t).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  unfold onInner
  show PMF.map _ ((inner X M true (.inl (.inr c)) t).bind fun r => PMF.pure (f r.1, r.2)) = _
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rfl

/-- The functionality lets a run fail. -/
theorem judge_none (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hr : m.1.runs i n ≠ .over) :
    adversary M (.judge i n none) m.2.1.F = pure ((), { m.2.1.F with stand := put m.2.1.F.stand i n .over }) := by
  obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh
  have := k.state
  unfold adversary
  rcases e : m.1.runs i n with _ | c | c | _
  · rw [e] at this; exact this.elim
  · rw [e] at this; simp only [this.2.2]
  · rw [e] at this; simp only [this.2.2]
  · exact absurd e hr

theorem fails_law (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hr : m.1.runs i n ≠ .over) :
    lawWith (inner X M true) (plain (fails m.1 i n)) m.2 = .pure ({ m.1 with runs := put m.1.runs i n .over },
      { m.2.1 with F := { m.2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2) := by
  show (inner X M true (.inl (.inr (.judge i n none))) (m.2.1, m.2.2)).bind _ = _
  rw [inner_adv_pure (judge_none hs hh hr) trivial, PMF.pure_bind]
  rfl

end Plain

end SeedEngine.Proof.Game
