import Graupel.Proof.Top.OutKeys
import Graupel.Witness.Resharing.Count
/-! # Graupel across resharing: a coordinator of the signing game, run at a committee of the line

The machines of one committee that hold shares behave as the parties of the signing game. So what a coordinator gets
in that game, it gets from these machines. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
open Graupel.Proof.Text (map_twice then_map)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT}
  {g : (z : Oracles) → z.Ans} {α β : Type}

theorem step_lowered (k : Party → Key) (st : State E) (r x) :
    step (lowered k st) r x = (fun y => (y.1, lowered k y.2)) <$> step st (r + 1) x := by
  obtain ⟨p, run, batch⟩ := st
  have put (y : Run E) : (fun n => update run (r + 1) y (n + 1)) = update (fun n => run (n + 1)) r y := funext fun n => by
    simp only [update_apply, Nat.add_right_cancel_iff]
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Code E (Output × State E)}
      (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) := (congrArg _ (funext h)).trans (then_map ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Output × State E}
      (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q := (congrArg (· <$> q) (funext h)).trans (map_twice ..).symm
  have cond {f : Output × State E → Output × State E} {c : Prop} {_ : Decidable c} {a b a' b' : Code E (Output × State E)}
      (h : a' = f <$> a) (h' : b' = f <$> b) : ite c a' b' = f <$> ite c a b := by split_ifs <;> assumption
  have e₀ : coins (E := E) { p with keys := k } = coins p := rfl
  have e₁ : commitW (E := E) { p with keys := k } = commitW p := by
    unfold commitW
    rw [e₀, show pad (E := E) { p with keys := k } = pad p from rfl, show phaseShare { p with keys := k } = phaseShare p from rfl]
  have e₂ : gated (E := E) { p with keys := k } = gated p := rfl
  have e₃ : shareValue (E := E) { p with keys := k } = shareValue p := rfl
  have e₄ : shareResponse (E := E) { p with keys := k } = shareResponse p := rfl
  unfold step lowered State.put State.store
  dsimp only
  rw [e₀, e₁, e₂, e₃, e₄]
  simp only [← put]
  split
  all_goals repeat' first | refine cond ?_ ?_ | refine bind fun _ => ?_ | exact map fun _ => rfl | split | rfl

/-! ## Coordinators that talk to the signers alone -/
variable {c : L.Place} {S : Finset Party}
/-- The program sends n messages at most, all to parties of S, and its requests name the committee. -/
def Tame {F : Primitives E} {T N : ℕ} (S : Finset Party) : Graupel.Control.Player F T N α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Tame S (k b) n
  | .ask (.oracle _) k, n => ∀ y, Tame S (k y) n
  | .ask (.step j _ x) k, n => j ∈ S ∧ (∀ r, x = .inl (.sign r) → r.share.com = Graupel.committee T N) ∧ 0 < n ∧
      ∀ y, Tame S (k y) (n - 1)
  | .ask _ _, _ => False
section
variable {F : Primitives E} {T N n m : ℕ} {p : Graupel.Control.Player F T N α}
theorem Tame.more (h : Tame S p n) (le : n ≤ m) : Tame S p m := by
  induction p generalizing n m with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (h b) le
  | ask x _ ih => cases x with
    | oracle => exact fun y => ih y (h y) le
    | step => exact ⟨h.1, h.2.1, h.2.2.1.trans_le le, fun y => ih y (h.2.2.2 y) (by omega)⟩
    | corrupt | ideal => exact h
theorem Tame.bind {f : α → Graupel.Control.Player F T N β} (h : Tame S p n) (h' : ∀ a, Tame S (f a) m) : Tame S (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (h' a).more (Nat.le_add_left ..)
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => cases x with
    | oracle => exact fun y => ih y (h y)
    | step => exact ⟨h.1, h.2.1, h.2.2.1.trans_le (Nat.le_add_right ..), fun y => (ih y (h.2.2.2 y)).more (by have := h.2.2.1; omega)⟩
    | corrupt | ideal => exact h
theorem tame_asks (p : Prog Oracle Oracle.Ans α) : Tame S (asks F T N p) 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem tame_round {run x} (h : ∀ r, x = .inl (.sign r) → r.share.com = Graupel.committee T N) :
    Tame S (Graupel.Control.round F T N run x S.toList) 128 := by
  have all (l : List Party) (sub : ∀ j ∈ l, j ∈ S) : Tame S (Graupel.Control.round F T N run x l) l.length := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ⟨sub j (.head _), h, Nat.succ_pos _, fun _ => Tame.bind (p := Graupel.Control.round F T N run x l) (m := 0)
        (ih fun i m => sub i (.tail _ m)) fun _ => trivial⟩
  exact (all _ fun _ => mem_toList.1).more (by simpa using card_le_univ S)
theorem tame_first (pk t I msg) : Tame t.signers (Live.firstRounds F T N pk t I msg) 768 := by
  have prep : Tame t.signers (prepare F T N t) (128 + (128 + (128 + (128 + 0)))) :=
    (tame_round (by rintro _ ⟨⟩)).bind fun _ => (tame_round (by rintro _ ⟨⟩)).bind fun _ => (tame_round (by rintro _ ⟨⟩)).bind fun _ =>
      (tame_round (by rintro _ ⟨⟩)).bind fun _ => trivial
  have req : Tame t.signers (requested F T N pk t I msg t.signers.toList) (512 + (128 + 0)) :=
    prep.bind fun _ => (tame_round (by rintro _ ⟨⟩; rfl)).bind fun _ => trivial
  exact Tame.bind (m := 0 + (0 + (0 + (128 + 0)))) req fun _ => (tame_asks _).bind fun _ => (tame_asks _).bind fun _ =>
    (tame_asks _).bind fun _ => (tame_round (by rintro _ ⟨⟩)).bind fun _ => trivial
theorem tame_last (pk t r) : Tame t.signers (Live.lastRound F T N pk t r) 128 :=
  Tame.bind (m := 0) (tame_round (by rintro _ ⟨⟩)) fun _ => tame_asks _
end

/-! ## The two games, side by side -/
/-- The parties of S in the signing game v are the machines of committee c in the game w, and n more steps fit. -/
structure Beside (c : L.Place) (S : Finset Party) (n : ℕ) (v : Graupel.Control.Conf F.base (L.t c) (L.n c)) (w : Conf F) : Prop where
  state : ∀ j ∈ S, ∃ st, (w.state (c, j)).1.held = some st ∧ v.state j = lowered (w.state (c, j)).2.1.held st ∧
    (w.state (c, j)).1.seat = (c, j) ∧ (w.state (c, j)).1.table = st.secrets.table ∧ st.secrets.T = L.t c ∧ st.secrets.N = L.n c
  clean : ∀ j ∈ S, ¬ v.log.Corrupt j ∧ ¬ w.log.Corrupt (c, j)
  started : ∀ j ∈ S, ∀ run, (∃ x, v.log.Started j run x) ↔ ∃ x, w.log.Started (c, j) (run + 1) x
  short : v.log.events.length + n < 2 ^ 30 ∧ (taken w.log).length + n < 2 ^ 30
  pub : v.log.pub = w.log.pub.1
theorem action_raised {core : Core E L} {j : Party} {p : Secrets} {x} (seat : core.seat = (c, j)) (table : core.table = p.table)
    (eT : p.T = L.t c) (eN : p.N = L.n c) (names : ∀ r, x = .inl (.sign r) → r.share.com = Graupel.committee (L.t c) (L.n c)) :
    action (CT := kem.CT) core (raised (kem := kem) c x) = (input p x).map .sign := by
  rcases x with (_ | _ | ⟨⟨key, com⟩, signers, msg, _ | ⟨rid, I⟩⟩ | _ | (_ | _)) | x
  case inr => cases x <;> rfl
  case inl.sign.inr =>
    obtain rfl : com = _ := names _ rfl
    unfold action raised input
    dsimp only
    rw [seat, table, eT, eN]
    by_cases e : key = p.table.pk
    · subst e
      rw [if_pos ⟨rfl, fun s z => by obtain ⟨i, -, rfl⟩ := mem_image.1 z; rfl⟩, if_pos rfl, image_image]
      exact congrArg (fun S => some (Action.sign (.sign S rid I msg))) image_id'
    · rw [if_neg fun u => e (congrArg (·.key) u.1), if_neg fun u => e (congrArg (·.key) u)]; rfl
  all_goals rfl
section
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {a : (z : Z) → V z} {a' : (z : Z') → V' z} {p : Prog Z V α}
theorem sure_of_serve {r : (z : Z) → σ → Prog Z' V' (V z × σ)} {s : σ} {P} (hr : ∀ z, May a' (r z s) (· = (a z, s)))
    (h : Sure a' (p.serve r s) P) : Sure a p fun x => P (x, s) := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b m => ih b (h b m)
  | ask z k ih => obtain ⟨_, rfl, u⟩ := Live.May.meets (hr z) ((sure_bind (p := r z s)).1 h); exact ih _ u
theorem sure_of_via {r : (z : Z) → Prog Z' V' (V z)} {P} (hr : ∀ z, May a' (r z) (· = a z)) (h : Sure a' (p.via r) P) : Sure a p P := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b m => ih b (h b m)
  | ask z k ih => obtain ⟨_, rfl, u⟩ := Live.May.meets (hr z) ((sure_bind (p := r z)).1 h); exact ih _ u
end
theorem started_iff {τ : Types} {O : Type} {RO : O → Type} {X : Scheme τ O RO} {w : Log X} {i j run run' x o n} :
    (∃ t, (w.add (.step j run x o n)).Started i run' t) ↔ (∃ t, w.Started i run' t) ∨ i = j ∧ run' = run ∧ x.isLeft := by
  refine ⟨fun ⟨t, o', n', e⟩ => ?_, fun h => ?_⟩
  · rcases List.mem_cons.1 e with e | e
    · cases e; exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨t, o', n', e⟩
  · rcases h with ⟨t, o', n', e⟩ | ⟨rfl, rfl, l⟩
    · exact ⟨t, o', n', .tail _ e⟩
    · obtain ⟨t, rfl⟩ := Sum.isLeft_iff.1 l; exact ⟨t, o, n, .head _⟩
theorem left_raised (x) : (raised (kem := kem) c x).isLeft = x.isLeft := by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
variable {n : ℕ} {v : Graupel.Control.Conf F.base (L.t c) (L.n c)} {w : Conf F}
theorem Beside.less {m} (b : Beside c S n v w) (le : m ≤ n) : Beside c S m v w :=
  ⟨b.state, b.clean, b.started, by have := b.short; omega, b.pub⟩
theorem answer_refused {i run x} (no : ¬ (x.isLeft → ∀ t, ¬ w.log.Started i run t)) :
    (model F).answer (.step i run x) w = pure (none, w) := by rw [Model.answer, if_neg fun u => no u.2.2]
/-- One step at a signer, in both games. -/
theorem Beside.step (b : Beside c S (n + 1) v w) {j run x Q} (m : j ∈ S)
    (names : ∀ r, x = .inl (.sign r) → r.share.com = Graupel.committee (L.t c) (L.n c))
    (h : Sure (inner g) ((Graupel.model F.base (L.t c) (L.n c)).answer (.step j run x) v) Q) :
    Sure g ((model F).answer (.step (c, j) (run + 1) (raised c x)) w) fun r => ∃ v', Beside c S n v' r.2 ∧
      Q (r.1.map fun y => let o := y.1.elim id fun _ => Output.refused; (o, Graupel.notes o), v') := by
  have short := b.short
  by_cases new : x.isLeft → ∀ t, ¬ v.log.Started j run t
  swap
  · rw [Model.answer, if_neg fun u => new u.2.2] at h
    refine (answer_refused fun u => new fun l t s => let ⟨t', s'⟩ := (b.started j m run).1 ⟨t, s⟩
      u ((left_raised x).trans l) t' s').symm ▸ ?_
    exact ⟨v, b.less (Nat.le_succ _), h⟩
  rw [Model.answer, if_pos ⟨(b.clean j m).1, Graupel.Control.allows_short (by omega) .., new⟩] at h
  have h := sure_of_serve (a := fun | .inl z => inner g z | .inr e => e.elim)
    (by rintro (_ | e); exacts [rfl, e.elim]) (sure_bind.1 (h () ((PMF.mem_support_pure_iff ..).2 rfl)))
  unfold Graupel.scheme onOracles at h
  replace h := sure_of_via (a := inner g) (fun _ => by exact rfl) h
  obtain ⟨st, held, state, seat, table, eT, eN⟩ := b.state j m
  have act := action_raised (kem := kem) (p := (lowered (w.state (c, j)).2.1.held st).secrets) seat table eT eN names
  rw [state] at h
  refine Sure.mono (answer_stepAt (Q := fun z => ∃ o st', z.1.elim id (fun _ => Output.refused) = o ∧
    z.2 = ({ (w.state (c, j)).1 with held := some st' }, (w.state (c, j)).2) ∧ st'.secrets = st.secrets ∧
    Q (some (o, Graupel.notes o), ⟨v.log.add (.step j run x o (Graupel.notes o)),
      @update _ _ (fun a b => propDecidable (a = b)) v.state j (lowered (w.state (c, j)).2.1.held st'), v.shared⟩)) ⟨(b.clean j m).2, allows_any (by omega) .., fun l t s =>
      let ⟨t', s'⟩ := (b.started j m run).2 ⟨t, s⟩; new ((left_raised x).symm.trans l) t' s'⟩ ?_) ?_
  · cases e : input (lowered (w.state (c, j)).2.1.held st).secrets x with
    | none =>
      rw [e] at act h
      unfold DoesAt
      simp only [Core.step, act, Option.map_none]
      exact ⟨_, st, rfl, by rw [← held], rfl, h⟩
    | some x' =>
      rw [e] at act h
      have h := sure_of_via (a := answers F.base (inner g) (w.state (c, j)).2.1.held) (by rintro (_ | _ | _) <;> exact rfl)
        (sure_map.1 h)
      rw [step_lowered] at h
      have keeps : Sure (answers F.base (inner g) (w.state (c, j)).2.1.held) (Graupel.step st (run + 1) x')
          fun y => y.2.secrets = st.secrets :=
        (Out.step_keys st.secrets.keys st.secrets st.run st.batch (run + 1) x').symm ▸ sure_map.2 (sure_all _ fun _ => rfl)
      exact Sure.mono (does_sign held act ((sure_map.1 h).and keeps)) fun z ⟨y, u, e₁, e₂⟩ => ⟨y.1, y.2, by rw [e₁]; rfl, e₂, u.2, u.1⟩
  rintro ⟨y, w'⟩ ⟨o, ⟨_, st', rfl, new', same, q⟩, said, log, rest⟩
  dsimp only at new' said log rest q ⊢
  obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 said
  refine ⟨_, ⟨fun i mi => ?_, fun i mi => ?_, fun i mi run' => ?_, ?_, by rw [log]; exact b.pub⟩, q⟩
  · by_cases e : i = j
    · subst e
      rw [new']
      exact ⟨st', rfl, dif_pos rfl, seat, same ▸ table, same ▸ eT, same ▸ eN⟩
    · rw [rest _ fun u => e (congrArg Prod.snd u)]
      exact (b.state i mi).imp fun _ u => ⟨u.1, (dif_neg e).trans u.2.1, u.2.2⟩
  · rw [log]
    exact ⟨Graupel.Control.corrupt_add.not.2 (b.clean i mi).1, corrupt_add.not.2 (b.clean i mi).2⟩
  · rw [log]
    refine started_iff.trans (Iff.trans ?_ started_iff.symm)
    rw [b.started i mi run']
    simp only [Prod.mk.injEq, true_and, Nat.add_right_cancel_iff]
    exact or_congr_right (and_congr_right fun _ => and_congr_right fun _ => (left_raised x).symm ▸ .rfl)
  · have := (congrArg (taken · |>.length) log).trans (taken_add ..)
    exact ⟨(show v.log.events.length + 1 + n < _ by omega), by omega⟩
/-- What a coordinator gets in the signing game, it gets from the machines of committee c. -/
theorem plays_carried {p : Graupel.Control.Player F.base (L.t c) (L.n c) α} {m P} (tame : Tame S p n) (b : Beside c S (n + m) v w)
    (h : Graupel.Control.Plays (inner g) p v P) : Plays g (carried F c p) w fun r => ∃ v', Beside c S m v' r.2 ∧ P (r.1, v') := by
  induction p generalizing v w n with
  | ret => exact ⟨v, b.less (Nat.le_add_left ..), h⟩
  | draw _ _ ih => exact fun x mx => ih x (tame x) b (h x mx)
  | ask x k ih => cases x with
    | oracle z => exact ih _ (tame _) b h
    | corrupt | ideal => exact tame.elim
    | step j run x =>
      obtain ⟨mj, names, pos, tame⟩ := tame
      refine Sure.bind (Beside.step (n := n - 1 + m) (b.less (by omega)) mj names ((sure_bind (p := Model.answer _ _ v)).1 h)) ?_
      rintro r ⟨v', b', u⟩
      exact ih _ (tame _) b' u
end Graupel.Reshare.Control
