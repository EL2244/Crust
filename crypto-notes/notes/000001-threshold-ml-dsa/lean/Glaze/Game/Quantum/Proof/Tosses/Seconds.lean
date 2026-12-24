import Glaze.Game.Quantum.Proof.Tosses.SecondsCells
/-! # A second opening of an honest fingerprint is a collision -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
namespace Second
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks
open Common.Hop.Moment (rest chance_box)
open scoped ENNReal
variable {P : Plan} {Z β : Type} {V : Z → Type}

/-! ## The flag shows two equal fingerprints in the log -/
def watched : Hash P ⊕ P.S × P.Id → Bool | .inl (.commit ..) | .inr _ => true | _ => false
def mark : (z : Hash P ⊕ P.S × P.Id) → Cells P z → P.Fp | .inl (.commit ..), y | .inr _, y => y.1 | .inl (.toss ..), _ | .inl (.crs _), _ => default
/-- Each late commitment is in the log, and the flag comes with two equal marks. -/
def Logs (z : State P × Prop) (L : Seen (Cells P)) : Prop :=
  (∀ a c o, z.1.vowed a = some (c, o) → a.2 ∈ P.late a.1 → ⟨.inr a, c⟩ ∈ L) ∧ (z.2 → ¬ Apart mark L)
theorem leaves_log {E : β → Prop} (w : Z → Bool) {p : Prog Z V β} (h : Leaves E p) (L : Seen V) :
    Leaves (fun r => E r.1 ∧ ∀ a ∈ L, a ∈ r.2) (p.serve (logger w) L) := by
  induction p generalizing L with
  | ret a => exact ⟨h, fun _ => id⟩
  | draw q k ih => exact fun b => ih b (h b) L
  | ask z k ih => exact fun y => leaves_imp (ih y (h y) _) fun r u => ⟨u.1, fun a m => u.2 a (by dsimp only; split_ifs <;> simp [m])⟩
theorem apart_less {L L' : Seen (Cells P)} (sub : ∀ a ∈ L, a ∈ L') (h : ¬ Apart mark L) : ¬ Apart mark L' :=
  fun u => h fun a ha b hb => u a (sub a ha) b (sub b hb)
theorem leaves_twice (z : State P) (s r) : ∀ (l : List P.Id) (L : Seen (Cells P)),
    (∀ a c o, z.vowed a = some (c, o) → a.2 ∈ P.late a.1 → ⟨.inr a, c⟩ ∈ L) →
    Leaves (fun y => (y.1 → ¬ Apart mark y.2) ∧ ∀ a ∈ L, a ∈ y.2) ((twice (src P) z s r l).serve (logger watched) L)
  | [], _, _ => ⟨False.elim, fun _ => id⟩
  | j :: l, L, h => by
    unfold twice
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r'⟩
    iterate 2 exact leaves_twice z s r l L h
    dsimp only
    split_ifs with u
    swap; · exact leaves_twice z s r l L h
    intro y
    show Leaves _ (((y.1 = c.1 ∨ ·) <$> twice (src P) z s r l).serve (logger watched) (⟨.inl (.commit s j (r j)), y⟩ :: L))
    rw [serve_map]
    refine leaves_bind (leaves_twice z s r l _ fun a c o v w => List.mem_cons_of_mem _ (h a c o v w)) fun y' k =>
      And.intro (fun b => b.elim (fun b A => ?_) k.1) fun a m => k.2 a (List.mem_cons_of_mem _ m)
    exact absurd (A _ (k.2 _ List.mem_cons_self) _ (k.2 _ (List.mem_cons_of_mem _ (h _ _ _ e u.1))) b) (by simp)
theorem logs_step (x : Call P) (z : State P × Prop) (L) (i : Logs z L) :
    Leaves (fun r => Logs r.1.2 r.2) ((celled x z).serve (logger watched) L) := by
  have one (x : Call P) (hx : ∀ s j, x = .commit s j → ¬ (z.1.vowed (s, j) = none ∧ j ∈ P.late s)) (b : Prop) (L') (i : Logs (z.1, b) L') :
      Leaves (fun r => Logs r.1.2 r.2) (((fun y => (y.1, y.2, b)) <$> veiled (src P) x z.1).serve (logger watched) L') := by
    rw [serve_map]
    refine leaves_bind (leaves_log watched (kept_veiled _ x z.1 hx) L') fun r k =>
      And.intro (fun a c o v w => ?_) fun v => apart_less k.2 (i.2 v)
    obtain ⟨o', v'⟩ := k.1.late a c o v w
    exact k.2 _ (i.1 a c o' v' w)
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact one (.G x) nofun _ L i
  · rw [celled]
    split_ifs with c
    swap; · exact one (.commit s j) (by rintro _ _ ⟨⟩; exact c) _ L i
    refine fun y => And.intro (fun a c' o v w => ?_) fun v => apart_less (fun _ => List.mem_cons_of_mem _) (i.2 v)
    by_cases e : a = (s, j)
    · subst e
      simp only [update_self, Option.some.injEq, Prod.mk.injEq] at v
      exact v.1 ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (i.1 a c' o ((update_of_ne e ..).symm.trans v) w)
  · exact one (.reveal s j k) nofun _ L i
  · show Leaves _ ((twice (src P) z.1 s r _ >>= _).serve _ L)
    rw [serve_seq]
    exact leaves_bind (leaves_twice z.1 s r _ L i.1) fun y u => one (.read s k r) nofun _ _
      ⟨fun a c o v w => u.2 _ (i.1 a c o v w), fun v => v.elim (fun v => apart_less u.2 (i.2 v)) u.1⟩

/-! ## Counts -/
variable {o : Hash P ⊕ P.S × P.Id → Bool}
theorem answer_src (z : State P) (x : Hash P) : (∃ y, answer (src P) z x = pure y) ∨ answer (src P) z x = .ask (.inl x) .ret := by
  cases x <;> simp only [answer]
  · cases z.com _; exacts [.inr rfl, .inl ⟨_, rfl⟩]
  · cases z.toss _; exacts [.inr rfl, .inl ⟨_, rfl⟩]
  · cases z.crs _; exacts [.inr rfl, .inl ⟨_, rfl⟩]
theorem calls_answer (z : State P) (x : Hash P) : Law.Calls o (answer (src P) z x) 1 := by
  rcases answer_src z x with ⟨y, e⟩ | e <;> rw [e]
  exacts [trivial, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem calls_total (z : State P) (s k r) : ∀ l m, Law.Calls o (total (src P) z s k r l m) l.length
  | [], _ => trivial
  | j :: l, m => calls_le (calls_answer z (.commit s j (r j))) (fun _ => calls_ite (calls_total z s k r l _) trivial) (by simp [add_comm])
theorem calls_twice (z : State P) (s r) : ∀ l, Law.Calls o (twice (src P) z s r l) l.length
  | [] => trivial
  | j :: l => by
    have ih := calls_twice z s r l
    have up := Law.calls_mono ih (Nat.le_succ _)
    unfold twice
    rcases z.vowed (s, j) with _ | ⟨c, _ | r'⟩
    iterate 2 exact up
    exact calls_ite (calls_le (n := 1) ⟨Bool.toNat_le _, fun _ => trivial⟩ (fun _ => Law.calls_map.2 ih) (by simp [add_comm])) up
theorem calls_expand (z : State P) (s m) : Law.Calls o (expand (src P) z s m) 2 :=
  by
  unfold expand
  exact calls_add (n := 1) (m := 1) (calls_answer z (.toss s m)) fun _ => calls_ite (Law.calls_map.2 (calls_answer z (.crs m))) (calls_pure _)
theorem calls_celled (x : Call P) (z : State P × Prop) : Law.Calls o (celled x z) (2 * (P.N + 1)) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_answer z.1 x) (by omega)))
  · refine calls_ite ⟨(Bool.toNat_le _).trans (by omega), fun _ => trivial⟩ (Law.calls_map.2 ?_)
    simp only [veiled, host]
    rcases z.1.vowed (s, j) with _ | c
    swap; · trivial
    refine calls_ite (Law.calls_mono (n := 1) (fun x _ r _ => ?_) (by omega)) fun _ _ => trivial
    show Law.Calls o (answer (src P) z.1 (.commit s j r) >>= _) (1 + 0)
    exact calls_add (calls_answer z.1 (.commit s j r)) fun _ => trivial
  · refine Law.calls_map.2 ?_
    simp only [veiled]
    rcases z.1.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [trivial, fun _ _ _ _ => trivial, trivial]
  · have few : ((P.who s).sort (· ≤ ·)).length ≤ P.N := by rw [length_sort]; exact P.few s
    refine calls_le (calls_twice z.1 s r _) (m := ((P.who s).sort (· ≤ ·)).length + 2)
      (fun _ => Law.calls_map.2 (Law.calls_map.2 (calls_add (calls_total z.1 s k r _ 0) fun y => ?_))) (by omega)
    rcases y with _ | m
    · trivial
    rcases z.1.done s with _ | ⟨k', v⟩
    exacts [Law.calls_map.2 (calls_expand ..), calls_ite trivial (Law.calls_map.2 (calls_expand ..))]
theorem spread (s : State P × Prop) (ok) : Spread (Hop.box (cellLaw P) s celled ok) watched mark (1 / Fintype.card P.Fp) := by
  have one (d : P.Fp) : (Common.unif (P.Fp × P.W)).toOuterMeasure {y | y.1 = d} ≤ .ofReal (1 / Fintype.card P.Fp) := by
    rw [← mean_ind, mean_unif_prod]
    simp only [mean_const]
    rw [mean_ind_eq, unif_apply, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
  rintro ((_ | _ | _) | _) z' y' w _ _
  exacts [one _, absurd w (by simp [watched]), absurd w (by simp [watched]), one _]
theorem clash {B : Caller (Call.Ans P)} {v : Gains} {n : ℕ} (b : v.Bounds isG B) (few : Sends isG B n) :
    (Hop.box (cellLaw P) (.init P, False) celled (·.2)).chance B ≤ v.collide 1 (2 * (P.N + 1) * (n + 2)) (1 / Fintype.card P.Fp) := by
  refine collide_le (cellLaw P) (pure ((), (State.init P, False))) celled B watched isG (fun b s => pure (b && decide s.2)) mark Logs ?_ (fun x z L hx i => ?_)
    (fun x z L _ i => logs_step x z L i) (fun a z L i => ?_) v 1 _ _ (by positivity) (fun x z hx => ?_) b (spread (.init P, False) (·.2)) ?_
  · exact And.intro (fun _ _ _ h => nomatch h) False.elim
  · rcases x with x | _ | _ | _
    · exact leaves_bind (P := fun r => r.2 = z.1) (leaves_map _ fun _ => rfl) fun r e => by
        show Logs (r.2, z.2) L
        rw [e]; exact i
    all_goals cases hx
  · intro (w : (a && decide z.2) = true)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at w; exact i.2 w.2
  · rcases x with x | _ | _ | _
    · refine ⟨lower (answer (src P) z.1 x), ?_, fun _ => weigh_plain ?_⟩
      · show lower (_ <$> _ <$> _) = _
        rw [Functor.map_map]; exact Common.via_map ..
      · rcases answer_src z.1 x with ⟨y, e⟩ | e <;> rw [e]
        exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
    all_goals cases hx
  · refine (owns _ _ _ _ _ _ _ _ _ isG _ B n few).1 (fun _ => True) _ ⟨fun _ => trivial, fun x z _ _ => ?_, fun _ _ _ => trivial⟩
    have := calls_via (k := 1) (c' := onSide watched) (calls_celled (o := watched) x z) (R' := Two Nothing (Cells P))
      (r := fun z => call (R := Two Nothing (Cells P)) (.inr z)) fun z => ⟨by simp, fun _ => trivial⟩
    rw [one_mul] at this
    exact spends_of this (leaves_true _)
end Second
theorem seconds : Seconds := by
  intro P _ _ B v n b few
  have h₁ := Second.unflagged (direct P) (hashLaw P) B
  have h₂ := Second.split (hashLaw P) (MoulinUnaided.EngineWire.Tosses.State.init P, False) (flagged (direct P)) (·.2) B
  have h₃ := (Second.to_cells B).trans (Second.clash b few)
  rw [game₁, game₂]
  exact h₁.trans (h₂.trans (add_le_add le_rfl h₃))
end Glaze.Game.Quantum.Tossing
