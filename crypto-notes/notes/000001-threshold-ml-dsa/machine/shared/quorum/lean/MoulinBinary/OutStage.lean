import MoulinBinary.Join
import MoulinBinary.OutStmt
import Coordinator.JRun
/-! The stage with parties on machines against the stage on the program. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
open E2E (upd)
variable {τ : Type} {O : Oracle} {R : Coordinator} {J : τ → Prop} {sv sv' : τ → Nat → Bytes → Orc (Bytes × τ × Bool)} {n : Nat} {hon : Nat → Prop}
  {x : Runner} {st st' : Stage τ → Move → Orc ((Option E2E.Y × Stage τ) × Stage τ)}

/-- The player stops after a fault. -/
def halt : Player τ → Player τ
  | .ret a => .ret a
  | .ask m k => .ask m fun a => if a.2.flag then .ret [] else halt (k a)
  | .coin d k => .coin d fun b => halt (k b)
theorem budget_halt {c : Move → Nat} {P : Player τ} {q : Nat} (h : P.Budget c q) : (halt P).Budget c q := by
  induction P generalizing q with
  | ret o => trivial
  | ask m k ih =>
    refine ⟨h.1, fun a => ?_⟩
    dsimp only
    split
    · trivial
    · exact ih a (h.2 a)
  | coin d k ih => exact fun b hb => ih b (h b hb)
/-- T ends as the events t, unless these hold a fault. -/
def Like (O : Oracle) (T : Orc Events) (t : Events) : Prop := wrong t ∨ ∃ u, Gives O T u ∧ heard u = heard t ∧ stored u = stored t ∧ wrong u = wrong t
/-- The entry p keeps strings short, and x runs it as its text. -/
def Mimic (O : Oracle) (x : Runner) (p : Lang.Proc) : Prop := (Tidy fun _ => p) ∧ ∀ (z : Store) a b c d,
  (∀ v ∈ [z.1, z.2, a, b, c, d], Upto (2 ^ 32) v) → Like O (x p [z.1, z.2, a, b, c, d]) (trace O p [z.1, z.2, a, b, c, d])
/-- The strings of the stage are short. -/
def Trim (J : τ → Prop) (s : Stage τ) : Prop :=
  J s.side ∧ (Upto (2 ^ 31) s.phaseCoord.1 ∧ Upto (2 ^ 31) s.phaseCoord.2) ∧ ∀ k, ∀ a ∈ s.queue k, Upto (2 ^ 31) a.tail
theorem heard_upto {l : Events} {k : Nat} (h : ∀ o ∈ replies l, Upto k o.1) : Upto k (heard l) := by
  unfold heard
  cases e : replies l with
  | nil => exact .nil
  | cons o r => exact h o (e ▸ List.mem_cons_self)
theorem kept_upto {l : Events} {k : Nat} {z : Store} (hz : Upto k z.1 ∧ Upto k z.2) (h : ∀ s, Ev.commit s ∈ l → Upto k s.1 ∧ Upto k s.2) :
    Upto k ((stored l).getD z).1 ∧ Upto k ((stored l).getD z).2 := by
  cases e : stored l with
  | none => exact hz
  | some s => exact h s (stored_mem e)
theorem six_upto {k : Nat} (hk : k ≤ 2 ^ 32) {z : Store} {a b c d : Bytes} (hz : Upto k z.1 ∧ Upto k z.2) (ha : Upto k a) (hb : Upto k b)
    (hc : Upto k c) (hd : Upto k d) : ∀ v ∈ [z.1, z.2, a, b, c, d], Upto (2 ^ 32) v := by
  simp only [List.forall_mem_cons]
  exact ⟨hz.1.mono hk, hz.2.mono hk, ha.mono hk, hb.mono hk, hc.mono hk, hd.mono hk, nofun⟩
theorem run_apes (O : Oracle) (x : Runner) (s : Stage τ) (p : Lang.Proc) (a b c d : Bytes) : ∃ r z f,
    Gives O (s.run p a b c d) (r, { s with phaseCoord := z, flag := s.flag || f }) ∧ (Mimic O x p → Upto (2 ^ 31) s.phaseCoord.1 ∧ Upto (2 ^ 31) s.phaseCoord.2 →
      Upto (2 ^ 31) a → Upto (2 ^ 31) b → Upto (2 ^ 31) c → Upto (2 ^ 31) d → (s.flag || f) = true ∨
        Gives O (s.run p a b c d x) (r, { s with phaseCoord := z, flag := s.flag || f }) ∧ Upto (2 ^ 31) r ∧ Upto (2 ^ 31) z.1 ∧ Upto (2 ^ 31) z.2) := by
  refine ⟨_, _, _, (events_gives O p _).map _, fun hp hs ha hb hc hd => ?_⟩
  obtain ⟨m1, m2⟩ := Tidy.marks hp.1 (O := O) (e := .make) ⟨by decide, Nat.le_refl _, by decide⟩ hs.1 hs.2 ha hb hc hd
  have e := marks_opened O p s.phaseCoord.1 s.phaseCoord.2 a b c d
  unfold marks at e
  rw [← replies_noLeak, e, replies_noLeak] at m2
  refine (hp.2 s.phaseCoord a b c d (six_upto (by decide) hs ha hb hc hd)).imp
    (fun f => by rw [decide_eq_true f, Bool.or_true]) fun ⟨u, g, e1, e2, e3⟩ => ⟨?_, heard_upto fun o m => (m2 o m).1, kept_upto hs fun z m => m1 z
      (List.mem_filter.1 (show _ ∈ noLeak _ from e ▸ List.mem_filter.2 ⟨m, rfl⟩)).1⟩
  have := g.map fun l => (heard l, ({ s with phaseCoord := (stored l).getD s.phaseCoord, flag := s.flag || decide (wrong l) } : Stage τ))
  rwa [e1, e2, e3] at this
theorem byte_of (h : Octets) (j : Nat) : h.nat.getD j 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : h.nat[j]? with
  | none => decide
  | some x => exact st_isBytes_nat h x (List.mem_of_getElem? e)
theorem tail_upto {k : Nat} {a : Bytes} (h : Upto k a) : Upto k a.tail :=
  ⟨Nat.le_trans (by rw [List.length_tail]; omega) h.1, fun x m => h.2 x (List.mem_of_mem_tail m)⟩
theorem queue_trim {q : Nat → List Bytes} (h : ∀ k, ∀ a ∈ q k, Upto (2 ^ 31) a.tail) {j : Nat} {v : List Bytes} (hv : ∀ a ∈ v, Upto (2 ^ 31) a.tail) :
    ∀ k, ∀ a ∈ upd q j v k, Upto (2 ^ 31) a.tail := fun k a m => by
  unfold upd at m
  split at m
  · exact hv a m
  · exact h k a m
theorem one_upto {a : Nat} (h : a < 256) : Upto (2 ^ 31) [a] := (Upto.cons h (Upto.nil (n := 0))).mono (by decide)
theorem calls_apes (hR : Mimic O x R.call) (h : Octets) : let f := fun (y : Runner) (s : Stage τ) k =>
      (s.run R.call [k, h.nat.getD (k + 1) 0] [] [] [] y).map fun c =>
        ({ c.2 with queue := upd s.queue k (s.queue k ++ [c.1].filter (· ≠ [])), flag := c.2.flag || c.1.head? = some 7 } : Stage τ)
    ∀ (l : List Nat) (s : Stage τ), (∀ k ∈ l, k < 256) → ∃ s', Gives O (l.foldlM (f Lang.Proc.events) s) s' ∧ (s.flag = true → s'.flag = true) ∧
      (Trim J s → s'.flag = true ∨ Gives O (l.foldlM (f x) s) s' ∧ Trim J s') := by
  intro F l
  induction l with
  | nil => exact fun s _ => ⟨s, rfl, id, fun y => .inr ⟨rfl, y⟩⟩
  | cons k l ih =>
    intro s b
    obtain ⟨r, z, f, g, t⟩ := run_apes O x s R.call [k, h.nat.getD (k + 1) 0] [] [] []
    obtain ⟨s', g', u, v⟩ := ih ⟨z, s.side, _, s.good, (s.flag || f) || _, s.told, s.full, s.lates⟩ fun j m => b j (List.mem_cons_of_mem _ m)
    refine ⟨s', (g.map _).bind g', fun e => u (by simp only [e, Bool.true_or]), fun y => ?_⟩
    refine (t hR y.2.1 ((Upto.cons (b k List.mem_cons_self) (Upto.cons (byte_of h _) (Upto.nil (n := 0)))).mono (by decide)) .nil .nil .nil).elim
      (fun e => .inl (u (by simp only [e, Bool.true_or]))) fun ⟨t0, t1, t2⟩ => (v ⟨y.1, t2, queue_trim y.2.2 fun a m => ?_⟩).imp_right
        fun e => ⟨(t0.map _).bind e.1, e.2⟩
    exact (List.mem_append.1 m).elim (y.2.2 k a) fun m => List.mem_singleton.1 (List.mem_filter.1 m).1 ▸ tail_upto t1
/-- sv answers as sv', unless sv' faults. -/
def Apes (O : Oracle) (J : τ → Prop) (sv sv' : τ → Nat → Bytes → Orc (Bytes × τ × Bool)) : Prop := ∀ x k a, ∃ r, Gives O (sv' x k a) r ∧
  (J x → Upto (2 ^ 31) a.tail → r.2.2 = true ∨ Gives O (sv x k a) r ∧ J r.2.1 ∧ Upto (2 ^ 31) r.1)
def Move.Brief (m : Move) : Prop := ∀ k a, m = .hand k a → a.length ≤ 2 ^ 31
/-- T moves from s as T', unless T' faults. -/
def Goes (O : Oracle) (J : τ → Prop) (s : Stage τ) (p : Prop) (T T' : Orc ((Option E2E.Y × Stage τ) × Stage τ)) : Prop :=
  ∃ y s', Gives O T' ((y, s'), s') ∧ (s.flag = true → s'.flag = true) ∧ (Trim J s → p → s'.flag = true ∨ Gives O T ((y, s'), s') ∧ Trim J s')
theorem Goes.rest {s s' : Stage τ} {p : Prop} (f : s.flag = true → s'.flag = true) (t : Trim J s → Trim J s') :
    Goes O J s p (.ret ((none, s'), s')) (.ret ((none, s'), s')) := ⟨none, s', rfl, f, fun y _ => .inr ⟨rfl, t y⟩⟩
theorem move_apes (hR : Mimic O x R.take ∧ Mimic O x R.next ∧ Mimic O x R.call) (hn : n ≤ 256) (h : Apes O J sv sv') (s : Stage τ) (m : Move) :
    Goes O J s m.Brief (move R sv n hon s m x) (move R sv' n hon s m) := by
  have hand : ∀ (s : Stage τ) k a, ∃ s', Gives O ((s.run R.take a [k % 256]).map (·.2)) s' ∧ (s.flag = true → s'.flag = true) ∧
      (Trim J s → Upto (2 ^ 31) a → s'.flag = true ∨ Gives O ((s.run R.take a [k % 256] [] [] x).map (·.2)) s' ∧ Trim J s') := fun s k a => by
    obtain ⟨r, z, f, g, t⟩ := run_apes O x s R.take a [k % 256] [] []
    exact ⟨_, g.map _, fun e => by simp only [e, Bool.true_or], fun y u =>
      (t hR.1 y.2.1 u (one_upto (Nat.mod_lt _ (by decide))) .nil .nil).imp_right fun e => ⟨e.1.map _, y.1, e.2.2, y.2.2⟩⟩
  have rest : Trim J s → ∀ j k, ∀ a ∈ upd s.queue j (s.queue j).tail k, Upto (2 ^ 31) a.tail := fun y j =>
    queue_trim y.2.2 fun a m => y.2.2 j a (List.mem_of_mem_tail m)
  cases m with
  | xof p => exact ⟨_, s, rfl, id, fun y _ => .inr ⟨rfl, y⟩⟩
  | drop k => exact .rest id id
  | hand k a =>
    simp only [move]
    split
    · obtain ⟨s', g, u, v⟩ := hand s k a.nat
      exact ⟨none, s', g.map _, u, fun y l => (v y (Upto.nat (l k a rfl))).imp_right fun e => ⟨e.1.map _, e.2⟩⟩
    · exact .rest id id
  | skip k =>
    simp only [move]
    split
    · obtain ⟨s', g, u, v⟩ := hand ⟨s.phaseCoord, s.side, _, _, s.flag, s.told, s.full, s.lates⟩ k []
      exact ⟨none, s', g.map _, u, fun y _ => (v ⟨y.1, y.2.1, rest y k⟩ .nil).imp_right fun e => ⟨e.1.map _, e.2⟩⟩
    · exact .rest id id
  | next b =>
    simp only [move]
    obtain ⟨r, z, f, g, t⟩ := run_apes O x s R.next [b.nat.headD 0] [] [] []
    obtain ⟨s', g', u, v⟩ := calls_apes (J := J) hR.2.2 b (List.range n) ⟨z, s.side, s.queue, _, s.flag || f, r, _, _⟩
      fun k m => Nat.lt_of_lt_of_le (List.mem_range.1 m) hn
    refine ⟨none, s', (g.bind g').map _, fun e => u (by simp only [e, Bool.true_or]), fun y _ => ?_⟩
    exact (t hR.2.1 y.2.1 (one_upto (by have := byte_of b 0; cases e : b.nat <;> simp_all)) .nil .nil .nil).elim (fun e => .inl (u e))
      fun e => (v ⟨y.1, e.2.2, y.2.2⟩).imp_right fun e' => ⟨(e.1.bind e'.1).map _, e'.2⟩
  | take k =>
    simp only [move]
    split
    case h_2 => exact .rest id id
    next c e =>
    split
    case isFalse => exact .rest id id
    obtain ⟨r, g, t⟩ := h s.side k c
    obtain ⟨s', g', u, v⟩ := hand ⟨s.phaseCoord, r.2.1, _, _, s.flag || r.2.2, s.told, s.full, s.lates⟩ k r.1
    refine ⟨none, s', (g.bind g').map _, fun e => u (by simp only [e, Bool.true_or]), fun y _ => ?_⟩
    exact (t y.1 (y.2.2 k c (List.mem_of_mem_head? e))).elim (fun f => .inl (u (by simp only [f, Bool.or_true]))) fun z =>
      (v ⟨z.2.1, y.2.1, rest y k⟩ z.2.2).imp_right fun e' => ⟨(z.1.bind e'.1).map _, e'.2⟩
theorem le_one (T : Orc Bool) : (Orc.under O T).E ind ≤ 1 := E_le_const _ zero_le_one' fun b _ => ind_le_one b
variable (h : ∀ s m, Goes O J s m.Brief (st s m) (st' s m)) {F F' : List Nat × Stage τ → Orc Bool}
  (h1 : ∀ r, Trim J r.2 → (Orc.under O (F r)).E ind ≤ (Orc.under O (F' r)).E ind) (h2 : ∀ r, r.2.flag = true → 1 ≤ (Orc.under O (F' r)).E ind)
include h h2 in
theorem lead_one : ∀ (l : List Move) s, s.flag = true →
    1 ≤ (Orc.under O (((l.foldr (fun m k => .ask m fun _ => k) (.ret []) : Player τ).via st' s).bind F')).E ind
  | [], s, f => h2 ([], s) f
  | m :: l, s, f => by
    obtain ⟨y, t, g, u, -⟩ := h s m
    simp only [List.foldr_cons, Prog.via]
    rw [bind_bind, under_bind, gives_under g]
    exact lead_one l t (u f)
include h h1 h2
theorem stage_le (P : Player τ) : ∀ s s', P.Budget Move.long 0 → s'.flag = true ∨ s = s' ∧ Trim J s →
    (Orc.under O ((P.via st s).bind F)).E ind ≤ (Orc.under O (((halt P).via st' s').bind F')).E ind := by
  induction P with
  | ret o => exact fun s s' _ y => y.elim (fun f => Rat.le_trans (le_one _) (h2 (o, s') f)) fun e => e.1 ▸ h1 (o, s) e.2
  | coin d k ih =>
    intro s s' hP y
    simp only [halt, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b s s' (hP b hb) y
  | ask m k ih =>
    intro s s' hP y
    obtain ⟨z, t, g, u, v⟩ := h s' m
    simp only [halt, Prog.via]
    rw [bind_bind, bind_bind, under_bind O (st' s' m), gives_under g]
    dsimp only
    split
    · next f => exact Rat.le_trans (le_one _) (h2 ([], t) f)
    next f =>
    obtain ⟨rfl, y'⟩ := y.resolve_left fun e => f (u e)
    obtain ⟨g', w⟩ := (v y' fun j a e => by
      have := hP.1
      rw [e] at this
      have : a.length / 2 ^ 31 ≤ 0 := this
      omega).resolve_left f
    rw [under_bind, gives_under g']
    exact ih _ t t ((hP.2 _).mono (Nat.sub_le ..)) (.inr ⟨rfl, w⟩)
theorem lead_le {P : Player τ} (hP : P.Budget Move.long 0) : ∀ (l : List Move) s s', (∀ m ∈ l, m.Brief) → s'.flag = true ∨ s = s' ∧ Trim J s →
    (Orc.under O (((l.foldr (fun m k => .ask m fun _ => k) P : Player τ).via st s).bind F)).E ind ≤
      (Orc.under O (((l.foldr (fun m k => .ask m fun _ => k) (halt P) : Player τ).via st' s').bind F')).E ind
  | [], s, s', _, y => stage_le h h1 h2 P s s' hP y
  | m :: l, s, s', b, y => by
    have ih := fun s s' => lead_le hP l s s' fun a e => b a (List.mem_cons_of_mem _ e)
    obtain ⟨z, t, g, u, v⟩ := h s' m
    simp only [List.foldr_cons, Prog.via]
    rw [bind_bind, bind_bind, under_bind O (st' s' m), gives_under g, under_bind]
    by_cases f : t.flag = true
    · exact E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun r _ => ih r.2 t (.inl f)
    obtain ⟨rfl, y'⟩ := y.resolve_left fun e => f (u e)
    obtain ⟨g', w⟩ := (v y' (b m List.mem_cons_self)).resolve_left f
    rw [gives_under g']
    exact ih t t (.inr ⟨rfl, w⟩)
/-- The start, fixed moves l, and the moves of P. -/
theorem whole_le {P : Player τ} (hP : P.Budget Move.long 0) {l : List Move} (hl : ∀ m ∈ l, m.Brief) {p : Lang.Proc} (hp : Mimic O x p) {s : Stage τ}
    (hs : Trim J s) {a b c d : Bytes} (ha : Upto (2 ^ 31) a) (hb : Upto (2 ^ 31) b) (hc : Upto (2 ^ 31) c) (hd : Upto (2 ^ 31) d) :
    (Orc.under O ((s.run p a b c d x).bind fun r => ((l.foldr (fun m k => .ask m fun _ => k) P : Player τ).via st r.2).bind F)).E ind ≤
      (Orc.under O ((s.run p a b c d).bind fun r => ((l.foldr (fun m k => .ask m fun _ => k) (halt P) : Player τ).via st' r.2).bind F')).E ind := by
  obtain ⟨r, z, f, g, t⟩ := run_apes O x s p a b c d
  rw [under_bind, under_bind, gives_under g]
  rcases t hp hs.2.1 ha hb hc hd with e | e
  · exact E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun y _ => lead_le h h1 h2 hP l _ _ hl (.inl e)
  · rw [gives_under e.1]
    exact lead_le h h1 h2 hP l _ _ hl (.inr ⟨rfl, hs.1, e.2.2, hs.2.2⟩)
omit h1 in
theorem whole_one (l : List Move) (p : Lang.Proc) {s : Stage τ} (f : s.flag = true) (a b c d : Bytes) :
    1 ≤ (Orc.under O ((s.run p a b c d).bind fun r => ((l.foldr (fun m k => .ask m fun _ => k) (.ret []) : Player τ).via st' r.2).bind F')).E ind := by
  obtain ⟨r, z, f', g, -⟩ := run_apes O Lang.Proc.events s p a b c d
  rw [under_bind, gives_under g]
  exact lead_one h h2 l _ (by simp only [f, Bool.true_or])
end Threshold.Moulin.Out
