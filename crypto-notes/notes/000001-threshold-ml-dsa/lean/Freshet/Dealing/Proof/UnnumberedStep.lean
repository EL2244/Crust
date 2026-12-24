import Freshet.Dealing.Proof.UnnumberedQuiet
import Freshet.Dealing.Proof.ShowingTools
/-! # Unnumbered tables: each move

Between moves the two games have equal states and related tables, and the reduction's notes hold the plan and keys of each
process (`Inv`). Each move gets the same reply in both games and keeps this relation, but for the chance `n/2^512` that a fresh
`pd` is in use (`move_step`). -/
noncomputable section
namespace Freshet.Dealing.Unnumbered
open Common ShortLived Classical Finset Function _root_.Freshet.Dealing.Count
open Showing (Code up)
open scoped ENNReal

variable {G : Setting} {α β : Type}
/-- The host of the game with leaves, with its oracles inside. -/
abbrev hS (a : Rho × Mat) (sk : Party G → G.Γ.SK) := under orc (Showing.host a sk)
/-- The notes hold the plan and keys of each process. -/
def Shadow (nt : Notes G) (s : State G) : Prop :=
  ∀ κ l, nt.plan κ l = (s.proc κ l).plan ∧ nt.keys κ l = (s.proc κ l).keys
/-- The relation between moves. -/
structure Inv (n m : ℕ) (u : State G × TT G) (u' : Notes G × State G × TT G) : Prop where
  same : u.1 = u'.2.1
  tabs : Tabs n m u'.1.names u.2 u'.2.2
  shadow : Shadow u'.1 u.1
abbrev After (n m : ℕ) (r : α × State G × TT G) (r' : α × Notes G × State G × TT G) : Prop := r.1 = r'.1 ∧ Inv n m r.2 r'.2

variable {n m : ℕ} {nt : Notes G} {s s' : State G} {T T' : TT G} {a : Rho × Mat} {sk : Party G → G.Γ.SK}
theorem Shadow.keeps (h : Shadow nt s) (k : Keeps s s') : Shadow nt s' := fun κ l =>
  ⟨(h κ l).1.trans (k κ l).1.symm, (h κ l).2.trans (k κ l).2.symm⟩
/-- The right values lie in the support. -/
theorem with_right {Rel : α → β → Prop} {ε : ℝ≥0∞} {p : PMF α} {q : PMF β} (c : Coupled Rel 1 ε p q) :
    Coupled (fun x y => Rel x y ∧ y ∈ q.support) 1 ε p q := by
  intro F F' h1 hF
  have e : mean q F' = mean q fun y => if y ∈ q.support then F' y else ⊤ := mean_congr q fun y hy => (if_pos hy).symm
  rw [e]
  refine c _ _ h1 fun x y r => ?_
  split_ifs with hy
  exacts [hF x y ⟨r, hy⟩, le_top]

/-! ## Calls -/
theorem up_read (z : Point G) (f : z.Ans → O G α) :
    lawWith orc (up (read z >>= f)) T = (orc (.base z) T).bind fun r => lawWith orc (up (f r.1)) r.2 := by
  rw [up, via_bind, read, via_call]; exact lawWith_call_seq _ _ _ _
theorem hS_call {z : Point G} (hz : Dealing.host a (.call z) s = (fun y => (some y, s)) <$> call (Sum.inl z)) :
    hS a sk (.base (.call z)) (s, T) = (orc (.base z) T).map fun r => (some r.1, s, r.2) := by
  show (lawWith orc (up ((Dealing.host a (.call z) s).via (below sk))) T).map _ = _
  rw [hz, via_map, via_call, up, via_map]
  show (lawWith orc (_ <$> (read z).via _) T).map _ = _
  rw [read, via_call, lawWith_map, Showing.read, lawWith_call, PMF.map_comp]; rfl
theorem run_noted (κ : Fin G.U) (π : Plan G) (t : Fin G.K → Vec 6 Fq) : lawWith (hS a sk) (noted κ π t nt) (s, T) =
    (orc (planAt κ π t) T).map fun r : Dig × TT G =>
      ((some r.1, { nt with names := update nt.names (List.ofFn r.1) κ }), s, r.2) := by
  rw [noted, lawWith_map, oracle, lawWith_call, hS_call rfl, PMF.map_comp]; rfl
/-- **A call of a plan's digest.** -/
theorem plan_step (h : Inv n m (s, T) (nt, s, T')) (hm : 1 ≤ m) (κ : Fin G.U) (π : Plan G) (t : Fin G.K → Vec 6 Fq) :
    Coupled (After n (m - 1)) 1 (n * (1 / 2 ^ 512)) (under orc (host a sk) (.base (.call (.tab κ π t))) (s, T))
      (under (hS a sk) plays (.base (.call (.tab κ π t))) (nt, s, T')) := by
  show Coupled _ _ _ (hS a sk (.base (.call (.tab κ π t))) (s, T)) ((lawWith (hS a sk) (noted κ π t nt) (s, T')).map _)
  rw [hS_call rfl, run_noted, PMF.map_comp]
  refine Coupled.map ((call_plan h.tabs hm κ π t).mono (fun r r' e => ?_) le_rfl le_rfl)
  refine ⟨congrArg some e.same, rfl, ?_, h.shadow⟩
  show Tabs n (m - 1) (update nt.names (List.ofFn r'.1) κ) r.2 r'.2
  rw [← e.same]; exact e.tabs
/-- **A call of a table's digest.** -/
theorem table_call (h : Inv n m (s, T) (nt, s, T')) (hm : 1 ≤ m) (x : Bytes) (e : Ents G) :
    Coupled (After n (m - 1)) 1 0 (under orc (host a sk) (.base (.call (.g (.table x e)))) (s, T))
      (under (hS a sk) plays (.base (.call (.g (.table x e)))) (nt, s, T')) := by
  show Coupled _ _ _ (hS a sk (.base (.call (.g (.table x e)))) (s, T))
    ((lawWith (hS a sk) ((·, nt) <$> oracle (.g (.table x (shift (nt.names (x.take 64)) e)))) (s, T')).map _)
  rw [hS_call rfl, lawWith_map, oracle, lawWith_call, hS_call rfl, PMF.map_comp, PMF.map_comp]
  exact Coupled.map ((call_table h.tabs x e (Nat.sub_le m 1) fun S hS => Naming.size_step h.tabs.size hm
    (fun d c d' c' => List.ofFn_injective (c.symm.trans c')) hS).mono
      (fun r r' e => ⟨congrArg some e.1, rfl, e.2.1, h.shadow⟩) le_rfl le_rfl)

/-! ## Moves that are passed on -/
theorem host_plain {x : Showing.Move G} (hx : Plain x) : host a sk x s = Showing.host a sk x s := by
  rcases x with (_ | _ | ⟨_, _, y⟩ | _) | _ | _ | _ | _ <;> try rfl
  cases y <;> first | exact absurd trivial hx | rfl
theorem plays_plain {x : Showing.Move G} (hx : Plain x) : plays x nt = (·, nt) <$> call x := by
  rcases x with (z | _ | ⟨κ, l, y⟩ | _) | _ | _ | _ | _ <;> try rfl
  · rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try rfl
    · cases z <;> first | rfl | exact absurd hx (by simp [Plain, markedB])
    · exact absurd hx (by simp [Plain, markedB])
  · have e : after κ l y nt = pure nt := by cases y <;> first | exact absurd trivial hx | rfl
    simp only [plays, e, map_pure, ite_self]; rfl
theorem plain_step (h : Inv n m (s, T) (nt, s, T')) {x : Showing.Move G} (hx : Plain x) :
    Coupled (After n m) 1 0 (under orc (host a sk) x (s, T)) (under (hS a sk) plays x (nt, s, T')) := by
  have q := host_quiet a sk s x hx
  rw [under, under, host_plain hx, plays_plain hx, lawWith_map, lawWith_call, hS, under, PMF.map_comp, PMF.map_comp]
  exact Coupled.map ((Naming.with_leaves (run_quiet h.tabs q.1) q.2).mono (fun r r' e =>
    ⟨congrArg Prod.fst e.1.1, congrArg Prod.snd e.1.1, e.1.2, h.shadow.keeps e.2⟩) le_rfl le_rfl)

/-! ## Requests with a note -/
variable {κ : Fin G.U} {l : Party G}
theorem ask_step {y : Ask G} {L : PMF (Option y.Value × State G × TT G)} {ε : ℝ≥0∞}
    {Rel : Option y.Value × State G × TT G → Option y.Value × State G × TT G → Prop}
    (c : Coupled Rel 1 ε L (hS a sk (.base (.ask κ l y)) (s, T')))
    (h : ∀ r r', Rel r r' → r' ∈ (hS a sk (.base (.ask κ l y)) (s, T')).support →
      (r'.1 = none ∧ After n m r (r'.1, nt, r'.2)) ∨ r'.1.isSome ∧
        ∃ nt', lawWith (hS a sk) (after κ l y nt) r'.2 = .pure (nt', r'.2) ∧ After n m r (r'.1, nt', r'.2)) :
    Coupled (After n m) 1 ε L (under (hS a sk) plays (.base (.ask κ l y)) (nt, s, T')) := by
  have e : under (hS a sk) plays (.base (.ask κ l y)) (nt, s, T') = (hS a sk (.base (.ask κ l y)) (s, T')).bind
      fun r' : Option y.Value × State G × TT G => (lawWith (hS a sk)
        (if r'.1.isSome then (r'.1, ·) <$> after κ l y nt else pure (r'.1, nt)) r'.2).map fun r => (r.1.1, r.1.2, r.2) := by
    rw [under]
    show (lawWith _ (call _ >>= _) _).map _ = _
    rw [lawWith_call_seq, PMF.map_bind]
  rw [e, ← PMF.bind_pure L]
  have := (with_right c).bind (Rel₂ := After n m) (f := PMF.pure) (k₂ := 1) (ε₂ := 0)
    (f' := fun r' : Option y.Value × State G × TT G => (lawWith (hS a sk)
      (if r'.1.isSome then (r'.1, ·) <$> after κ l y nt else pure (r'.1, nt)) r'.2).map fun r => (r.1.1, r.1.2, r.2))
    fun r r' e => by
      rcases h r r' e.1 e.2 with ⟨e1, e2⟩ | ⟨e1, nt', e2, e3⟩
      · rw [if_neg (by rw [e1]; exact Bool.false_ne_true), lawWith_pure, PMF.pure_map]; exact Coupled.pure e2
      · rw [if_pos e1, lawWith_map, e2, PMF.pure_map, PMF.pure_map]; exact Coupled.pure e3
  rwa [one_mul, add_zero] at this
theorem hS_ask (y : Ask G) (U : TT G) : hS a sk (.base (.ask κ l y)) (s, U) =
    (lawWith orc (up (if l ∈ G.C then pure (none, s) else act s κ l a y)) U).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [hS, under, host_ask]
/-- A request that calls neither digest, before the note. -/
theorem ask_quiet (h : Inv n m (s, T) (nt, s, T')) (y : Ask G) (hy : ¬ Ask.isTable y) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Tabs n m nt.names r.2.2 r'.2.2) 1 0
      (hS a sk (.base (.ask κ l y)) (s, T)) (hS a sk (.base (.ask κ l y)) (s, T')) := by
  rw [hS_ask, hS_ask]
  exact Coupled.map ((run_quiet h.tabs (up_quiet (calls0_ite (Prog.Calls.pure _ _) (act_quiet s κ l a y hy)))).mono
    (fun r r' e => ⟨show r.1.1 = r'.1.1 by rw [e.1], show r.1.2 = r'.1.2 by rw [e.1], e.2⟩) le_rfl le_rfl)
theorem update_two {A B C : Type} [DecidableEq A] [DecidableEq B] (f : A → B → C) (x x' : A) (y y' : B) (c : C) :
    update f x (update (f x) y c) x' y' = if x' = x ∧ y' = y then c else f x' y' := by
  by_cases e : x' = x
  · subst e
    rw [update_self]
    by_cases e' : y' = y
    · subst e'; rw [update_self, if_pos ⟨rfl, rfl⟩]
    · rw [update_of_ne e', if_neg fun c => e' c.2]
  · rw [update_of_ne e, if_neg fun c => e c.1]
/-- **The echo of a plan.** -/
theorem echo_step (h : Inv n m (s, T) (nt, s, T')) (π : Plan G) :
    Coupled (After n m) 1 0 (under orc (host a sk) (.base (.ask κ l (.echoPlan π))) (s, T))
      (under (hS a sk) plays (.base (.ask κ l (.echoPlan π))) (nt, s, T')) := by
  refine ask_step (ask_quiet h (.echoPlan π) id) fun r r' e hr => ?_
  have : (r'.1 = none ∧ r'.2.1 = s) ∨ (r'.1 = some () ∧ r'.2.1 = s.put κ l { s.proc κ l with plan := some π }) := by
    rw [hS_ask, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    refine lawWith_leaves (P := fun u : Option Unit × State G => (u.1 = none ∧ u.2 = s) ∨
      (u.1 = some () ∧ u.2 = s.put κ l { s.proc κ l with plan := some π })) (leaves_via (leaves_ite ?_ ?_) _) _ u hu
    · exact Or.inl ⟨rfl, rfl⟩
    show (_ ∧ _) ∨ (_ ∧ _)
    split
    exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
  rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact .inl ⟨e1, e.1, e.2.1, e.2.2, by rw [e.2.1, e2]; exact h.shadow⟩
  · refine .inr ⟨by rw [e1]; rfl, _, rfl, e.1, e.2.1, e.2.2, fun κ' l' => ?_⟩
    show update nt.plan κ (update (nt.plan κ) l (some π)) κ' l' = _ ∧ nt.keys κ' l' = _
    rw [e.2.1, e2, proc_put, update_two]
    split_ifs with c
    · exact ⟨rfl, by rw [c.1, c.2]; exact (h.shadow κ l).2⟩
    · exact h.shadow κ' l'
/-- After reads of commitments the table holds their values. -/
theorem reads_held {k : ℕ} (e : Fin k → Label G) (op : Fin k → Op) (U : TT G) :
    ∀ r ∈ (lawWith orc (up (each (β := Dig × RangeKeys.Cover G.toSetting) k fun i => read (.commit (e i) (op i)))) U).support,
      ∀ i, r.2 (.base (.commit (e i) (op i))) = some (r.1 i) := by
  induction k generalizing U with
  | zero => exact fun _ _ i => i.elim0
  | succ k ih =>
    intro r hr
    rw [each_succ, up_read, PMF.mem_support_bind_iff] at hr
    obtain ⟨r₁, h₁, hr⟩ := hr
    rw [up, via_bind] at hr
    obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    refine Fin.cases ?_ (ih _ _ _ r₂ h₂)
    exact Showing.ro_keeps _ _ (v := r₁.1) (by rw [(mem_ro _ h₁).1, update_self]) r₂ h₂
/-- Values that the table holds are read with no change. -/
theorem reads_known {k : ℕ} (e : Fin k → Label G) (op : Fin k → Op) (o : Fin k → Dig × RangeKeys.Cover G.toSetting) (U : TT G)
    (h : ∀ i, U (.base (.commit (e i) (op i))) = some (o i)) :
    lawWith (hS a sk) (each (β := Option (Dig × RangeKeys.Cover G.toSetting)) k fun i => oracle (.commit (e i) (op i))) (s, U) =
      .pure (fun i => some (o i), s, U) := by
  induction k with
  | zero => exact congrArg (fun v => PMF.pure (v, s, U)) (funext fun i => i.elim0)
  | succ k ih =>
    rw [each_succ, oracle, lawWith_call_seq, hS_call rfl, orc, ro_some _ (h 0), PMF.pure_map, PMF.pure_bind, lawWith_seq,
      ih _ _ _ fun i => h i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun v => PMF.pure (v, s, U)) (funext fun i => Fin.cases rfl (fun _ => rfl) i)
/-- **A request for a key.** -/
theorem key_step (h : Inv n m (s, T) (nt, s, T')) (k : Fin G.K) (ops : Fin G.D → Op) :
    Coupled (After n m) 1 0 (under orc (host a sk) (.base (.ask κ l (.key k ops))) (s, T))
      (under (hS a sk) plays (.base (.ask κ l (.key k ops))) (nt, s, T')) := by
  have hs : Shadow nt s := h.shadow
  refine ask_step (ask_quiet h (.key k ops) id) fun r r' e hr => ?_
  have : (r'.1 = none ∧ r'.2.1 = s) ∨ ∃ (π : Plan G) (o : Fin G.D → Dig × RangeKeys.Cover G.toSetting),
      r'.1 = some () ∧ (s.proc κ l).plan = some π ∧
      (∀ i, r'.2.2 (.base (.commit (κ, π.place (.inl k) i) (ops i))) = some (o i)) ∧
      r'.2.1 = s.put κ l { s.proc κ l with keys := update (s.proc κ l).keys k (some (π.sum k - ∑ i, (o i).2.1)) } := by
    rw [hS_ask, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    have stop : ∀ u ∈ (lawWith orc (up (pure (none, s) : O G (Option Unit × State G))) T').support, u.1.1 = none ∧ u.1.2 = s :=
      fun u hu => by rw [mem_lawWith_pure.1 hu]; exact ⟨rfl, rfl⟩
    by_cases hl : l ∈ G.C
    · rw [if_pos hl] at hu; exact .inl (stop u hu)
    rw [if_neg hl] at hu
    rcases hp : (s.proc κ l).plan with _ | π
    · simp only [act, hp] at hu; exact .inl (stop u hu)
    simp only [act, hp] at hu
    split_ifs at hu with c
    swap
    · exact .inl (stop u hu)
    rw [up, via_bind] at hu
    obtain ⟨o, ho, hu⟩ := mem_lawWith_seq.1 hu
    split_ifs at hu with c'
    · obtain rfl := mem_lawWith_pure.1 hu
      exact .inr ⟨π, o.1, rfl, rfl, reads_held _ _ _ o ho, by rw [← hp]⟩
    · obtain rfl := mem_lawWith_pure.1 hu
      exact .inl ⟨rfl, rfl⟩
  rcases this with ⟨e1, e2⟩ | ⟨π, o, e1, hp, ho, e2⟩
  · exact .inl ⟨e1, e.1, e.2.1, e.2.2, by rw [e.2.1, e2]; exact h.shadow⟩
  · refine .inr ⟨by rw [e1]; rfl, { nt with
      keys := update nt.keys κ (update (nt.keys κ) l (update (nt.keys κ l) k (some (π.sum k - ∑ i, (o i).2.1)))) },
      ?_, e.1, e.2.1, e.2.2, fun κ' l' => ?_⟩
    · simp only [after, (hs κ l).1, hp]
      rw [lawWith_seq, show r'.2 = (r'.2.1, r'.2.2) from rfl, reads_known _ _ o _ ho, PMF.pure_bind]; rfl
    · show nt.plan κ' l' = _ ∧ update nt.keys κ (update (nt.keys κ) l _) κ' l' = _
      rw [e.2.1, e2, proc_put, update_two]
      split_ifs with c
      · exact ⟨by rw [c.1, c.2]; exact (h.shadow κ l).1, by rw [(hs κ l).2]⟩
      · exact h.shadow κ' l'
/-- **A request for a table.** -/
theorem table_step (h : Inv n m (s, T) (nt, s, T')) (hm : 1 ≤ m) (entries : Entries G) (extra : Bytes) :
    Coupled (After n (m - 1)) 1 (n * (1 / 2 ^ 512)) (under orc (host a sk) (.base (.ask κ l (.table entries extra))) (s, T))
      (under (hS a sk) plays (.base (.ask κ l (.table entries extra))) (nt, s, T')) := by
  by_cases c : ∃ π, l ∉ G.C ∧ (s.proc κ l).plan = some π ∧
      s.HoldsPlan κ l π ∧ (∀ k, (s.proc κ l).keys k ≠ none) ∧ (s.proc κ l).table = none ∧ Plan.Entries π entries
  swap
  · have eL : host a sk (.base (.ask κ l (.table entries extra))) s = pure (none, s) := by
      by_cases hl : l ∈ G.C
      · exact if_pos hl
      refine (if_neg hl).trans ?_
      rcases hp : (s.proc κ l).plan with _ | π
      · simp only [table, hp]; rfl
      · simp only [table, hp]; rw [if_neg fun c' => c ⟨π, hl, hp, c'⟩]; rfl
    have eR : hS a sk (.base (.ask κ l (.table entries extra))) (s, T') = .pure (none, s, T') := by
      rw [hS_ask]
      by_cases hl : l ∈ G.C
      · rw [if_pos hl]; exact PMF.pure_map _ _
      rw [if_neg hl]
      rcases hp : (s.proc κ l).plan with _ | π
      · simp only [act, hp]; exact PMF.pure_map _ _
      · simp only [act, hp]; rw [if_neg fun c' => c ⟨π, hl, hp, c'⟩]; exact PMF.pure_map _ _
    refine ask_step (Rel := fun r r' => r = (none, s, T) ∧ r' = (none, s, T')) ?_ fun r r' e _ => ?_
    · rw [eR, under, eL, lawWith_pure, PMF.pure_map]
      exact (Coupled.pure ⟨rfl, rfl⟩).mono (fun _ _ e => e) le_rfl zero_le
    · rw [e.1, e.2]; exact .inl ⟨rfl, rfl, rfl, h.tabs.mono (Nat.sub_le _ _), h.shadow⟩
  obtain ⟨π, hl, hp, c⟩ := c
  let t : Fin G.K → Vec 6 Fq := fun k => ((s.proc κ l).keys k).getD 0
  let fin (tab : Dig) : State G := s.put κ l { s.proc κ l with table := some (tab, entries) }
  have run : ∀ (e : Ents G) (U : TT G), lawWith orc (up (read (.tab κ π t) >>= fun pd : Dig =>
      read (.g (.table (List.ofFn pd ++ extra) e)) >>= fun tab : Dig => pure (some (), fin tab))) U =
      (orc (planAt κ π t) U).bind fun r : Dig × TT G => (orc (tableAt (List.ofFn r.1 ++ extra) e) r.2).map
        fun r' : Dig × TT G => ((some (), fin r'.1), r'.2) := fun e U => by
    rw [up_read]; refine congrArg _ (funext fun r => ?_)
    rw [up_read]; rfl
  have eL : host a sk (.base (.ask κ l (.table entries extra))) s = up (read (.tab κ π t) >>= fun pd : Dig =>
      read (.g (.table (List.ofFn pd ++ extra) (ents entries))) >>= fun tab : Dig => pure (some (), fin tab)) := by
    refine (if_neg hl).trans (congrArg up ?_)
    simp only [table, hp]; rw [if_pos c, ← hp]
  have eR : act s κ l a (.table entries extra) = read (.tab κ π t) >>= fun pd : Dig =>
      read (.g (.table (List.ofFn pd ++ extra) (G.ents κ entries))) >>= fun tab : Dig => pure (some (), fin tab) := by
    simp only [act, hp]; rw [if_pos c, ← hp]
  refine ask_step (Rel := fun r r' => r.1 = some () ∧ r'.1 = some () ∧ r.2.1 = r'.2.1 ∧ Keeps s r.2.1 ∧ ∃ d : Dig,
    Tabs n (m - 1) (update nt.names (List.ofFn d) κ) r.2.2 r'.2.2 ∧ r'.2.2 (planAt κ π t) = some d) ?_ fun r r' e _ => ?_
  · rw [under, eL, hS_ask, if_neg hl, eR, run, run]
    refine Coupled.map ?_
    have := (call_plan h.tabs hm κ π t).bind (k₂ := 1) (ε₂ := 0)
      (Rel₂ := fun r r' : (Option Unit × State G) × TT G => r.1.1 = some () ∧ r'.1.1 = some () ∧ r.1.2 = r'.1.2 ∧
        Keeps s r.1.2 ∧ ∃ d : Dig, Tabs n (m - 1) (update nt.names (List.ofFn d) κ) r.2 r'.2 ∧ r'.2 (planAt κ π t) = some d)
      (f := fun r : Dig × TT G => (orc (tableAt (List.ofFn r.1 ++ extra) (ents entries)) r.2).map
        fun r' : Dig × TT G => ((some (), fin r'.1), r'.2))
      (f' := fun r : Dig × TT G => (orc (tableAt (List.ofFn r.1 ++ extra) (G.ents κ entries)) r.2).map
        fun r' : Dig × TT G => ((some (), fin r'.1), r'.2)) fun r r' e => by
      have tk : (List.ofFn r.1 ++ extra).take 64 = List.ofFn r.1 := List.take_left' List.length_ofFn
      have mv : G.ents κ entries = shift (update nt.names (List.ofFn r.1) κ ((List.ofFn r.1 ++ extra).take 64)) (ents entries) := by
        rw [tk, update_self, shift_ents]
      have c := call_table e.tabs (List.ofFn r.1 ++ extra) (ents entries) le_rfl fun S hS =>
        le_trans (add_le_add (Set.encard_le_encard (hS.trans (Set.union_subset subset_rfl fun d hd => .inr ⟨κ, π, t, by
          rw [e.mem, List.ofFn_injective (tk.symm.trans hd)]⟩))) le_rfl) e.tabs.size
      rw [← e.same, mv]
      refine Coupled.map (c.mono (fun u u' q => ⟨rfl, rfl, congrArg fin q.1, Keeps.put rfl rfl, r.1, q.2.1, ?_⟩) le_rfl le_rfl)
      show u'.2 (planAt κ π t) = _
      rw [q.2.2, ← e.tabs.off _ fun _ _ c => by cases c]; exact e.mem
    rwa [one_mul, add_zero] at this
  · obtain ⟨e1, e2, e3, e4, d, e5, e6⟩ := e
    refine .inr ⟨by rw [e2]; rfl, { nt with names := update nt.names (List.ofFn d) κ }, ?_, e1.trans e2.symm, e3, e5,
      h.shadow.keeps e4⟩
    have hs : Shadow nt s := h.shadow
    simp only [after, (hs κ l).1, (hs κ l).2, hp]
    rw [lawWith_map, show r'.2 = (r'.2.1, r'.2.2) from rfl, run_noted, orc, ro_some _ e6, PMF.pure_map, PMF.pure_map]

/-- **Each move is coupled.** -/
theorem move_step (x : Showing.Move G) (u : State G × TT G) (u' : Notes G × State G × TT G) (hm : 1 ≤ m) (h : Inv n m u u') :
    Coupled (After n (m - 1)) 1 (n * (1 / 2 ^ 512)) (under orc (host a sk) x u) (under (hS a sk) plays x u') := by
  obtain ⟨s, T⟩ := u
  obtain ⟨nt, s', T'⟩ := u'
  obtain rfl : s = s' := h.same
  have h' : Inv n (m - 1) (s, T) (nt, s, T') := ⟨rfl, h.tabs.mono (Nat.sub_le _ _), h.shadow⟩
  by_cases hx : Plain x
  · exact (plain_step h' hx).mono (fun _ _ e => e) le_rfl zero_le
  rcases x with (z | _ | ⟨κ, l, y⟩ | _) | _ | _ | _ | _ <;> try exact absurd trivial hx
  · rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | ⟨κ, π, t⟩ | _ <;> try exact absurd rfl hx
    · cases z <;> try exact absurd rfl hx
      exact (table_call h hm _ _).mono (fun _ _ e => e) le_rfl zero_le
    · exact plan_step h hm κ π t
  · cases y <;> try exact absurd id hx
    · exact (echo_step h' _).mono (fun _ _ e => e) le_rfl zero_le
    · exact (key_step h' _ _).mono (fun _ _ e => e) le_rfl zero_le
    · exact table_step h hm _ _
end Freshet.Dealing.Unnumbered
