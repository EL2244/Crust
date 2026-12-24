import MoulinTables.Proof.Engine.Layer.Three.Book

/-! # The world below the code -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame Layers
open MoulinCores.Run.Swap (lift aside_serve)
open Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via bind_leaves)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V)
variable (W : Env V.Call (Outer.Ans V.O.Ans)) (κ κ' : Keys L) {α β : Type}

/-- The oracles among the calls of the code. -/
def cellAt : Cells L → Low L | .inl (.inl z) => .inl (.inl (.inr z)) | .inl (.inr z) => .inl (.inr z) | .inr z => .inr z
theorem low_ask (z : L.Ask) (u) : low L W κ (.inl (.inl (.inr z))) u = (·, u) <$> call (R := Cells.Ans L) (.inl (.inl z)) := by
  simp only [low, MoulinCores.Run.Swap.lift, base, serve_map, serve_call, drawing, Functor.map_map, via_map, via_call]
theorem low_hash (z : Bytes) (u) : low L W κ (.inl (.inr z)) u = (·, u) <$> call (R := Cells.Ans L) (.inl (.inr z)) := by
  simp only [low, MoulinCores.Run.Swap.lift, via_map, via_call]
theorem low_table (z : Table F.R) (u) : low L W κ (.inr z) u = (·, u) <$> call (R := Cells.Ans L) (.inr z) := rfl
theorem low_engine (c : V.Call) (u : Set p.Party × W.σ) : low L W κ (.inl (.inl (.inl c))) u = (fun r => (r.1.1, r.1.2, r.2)) <$>
    (shield V L.label (p.preparers \ C) κ c u.1).serve (fun c s => sample (W.answer c s)) u.2 := by
  simp only [low, MoulinCores.Run.Swap.lift, base, serve_via, serve_call, drawing, via_map, via_serve, via_sample]
theorem low_draw (j z) (u : Set p.Party × W.σ) : low L W κ (.inl (.inl (.inl (.inl (.inr (.draw j z)))))) u =
    (fun r => (r.1, if Option.isSome (α := F.Dg) r.1 then insert j u.1 else u.1, r.2)) <$> sample (W.answer (.inl (.inr (.draw j z))) u.2) := by
  simp only [low_engine, shield, Build.top, serve_map, serve_call, Functor.map_map]
theorem low_stream (j a x) (u : Set p.Party × W.σ) : low L W κ (.inl (.inl (.inl (.inl (.inr (.stream j a x)))))) u =
    (fun r => (shown V L.label κ u.1 j a x r.1, u.1, r.2)) <$> sample (W.answer (.inl (.inr (.stream j a x))) u.2) := by
  simp only [low_engine, shield, Build.top, serve_map, serve_call, Functor.map_map]
theorem low_result (j n) (u : Set p.Party × W.σ) : low L W κ (.inl (.inl (.inl (.inl (.inr (.run (.result j n))))))) u =
    (fun r => ((if ↑(p.preparers \ C) ⊆ u.1 then r.1 else none : Option (F.setting C C').Result), u.1, r.2)) <$>
      sample (W.answer (.inl (.inr (.run (.result j n)))) u.2) := by
  simp only [low_engine, shield, Build.top, serve_map, serve_call, Functor.map_map]

theorem shown_open {D j a x r} (h : ¬ (L.label = x ∧ a ∈ hiddenKeys {(F.setting C C').plus})) : Layer.shown V L.label κ D j a x r = r := dif_neg h
theorem shown_hid {D j a r} (h : a ∈ hiddenKeys {(F.setting C C').plus}) (d : j ∈ D) (e : Has j a) : Layer.shown V L.label κ D j a L.label r = some (κ a) :=
  (dif_pos (⟨rfl, h⟩ : L.label = L.label ∧ _)).trans (if_pos ⟨d, e⟩)
/-- Reads of hidden keys under the label of layer keys, and salts. -/
def hid : Low L → Bool
  | .inl (.inl (.inl (.inl (.inr (.stream _ a x))))) => decide (L.label = x ∧ a ∈ hiddenKeys {(F.setting C C').plus})
  | _ => false
@[inherit_doc hid] def salted : Low L → Bool | .inl (.inl (.inl (.inl (.inr (.draw ..))))) => true | _ => false
theorem low_plain (c : Low L) (h : hid L c = false) (u) : low L W κ c u = low L W κ' c u := by
  rcases c with ((((c | c | _ | _ | ⟨j, a, x⟩ | _) | c) | z) | z) | z <;> try rfl
  · cases c <;> rfl
  · rw [low_stream, low_stream]
    exact congrArg (· <$> _) (funext fun r => Prod.ext ((shown_open L κ (of_decide_eq_false h)).trans (shown_open L κ' (of_decide_eq_false h)).symm) rfl)
theorem serve_plain {x : Frame.Code F L.Call L.Ans α} (h : x.Calls (hid L) 0) (u) : x.serve (low L W κ) u = x.serve (low L W κ') u := by
  induction x generalizing u with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) u)
  | ask c k ih =>
    have e : hid L c = false := by simpa using h.1
    show low L W κ c u >>= _ = low L W κ' c u >>= _
    rw [low_plain L W κ κ' c e]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [e] using h.2 r.1) r.2)
theorem low_still (c : Low L) (h : salted L c = false) (u) : Leaves (fun r => r.2.1 = u.1) (low L W κ c u) := by
  rcases c with ((c | z) | z) | z
  · rw [low_engine]
    refine leaves_map' (leaves_first (P := fun r => r.2 = u.1) ?_ _ _) fun _ e => e
    rcases c with (c | c | _ | _ | _ | _) | c <;> first | exact leaves_map _ fun _ => rfl | cases h | skip
    cases c <;> exact leaves_map _ fun _ => rfl
  · rw [low_ask]; exact leaves_map _ fun _ => rfl
  · rw [low_hash]; exact leaves_map _ fun _ => rfl
  · exact leaves_map _ fun _ => rfl
theorem serve_still' {x : Frame.Code F L.Call L.Ans α} (h : x.Calls (salted L) 0) (u) : Leaves (fun r => r.2.1 = u.1) (x.serve (low L W κ) u) := by
  induction x generalizing u with
  | ret a => exact rfl
  | draw l k ih => exact fun b => ih b (h b) u
  | ask c k ih =>
    have e : salted L c = false := by simpa using h.1
    exact leaves_bind (low_still L W κ c e u) fun r hr => leaves_mono (ih r.1 (by simpa [e] using h.2 r.1) r.2) fun _ d => d.trans hr

theorem hidden_iff (j l : p.Party) : pair (F := F) (C := C) (C' := C') j l ∈ hiddenKeys {(F.setting C C').plus} ↔ Hid C j l := by
  refine (mem_filter.trans (and_iff_right (mem_univ _))).trans ?_
  show (∀ i ∈ s(j, l), i ∉ C) ∧ ¬ s(j, l).IsDiag ↔ _
  exact ⟨fun h => ⟨h.1 j (Sym2.mem_mk_left ..), h.1 l (Sym2.mem_mk_right ..), fun e => h.2 (by simp [e])⟩, fun h => ⟨h.pair.2, h.pair.1⟩⟩
/-- The keys that a party reads after its salt. -/
def filled (j : p.Party) (r : L.Ring) : L.Ring := fun l => if Hid C j l then some (κ (pair j l)) else r l
theorem serve_each {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h h' : (c : Q) → σ → Prog Q' R' (R c × σ)} {I : σ → Prop} {n : ℕ}
    {f : Fin n → Prog Q R α} (g : Fin n → α → α) (e : ∀ i s, I s → (f i).serve h s = (fun r => (g i r.1, r.2)) <$> (f i).serve h' s)
    (keep : ∀ i s, I s → Leaves (fun r => I r.2) ((f i).serve h' s)) (s : σ) (hs : I s) :
    (each n f).serve h s = (fun r => (fun i => g i (r.1 i), r.2)) <$> (each n f).serve h' s := by
  induction n generalizing s with
  | zero => exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each_succ, serve_seq, serve_pure, e 0 s hs, bind_map_left, map_bind, map_pure]
    refine bind_leaves (keep 0 s hs) fun r hr => ?_
    rw [ih (fun i => g i.succ) (fun i => e i.succ) (fun i => keep i.succ) r.2 hr, bind_map_left]
    exact congrArg _ (funext fun y => congrArg (fun v => (pure (v, y.2) : Prog Q' R' _)) (funext fun i => by refine i.cases rfl fun _ => rfl))
theorem read_eq (j l : p.Party) (u) : (port (F := F) (L.lift (V.top (.stream j (pair j l) L.label)))).serve (low L W κ) u =
    low L W κ (.inl (.inl (.inl (.inl (.inr (.stream j (pair j l) L.label)))))) u := by
  simp only [port, Layers.lift, Build.top, via_call, serve_call]
/-- **Reads under two tables.** -/
theorem reading_eq (j : p.Party) (u : Set p.Party × W.σ) (hj : j ∈ u.1) :
    (reading L j).serve (low L W κ) u = (fun r => (filled L κ j r.1, r.2)) <$> (reading L j).serve (low L W κ') u := by
  refine serve_each (I := fun u => j ∈ u.1) (fun l v => if Hid C j l then some (κ (pair j l)) else v) (fun l u hu => ?_) (fun l u hu => ?_) u hj
  · rw [read_eq, read_eq, low_stream, low_stream, Functor.map_map]
    congr 1; funext r
    by_cases h : Hid C j l
    · have : Has (G := F.setting C C') j (pair j l) := ⟨Sym2.mem_mk_left .., h.pair.1⟩
      exact Prod.ext ((shown_hid L κ ((hidden_iff j l).2 h) hu this).trans (if_pos h).symm) rfl
    · have n : ¬ (L.label = L.label ∧ pair (F := F) (C := C) (C' := C') j l ∈ hiddenKeys {(F.setting C C').plus}) := fun e => h ((hidden_iff j l).1 e.2)
      exact Prod.ext ((shown_open L κ n).trans ((if_neg h).trans (shown_open L κ' n)).symm) rfl
  · rw [read_eq, low_stream]; exact leaves_map _ fun _ => hu
theorem reading_still (j : p.Party) : (reading L j).Calls (salted L) 0 := by
  refine Calls.each (a := 0) fun l => ?_
  simp only [port, Layers.lift, Build.top, via_call]
  exact Calls.call_zero rfl 0
variable (N : ℕ) (key : Key)
/-- The set of parties that have drawn, after a salt. -/
theorem draw_leaves (j : p.Party) (s : F.Home) (u : Set p.Party × W.σ) :
    Leaves (fun r => r.2.1 = if Option.isSome (α := F.Dg) r.1.1 then insert j u.1 else u.1) ((Frame.turn N L.ports key 0 (.draw j) s).serve (low L W κ) u) := by
  simp only [Frame.turn]
  split_ifs
  · exact rfl
  · simp only [serve_map, ports, keyedPorts, port, Layers.lift, Build.top, via_call, serve_call, low_draw, Functor.map_map]
    exact leaves_map _ fun _ => rfl
/-- A pass shows only after all honest preparers have drawn. -/
theorem collect_leaves (j n) (s : F.Home) (u : Set p.Party × W.σ) :
    Leaves (fun r => ↑(p.preparers \ C) ⊆ u.1 ∨ r.1.2 = s) ((Frame.turn N L.ports key 0 (.collect j n) s).serve (low L W κ) u) := by
  simp only [Frame.turn]
  cases s.runs j n
  · exact .inr rfl
  · simp only [Option.elim_some, serve_map, ports, keyedPorts, port, Layers.lift, Build.top, via_call, serve_call, low_result, Functor.map_map]
    refine leaves_map _ fun r => ?_
    by_cases h : ↑(p.preparers \ C) ⊆ u.1
    exacts [.inl h, .inr (by simp only [if_neg h]; rfl)]
/-- Allowed plain moves read no hidden layer key, and only a salt changes the set. -/
theorem turn_hid (x : F.Turn C C' L.Post) (hx : Plain x) (a : L.Allows x) (s) : (Frame.turn N L.ports key 0 x s).Calls (hid L) 0 := by
  refine Spend.calls (turn_spent _ _ _ (fun _ => rfl) x hx s ?_ ?_ ?_ ?_ ?_)
  iterate 4 intros; exact Spend.call le_rfl
  rintro (z | z) rfl
  · cases z <;> try exact Spend.call le_rfl
    refine Spend.call (le_of_eq ?_)
    simp only [Build.Post.call, hid, Bool.toNat_eq_zero, decide_eq_false_iff_not]
    exact fun h => a.elim (fun e => e h.1.symm) fun e => e h.2
  · exact Spend.call le_rfl
theorem turn_salted (x : F.Turn C C' L.Post) (hx : Plain x) (d : ∀ j, x ≠ .draw j) (s) : (Frame.turn N L.ports key 0 x s).Calls (salted L) 0 := by
  refine Spend.calls (turn_spent _ _ _ (fun _ => rfl) x hx s ?_ ?_ (fun j e => (d j e).elim) ?_ ?_)
  iterate 3 intros; exact Spend.call le_rfl
  rintro (z | z) rfl
  · cases z <;> exact Spend.call le_rfl
  · exact Spend.call le_rfl

end MoulinTables.Run.Keyed
