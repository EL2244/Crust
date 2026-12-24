import MoulinTables.Proof.Engine.Opened.StepLay
import MoulinTables.Proof.Engine.Opened.Quiet

/-! # The steps of the layer beside the memory of the honest code around the engine -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Opened.Step
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves Gate Look Draw)
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α τ : Type}

variable (G τ) in
/-- Whether streams are named, whether the key stands, and how salts, starts and the naming change the memory. -/
structure Memory where
  (fixed ready : τ → Prop) (drew : G.H → Option G.Dg → τ → τ) (began : G.H → G.Name → Option G.Dg → τ → τ) (fix : τ → τ)
  drew_keeps : ∀ j a h, (fixed (drew j a h) ↔ fixed h) ∧ (ready (drew j a h) ↔ ready h)
  began_keeps : ∀ j x a h, (fixed (began j x a h) ↔ fixed h) ∧ (ready (began j x a h) ↔ ready h)
  fix_keeps : ∀ h, fixed (fix h) ∧ (ready (fix h) ↔ ready h)
  (drew_none : ∀ j h, drew j none h = h) (began_none : ∀ j x h, began j x none h = h)
namespace Memory
variable (m : Memory G τ)
def okB : G.Both → τ → Prop
  | .inl (.draw _), h | .inl (.start ..), h => m.fixed h ∧ m.ready h
  | c, _ => loudB c = false
def updB : (c : G.Both) → Both.Ans G c → τ → τ
  | .inl (.draw j), a, h => m.drew j a h
  | .inl (.start j x _), a, h => m.began j x (Option.map Prod.fst a) h
  | _, _, h => h
def ok : Late G → τ → Prop | .inl c, h => m.okB c h | .inr none, h => ¬ m.fixed h | .inr (some _), h => m.fixed h ∧ m.ready h
def upd : (c : Late G) → c.Ans → τ → τ | .inl c, a, h => m.updB c a h | .inr none, _, h => m.fix h | .inr (some _), _, h => h
def okA : Ask S P ⊕ Own Y P → τ → Prop | .inl (.func c), h => m.okB c h | .inl (.admit ..), h => ¬ m.fixed h | _, _ => True
def updA : (c : Ask S P ⊕ Own Y P) → Two Ask.Ans Own.Ans c → τ → τ
  | .inl (.func c), a, h => m.updB c a h | .inl (.admit ..), _, h => m.fix h | _, _, h => h
theorem updB_keeps (c a h) : (m.fixed (m.updB c a h) ↔ m.fixed h) ∧ (m.ready (m.updB c a h) ↔ m.ready h) := by
  rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | exact m.drew_keeps .. | exact m.began_keeps .. | exact ⟨Iff.rfl, Iff.rfl⟩
theorem quietA (h : τ) (z : Ask S P ⊕ Own Y P) (e : loudA z = false) : m.okA z h ∧ ∀ r, m.updA z r h = h := by
  rcases z with (((_ | _ | _ | _ | _ | _) | z) | _ | _ | _ | _ | _) | _ <;> first | exact ⟨trivial, fun _ => rfl⟩ | exact ⟨e, fun _ => rfl⟩ | cases e
theorem silent {x : Prog (Late G) Late.Ans α} {J : α → Prop} (c : x.Calls (fun _ => true) 0) (l : Leaves J x) (h : τ) :
    Runs m.ok m.upd x h fun a h' => h' = h ∧ J a := Runs.quiet c l nofun

/-- The binder follows the memory. -/
theorem low_runs (X : G.Profile) (c : Ask S P ⊕ Own Y P) (n : Low S P) (h : τ) (i : n.1.salted → m.fixed h ∧ m.ready h) (o : m.okA c h) :
    Runs m.ok m.upd (low X c n) h fun r h' => h' = m.updA c r.1 h ∧ (r.2.1.salted → m.fixed h' ∧ m.ready h') := by
  have keep {J : Notes S P → Prop} {β : Type} {x : Prog (Late G) Late.Ans (β × Notes S P)} (c : x.Calls (fun _ => true) 0)
      (l : Leaves (fun r => r.2.salted = n.1.salted) x) : Runs m.ok m.upd x h fun r h' => h' = h ∧ (r.2.salted → m.fixed h' ∧ m.ready h') :=
    (m.silent c l h).mono fun r h' e => ⟨e.1, fun s => e.1 ▸ i (e.2 ▸ s)⟩
  have func (c : G.Both) (a) : n.1.salted → m.fixed (m.updB c a h) ∧ m.ready (m.updB c a h) := fun s =>
    ⟨(m.updB_keeps ..).1.2 (i s).1, (m.updB_keeps ..).2.2 (i s).2⟩
  rcases c with (c | _ | c | y | ⟨p, rid⟩ | _) | z
  · have f := func c
    rcases c with (_ | j | _ | _ | _ | _) | (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _
    case inl.func.inl.draw => exact ⟨o, fun a => ⟨rfl, fun _ => ⟨(m.drew_keeps ..).1.2 o.1, (m.drew_keeps ..).2.2 o.2⟩⟩⟩
    all_goals exact ⟨o, fun a => ⟨rfl, f a⟩⟩
  · exact ⟨o, fun _ => ⟨rfl, fun s => ⟨(m.fix_keeps h).1, (m.fix_keeps h).2.2 (i s).2⟩⟩⟩
  · refine Runs.map (mid := fun (r : _ × Notes S P) h' => h' = h ∧ (r.2.salted → m.fixed h' ∧ m.ready h')) ?_ fun _ _ e => e
    refine Runs.ite (fun s => ⟨i s.1, fun t => ?_⟩) fun _ => keep (J := fun _ => True) (cell_calls ..) (cell_salted ..)
    exact keep (J := fun _ => True) (x := n.1.lay c (t c.2.2.2) >>= fun v => v.cell c) (zero_bind (lay_calls ..) fun _ => cell_calls ..)
      (leaves_bind (lay_salted n.1 c (t c.2.2.2)) fun v e => by rw [← e]; exact cell_salted v c)
  · exact Runs.map (keep (J := fun _ => True) (leaf_calls ..) (leaf_salted ..)) fun _ _ e => e
  · refine Runs.map (mid := fun (r : _ × Notes S P) h' => h' = h ∧ (r.2.salted → m.fixed h' ∧ m.ready h')) ?_ fun _ _ e => e
    exact Runs.ite (fun s => ⟨i s, fun t => keep (J := fun _ => True) (gather_calls ..) (gather_salted ..)⟩) fun _ => ⟨rfl, i⟩
  · exact ⟨rfl, i⟩
  · refine Runs.map (m.silent (J := fun _ => True) ?_ (leaves_true _) h) fun _ _ e => ⟨e.1, e.1 ▸ i⟩
    simp only [keeps]; split
    exacts [trivial, (Calls.sample _ _).map]

variable {B : Type} {RB : B → Type}
/-- The memory once streams are named. -/
def settle (h : τ) : τ := if m.fixed h then h else m.fix h
def okD : (B ⊕ P.Look) ⊕ Down S P → τ → Prop
  | .inr (.run (.start ..) _), _ => True
  | .inr (.run c _), _ => loudC c = false
  | .inr (.draw ..), h => m.fixed h ∧ m.ready h
  | _, _ => True
def updD : (c : (B ⊕ P.Look) ⊕ Down S P) → Two (Two RB Look.Ans) Down.Ans c → τ → τ
  | .inr (.run (.start j x _) _), a, h => m.began j x (Option.map Prod.fst a) h
  | .inr (.draw j _), a, h => m.drew j a h
  | .inr (.fix _), _, h => m.settle h
  | _, _, h => h
variable (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams)
variable {Z} in
/-- The clerk has named keys when the streams are named, and salts come after this and after the key. -/
def Fits (s : Clerk S Z) (h : τ) : Prop := (m.fixed h ↔ s.2.2.isSome) ∧ ∀ j, s.2.1.1.count j ≠ 0 → m.fixed h ∧ m.ready h

theorem clerk_runs (c : (B ⊕ P.Look) ⊕ Down S P) (s : Clerk S Z) (h : τ) (i : m.Fits s h) (o : m.okD c h) :
    Runs m.okA m.updA (clerk T X I M opens Z F g c s) h fun r h' => h' = m.updD c r.1 h ∧ m.Fits r.2 h' := by
  have still {β : Type} {x : Code S P β} (c : x.Calls loudA 0) : Runs m.okA m.updA x h fun _ h' => h' = h :=
    (Runs.quiet c (leaves_true _) (m.quietA h)).mono fun _ _ e => e.1
  have soft (c : G.Call) (e : loudC c = false) : Runs m.okA m.updA ((fun o => (o.1, s.1, o.2, s.2.2)) <$> (inner X I M c s.2.1 : Code S P _)) h
      fun r h' => h' = h ∧ m.Fits (Z := Z) r.2 h' :=
    (Runs.quiet (inner_quiet X I M c _ e).1 (inner_quiet X I M c _ e).2 (m.quietA h)).map fun r h' e => ⟨e.1, e.1 ▸ ⟨i.1, fun j a => i.2 j (e.2 ▸ a)⟩⟩
  rcases c with c | x | ⟨c, runs⟩ | ⟨j, z⟩ | _ | z | _
  · exact (still (zero_via (o := fun _ => false) (fun _ _ => Calls.call_zero rfl 0) (Calls.none _ 0))).map fun _ _ e => ⟨e, e ▸ i⟩
  · refine Runs.ite (fun a => ⟨(if_pos (i.1.2 a)).symm, i⟩) fun a => ⟨trivial, fun hid => ⟨fun f => a (i.1.1 f), fun _ => ?_⟩⟩
    exact ⟨(if_neg fun f => a (i.1.1 f)).symm, iff_of_true (m.fix_keeps h).1 rfl, fun j b => ⟨(m.fix_keeps h).1, (m.fix_keeps h).2.2 (i.2 j b).2⟩⟩
  · cases c with
    | join | reply | verdict | aside => exact soft _ rfl
    | start j x priv =>
      refine Runs.map (mid := fun (r : Option (G.Dg × (G.H → G.Mac)) × G.Desk × G.Sim) h' => h' = m.began j x (r.1.map Prod.fst) h ∧ r.2.1.count = s.2.1.1.count) ?_ fun r h' e =>
        ⟨e.1, e.1 ▸ ⟨(m.began_keeps ..).1.trans i.1, fun l a => ⟨(m.began_keeps ..).1.2 (i.2 l (e.2 ▸ a)).1, (m.began_keeps ..).2.2 (i.2 l (e.2 ▸ a)).2⟩⟩⟩
      refine Runs.ite (fun _ => ⟨(m.began_none ..).symm, rfl⟩) fun a => (still (raw_quiet _)).bind fun _ h' e => ?_
      subst e
      refine Runs.bind (mid := fun (r : Option (G.Dg × (G.H → G.Mac)) × G.Desk × G.Sim) h'' => h'' = m.began j x (r.1.map Prod.fst) h' ∧ r.2.1.count = s.2.1.1.count) ?_ fun r h'' e => ?_
      · rw [Quiet.inner_start]
        refine ⟨i.2 j a, fun b => ?_⟩
        obtain _ | b := b
        · exact ⟨rfl, rfl⟩
        · refine (Runs.quiet (o := fun _ => true) (Quiet.started_silent ..) (P := fun r => r.1.map Prod.fst = some b.1 ∧ r.2.1.count = s.2.1.1.count)
            (leaves_map _ fun _ => ⟨rfl, rfl⟩) nofun).mono fun r h'' e => ⟨?_, e.2.2⟩
          rw [e.1, e.2.1]; rfl
      · split
        · exact ⟨trivial, fun _ => e⟩
        · exact e
    | _ => cases o
  · refine ⟨o, fun a => ⟨rfl, (m.drew_keeps ..).1.trans i.1, fun _ _ => ⟨(m.drew_keeps ..).1.2 o.1, (m.drew_keeps ..).2.2 o.2⟩⟩⟩
  · exact (still (Calls.ite (Calls.pure _ 0) (code_quiet _))).map fun _ _ e => ⟨e, e ▸ i⟩
  · exact (still (raw_quiet _)).map fun _ _ e => ⟨e, e ▸ i⟩
  · exact (still (clock_quiet g code_quiet rfl (fun _ => rfl) ..)).map fun _ _ e => ⟨e, e ▸ i⟩

variable {Z} in
/-- The invariant between the layer and the memory. -/
def Holds (h : τ) (s : Full S Z) : Prop :=
  (∀ j, (s.1.1.runs j).isSome → m.fixed h) ∧ m.Fits s.1.2 h ∧ (s.2.1.salted → m.fixed h ∧ m.ready h)
variable {m Z} {h : τ} {s : Full S Z}
theorem lay_runs (i : m.Holds h s) (c : (B ⊕ P.Look) ⊕ Top S P) {post : Two (Two RB Look.Ans) Top.Ans c → τ → Prop}
    (a : Runs m.okD (m.updD (RB := RB)) (Specified.gate T c s.1.1) h fun r h' => post r.1 h' ∧ ∀ j, (r.2.runs j).isSome → m.fixed h') :
    Runs m.ok m.upd (lay T X I M opens Z F g (.inl c) s) h fun r h' => post r.1 h' ∧ m.Holds h' r.2 :=
  (Runs.serve (fun n h => n.1.salted → m.fixed h ∧ m.ready h) (m.low_runs X)
    ((Runs.serve m.Fits (m.clerk_runs T X I M opens Z F g) a i.2.1).map (post := fun r h' => post r.1 h' ∧ (∀ j, (r.2.1.runs j).isSome → m.fixed h') ∧ m.Fits r.2.2 h')
      fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩) i.2.2).map fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2, e.2⟩
/-- A salt, once the key stands. -/
theorem draw_runs (i : m.Holds h s) (r : m.ready h) (j z) :
    Runs m.ok m.upd (lay T X I M opens Z F g (.inl (.inr (.draw j z))) s) h fun r h' => h' = m.drew j r.1 h ∧ m.Holds h' r.2 :=
  lay_runs T X I M opens F g i (.inr (.draw j z)) (post := fun a h' => h' = m.drew j a h) (Runs.ite
    (fun a => ⟨⟨i.1 j a, r⟩, fun _ => ⟨rfl, fun l b => (m.drew_keeps ..).1.2 (i.1 l b)⟩⟩) fun _ => ⟨(m.drew_none ..).symm, i.1⟩)
/-- A start. -/
theorem start_runs (i : m.Holds h s) (j x priv) : Runs m.ok m.upd (lay T X I M opens Z F g (.inl (.inr (.run (.start j x priv)))) s) h
    fun r h' => h' = m.began j x (Option.map Prod.fst r.1) h ∧ m.Holds h' r.2 :=
  lay_runs T X I M opens F g i (.inr (.run (.start j x priv))) (post := fun a h' => h' = m.began j x (Option.map Prod.fst a) h)
    ⟨trivial, fun _ => ⟨rfl, fun l b => (m.began_keeps ..).1.2 (i.1 l b)⟩⟩
/-- Before the key, a start does nothing. -/
theorem start_idle (i : m.Holds h s) (r : ¬ m.ready h) (j x priv) : lay T X I M opens Z F g (.inl (.inr (.run (.start j x priv)))) s = pure (none, s) := by
  have e : (begins X I M j x priv s.1.2.2.1 : Code S P _) = pure (none, s.1.2.2.1) := if_pos (by_contra fun a => r (i.2.1.2 j a).2)
  show _ <$> Prog.serve _ (_ <$> Prog.serve _ (_ <$> call (R := Two (Two RB Look.Ans) Down.Ans) (.inr (.run (.start j x priv) _))) _) _ = _
  rw [serve_map (clerk T X I M opens Z F g), serve_call, Quiet.clerk_start, e]
  rfl
end Memory

variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) {Z : P.Simulator B RB} (F : P.Dg → S.short.Fn) (g : S.long.Streams) (s : Full S Z)
theorem lay_store (k l v y) : lay T X I M opens Z F g (.inl (.inr (.run (.store k l v y)))) s = (·, s) <$> call (R := Late.Ans) (.inl (.inl (.store k l v y))) := rfl
theorem lay_result (j n) : lay T X I M opens Z F g (.inl (.inr (.run (.result j n)))) s = (·, s) <$> call (R := Late.Ans) (.inl (.inl (.result j n))) := rfl
/-- A salt is one call at most, and a refusal changes nothing. -/
theorem lay_draw (j z) : lay T X I M opens Z F g (.inl (.inr (.draw j z))) s = pure (none, s) ∨
    ∃ f : Option G.Dg → Full S Z, f none = s ∧ lay T X I M opens Z F g (.inl (.inr (.draw j z))) s = (fun a => (a, f a)) <$> call (R := Late.Ans) (.inl (.inl (.draw j))) := by
  by_cases a : (s.1.1.runs j).isSome
  · refine .inr ⟨fun a => ((s.1.1, s.1.2.1, (if a.isSome then { s.1.2.2.1.1 with count := update s.1.2.2.1.1.count j (s.1.2.2.1.1.count j + 1) } else s.1.2.2.1.1,
      s.1.2.2.1.2), s.1.2.2.2), { s.2.1 with salted := s.2.1.salted ∨ a.isSome }, s.2.2), by simp, ?_⟩
    simp only [lay, counter, Specified.gate, if_pos a]; rfl
  · left; simp only [lay, counter, Specified.gate, if_neg a]; rfl

/-- The adversary's own calls leave the memory, or name the streams. -/
theorem post_runs {V : Build G} {m : Memory G τ} {h : τ} {s : Full V.S V.O.simulator} (F g) (i : m.Holds h s) (z : V.Post) :
    Runs m.ok m.upd (lay V.T X V.I M V.O.opens V.O.simulator F g z.call s) h fun r h' => (h' = h ∨ h' = m.fix h) ∧ m.Holds h' r.2 := by
  have top (c) := @Memory.lay_runs G _ V.Y V.S V.P τ m _ _ V.T X V.I M V.O.opens _ F g h s i c fun _ h' => h' = h ∨ h' = m.fix h
  cases z with
  | join | reply | verdict => exact top _ ⟨rfl, fun _ => ⟨.inl rfl, i.1⟩⟩
  | hash | clock => exact top _ ⟨trivial, fun _ => ⟨.inl rfl, i.1⟩⟩
  | stream j a x =>
    refine top _ ?_
    simp only [Specified.gate]; split
    · exact Runs.ite (fun _ => ⟨trivial, fun _ => ⟨.inl rfl, i.1⟩⟩) fun _ => ⟨.inl rfl, i.1⟩
    · exact ⟨.inl rfl, i.1⟩
  | admit j n =>
    refine top _ ⟨trivial, fun a => ?_⟩
    obtain _ | a := a
    · exact ⟨.inl rfl, i.1⟩
    · refine Runs.ite (fun _ => ⟨trivial, fun _ => ?_⟩) fun _ => ⟨.inl rfl, i.1⟩
      show (m.settle h = h ∨ m.settle h = m.fix h) ∧ ∀ l, _ → m.fixed (m.settle h)
      unfold Memory.settle; split
      exacts [⟨.inl rfl, fun _ _ => ‹_›⟩, ⟨.inr rfl, fun _ _ => (m.fix_keeps h).1⟩]
  | setup c =>
    refine top _ ?_
    rcases c with c | n | ⟨n, l, y⟩
    · exact ⟨trivial, fun _ => ⟨.inl rfl, i.1⟩⟩
    · refine ⟨trivial, fun a => ⟨.inl rfl, ?_⟩⟩
      obtain _ | a := a
      · exact i.1
      · dsimp only; split <;> exact i.1
    · refine Runs.ite (fun _ => ⟨trivial, fun a => ?_⟩) fun _ => ⟨trivial, fun _ => ⟨.inl rfl, i.1⟩⟩
      obtain _ | a := a
      · exact ⟨.inl rfl, i.1⟩
      · exact Runs.ite (fun _ => ⟨.inl rfl, i.1⟩) fun _ => ⟨trivial, fun _ => ⟨.inl rfl, i.1⟩⟩
  | fn y =>
    obtain ⟨x, κ, (_ | _ | _ | _ | _) | l⟩ := y
    · refine Runs.map (mid := fun r h' => (h' = h ∧ r.1.2 = s.1) ∧ (r.2.1.salted → m.fixed h' ∧ m.ready h')) ?_ fun r h' e =>
        ⟨.inl e.1.1, e.1.1 ▸ e.1.2 ▸ i.1, e.1.1 ▸ e.1.2 ▸ i.2.1, e.2⟩
      refine Runs.serve (fun (n : Low V.S V.P) h => n.1.salted → m.fixed h ∧ m.ready h) (m.low_runs X)
        (post := fun (r : _ × Gate G V.P × Clerk V.S V.O.simulator) h' => h' = h ∧ r.2 = s.1) ?_ i.2.2
      exact ⟨trivial, fun _ => ⟨rfl, rfl⟩⟩
    all_goals exact ⟨.inl rfl, i⟩

end MoulinTables.Opened.Step
