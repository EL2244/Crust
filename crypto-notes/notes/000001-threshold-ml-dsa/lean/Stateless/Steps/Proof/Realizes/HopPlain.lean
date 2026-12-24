import Stateless.Steps.Proof.Realizes.HopRun
/-! # The operations on streams, MACs and pads run in step -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (extends_refl)

variable {P : Setup} {α γ : Type} (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop)
/-- After a step the ideal state is dead, or the answers agree and the invariant holds. -/
def After (r : α × PTab P) (r' : (α × Mem P) × Tabs P) : Prop :=
  St.Dead (r'.1.2, r'.2) ∨ (r.1 = r'.1.1 ∧ Tied J held r.2 (r'.1.2, r'.2))
/-- A program under `ahead` and an ideal step run in step. -/
def Pairs (p : Prog (Plain P) (Plain.Reply P) α) (m : Step P α) : Prop := ∀ T g β, Tied J held T (g, β) →
  Cp (After J held) (lawWith (ro (Plain.law P)) p T) (lawWith (base Cl) (m.run g) β)
variable {J held Cl}
attribute [local irreducible] Fintype.decidablePiFintype
theorem Tied.keeps {T : PTab P} {g : Mem P} {β : Tabs P} (h : Tied J held T (g, β)) : Keeps g :=
  fun VP e => ((h.piece (.proof VP)).1 e).names
theorem Tied.mark {T : PTab P} {g : Mem P} {β : Tabs P} (h : Tied J held T (g, β)) (b : Prop) :
    Tied J held T (g, { β with bad := b }) := h.step (A := fun _ => False) (.refl T) (.mark β b) (.refl g) h.pub fun _ => False.elim
/-- The invariant does not read the MACs given or tested. -/
theorem Tied.log {T : PTab P} {g : Mem P} {β : Tabs P} (h : Tied J held T (g, β)) (i t e) :
    Tied J held T ((⟨i, t, g.1.etas, e, g.1.names⟩, g.2), β) :=
  h.step (A := fun _ => False) (.refl T) (.refl β) ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    h.pub fun _ => False.elim
theorem dead_clashed (g : Mem P) (β : Tabs P) : St.Dead (clashed g, β) := .inl trivial
/-- A step that notes a clash. -/
theorem after_clashed (p : PMF (α × PTab P)) (a : α) (g : Mem P) (β : Tabs P) :
    Cp (After J held) p (lawWith (base Cl) (pure (a, clashed g)) β) :=
  Cp.right _ fun r hr _ => .inl (by rw [mem_lawWith_pure.1 hr]; exact dead_clashed g β)
namespace Pairs
theorem pure (a : α) : Pairs J held Cl (Pure.pure a) (Pure.pure a) := fun _ _ _ h => Coupled.pure (.inr ⟨rfl, h⟩)
theorem calls (q : OnCalls P α) : Pairs J held Cl (q.via (along plainRo)) (liftM (q.via pub)) := fun T g β h => by
  rw [lift_run, lawWith_map]
  exact Cp.map_right (pub_tied Cl q h)
theorem bind {p : Prog (Plain P) (Plain.Reply P) α} {f : α → Prog (Plain P) (Plain.Reply P) γ} {m : Step P α} {k : α → Step P γ}
    (a : Pairs J held Cl p m) (b : ∀ x, Pairs J held Cl (f x) (k x)) (gm : Grows m) (gk : ∀ x, Grows (k x)) :
    Pairs J held Cl (p >>= f) (m >>= k) := fun T g β h => by
  rw [st_bind, lawWith_seq, lawWith_seq]
  refine (a T g β h).bind fun r _ r' hr' e => ?_
  rcases e with e | ⟨e, e'⟩
  · refine Cp.right _ fun z hz _ => .inl ?_
    have := (gk _).le Cl (gm.le Cl h.keeps β r' hr').1.2 _ z hz
    exact dead_mono this.1.1 this.2 e
  · rw [e]; exact b _ _ _ _ e'
theorem map {p : Prog (Plain P) (Plain.Reply P) α} {m : Step P α} (f : α → γ) (a : Pairs J held Cl p m) :
    Pairs J held Cl (f <$> p) (f <$> m) := fun T g β h => by
  rw [StateT.run_map, lawWith_map, lawWith_map]
  exact Coupled.map ((a T g β h).imp fun r r' e => e.imp id fun e => ⟨congrArg f e.1, e.2⟩)
end Pairs

theorem pairs_ro (x : Call P) : Pairs J held Cl (onPlain J held (.ro x)) (answer J held (.ro x)) := by
  have := Pairs.calls (J := J) (held := held) (Cl := Cl) (call x)
  rwa [via_call, via_call] at this

theorem pairs_stream (j : Party) (V : B64) : Pairs J held Cl (onPlain J held (.stream j V)) (answer J held (.stream j V)) := by
  by_cases c : j = J
  · subst c
    intro T g β h
    have e : T (.inr (.adder j V)) = β.S V := h.piece (.stream V)
    rw [answer, if_pos rfl, lift_run, lawWith_map, lawWith_call, onPlain, Core.run, plainDraw_hidden (x := .adder j V) (fun c => c rfl),
      lawWith_call, base, PMF.map_comp]
    cases s : β.S V with
    | some v => rw [ro_some _ (e.trans s), ro_some (V := fun _ => Planes) _ s, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, h⟩)
    | none =>
      rw [ro_new _ (e.trans s), ro_new (V := fun _ => Planes) _ s, PMF.map_comp]
      refine Cp.maps _ fun v => .inr ⟨rfl, ?_⟩
      dsimp only [comp]
      refine h.one (.stream V) (.draw (e.trans s) (by rfl) v) ⟨extends_refl _, extends_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl,
        fun W n => put_ne (V := fun _ => Planes) _ (fun e => n (by rw [e])) _⟩ (.refl g) ?_ ?_
      · rw [pubOf_draw]; exact h.pub
      · exact (put_self ..).trans (put_self (V := fun _ => Planes) ..).symm
  · rw [answer, if_neg c, onPlain, Core.run, plainDraw_held (x := .adder j V) c]; exact .pure _

/-! ## MACs -/
theorem read_held {x : Mac P} (h : x.key.HeldBy J) : x.read (plainDraw J held) = pure (x.named held) := by
  cases x <;> exact plainDraw_held h
/-- A hidden MAC is its cell. -/
theorem mac_tied {x : Mac P} (hk : ¬ x.key.HeldBy J) {T : PTab P} {g : Mem P} {β : Tabs P} (h : Tied J held T (g, β)) :
    Cp (fun r r' => r.1 = r'.1 ∧ Tied J held r.2 (g, r'.2) ∧ r'.2.C (.mac x) = some r.1)
      (lawWith (ro (Plain.law P)) (x.read (plainDraw J held)) T) (lawWith (base Cl) (cell (.mac x)) β) := by
  have e := h.piece (.mac x)
  cases x
  all_goals
    simp only [Piece, Mac.read] at e
    rw [Mac.read, plainDraw_hidden (by exact hk), lawWith_call]
    cases c : β.C (.mac _) with
    | some s => rw [cell_old Cl c, ro_some _ (e.trans c)]; exact Coupled.pure ⟨rfl, h, c⟩
    | none =>
      rw [cell_new Cl c, ro_new _ (e.trans c)]
      refine Cp.maps _ fun s => ?_
      dsimp only
      refine ⟨rfl, h.one (.mac _) (.draw (e.trans c) (by rfl) s) (.cell c (by rfl) s) (.refl g) ?_ ?_, put_self ..⟩
      · rw [pubOf_draw]; exact h.pub.more (fun _ _ => id) (fun _ _ => id) (extends_put c s) fun x _ => ⟨rfl, rfl⟩
      · simp only [Piece, Mac.read, put_self]
theorem pairs_issue (x : Mac P) : Pairs J held Cl (onPlain J held (.issue x)) (answer J held (.issue x)) := by
  by_cases c : x.key.HeldBy J
  · rw [answer, if_pos c, onPlain, Core.run, read_held c]; exact .pure _
  · intro T g β h
    rw [issue_run c, lawWith_map]
    exact Cp.map_right ((mac_tied c h).imp fun r r' e => .inr ⟨e.1, e.2.1.log ..⟩)
theorem pairs_check (x : Mac P) (t : B32) : Pairs J held Cl (onPlain J held (.check x t)) (answer J held (.check x t)) := by
  by_cases c : x.key.HeldBy J
  · rw [answer, if_pos c, onPlain, Core.run, read_held c]; exact .pure _
  · intro T g β h
    rw [check_run c, lawWith_map, onPlain, Core.run, lawWith_map]
    refine Coupled.map ((mac_tied c h).imp fun r r' e => ?_)
    unfold After
    dsimp only
    split_ifs
    · exact .inr ⟨by rw [e.1], e.2.1⟩
    · rcases Classical.em (t = r.1) with rfl | n
      · exact .inl (.inr (.inr (.inr (.inl ⟨_, List.mem_cons_self, e.2.2⟩))))
      · exact .inr ⟨eq_false n, e.2.1.log ..⟩

/-! ## Pads -/
theorem pairs_pad (i l : Party) (V : B64) (b : Body P) : Pairs J held Cl (plainDraw J held (.pad i l V)) (padOf J held i l V b) := by
  by_cases c : (KeyName.pair s(i, l)).HeldBy J
  · rw [padOf, if_pos c, plainDraw_held (x := .pad i l V) c]; exact .pure _
  intro T g β h
  rw [padOf_run c, lawWith_map, plainDraw_hidden (x := .pad i l V) c, lawWith_call]
  have e := h.piece (.pad i l V)
  cases s : g.2.chan (i, l, V) with
  | some b₀ =>
    obtain ⟨u, h₁, h₂⟩ := e.2 b₀ s
    rw [pt_old Cl rfl h₁, ro_some _ h₂, PMF.pure_map]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    have : linked g (i, l, V) b₀ = g := by rw [linked, ← s, update_eq_self]
    simpa only [Option.getD_some, this] using h.mark _
  | none =>
    obtain ⟨h₁, h₂⟩ := e.1 s
    rw [pt_new Cl rfl h₁, ro_new _ h₂, PMF.map_comp]
    have two : Cp (fun v u : Body P => v = u - b) (Draw.law P (.pad i l V)) (Pt.law P (.u i l V)) :=
      @Cp.unifs _ _ (_) ⟨b⟩ (_) ⟨b⟩ (Equiv.subRight b)
    refine Coupled.map (two.imp fun v u e => .inr ⟨e, ?_⟩)
    dsimp only [comp, Option.getD_none]
    refine h.one (.pad i l V) (.draw h₂ (by rfl) v) (.pt h₁ (fun _ e => (Option.some.inj e).symm) u _) ⟨fun i' l' V' n => ?_,
      fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩ ?_ ⟨fun n => ?_, fun b' n => ⟨u, put_self .., ?_⟩⟩
    · exact update_of_ne (fun e => n (by cases e; rfl)) _ _
    · rw [pubOf_draw]
      exact h.pub.more (fun _ _ => id) (extends_put h₁ u) (fun _ _ => id) fun x _ => ⟨rfl, put_ne _ (by simp) _⟩
    · exact absurd rfl (update_none n).1
    · dsimp only [linked] at n
      rw [update_self] at n
      rw [put_self, e, Option.some.inj n]

/-! ## The MAC on masks -/
theorem mac_split (Δ b : P.F.E) (η : Tops) : P.mac (Δ, b) η = b + P.mac (Δ, 0) η := by simp [Setup.mac]
theorem pairs_etaMac (j : Party) (V : B64) (η : Tops) :
    Pairs J held Cl (onPlain J held (.etaMac j V η)) (answer J held (.etaMac j V η)) := by
  by_cases c : j = J
  swap
  · rw [answer, if_pos c, onPlain, Core.run, plainDraw_held (x := .etaKey j V) c]; exact .pure _
  subst c
  intro T g β h
  rw [etaMac_run, onPlain, Core.run, lawWith_map, plainDraw_hidden (x := .etaKey j V) (fun c => c rfl), lawWith_call, lawWith_seq]
  have e := h.piece (.eta V)
  cases s : g.1.etas V with
  | some η₀ =>
    obtain ⟨t, Δ, h₁, h₂, h₃⟩ := e.2 η₀ s
    rw [pt_old Cl rfl h₁, PMF.pure_bind, lawWith_map, cell_old Cl (by exact h₂), ro_some _ h₃, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ?_
    rcases Classical.em (η₀ = η) with rfl | n
    · exact .inr ⟨by rw [mac_split, sub_add_cancel], by simpa only [Option.elim, unless', if_pos] using h.mark _⟩
    · exact .inl (by simpa only [Option.elim, unless', if_neg n] using dead_clashed g _)
  | none =>
    obtain ⟨h₁, h₂, h₃⟩ := e.1 s
    have two : ∀ f : P.F.E → P.F.E → (P.F.E × Mem P) × Tabs P, ((unif P.F.E).bind fun t => (unif P.F.E).map (f t)) =
        (unif (P.F.E × P.F.E)).map fun x => f x.1 x.2 := fun f => by
      simp only [unif_prod, PMF.map_bind, PMF.map_comp]; rfl
    rw [pt_new Cl rfl h₁, PMF.bind_map, ro_new _ h₃, PMF.map_comp]
    simp only [comp_def, lawWith_map]
    rw [funext fun t => congrArg _ (cell_new Cl (β := after Cl β (.tag V) t (put β.T (.tag V) t)) h₂)]
    simp only [PMF.map_comp, comp_def]
    erw [two]
    let k : P.F.E × P.F.E ≃ P.F.E × P.F.E := ⟨fun x => (x.2, x.1 - P.mac (x.2, 0) η), fun y => (y.2 + P.mac (y.1, 0) η, y.1),
      fun _ => by simp, fun _ => by simp⟩
    refine Coupled.map ((Cp.unifs k).imp fun v u e => .inr ⟨?_, ?_⟩)
    · rw [e]; exact (mac_split ..).trans (sub_add_cancel ..)
    dsimp only [Option.elim]
    refine h.one (.eta V) (.draw h₃ (by rfl) v) ((InTabs.pt h₁ (fun _ e => (Option.some.inj e).symm) u.1 _).trans
      (.cell (c := .delta V) (by exact h₂) (by rfl) u.2)) ?_ ?_ ⟨fun n => ?_, fun η' n => ⟨u.1, u.2, put_self .., put_self .., ?_⟩⟩
    · constructor <;> dsimp only [masked]
      exacts [fun _ _ _ _ => rfl, fun W n => update_of_ne (fun e => n (by rw [e])) _ _, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩]
    · rw [pubOf_draw]
      exact h.pub.more (fun _ _ => id) (extends_put h₁ _) (extends_put h₂ _) fun x _ => ⟨rfl, put_ne _ (by simp) _⟩
    · dsimp only [masked] at n; exact absurd rfl (update_none n).1
    · dsimp only [masked] at n
      rw [update_self] at n
      obtain rfl : η = η' := Option.some.inj n
      rw [put_self, e]; rfl
theorem pairs_etaCheck (j : Party) (V : B64) (η : Tops) (t : P.F.E) :
    Pairs J held Cl (onPlain J held (.etaCheck j V η t)) (answer J held (.etaCheck j V η t)) := by
  by_cases c : j = J
  swap
  · rw [answer, if_pos c, onPlain, Core.run, plainDraw_held (x := .etaKey j V) c]; exact .pure _
  subst c
  intro T g β h
  rw [etaCheck_run]
  cases s : g.1.etas V with
  | none => exact after_clashed _ _ _ _
  | some η₀ =>
    obtain ⟨t₀, Δ, h₁, h₂, h₃⟩ := (h.piece (.eta V)).2 η₀ s
    rw [onPlain, Core.run, lawWith_map, plainDraw_hidden (x := .etaKey j V) (fun c => c rfl), lawWith_call, ro_some _ h₃, PMF.pure_map,
      Option.elim]
    rcases Classical.em (η₀ = η) with rfl | n
    · rw [if_pos rfl, lawWith_map, pt_old Cl rfl h₁, PMF.pure_map]
      exact Coupled.pure (.inr ⟨by rw [mac_split, sub_add_cancel], h.mark _⟩)
    · rw [if_neg n]
      refine Coupled.pure ?_
      rcases Classical.em (t = P.mac (Δ, t₀ - P.mac (Δ, 0) η₀) η) with e | e
      · exact .inl (.inr (.inr (.inr (.inr ⟨_, List.mem_cons_self, η₀, t₀, Δ, s, h₁, h₂, e⟩))))
      · exact .inr ⟨eq_false e, h.log ..⟩
end Stateless.Steps.Ops.Hop
