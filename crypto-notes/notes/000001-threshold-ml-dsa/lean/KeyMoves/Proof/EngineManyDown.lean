import KeyMoves.Proof.EngineManyBook
import MoulinCores.Proof.Cells
import MoulinCores.Proof.Engine.Runs.Joined

/-! # One move through the translators, on a book and a vault -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs coupled_seq coupled_binds)
open MoulinCores.Run.Swap (costs_each costs_forM)
open MoulinTables (Book Vault Call KeyTest keeper)
open MoulinTables.Wire (Desk Notes)
open MoulinTables.Run.Frame (Copy Turn ideal')
open MoulinTables.Wire.Ends (costs_fake costs_unlock costs_look costs_foldlM)

theorem coupled_zero {Y α σ τ : Type} {A : Y → Type} {c : Y → ℕ} {h : (x : Y) → σ → PMF (A x × σ)} {h' : (x : Y) → τ → PMF (A x × τ)} {Rel : σ → τ → Prop}
    (hh : ∀ x s t, c x = 0 → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t)) {p : Prog Y A α} (hp : Costs c p 0) {s t}
    (hs : Rel s t) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact coupled_binds l fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    refine coupled_seq (hh x s t (Nat.le_zero.1 hp.1) hs) fun r r' e => ?_
    have := ih r.1 ((hp.2 r.1).le (Nat.sub_le ..)) e.2
    rwa [e.1] at this ⊢
theorem coupled_and {α β : Type} {Rel : α → β → Prop} {I : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') (h : ∀ a ∈ p.support, I a) :
    Coupled (fun a b => Rel a b ∧ I a) 1 0 p p' := fun F F' h1 hF => by
  refine le_trans (mean_mono _ fun a ha => (if_pos (h a ha)).ge) (c (fun a => if I a then F a else 0) F' (fun a => ?_) fun a b r => ?_)
  · split; exacts [h1 a, zero_le_one]
  · split; exacts [hF a b ⟨r, ‹_›⟩, zero_le]
theorem law_fixed {Y α σ : Type} {A : Y → Type} (h : (x : Y) → σ → PMF (A x × σ)) (g : Bytes → Out) (p : P α) (s : σ) :
    lawWith h (p.via fun z => pure (g z)) s = (fixed (V := fun _ => Out) g p).map (·, s) := by
  induction p using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, fixed_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, fixed_bind, fixed_sample, PMF.map_bind, ih]
  | hc z k ih => simp only [via_bind, via_call, pure_bind, fixed_bind, fixed_call, PMF.pure_bind]; exact ih _

/-- A call of the ideal steps under the cap `N`. -/
def bookAt {p : MoulinTables.Profile} (C F : Finset p.Party) (N : ℕ) (key : KeyOnly.Key) (g : Bytes → Out) (y : Call p) (b : Book p × Vault p) :
    PMF (y.Reply × Book p × Vault p) :=
  (fixed (V := fun _ => Out) g ((Book.step C F N y b.1).serve (keeper key) b.2)).map fun r => (r.1.1, r.1.2, r.2)
theorem bookAt_core {p : MoulinTables.Profile} {C F : Finset p.Party} {N key g} (hk : KeyTest key.2) (y : Call p) (b) : ∀ r ∈ (bookAt C F N key g y b).support,
    core r.2.1 = (core b.1).next C N (keyOf y r.1) y ∧ ((core b.1).Fine → y = .key → keyOf y r.1 ≠ none) := by
  intro r hr
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ⟨?_, ?_⟩
  · rw [fixed_eq_lawWith] at ho
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact lawWith_leaves (Spend.leaves_serve (step_core C F N y b.1) _ _) _ o' ho'
  · rintro f rfl
    simp only [Book.step] at ho
    split at ho
    · cases (PMF.mem_support_pure_iff ..).1 ho; nofun
    · split at ho
      · exact (f ⟨‹_›, ‹_›⟩).elim
      · simp only [serve_map, MoulinTables.vault, serve_call, keeper, Vault.answer, if_pos hk, fixed_map, fixed_sample] at ho
        obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
        cases (PMF.mem_support_pure_iff ..).1 ho'; nofun

namespace Team
variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) (g : Bytes → Out)
abbrev DownCall := (Bytes ⊕ Call t.p) ⊕ t.Own
abbrev DownReply : t.DownCall → Type := Two (Two (fun _ => Out) Call.Reply) (Own.Val t)
def books : (c : t.DownCall) → Book t.p × Vault t.p → t.OwnCode (t.DownReply c × Book t.p × Vault t.p)
  | .inl (.inl z), b => pure (g z, b) | .inl (.inr y), b => t.stepBook Q key g y b | .inr z, b => (·, b) <$> t.own z
abbrev Under := (Book t.p × Vault t.p) × Common.Tab (Own.Val t)
def lawDown : (c : t.DownCall) → t.Under → PMF (t.DownReply c × t.Under) := under (ro (Own.law t)) (t.books Q key g)
theorem lawDown_hash (z s) : t.lawDown Q key g (.inl (.inl z)) s = .pure (g z, s) := PMF.pure_map ..
theorem lawDown_book (y s) : t.lawDown Q key g (.inl (.inr y)) s = (bookAt t.C t.C'.1 Q key g y s.1).map fun r => (r.1, r.2, s.2) := by
  simp only [lawDown, under, books, stepBook, lawWith_map, law_fixed, bookAt, PMF.map_comp]; rfl
theorem lawDown_own (z s) : t.lawDown Q key g (.inr z) s = (ro (Own.law t) z s.2).map fun r => (r.1, s.1, r.2) := by
  simp only [lawDown, under, books, own, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem ideal_answer (x : t.Move) (s : t.Below) (u : t.Under) : (t.envIdeal Q key g).answer (.inr x) ((s, u.1), u.2) =
    (lawWith (t.lawDown Q key g) (t.down Q x s) u).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2) := by
  have e : t.stepIdeal Q key g (.inr x) (s, u.1) = (fun r => (r.1.1, r.1.2, r.2)) <$> (t.down Q x s).serve (t.books Q key g) u.1 := by
    refine congrArg (fun h => (fun r : (_ × _) × _ => (r.1.1, r.1.2, r.2)) <$> (t.down Q x s).serve h u.1) (funext fun c => ?_)
    rcases c with (z | z) | z <;> rfl
  simp only [under, e, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
def ask (c : t.DownCall) : t.Down (t.DownReply c) := call c
def emb : (z : (Bytes ⊕ Call t.p) ⊕ MoulinTables.Wire.Table t.F.R) → t.Down (Two (Two (fun _ => Out) Call.Reply) MoulinTables.Wire.Table.Val z)
  | .inl z => t.ask (.inl z) | .inr z => t.ask (.inr (.inl (.inr z)))
def relays : (c : (Bytes ⊕ MoulinTables.Wire.Move t.F.R) ⊕ t.G.Hash) → Desk t.F.R × Notes t.F.R →
    t.Down (Two (Two (fun _ => Out) MoulinTables.Wire.Move.Reply) (SeedEngine.Setting.Hash.Ans _) c × Desk t.F.R × Notes t.F.R)
  | .inl (.inl z), d => (·, d) <$> t.ask (.inl (.inl z))
  | .inl (.inr y), d => (MoulinTables.Wire.relay t.C t.C'.1 Q y d).via t.emb
  | .inr z, d => (·, d) <$> t.ask (.inr (.inl (.inl z)))
def copies : (c : Bytes ⊕ t.F.Turn t.C t.C' t.G.Adv) → t.F.Copy t.C t.C' →
    t.F.Relay t.C t.C' (Two (fun _ => Out) (Turn.Reply ℕ (SeedEngine.Setting.Adv.Ans _)) c × t.F.Copy t.C t.C')
  | .inl z, c => (·, c) <$> MoulinTables.Run.Frame.relay (.inl z) | .inr y, c => Copy.move t.X y c
theorem down_eq (x s) : t.down Q x s = (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$> ((t.through x s.1.1).serve t.copies s.1.2).serve (t.relays Q) s.2 := by
  unfold down
  congr 2
theorem down_commit (j a s) : t.down Q (.commit j a) s =
    (fun r => (r.1, s.1, r.2)) <$> (MoulinTables.Wire.relay t.C t.C'.1 Q (.commit j a) s.2).via t.emb := by
  simp only [down_eq, through, serve_map, serve_call, copies, Copy.move, MoulinTables.Run.Frame.relay, relays, Functor.map_map]

/-! ## Moves that send no Commit -/
def onRun : Bytes ⊕ t.F.Turn t.C t.C' t.G.Adv → ℕ | .inr (.commit ..) => 1 | _ => 0
def onRelay : (Bytes ⊕ MoulinTables.Wire.Move t.F.R) ⊕ t.G.Hash → ℕ | .inl (.inr (.commit ..)) => 1 | _ => 0
def onBook : Bytes ⊕ Call t.p → ℕ | .inr (.commit ..) => 1 | _ => 0
theorem calm_relay {x : t.Move} (hx : ∀ j a, x ≠ .commit j a) (s c) : Costs t.onRelay ((t.through x s).serve t.copies c) 0 := by
  have i (x named) : Costs t.onRelay (ideal' (F := t.F) (C := t.C) (C' := t.C') x named) 0 := Costs.map ⟨le_rfl, fun _ => trivial⟩
  have n {β} (x : Prog t.G.Hash (SeedEngine.Setting.Hash.Ans _) β) : Costs t.onRelay (MoulinTables.Run.Frame.inner x) 0 := by
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x 0)
    exact fun z => ⟨le_rfl, fun _ => trivial⟩
  have touch (s : t.F.Copy t.C t.C') (rid) : Costs t.onRelay (s.touch rid) 0 := by
    unfold Copy.touch
    exact Costs.ite trivial ((costs_each fun _ => (i ..).map).bind (fun _ => (costs_each fun _ => (i ..).map).bind (fun _ =>
      (costs_each (k := 0) fun a => i (.coin (t.F.name rid a)) _).bind (fun _ => (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind
        (fun _ => Costs.pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
  refine Costs.serve (c := t.onRun) ?_ ?_ c
  · rintro (z | z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | x | z) s
    · exact Costs.map ⟨le_rfl, fun _ => trivial⟩
    all_goals simp only [copies, Copy.move, onRun]
    · exact Costs.map ⟨le_rfl, fun _ => trivial⟩
    · exact Costs.ite trivial ((i ..).bind (fun _ => Costs.pure _ 0) le_rfl)
    · trivial
    · exact Costs.ite (touch ..).map trivial
    · exact Costs.ite trivial (n _).map
    · refine Costs.ite ((n _).bind (b := 0) (fun r => ?_) le_rfl) trivial
      split
      exacts [(touch ..).map, trivial]
    · split
      · exact ((costs_forM (fun _ => i ..) _).le (by simp)).map
      · trivial
    · exact Costs.map ⟨le_rfl, fun _ => trivial⟩
    · exact Costs.map ⟨le_rfl, fun _ => trivial⟩
    · exact Costs.ite (Costs.map ⟨le_rfl, fun _ => trivial⟩) trivial
    · cases z
      case fix => trivial
      all_goals exact (n _).map
  · have sim {β : Type} (x : t.G.Acts β) : Costs t.onRun (x.via fun z => call (R := Two (fun _ => Out)
        (Turn.Reply (F := t.F) (C := t.C) (C' := t.C') ℕ (SeedEngine.Setting.Adv.Ans t.G))) (.inr (.engine z))) 0 := by
      refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x 0)
      exact fun z => ⟨le_rfl, fun _ => trivial⟩
    rcases x with z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z | _ | _ | _
    case commit => exact (hx _ _ rfl).elim
    case start =>
      refine Costs.bind (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ (fun a => ?_) le_rfl
      obtain _ | ⟨rid, n⟩ := a
      · trivial
      · exact Costs.bind (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ (fun _ => (sim _).map) le_rfl
    all_goals first | exact sim _ | exact Costs.map ⟨le_rfl, fun _ => trivial⟩
theorem calm_copy (F y r B) : Costs (Sum.elim t.onBook fun _ => 0) (MoulinTables.Wire.copy (R := t.F.R) t.C Q F y r B) 0 :=
  (copy_quiet t.C F Q y r B).mono (by rintro ((z | z) | z) <;> first | exact le_rfl | (cases z <;> first | exact le_rfl | exact zero_le_one)) le_rfl
theorem calm_emb {β} {d : MoulinTables.Wire.Relay t.F.R β} (h : Costs (Sum.elim t.onBook fun _ => 0) d 0) : Costs (Sum.elim t.onBook fun _ => 0) (d.via t.emb) 0 :=
  Costs.via (by rintro (z | z) <;> exact ⟨le_rfl, fun _ => trivial⟩) h
theorem calm_book {x : t.Move} (hx : ∀ j a, x ≠ .commit j a) (s) : Costs (Sum.elim t.onBook fun _ => 0) (t.down Q x s) 0 := by
  rw [down_eq]
  have key : ∀ c d, t.onRelay c = 0 → Costs (Sum.elim t.onBook fun _ => 0) (t.relays Q c d) 0 := by
    rintro ((z | y) | z) ⟨W, M⟩ e
    · exact Costs.map ⟨le_rfl, fun _ => trivial⟩
    swap
    · exact Costs.map ⟨le_rfl, fun _ => trivial⟩
    refine t.calm_emb ?_
    cases y with
    | hash z => exact Costs.map (by cases M.set z; exacts [costs_look _, trivial])
    | commit => cases e
    | «show» j n i k =>
      simp only [MoulinTables.Wire.relay]
      cases W.kitAt j n i with
      | none => trivial
      | some κ => exact Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.ite (Costs.bind (a := 0) (b := 0) (Costs.call le_rfl)
          (fun _ => (t.calm_copy Q ..).map) le_rfl) trivial) le_rfl
    | call x named =>
      simp only [MoulinTables.Wire.relay]
      split
      swap
      · trivial
      rename_i ad
      refine Costs.bind (a := 0) (b := 0) ⟨by cases x <;> first | exact le_rfl | exact ad.elim, fun _ => trivial⟩
        (fun r => Costs.bind (a := 0) (b := 0) (t.calm_copy Q ..) (fun o => ?_) le_rfl) le_rfl
      split
      · rename_i j l chals _
        refine Costs.bind (a := 0) (b := 0) (costs_fake ..) (fun o => ?_) le_rfl
        cases l with
        | step v =>
          refine Costs.bind (a := 0) (b := 0) (Costs.le (costs_foldlM (a := 0) (fun M i => ?_) _ _) (by simp)) (fun _ => trivial) le_rfl
          refine Costs.ite (Costs.bind (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ (fun z => ?_) le_rfl) trivial
          cases z
          exacts [trivial, costs_unlock ..]
        | _ => trivial
      · trivial
  have := t.calm_relay hx s.1.1 s.1.2
  generalize (t.through x s.1.1).serve t.copies s.1.2 = p, s.2 = d at this
  refine Costs.map ?_
  induction p generalizing d with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b _ (this b hb)
  | ask c k ih => exact Costs.bind (key c d (Nat.le_zero.1 this.1)) (fun r => ih r.1 _ ((this.2 r.1).le (Nat.sub_le ..))) le_rfl
end Team

end KeyMoves.OnEngine
