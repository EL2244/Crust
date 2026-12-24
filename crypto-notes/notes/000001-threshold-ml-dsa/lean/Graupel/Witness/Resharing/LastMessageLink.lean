import Graupel.Witness.Resharing.Game
import Graupel.Witness.Resharing.LastMessageSpec
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: a run of the game of signing is a run at committee 0 -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_pure sure_skip answers)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans} {α : Type}
attribute [local irreducible] rings

/-! ## Programs with fixed answers -/
section
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {f : (z : Z) → V z} {f' : (z : Z') → V' z} {p : Prog Z V α}
theorem sure_via {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z P, Sure f' (r z) P ↔ P (f z)) {P} : Sure f' (p.via r) P ↔ Sure f p P := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact sure_bind.trans ((hr z _).trans (ih _))
theorem sure_serve {r : (z : Z) → σ → Prog Z' V' (V z × σ)} {s : σ} (hr : ∀ z P, Sure f' (r z s) P ↔ P (f z, s)) {P} :
    Sure f' (p.serve r s) P ↔ Sure f p fun a => P (a, s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact sure_bind.trans ((hr z _).trans (ih _))
end
/-- The state with zeros in place of its keys, which the steps do not read. -/
def unkeyed (s : State E) : State E := { s with secrets := { s.secrets with keys := 0 } }
attribute [local irreducible] each in
theorem step_unkeyed (s : State E) (r x) : Graupel.step (unkeyed s) r x = Prod.map id unkeyed <$> Graupel.step s r x := by
  have c₁ : coins (E := E) (unkeyed s).secrets = coins s.secrets := rfl
  have c₂ : commitW (E := E) (unkeyed s).secrets = commitW s.secrets := by
    have a : phaseShare (unkeyed s).secrets = phaseShare s.secrets := rfl
    have b : pad (E := E) (unkeyed s).secrets = pad s.secrets := rfl
    funext; unfold commitW; rw [a, b, c₁]; dsimp only [unkeyed]
  have c₃ : gated (E := E) (unkeyed s).secrets = gated s.secrets := by
    funext; unfold gated; rfl
  have c₄ : shareValue (E := E) (unkeyed s).secrets = shareValue s.secrets := rfl
  have c₅ : shareResponse (E := E) (unkeyed s).secrets = shareResponse s.secrets := rfl
  have d : (unkeyed s).secrets.id = s.secrets.id ∧ (unkeyed s).secrets.T = s.secrets.T ∧ (unkeyed s).secrets.N = s.secrets.N ∧
    (unkeyed s).secrets.table = s.secrets.table ∧ (unkeyed s).secrets.handle = s.secrets.handle ∧ (unkeyed s).batch = s.batch ∧
    (unkeyed s).run = s.run ∧ (unkeyed s).Alive = s.Alive := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Graupel.step
  simp only [c₁, c₂, c₃, c₄, c₅, d]
  repeat' first
    | exact (Text.map_done ..).symm
    | split_ifs
    | (rw [Text.then_map]; refine bind_congr fun _ => ?_)
    | (rw [Functor.map_map]; rfl)
    | split
theorem sure_signing {ek i} {ρ : Ring kem} {p : Code E α} {P} (h : Sure (answers F.base (fun z => g (.inl z)) ρ.held) p P) :
    Sure g ((p.via signing).serve (answer F ek i) ρ) fun a => P a.1 ∧ a.2 = ρ := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => cases x <;> exact ih _ h
theorem sure_core {ek i run y P} {ρ : Ring kem} {c : Core E L} {s : State E} {x : Given' L kem} (held : c.held = some (unkeyed s))
    (e : action c x = some (.sign y)) (h : Sure (answers F.base (fun z => g (.inl z)) ρ.held) (Graupel.step s run y) P) :
    Sure g ((c.step run x).serve (answer F ek i) ρ) fun a => ∃ z, P z ∧ a = ((.inl z.1, { c with held := some (unkeyed z.2) }), ρ) := by
  simp only [Core.step, e, held, Option.elim, step_unkeyed]
  refine Graupel.Control.sure_serve_bind.2 ((sure_signing (P := fun a => ∃ z, P z ∧ a = Prod.map id unkeyed z)
    (sure_map.2 (h.mono fun z u => ⟨z, u, rfl⟩))).mono ?_)
  rintro ⟨_, _⟩ ⟨⟨z, u, rfl⟩, rfl⟩
  exact ⟨z, u, rfl⟩
theorem sure_refused {ek i run} {ρ : Ring kem} {c : Core E L} {x : Given' L kem} (e : action c x = none) :
    Sure g ((c.step run x).serve (answer F ek i) ρ) (· = ((.inr .refused, c), ρ)) := by
  simp only [Core.step, e]; exact rfl
theorem step_secrets (s : State E) (r x f) : Sure f (Graupel.step s r x) fun y => y.2.secrets = s.secrets := by
  have all {p : Code E (Output × State E)} {P} (h : Leaves P p) : Sure f p P := by
    induction p with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b (h b)
    | ask x k ih => exact ih _ (h _)
  refine all ?_
  unfold Graupel.step
  dsimp only
  repeat' first
    | exact rfl
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split

/-! ## The two games side by side -/
abbrev Below (F : Prims E L kem.CT) := Graupel.Control.Conf F.base (L.t 0) (L.n 0)
def Alike (table : Table) (i : Party) (s : State E) (m : Core E L × Ring kem × (Seat L → kem.EK)) : Prop :=
  m.1.seat = (0, i) ∧ m.1.table = table ∧ m.1.held = some (unkeyed s) ∧ m.2.1.held = s.secrets.keys ∧
    s.secrets.table = table ∧ s.secrets.T = L.t 0 ∧ s.secrets.N = L.n 0
variable (C) in
structure Link (pub : Table × (Seat L → kem.EK)) (w : Below F) (W : Conf F) : Prop where
  (known : W.log.pub = pub) (corrupt : ∀ s, W.log.Corrupt s ↔ s ∈ C) (bad : ∀ i, w.log.Corrupt i ↔ (0, i) ∈ C)
  (short : (taken W.log).length ≤ w.log.events.length) (blocks : blocks W.log = Graupel.blocks _ _ _ w.log) (none : requests W.log = 0)
  state : ∀ i, Alike pub.1 i (w.state i) (W.state (0, i))
  noted : ∀ i run x o n, Event.step i run x o n ∈ w.log.events → n = Graupel.notes o
  down : ∀ s run x o n, Event.step s run x o n ∈ W.log.events →
    ∃ i x' o' n', s = (0, i) ∧ x = x'.map command .inl ∧ Event.step i run x' o' n' ∈ w.log.events
  up : ∀ i run x o n, Event.step i run x o n ∈ w.log.events → ∃ o' n', Event.step (S := scheme F) (0, i) run (x.map command .inl) o' n' ∈
    W.log.events ∧ (o ≠ Output.refused → o' = .inl o ∧ n' = notes pub.1.pk (Sum.inl o : _ ⊕ Reply kem.CT))
variable {pub : Table × (Seat L → kem.EK)} {w : Below F} {W : Conf F}
theorem action_command (pos : 0 < L.t 0) {c : Core E L} {p : Secrets} {i} (seat : c.seat = (0, i)) (table : c.table = p.table)
    (t : p.T = L.t 0) (n : p.N = L.n 0) (x : Command Graupel.types ⊕ Input) :
    action (EK := kem.EK) (CT := kem.CT) c (x.map command .inl) = (input p x).map .sign := by
  rcases x with (_ | _ | ⟨⟨k, m⟩, S, _, _ | _⟩ | _ | (_ | _)) | x
  case inr => cases x <;> rfl
  case inl.sign.inr =>
    have back : (S.image ((0 : L.Place), ·)).image (·.2) = S := by rw [image_image]; exact image_id
    simp only [Sum.map_inl, command, action, input, seat, table, t, n, back, Threshold.Holding.mk.injEq]
    by_cases e : m = Graupel.committee (L.t 0) (L.n 0)
    · by_cases u : k = p.table.pk <;> simp [e, u]
    · rw [if_neg e, if_neg fun z => pos.ne (congrArg (·.T) z.1.2), if_neg fun z => e z.2]; rfl
  all_goals rfl
theorem Link.allows (h : Link C pub w W) (i run x) : (¬ W.log.Corrupt (0, i) ∧ (model F).allows W.log (0, i) run (x.map command .inl) ∧
    ((x.map (command (L := L) (kem := kem)) (.inl : _ → Input ⊕ Msg kem.CT)).isLeft → ∀ t, ¬ W.log.Started (0, i) run t)) ↔
    (¬ w.log.Corrupt i ∧ (Graupel.model _ _ _).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)) := by
  have sign {c : Command Graupel.types} {r b} (e : command (L := L) (kem := kem) c = .sign r) (a : r.aux = .inl (.inr b)) :
      ∃ r', c = .sign r' ∧ r'.aux = .inr b := by
    rcases c with _ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _) <;> cases e
    cases a; exact ⟨_, rfl, rfl⟩
  have left {x : Command Graupel.types ⊕ Input} {c} (e : x.map (command (L := L) (kem := kem)) (.inl : _ → Input ⊕ Msg kem.CT) = .inl c) :
      ∃ c', x = .inl c' ∧ command c' = c := by cases x <;> cases e; exact ⟨_, rfl, rfl⟩
  have tries : attempts (W.log.add (.step (0, i) run (x.map command .inl) (Sum.inr Reply.refused) [])) =
      Graupel.attempts _ _ _ (w.log.add (.step i run x Output.refused [])) := Set.ext fun y => by
    constructor
    · rintro ⟨s, n, r, I, ⟨o, m, ev⟩, a, mem⟩
      rcases List.mem_cons.1 ev with e | ev
      · obtain ⟨c, rfl, z⟩ := left (Event.step.inj e).2.2.1.symm
        obtain ⟨r', rfl, a⟩ := sign z a
        exact ⟨i, run, r', I, ⟨_, _, List.mem_cons_self⟩, a, mem⟩
      · obtain ⟨j, x', o', n', -, e, ev⟩ := h.down _ _ _ _ _ ev
        obtain ⟨c, rfl, z⟩ := left e.symm
        obtain ⟨r', rfl, a⟩ := sign z a
        exact ⟨j, n, r', I, ⟨_, _, List.mem_cons_of_mem _ ev⟩, a, mem⟩
    · rintro ⟨j, n, ⟨k, S, msg, _⟩, I, ⟨o, m, ev⟩, rfl, mem⟩
      rcases List.mem_cons.1 ev with e | ev
      · cases e; exact ⟨_, _, _, I, ⟨_, _, List.mem_cons_self⟩, rfl, mem⟩
      · obtain ⟨_, _, ev, -⟩ := h.up _ _ _ _ _ ev
        exact ⟨_, _, _, I, ⟨_, _, List.mem_cons_of_mem _ ev⟩, rfl, mem⟩
  refine and_congr ((h.corrupt _).trans (h.bad i).symm).not (and_congr ?_ ?_)
  · show _ ∧ _ ∧ _ ↔ _ ∧ _
    rw [tries]
    have more : Reshare.blocks (W.log.add (.step (0, i) run (x.map command .inl) (Sum.inr Reply.refused) [])) =
        Graupel.blocks _ _ _ (w.log.add (.step i run x Output.refused [])) ∧
        requests (W.log.add (.step (0, i) run (x.map command .inl) (Sum.inr Reply.refused) [])) = 0 := by
      rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x <;> exact ⟨congrArg (_ + ·) h.blocks, (Nat.zero_add _).trans h.none⟩
    rw [more.1, more.2]
    exact and_congr_right' (and_iff_left (Nat.zero_le _))
  · refine imp_congr (by cases x <;> rfl) ⟨fun a t ⟨_, _, ev⟩ => ?_, fun a t ⟨_, _, ev⟩ => ?_⟩
    · obtain ⟨_, _, ev, -⟩ := h.up _ _ _ _ _ ev
      exact a _ ⟨_, _, ev⟩
    · obtain ⟨j, x', _, _, e, e', ev⟩ := h.down _ _ _ _ _ ev
      cases e
      obtain ⟨c, rfl, -⟩ := left e'.symm
      exact a c ⟨_, _, ev⟩
theorem Link.add (h : Link C pub w W) {i run x o o' pk st st' z z'} (out : o ≠ Output.refused → o' = .inl o) (key : pk = pub.1.pk)
    (now : Alike pub.1 i (st i) (st' (0, i))) (off : ∀ j ≠ i, st j = w.state j ∧ st' (0, j) = W.state (0, j)) :
    Link C pub ⟨w.log.add (.step i run x o (Graupel.notes o)), st, z⟩
      ⟨W.log.add (.step (0, i) run (x.map command .inl) o' (notes pk o')), st', z'⟩ := by
  subst key
  refine ⟨h.known, fun s => corrupt_add.trans (h.corrupt s), fun j => Graupel.Control.corrupt_add.trans (h.bad j),
    Nat.succ_le_succ h.short, ?_, ?_, fun j => ?_, fun j n y a b ev => ?_, fun s n y a b ev => ?_, fun j n y a b ev => ?_⟩
  iterate 2
    rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x <;>
      first | exact congrArg (_ + ·) h.blocks | exact (Nat.zero_add _).trans h.none
  · by_cases e : j = i
    · exact e ▸ now
    · exact (congrArg₂ (Alike _ _) (off j e).1 (off j e).2).mpr (h.state j)
  · rcases List.mem_cons.1 ev with e | ev
    · cases e; rfl
    · exact h.noted _ _ _ _ _ ev
  · rcases List.mem_cons.1 ev with e | ev
    · cases e; exact ⟨i, x, _, _, rfl, rfl, List.mem_cons_self⟩
    · obtain ⟨j, x', a', b', u, v, ev⟩ := h.down _ _ _ _ _ ev
      exact ⟨j, x', a', b', u, v, List.mem_cons_of_mem _ ev⟩
  · rcases List.mem_cons.1 ev with e | ev
    · cases e; exact ⟨_, _, List.mem_cons_self, fun z => ⟨out z, congrArg _ (out z)⟩⟩
    · obtain ⟨a', b', ev, u⟩ := h.up _ _ _ _ _ ev
      exact ⟨a', b', List.mem_cons_of_mem _ ev, u⟩
theorem Link.move (pos : 0 < L.t 0) (h : Link C pub w W) (x) {Q}
    (u : Sure (fun z => g (.inl z)) ((Graupel.model F.base (L.t 0) (L.n 0)).answer x w) Q) :
    Plays g (lifted F x) W fun r => ∃ w', Q (r.1, w') ∧ Link C pub w' r.2 := by
  cases x with
  | oracle z => exact ⟨w, u, h⟩
  | corrupt i => exact ⟨w, (congrArg Q (if_neg fun c => c.1)).mp u, h⟩
  | ideal _ x => exact x.elim
  | step i run x =>
    refine Plays.map (sure_bind.2 ?_)
    rw [Model.answer] at u ⊢
    by_cases ok : ¬ w.log.Corrupt i ∧ (Graupel.model _ _ _).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)
    swap; · rw [if_neg ok] at u; exact (congrArg (Sure g · _) (if_neg (mt (h.allows i run x).1 ok))).mpr ⟨w, u, h⟩
    rw [if_pos ok] at u
    refine (congrArg (Sure g · _) (if_pos ((h.allows i run x).2 ok))).mpr ?_
    obtain ⟨seat, table, held, keys, tab, t, n⟩ := h.state i
    replace u := (sure_via (f := fun z => g (.inl z)) fun _ _ => Iff.rfl).1 ((sure_serve
      (f := fun | .inl z => g (.inl z) | .inr e => e.elim) (by rintro (_ | e) _; exacts [Iff.rfl, e.elim])).1
        (sure_bind.1 (sure_bind.1 u () ((PMF.mem_support_pure_iff ..).2 rfl))))
    refine sure_skip fun _ => sure_bind.2 ((sure_serve (f := fun | .inl z => g z | .inr e => e.elim)
      (by rintro (_ | e) _; exacts [Iff.rfl, e.elim])).2 ((sure_via (f := g) fun _ _ => Iff.rfl).2 (sure_map.2 ?_)))
    have act := action_command (kem := kem) pos seat (table.trans tab.symm) t n x
    cases e : input (State.secrets (w.state i)) x with
    | none =>
      rw [e] at u act
      refine (sure_refused act).mono ?_
      rintro _ rfl
      exact ⟨_, u, h.add (o' := .inr .refused) (fun z => (z rfl).elim) (congrArg _ table)
        ((congrArg₂ (Alike _ _) (dif_pos rfl) (dif_pos rfl)).mpr (h.state i)) fun j e => ⟨dif_neg e, dif_neg fun z => e (congrArg Prod.snd z)⟩⟩
    | some y =>
      rw [e] at u act
      replace u := (sure_via (f := answers F.base (fun z => g (.inl z)) (State.secrets (w.state i)).keys)
        (by rintro (_ | _ | _) _ <;> exact Iff.rfl)).1 (sure_map.1 u)
      refine (sure_core held act (keys ▸ u.and (step_secrets ..))).mono ?_
      rintro _ ⟨z, ⟨q, same⟩, rfl⟩
      refine ⟨_, q, h.add (o' := .inl z.1) (fun _ => rfl) (congrArg _ table) ((congrArg₂ (Alike _ _) (dif_pos rfl) (dif_pos rfl)).mpr ?_)
        fun j e => ⟨dif_neg e, dif_neg fun z => e (congrArg Prod.snd z)⟩⟩
      exact ⟨seat, table, rfl, keys.trans (congrArg (·.keys) same).symm, same ▸ tab, same ▸ t, same ▸ n⟩
theorem Link.plays (pos : 0 < L.t 0) (p : Graupel.Control.Player F.base (L.t 0) (L.n 0) α) {P} : ∀ (w : Below F) (W : Conf F),
    Link C pub w W → Graupel.Control.Plays (fun z => g (.inl z)) p w P →
    Plays g (p.via (lifted F)) W fun r => ∃ w', P (r.1, w') ∧ Link C pub w' r.2 := by
  induction p with
  | ret a => exact fun w W h u => ⟨w, u, h⟩
  | draw q k ih => exact fun w W h u b m => ih b w W h (u b m)
  | ask x k ih => exact fun w W h u => (h.move pos x (sure_bind.1 u)).bind fun r ⟨w', a, b⟩ => ih r.1 w' r.2 b a
end Graupel.Reshare.Control
