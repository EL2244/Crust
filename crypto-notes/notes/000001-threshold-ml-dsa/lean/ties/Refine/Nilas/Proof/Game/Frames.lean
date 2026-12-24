import Refine.Nilas.Proof.Game.Tables
/-! # What a step of the model leaves as it was, and the laws of moves that draw nothing -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function

section Frames
variable {P : Nilas.Params} {f : (x : Nilas.Point Bytes P.b) → x.Ans} {a : Rho × Mat} {z z' : Nilas.Run Bytes P.b}
theorem eval_ite {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) (c : Prop) [Decidable c] (p p' : Prog Q R α) :
    eval f (if c then p else p') = if c then eval f p else eval f p' := by split <;> rfl
/-- The fields that no step changes. -/
def Always (z z' : Nilas.Run Bytes P.b) : Prop := z'.L = z.L ∧ z'.i = z.i ∧ z'.s = z.s ∧ z'.op = z.op
theorem frame_open {S ds salt sum τ e} (h : eval f (Nilas.open P S ds salt sum τ z) = some (e, z')) :
    (z'.p = z.p ∧ z'.L = z.L ∧ z'.made = z.made) ∧ Always z z' ∧ z'.nonces = z.nonces ∧ z'.spent = z.spent := by
  simp only [Nilas.open, eval_ite] at h
  split_ifs at h <;> cases h <;> exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
/-- All fields but the key, the counts, the ledger and the nonces. -/
def Stays (z z' : Nilas.Run Bytes P.b) : Prop :=
  z'.p = z.p ∧ z'.L = z.L ∧ z'.made = z.made ∧ z'.opened = z.opened ∧ z'.i = z.i ∧ z'.h = z.h
theorem frame_finish {ops e} (h : eval f (Nilas.finish P a ops z) = some (e, z')) : Stays z z' ∧
    (Always z z' ∧ z'.nonces = z.nonces ∧ z'.spent = z.spent) ∧
    e ≠ .error .identity ∧ ∀ m, e = .ok m → ∃ o t, z'.opened = some o ∧ z'.key = some t ∧
      m = Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨z'.h, o.S, PK.of a t, o.terms⟩) := by
  unfold Nilas.finish at h
  split at h
  · next o ho _ =>
    simp only [eval_ite, eval_pure, eval_bind] at h
    split_ifs at h
    · cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, nofun, nofun⟩
    obtain ⟨got, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h <;> cases h
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, nofun, nofun⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, nofun, fun m e => ⟨o, _, ho, rfl, by cases e; rfl⟩⟩
  · cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, nofun, nofun⟩
/-- The values of a nonce that were drawn. -/
def drew (e : Nilas.Nonce P.b) : Common.Pair × Seed := (e.y, e.op)
theorem frame_reveal {n salt ds sum ctx M e} (h : eval f (Nilas.reveal P a n salt ds sum ctx M z) = some (e, z')) :
    (Stays z z' ∧ z'.key = z.key ∧ ∀ j, j ≠ n → z'.nonces j = z.nonces j) ∧ Always z z' ∧
      (∀ j, (z'.nonces j).map drew = (z.nonces j).map drew) ∧ z'.spent = z.spent := by
  unfold Nilas.reveal at h
  split at h
  · next hn =>
    simp only [digest, eval_ite, eval_pure, eval_bind, eval_hashH, Option.bind_some] at h
    split_ifs at h <;> cases h <;>
      refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j hj => ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, fun j => ?_, rfl⟩ <;> try rfl
    · exact update_of_ne hj _ _
    · by_cases c : j = n
      · subst c; simp only [update_self, hn]; rfl
      · simp only [update_of_ne c]
  · cases h; exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl⟩
/-- The replies of Answer at which the model uses the nonce up. -/
def Spends : Except Nilas.Abort (Vec 5 ℤ) → Prop | .ok _ => True | .error e => e = .opening ∨ e = .budget
theorem frame_answer {n ops e} (h : eval f (Nilas.answer P a n ops z) = some (e, z')) :
    (Stays z z' ∧ z'.key = z.key ∧ ∀ j, j ≠ n → z'.nonces j = z.nonces j) ∧ Always z z' ∧
      if Spends e then ∃ u ∈ z.nonces n, z'.nonces = update z.nonces n none ∧ z'.spent = u :: z.spent else z' = z := by
  have still : ∀ k, k ≠ .opening → k ≠ .budget → (Stays z z ∧ z.key = z.key ∧ ∀ j, j ≠ n → z.nonces j = z.nonces j) ∧ Always z z ∧
      if Spends (.error k) then ∃ u ∈ z.nonces n, z.nonces = update z.nonces n none ∧ z.spent = u :: z.spent else z = z :=
    fun k h1 h2 => ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      (if_neg (not_or.2 ⟨h1, h2⟩)).mpr rfl⟩
  unfold Nilas.answer at h
  split at h
  · next hn =>
    rw [eval_ite, eval_ite] at h
    split at h
    · cases h; exact still _ nofun nofun
    split at h
    · cases h; exact still _ nofun nofun
    obtain ⟨got, -, h⟩ := Option.bind_eq_some_iff.1 ((eval_bind ..).symm.trans h)
    rw [eval_ite] at h
    split at h
    · cases h
      exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j hj => update_of_ne hj _ _⟩, ⟨rfl, rfl, rfl, rfl⟩,
        (if_pos (.inl rfl)).mpr ⟨_, hn, rfl, rfl⟩⟩
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.1 ((eval_bind ..).symm.trans h)
    rw [eval_ite] at h
    split at h <;> cases h
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j hj => update_of_ne hj _ _⟩, ⟨rfl, rfl, rfl, rfl⟩,
        (if_pos (.inr rfl)).mpr ⟨_, hn, rfl, rfl⟩⟩
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j hj => update_of_ne hj _ _⟩, ⟨rfl, rfl, rfl, rfl⟩,
        (if_pos trivial).mpr ⟨_, hn, rfl, rfl⟩⟩
  · cases h; exact still _ nofun nofun
end Frames

variable {Y : Setting}
theorem HeldRel.keep {O : Oracles} {z z' : Nilas.Run Bytes Y.P.b} {n : ℕ} {x t} (h : HeldRel O z n x t) (k : Stays z z')
    (e : z'.nonces n = z.nonces n) : HeldRel O z' n x t := by
  obtain ⟨-, -, -, ho, hi, -⟩ := k
  rcases x with _ | x | x
  · exact h
  all_goals simpa only [HeldRel, ho, e, Nilas.Run.place, hi] using h
/-- All nonces but number `n` stay, and number `n` takes its new value. -/
theorem held_update {O : Oracles} {z z' : Nilas.Run Bytes Y.P.b} {r : ℕ → Option Held} {t : ℕ → Option Bool} {n : ℕ} {x y}
    (h : ∀ j, HeldRel O z j (r j) (t j)) (k : Stays z z') (e : ∀ j, j ≠ n → z'.nonces j = z.nonces j)
    (hn : HeldRel O z' n x y) (j : ℕ) : HeldRel O z' j (update r n x j) (update t n y j) := by
  by_cases c : j = n
  · subst c; simpa only [update_self] using hn
  · simpa only [update_of_ne c] using (h j).keep k (e j c)
theorem Rel.left {O : Oracles} {ps} {s : State} {t : NotesE} {m : Nilas.State Y.P Y.I} (r : Rel O ps s t m) {ℓ : ℕ} {x y z}
    (hz : m.runs ℓ = some z) (h : RunRel O ps x y z) :
    Rel O ps { s with runs := Function.update s.runs ℓ (some x) } { t with runs := Function.update t.runs ℓ (some y) } m := by
  have := r.update ℓ h
  rwa [← hz, update_eq_self] at this

/-! ## The draws that a corruption shows -/
theorem drawn_eq (t : NoteE) (z : Nilas.Run Bytes Y.P.b) : t.drawn z = (t.share.drawn Y.shareFrom (z.s, z.op), fun n =>
    (t.nonces n).bind fun c => (((z.nonces n).map drew).or (((t.spent.zip z.spent).lookup n).map drew)).map
      (c.drawn Y.nonceFrom)) := by
  refine Prod.ext rfl (funext fun n => congrArg (Option.bind (t.nonces n)) (funext fun c => ?_))
  cases z.nonces n <;> cases (t.spent.zip z.spent).lookup n <;> rfl
variable {ps : List Party} {x x' : Run} {y y' : NoteE} {z z' : Nilas.Run Bytes Y.P.b}
/-- A step that neither draws nor uses a nonce up. -/
theorem Tied.keep (h : Tied ps x y z) (k : Always z z') (kn : ∀ j, (z'.nonces j).map drew = (z.nonces j).map drew)
    (ks : z'.spent = z.spent) (ex : x'.p = x.p ∧ x'.id = x.id ∧ x'.share = x.share ∧ x'.nonces = x.nonces)
    (ey : y'.share = y.share ∧ y'.nonces = y.nonces ∧ y'.spent = y.spent) : Tied ps x' y' z' := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  obtain ⟨x1, x2, x3, x4⟩ := ex
  obtain ⟨y1, y2, y3⟩ := ey
  have kn' : ∀ j, (z'.nonces j).map (fun e => (e.y, e.op)) = (z.nonces j).map fun e => (e.y, e.op) := kn
  simpa only [Tied, Ranged, drawn_eq, k1, k2, k3, k4, kn, kn', ks, x1, x2, x3, x4, y1, y2, y3] using h
/-- An Answer that uses nonce `n` up. -/
theorem Tied.spend (h : Tied ps x y z) (k : Always z z') {n u} (hu : z.nonces n = some u)
    (kn : z'.nonces = update z.nonces n none) (ks : z'.spent = u :: z.spent)
    (ex : x'.p = x.p ∧ x'.id = x.id ∧ x'.share = x.share ∧ x'.nonces = x.nonces)
    (ey : y'.share = y.share ∧ y'.nonces = y.nonces ∧ y'.spent = n :: y.spent) : Tied ps x' y' z' := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  obtain ⟨x1, x2, x3, x4⟩ := ex
  obtain ⟨y1, y2, y3⟩ := ey
  simp only [Tied, Ranged, NoteE.drawn, k1, k2, k3, k4, kn, ks, x1, x2, x3, x4, y1, y2, y3] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1.trans (Prod.ext rfl (funext fun j => ?_)), h.2.2.2.1, fun j d hd => ?_, fun e he => ?_⟩
  · by_cases c : j = n
    · subst c; simp [hu]
    · simp [update_of_ne c, List.lookup_cons, beq_false_of_ne c]
  · by_cases c : j = n
    · subst c; rw [update_self] at hd; cases hd
    · rw [update_of_ne c] at hd; exact h.2.2.2.2.1 j d hd
  · rcases List.mem_cons.1 he with rfl | he
    · exact h.2.2.2.2.1 n _ (by rw [hu]; rfl)
    · exact h.2.2.2.2.2 e he

variable (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (keys : List (Bytes × Kept))
/-- The law of a program of the reduction, served by the model's game. -/
def below {α : Type} (p : Below Y (α × NotesE)) (m : Nilas.State Y.P Y.I) : PMF (α × NotesE × Nilas.State Y.P Y.I) :=
  (Common.fixed g ((p.serve (Nilas.host Y.P Y.I a) m).via (Nilas.signing Y.P Y.I keys))).map fun v => (v.1.1, v.1.2, v.2)
theorem below_pure {α : Type} (v : α × NotesE) (m) : below g a keys (pure v) m = PMF.pure (v.1, v.2, m) := PMF.pure_map _ _
theorem below_ask {α : Type} (x : Nilas.Move Y.P Y.I) (k : x.Reply → Below Y (α × NotesE)) (m) :
    below g a keys (ask x >>= k) m = (Common.fixed g ((Nilas.host Y.P Y.I a x m).via (Nilas.signing Y.P Y.I keys))).bind
      fun w => below g a keys (k w.1) w.2 := by
  show PMF.map _ (Common.fixed g (Prog.via _ (Prog.bind _ _))) = _
  rw [via_bind, fixed_bind, PMF.map_bind]; rfl
/-- A move on run `ℓ` needs a proof only where the run exists, its party is honest and the move fits the value held. -/
theorem on_run {ℓ : ℕ} {s t m} (r : Rel (C.O g a) ps s t m) (fits : NoteE → Prop)
    (k : NoteE → Below Y (Said × NotesE)) {ι : Type} (law : ι → Said × State → PMF (Said × State)) (ω : PMF ι)
    (step : ι → Run → Option (Said × Run)) (hl : ∀ i s', law i (none, s') = PMF.pure (none, s'))
    (idle : ∀ i x y (z : Nilas.Run Bytes Y.P.b), RunRel (C.O g a) ps x y z → ¬ fits y → step i x = some (none, x))
    (busy : ∀ x y z, s.runs ℓ = some x → m.runs ℓ = some z → z.p ∉ m.corrupt → RunRel (C.O g a) ps x y z → fits y →
      ∃ v : ι → Said × Run, (∀ i, step i x = some (v i)) ∧ Coupled (fun u v => u.1 = v.1 ∧ Rel (C.O g a) ps u.2 v.2.1 v.2.2) 1 0
        (ω.bind fun i => law i ((v i).1, { s with runs := update s.runs ℓ (some (v i).2) })) (below g a keys (k y) m)) :
    Coupled (fun u v => u.1 = v.1 ∧ Rel (C.O g a) ps u.2 v.2.1 v.2.2) 1 0 (ω.bind fun i => law i (onRun ℓ s (step i)))
      (below g a keys (onNoteE ℓ t fits k) m) := by
  have h := r.runs ℓ
  unfold onRun onNoteE
  rcases e1 : s.runs ℓ with _ | x <;> rcases e2 : t.runs ℓ with _ | y <;> rcases e3 : m.runs ℓ with _ | z <;>
    rw [e1, e2, e3] at h <;> try exact h.elim
  · dsimp only; simp only [hl]; rw [below_pure, PMF.bind_const]; exact Coupled.pure ⟨rfl, r⟩
  · have h' : RunRel (C.O g a) ps x y z := h
    dsimp only
    rw [r.corrupt, r.noted, h'.1]
    by_cases c : x.p ∈ m.corrupt
    · simp only [if_pos c, hl]
      rw [if_neg fun d => d.1 c, below_pure, PMF.bind_const]; exact Coupled.pure ⟨rfl, r⟩
    simp only [if_neg c]
    by_cases d : fits y
    · obtain ⟨v, e, b⟩ := busy x y z e1 e3 (h'.2.1 ▸ c) h' d
      simp only [e]
      rw [if_pos ⟨c, d⟩, ← r.corrupt]; exact b
    · simp only [fun i => idle i x y z h' d, hl]
      rw [if_neg fun w => d w.2, below_pure, PMF.bind_const, ← e1, update_eq_self, ← r.corrupt]; exact Coupled.pure ⟨rfl, r⟩
/-- The same for a move that draws nothing. -/
theorem on_run' {ℓ : ℕ} {s t m} (r : Rel (C.O g a) ps s t m) (step : Run → Option (Said × Run)) (fits : NoteE → Prop)
    (k : NoteE → Below Y (Said × NotesE)) (law : Said × State → PMF (Said × State))
    (hl : ∀ s', law (none, s') = PMF.pure (none, s'))
    (idle : ∀ x y (z : Nilas.Run Bytes Y.P.b), RunRel (C.O g a) ps x y z → ¬ fits y → step x = some (none, x))
    (busy : ∀ x y z, s.runs ℓ = some x → m.runs ℓ = some z → z.p ∉ m.corrupt → RunRel (C.O g a) ps x y z → fits y →
      ∃ v, step x = some v ∧ Coupled (fun u v => u.1 = v.1 ∧ Rel (C.O g a) ps u.2 v.2.1 v.2.2) 1 0
        (law (v.1, { s with runs := update s.runs ℓ (some v.2) })) (below g a keys (k y) m)) :
    Coupled (fun u v => u.1 = v.1 ∧ Rel (C.O g a) ps u.2 v.2.1 v.2.2) 1 0 (law (onRun ℓ s step))
      (below g a keys (onNoteE ℓ t fits k) m) := by
  have := on_run C g a keys r fits k (fun _ => law) (PMF.pure ()) (fun _ => step) (fun _ => hl) (fun _ => idle) fun x y z h1 h2 h3 h4 h5 => by
    obtain ⟨v, e, b⟩ := busy x y z h1 h2 h3 h4 h5
    exact ⟨fun _ => v, fun _ => e, by rwa [PMF.pure_bind]⟩
  rwa [PMF.pure_bind] at this
end Refine.Nilas.Code
