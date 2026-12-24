import Rime.Reasons.Proof.Formulas
import Rime.Reasons.Witness.HonestStatement
import Rime.Witness.Honest.KeyAll
import Rime.Witness.Honest.Step
open Rime.Model Rime.Reasons.Formulas Rime.Witness.Honest Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Reasons.Witness.HonestRun
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Witness.Controls
open Rime.Witness.Honest (Rite)
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
attribute [local irreducible] keyCheck gaussianSample

section
variable {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {H : (x : Q) → σ → Prog Z V (R x × σ)}
def After (g : (z : Z) → V z) (H : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop :=
  ∀ a s', Lifted.OneH.Live.Path g (p.serve H s) (a, s') → P a s'
theorem after_pure {a : α} {s} {P : α → σ → Prop} (h : P a s) : After g H (pure a) s P := fun _ _ e => by cases e; exact h
theorem after_bind {p : Prog Q R α} {f : α → Prog Q R β} {s P} (h : After g H p s fun a s' => After g H (f a) s' P) :
    After g H (p >>= f) s P := fun b t e => by
  rw [serve_seq] at e
  obtain ⟨r, u, v⟩ := path_bind_iff.1 e
  exact h r.1 r.2 u b t v
theorem After.mono {p : Prog Q R α} {s P P'} (h : After g H p s P) (i : ∀ a s, P a s → P' a s) : After g H p s P' :=
  fun a s' e => i a s' (h a s' e)
theorem after_call {x} {f : R x → α} {s P} (h : ∀ r s', Lifted.OneH.Live.Path g (H x s) (r, s') → P (f r) s') : After g H (f <$> call x) s P :=
  fun b t e => by
    obtain ⟨r, u, v⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path g (H x s >>= fun r => pure (f r.1, r.2)) (b, t) from e)
    cases v; exact h r.1 r.2 u
theorem after_from {I : ℕ → σ → Prop} {P : ℕ → α → σ → Prop} : ∀ (m k : ℕ) (f : Fin m → Prog Q R α),
    (∀ (i : Fin m) s, I (k + i) s → After g H (f i) s fun a s' =>
      I (k + i + 1) s' ∧ P (k + i) a s' ∧ ∀ j < k + i, ∀ b, P j b s → P j b s') →
    ∀ s, I k s → After g H (each m f) s fun v s' => I (k + m) s' ∧ (∀ i : Fin m, P (k + i) (v i) s') ∧ ∀ j < k, ∀ b, P j b s → P j b s'
  | 0, _, _, _, _, h => after_pure ⟨h, fun i => i.elim0, fun _ _ _ => id⟩
  | m + 1, k, f, next, s, h => after_bind ((next 0 s h).mono fun a s₁ ⟨i₁, p₁, m₁⟩ =>
      after_bind ((after_from m (k + 1) (fun i => f i.succ) (fun i s u => by
        have e : k + 1 + i = k + i.succ := by simp; omega
        rw [e] at u ⊢; exact next i.succ s u) s₁ i₁).mono fun v s₂ ⟨i₂, p₂, m₂⟩ => after_pure
          ⟨by rwa [show k + (m + 1) = k + 1 + m by omega], Fin.cases (m₂ k k.lt_succ_self a p₁) fun i => by
            have := p₂ i; rwa [show k + 1 + i = k + i.succ by simp; omega] at this,
          fun j l b u => m₂ j (l.trans k.lt_succ_self) b (m₁ j l b u)⟩))
theorem after_each {n : ℕ} {f : Fin n → Prog Q R α} (I : ℕ → σ → Prop) (P : Fin n → α → σ → Prop)
    (step : ∀ (i : Fin n) s, I i s → After g H (f i) s fun a s' => I (i + 1) s' ∧ P i a s' ∧ ∀ j < i, ∀ b, P j b s → P j b s')
    {s} (h : I 0 s) : After g H (each n f) s fun v s' => I n s' ∧ ∀ i, P i (v i) s' := by
  refine (after_from (I := I) (P := fun j b s => ∀ l : j < n, P ⟨j, l⟩ b s) n 0 f (fun i s u => ?_) s h).mono fun v s' ⟨a, b, _⟩ =>
    ⟨by rwa [zero_add] at a, fun i => by have := b i; simp only [zero_add] at this; exact this i.2⟩
  simp only [zero_add] at u ⊢
  exact (step i s u).mono fun a s' ⟨x, y, z⟩ => ⟨x, fun _ => y, fun j l b w lt => z ⟨j, lt⟩ l b (w lt)⟩
end

variable {ρ : Row} {W : World ρ.n} {α β γ : Type} {g : (z : Ora (signer ρ W)) → z.Ans} {x : Tests}
theorem after_hear {y : Move ρ W} {read : y.Reply → Option β} {s P} (h : ∀ r s', Lifted.OneH.Live.Path g (Model.answer x y s) (r, s') →
    P (read r, if refuses y r then Live.val g (why W.C y s) else none) s') : After g (answer (reasons W) x) (hear y read) s P :=
  after_call fun r s' e => by
    rw [path_iff, fixed_told g _ still_reasons, PMF.mem_support_map_iff] at e
    obtain ⟨a, m, e⟩ := e
    cases e
    exact h _ _ (path_iff.2 m)
theorem after_together {t ask s} {f : (Fin ρ.n → β) → Carrier ρ W γ} {Q} {P : (Fin ρ.n → Option β × Option Why) → Model.State ρ W → Prop}
    (h : After g (answer (reasons W) x) (each ρ.n ask) s P)
    (ok : ∀ r s' v, (∀ i, (r i).1 = some (v i)) → P r s' → After g (answer (reasons W) x) (f v).run s' Q)
    (no : ∀ r s', P r s' → (∃ i, (r i).1 = none) → Q (.error (t, fun i => (r i).2)) s') :
    After g (answer (reasons W) x) (together t ask >>= f).run s Q := by
  show After _ _ (((each ρ.n ask >>= fun r => pure (.ok r)) >>= ExceptT.bindCont _) >>= ExceptT.bindCont f) s Q
  refine after_bind (after_bind (after_bind (h.mono fun r s' p => after_pure ?_)))
  simp only [ExceptT.bindCont]
  split
  · next c => exact after_pure (ok r s' _ (fun i => (Option.some_get (c i)).symm) p)
  · next c => exact after_pure (after_pure (no r s' p (by simpa using c)))

variable (d : Rite ρ W) (hC : W.C = ∅)
def Base (s : Model.State ρ W) : Prop := s.seed = d.seed ∧ s.description = some d.p ∧ s.processes = []
def Procs (k : Group (setting ρ W)) (a : Fin ρ.n → Held (setting ρ W)) (s : Model.State ρ W) : Prop := ∀ j : Fin ρ.n, s.processes[j.val]? = some (k, a j)
include hC
theorem starts {read : Fin ρ.n → Option (Model.Message ρ W) → Option FirstEntry} (hr : ∀ i e, read i (some (.one e)) = some e) {s}
    (b : Base d s) (e : s.runs = []) : After d.g (answer (reasons W) x) (each ρ.n fun i => hear (.start i) (read i)) s fun v s' =>
      Base d s' ∧ ∃ r, ∀ i, v i = (some (Rite.e₁ { d with r := r } i), none) ∧
        s'.runs[i.val]? = some (i, some (Rite.a₁ { d with r := r } i)) := by
  refine (after_each (fun k s => Base d s ∧ s.runs.length = k) (fun i v s => ∃ r, ∀ r' : Fin ρ.n → Key, r' i = r →
    v = (some (Rite.e₁ { d with r := r' } i), none) ∧ s.runs[i.val]? = some (i, some (Rite.a₁ { d with r := r' } i)))
    (fun i s ⟨⟨b₁, b₂, b₃⟩, l⟩ => after_hear fun o s' p => ?_) ⟨b, by rw [e]; rfl⟩).mono fun v s' ⟨⟨a, _⟩, c⟩ => ⟨a, ?_⟩
  · simp only [Model.answer, b₂, b₁, hC, notMem_empty, not_false_eq_true, if_true] at p
    obtain ⟨u, p₁, q⟩ := path_bind_iff.1 p
    cases q
    obtain ⟨r, k⟩ := first_path d i p₁
    refine ⟨⟨⟨rfl, rfl, b₃⟩, by simp [l]⟩, ⟨r, fun r' e => ?_⟩, fun j lt v ⟨r, k⟩ => ⟨r, fun r' e => ⟨(k r' e).1, ?_⟩⟩⟩
    · rw [k r' e]
      exact ⟨Prod.ext (hr ..) rfl, by simp [← l]⟩
    · exact (List.getElem?_append_left (by rw [l]; exact lt)).trans (k r' e).2
  · choose r k using c
    exact ⟨r, fun i => k i r rfl⟩
theorem delivers {a : Fin ρ.n → Run (setting ρ W)} {r : Fin ρ.n → Reply (setting ρ W)} {read : Fin ρ.n → Option (Model.Message ρ W) → Option β} {s}
    (b : Base d s) (h : ∀ j : Fin ρ.n, s.runs[j.val]? = some (j, some (a j))) :
    After d.g (answer (reasons W) x) (each ρ.n fun i => hear (.deliver i (r i)) (read i)) s fun v s' => Base d s' ∧ ∀ i,
      let o := Live.val d.g (Model.round x d.p (d.seed i) i (a i) (r i))
      v i = (read i (o.map (·.1)), if o.isNone then some (if Shaped i (r i) then Formulas.round d.g d.p i (a i) (r i)
        else .coordinator) else none) ∧ s'.runs[i.val]? = some (i, o.bind (·.2)) := by
  let o (i) := Live.val d.g (Model.round x d.p (d.seed i) i (a i) (r i))
  refine (after_each (fun k s => Base d s ∧ ∀ j : Fin ρ.n, s.runs[j.val]? = some (j, if j.val < k then (o j).bind (·.2) else some (a j)))
    (fun i v _ => v = (read i ((o i).map (·.1)), if (o i).isNone then some (if Shaped i (r i) then Formulas.round d.g d.p i (a i) (r i)
        else .coordinator) else none))
    (fun i s ⟨⟨b₁, b₂, b₃⟩, l⟩ => after_hear fun u s' p => ?_) ⟨b, by simpa using h⟩).mono fun v s' ⟨⟨a, l⟩, c⟩ =>
      ⟨a, fun i => ⟨c i, by rw [l i, if_pos i.2]⟩⟩
  have m := l i
  rw [if_neg (lt_irrefl _)] at m
  have w := (values ρ W d.g W.C s).1 d.p b₂ i i (a i) (r i) m (by simp [hC])
  simp only [Model.answer, b₂, b₁, m] at p
  obtain ⟨u, p₁, q⟩ := path_bind_iff.1 p
  cases q
  obtain rfl : u = o i := path_sure (Key.sure_round ..) p₁
  refine ⟨⟨⟨rfl, rfl, b₃⟩, fun j => ?_⟩, by rw [w]; simp only [refuses, Option.isNone_map], fun _ _ _ => id⟩
  by_cases e : j = i
  · subst e
    rw [if_pos (Nat.lt_succ_self _)]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 m).1
  · have ne : i.val ≠ j.val := fun c => e (Fin.ext c.symm)
    refine (List.getElem?_set_ne ne).trans ((l j).trans ?_)
    simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]
theorem recovers {read : Bool → Option β} {s r k} {a : Fin ρ.n → Held (setting ρ W)} (b : Base d s)
    (h : ∀ i, Live.val d.g (recover d.p (d.seed i) i r) = some (k, a i)) :
    After d.g (answer (reasons W) x) (each ρ.n fun i => hear (.recover i r) read) s fun v s' =>
      Procs k a s' ∧ ∀ i, v i = (read true, none) := by
  refine (after_each (fun n s => s.seed = d.seed ∧ s.description = some d.p ∧ s.processes.length = n ∧
    ∀ j : Fin ρ.n, j.val < n → s.processes[j.val]? = some (k, a j)) (fun _ v _ => v = (read true, none))
    (fun i s ⟨b₁, b₂, l, c⟩ => after_hear fun u s' p => ?_) ⟨b.1, b.2.1, by rw [b.2.2]; rfl, nofun⟩).mono
    fun v s' ⟨u, c⟩ => ⟨fun j => u.2.2.2 j j.2, c⟩
  simp only [Model.answer, b₂, b₁, hC, notMem_empty, not_false_eq_true, if_true] at p
  obtain ⟨u, p₁, q⟩ := path_bind_iff.1 p
  cases q
  obtain rfl : u = _ := (path_sure (Control.sure_recover ..) p₁).trans (h i)
  refine ⟨⟨rfl, rfl, by simp [l], fun j lt => ?_⟩, rfl, fun _ _ _ => id⟩
  by_cases e : j = i
  · subst e; simp [← l]
  · have : j.val < i.val := by have : j.val ≠ i.val := fun c => e (Fin.ext c); omega
    exact (List.getElem?_append_left (by rwa [l])).trans (c j this)
omit hC in
theorem requests [Inhabited β] {k : Group (setting ρ W)} {a : Fin ρ.n → Held (setting ρ W)} (S : SignerSet (setting ρ W)) {y : Fin ρ.n → Masked.Req ρ W} {read : ∀ i, Option (y i).Rep → Option β}
    (Pre : Fin ρ.n → Store ρ W → Prop) (Post : Fin ρ.n → Option β × Option Why → Store ρ W → Prop) {s} (pr : Procs k a s)
    (pre : ∀ i ∈ S.1, Pre i (s.kept i))
    (step : ∀ i ∈ S.1, ∀ s, Procs k a s → Pre i (s.kept i) → ∀ o, Lifted.OneH.Live.Path (Meet.hand g (a i))
      (Model.session k (a i).toShare (y i) (s.kept i)) o →
      Post i (read i o.1, if o.1.isNone then Live.val g (why W.C (.request i (y i)) s) else none) o.2.1) :
    After g (answer (reasons W) x) (each ρ.n fun i => if i ∈ S.1 then hear (.request i (y i)) (read i) else pure (some default, none)) s
      fun v s' => Procs k a s' ∧ ∀ i, (i ∈ S.1 → Post i (v i) (s'.kept i)) ∧ (i ∉ S.1 → v i = (some default, none)) := by
  refine (after_each (fun n s => Procs k a s ∧ ∀ j ∈ S.1, n ≤ j.val → Pre j (s.kept j))
    (fun i v s => (i ∈ S.1 → Post i v (s.kept i)) ∧ (i ∉ S.1 → v = (some default, none)))
    (fun i s ⟨b, c⟩ => ?_) ⟨pr, fun j m _ => pre j m⟩).mono fun v s' ⟨u, c⟩ => ⟨u.1, c⟩
  split
  · next m =>
    refine after_hear fun u s' p => ?_
    simp only [Model.answer, b i] at p
    obtain ⟨o, p₁, q⟩ := path_map_iff.1 p
    cases q
    have ne {j : Fin ρ.n} (e : j.val ≠ i.val) : update s.kept i.val o.2.1 j.val = s.kept j.val := update_of_ne e ..
    refine ⟨⟨b, fun j m l => ?_⟩, ⟨fun _ => ?_, fun n => (n m).elim⟩, fun j l v w => ⟨fun m => ?_, w.2⟩⟩
    · show Pre j (update s.kept i.val o.2.1 j.val)
      rw [ne (by omega)]; exact c j m (by omega)
    · show Post i _ (update s.kept i.val o.2.1 i.val)
      rw [update_self]; exact step i m s b (c i m le_rfl) o ((Meet.path_hand ..).1 p₁)
    · show Post j v (update s.kept i.val o.2.1 j.val)
      rw [ne (Nat.ne_of_lt l)]; exact w.1 m
  · next m => exact after_pure ⟨⟨b, fun j m l => c j m (by omega)⟩, ⟨fun n => (m n).elim, fun _ => rfl⟩, fun _ _ _ => id⟩
end Rime.Reasons.Witness.HonestRun
