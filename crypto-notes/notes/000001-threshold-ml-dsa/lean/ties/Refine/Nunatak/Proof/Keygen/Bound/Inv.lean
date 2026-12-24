import Refine.Nunatak.Proof.Keygen.Bound.Model
import Refine.Nunatak.Proof.Keygen.Bound.Early
import Refine.Nunatak.Proof.Keygen.Game.Step
/-! # The relation between a run on the public calls, the relay's note and the model's run -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (Tables Points Takes Rec Phase ev ans Stepped hashesAt seedAt senders broadcast)
open Linked (Outside Identity)
open Engine.Keygen.Bind (Note given Checks)

section Heard
variable {G : FieldQ} {κ : Kem} {A : (x : PCall G κ) → x.Reply} {st st' : PState G κ} {box out : Outbox G κ} {X : Rho → Mat}
theorem heard_zero (s : st.stage = 0) (e : ev A (st.step (fun _ => none) X box) = some (out, st')) {j : Party} (z : j ≠ st.me) :
    st'.heard₀ st.me = Engine.Keygen.Bind.helloOf (out j) := by
  unfold PState.step at e
  rw [s] at e
  refine (?_ : Game.Post A st.round₀ fun o => o.2.heard₀ st.me = Engine.Keygen.Bind.helloOf (o.1 j)) _ e
  unfold PState.round₀
  exact .bind fun _ _ => .pure (by simp only [update_self, if_neg z]; rfl)
theorem heard_one (s : st.stage = 1) (e : ev A (st.step (fun _ => none) X box) = some (out, st')) (j : Party) :
    st'.heard₀ j = if j = st.me then st.heard₀ j else Engine.Keygen.Bind.helloOf (box j) := by
  unfold PState.step at e
  rw [s] at e
  refine (?_ : Game.Post A (st.round₁ box) fun o => o.2.heard₀ j = if j = st.me then st.heard₀ j else
    Engine.Keygen.Bind.helloOf (box j)) _ e
  unfold PState.round₁
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .pure (if_congr .rfl rfl ?_)
  rcases box j with _ | _ | _ | _ <;> rfl
end Heard

/-- The broadcasts without the heads of round 1. -/
def bare (sent : ℕ → Party → Option Bytes) : ℕ → Party → Option Bytes := fun r j =>
  if r = 1 then (sent r j).map (·.drop 85) else sent r j
theorem bare_update (sent : ℕ → Party → Option Bytes) (s : ℕ) (i : Party) (y : Bytes) :
    bare (update sent s (update (sent s) i (some y))) =
      update (bare sent) s (update (bare sent s) i (some (if s = 1 then y.drop 85 else y))) := by
  funext r j
  by_cases a : r = s
  · subst a
    by_cases b : j = i
    · subst b
      simp only [bare, update_self]
      split <;> rfl
    · simp only [bare, update_self, update_of_ne b]
  · simp only [bare, update_of_ne a]
variable {B : Hashes} {Yb : Type}
def Table.bare (t : Table B) : Game.Table B := { t.toTable with sent := Bound.bare t.sent }
/-- What binds party i's fresh string, own broadcast, reply of round 1, digest and Bound to its state. -/
structure Extra (i : Party) (st : State B) (fresh : Str32) (own : Option (Hello (kem B))) (sent : Option Bytes) (digest : Option Str64)
    (bound : Option (Std.Array U8 64#usize)) : Prop where
  fresh : st.fresh = fresh
  own : st.stage = 1 → own = st.heard₀ i
  early : st.stage ≤ 1 → sent = none
  head : sent.map (·.take 85) = digest.map fun d => headOf i (str64 d)
  bound : st.stage = 2 → ∃ b ∈ bound, ∃ d ∈ digest, bytes b.val = str64 d
/-- Each digest of the note is the hash of what the party heard, which has the lengths of round 0. -/
def Formed (keys : Identity) (m : Note (kem B)) : Prop := ∀ i, ∀ d ∈ m.digest i, str64 d = B.sha (hashed B keys m i) ∧
  ∀ j : Party, (m.heard i j).2.length = 2 - j.val
variable (C : Outside B) (T : Tables B) (c : Party) (keys : Identity)
structure Match (t : Table B) (n : Game.Note) (r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)) : Prop where
  game : Game.Match C.toOutside T c t.bare n r.run
  note : t.note = r.note
  roles : r.note.roles = r.run.roles
  extra : ∀ i ≠ c, Extra i (r.run.party i) (t.fresh i) (r.note.own i) (t.sent 1 i) (r.note.digest i) (t.bound i)
  formed : Formed keys r.note
def Inv (w : World B) (N : List Game.Note) (rs : Runs B Yb) : Prop := N.length = w.runs.length ∧ rs.length = w.runs.length ∧
  ∀ (k : ℕ) t n r, w.runs[k]? = some t → N[k]? = some n → rs[k]? = some r → Match C T c keys t n r
variable {C T c keys} {w : World B} {N N' : List Game.Note} {rs : Runs B Yb} {t : Table B} {n : Game.Note}
  {r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)} {i : Party}
theorem Inv.set (h : Inv C T c keys w N rs) {k : ℕ} {t' n' r'} (M : Match C T c keys t' n' r') (e : N' = N.set k n') :
    Inv C T c keys { w with runs := w.runs.set k t' } N' (rs.set k r') := by
  subst e
  refine ⟨by simp [h.1], by simp [h.2.1], fun j t n R a b d => ?_⟩
  by_cases e : k = j
  · subst e
    rw [List.getElem?_set_self'] at a b d
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 d
    exact M
  · rw [List.getElem?_set_ne e] at a b d
    exact h.2.2 j t n R a b d
theorem Inv.cases (h : Inv C T c keys w N rs) (k : ℕ) : w.runs[k]? = none ∧ N[k]? = none ∧ rs[k]? = none ∨
    ∃ t n r, w.runs[k]? = some t ∧ N[k]? = some n ∧ rs[k]? = some r ∧ Match C T c keys t n r := by
  by_cases l : k < w.runs.length
  · have a := List.getElem?_eq_getElem l
    have b := List.getElem?_eq_getElem (h.1.symm ▸ l : k < N.length)
    have d := List.getElem?_eq_getElem (h.2.1.symm ▸ l : k < rs.length)
    exact .inr ⟨_, _, _, a, b, d, h.2.2 k _ _ _ a b d⟩
  · exact .inl ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by have := h.1; omega),
      List.getElem?_eq_none (by have := h.2.1; omega)⟩
theorem Inv.notes (h : Inv C T c keys w N rs) : w.runs.map (·.note) = rs.map (·.note) := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map, List.getElem?_map]
  rcases h.cases k with ⟨a, -, d⟩ | ⟨t, n, r, a, -, d, M⟩ <;> rw [a, d]
  · rfl
  · exact congrArg some M.note
theorem Inv.formed (h : Inv C T c keys w N rs) : ∀ m ∈ w.runs.map (·.note), Formed keys m := by
  intro m a
  obtain ⟨k, a⟩ := List.getElem?_of_mem a
  rw [List.getElem?_map] at a
  rcases h.cases k with ⟨b, -, -⟩ | ⟨t, n, r, b, -, -, M⟩ <;> rw [b] at a
  · cases a
  · rw [← (Option.some.inj a : t.note = m), M.note]; exact M.formed
/-- The note m differs from that of r at party i alone, as far as the relation reads it. -/
def Beside (r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)) (i : Party) (m : Note (kem B)) : Prop :=
  m.roles = r.note.roles ∧ ∀ j ≠ i, m.own j = r.note.own j ∧ m.digest j = r.note.digest j
theorem Match.stop (M : Match C T c keys t n r) (z : i ≠ c) (k : (r.run.party i).kept = none) (s : ℕ) {m : Note (kem B)} (b : Beside r i m)
    (f : Formed keys m) (x : Extra i (r.run.party i).stop (t.fresh i) (m.own i) (t.sent 1 i) (m.digest i) (t.bound i)) :
    Match C T c keys ⟨{ t.toLinked with phase := update t.phase i .stopped }, m⟩ n ⟨r.run.after i s none, m⟩ := by
  refine ⟨M.game.stop z k s, rfl, b.1.trans M.roles, fun j a => ?_, f⟩
  show Extra j (update r.run.party i (r.run.party i).stop j) (t.fresh j) (m.own j) (t.sent 1 j) (m.digest j) (t.bound j)
  by_cases e : j = i
  · subst e; rw [update_self]; exact x
  · rw [update_of_ne e, (b.2 j e).1, (b.2 j e).2]; exact M.extra j a
theorem Match.live (M : Match C T c keys t n r) (z : i ≠ c) (P : Points B T) (K : Takes B) {box out} {st' : State B} {x' y d}
    (e : run (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (PState.step (r.run.party i) noExt expandA box) =
      some (out, st')) (l : (r.run.party i).stage ≤ 8) (going : (r.run.party i).stopped = false) (fit : Fit st')
    (X : Holds (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) x' st')
    (hy : (if (r.run.party i).stage = 1 then y.drop 85 else y) =
      sealed (hashesAt C.toOutside T t.bare i) st' (r.run.party i).stage out) {m : Note (kem B)} (b : Beside r i m)
    (f : Formed keys m) (x : Extra i st' (t.fresh i) (m.own i) (if (r.run.party i).stage = 1 then some y else t.sent 1 i) (m.digest i) d) :
    Match C T c keys ⟨{ t.toLinked with
        phase := update t.phase i (.live x'), bound := update t.bound i d
        sent := update t.sent (r.run.party i).stage (update (t.sent (r.run.party i).stage) i (some y)) }, m⟩
      { n with stage := update n.stage i ((r.run.party i).stage + 1) } ⟨r.run.after i (r.run.party i).stage (some (out, st')), m⟩ := by
  obtain ⟨me, ρ, -, -⟩ := M.game.self i z
  have S := Game.stepped (A := answers _ _) expandA e
  refine ⟨M.game.set z (sent := bare _) ⟨S.same.1.trans me, S.same.2.1.trans ρ, fit, S.stage.1.symm⟩ ⟨X, S.same.2.2.2.trans going⟩ ?_,
    rfl, b.1.trans M.roles, fun j a => ?_, f⟩
  · rw [bare_update, hy]
    refine M.game.cast fun lo => ?_
    exact (congrArg₂ (fun ρ j => Game.Cast B ρ _ j out _) ρ me).mp (Game.cast_sealed e l P K lo)
  show Extra j (update r.run.party i st' j) (t.fresh j) (m.own j)
    (update t.sent (r.run.party i).stage (update (t.sent (r.run.party i).stage) i (some y)) 1 j) (m.digest j) (update t.bound i d j)
  by_cases e : j = i
  · subst e
    rw [update_self, update_self]
    convert x using 1
    split
    · rename_i o; rw [o, update_self, update_self]
    · rw [update_of_ne (Ne.symm ‹_›)]
  · rw [update_of_ne e, update_of_ne e, (b.2 j e).1, (b.2 j e).2]
    convert M.extra j a using 1
    by_cases o : (r.run.party i).stage = 1
    · rw [o, update_self, update_of_ne e]
    · rw [update_of_ne (Ne.symm o)]
theorem Match.kept (M : Match C T c keys t n r) (z : i ≠ c) {A box out} {st' : State B} {y} (S : Stepped A (r.run.party i) box out st')
    (s : (r.run.party i).stage = 9) (fit : Fit st') (X : ∃ sh ∈ st'.kept, IsShare (hashesAt C.toOutside T t.bare i) y st' sh) :
    Match C T c keys ⟨{ t.toLinked with phase := update t.phase i (.kept y) }, r.note⟩
      { n with stage := update n.stage i ((r.run.party i).stage + 1) }
      ⟨r.run.after i (r.run.party i).stage (some (out, st')), r.note⟩ := by
  obtain ⟨me, ρ, -, -⟩ := M.game.self i z
  have top := S.stage.1
  refine ⟨M.game.set z ⟨S.same.1.trans me, S.same.2.1.trans ρ, fit, S.stage.1.symm⟩ ⟨X, .inr (by omega)⟩ fun j a r lo => ?_,
    rfl, M.roles, fun j a => ?_, M.formed⟩
  · rw [update_of_ne (by omega)]; exact M.game.sent j a r lo
  show Extra j (update r.run.party i st' j) (t.fresh j) (r.note.own j) (t.sent 1 j) (r.note.digest j) (t.bound j)
  by_cases e : j = i
  · subst e
    rw [update_self]
    exact ⟨S.same.2.2.1.trans (M.extra j a).fresh, by omega, by omega, (M.extra j a).head, by omega⟩
  · rw [update_of_ne e]; exact M.extra j a

end Refine.Nunatak.Keygen.Bound
