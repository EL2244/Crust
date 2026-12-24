import Refine.Nunatak.Proof.JoinedSigned.Defs
import Refine.Nunatak.Proof.JoinedBound.Runs
/-! # What one public call does, on any bytes in the other honest party's place -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (third)
open Refine.Nunatak.Keygen
open Refine.Nunatak.Keygen.Game (onto Phase value value_of_spec slice_of_length)
open Refine.Nunatak.Keygen.Bound (hashed gives_ok next_stage)
open Refine.Nunatak.Keygen.Linked (Identity Keyed called)
open Refine.Nunatak.Wire (world)

theorem never_none {α : Type} {q : world.Prog α} : ¬ Leaves (fun _ => False) q := by
  induction q with
  | ret a => exact id
  | draw l k ih => exact fun h => let ⟨x, _⟩ := l.support_nonempty; ih x (h x)
  | ask x => exact x.elim
theorem near_left {α β : Type} {R : α → β → Prop} {p : world.Prog α} {q} (h : Near R (fun _ => False) p q) :
    Leaves (fun a => ∃ b, R a b) p := by
  induction h with
  | ret r => exact ⟨_, r⟩
  | draw l _ ih => exact ih
  | right l _ ih => exact let ⟨x, _⟩ := l.support_nonempty; ih x
  | bad b => exact (never_none b).elim

variable {B : Keygen.Hashes} {C : Linked.Outside B} {T : Game.Tables B × Whole.Tables} {c : Party} {keys : Identity}
/-- The table after a call that refuses, keeps a share or answers. -/
def stopT (t : Linked.Table B) (i : Party) (ph : Phase) : Linked.Table B := { t with phase := update t.phase i ph }
def liveT (t : Linked.Table B) (i : Party) (s : ℕ) (x' : nunatak.keygen.Keygen) (w : Bytes) (d : Option (Std.Array U8 64#usize)) :
    Linked.Table B := { t with
  phase := update t.phase i (.live x'), sent := update t.sent s (update (t.sent s) i (some w)), bound := update t.bound i d }
/-- The three ways in which a call ends. -/
def Ends (c : Party) (t : Linked.Table B) (i : Party) (s : ℕ) (y : Bytes) (r : Option Bytes × Linked.Table B) : Prop :=
  r = (none, stopT t i .stopped) ∨ (s = 9 ∧ ∃ sh, r = (some [], stopT t i (.kept sh))) ∨
    ∃ x' w d, r = (some w, liveT t i s x' w d) ∧ x'.step.val = s + 1 ∧
      (s = 2 → ∃ b ∈ t.bound i, y.take 85 = headOf (third i c) (bytes b.val))
theorem named_ok {p n d x u} (h : Keygen.named p n d x = .ok u) : x.take 85 = headOf p d := by
  unfold Keygen.named at h
  split at h
  · cases h
  split at h
  · assumption
  · cases h
variable (G : ∀ n cs, @Keygen.Calls (onto B (C.H T.1 n cs)) (C.X T.1 n cs))
  (K : ∀ n cs own, let H := onto B (C.H T.1 n cs)
    @BindCalls H (C.X T.1 n cs) (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles)
  (ks : Keyed keys)
include G K ks in
theorem called_ends {t : Linked.Table B} {i x own st} (held : Holds (onto B (C.H T.1 (t.fresh i) (t.coins i))) own x st) (me : st.me = i)
    (ne : i ≠ c) (two : x.step.val = 2 → (t.bound i).isSome) {z y : Bytes} (lz : z.length < 2 ^ 30) (ly : y.length < 2 ^ 30) :
    ∃ r ∈ called c C T.1 keys t i x z y, Ends c t i x.step.val y r := by
  have xs : x.step.val = st.stage := held.place.2.1
  unfold called
  simp only [Linked.rounded_eq, listed_bind]
  obtain ⟨z', ez, -⟩ := slice_of_length (x := if x.step.val = 0 then [] else z) (by split <;> [simp; omega])
  rw [ez, Option.bind_some]
  letI := C.X T.1 (t.fresh i) (t.coins i)
  split
  · rename_i one
    obtain ⟨r, e, p⟩ := value_of_spec ((K _ _ own).bind x st keys z' held ks.2)
    rw [e]
    rcases r with ⟨b, reply⟩ | _
    swap; · exact ⟨_, rfl, .inl rfl⟩
    obtain ⟨o, -, p, s, -⟩ := gives_ok p
    exact ⟨_, rfl, .inr (.inr ⟨_, _, _, rfl, (show b.state.step.val = o.2.stage from p.place.2.1).trans (by omega), by omega⟩)⟩
  split
  · rename_i s2
    obtain ⟨d, ed⟩ := Option.isSome_iff_exists.1 (two s2)
    obtain ⟨y', ey, by'⟩ := slice_of_length (x := y) (by omega)
    rw [ed, Option.bind_some, ey, Option.bind_some]
    obtain ⟨r, e, p⟩ := value_of_spec ((K _ _ own).checked ⟨x, d⟩ st (if lower i = c then z' else y') (if lower i = c then y' else z')
      held (by omega))
    rw [e]
    rcases r with ⟨x', reply⟩ | _
    swap; · exact ⟨_, rfl, .inl rfl⟩
    obtain ⟨o, eo, p, -⟩ := gives_ok p
    have s : x'.step.val = o.2.stage := p.place.2.1
    rw [me] at eo
    unfold unbound at eo
    rcases a : Keygen.named (lower i) ((lower i).val * 1568) (bytes d.val) (bytes (if lower i = c then z' else y').val) with _ | u
    · rw [a] at eo; cases eo
    rcases b : Keygen.named (higher i) ((higher i).val * 1568) (bytes d.val) (bytes (if lower i = c then y' else z').val) with _ | v
    · rw [a, b] at eo; cases eo
    rw [a, b] at eo
    have n : o.2.stage = st.stage + 1 := next_stage (show next _ own st _ _ = .ok o from eo)
    refine ⟨_, rfl, .inr (.inr ⟨_, _, _, rfl, by omega, fun _ => ⟨d, ed, ?_⟩⟩)⟩
    have f := (by decide : ∀ i c : Party, i ≠ c → (lower i = c → higher i = third i c) ∧ (lower i ≠ c → lower i = third i c)) i c ne
    by_cases l : lower i = c
    · rw [if_pos l, by', f.1 l] at b; exact named_ok b
    · rw [if_neg l, by', f.2 l] at a; exact named_ok a
  split
  · rename_i nine
    obtain ⟨r, e, -⟩ := value_of_spec ((G _ _).finish own x st z' held)
    rw [e]
    cases r
    exacts [⟨_, rfl, .inr (.inl ⟨nine, _, rfl⟩)⟩, ⟨_, rfl, .inl rfl⟩]
  · obtain ⟨r, e, p⟩ := value_of_spec ((K _ _ own).round x st z' held)
    rw [e]
    rcases r with ⟨x', reply⟩ | _
    swap; · exact ⟨_, rfl, .inl rfl⟩
    obtain ⟨o, eo, p, -⟩ := gives_ok p
    rw [if_neg (by omega)] at eo
    have n : o.2.stage = st.stage + 1 := next_stage eo
    have s : x'.step.val = o.2.stage := p.place.2.1
    exact ⟨_, rfl, .inr (.inr ⟨_, _, _, rfl, by omega, by omega⟩)⟩
/-- Only round 2 reads the other honest party's bytes. -/
theorem called_blind {t : Linked.Table B} {i x} {z : Bytes} (y y' : Bytes) (s : x.step.val ≠ 2) :
    called c C T.1 keys t i x z y = called c C T.1 keys t i x z y' := by
  unfold called
  simp only [s, if_false]
variable (C T c keys) in
/-- The runs on the code are those of a run of the model. -/
def Sound (w : Keygen.Bound.World B) : Prop := ∃ N rs, Bound.Even C T c keys w N rs
theorem Sound.start : Sound C T c keys ⟨[], false⟩ := ⟨[], [], ⟨rfl, rfl, fun _ _ _ _ a => nomatch a⟩, rfl, nofun⟩
theorem Sound.live {w} (I : Sound C T c keys w) {k : ℕ} {t : Keygen.Bound.Table B} {i x} (a : w.runs[k]? = some t) (z : i ≠ c) (l : t.phase i = .live x) :
    ∃ own st, Holds (onto B (C.H T.1 (t.fresh i) (t.coins i))) own x st ∧ st.me = i ∧ (x.step.val ≤ 1 → t.sent 1 i = none) ∧
      (x.step.val = 2 → ∃ b ∈ t.bound i, ∃ d ∈ t.note.digest i, bytes b.val = str64 d ∧ str64 d = B.sha (hashed B keys t.note i)) := by
  obtain ⟨N, rs, E⟩ := I
  rcases E.1.cases k with ⟨b, -, -⟩ | ⟨t', n, R, b, -, -, M⟩ <;> rw [a] at b
  · cases b
  cases b
  have ph : Game.PhaseAt _ _ _ (t.phase i) := M.game.phase i z
  rw [l] at ph
  have xs : x.step.val = (R.run.party i).stage := ph.1.place.2.1
  refine ⟨_, _, ph.1, (M.game.self i z).1, fun h => (M.extra i z).early (xs ▸ h), fun h => ?_⟩
  obtain ⟨b, hb, d, hd, e⟩ := (M.extra i z).bound (xs ▸ h)
  rw [M.note]
  exact ⟨b, hb, d, hd, e, (M.formed i d hd).1⟩
theorem Sound.next (g : Game.Coded) (G : Generates) (D : Keygen.Bound) (W : Words64) {F : Prf B} (P : Game.Points B T.1) (K : Game.Takes B)
    (E : Game.Expands B F) (ks : Keyed keys) (s) (m : Bound.Run B) {w} (I : Sound C T c keys w) :
    Leaves (fun r => Sound C T c keys r.2) (Bound.runs C T c keys s m w) :=
  let ⟨_, _, I⟩ := I
  Code.leaves_mono (near_left (Bound.run_move (g := g) G D W P K E ks s m I)) fun _ ⟨_, r⟩ => ⟨_, _, r.2⟩

end Refine.Nunatak.Joined.Signed
