import Refine.Nunatak.Proof.JoinedSigned.Step
import Nunatak.Engine.Keygen.Proof.Signed.Core
/-! # A delivery with a signature is one of Statement.JoinedBound, or it takes a forged reply -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme Valid shut plain_eq)
open Refine.Nunatak.Keygen
open Refine.Nunatak.Keygen.Game (onto)
open Refine.Nunatak.Keygen.Bound (hashed noted headOf_length)
open Refine.Nunatak.Keygen.Linked (Identity Keyed called)
open Refine.Nunatak.Wire (world)

variable {B : Keygen.Hashes} {Γ : Scheme} {C : Linked.Outside B} {T : Game.Tables B × Whole.Tables} {c : Party} {keys : Identity}
  {pk : Party → Γ.PK}
/-- The bytes that the caller takes. -/
def took (key : Γ.PK) (signed : Option (Bytes × Γ.Sig)) : Option Bytes :=
  signed.bind fun m => if Valid key m.1 m.2 ∧ m.1.length < 2 ^ 30 then some m.1 else none
theorem taken_eq (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (key : Γ.PK) (signed) : taken key signed = pure (took key signed) := by
  rcases signed with _ | m
  · rfl
  · rw [taken, plain_eq (V ..)]; rfl
theorem took_some {key : Γ.PK} {signed y} (h : took key signed = some y) :
    ∃ σ, signed = some (y, σ) ∧ Valid key y σ ∧ y.length < 2 ^ 30 := by
  obtain ⟨m, rfl, e⟩ := Option.bind_eq_some_iff.1 h
  split at e
  · cases e; exact ⟨_, rfl, ‹_›⟩
  · cases e
/-- The first run in which party j sent the bytes. -/
def source (w : Keygen.Bound.World B) (j : Party) (y : Option Bytes) : Option ℕ :=
  y.bind fun y => w.runs.findIdx? fun u => u.sent 1 j = some y
variable (c) in
def after (w : Keygen.Bound.World B) (k : ℕ) (t : Keygen.Bound.Table B) (i : Party) (s : ℕ) (z : Bytes) (src : Option ℕ)
    (r : Option Bytes × Linked.Table B) : Keygen.Bound.World B :=
  { w with runs := w.runs.set k ⟨r.2, noted c (w.runs.map (·.note)) t.note i s z src r.1⟩ }
theorem noted_none (N) (n : Nunatak.Engine.Keygen.Bind.Note (kem B)) (i z o) : noted c N n i 2 z none o = n := by
  simp [noted]
theorem bound_deliver {w : Keygen.Bound.World B} {k : ℕ} {t : Keygen.Bound.Table B} {i x z} {src : Option ℕ} {r} (cl) (a : w.runs[k]? = some t) (l : t.phase i = .live x)
    (ok : ¬ (i = c ∨ 2 ^ 30 ≤ z.length))
    (e : called c C T.1 keys t.toLinked i x z (((src.bind (w.runs[·]?)).bind fun u => u.sent 1 (third i c)).getD []) = some r) :
    Bound.runs C T c keys cl (.deliver k i z src) w = pure (r.1, after c w k t i x.step.val z src r) := by
  simp only [Bound.runs, Keygen.Bound.host, a, l, if_neg ok, e]
  rfl
theorem deliver_eq (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) {s : Signed.State B Γ} {k : ℕ} {t : Keygen.Bound.Table B} {i x z signed r}
    (e : called c C T.1 keys t.toLinked i x z ((took (pk (third i c)) signed).getD []) = some r) {src}
    (hs : source s.w (third i c) (took (pk (third i c)) signed) = src) :
    deliver C T c pk keys s k t i x z signed = (fun σ => (r.1.map (·, σ), ⟨after c s.w k t i x.step.val z src r, s.abroad,
      if x.step.val = 2 ∧ r.1.isSome ∧ src = none then signed.map (third i c, ·) else none⟩)) <$>
      (if x.step.val = 1 then r.1.elim (pure none) (sign i) else pure none) := by
  subst hs
  unfold deliver
  rw [taken_eq V, Nunatak.Engine.Keygen.Signed.shut_pure, pure_bind]
  simp only [e]
  split <;> simp only [map_eq_pure_bind] <;> rfl
variable (G : ∀ n cs, @Keygen.Calls (onto B (C.H T.1 n cs)) (C.X T.1 n cs))
  (K : ∀ n cs own, let H := onto B (C.H T.1 n cs)
    @BindCalls H (C.X T.1 n cs) (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles)
  (ks : Keyed keys) (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ))
include G K ks V in
theorem deliver_cases {s : Signed.State B Γ} (I : Sound C T c keys s.w) {k : ℕ} {t : Keygen.Bound.Table B} {i x z} (signed) (cl) (a : s.w.runs[k]? = some t)
    (l : t.phase i = .live x) (ok : ¬ (i = c ∨ 2 ^ 30 ≤ z.length)) {src}
    (hs : source s.w (third i c) (took (pk (third i c)) signed) = src) :
    (∃ y r, Ends c t.toLinked i x.step.val y r ∧
      Bound.runs C T c keys cl (.deliver k i z src) s.w = pure (r.1, after c s.w k t i x.step.val z src r) ∧
      deliver C T c pk keys s k t i x z signed = (fun σ => (r.1.map (·, σ), ⟨after c s.w k t i x.step.val z src r, s.abroad, none⟩)) <$>
        (if x.step.val = 1 then r.1.elim (pure none) (sign i) else pure none)) ∨
    ∃ y σ o u, Valid (pk (third i c)) y σ ∧ (∀ v ∈ s.w.runs, v.sent 1 (third i c) ≠ some y) ∧
      (∃ d ∈ t.note.digest i, y.take 85 = headOf (third i c) (str64 d) ∧ str64 d = B.sha (hashed B keys t.note i)) ∧
      deliver C T c pk keys s k t i x z signed =
        pure (o, ⟨{ s.w with runs := s.w.runs.set k ⟨u, t.note⟩ }, s.abroad, some (third i c, y, σ)⟩) := by
  obtain ⟨own, st, held, me, -, two⟩ := I.live a (not_or.1 ok).1 l
  have ends {y : Bytes} (ly : y.length < 2 ^ 30) := called_ends G K ks (t := t.toLinked) held me (not_or.1 ok).1
    (fun h => let ⟨_, e, _⟩ := two h; by rw [show t.toLinked.bound i = _ from e]; rfl) (not_le.1 (not_or.1 ok).2) ly
  have short : ((took (pk (third i c)) signed).getD []).length < 2 ^ 30 := by
    rcases e : took (pk (third i c)) signed with _ | y
    · simp
    · exact let ⟨_, _, _, h⟩ := took_some e; h
  obtain ⟨r, e, E⟩ := ends short
  have eq := deliver_eq (s := s) (k := k) V e hs
  have same (h : called c C T.1 keys t.toLinked i x z (((src.bind (s.w.runs[·]?)).bind fun u => u.sent 1 (third i c)).getD []) = some r)
      (n : ¬ (x.step.val = 2 ∧ r.1.isSome ∧ src = none)) := And.intro E (And.intro (bound_deliver cl a l ok h) (eq.trans (by rw [if_neg n])))
  have empty (h : x.step.val = 2) : called c C T.1 keys t.toLinked i x z [] = some (none, stopT t.toLinked i .stopped) := by
    obtain ⟨r, e, rfl | ⟨n, -⟩ | ⟨_, _, _, -, -, n⟩⟩ := ends (y := []) (by simp)
    · exact e
    · omega
    · obtain ⟨b, -, n⟩ := n h
      have := congrArg List.length n
      rw [headOf_length] at this
      simp only [List.take_nil, List.length_nil] at this; omega
  by_cases s2 : x.step.val = 2
  swap; · exact .inl ⟨_, r, same ((called_blind _ _ s2).trans e) fun h => s2 h.1⟩
  rcases src with _ | b
  swap
  · obtain ⟨y, ey, f⟩ := Option.bind_eq_some_iff.1 (show (took (pk (third i c)) signed).bind _ = some b from hs)
    obtain ⟨lb, f, -⟩ := List.findIdx?_eq_some_iff_getElem.1 f
    refine .inl ⟨_, r, same ?_ nofun⟩
    rw [ey] at e
    rw [Option.bind_some, List.getElem?_eq_getElem lb, Option.bind_some, of_decide_eq_true f]
    exact e
  rcases E with rfl | ⟨n, -⟩ | ⟨x', w, d, rfl, -, n⟩
  · exact .inl ⟨_, _, same (empty s2) nofun⟩
  · omega
  rcases ey : took (pk (third i c)) signed with _ | y
  · rw [ey] at e
    cases (empty s2).symm.trans e
  obtain ⟨σ, rfl, v, -⟩ := took_some ey
  obtain ⟨b, hb, n⟩ := n s2
  obtain ⟨b', hb', d', hd, e₁, e₂⟩ := two s2
  obtain rfl : b = b' := Option.some.inj ((show t.bound i = some b from hb).symm.trans hb')
  rw [ey] at n
  refine .inr ⟨y, σ, some (w, none), liveT t.toLinked i x.step.val x' w d, v, fun u hu f => ?_, ⟨d', hd, e₁ ▸ n, e₂⟩, ?_⟩
  · rw [ey, source, Option.bind_some, List.findIdx?_eq_none_iff] at hs
    simpa [f] using hs u hu
  · rw [eq]
    simp only [s2, after, noted_none]
    rfl

end Refine.Nunatak.Joined.Signed
