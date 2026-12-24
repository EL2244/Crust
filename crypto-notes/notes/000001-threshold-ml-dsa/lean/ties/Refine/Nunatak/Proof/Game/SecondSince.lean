import Refine.Nunatak.Proof.Game.Second
/-! # Each outcome of an item of cosign keeps Since -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

namespace Second
theorem grows_same {n n' : Note} (a : n'.batches = n.batches) (b : n'.attempts = n.attempts) (d : n'.nonces = n.nonces) :
    Grows n n' := ⟨a, by rw [b], fun t => by rw [b]; exact id, fun t => by unfold Note.spent; rw [b, d]; exact id, by rw [d]⟩
theorem grows_mark (n : Note) (t : ℕ) {f : NonceNote → NonceNote}
    (hf : ∀ m, (f m).id = m.id ∧ (m.spent = true → (f m).spent = true)) : Grows n (n.mark t f) := by
  refine ⟨rfl, rfl, fun _ => id, fun u x => ?_, List.ext_getElem? fun a => ?_⟩
  · simp only [Note.spent, Note.mark, List.getElem?_modify] at x ⊢
    cases e : n.nonces[n.attempts[u]!.nonce]? with
    | none => rfl
    | some m => rw [e] at x; simp only [Option.map_eq_map, Option.map_some, Option.elim] at x ⊢; split; exacts [(hf m).2 x, x]
  · simp only [Note.mark, List.getElem?_map, List.getElem?_modify]
    cases n.nonces[a]? with
    | none => rfl
    | some m => simp only [Option.map_eq_map, Option.map_some]; split; exacts [congrArg some (hf m).1, rfl]
theorem grows_drop (n : Note) (t : ℕ) : Grows n (n.drop t) := grows_mark n t fun _ => ⟨rfl, fun _ => rfl⟩
theorem grows_free (n : Note) (t : ℕ) : Grows n (n.free t) := grows_mark n t fun _ => ⟨rfl, id⟩
theorem grows_use (n : Note) (t : ℕ) : Grows n (n.use t) := by
  refine Grows.trans (n := { n with attempts := n.attempts.modify t ({ · with used := true }) }) ?_
    (grows_mark _ t fun _ => ⟨rfl, id⟩)
  have g (u : ℕ) := use_get n t u
  simp only [Note.use, mark_attempts] at g
  refine ⟨rfl, List.ext_getElem? fun a => ?_, fun u x => ?_, fun u x => ?_, rfl⟩
  · simp only [List.getElem?_map, List.getElem?_modify]
    cases n.attempts[a]? with
    | none => rfl
    | some m => simp only [Option.map_eq_map, Option.map_some]; split <;> rfl
  · show (n.attempts.modify t _)[u]!.used = true
    rw [g]; split; exacts [rfl, x]
  · unfold Note.spent at x ⊢
    have : (n.attempts.modify t ({ · with used := true }))[u]!.nonce = n.attempts[u]!.nonce := by rw [g]; split <;> rfl
    dsimp only; rw [this]; exact x
theorem drop_spent {n : Note} (t : ℕ) : (n.drop t).spent t = true := by
  simp only [Note.spent, Note.drop, Note.mark, List.getElem?_modify, if_true]
  cases n.nonces[n.attempts[t]!.nonce]? <;> rfl
theorem maskRange (P : AttemptPiece) : MaskRange (maskOf P) := fun i => by
  have := (P.1 i).isLt; unfold maskOf; omega

variable {c : Corruption} {K : Keys} {p : Party} {msg : Bytes} {S : ℕ → Signer → Prop} {N₀ : Notes} {st₀ : MState}
  {N N' : Notes} {s : MState} {z : Session}
/-- The notes move on within the session z. -/
structure Walk (p : Party) (N N' : Notes) (z : Session) : Prop where
  others : ∀ p' ≠ p, N'.party p' = N.party p' ∧ N'.approvals p' = N.approvals p'
  names : N'.names = N.names ∧ N'.link = N.link
  grows : Grows (N.party p) (N'.party p)
  session : ∃ z' ∈ (N'.party p).session, z'.msg = z.msg ∧ z'.width = z.width ∧ ∀ u ∈ z'.steps, ∀ t ∈ u.attempt,
    u ∈ z.steps ∨ Taken (N.party p) (N'.party p) t ∧ Shaped ((N.party p).id t) z.msg u
theorem Walk.flying (w : Walk p N N' z) (hz : (N.party p).session = some z) (t : ℕ) (x : Flying (N'.party p) t) :
    Flying (N.party p) t ∨ True ∧ Taken (N.party p) (N'.party p) t := by
  obtain ⟨z', hz', -, -, h⟩ := w.session
  obtain ⟨u, hu, ht⟩ := x
  rcases h u (by simpa [Note.steps, Option.mem_def.1 hz'] using hu) t ht with y | y
  exacts [.inl ⟨u, by simpa [Note.steps, hz] using y, ht⟩, .inr ⟨trivial, y.1⟩]
theorem Walk.shaped (w : Walk p N N' z) (hz : (N.party p).session = some z) (h : Since c K p True msg S N₀ st₀ N s) :
    ∀ z ∈ (N'.party p).session, z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt, Shaped ((N'.party p).id t) z.msg u := by
  obtain ⟨z', hz', a, -, b⟩ := w.session
  intro y hy
  obtain rfl : z' = y := Option.some.inj (hz'.symm.trans hy)
  obtain ⟨l, sh⟩ := h.links.shaped p z hz
  refine ⟨a ▸ l, fun u hu t ht => ?_⟩
  rw [a, w.grows.id]
  exact (b u hu t ht).elim (fun x => sh u x t ht) (·.2)
theorem Walk.since (w : Walk p N N' z) (hz : (N.party p).session = some z) (h : Since c K p True msg S N₀ st₀ N s)
    (sealed : N'.sealed = N.sealed) : Since c K p True msg S N₀ st₀ N' s :=
  h.step w.others w.names w.grows (.refl p s) (.refl s) (fun _ r hr _ _ _ e => .inl ⟨r, hr, e⟩) (w.flying hz)
    ⟨fun _ _ hk _ => hk, fun _ _ hr _ => hr⟩ (fun _ x => .inl (sealed ▸ x)) (w.shaped hz h) (more := []) rfl
    fun _ x => by cases x
/-- The model ends p's session, after an abort or at the end of the call. -/
theorem ended {A} (h : Since c K p A msg S N₀ st₀ N s) (h₀ : Sound p (N₀.party p) N₀.names st₀) :
    Since c K p A msg S N₀ st₀ N (s.endSession p) := by
  refine h.step (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ (.refl _) (Frame.endSession s p) (Moves.endSession s p)
    (fun j r hr _ m _ e => .inl ⟨r, hr, e⟩) (fun _ => .inl) ⟨fun a k hk hn => ?_, fun j r hr _ => hr⟩ (fun e x => .inl x)
    (h.links.shaped p) (more := []) rfl fun e x => by cases x
  have hn₀ : ∀ m ∈ (N₀.party p).nonces, N₀.names.nonce m.id ≠ a := fun m hm e => by
    have : m.id ∈ (N.party p).nonces.map (·.id) := h.grows.ids.symm ▸ List.mem_map_of_mem hm
    obtain ⟨m', hm', e'⟩ := List.mem_map.1 this
    exact hn m' hm' (by rw [e', h.names.1]; exact e)
  have l : a < st₀.nonces.length := h.frame.lengths.1 ▸ (List.getElem?_eq_some_iff.1 hk).1
  have e₀ := h.unheld.1 a _ (List.getElem?_eq_getElem l) hn₀
  obtain rfl : st₀.nonces[a] = k := Option.some.inj (e₀.symm.trans hk)
  have : st₀.nonces[a].endBy p = st₀.nonces[a] := endBy_self fun i own => by
    by_contra x
    obtain ⟨j, x⟩ := Option.ne_none_iff_exists'.1 x
    obtain ⟨z, hz, u, hu, t, ht, rfl, g⟩ := h₀.live a _ (List.getElem?_eq_getElem l) i j own x
    obtain ⟨m', r', k', i', P⟩ := h₀.placed ((h₀.session z hz).2.2.2.2 u hu t ht).1
    have : r'.nonce = a := by simpa [(find_iff.1 P.find).1] using g
    exact hn₀ m' (List.mem_of_getElem? P.note) (P.nonce.symm.trans this)
  simp [State.endSession, Option.mem_def.1 hk, this]
theorem finished {A} (h : Since c K p A msg S N₀ st₀ N s) (h₀ : Sound p (N₀.party p) N₀.names st₀) :
    Since c K p A msg S N₀ st₀ (N.upd p Note.finish) (s.endSession p) :=
  (ended h h₀).notes (Grows.finish _) (fun t ⟨u, hu, _⟩ => by simp [Note.steps] at hu) fun z hz => by simp at hz

variable {t : ℕ} {m : NonceNote} {r r' : ARec} {n n' : NRec}
/-- A step of E₂ on its attempt t. -/
theorem Walk.put (w : Walk p N N' z) (hz : (N.party p).session = some z) (h : Since c K p True msg S N₀ st₀ N s)
    (len : N.names.attempts.length = s.attempts.length) (l : t < (N.party p).attempts.length) (P : Placed p (N.party p) N.names s t m r n 1) (later : Later r r' n n')
    (a : n'.live 0 = n.live 0 ∧ n'.spent 0 = n.spent 0)
    (b : r'.message 0 = r.message 0 ∧ r'.challenge 0 = r.challenge 0 ∧ r'.topHeard = r.topHeard)
    (mine : ∀ m, r'.message 1 = some m → r.message 1 = some m ∨ True ∧ m = msg ∧ Taken (N.party p) (N'.party p) t)
    (sealed : ∀ e ∈ N'.sealed, e ∈ N.sealed ∨ ∃ purpose rest, e = (((N.party p).id t).1, purpose,
      header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ rest) ∧ Told purpose rest z.msg r' n')
    {more : Log} (new : ∀ e ∈ more, e.1 = z.msg ∧ r'.message 1 = some z.msg ∧ (c.At n.roles 1 ∨ r.message 0 = some z.msg) ∧
      ∀ σ, e.2 = some σ → entry c K n r z.msg = [(z.msg, some σ)] ∧ ¬ c.At n.roles 2 ∧ Flying (N.party p) t ∧
        (N'.party p).spent t = true) :
    Since c K p True msg S N₀ st₀ N' (s.put (N.names.attempt ((N.party p).id t)) r' n' more) := by
  have f' (o : Log) := find_put (more := o) (n' := n') P.find later.same.1.2.1
  refine h.put l P.find ⟨m, List.mem_of_getElem? P.note, P.nonce⟩ P.roles.2.2.2 P.roles.2.2.1 later a
    ⟨b.1, b.2.1, fun _ => b.2.2⟩ mine w.others w.names w.grows (w.flying hz) (fun e he => ?_) (w.shaped hz h) more fun e he => ?_
  · refine (sealed e he).imp id fun ⟨purpose, rest, x, y⟩ => ?_
    subst x
    exact ⟨((N.party p).id t).2, z.msg, r', n', rest, mem_of_find P.find len, f' [], (h.links.shaped p z hz).1, rfl, y⟩
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := new e he
    refine ⟨_, r', n', f' more, fun i hi => ?_, fun σ x => ?_⟩
    · rw [e₁]
      fin_cases i
      · exact b.1.trans (e₃.resolve_left fun y => hi (later.same.2.1 ▸ y))
      · exact e₂
    · obtain ⟨y₁, y₂, y₃, y₄⟩ := e₄ σ x
      rw [e₁, entry_same later.same.1 later.same.2, later.same.2.1]
      refine ⟨y₁, .inl ⟨y₂, .inr ⟨trivial, ?_, t, h.grows.length ▸ l, by rw [← h.names.1, ← h.grows.id], ?_, y₄⟩⟩⟩
      · obtain ⟨fa, fn⟩ := find_iff.1 P.find
        obtain ⟨r₀, e₀⟩ := h.frame.back fa
        obtain ⟨r₁, x₁, same, -⟩ := h.frame.attempts _ r₀ e₀
        obtain rfl : r₁ = r := Option.some.inj (x₁.symm.trans fa)
        have ln : r₀.nonce < st₀.nonces.length := by
          rw [← same.2.1, ← h.frame.lengths.1]; exact (List.getElem?_eq_some_iff.1 fn).1
        obtain ⟨k₁, x₂, same', -⟩ := h.frame.nonces _ _ (List.getElem?_eq_getElem ln)
        rw [← same.2.1, fn] at x₂
        obtain rfl : n = k₁ := Option.some.inj x₂
        exact ⟨(r₀, _), find_iff.2 ⟨e₀, List.getElem?_eq_getElem ln⟩, same'.1 ▸ P.roles.2.2.2⟩
      · exact (h.flying t y₃).imp id fun x => x.2.grow w.grows
end Second

end Refine.Nunatak.Code
