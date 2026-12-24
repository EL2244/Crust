import Refine.Pingo.Proof.Steps.Base
/-! # The frame of a step of a block, and loops over attempts -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
open ControlFlow
variable {Γ : Family} {σ τ ζ γ : Type}

/-- A loop over the places of a list, whose turns may refuse or not end. -/
theorem Runs.list_loop (l : List ζ) (g : τ → ζ × ℕ → P τ) (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (R : ℕ → σ → τ → Prop)
    (post : γ → Except Abort (τ × Bytes) → Prop) (n : Usize) (hn : n.val = l.length) (s : σ) (t : τ) (m : Bytes) (h0 : R 0 s t)
    (hs : ∀ (i : Usize) it it' s t (hi : i.val < l.length), nextOf it = .ok (some i, it') → R i.val s t →
      Runs (body (it, s)) (g t (l[i.val], i.val) m).run fun r y => match y with
        | .ok v => v.2 = m ∧ ∃ s', r = cont (it', s') ∧ R (i.val + 1) s' v.1
        | .error e => ∃ z, r = .done z ∧ post z (.error e))
    (hd : ∀ it it' s t, nextOf it = .ok (none, it') → R l.length s t → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y (.ok (t, m)) ⦄) :
    Runs (loop body (⟨0#usize, n⟩, s)) (l.zipIdx.foldlM g t m).run post := by
  have key : ∀ (l' : List ζ) (it : Span) s t, it.end = n → l.drop it.start.val = l' → it.start.val ≤ l.length → R it.start.val s t →
      Runs (loop body (it, s)) ((l'.zipIdx it.start.val).foldlM g t m).run post := by
    intro l'
    induction l' with
    | nil =>
      intro it s t h1 h2 h3 h4
      have h5 : it.start.val = l.length := by have := congrArg List.length h2; simp at this; omega
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [loop_turn]
      refine Runs.step (spec_mono (hd it it' s t e (h5 ▸ h4)) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Runs.ok h
    | cons z l' ih =>
      intro it s t h1 h2 h3 h4
      have h5 : it.start.val < l.length := by have := congrArg List.length h2; simp at this; omega
      rw [List.drop_eq_getElem_cons h5] at h2
      obtain ⟨rfl, h6⟩ := List.cons.inj h2
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [loop_turn, List.zipIdx_cons, List.foldlM_cons, run_bind]
      refine Runs.bind (hs _ it it' s t h5 e h4) ?_
      rintro r (a | ⟨t', m'⟩) - h
      · obtain ⟨z, rfl, h⟩ := h
        exact Runs.ok h
      · obtain ⟨rfl, s', rfl, h⟩ := h
        rw [← e1] at h h6 ⊢
        exact ih it' s' t' (e2.trans h1) h6 (by omega) h
  exact key l ⟨0#usize, n⟩ s t rfl rfl (Nat.zero_le _) h0

/-- The same for turns that cannot refuse. -/
theorem Runs.zip_loop (l : List ζ) (g : τ → ζ × ℕ → Option τ) (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (R : ℕ → σ → τ → Prop)
    (post : γ → τ → Prop) (n : Usize) (hn : n.val = l.length) (s : σ) (t : τ) (h0 : R 0 s t)
    (hs : ∀ (i : Usize) it it' s t (hi : i.val < l.length), nextOf it = .ok (some i, it') → R i.val s t →
      Runs (body (it, s)) (g t (l[i.val], i.val)) fun r t' => ∃ s', r = cont (it', s') ∧ R (i.val + 1) s' t')
    (hd : ∀ it it' s t, nextOf it = .ok (none, it') → R l.length s t → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y t ⦄) :
    Runs (loop body (⟨0#usize, n⟩, s)) (l.zipIdx.foldlM g t) post := by
  have e : ∀ (l' : List ζ) k t, l.drop k = l' → (l'.zipIdx k).foldlM g t =
      (List.range' k l'.length).foldlM (fun t i => if h : i < l.length then g t (l[i], i) else none) t := by
    intro l'
    induction l' with
    | nil => intro k t _; rfl
    | cons z l' ih =>
      intro k t h
      have h5 : k < l.length := by have := congrArg List.length h; simp at this; omega
      rw [List.drop_eq_getElem_cons h5] at h
      obtain ⟨rfl, h6⟩ := List.cons.inj h
      rw [List.zipIdx_cons, List.length_cons, List.range'_succ, List.foldlM_cons, List.foldlM_cons, dif_pos h5]
      exact bind_congr fun t' => ih _ t' h6
  rw [e l 0 t rfl]
  have := Glaze.Runs.index_loop body (fun t i => if h : i < l.length then g t (l[i], i) else none) R post 0#usize n s t (by simp) h0
    (fun i it it' s t _ hi e h => by rw [dif_pos (by omega)]; exact hs i it it' s t (by omega) e h) (fun it it' s t e h => hd it it' s t e (hn ▸ h))
  simpa [hn] using this

variable [Ext] [Loose] {key : key.Key} {K : Signer Γ} {O : Outside} {live}

/-- What a step of block b leaves: its reply with a new state of the block, or its refusal with the block used up. -/
def Left' (K : Signer Γ) (O : Outside) (p : session.Pool) (pool : session.Rooted) (ready : session.Ready) (x : Pool) (tr : Bytes) (b : ℕ)
    (r : core.result.Result (alloc.vec.Vec U8) Abort × session.Pool) : Except Abort ((Bytes × Block) × Bytes) → Prop
  | .ok v => ∃ out u w, r = (.Ok out, { p with stage := .Ready { pool with blocks := w } ready }) ∧ bytes out.val = v.1.1 ∧
      w.val = pool.blocks.val.set b u ∧ BlockIs K O x.pid tr b u v.1.2
  | .error e => r = (.Err e, { p with stage := .Ready pool ready })

theorem block_frame (c : Ctx key K O live) {p : session.Pool} {pool ready x tr m} (hk : p.key.val = key) (hl : IsLayout K p.layout)
    (hs : StageIs K O live (.Ready pool ready) (.ready x tr m)) (req : Slice U8) (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × session.Block) Abort × session.Rooted × wire.Reader → Result (core.result.Result (alloc.vec.Vec U8) Abort × session.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q ready }))
    (used : ∀ b s, (f x tr m b .used s).run = some (.error .Refused))
    (go : ∀ (b : Usize) u q r s, b.val < K.blocks → Left r s → BlockIs K O x.pid tr b.val u x.blocks[b.val]! → bytes q.pid.val = x.pid →
      q.blocks.length = K.blocks → Runs (k (.Ok (b, u), q, r)) (f x tr m b.val x.blocks[b.val]! s).run (Left' K O p q ready x tr b.val)) :
    Runs (wire.Reader.new req >>= fun r => session.take pool r >>= k) (blocking f (bytes req.val) (.ready x tr m))
      (Gave (Stands K O live key)) := by
  obtain ⟨hr, ht, hm⟩ := hs
  have nb : x.blocks.length = K.blocks := hr.2.2.2.2.2.1
  refine Runs.step (spec_mono (reader_new_spec req) fun r ⟨_, h0⟩ => Runs.step (spec_mono (take_block c hr h0) ?_))
  rintro ⟨y, q, r'⟩ ⟨-, h⟩
  simp only [blocking, nb]
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  obtain ⟨b, u, rfl, hb, l, hu, hq, e1, -, e3, ha⟩ := h
  rw [← hb] at h2 ⊢
  have lst : ∀ w y, Listing K { q with blocks := w } { x with blocks := y } ready.roots m := fun w y =>
    ⟨hm.1, hm.2.1, fun a => ⟨by have := (hm.2.2 a).1; unfold KappaIs at this ⊢; dsimp only; rw [e3]; exact this, (hm.2.2 a).2⟩⟩
  have run := go b u q r' _ (by omega) l hu (e1 ▸ hr.1) hq.2.2.2.2.1
  by_cases hx : x.blocks[b.val]! = .used
  · rw [hx, used] at run ⊢
    exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  rcases hy : (f x tr m b.val x.blocks[b.val]! ((bytes req.val).drop 2)).run with _ | (e | v) <;> rw [hy] at run
  · exact run
  · exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  · refine spec_mono run ?_
    rintro _ ⟨out, u', w, rfl, e, hw, hu'⟩
    exact ⟨e, hk, hl, hq.put (by omega) u' _ hu' (.inr (ha hx)) w hw, ht, lst w _⟩

set_option linter.unusedSectionVars false in
/-- A stage that is not ready refuses and stays. -/
theorem unready {p : session.Pool} {s} (h : Stands K O live key p s) (hp : ∀ a b, p.stage ≠ .Ready a b) (f req) :
    Runs (ok (.Err .Refused, p)) (blocking f req s) (Gave (Stands K O live key)) := by
  have := h.2.2
  cases s <;> first | exact Runs.ok ⟨rfl, h⟩ | skip
  cases e : p.stage <;> rw [e] at this <;> first | exact this.elim | exact (hp _ _ e).elim

end Refine.Pingo
