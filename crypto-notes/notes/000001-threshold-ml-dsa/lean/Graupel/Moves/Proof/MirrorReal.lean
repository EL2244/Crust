import Graupel.Moves.Proof.MirrorFrame
/-! # Across resharing: the real parties' signing steps at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
export Graupel.Falls.Mirror (hashes_bind hashed_first hashed_later hashed_map hashed_hash hashed_each hashed_forEach hashed_mapM eval_forEach
  eval_mapM)
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β γ : Type} {n : ℕ}

/-! ## The calls that code makes -/
section
variable {g : (x : Graupel.Call E) → x.Ans} {y : Graupel.Call E}
theorem called_first {p : Graupel.Code E α} (f : α → Graupel.Code E β) (h : y ∈ asked g p) : y ∈ asked g (p >>= f) := by
  rw [asked_bind]; exact List.mem_append_right _ h
theorem called_later (p : Graupel.Code E α) {f : α → Graupel.Code E β} (h : y ∈ asked g (f (eval g p))) : y ∈ asked g (p >>= f) := by
  rw [asked_bind]; exact List.mem_append_left _ h
theorem called_map {p : Graupel.Code E α} (f : α → β) (h : y ∈ asked g p) : y ∈ asked g (f <$> p) := called_first _ h
theorem called_each {f : Fin n → Graupel.Code E α} : y ∈ asked g (each n f) ↔ ∃ i, y ∈ asked g (f i) := by
  induction n with
  | zero => simp [each]
  | succ n ih => rw [each, asked_bind, asked_bind, asked_pure, List.nil_append, List.mem_append, ih, Fin.exists_fin_succ, or_comm]
theorem called_forEach {l : Fin n → Option β} {f : Fin n → β → Graupel.Code E γ} :
    y ∈ asked g (forEach l f) ↔ ∃ i, ∃ v ∈ l i, y ∈ asked g (f i v) := by
  rw [forEach, called_each]
  refine exists_congr fun i => ?_
  cases l i <;> simp
theorem called_pad {p : Secrets} {S k x} : y ∈ asked g (pad p S k x) ↔ ∃ j ∈ S.erase p.id, y = .prf j (.pad (min p.id j) (max p.id j) k x) := by
  unfold pad; rw [asked_map, called_each]
  refine exists_congr fun j => ?_
  split_ifs with c <;> simp [c, -mem_erase]
/-- Each read of the PRF meets Q. -/
def Only' (g : (x : Graupel.Call E) → x.Ans) (Q : Party → PrfInput → Prop) (p : Graupel.Code E α) : Prop := ∀ j y, .prf j y ∈ asked g p → Q j y
variable {Q : Party → PrfInput → Prop}
theorem only_pure (a : α) : Only' g Q (pure a) := nofun
theorem only_bind {p : Graupel.Code E α} {f : α → Graupel.Code E β} (h : Only' g Q p) (h' : Only' g Q (f (eval g p))) : Only' g Q (p >>= f) :=
  fun j y u => by rw [asked_bind] at u; exact (List.mem_append.1 u).elim (h' j y) (h j y)
theorem only_map {p : Graupel.Code E α} (f : α → β) (h : Only' g Q p) : Only' g Q (f <$> p) := only_bind h (only_pure _)
theorem only_oracle (z) : Only' g Q (oracle z) := fun _ _ u => nomatch List.mem_singleton.1 u
theorem only_hash (z) : Only' g Q (hash z) := fun _ _ u => nomatch List.mem_singleton.1 u
theorem only_each {f : Fin n → Graupel.Code E α} (h : ∀ i, Only' g Q (f i)) : Only' g Q (each n f) :=
  fun j y u => let ⟨i, v⟩ := called_each.1 u; h i j y v
theorem only_forEach {l : Fin n → Option β} {f : Fin n → β → Graupel.Code E γ} (h : ∀ i, ∀ v ∈ l i, Only' g Q (f i v)) : Only' g Q (forEach l f) :=
  fun j y u => let ⟨i, v, a, c⟩ := called_forEach.1 u; h i v a j y c
theorem only_mapM {f : β → Graupel.Code E γ} (h : ∀ b, Only' g Q (f b)) (l : List β) : Only' g Q (l.mapM f) := by
  induction l with
  | nil => exact only_pure _
  | cons b l ih => rw [List.mapM_cons]; exact only_bind (h b) (only_bind ih (only_pure _))
variable {p : Secrets} {S : Finset Party}
theorem only_coins {s u x} (h : Q p.id (.coins p.id s u x)) : Only' g Q (coins p s u x) := fun _ _ e => by
  cases List.mem_singleton.1 e; exact h
theorem only_pad {k x} (h : ∀ j ∈ S.erase p.id, Q j (.pad (min p.id j) (max p.id j) k x)) : Only' g Q (pad p S k x) := fun _ _ e => by
  obtain ⟨j, a, c⟩ := called_pad.1 e; cases c; exact h _ a
theorem only_openAll {commit : Party → Opener → Graupel.Code E (Digest × β)} (h : ∀ j o, Only' g Q (commit j o)) (l o) :
    Only' g Q (openAll S commit l o) := only_map _ (only_each fun _ => by split_ifs; exacts [only_map _ (h _ _), only_pure _])
theorem only_digest (pk msg) : Only' g Q (digest shake pk msg) := only_bind (only_oracle _) (only_bind (only_oracle _) (only_pure _))
theorem only_pick (A μ x) : Only' g Q (pickChallenge A μ x) := by
  delta pickChallenge
  with_reducible refine only_bind (only_each fun _ => ?_) ?_
  · exact only_oracle _
  with_reducible refine only_bind (only_each fun _ => only_map _ ?_) (only_pure _)
  exact only_oracle _
theorem only_commitW {s rid a b} (c : ∀ u x, Q p.id (.coins p.id s u x))
    (h : ∀ j ∈ S.erase p.id, Q j (.pad (min p.id j) (max p.id j) .w ⟨rid, a, 0⟩)) : Only' g Q (commitW p S s rid a b) :=
  only_bind (only_coins (c ..)) (only_bind (only_coins (c ..)) (only_bind (only_pad h) (only_bind (only_coins (c ..))
    (only_bind (only_oracle _) (only_pure _)))))
theorem called_commitW {s rid a b j} (u : j ∈ S.erase p.id) :
    .prf j (.pad (min p.id j) (max p.id j) .w ⟨rid, a, 0⟩) ∈ asked g (commitW p S s rid a b) :=
  called_later _ (called_later _ (called_first _ (called_pad.2 ⟨j, u, rfl⟩)))
theorem only_gated {d r} (h : ∀ j ∈ S.erase p.id, ∀ t ∈ [p.id, j], Q j (.gate (min p.id j) (max p.id j) d t)) : Only' g Q (gated p S d r) := by
  have one (t : Party → Party) (u : ∀ j, t j ∈ [p.id, j]) : Only' g Q (forEach (fun j => if j ∈ S.erase p.id then some () else none) fun j _ =>
      call (Graupel.Call.prf j (.gate (min p.id j) (max p.id j) d (t j)))) := only_forEach fun j _ a _ _ e => by
    cases List.mem_singleton.1 e
    exact h _ (by_contra fun c => by simp [c, -mem_erase] at a) _ (u _)
  exact only_bind (one _ (by simp)) (only_bind (one id (by simp)) (only_map _ (only_forEach fun _ _ _ => only_map _ (only_oracle _))))
theorem called_gated {d r j t} (u : j ∈ S.erase p.id) (v : t ∈ [p.id, j]) :
    .prf j (.gate (min p.id j) (max p.id j) d t) ∈ asked g (gated p S d r) := by
  rcases List.mem_pair.1 v with rfl | rfl
  exacts [called_first _ (called_forEach.2 ⟨j, (), if_pos u, List.mem_singleton_self _⟩),
    called_later _ (called_first _ (called_forEach.2 ⟨t, (), if_pos u, List.mem_singleton_self _⟩))]
theorem begun_nil {q : Graupel.Code E α} (h : Only' g (fun _ y => ∀ j z x, y ≠ .coins j z .coinOpener x) q) : begun g q = [] := by
  refine List.filterMap_eq_nil_iff.2 fun y u => ?_
  split
  exacts [(h _ _ u _ _ _ rfl).elim, rfl]
end

namespace World
variable (G : World E L kem) {v : Vault L kem} (w : Who L)
theorem eval_hash (i y) : eval (G.code v i) (hash y) = G.P.F.hash y := rfl
theorem eval_mu (i pk msg) : eval (G.code v i) (digest shake pk msg) = G.D.mu pk msg := rfl
theorem eval_pad (S k x) : eval (G.code v w.i) (pad (G.sec w) S k x) = (G.D.keyed v w.i).pad k x S w.i.2 := by
  simp only [pad, eval_map, eval_each, eval_ite]; rfl
theorem share_eq (S) : phaseShare (G.sec w) S = phaseShare (Sums.holding G.P.T w.i.2 w.f) S := rfl
theorem lock_eq (S) : lockValues (G.sec w) S = lockValues (Sums.holding G.P.T w.i.2 w.f) S := rfl
theorem eval_openAll (i) (S : Finset Party) (st : Party → Wide.Stem) (f : Digest × Rounded → β)
    {commit : Party → Opener → Graupel.Code E (Digest × β)}
    (h : ∀ k o, eval (G.code v i) (commit k o) = ((G.D.seal (st k) o).1, f (G.D.seal (st k) o).2)) {l : ByParty Digest}
    (full : ∀ k ∈ S, (l k).isSome) (r : ByParty Opener) : eval (G.code v i) (openAll S commit l r) =
      let t (k : Party) := G.D.passes (st k) ((l k).getD 0) ((r k).getD 0)
      if ∀ k ∈ S, (t k).isSome then some fun k => if k ∈ S then some (f ((t k).getD 0)) else none else none := by
  have e (k) (m : k ∈ S) : (G.D.passes (st k) ((l k).getD 0) ((r k).getD 0)).isSome ↔ some (G.D.seal (st k) ((r k).getD 0)).1 = l k := by
    obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (full k m)
    simp [Data.passes, e]
  simp only [openAll, eval_map, eval_each, eval_ite, eval_pure, h]
  rw [if_congr (forall₂_congr e) rfl rfl, if_congr (forall₂_congr fun k m => by rw [if_pos m]) rfl rfl]
  simp only [Option.map_some]
  split_ifs with a
  · refine congrArg some (funext fun k => ?_)
    split_ifs with m
    · have := (e k m).2 (a k m)
      unfold Data.passes at this ⊢
      split_ifs at this ⊢ <;> simp_all
    · rfl
  · rfl
theorem eval_gated (S d) (I : Finset Attempt) (r : Attempt → Opener) :
    eval (G.code v w.i) (gated (G.sec w) S d fun a => if a ∈ I then some (r a) else none) = G.D.gated (G.D.keyed v w.i) d w.i.2 S I r := by
  have e (t : Party → Party) : eval (G.code v w.i) (forEach (fun k => if k ∈ S.erase (G.sec w).id then some () else none) fun k _ =>
      call (Graupel.Call.prf k (.gate (min (G.sec w).id k) (max (G.sec w).id k) d (t k)))) =
      fun k => if k ∈ S.erase w.i.2 then some (G.D.keyed v w.i k (.gate (min w.i.2 k) (max w.i.2 k) d (t k))) else none := by
    rw [eval_forEach]; funext k; show Option.map _ (if k ∈ S.erase w.i.2 then _ else _) = _; split_ifs <;> rfl
  simp only [gated, eval_bind, eval_map]
  rw [e, e, eval_forEach]
  refine Prod.ext (funext fun a => ?_) rfl
  show Option.map _ _ = ite _ _ _
  split_ifs <;> rfl
theorem eval_pick (i μ x) : eval (G.code v i) (pickChallenge G.P.T.A μ x) = G.D.steer G.P μ x := by
  simp only [pickChallenge, Data.steer, Up.steer, Sign.balls, eval_bind, eval_map, eval_each, eval_pure]; rfl
theorem eval_streams (i coin nb) : eval (G.code v i) (each (nb.val + 1) fun b => oracle (.blockId coin (b.castLE nb.2)) >>= fun id =>
    oracle (.streams id)) = G.D.streams coin nb := by
  simp only [Data.streams, Up.streams, eval_each]; rfl
/-- What a party keeps for a live attempt. -/
def held (y : Live E L) : Kept E × Pick := (G.kept w y.s (y.B.rid G.P) y.B.t.signers y.a y.b, y.pick)
theorem hashed_value (y : Live E L) (S d) : .ciphertext (E.valueAt w.i.2 G.P.T y.b y.a.position y.pick.2) ∈
    hashes (G.code v w.i) (shareValue (G.sec w) S d y.a (G.held w y)) := hashed_first _ (hashed_hash _)
theorem hashed_response (y : Live E L) (e : y.j = w.i.2) (S rid d l') :
    let l := hashes (G.code v w.i) (shareResponse (G.sec w) S rid d y.a (G.held w y, l'))
    let ct := E.valueAt y.j G.P.T y.b y.a.position y.pick.2
    .ciphertext ct ∈ l ∧ (∀ k, .half (y.products G.P l' k).2 ∈ l) ∧
      .lock (G.P.F.hash (.ciphertext ct)) (fun k => G.P.F.hash (.half (y.products G.P l' k).2)) ∈ l ∧
      .ciphertext (G.P.T.ctResponse y.pick.2) ∈ l := by
  simp only [Live.products, e]
  refine ⟨hashed_first _ (hashed_hash _), fun k => hashed_later _ (hashed_first _ (hashed_each k (hashed_hash _))),
    hashed_later _ (hashed_later _ (hashed_first _ ?_)), hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_hash _))))⟩
  rw [eval_each]; exact hashed_hash _
variable {w} (own : w.i ∉ v.fallen ∧ v.Inner ((v.origin w.i).map (·.1)))
include own
theorem eval_coins (s u x) : eval (G.code v w.i) (coins (G.sec w) s u x) = G.D.rd ⟨w.i.1, w.i.2, s, u, x⟩ := by
  have h : v.Hidden (.coin w.i ((v.origin w.i).map (·.1))) := ⟨own.1, own.1⟩
  show G.D.read v w.i (.held w.i.2) _ _ = _
  simp only [Data.read, Vault.label, if_true, Option.filter_some, decide_eq_true h, Option.elim_some, Data.secret, tabled, means, secret,
    if_pos own.2]
  rfl
theorem eval_commitW (s : Seed) (B : Fixed E L) (e : B.t.c = w.i.1) (a b) :
    eval (G.code v w.i) (commitW (G.sec w) B.t.signers s (B.rid G.P) a b) =
      (G.kept w s (B.rid G.P) B.t.signers a b, G.D.fixes G.P (G.D.keyed v w.i) w.f ⟨w.i.2, s, B, a, b⟩) := by
  obtain ⟨⟨_, j⟩, name, f⟩ := w
  cases e
  have c := G.eval_coins own; have d := G.eval_pad (v := v) ⟨(B.t.c, j), name, f⟩
  dsimp only at c d
  simp only [commitW, eval_bind, eval_pure, d]
  rw [c, c, c]
  simp only [share_eq, Data.fixes, Data.nonce, At.nonce, kept, eval_bind, eval_pure]
  rfl
variable (y : Live E L) (same : y.W.toFixed = y.B) (here : (y.B.t.c, y.j) = w.i)
include same here
theorem eval_shareValue : eval (G.code v w.i) (shareValue (G.sec w) y.B.t.signers (y.W.told G.P y.o) y.a (G.held w y)) =
    G.D.told G.P (G.D.keyed v w.i) w.f y := by
  have e : y.W.t = y.B.t := congrArg (·.t) same
  obtain ⟨_, name, f⟩ := w
  cases here
  have c := G.eval_coins own; have d := G.eval_pad (v := v) ⟨(y.B.t.c, y.j), name, f⟩
  dsimp only at c d
  simp only [shareValue, eval_bind, eval_map, d]
  rw [c]
  simp only [Data.told, e, share_eq, Live.value, eval_map]
  rfl
theorem eval_shareResponse (v' l') : eval (G.code v w.i) (shareResponse (G.sec w) y.B.t.signers (y.B.rid G.P) (y.W.last G.P y.o v') y.a
    (G.held w y, l')) = G.D.closed G.P (G.D.keyed v w.i) w.f y v' l' := by
  have e : y.W.t = y.B.t := congrArg (·.t) same
  obtain ⟨_, name, f⟩ := w
  cases here
  have c := G.eval_coins own; have d := G.eval_pad (v := v) ⟨(y.B.t.c, y.j), name, f⟩
  dsimp only at c d
  simp only [shareResponse, held, eval_bind, eval_pure, eval_each, d]
  rw [c, c, c]
  simp only [eval_bind, eval_pure, Data.closed, e, Live.lock, Live.response, Up.multipliers, eval_each, share_eq, lock_eq, At.nonce]
  refine Prod.ext (funext fun π => ?_) (funext fun i => ?_)
  · simp only [Wide.cut]
    split_ifs with h
    · simp only [Pi.add_apply, if_pos h]; rfl
    · rfl
  · rfl
end World
end Graupel.Reshare.Moves.Mirror
