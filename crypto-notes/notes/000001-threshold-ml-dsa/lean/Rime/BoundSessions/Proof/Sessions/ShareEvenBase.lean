import Rime.BoundSessions.Proof.Sessions.ShareInvStep
open Common Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {α β : Type}
def isMk : Low ρ W → Bool | .mk .. => true | _ => false
abbrev LK (ρ : Row) (W : World ρ.n) := KS ρ W (Low.Ans (ρ := ρ) (W := W))
abbrev Sent (ρ : Row) := Dig × Fin ρ.K → Fin ρ.n → Option (Vec 5 Fq × Vec 5 Fq)
def _root_.Rime.BoundSessions.Share.Kept.put (K : Kept ρ W) (σ : Sent ρ) : Kept ρ W := { K with sent := σ }
def Later (K K' : Kept ρ W) : Prop := K'.signed = K.signed ∧ K.log ⊆ K'.log
theorem Later.refl (K : Kept ρ W) : Later K K := ⟨rfl, fun _ h => h⟩
theorem Later.trans {K K' K'' : Kept ρ W} (h : Later K K') (h' : Later K' K'') : Later K K'' :=
  ⟨h'.1.trans h.1, fun _ x => h'.2 (h.2 x)⟩
theorem run_bind (p : LK ρ W α) (f : α → LK ρ W β) (K : Kept ρ W) : (p >>= f) K = p K >>= fun r => f r.1 r.2 := rfl
theorem run_pure (a : α) (K : Kept ρ W) : (pure a : LK ρ W α) K = pure (a, K) := rfl
theorem run_modify (f : Kept ρ W → Kept ρ W) (K : Kept ρ W) : (modify f : LK ρ W PUnit) K = pure (⟨⟩, f K) := rfl
structure Reads (b : ℕ) (p : LK ρ W α) : Prop where
  calls : ∀ K, Law.Calls isMk (p K) b
  later : ∀ K, Leaves (fun r => Later K r.2) (p K)
structure Calm (p : LK ρ W α) : Prop extends Reads 0 p where
  frame : ∀ K σ, p (K.put σ) = (fun r => (r.1, r.2.put σ)) <$> p K
theorem leaves_weaken {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem Reads.mono {b b' : ℕ} {p : LK ρ W α} (h : Reads b p) (l : b ≤ b') : Reads b' p :=
  ⟨fun K => Law.calls_mono (h.calls K) l, h.later⟩
theorem Reads.pure (b : ℕ) (a : α) : Reads b (Pure.pure a : LK ρ W α) := ⟨fun _ => trivial, fun K => Later.refl K⟩
theorem Reads.bind {b b' : ℕ} {p : LK ρ W α} {f : α → LK ρ W β} (h : Reads b p) (h' : ∀ a, Reads b' (f a)) :
    Reads (b + b') (p >>= f) :=
  ⟨fun K => calls_add (h.calls K) fun r => (h' r.1).calls r.2, fun K => leaves_bind (h.later K) fun r l =>
    leaves_weaken ((h' r.1).later r.2) fun _ l' => l.trans l'⟩
theorem Reads.map {b : ℕ} {p : LK ρ W α} (f : α → β) (h : Reads b p) : Reads b (f <$> p) :=
  h.bind (b' := 0) (f := fun a => Pure.pure (f a)) fun _ => .pure _ _
theorem Reads.each {b n : ℕ} {f : Fin n → LK ρ W α} (h : ∀ j, Reads b (f j)) : Reads (n * b) (Common.each n f) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    exact ((h 0).bind fun _ => (ih fun j => h j.succ).bind (b' := 0) fun _ => .pure _ _).mono (by rw [Nat.succ_mul]; omega)
theorem Calm.pure (a : α) : Calm (Pure.pure a : LK ρ W α) := ⟨.pure _ _, fun _ _ => rfl⟩
theorem Calm.bind {p : LK ρ W α} {f : α → LK ρ W β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  ⟨h.toReads.bind fun a => (h' a).toReads, fun K σ => by
    rw [run_bind, run_bind, h.frame, bind_map_left, _root_.map_bind]; exact bind_congr fun r => (h' r.1).frame r.2 σ⟩
theorem Calm.ite {c : Prop} [Decidable c] {p p' : LK ρ W α} (h : Calm p) (h' : Calm p') : Calm (if c then p else p') := by
  split_ifs; exacts [h, h']
theorem Calm.each {n : ℕ} {f : Fin n → LK ρ W α} (h : ∀ j, Calm (f j)) : Calm (Common.each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .pure _
theorem Calm.up {p : L ρ W α} (h : Law.Calls isMk p 0) : Calm (Share.up p : LK ρ W α) :=
  ⟨⟨fun _ => Law.calls_map.2 h, fun K => leaves_map _ fun _ => Later.refl K⟩, fun K σ => by simp only [Share.up, Functor.map_map]⟩
theorem Calm.modify {f : Kept ρ W → Kept ρ W} (h : ∀ K, Later K (f K)) (h' : ∀ K σ, f (K.put σ) = (f K).put σ) :
    Calm (_root_.modify f : LK ρ W PUnit) := ⟨⟨fun _ => trivial, h⟩, fun K σ => by rw [run_modify, h']; rfl⟩
theorem later_note (K : Kept ρ W) (z d) : Later K (K.note z d) := ⟨rfl, fun _ h => List.mem_cons_of_mem _ h⟩
theorem reads_calls (cells) (x : Pt ρ W) : Law.Calls isMk (reads call true cells x : L ρ W _) 0 := by
  cases x with
  | commit gid i sd =>
    simp only [reads]
    cases cells _ with
    | some v => trivial
    | none => exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
  | _ => exact calls_call _ le_rfl
variable {μ : Masking ρ W}
theorem Calm.look (x : Pt ρ W) : Calm (Share.look (masked μ) x) :=
  ⟨⟨fun K => Law.calls_map.2 (reads_calls K.cells x), fun K => leaves_map _ fun _ => by
    dsimp only; split_ifs; exacts [Later.refl K, later_note K _ _]⟩, fun K σ => by
    simp only [Share.look, Functor.map_map]
    congr 1; funext v
    have : (K.put σ).written x = K.written x := by cases x <;> rfl
    rw [this]; split_ifs <;> rfl⟩
theorem Calm.onF (p : P α) : Calm (Share.onF (masked μ) p) := by
  induction p with
  | ret a => exact .pure a
  | draw q k ih => exact ⟨⟨fun K b _ => (ih b).calls K, fun K b => (ih b).later K⟩, fun K σ =>
      congrArg (Prog.draw q) (funext fun b => (ih b).frame K σ)⟩
  | ask y k ih => exact ⟨⟨fun K => ⟨le_rfl, fun o => (ih o).calls _⟩, fun K o =>
      leaves_weaken ((ih o).later _) fun _ l => (later_note K _ _).trans l⟩, fun K σ =>
      congrArg (Prog.ask (Low.f y)) (funext fun o => (ih o).frame (K.note (.f y) (head o)) σ)⟩
theorem Calm.offer : Calm (Share.offer (masked μ)) := (Calm.up (calls_sample _)).bind fun _ => .look _
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (room : Room) (n : ℕ)
theorem blank_calls (n : ℕ) : Law.Calls isMk (blank call n : L ρ W _) 0 :=
  calls_add (n := 0) (m := 0) (calls_sample _) fun o => by
    cases o with
    | none => trivial
    | some _ => exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => trivial
theorem calm_step (x : Masked.Req ρ W) (hx : ∀ u sd, x ≠ .sign u sd) (s : Link ρ W) : Calm (step (masked μ) g i E k room n x s) := by
  cases x with
  | offer => exact .ite (Calm.offer.bind fun _ => .pure _) (.pure _)
  | commit u salt =>
    refine .ite ((Calm.up (blank_calls n)).bind fun o => ?_) (.pure _)
    cases o with
    | none => exact .pure _
    | some a => exact (Calm.modify (fun K => later_note K _ _) fun _ _ => rfl).bind fun _ => Calm.offer.bind fun _ => .pure _
  | reveal u S cms sealed hds ctx M =>
    simp only [step]
    split
    · refine .ite (.ite ((Calm.onF _).bind fun _ => (Calm.look _).bind fun _ => .ite ((Calm.up ?_).bind fun _ =>
        (Calm.modify ?_ ?_).bind fun _ => .pure _) (.pure _)) (.pure _)) (.pure _)
      rotate_left
      · exact fun K => ⟨rfl, fun _ h => h⟩
      · exact fun _ _ => rfl
      exact calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => trivial
    · exact .pure _
  | sign u sd => exact (hx u sd rfl).elim
theorem step_same {μ' : Masking ρ W} (x : Masked.Req ρ W) (hx : ∀ u sd, x ≠ .sign u sd) (s : Link ρ W) :
    step (masked μ) g i E k room n x s = step (masked μ') g i E k room n x s := by
  cases x with
  | sign u sd => exact (hx u sd rfl).elim
  | _ => rfl
def opening (c : Session ρ W) (sd : Fin ρ.n → Seed) : LK ρ W (Fin ρ.n → Dig × Wraps ρ) :=
  each ρ.n fun j => if j ∈ c.S.1 then look (masked inner) (.commit g.gid j (sd j)) else pure (c.commits j, 0)
theorem calm_opening (c : Session ρ W) (sd) : Calm (opening g c sd) := .each fun _ => .ite (.look _) (.pure _)
abbrev Signed (ρ : Row) (W : World ρ.n) := Option (Fin ρ.K → Option (Vec 5 Fq)) × Link ρ W × List (Note (Gs ρ W))
def shares (μ : Masking ρ W) (c : Session ρ W) (a : Tok ρ) (p : Fin ρ.K → Option Pick) (X : Dig) (coins : Fin ρ.K → Fin 64 → B 8) :
    LK ρ W (Fin ρ.K → Option (Vec 5 Fq)) :=
  each ρ.K fun j => (p j).elim (pure none) fun x => share (masked μ) i E k c a X (coins j) j x.c
def rest (μ : Masking ρ W) (s : Link ρ W) (a : Tok ρ) (c : Session ρ W) (o : Fin ρ.n → Wraps ρ) : LK ρ W (Signed ρ W) := do
  let p ← onF (masked inner) (Masked.picks g call c (∑ j, o j))
  if ∃ j, (p j).isSome then do
    let X ← look (masked inner) (.challenges c.ssid (cts p)); let coins ← up (sample (unif (Fin ρ.K → Fin 64 → B 8)))
    let z ← shares i E k μ c a p X coins
    pure (some z, { s with other := none }, [.answer c.ssid (given p z)])
  else pure (none, { s with other := none }, [])
def _root_.Rime.BoundSessions.Share.Kept.sign (K : Kept ρ W) (e : Fin ρ.n × Tok ρ × Session ρ W × (Fin ρ.n → Wraps ρ)) : Kept ρ W := { K with signed := e :: K.signed }
theorem step_sign (u sd) (s : Link ρ W) : (∃ r, ∀ μ : Masking ρ W, step (masked μ) g i E k room n (.sign u sd) s = pure r) ∨
    ∃ a c, ∀ μ : Masking ρ W, step (masked μ) g i E k room n (.sign u sd) s = opening g c sd >>= fun o =>
      if ∀ j, (o j).1 = c.commits j then fun K => rest g i E k μ s a c (fun j => (o j).2) (K.sign (i, a, c, fun j => (o j).2))
      else pure (none, { s with other := none }, []) := by
  rcases h : s.other with _ | ⟨a, _ | c⟩
  · exact .inl ⟨(none, s, []), fun μ => by simp only [step, h]⟩
  · exact .inl ⟨(none, s, []), fun μ => by simp only [step, h]⟩
  · by_cases e : a.1 = u
    · exact .inr ⟨a.2, c, fun μ => by simp only [step, h, if_pos e]; rfl⟩
    · exact .inl ⟨(none, s, []), fun μ => by simp only [step, h, if_neg e]⟩

theorem fixed_path {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {p : Prog Z V α} {T : Tab V} {r : α × Tab V}
    (hr : r ∈ (lazyT ν p T).support) {g : (z : Z) → V z} (hg : Agrees r.2 g) : r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw q k ih =>
    rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, h⟩ := hr; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b h⟩
  | ask z k ih =>
    obtain ⟨v, T₁, h₁, -, hv⟩ := path_ask hr
    rw [fixed, hg z v (grows _ _ r hv z v h₁)]; exact ih v hv
def InvT (s : State ρ W) (T : Tab (Low.Ans (ρ := ρ) (W := W))) : Prop := ∀ g, Agrees T g → Inv g s
theorem invT_answer {ν} (hμ : μ.Keeps) (C' : PieceSet (Gs ρ W)) (x) {s : State ρ W} {T} (h : InvT s T) :
    ∀ r ∈ (lazyT ν (answer C' (masked μ) x s) T).support, InvT r.1.2 r.2 := fun r hr g hg =>
  inv_answer hμ C' x (h g ((grows _ _ r hr).agrees hg)) r.1 (fixed_path hr hg)
theorem invT_begin {ν} {T} : ∀ r ∈ (lazyT ν (begin : L ρ W _) T).support, InvT r.1.2 r.2 := fun r hr _ hg =>
  inv_begin r.1 (fixed_path hr hg)
end Rime.BoundSessions.Share.Mk
