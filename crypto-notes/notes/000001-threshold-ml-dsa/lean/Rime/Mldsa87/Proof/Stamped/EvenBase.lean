import Rime.Mldsa87.Proof.Stamped.Inv
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {α β : Type}
attribute [local irreducible] accept narrow low bare outer shareOf
def isMk : Low ρ W → Bool | .mk .. => true | _ => false
abbrev LK (ρ : Row) (W : World ρ.n) := KS ρ W (Low.Ans (ρ := ρ) (W := W))
abbrev Sent (ρ : Row) := Dig × Fin ρ.K → Fin ρ.n → Option (Vec 7 Fq × Vec 7 Fq)
def _root_.Rime.Mldsa87.Share.Kept.put (K : Kept ρ W) (σ : Sent ρ) : Kept ρ W := { K with sent := σ }
def Clean (b : Book ρ W) : Prop := ∀ x, (b.stamps x).isSome → x matches .stamp ..
structure Later (K K' : Kept ρ W) : Prop where
  (signed : K'.signed = K.signed) (log : K.log ⊆ K'.log) (met : K'.met = false → K.met = false) (clean : Clean K.book → Clean K'.book)
theorem Later.refl (K : Kept ρ W) : Later K K := ⟨rfl, fun _ h => h, id, id⟩
theorem Later.trans {K K' K'' : Kept ρ W} (h : Later K K') (h' : Later K' K'') : Later K K'' :=
  ⟨h'.1.trans h.1, fun _ x => h'.2 (h.2 x), fun x => h.3 (h'.3 x), fun x => h'.4 (h.4 x)⟩
theorem Later.good {K K' : Kept ρ W} (h : Later K K') (g : K'.Good) : K.Good := g.of h.2 h.3
abbrev masked (μ : Masking ρ W) : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := phase μ false false
theorem run_bind (p : LK ρ W α) (f : α → LK ρ W β) (K : Kept ρ W) : (p >>= f) K = p K >>= fun r => f r.1 r.2 := rfl
theorem run_pure (a : α) (K : Kept ρ W) : (pure a : LK ρ W α) K = pure (a, K) := rfl
theorem assoc {γ : Type} (p : LK ρ W α) (f : α → LK ρ W β) (h : β → LK ρ W γ) : p >>= f >>= h = p >>= fun a => f a >>= h :=
  funext fun K => by simp only [run_bind, LawfulMonad.bind_assoc]
theorem modify_bind (f : Kept ρ W → Kept ρ W) (k : PUnit → LK ρ W α) : modify f >>= k = fun K => k ⟨⟩ (f K) := rfl
theorem ret_bind (a : α) (k : α → LK ρ W β) : pure a >>= k = k a := rfl
theorem run_modify (f : Kept ρ W → Kept ρ W) (K : Kept ρ W) : (modify f : LK ρ W PUnit) K = pure (⟨⟩, f K) := rfl
structure Reads (b : ℕ) (p : LK ρ W α) : Prop where
  calls : ∀ K, Law.Calls isMk (p K) b
  later : ∀ K, Leaves (fun r => Later K r.2) (p K)
structure Calm (p : LK ρ W α) : Prop extends Reads 0 p where
  frame : ∀ K σ, p (K.put σ) = (fun r => (r.1, r.2.put σ)) <$> p K
theorem leaves_weaken {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := Lv.imp h i
theorem Reads.mono {b b' : ℕ} {p : LK ρ W α} (h : Reads b p) (l : b ≤ b') : Reads b' p :=
  ⟨fun K => Law.calls_mono (h.calls K) l, h.later⟩
theorem Reads.pure (b : ℕ) (a : α) : Reads b (Pure.pure a : LK ρ W α) := ⟨fun _ => trivial, fun K => Later.refl K⟩
theorem Reads.bind {b b' : ℕ} {p : LK ρ W α} {f : α → LK ρ W β} (h : Reads b p) (h' : ∀ a, Reads b' (f a)) :
    Reads (b + b') (p >>= f) :=
  ⟨fun K => calls_add (h.calls K) fun r => (h' r.1).calls r.2, fun K => leaves_bind (h.later K) fun r l =>
    leaves_weaken ((h' r.1).later r.2) fun _ l' => l.trans l'⟩
theorem Reads.map {b : ℕ} {p : LK ρ W α} (f : α → β) (h : Reads b p) : Reads b (f <$> p) :=
  h.bind (b' := 0) (f := fun a => Pure.pure (f a)) fun _ => .pure _ _
theorem Reads.ite {b : ℕ} {c : Prop} [Decidable c] {p p' : LK ρ W α} (h : Reads b p) (h' : Reads b p') :
    Reads b (if c then p else p') := by split_ifs; exacts [h, h']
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
theorem later_note (K : Kept ρ W) (z d) : Later K (K.note z d) := ⟨rfl, fun _ h => List.mem_cons_of_mem _ h, id, id⟩
theorem reads_calls (b) (x : Pt ρ W) : Law.Calls isMk (reads call true false b x : L ρ W _) 0 := by
  cases x with
  | commit gid i sd =>
    simp only [reads]
    cases b.cells _ with
    | some v => trivial
    | none => exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
  | stamp gid S cms total pads =>
    simp only [reads]
    cases b.stamps _ with
    | some v => trivial
    | none => exact calls_call _ le_rfl
  | _ => exact calls_call _ le_rfl
variable {μ : Masking ρ W}
theorem Calm.look (x : Pt ρ W) : Calm (Share.look (masked μ) x) :=
  ⟨⟨fun K => Law.calls_map.2 (reads_calls K.book x), fun K => leaves_map _ fun _ => by
    dsimp only; split_ifs; exacts [later_note K _ _, Later.refl K]⟩, fun K σ => by
    simp only [Share.look, Functor.map_map]
    congr 1; funext v
    show (v, if marked x ∧ ¬ K.book.written x then _ else _) = _
    split_ifs <;> rfl⟩
theorem Calm.onF (p : P α) : Calm (Share.onF (masked μ) p) := by
  induction p with
  | ret a => exact .pure a
  | draw q k ih => exact ⟨⟨fun K b _ => (ih b).calls K, fun K b => (ih b).later K⟩, fun K σ =>
      congrArg (Prog.draw q) (funext fun b => (ih b).frame K σ)⟩
  | ask y k ih => exact ⟨⟨fun K => ⟨le_rfl, fun o => (ih o).calls _⟩, fun K o =>
      leaves_weaken ((ih o).later _) fun _ l => (later_note K _ _).trans l⟩, fun K σ =>
      congrArg (Prog.ask (Low.f y)) (funext fun o => (ih o).frame (K.note (.f y) (B.take 64 o)) σ)⟩
theorem Calm.offer : Calm (Share.offer (masked μ)) := (Calm.up (calls_sample _)).bind fun _ => .look _
theorem Calm.get {f : Book ρ W → LK ρ W α} (h : ∀ b, Calm (f b)) : Calm (MonadState.get >>= fun K => f K.book : LK ρ W α) :=
  ⟨⟨fun K => (h K.book).calls K, fun K => (h K.book).later K⟩, fun K σ => (h K.book).frame K σ⟩
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (room : Room) (n : ℕ)
theorem calm_plan (a c) : Calm ((masked μ).plan g i a c : LK ρ W Unit) := by
  refine ⟨⟨fun K => ?_, fun K => Lv.imp (planning_leaves _ _ g i a c K) fun r h => ?_⟩, fun K σ => ?_⟩
  · refine calls_ite (calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_add (n := 0) (m := 0)
      (Law.calls_mono (calls_each (n := 0) fun j => calls_ite trivial (calls_ite ?_ trivial)) (by omega)) fun _ =>
      calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => trivial) trivial
    cases K.book.find j (c.cms j); exacts [Law.calls_map.2 (calls_call _ le_rfl), trivial]
  · obtain ⟨-, f2, -, -, f5, -, -, f8, f9, -⟩ := h.fields
    exact ⟨f8, f9, fun e => f5 ▸ e, fun e x => f2 ▸ e x⟩
  · show planning _ _ g i a c (K.put σ) = _ <$> planning _ _ g i a c K
    unfold planning
    show (if K.book.Opens i a then _ else _) = _
    split_ifs
    · simp only [_root_.map_bind, map_pure]; rfl
    · rfl
theorem clean_bound {b : Book ρ W} (h : Clean b) (gid i a) : Clean (b.bound gid i a) := fun x q => by
  obtain ⟨d, q⟩ := Option.isSome_iff_exists.1 q
  rcases fold_some (T := b.stamps) (x := x) (y := d) q with m | e
  · obtain ⟨P, -, -, -, p, -⟩ := mem_due.1 m; rw [(point_known p).2]
  · exact h x (by rw [e]; rfl)
theorem calm_step (x : Req ρ W) (hx : ∀ u sd ctr ctx M, x ≠ .sign u sd ctr ctx M) (s : Link ρ W) :
    Calm (step (masked μ) g i E k room n x s) := by
  cases x with
  | offer => exact .ite (Calm.offer.bind fun _ => .pure _) (.pure _)
  | commit u salt S =>
    simp only [step]; split_ifs
    · refine (Calm.up (calls_sample _)).bind fun o => ?_
      cases o with
      | none => exact .pure _
      | some a =>
        refine (Calm.up (Law.calls_map.2 (calls_call _ le_rfl))).bind fun _ => (Calm.modify ?_ ?_).bind fun _ =>
          Calm.offer.bind fun _ => .pure _
        exacts [fun K => ⟨rfl, List.subset_cons_self .., fun e => (Bool.or_eq_false_iff.1 e).1, id⟩, fun _ _ => rfl]
    · exact .pure _
  | bind u cms total =>
    simp only [step]
    split
    · rename_i a _
      refine .ite (.ite ((calm_plan g i a ⟨cms, total⟩).bind fun _ => Calm.get (f := fun b => up ((masked μ).shown (g.gid, i) a b) >>= _)
        fun b => (Calm.up ?_).bind fun _ => (Calm.modify ?_ ?_).bind fun _ => .pure _) (.pure _)) (.pure _)
      · exact calls_add (n := 0) (m := 0) (calls_sample _) fun _ => Law.calls_map.2 (calls_sample _)
      · exact fun K => ⟨rfl, fun _ h => h, id, fun h => clean_bound h _ _ _⟩
      · exact fun _ _ => rfl
    · exact .pure _
  | sign u sd ctr ctx M => exact (hx _ _ _ _ _ rfl).elim
theorem step_same {μ' : Masking ρ W} (x : Req ρ W) (hx : ∀ u sd ctr ctx M, x ≠ .sign u sd ctr ctx M) (s : Link ρ W) :
    step (masked μ) g i E k room n x s = step (masked μ') g i E k room n x s := by
  cases x with
  | sign u sd ctr ctx M => exact (hx _ _ _ _ _ rfl).elim
  | _ => rfl
def opening (a : Tok ρ W) (c : Batch ρ) (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx M : Bytes) : LK ρ W (Option (Content ρ)) := do
  let o ← each ρ.n fun j => if j ∈ a.S.1 then look (masked inner) (.commit g.gid j (sd j)) else pure (c.cms j, 0)
  if ∀ j, (o j).1 = c.cms j then do
    let D ← look (masked inner) (.stamp g.gid a.S (c.cms ·) c.total fun j => (o j).2)
    let msg := format (D.bytes ++ ctr.bytes ++ ctx) M
    let mu ← onF (masked inner) (Stamped.muOf call g.pk msg); let ct ← look (masked inner) (.session D mu)
    pure (some ⟨fun j => (o j).2, D, msg, mu, ct⟩)
  else pure none
theorem calm_opening (a c sd ctr ctx M) : Calm (opening g a c sd ctr ctx M) :=
  (Calm.each fun j => .ite (.look (.commit g.gid j (sd j))) (.pure _)).bind fun _ =>
    .ite ((Calm.look _).bind fun _ => (Calm.onF _).bind fun _ => (Calm.look _).bind fun _ => .pure _) (.pure _)
abbrev Signed (ρ : Row) (W : World ρ.n) := Option (Fin ρ.K → Option (Vec 7 Fq)) × Link ρ W × List (Note (Gs ρ W))
def shares (μ : Masking ρ W) (a : Tok ρ W) (ct : Dig) (d : Fin ρ.K → Digits ρ) (p : Fin ρ.K → Option Pick) (X : Dig)
    (coins : Fin ρ.K → Fin 64 → B 8) : LK ρ W (Fin ρ.K → Option (Vec 7 Fq)) :=
  each ρ.K fun j => (p j).elim (pure none) fun x => share (masked μ) i E k a ct X (coins j) j (d j) x.c
def rest (μ : Masking ρ W) (s : Link ρ W) (a : Tok ρ W) (c : Batch ρ) (e : Content ρ) : LK ρ W (Signed ρ W) :=
  if low ρ.wb e.ct then do
    let d ← each ρ.K fun j => look (masked inner) (.digits e.D e.mu j)
    if narrow d ∧ room.bind e.ct then do
      if ← up (sample (Box.abortLaw ρ)) then pure (some fun _ => none, { s with other := none }, []) else do
        let r ← answers (masked μ) g i E k a c.total e.D e.mu e.ct d
        pure (some r.2, { s with other := none }, [.bind a.S e.ct e.msg, .answer e.ct (given r.1 r.2)])
    else pure (none, { s with other := none }, [])
  else pure (none, { s with other := none }, [])
def _root_.Rime.Mldsa87.Share.Kept.sign (K : Kept ρ W) (e : Fin ρ.n × Tok ρ W × Batch ρ × Content ρ) : Kept ρ W :=
  { K with signed := e :: K.signed }
def signing (μ : Masking ρ W) (s : Link ρ W) (a : Tok ρ W) (c : Batch ρ) (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx M : Bytes) :
    LK ρ W (Signed ρ W) := opening g a c sd ctr ctx M >>= fun o =>
  o.elim (pure (none, { s with other := none }, [])) fun e K => rest g i E k room μ s a c e (K.sign (i, a, c, e))
theorem step_sign (u sd ctr ctx M) (s : Link ρ W) :
    (∃ r, ∀ μ : Masking ρ W, step (masked μ) g i E k room n (.sign u sd ctr ctx M) s = pure r) ∨
    ∃ a c, ∀ μ : Masking ρ W, step (masked μ) g i E k room n (.sign u sd ctr ctx M) s = signing g i E k room μ s a c sd ctr ctx M := by
  rcases h : s.other with _ | ⟨a, _ | c⟩
  · exact .inl ⟨(none, s, []), fun μ => by simp only [step, h]⟩
  · exact .inl ⟨(none, s, []), fun μ => by simp only [step, h]⟩
  · by_cases e : a.u = u ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most
    · refine .inr ⟨a, c, fun μ => ?_⟩
      have L (x) : look (masked μ) x = look (masked inner) x := rfl
      have F (p : P Dig) : onF (masked μ) p = onF (masked inner) p := rfl
      simp only [step, h, if_pos e, L, F]
      rw [signing, opening, assoc]
      refine congrArg (bind _) (funext fun o => ?_)
      split_ifs
      · simp only [assoc]
        refine congrArg (bind _) (funext fun D => congrArg (bind _) (funext fun mu => congrArg (bind _) (funext fun ct => ?_)))
        rw [modify_bind, ret_bind, Option.elim_some]
        funext K
        rw [rest]
        dsimp only [Kept.sign]
      · rw [ret_bind, Option.elim_none]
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
def InvT (s : State ρ W) (T : Tab (Low.Ans (ρ := ρ) (W := W))) : Prop :=
  Tidy s ∧ (s.kept.Good → ∀ g, Agrees T g → Live g false false s)
theorem invT_answer {ν} (hμ : Keeps μ) (C' : PieceSet (Gs ρ W)) (x) {s : State ρ W} {T} (h : InvT s T) :
    ∀ r ∈ (lazyT ν (answer C' (masked μ) x s) T).support, InvT r.1.2 r.2 := fun r hr =>
  ⟨leaves_of_path (tidy_answer C' (tame_phase hμ _ _) x h.1) r hr, fun gd g hg => live_answer C' hμ x
    (h.2 (leaves_of_path (good_answer C' (tame_phase hμ _ _) x s) r hr gd) g ((grows _ _ r hr).agrees hg)) r.1 (fixed_path hr hg) gd⟩
theorem invT_begin {ν} {T} : ∀ r ∈ (lazyT ν (begin : L ρ W _) T).support, InvT r.1.2 r.2 := fun r hr =>
  ⟨leaves_of_path tidy_begin r hr, fun _ _ hg => live_begin r.1 (fixed_path hr hg)⟩
end Rime.Mldsa87.Share.Mk
