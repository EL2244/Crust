import Rime.Mldsa87.Proof.Stamped.BoxFold
import Rime.Mldsa87.Proof.Stamped.BoxRun
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n}
abbrev Coins (ρ : Row) := Fin ρ.K → Fin 64 → B 8
abbrev Sent (ρ : Row) := Dig × Fin ρ.K → Fin ρ.n → Option (Vec 7 Fq × Vec 7 Fq)
structure Job (ρ : Row) (W : World ρ.n) where
  (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (key : Fin ρ.n → Key) (S : SignerSet (Gs ρ W)) (body : Body ρ) (ct : Dig)
  (d : Fin ρ.K → Digits ρ) (p : Fin ρ.K → Option Pick)
variable (g : Table ρ W) (J : Job ρ W)
def Job.X : Dig := g (.s (.challenges J.ct (cts J.p)))
def Job.flag (u : Coins ρ) (k : Fin ρ.K) : Bool :=
  (J.p k).any fun y => accept ρ.Z ρ.L ρ.lnMZ y.c (shareOf J.E J.i J.S) (J.body.x k) (u k)
def Job.out (k : Fin ρ.K) : Vec 7 Fq := outer J.i J.key J.S (g (.s (.mask (J.X g) k)))
def Job.plain (k : Fin ρ.K) : Vec 7 Fq := (J.p k).elim 0 fun y => bare J.body k (J.d k) y.c (shareOf J.E J.i J.S)
def Job.v (k : Fin ρ.K) : Vec 7 Fq := J.plain k + J.out g k
def Job.rest : Finset (Fin ρ.n) := (J.S.1 \ W.C).erase J.i
def Job.share (T : Fin ρ.n → Option (Vec 7 Fq × Vec 7 Fq)) (k : Fin ρ.K) : PMF (Vec 7 Fq) :=
  if ∀ h ∈ J.rest, (T h).isSome then .pure (J.v g k - ∑ h ∈ J.rest, (T h).elim 0 fun y => y.1 - y.2) else unif _
def Job.law (T : Sent ρ) (u : Coins ρ) (k : Fin ρ.K) : PMF (Option (Vec 7 Fq)) :=
  if J.flag u k then (J.share g (T (J.ct, k)) k).map some else .pure none
def Job.put (k : Fin ρ.K) (b : Option (Vec 7 Fq)) (T : Fin ρ.n → Option (Vec 7 Fq × Vec 7 Fq)) :=
  b.elim T fun z => update T J.i (some (z, J.v g k))
def Job.log (k : Fin ρ.K) (K : Kept ρ W) : List (Low ρ W × Dig) :=
  if ¬ K.book.written (.mask (J.X g) k) then (.s (.mask (J.X g) k), g (.s (.mask (J.X g) k))) :: K.log else K.log
def Job.upd (k : Fin ρ.K) (b : Option (Vec 7 Fq)) (K : Kept ρ W) : Kept ρ W := b.elim K fun z =>
  { K with log := J.log g k K, sent := update K.sent (J.ct, k) (update (K.sent (J.ct, k)) J.i (some (z, J.v g k))) }
def Job.after (z : Fin ρ.K → Option (Vec 7 Fq)) (K : Kept ρ W) : Kept ρ W := foldE ρ.K (J.upd g) z K
theorem Job.after_same (z K) : (J.after g z K).book = K.book ∧ (J.after g z K).opened = K.opened ∧
    (J.after g z K).signed = K.signed := by
  have := foldE_same (fun K : Kept ρ W => (K.book, K.opened, K.signed)) (J.upd g) (fun k b s => by cases b <;> rfl) z K
  simp only [Prod.mk.injEq] at this; exact this
theorem Job.after_here (z K k) : (J.after g z K).sent (J.ct, k) = J.put g k (z k) (K.sent (J.ct, k)) :=
  foldE_one (fun K : Kept ρ W => K.sent (J.ct, k)) (J.upd g) k (J.put g k) (fun k' b s => by
    cases b with
    | none => simp [Job.upd, Job.put]
    | some y =>
      by_cases e : k' = k
      · subst e; simp [Job.upd, Job.put]
      · have : (J.ct, k) ≠ (J.ct, k') := fun h => e (Prod.mk.inj h).2.symm
        simp [Job.upd, e, update_of_ne this]) z K
theorem Job.after_away (z K) {ct} (h : ct ≠ J.ct) (k) : (J.after g z K).sent (ct, k) = K.sent (ct, k) :=
  foldE_same (fun K : Kept ρ W => K.sent (ct, k)) (J.upd g) (fun k' b s => by
    cases b with
    | none => rfl
    | some y =>
      have : (ct, k) ≠ (J.ct, k') := fun e => h (Prod.mk.inj e).1
      simp [Job.upd, update_of_ne this]) z K
theorem fixed_part (a : Tok ρ W) (hS : a.S = J.S) (hb : a.body = J.body) (u : Coins ρ) (k : Fin ρ.K) (K : Kept ρ W) :
    fixed g (((J.p k).elim (pure none) fun x => share (active true) J.i J.E J.key a J.ct (J.X g) (u k) k (J.d k) x.c : KL ρ W _) K) =
      (J.law g K.sent u k).map fun b => (b, J.upd g k b K) := by
  unfold Job.law Job.flag
  cases e : J.p k with
  | none => simp only [Option.elim, Option.any_none, Bool.false_eq_true, if_false, PMF.pure_map]; rfl
  | some x =>
    simp only [Option.elim, Option.any_some, share, hS, hb]
    split_ifs with h
    · have l : fixed g (look (active true) (.mask (J.X g) k) K) = .pure (g (.s (.mask (J.X g) k)), { K with log := J.log g k K }) := by
        unfold Job.log look
        by_cases w : K.book.written (.mask (J.X g) k) <;> simp only [w, marked, not_true, and_false, if_false, not_false_eq_true,
          and_self, if_true, Bool.false_eq_true] <;> rfl
      have v : bare J.body k (J.d k) x.c (shareOf J.E J.i J.S) + outer J.i J.key J.S (g (.s (.mask (J.X g) k))) = J.v g k := by
        simp only [Job.v, Job.plain, e]; rfl
      rw [ks_bind, l, PMF.pure_bind, PMF.map_comp]
      simp only [v]
      show fixed g (_ >>= _) = _
      simp only [phase, summed]
      rw [fixed_bind, fixed_map, PMF.bind_map]
      unfold Job.share Job.rest
      split_ifs with h'
      · simp only [fixed_pure, PMF.pure_bind, PMF.pure_map]; rfl
      · exact congrArg (PMF.bind · _) (PMF.bind_pure _)
    · rw [PMF.pure_map]; rfl
theorem fixed_parts (a : Tok ρ W) (hS : a.S = J.S) (hb : a.body = J.body) (u : Coins ρ) (K : Kept ρ W) :
    fixed g ((each ρ.K fun k => (J.p k).elim (pure none) fun x =>
      share (active true) J.i J.E J.key a J.ct (J.X g) (u k) k (J.d k) x.c : KL ρ W _) K) =
      (each ρ.K (J.law g K.sent u)).map fun z => (z, J.after g z K) := by
  refine fixed_each_fold g _ (J.law g K.sent u) (fun _ b => b) (J.upd g) (fun k K' => K'.sent (J.ct, k) = K.sent (J.ct, k))
    (fun k K' h => ?_) (fun k k' b K' ne h => ?_) K fun _ => rfl
  · rw [fixed_part g J a hS hb]; unfold Job.law; rw [h]
  · cases b with
    | none => exact h
    | some y =>
      have : (J.ct, k) ≠ (J.ct, k') := fun e => ne (Prod.mk.inj e).2
      simp [Job.upd, update_of_ne this, h]

variable (G : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (key : Fin ρ.n → Key) (b : Book ρ W) (a : Tok ρ W)
  (c : Batch ρ) (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx M : Bytes)
def padsAt : Fin ρ.n → Dig × Dig := fun h => if h ∈ a.S.1 then readAt g true b (.commit G.gid h (sd h)) else (c.cms h, 0)
abbrev Passes : Prop := ∀ h, (padsAt g G b a c sd h).1 = c.cms h
def contentAt : Content ρ :=
  let o := padsAt g G b a c sd
  let D : Dig := readAt g true b (.stamp G.gid a.S (c.cms ·) c.total fun h => (o h).2)
  let msg := format (D.bytes ++ ctr.bytes ++ ctx) M
  let mu := B.take 64 (hashAt g true true b (muIn (hashAt g true true b) G.pk msg))
  ⟨fun h => (o h).2, D, msg, mu, readAt g true b (.session D mu)⟩
def jobOf (e : Content ρ) : Job ρ W := ⟨i, E, key, a.S, a.body, e.ct, digitsOf g true b e,
  picksAt (hashAt g true true b) G.A c.total e.mu (digitsOf g true b e) fun k => readAt g true b (.offset e.D e.mu k)⟩
theorem readAt_x (ct l) : readAt g true b (.challenges ct l) = g (.s (.challenges ct l)) := rfl
attribute [local irreducible] low narrow B.take take readAt hashAt picks picksAt accept
theorem left_answers (e : Content ρ) (K : Kept ρ W) : let J := jobOf g G i E key K.book a c e
    ∃ l, fixed g (answers (active true) G i E key a c.total e.D e.mu e.ct (digitsOf g true K.book e) K) =
      (unif (Coins ρ)).bind fun y => (each ρ.K (J.law g K.sent y)).map fun z => ((J.p, z), J.after g z { K with log := l }) := by
  intro J
  obtain ⟨l₁, e₁⟩ := (gives_each fun k => gives_look (g := g) (.offset e.D e.mu k)).then K
  obtain ⟨l₂, e₂⟩ := (gives_onF (g := g) (noDraw_picks noDraw_call G.A c.total e.mu (digitsOf g true K.book e)
    fun k => readAt g true K.book (.offset e.D e.mu k))).then { K with log := l₁ }
  obtain ⟨l₃, e₃⟩ := (gives_look (g := g) (.challenges J.ct (cts J.p))).then { K with log := l₂ }
  refine ⟨l₃, (e₁ _).trans ((e₂ _).trans ?_)⟩
  rw [eval_picks]
  refine (e₃ _).trans ?_
  rw [readAt_x, ks_bind, ks_up, PMF.bind_map]
  refine (congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun y => ?_))
  refine (ks_bind ..).trans ?_
  erw [fixed_parts g J a rfl rfl y { K with log := l₃ }]
  exact PMF.bind_map ..
theorem left_sign (room : Room) (n : ℕ) (off : Option Dig) (K : Kept ρ W) (h : ctx.length ≤ 189 ∧ M.length ≤ ρ.most) :
    let e := contentAt g G K.book a c sd ctr ctx M; let J := jobOf g G i E key K.book a c e
    ∃ l₁ l₂ l₃ l₄, let K' (l) : Kept ρ W := { K with log := l, signed := (i, a, c, e) :: K.signed }
    fixed g (step (active true) G i E key room n (.sign a.u sd ctr ctx M) ⟨off, some (a, some c)⟩ K) =
    if Passes g G K.book a c sd then
      if low ρ.wb e.ct then
        if narrow J.d ∧ room.bind e.ct then (Box.abortLaw ρ).bind fun stop =>
          if stop then .pure ((some fun _ => none, ⟨off, none⟩, []), K' l₃) else (unif (Coins ρ)).bind fun y =>
            (each ρ.K (J.law g K.sent y)).map fun z =>
              ((some z, ⟨off, none⟩, [.bind a.S e.ct e.msg, .answer e.ct (given J.p z)]), J.after g z (K' l₄))
        else .pure ((none, ⟨off, none⟩, []), K' l₃)
      else .pure ((none, ⟨off, none⟩, []), K' l₂)
    else .pure ((none, ⟨off, none⟩, []), { K with log := l₁ }) := by
  intro e J
  have pads : Gives g (each ρ.n fun h => if h ∈ a.S.1 then look (active true) (.commit G.gid h (sd h)) else pure (c.cms h, 0))
      fun b => padsAt g G b a c sd := gives_each fun h => by
    unfold padsAt; split_ifs; exacts [gives_look _, gives_pure _]
  obtain ⟨l₁, e₁⟩ := pads.then K
  obtain ⟨m₁, f₁⟩ := (gives_look (g := g) (.stamp G.gid a.S (c.cms ·) c.total fun h => e.pads h)).then { K with log := l₁ }
  obtain ⟨m₂, f₂⟩ := (gives_onF (g := g) (noDraw_muOf noDraw_call G.pk e.msg)).then { K with log := m₁ }
  obtain ⟨l₂, e₂⟩ := (gives_look (g := g) (.session e.D e.mu)).then { K with log := m₂ }
  obtain ⟨l₃, e₃⟩ := (gives_each fun k => gives_look (g := g) (.digits e.D e.mu k)).then
    { K with log := l₂, signed := (i, a, c, e) :: K.signed }
  obtain ⟨l₄, e₄⟩ := left_answers g G i E key a c e { K with log := l₃, signed := (i, a, c, e) :: K.signed }
  refine ⟨l₁, l₂, l₃, l₄, ?_⟩
  simp only [step, h, and_self, if_true]
  rw [e₁]
  by_cases p : Passes g G K.book a c sd
  swap
  · rw [if_neg p, if_neg p]; rfl
  rw [if_pos p, if_pos p]
  refine (f₁ _).trans ((f₂ _).trans ?_)
  rw [eval_muOf]
  refine (e₂ _).trans ((ks_bind ..).trans ((PMF.pure_bind ..).trans ?_))
  by_cases q : low ρ.wb e.ct
  swap
  · rw [if_neg q]; erw [if_neg q]; rfl
  rw [if_pos q]
  erw [if_pos q]
  refine (e₃ _).trans ?_
  by_cases r : narrow J.d ∧ room.bind e.ct
  swap
  · rw [if_neg r]; erw [if_neg r]; rfl
  rw [if_pos r]
  erw [if_pos r]
  rw [ks_bind, ks_up, PMF.bind_map]
  refine (congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun stop => ?_))
  cases stop
  · refine (ks_bind ..).trans ?_
    erw [e₄]
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun y => PMF.bind_map ..)
  · rfl
end Rime.Mldsa87.Share.Over
