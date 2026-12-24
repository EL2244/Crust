import MoulinUnaided.Proof.First.Up
import Common.Tools.Ring
/-! # Each message on true values is the message on zero values plus its gap -/
noncomputable section
namespace MoulinUnaided.Middle
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open _root_.MoulinUnaided.Core (Secrets)
variable {g : Table} {bad : ℕ → Prop} {u : Secrets} {b : Prep} {i sid : ℕ} {t : Task} {m : Machine}

/-- The party stored the share that the session `o` wrote for the committee `c`. -/
def Has (b : Prep) (i : ℕ) (m : Machine) (o : ℕ) (c : Committee τ) : Prop :=
  ∃ x ∈ m.stored o, (i, o, x.new) ∈ b.fetched ∧ ∃ t N, b.named o = some (t, N) ∧ t.receivers = some c
theorem dealt_tot {o c} (h : t.receivers = some c) : (tot u t o).dealt bad t i =
    (vanish Fp c bad i • (u.keying o).M, vanish Fq c bad i • (modq (u.keying o).wide.1, fun l => ((u.keying o).wide.2 l : Fq))) := by
  rw [Totals.dealt, h]; cases t <;> first | rfl | cases h
theorem sh_up {o c} (h : Has b i m o c) : (upMachine bad u b i m).sh o = m.sh o + vanish Fp c bad i • (u.keying o).M := by
  obtain ⟨x, hx, f, t, N, n, r⟩ := h
  simp only [Machine.sh, upMachine, Option.mem_def.1 hx, Option.elim, if_pos f, lift, raise_dealt, taskOf_eq n, dealt_tot r,
    Prod.fst_add, add_right_comm]
theorem sq_up {o c} (h : Has b i m o c) : (upMachine bad u b i m).sq o = m.sq o + vanish Fq c bad i • modq (u.keying o).wide.1 := by
  obtain ⟨x, hx, f, t, N, n, r⟩ := h
  simp only [Machine.sq, upMachine, Option.mem_def.1 hx, Option.elim, if_pos f, lift, raise_dealt, taskOf_eq n, dealt_tot r,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, add_right_comm]
theorem sum_gapLoad (fit : t.Fit bad) (h : t.old.isSome) :
    ∑ j ∈ honest bad t.S, gapLoad bad u ⟨sid, t, none, []⟩ j = Field.load.of (oldOf u t).M := by
  simp only [gapLoad, h, and_self, if_true]
  rw [← Field.of_sum]
  cases t with
  | keygen => cases h
  | reshare => exact congrArg _ (sum_lagrange_vanish_smul apart_Fp fit.1.2.2.1 fit.1.2.2.2 fit.2.1 fit.2.2.1 _)
  | batch => exact congrArg _ (sum_lagrange_vanish_smul apart_Fp fit.1.2.2.1 fit.1.2.2.2 fit.2.1 fit.2.2 _)
theorem gap_later {p : Place} (h : p.attempt ≠ none ∨ p.view ≠ []) (x : Val) :
    gap g bad u b p i x = if i = p.task.lead bad then truthOn g bad u b p x else 0 := by
  have z (j) : gapLoad bad u p j = 0 := if_neg fun e => h.elim (· e.1) (· e.2.1)
  simp only [gap, z, sum_const_zero, zero_add, sub_zero]
/-- An additive message of key generation or resharing. -/
theorem hom_up {V : Type} [AddCommGroup V] (φ : KeyingShare →+ V) (me : Fetched) :
    φ (lift bad u t sid i me).keying = φ me.keying + if i = t.lead bad then φ (tot u t sid).keying else 0 := by
  rw [lift, raise_keying, map_add]; split_ifs; exacts [rfl, by rw [map_zero]]
def _root_.MoulinUnaided.Task.Keying (t : Task) : Prop := ∀ o h S k, t ≠ .batch o h S k
theorem tot_keying (k : t.Keying) : tot u t sid = ⟨(u.keying sid).total u.s, 0, (u.keying sid).wide, 0⟩ := by
  cases t <;> first | rfl | exact absurd rfl (k _ _ _ _)

theorem first_keying (fit : t.Fit bad) (k : t.Keying) (has : ∀ o ∈ t.old, Has b i m o t.com) (me : Fetched) :
    let x := me.keying.first t.gen me.wide (t.weight Fp i • m.sh (t.old.getD 0)); let me' := lift bad u t sid i me
    me'.keying.first t.gen me'.wide (t.weight Fp i • (upMachine bad u b i m).sh (t.old.getD 0)) =
      x + gap g bad u b ⟨sid, t, none, []⟩ i x := by
  intro x me'
  have lead (h : Auth) : me'.keying.first t.gen me'.wide h = me.keying.first t.gen me.wide h +
      if i = t.lead bad then ((u.keying sid).total u.s).first t.gen (u.keying sid).wide 0 else 0 := by
    simp only [me', lift, raise_keying, raise_wide, tot_keying k]
    split_ifs
    · rw [← KeyingShare.first_add, add_zero]
    · simp only [add_zero]
  rw [lead, gap]
  cases t with
  | keygen c =>
    have z (j) : gapLoad bad u ⟨sid, .keygen c, none, []⟩ j = 0 := if_neg fun e => nomatch e.2.2
    simp only [z, sum_const_zero, zero_add, sub_zero, x, Task.weight, zero_smul]; rfl
  | reshare o h S c =>
    rw [sum_gapLoad fit rfl, show (Task.reshare o h S c).old.getD 0 = o from rfl, sh_up (has o rfl), smul_add,
      KeyingShare.first_held, add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (if_pos ⟨rfl, rfl, rfl⟩).symm ?_)
    split_ifs
    · have := KeyingShare.first_held ((u.keying sid).total u.s) false (u.keying sid).wide 0 (u.keying o).M
      rw [zero_add] at this
      exact eq_sub_of_add_eq this.symm
    · rfl
  | batch => exact absurd rfl (k _ _ _ _)

/-! ## Batches and attempts -/
variable {o : ℕ} {h : Holding τ} {S : Finset ℕ} {k : Size} (me : Fetched)
theorem lifted_rest (l : i ≠ t.lead bad) (first k a) : (lift bad u t sid i me).lifted first k a = me.lifted first k a := by
  simp only [lift, Fetched.raise, if_neg l]; rfl
theorem attempt_rest (l : i ≠ t.lead bad) (first k A a) : (lift bad u t sid i me).attempt first k A a = me.attempt first k A a := by
  simp only [lift, Fetched.raise, if_neg l]; rfl
theorem lifted_lead (e : t = .batch o h S k) (first a) : (lift bad u t sid (t.lead bad) me).lifted first k a =
    (IdealSigner.Attempt.make k ((u.batch sid).tries a).x 0 0 (-me.nonce first a) ((u.batch sid).tries a).e).y := by
  have n : (lift bad u t sid (t.lead bad) me).nonce first a = modP ((u.batch sid).tries a).x - -me.nonce first a := by
    rw [lift, Fetched.raise, if_pos rfl, sub_neg_eq_add, Fetched.nonce, Fetched.nonce, e, ← add_assoc, ← add_sub_assoc]
    exact congrArg (· - _ + _) (Prod.ext (funext fun _ => add_comm ..) (funext fun _ => add_comm ..))
  rw [Fetched.lifted, n, lift, raise_dithers, if_pos rfl, e]; rfl
theorem batch_lift (e : t = .batch o h S k) :
    (lift bad u t sid i me).batch = me.batch + if i = t.lead bad then (u.batch sid).total k.row else 0 := by
  rw [lift, raise_batch, e]; rfl
variable {f : ℕ → Fetched}
theorem lead_eq {p : Place} (d : b.drawn p.sid = some f) : lead bad b p = f (p.task.lead bad) := by rw [lead, d]; rfl
theorem first_batch (e : t = .batch o h S k) (fit : t.Fit bad) (has : Has b i m o t.com) (d : b.drawn sid = some f)
    (y : ∀ j, u.y sid j = (IdealSigner.Attempt.make k ((u.batch sid).tries j).x 0 0
      (-(f (t.lead bad)).nonce (t.first (t.lead bad)) j) ((u.batch sid).tries j).e).y) :
    let A := g (.expandA h.key.1); let me' := lift bad u t sid i (f i)
    let x := (f i).batch.first (t.weight Fp i • m.sh o) fun a => packed A ((f i).lifted (t.first i) t.size a)
    me'.batch.first (t.weight Fp i • (upMachine bad u b i m).sh o) (fun a => packed A (me'.lifted (t.first i) t.size a)) =
      x + gap g bad u b ⟨sid, t, none, []⟩ i x := by
  intro A me' x
  have old : t.old = some o := e ▸ rfl
  have sz : t.size = k := e ▸ rfl
  have M : oldOf u t = u.keying o := by rw [oldOf, old]; rfl
  rw [gap, sum_gapLoad fit (old ▸ rfl), sh_up has, smul_add, BatchShare.first_held, gapLoad, if_pos ⟨rfl, rfl, old ▸ rfl⟩, M,
    add_comm (Field.load.of _), ← add_assoc]
  refine congrArg (· + _) ?_
  by_cases l : i = t.lead bad
  · have tr : truthOn g bad u b ⟨sid, t, none, []⟩ x = ((u.batch sid).total k.row).first (u.keying o).M
        (fun j => packed A (u.y sid j)) - Field.dw.of fun j => packed A ((f i).lifted (t.first i) k j) := by
      rw [l, ← lead_eq (p := ⟨sid, t, none, []⟩) d]; subst e; rfl
    have h1 := BatchShare.first_held ((u.batch sid).total k.row) 0 (u.keying o).M fun j => packed A (u.y sid j)
    have h2 := BatchShare.first_packed (f i).batch (t.weight Fp i • m.sh o) 0 fun a => packed A ((f i).lifted (t.first i) k a)
    have h3 := BatchShare.first_add (f i).batch ((u.batch sid).total k.row) (t.weight Fp i • m.sh o) 0 0 fun j => packed A (u.y sid j)
    have h4 : (fun a => packed A (me'.lifted (t.first i) k a)) = fun j => packed A (u.y sid j) := funext fun a => by
      simp only [me', y]; rw [l, lifted_lead _ e]
    rw [zero_add] at h1 h2 h3
    rw [if_pos l, tr, h1]
    simp only [x, sz, if_pos l, h2, h4, me', batch_lift _ e]
    rw [add_zero] at h3; rw [h3]; abel
  · simp only [if_neg l, add_zero, me', batch_lift _ e, lifted_rest _ l, x]
theorem check_batch (e : t = .batch o h S k) (D dw) : (lift bad u t sid i me).batch.check D =
    me.batch.check D + gapCheck g bad u ⟨sid, t, none, [.loaded D dw]⟩ i := by
  rw [batch_lift _ e, gapCheck]
  split_ifs
  · rw [BatchShare.check_add]; subst e; rfl
  · rw [add_zero, add_zero]
theorem reduce_embed (z : Vec 5 Fq) : reduce (embed z) = z := funext fun k => by
  have : (z k).val < Moulin.P := (ZMod.val_lt _).trans (by norm_num [q])
  rw [reduce, embed, ZMod.val_natCast, Nat.mod_eq_of_lt this, ZMod.natCast_zmod_val]
theorem attempt_lead (e : t = .batch o h S k) (first A a) :
    let x := me.attempt first k A a; let x' := (lift bad u t sid (t.lead bad) me).attempt first k A a
    x'.rows = x.rows + (((u.batch sid).total k.row).2.2 a).1 ∧ x'.test = x.test + ((u.batch sid).tries a).test k.row (u.batch sid).M.1 ∧
      x'.mw = x.mw + ((u.batch sid).tries a).mw ∧ x'.pub = x.pub := by
  simp only [Fetched.attempt, batch_lift _ e, if_true]
  exact ⟨rfl, rfl, rfl, congrArg (fun y : Slot → _ => pubDigits k A (y a)) (raise_pub ..)⟩
variable {a : Slot} {msg : Bytes} {D : Auth} {dw : Slot → Fin 768 → Fp}
theorem gap_W (e : t = .batch o h S k) (first A w) :
    let x := Field.W.of ((me.attempt first k A a).openW first w)
    Field.W.of (((lift bad u t sid i me).attempt first k A a).openW first w) =
      x + gap g bad u b ⟨sid, t, some (a, msg), [.loaded D dw]⟩ i x := by
  intro x
  rw [gap_later (.inl (Option.some_ne_none _))]
  split_ifs with l
  · rw [l, Attempt.openW_add _ _ _ (attempt_lead me e first A a).2.2.1, Field.of_add]; rfl
  · rw [attempt_rest _ l, add_zero]
theorem gap_v (e : t = .batch o h S k) (W) (c : Poly) (v x)
    (hc : i = t.lead bad → challenge g bad b ⟨sid, t, some (a, msg), [.W W, .loaded D dw]⟩ a msg W = c) :
    Field.v.of (v + if i = t.lead bad then ∑ j, vCoef k.row c D.1 j * ((u.batch sid).tries a).test k.row (u.batch sid).M.1 j else 0) =
      Field.v.of v + gap g bad u b ⟨sid, t, some (a, msg), [.W W, .loaded D dw]⟩ i x := by
  rw [gap_later (.inl (Option.some_ne_none _)), Field.of_add]
  split_ifs with l
  · rw [← hc l]; subst e; rfl
  · rw [Field.of_zero]
theorem gap_masked (e : t = .batch o h S k) (first A W v) (c : Poly)
    (hc : i = t.lead bad → challenge g bad b ⟨sid, t, some (a, msg), [.v v, .W W, .loaded D dw]⟩ a msg W = c) :
    let x := Field.masked.of ((me.attempt first k A a).openCheck k.row D.1 c (dw a) W v)
    Field.masked.of (((lift bad u t sid i me).attempt first k A a).openCheck k.row D.1 c (dw a) W v) =
      x + gap g bad u b ⟨sid, t, some (a, msg), [.v v, .W W, .loaded D dw]⟩ i x := by
  intro x
  rw [gap_later (.inl (Option.some_ne_none _))]
  split_ifs with l
  · rw [l, Attempt.openCheck_add _ _ _ (attempt_lead me e first A a).1, Field.of_add]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← hc l]; subst e; rfl
  · rw [attempt_rest _ l, add_zero]
theorem gap_z (e : t = .batch o h S k) (fit : t.Fit bad) (has : Has b i m o t.com) (d : b.drawn sid = some f) (hi : i ∈ t.S) (hon : ¬ bad i)
    (y : u.y sid a = (IdealSigner.Attempt.make k ((u.batch sid).tries a).x 0 0
      (-(f (t.lead bad)).nonce (t.first (t.lead bad)) a) ((u.batch sid).tries a).e).y) (A W v σ) (c : Poly)
    (hc : i = t.lead bad → challenge g bad b ⟨sid, t, some (a, msg), [.sum σ, .v v, .W W, .loaded D dw]⟩ a msg W = c) :
    let me' := lift bad u t sid i (f i)
    let x := Field.z.of (((f i).attempt (t.first i) k A a).respond c (t.weight Fq i • m.sq o + (f i).pads.2) σ)
    Field.z.of ((me'.attempt (t.first i) k A a).respond c (t.weight Fq i • (upMachine bad u b i m).sq o + me'.pads.2) σ) =
      x + gap g bad u b ⟨sid, t, some (a, msg), [.sum σ, .v v, .W W, .loaded D dw]⟩ i x := by
  intro me' x
  have M : oldOf u t = u.keying o := by rw [oldOf, e]; rfl
  rw [gap_later (.inl (Option.some_ne_none _)), sq_up has]
  split_ifs with l
  · have ks : t.weight Fq i • (m.sq o + vanish Fq t.com bad i • modq (u.keying o).wide.1) + me'.pads.2 =
        t.weight Fq i • m.sq o + (f i).pads.2 + modq (u.keying o).wide.1 := by
      simp only [me', lift]; rw [l, ← M]; subst e
      exact ks_lead_vanish (t := .batch o h S k) _ _ fit.1.2.2.1 fit.1.2.2.2 fit.2.1 fit.2.2 _ _
    have own : x .z - ((f i).batch.2.2 a).1.cover σ =
        embed (((f i).lifted (t.first i) k a).1 + scale c (t.weight Fq i • m.sq o + (f i).pads.2)) := by
      simp only [x, Field.of_self]; exact add_sub_cancel_right ..
    have tr : truthOn g bad u b ⟨sid, t, some (a, msg), [.sum σ, .v v, .W W, .loaded D dw]⟩ x =
        Field.z.of (embed ((u.y sid a).1 + scale c (modq (u.keying o).wide.1) + (reduce (x .z - ((f i).batch.2.2 a).1.cover σ) -
          ((f i).lifted (t.first i) k a).1)) + (((u.batch sid).total k.row).2.2 a).1.cover σ) -
          Field.z.of (x .z - ((f i).batch.2.2 a).1.cover σ) := by
      rw [← hc l, l, ← lead_eq (p := ⟨sid, t, some (a, msg), [.sum σ, .v v, .W W, .loaded D dw]⟩) d]; subst e; rfl
    have y' : (me'.attempt (t.first i) k A a).y = (u.y sid a).1 := by
      simp only [me', y]; rw [l]; exact congrArg Prod.fst (lifted_lead _ e _ _)
    have r : (me'.attempt (t.first i) k A a).rows = ((f i).attempt (t.first i) k A a).rows + (((u.batch sid).total k.row).2.2 a).1 := by
      simp only [me']; rw [l]; exact (attempt_lead _ e _ A a).1
    rw [ks, tr, own, reduce_embed, add_sub_cancel_left, Attempt.respond_add _ _ _ r c (t.weight Fq i • m.sq o + (f i).pads.2),
      Field.of_add, Field.of_sub, y', scale_add c _ (modq _), add_comm (scale c _) (scale c (modq _)), ← add_assoc]
    rfl
  · have ks := ks_rest (mv := moves bad u t) (tot u t sid) (f i) (fit_card fit) (mem_filter.2 ⟨mem_erase.2 ⟨l, hi⟩, hon⟩)
      (t.weight Fq i) (m.sq o) (vanish Fq t.com bad i • modq (u.keying o).wide.1) (by rw [moves, M])
    simp only [me']
    rw [attempt_rest _ l, add_zero, lift, ks]
end MoulinUnaided.Middle
