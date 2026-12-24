-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.ShapeDigest`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical
variable {G : Setup} {d d' d'' : Transcript G} {m n : ℕ} {r : Broadcast G} {C C' : Crowd G}

@[simp] theorem Transcript.upto_t (d : Transcript G) (n : ℕ) : (d.upto n).task = d.task := rfl
theorem Transcript.upto_size (d : Transcript G) (n : ℕ) : (d.upto n).past.length = min n d.past.length := by
  simp only [upto, List.length_drop]; omega
theorem Transcript.upto_upto (d : Transcript G) (h : m ≤ n) : (d.upto n).upto m = d.upto m := by
  simp only [upto, List.length_drop, List.drop_drop]; congr 2; omega
theorem Transcript.upto_self (h : d.past.length ≤ n) : d.upto n = d := by
  simp only [upto, Nat.sub_eq_zero_of_le h, List.drop_zero]
theorem Transcript.upto_next (h : n ≤ d.past.length) : (⟨d.task, r :: d.past⟩ : Transcript G).upto n = d.upto n := by
  simp only [upto, List.length_cons, Nat.succ_sub h, List.drop_succ_cons]
theorem Transcript.reverse_upto (d : Transcript G) (n : ℕ) : (d.upto n).past.reverse = d.past.reverse.take n := by
  simp only [upto, List.take_reverse]
theorem Transcript.reply_upto (d : Transcript G) {k : ℕ} (h : k - 1 < n) : (d.upto n).reply k = d.reply k := by
  simp only [reply, reverse_upto, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]
theorem Transcript.rid_upto (d : Transcript G) (h : 1 ≤ n) : (d.upto n).sid = d.sid := by
  have : (d.upto n).past.getLast? = d.past.getLast? := by
    rw [← List.head?_reverse, ← List.head?_reverse, reverse_upto, List.head?_take, if_neg (by omega)]
  simp only [Transcript.sid, this, upto_t]; rfl
theorem Transcript.reply_cons (d : Transcript G) (r : Broadcast G) : (⟨d.task, r :: d.past⟩ : Transcript G).reply (d.past.length + 1) = r := by
  simp [reply, List.getD_eq_getElem?_getD]

def Transcript.Pre (d d' : Transcript G) : Prop := d.past.length ≤ d'.past.length ∧ d = d'.upto d.past.length
theorem Transcript.Pre.refl (d : Transcript G) : d.Pre d := ⟨le_rfl, (upto_self le_rfl).symm⟩
theorem Transcript.Pre.t (h : d.Pre d') : d.task = d'.task := (congrArg Transcript.task h.2).trans rfl
theorem Transcript.Pre.trans (h : d.Pre d') (h' : d'.Pre d'') : d.Pre d'' :=
  ⟨h.1.trans h'.1, h.2.trans ((congrArg (·.upto d.past.length) h'.2).trans (upto_upto _ h.1))⟩
theorem Transcript.pre_upto (d : Transcript G) (n : ℕ) : (d.upto n).Pre d := ⟨by rw [upto_size]; omega, by
  rw [upto_size]; rcases le_total n d.past.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, upto_self h, upto_self le_rfl]⟩
theorem Transcript.pre_cons (d : Transcript G) (r : Broadcast G) : d.Pre ⟨d.task, r :: d.past⟩ :=
  ⟨Nat.le_succ _, by rw [upto_next le_rfl, upto_self le_rfl]⟩
theorem Transcript.Pre.upto (h : d.Pre d') (hn : n ≤ d.past.length) : d.upto n = d'.upto n := by
  rw [h.2, upto_upto _ hn]
theorem Transcript.Pre.eq (h : d.Pre d'') (h' : d'.Pre d'') (e : d.past.length = d'.past.length) : d = d' := by
  rw [h.2, h'.2, e]
theorem Transcript.Pre.reply (h : d.Pre d') {k : ℕ} (hk : k - 1 < d.past.length) : d.reply k = d'.reply k := by
  rw [h.2, reply_upto _ hk]
theorem Transcript.Pre.rid (h : d.Pre d') (hd : 1 ≤ d.past.length) : d.sid = d'.sid := by rw [h.2, rid_upto _ hd]
theorem Crowd.Had.pre {a : OnlineRun G} (h : C.Had a d) : d.Pre a.transcript := ⟨h.1, h.2.1⟩

theorem Crowd.Under.pre (h : C.Under d) : C.base.Pre d := ⟨by have := h.1; unfold Crowd.len at this; omega, h.2.symm⟩
theorem Crowd.Under.t (h : C.Under d) : d.task = C.t := h.pre.t.symm
theorem Crowd.Under.rid (h : C.Under d) (hb : 1 ≤ C.base.past.length) : d.sid = C.base.sid := (h.pre.rid hb).symm
theorem Crowd.Under.length (h : C.Under d) : d.past.length = C.len + C.at d := by have := h.1; unfold Crowd.at; omega
theorem Crowd.Under.of_pre (h : C.Under d) (p : d.Pre d') : C.Under d' :=
  ⟨h.1.trans p.1, by rw [← p.upto (by have := h.1; omega)]; exact h.2⟩
theorem Crowd.Under.pre_of (h : C.Under d') (p : d.Pre d') (hl : C.len ≤ d.past.length) : C.Under d :=
  ⟨hl, by rw [p.upto (by omega)]; exact h.2⟩
theorem Crowd.Under.cons (h : C.Under d) (r : Broadcast G) : C.Under ⟨d.task, r :: d.past⟩ := h.of_pre (d.pre_cons r)
theorem Crowd.Under.upto (h : C.Under d) (n : ℕ) : C.Under (d.upto (C.len + n)) :=
  h.pre_of (d.pre_upto _) (by rw [Transcript.upto_size]; have := h.1; omega)
theorem Crowd.Under.at_cons (h : C.Under d) (r : Broadcast G) : C.at ⟨d.task, r :: d.past⟩ = C.at d + 1 := by
  have := h.1; simp only [Crowd.at, List.length_cons]; omega
theorem Crowd.at_upto (hn : n ≤ C.at d) : C.at (d.upto (C.len + n)) = n := by
  simp only [Crowd.at, Transcript.upto_size] at hn ⊢; omega
theorem Crowd.upto_at (h : C.Under d) : d.upto (C.len + C.at d) = d := Transcript.upto_self h.length.le
theorem Crowd.at_mono (p : d.Pre d') : C.at d ≤ C.at d' := by have := p.1; unfold Crowd.at; omega
theorem Crowd.rep_pre (p : d.Pre d') {k : ℕ} (hk : k ≤ C.at d) (h1 : 1 ≤ k) : C.rep d k = C.rep d' k :=
  p.reply (by unfold Crowd.at at hk; omega)
theorem Crowd.Under.rep_cons (h : C.Under d) (r : Broadcast G) : C.rep ⟨d.task, r :: d.past⟩ (C.at d + 1) = r := by
  rw [Crowd.rep, ← add_assoc, ← h.length, Transcript.reply_cons]
theorem Crowd.Under.opening (h : C.Under d) (h4 : C.at d = 4) : d.past.getD 1 {} = C.rep d 3 := by
  have := h.length
  simp only [Crowd.rep, Transcript.reply, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega)]; congr 2; omega

theorem Crowd.Wave.of_pre (h : C.Wave d) (p : d.Pre d') : C.Wave d' := ⟨h.1, h.2.trans (Crowd.at_mono p)⟩
theorem Crowd.ts_pre (p : d.Pre d') (h : 3 ≤ C.at d) : C.ts d = C.ts d' := by rw [Crowd.ts, Crowd.rep_pre p h (by omega)]; rfl
variable (g : Oracles) (key : KeyInfo) (e : C.rep d 3 = C.rep d' 3)
include e
theorem Crowd.ts_congr : C.ts d = C.ts d' := by rw [Crowd.ts, e]; rfl
theorem Crowd.msg_congr : C.msg d = C.msg d' := by rw [Crowd.msg, e]; rfl
theorem Crowd.mu_congr : C.mu g d key = C.mu g d' key := by rw [Crowd.mu, Crowd.msg_congr e]; rfl
theorem Crowd.w_congr : C.w g d key = C.w g d' key := by rw [Crowd.w, Crowd.ts_congr e]; rfl
theorem Crowd.pick_congr : C.pick g d key = C.pick g d' key := by
  show (fun τ => if τ < 32 then (tildes (C.pool g key) (C.ts d) (C.w g d key) τ).bind
    (Moulin.Proof.Up.Table.pick g C.t.row (g (.a key.rho)) (C.mu g d key)) else none) = _
  rw [Crowd.mu_congr g key e, Crowd.ts_congr e, Crowd.w_congr g key e]; rfl
theorem Crowd.c_congr : C.c g d key = C.c g d' key := by funext τ; rw [Crowd.c, Crowd.pick_congr g key e]; rfl
theorem Crowd.live_congr : C.live g d key = C.live g d' key := by
  rw [Crowd.live, Crowd.c_congr g key e, Crowd.ts_congr e]; rfl
theorem Crowd.gv_congr : C.gv g d key = C.gv g d' key := by
  rw [Crowd.gv, Crowd.c_congr g key e, Crowd.live_congr g key e]; rfl
theorem Crowd.acc_congr : C.acc g d key = C.acc g d' key := by
  rw [Crowd.acc, Crowd.live_congr g key e, Crowd.gv_congr g key e]; rfl
end MoulinMajority.Adaptive
