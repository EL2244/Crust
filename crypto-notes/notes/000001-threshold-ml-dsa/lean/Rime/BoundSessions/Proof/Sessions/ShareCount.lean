import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.BoundSessions.Proof.Sessions.SharePlan
open Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {n k : ℕ}

theorem calls_then {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p k) (l : k ≤ n) (h' : ∀ a, Law.Calls c (f a) (n - k)) :
    Law.Calls c (p >>= f) n := calls_le h h' (by omega)
section Hash
variable {hash : Bytes → Prog Q R Out} (hh : ∀ y, Law.Calls c (hash y) 1)
include hh
theorem calls_digest (pk : PK) (msg : Bytes) : Law.Calls c (digest hash pk msg) 2 := by
  unfold digest; exact calls_then (hh _) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_recompute (pk : PK) (msg : Bytes) (s : Sig) : Law.Calls c (recompute hash pk msg s) 3 := by
  unfold recompute; exact calls_then (calls_digest hh pk msg) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_verify (pk : PK) (msg : Bytes) (s : Sig) : Law.Calls c (verify hash pk msg s) 4 := by
  unfold verify; exact calls_then (calls_recompute hh pk msg s) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_pointOf (pk : PK) (msg y : Bytes) : Law.Calls c (pointOf hash pk msg y) 7 := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => trivial
  | some s => exact calls_then (calls_verify hh pk msg s) (by omega) fun _ => calls_then (calls_recompute hh pk msg s) (by omega) fun _ => calls_pure _
theorem calls_verdict {G : Setting} (T : Signer G) (cl : Win) (pk : PK) (l ctx M a b) :
    Law.Calls c (verdict T cl hash pk l ctx M a b) 14 := by
  unfold verdict; exact calls_then (calls_pointOf hh _ _ _) (by omega) fun _ => calls_then (calls_pointOf hh _ _ _) (by omega) fun _ => calls_pure _
theorem calls_steer (A : Mat) (t : Vec 6 Fq) (hid : ℕ) (mu : Bytes) (w : Vec 6 Fq) : Law.Calls c (steer hash A t hid mu w) 16 := by
  unfold steer
  exact calls_then (calls_each fun _ => Law.calls_map.2 (hh _)) (by omega) fun _ =>
    calls_then (calls_each fun _ => Law.calls_map.2 (hh _)) (by omega) fun _ => calls_pure _
theorem calls_picks (g : Group (Gs ρ W)) (x : Session ρ W) (pad : Wraps ρ) :
    Law.Calls c (Masked.picks g hash x pad) (ρ.K * 16) := calls_each fun _ => calls_steer hh ..
end Hash
theorem calls_serve {p : Prog Q' R' α} {h : (x : Q') → σ → Prog Q R (R' x × σ)} (hp : Law.Calls (fun _ => true) p n)
    (hh : ∀ x s, Law.Calls c (h x s) 1) (s : σ) : Law.Calls c (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact calls_le (p := h x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; simp at this ⊢; omega)
theorem calls_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Law.Calls c p n) (h' : ∀ b, Law.Calls c (f b) n) :
    Law.Calls c (o.elim p f) n := by cases o <;> [exact h; exact h' _]
theorem calls_sub {c' : Q → Bool} (hc : ∀ x, c' x → c x) {p : Prog Q R α} (h : Law.Calls c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have l : (c' x).toNat ≤ (c x).toNat := by cases e : c' x <;> simp [*, hc x]
    exact ⟨l.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem work_ge (ρ : Row) : 24 ≤ work ρ := by unfold work; nlinarith

structure KC (c : Q → Bool) (p : KS ρ W R α) (n : ℕ) : Prop where run : ∀ K, Law.Calls c (p K) n
theorem KC.mono {p : KS ρ W R α} (h : KC c p n) (l : n ≤ k) : KC c p k := ⟨fun K => Law.calls_mono (h.run K) l⟩
theorem kc_pure (a : α) : KC c (pure a : KS ρ W R α) n := ⟨fun _ => trivial⟩
theorem kc_bind {p : KS ρ W R α} {f : α → KS ρ W R β} (h : KC c p n) (h' : ∀ a, KC c (f a) k) : KC c (p >>= f) (n + k) :=
  ⟨fun K => calls_add (p := p K) (h.run K) fun r => (h' r.1).run r.2⟩
theorem kc_then {p : KS ρ W R α} {f : α → KS ρ W R β} (h : KC c p k) (l : k ≤ n) (h' : ∀ a, KC c (f a) (n - k)) :
    KC c (p >>= f) n := (kc_bind h h').mono (by omega)
theorem kc_map {p : KS ρ W R α} (f : α → β) (h : KC c p n) : KC c (f <$> p) n :=
  ⟨fun K => calls_add (p := p K) (m := 0) (h.run K) fun _ => trivial⟩
theorem kc_modify (f : Kept ρ W → Kept ρ W) : KC c (modify f : KS ρ W R Unit) 0 := ⟨fun _ => trivial⟩
theorem kc_up {p : Prog Q R α} (h : Law.Calls c p n) : KC c (up p : KS ρ W R α) n := ⟨fun _ => Law.calls_map.2 h⟩
theorem kc_ite {p p' : KS ρ W R α} {b : Prop} [Decidable b] (h : KC c p n) (h' : KC c p' n) : KC c (if b then p else p') n := by
  split_ifs <;> assumption
theorem kc_elim {o : Option β} {p : KS ρ W R α} {f : β → KS ρ W R α} (h : KC c p n) (h' : ∀ b, KC c (f b) n) :
    KC c (o.elim p f) n := by cases o <;> [exact h; exact h' _]
theorem kc_each {j : ℕ} {f : Fin j → KS ρ W R α} (h : ∀ i, KC c (f i) n) : KC c (each j f) (j * n) := by
  induction j with
  | zero => exact kc_pure _
  | succ j ih => exact (kc_bind (h 0) fun _ => kc_bind (k := 0) (ih fun i => h i.succ) fun _ => kc_pure _).mono (by ring_nf; omega)
structure Sim.Few (m : Sim ρ W R) (c : Q → Bool) : Prop where
  h : ∀ x K, Law.Calls c (m.h x K) 2
  f : ∀ y, Law.Calls c (m.f y) 1
  close : ∀ A st n, Law.Calls c (m.close A st n) 4
  shown : ∀ a, Law.Calls c (m.shown a) 4
  mask : ∀ i S a lab v K, Law.Calls c (m.mask i S a lab v K) ρ.n
variable {m : Sim ρ W R} (hm : m.Few c)
include hm
theorem kc_look (x : Pt ρ W) : KC c (look m x) 2 := ⟨fun K => Law.calls_map.2 (hm.h x K)⟩
theorem kc_onF {p : P α} (h : Law.Calls (fun _ => true) p n) : KC c (onF m p) n :=
  ⟨calls_serve h fun y _ => Law.calls_map.2 (hm.f y)⟩
theorem kc_offer : KC c (offer m) 2 := by
  unfold offer; exact kc_then (k := 0) (kc_up (calls_sample _)) (by omega) fun _ => kc_look hm _
theorem kc_mask (i S a lab v) : KC c (m.mask i S a lab v : KS ρ W R (Vec 5 Fq)) ρ.n := ⟨hm.mask i S a lab v⟩
theorem kc_share (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (x : Session ρ W) (a : Tok ρ) (X : Dig)
    (u : Fin 64 → B 8) (j : Fin ρ.K) (ch : Challenge) : KC c (share m i E k x a X u j ch) (2 + ρ.n) := by
  rw [share]
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact kc_pure _
  · refine kc_bind (kc_look hm _) fun lab => ?_
    generalize modq (a.x j).1 + _ + _ = v
    exact kc_map some (kc_mask hm i x.S (x.ssid, j) lab v)
theorem kc_step (g i E k room n x l) : KC c (step m g i E k room n x l) (work ρ) := by
  have w := work_ge ρ
  have one : ∀ y, Law.Calls (fun _ => true) (call y : P Out) 1 := fun y => calls_one y
  have wk : ρ.n * 2 + (0 + (ρ.K * 16 + (2 + (0 + (ρ.K * (2 + ρ.n) + 0))))) ≤ work ρ := by unfold work; nlinarith
  cases x with
  | offer => rw [step]; exact kc_ite (kc_then (kc_offer hm) (by omega) fun _ => kc_pure _) (kc_pure _)
  | commit u salt =>
    rw [step]
    refine kc_ite (kc_then (kc_up (hm.close _ _ _)) (by omega) fun o => kc_elim (kc_pure _) fun a => ?_) (kc_pure _)
    exact kc_then (kc_modify _) (by omega) fun _ => kc_then (kc_offer hm) (by omega) fun _ => kc_pure _
  | reveal u S cms sealed hds ctx M =>
    rw [step]
    split
    · refine kc_ite (kc_ite ?_ (kc_pure _)) (kc_pure _)
      refine kc_then (kc_onF hm (calls_digest one _ _)) (by omega) fun _ => kc_then (kc_look hm _) (by omega) fun _ => kc_ite ?_ (kc_pure _)
      exact kc_then (kc_up (hm.shown _)) (by omega) fun _ => kc_then (kc_modify _) (by omega) fun _ => kc_pure _
    · exact kc_pure _
  | sign u sd =>
    rw [step]
    split
    · refine kc_ite (KC.mono ?_ wk) (kc_pure _)
      refine kc_bind (kc_each fun _ => kc_ite (kc_look hm _) (kc_pure _)) fun _ => kc_ite ?_ (kc_pure _)
      refine kc_bind (kc_modify _) fun _ => kc_bind (kc_onF hm (calls_picks one ..)) fun _ => kc_ite ?_ (kc_pure _)
      refine kc_bind (kc_look hm _) fun _ => kc_bind (kc_up (calls_sample _)) fun _ => kc_bind (kc_each fun _ => ?_) fun _ => kc_pure _
      refine kc_elim (kc_pure _) fun _ => ?_
      apply kc_share hm
    · exact kc_pure _
omit hm in
theorem calls_drawn {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) :
    Law.Calls c (p.via fun z => (sample (ν z) : Prog Q R _)) n := by
  induction p with
  | ret a => trivial
  | draw p f ih => exact fun b _ => ih b
  | ask x f ih => exact fun b _ => ih b
theorem calls_answer (C' : PieceSet (Gs ρ W)) (x s) : Law.Calls c (answer C' m x s) (work ρ) := by
  have w := work_ge ρ
  cases x with
  | s x => exact Law.calls_map.2 (Law.calls_mono (hm.h x _) (by omega))
  | f y => exact Law.calls_map.2 (Law.calls_mono (hm.f y) (by omega))
  | request i l free x =>
    rw [answer]
    split
    · exact Law.calls_map.2 ((kc_step hm _ _ _ _ _ _ _ _).run _)
    · trivial
  | _ => exact Law.calls_map.2 (calls_drawn _ _)
theorem calls_final (weak sharp o s) : Law.Calls c (final m weak sharp o s) (work ρ) :=
  calls_ite trivial (calls_elim trivial fun _ => Law.calls_map.2 (Law.calls_mono
    ((kc_onF hm (calls_verdict (fun y => calls_one y) ..)).run _) ((show 14 ≤ 24 by omega).trans (work_ge ρ))))
omit hm in
theorem calls_start : Law.Calls c (start : Prog Q R (Dealt.Input (Gs ρ W) × _)) n := fun _ _ _ _ _ _ => trivial
omit hm in
theorem calls_begin : Law.Calls c (begin : Prog Q R (Dealt.Input (Gs ρ W) × _)) n := Law.calls_map.2 calls_start
omit hm in
theorem steps_of {I' α' : Type} (L : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output I' R' α')
    {c : Q' ⊕ L.Z → Bool} (first : ∀ i, Law.Calls c (L.first i) (work ρ)) (host : ∀ x s, Law.Calls c (L.host x s) (work ρ))
    (last : ∀ a s, Law.Calls c (L.last a s) (work ρ)) : L.Steps isOra c (fun _ => True) (work ρ) :=
  ⟨fun i => Law.calls_iff.1 (first i), fun x s _ _ => Law.calls_iff.1 (host x s), fun a s _ => last a s⟩
end Rime.BoundSessions.Share
