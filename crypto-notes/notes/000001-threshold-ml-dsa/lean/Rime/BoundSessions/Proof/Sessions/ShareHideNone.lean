import Rime.BoundSessions.Proof.Sessions.ShareCount
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool}
theorem none_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) 0 := calls_add (m := 0) h h'
theorem none_serve (p : Prog Q' R' α) {h : (x : Q') → σ → Prog Q R (R' x × σ)} (hh : ∀ x s, Law.Calls c (h x s) 0) (s : σ) :
    Law.Calls c (p.serve h s) 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw p f ih => exact fun b _ => ih b s
  | ask x f ih => exact none_bind (p := h x s) (hh x s) fun r => ih r.1 r.2
theorem k0_bind {p : KS ρ W R α} {f : α → KS ρ W R β} (h : KC c p 0) (h' : ∀ a, KC c (f a) 0) : KC c (p >>= f) 0 := kc_bind h h'
theorem k0_each {j : ℕ} {f : Fin j → KS ρ W R α} (h : ∀ i, KC c (f i) 0) : KC c (each j f) 0 := kc_each h
structure Sim.None (m : Sim ρ W R) (c : Q → Bool) : Prop where
  h : ∀ x K, Law.Calls c (m.h x K) 0
  f : ∀ y, Law.Calls c (m.f y) 0
  close : ∀ A st n, Law.Calls c (m.close A st n) 0
  shown : ∀ a, Law.Calls c (m.shown a) 0
  mask : ∀ i S a lab v K, Law.Calls c (m.mask i S a lab v K) 0
variable {m : Sim ρ W R} (hm : m.None c)
include hm
theorem k0_look (x : Pt ρ W) : KC c (look m x) 0 := ⟨fun K => Law.calls_map.2 (hm.h x K)⟩
theorem k0_onF (p : P α) : KC c (onF m p) 0 := ⟨none_serve p fun y _ => Law.calls_map.2 (hm.f y)⟩
theorem k0_offer : KC c (offer m) 0 := by unfold offer; exact k0_bind (kc_up (calls_sample _)) fun _ => k0_look hm _
theorem k0_share (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (x : Masked.Session ρ W) (a : Tok ρ) (X : Dig)
    (u : Fin 64 → B 8) (j : Fin ρ.K) (ch : Challenge) : KC c (share m i E k x a X u j ch) 0 := by
  rw [share]
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact kc_pure _
  · refine k0_bind (k0_look hm _) fun lab => ?_
    generalize modq (a.x j).1 + _ + _ = v
    exact kc_map some ⟨hm.mask i x.S (x.ssid, j) lab v⟩
theorem k0_step (g i E k room n x l) : KC c (step m g i E k room n x l) 0 := by
  cases x with
  | offer => rw [step]; exact kc_ite (k0_bind (k0_offer hm) fun _ => kc_pure _) (kc_pure _)
  | commit u salt =>
    rw [step]
    refine kc_ite (k0_bind (kc_up (hm.close _ _ _)) fun o => kc_elim (kc_pure _) fun a => ?_) (kc_pure _)
    exact k0_bind (kc_modify _) fun _ => k0_bind (k0_offer hm) fun _ => kc_pure _
  | reveal u S cms sealed hds ctx M =>
    rw [step]
    split
    · refine kc_ite (kc_ite ?_ (kc_pure _)) (kc_pure _)
      refine k0_bind (k0_onF hm _) fun _ => k0_bind (k0_look hm _) fun _ => kc_ite ?_ (kc_pure _)
      exact k0_bind (kc_up (hm.shown _)) fun _ => k0_bind (kc_modify _) fun _ => kc_pure _
    · exact kc_pure _
  | sign u sd =>
    rw [step]
    split
    · refine kc_ite ?_ (kc_pure _)
      refine k0_bind (k0_each fun _ => kc_ite (k0_look hm _) (kc_pure _)) fun _ => kc_ite ?_ (kc_pure _)
      refine k0_bind (kc_modify _) fun _ => k0_bind (k0_onF hm _) fun _ => kc_ite ?_ (kc_pure _)
      refine k0_bind (k0_look hm _) fun _ => k0_bind (kc_up (calls_sample _)) fun _ => k0_bind (k0_each fun _ => ?_) fun _ => kc_pure _
      refine kc_elim (kc_pure _) fun _ => ?_
      apply k0_share hm
    · exact kc_pure _
theorem none_answer (C' : PieceSet (Gs ρ W)) (x s) : Law.Calls c (answer C' m x s) 0 := by
  cases x with
  | s x => exact Law.calls_map.2 (hm.h x _)
  | f y => exact Law.calls_map.2 (hm.f y)
  | request i l free x =>
    rw [answer]
    split
    · exact Law.calls_map.2 ((k0_step hm _ _ _ _ _ _ _ _).run _)
    · trivial
  | _ => exact Law.calls_map.2 (calls_drawn _ _)
theorem none_play (C' : PieceSet (Gs ρ W)) (weak sharp) (B : Player ρ W) :
    Law.Calls c (play begin (answer C' m) (final m weak sharp) B) 0 :=
  none_bind calls_begin fun _ => none_bind (none_serve _ (none_answer hm C') _) fun _ =>
    calls_ite trivial (calls_elim trivial fun _ => Law.calls_map.2 ((k0_onF hm _).run _))
end Rime.BoundSessions.Share
