import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Mldsa87.Proof.Stamped.Plan
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {n k : ℕ}

theorem calls_then {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p k) (l : k ≤ n) (h' : ∀ a, Law.Calls c (f a) (n - k)) :
    Law.Calls c (p >>= f) n := calls_le h h' (by omega)
section Hash
variable {hash : Bytes → Prog Q R Out} {F : ℕ} (hh : ∀ y, Law.Calls c (hash y) F)
include hh
theorem calls_muOf (pk : PK) (msg : Bytes) : Law.Calls c (muOf hash pk msg) (2 * F) := by
  unfold muOf; exact calls_then (hh _) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_digest (pk : PK) (msg : Bytes) : Law.Calls c (digest hash pk msg) (2 * F) := by
  unfold digest; exact calls_then (hh _) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_recompute (pk : PK) (msg : Bytes) (s : Sig) : Law.Calls c (recompute hash pk msg s) (3 * F) := by
  unfold recompute; exact calls_then (calls_digest hh pk msg) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_verify (pk : PK) (msg : Bytes) (s : Sig) : Law.Calls c (verify hash pk msg s) (4 * F) := by
  unfold verify; exact calls_then (calls_recompute hh pk msg s) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_pointOf (pk : PK) (msg y : Bytes) : Law.Calls c (pointOf hash pk msg y) (7 * F) := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => trivial
  | some s => exact calls_then (calls_verify hh pk msg s) (by omega) fun _ => calls_then (calls_recompute hh pk msg s) (by omega) fun _ => calls_pure _
theorem calls_verdict {G : Setting} (T : Signer G) (cl : Win) (pk : PK) (l ctx M a b) :
    Law.Calls c (verdict T cl hash pk l ctx M a b) (14 * F) := by
  unfold verdict; exact calls_then (calls_pointOf hh _ _ _) (by omega) fun _ => calls_then (calls_pointOf hh _ _ _) (by omega) fun _ => calls_pure _
theorem calls_pick (filt : ℕ) (x : Bytes) : Law.Calls c (pick hash filt x) (2 * F) := by
  unfold pick
  exact calls_then (Law.calls_map.2 (hh _)) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_picks (A : Mat) (total : Wh ρ) (mu : Dig) (d y) : Law.Calls c (picks hash A total mu d y) (ρ.K * (2 * F)) :=
  calls_each fun _ => calls_pick hh ..
end Hash
theorem calls_serve {p : Prog Q' R' α} {h : (x : Q') → σ → Prog Q R (R' x × σ)} {F : ℕ} (hp : Law.Calls (fun _ => true) p n)
    (hh : ∀ x s, Law.Calls c (h x s) F) (s : σ) : Law.Calls c (p.serve h s) (n * F) := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih =>
    have l := hp.1; simp only [Bool.toNat_true] at l
    refine calls_le (p := h x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) ?_
    simp only [Bool.toNat_true]
    rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left F l)]
theorem calls_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Law.Calls c p n) (h' : ∀ b, Law.Calls c (f b) n) :
    Law.Calls c (o.elim p f) n := by cases o <;> [exact h; exact h' _]
theorem calls_sub {c' : Q → Bool} (hc : ∀ x, c' x → c x) {p : Prog Q R α} (h : Law.Calls c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have l : (c' x).toNat ≤ (c x).toNat := by cases e : c' x <;> simp [*, hc x]
    exact ⟨l.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem work_ge (ρ : Row) : 2 * ρ.n + 28 + 8 * ρ.K + ρ.K * (2 + ρ.n) ≤ work ρ := by
  have : (2 * ρ.n + 28) * (ρ.K + 1) ≤ work ρ := Nat.mul_le_mul_left _ (by omega)
  nlinarith

section Low
variable {low : (z : Low ρ W) → Prog Q R z.Ans} (hl : ∀ z, Law.Calls c (low z) 1)
include hl
theorem calls_reads (split act : Bool) (b : Book ρ W) (x : Pt ρ W) : Law.Calls c (reads low split act b x) 2 := by
  cases x <;> simp only [reads] <;> try exact Law.calls_mono (hl _) (by omega)
  · exact calls_elim (calls_then (hl _) (by omega) fun _ => by split_ifs; exacts [Law.calls_map.2 (Law.calls_mono (hl _) (by omega)), calls_pure _]) fun _ => calls_pure _
  · exact calls_elim (Law.calls_mono (hl _) (by omega)) fun _ => calls_pure _
  all_goals exact calls_elim (Law.calls_mono (hl _) (by omega)) fun _ => Law.calls_mono (hl _) (by omega)
theorem calls_hashes (act named : Bool) (b : Book ρ W) (y : Bytes) : Law.Calls c (hashes low act named b y) 2 := by
  unfold hashes
  refine calls_elim (Law.calls_mono (hl _) (by omega)) fun _ => calls_then (hl _) (by omega) fun _ => ?_
  split_ifs; exacts [Law.calls_map.2 (hl _), calls_pure _]
theorem calls_slots (b : Book ρ W) (gid : Dig) (i : Fin ρ.n) (a : Tok ρ W) (cms : Fin ρ.n → Dig) :
    Law.Calls c (slots low b gid i a cms) ρ.n := by
  refine Law.calls_mono (calls_each (n := 1) fun j => ?_) (by omega)
  split_ifs; exacts [calls_pure _, calls_elim (Law.calls_map.2 (hl _)) fun _ => calls_pure _, calls_pure _]
theorem calls_planning {f : Book ρ W → Bytes → Prog Q R Out} (hf : ∀ b y, Law.Calls c (f b y) 2) (g i a c' K) :
    Law.Calls c (planning low f g i a c' K) (ρ.n + 3) := by
  unfold planning
  split_ifs
  · exact calls_then (hf _ _) (by omega) fun _ => calls_then (calls_slots hl ..) (by omega) fun _ =>
      calls_then (hl _) (by omega) fun _ => calls_pure _
  · exact calls_pure _
end Low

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
theorem kc_get : KC c (get : KS ρ W R (Kept ρ W)) 0 := ⟨fun _ => trivial⟩
theorem kc_up {p : Prog Q R α} (h : Law.Calls c p n) : KC c (up p : KS ρ W R α) n := ⟨fun _ => Law.calls_map.2 h⟩
theorem kc_ite {p p' : KS ρ W R α} {b : Prop} [Decidable b] (h : KC c p n) (h' : KC c p' n) : KC c (if b then p else p') n := by
  split_ifs <;> assumption
theorem kc_dite {b : Prop} [Decidable b] {p : b → KS ρ W R α} {p' : ¬ b → KS ρ W R α} (h : ∀ x, KC c (p x) n)
    (h' : ∀ x, KC c (p' x) n) : KC c (dite b p p') n := by
  split_ifs <;> [exact h _; exact h' _]
theorem kc_elim {o : Option β} {p : KS ρ W R α} {f : β → KS ρ W R α} (h : KC c p n) (h' : ∀ b, KC c (f b) n) :
    KC c (o.elim p f) n := by cases o <;> [exact h; exact h' _]
theorem kc_each {j : ℕ} {f : Fin j → KS ρ W R α} (h : ∀ i, KC c (f i) n) : KC c (each j f) (j * n) := by
  induction j with
  | zero => exact kc_pure _
  | succ j ih => exact (kc_bind (h 0) fun _ => kc_bind (k := 0) (ih fun i => h i.succ) fun _ => kc_pure _).mono (by ring_nf; omega)
structure Sim.Few (m : Sim ρ W R) (c : Q → Bool) : Prop where
  h : ∀ b x, Law.Calls c (m.h b x) 2
  f : ∀ b y, Law.Calls c (m.f b y) 2
  close : ∀ st n, Law.Calls c (m.close st n) 1
  plan : ∀ g i a c' K, Law.Calls c (m.plan g i a c' K) (ρ.n + 3)
  shown : ∀ st a b, Law.Calls c (m.shown st a b) 1
  mask : ∀ i S a lab v K, Law.Calls c (m.mask i S a lab v K) ρ.n
variable {m : Sim ρ W R} (hm : m.Few c)
include hm
theorem kc_look (x : Pt ρ W) : KC c (look m x) 2 := ⟨fun _ => Law.calls_map.2 (hm.h _ x)⟩
theorem kc_onF {p : P α} (h : Law.Calls (fun _ => true) p n) : KC c (onF m p) (n * 2) :=
  ⟨calls_serve h fun y _ => Law.calls_map.2 (hm.f _ y)⟩
theorem kc_offer : KC c (offer m) 2 := by
  unfold offer; exact kc_then (k := 0) (kc_up (calls_sample _)) (by omega) fun _ => kc_look hm _
theorem kc_share (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (a : Tok ρ W) (ct X : Dig)
    (u : Fin 64 → B 8) (j : Fin ρ.K) (d : Digits ρ) (ch : Challenge) : KC c (share m i E k a ct X u j d ch) (2 + ρ.n) := by
  rw [share]
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact kc_pure _
  · refine kc_bind (kc_look hm _) fun lab => ?_
    exact kc_map some ⟨hm.mask i a.S (ct, j) lab _⟩
theorem kc_answers (g i E k a total D mu ct d) :
    KC c (answers m g i E k a total D mu ct d) (6 * ρ.K + 2 + ρ.K * (2 + ρ.n)) := by
  unfold answers
  refine kc_then (kc_each fun _ => kc_look hm _) (by omega) fun _ =>
    kc_then (kc_onF hm (calls_picks (fun y => calls_one y) ..)) (by omega) fun _ => ?_
  refine kc_then (kc_look hm _) (by omega) fun _ => kc_then (k := 0) (kc_up (calls_sample _)) (by omega) fun _ =>
    kc_then (kc_each (n := 2 + ρ.n) fun _ => kc_elim (kc_pure _) fun _ => ?_) (by omega) fun _ => kc_pure _
  apply kc_share hm
theorem kc_step (g i E k room n x l) : KC c (step m g i E k room n x l) (work ρ) := by
  have w := work_ge ρ
  cases x with
  | offer => rw [step]; exact kc_ite (kc_then (kc_offer hm) (by omega) fun _ => kc_pure _) (kc_pure _)
  | commit u salt S =>
    rw [step]
    refine kc_dite (fun _ => kc_then (k := 0) (kc_up (calls_sample _)) (by omega) fun o => kc_elim (kc_pure _) fun a => ?_) fun _ => kc_pure _
    exact kc_then (kc_up (hm.close _ _)) (by omega) fun _ => kc_then (kc_modify _) (by omega) fun _ =>
      kc_then (kc_offer hm) (by omega) fun _ => kc_pure _
  | bind u cms total =>
    rw [step]
    split
    · refine kc_ite (kc_ite ?_ (kc_pure _)) (kc_pure _)
      exact kc_then ⟨fun K => hm.plan _ _ _ _ K⟩ (by omega) fun _ => kc_then kc_get (by omega) fun _ =>
        kc_then (kc_up (hm.shown _ _ _)) (by omega) fun _ => kc_then (kc_modify _) (by omega) fun _ => kc_pure _
    · exact kc_pure _
  | sign u sd ctr ctx M =>
    rw [step]
    split
    · refine kc_ite ?_ (kc_pure _)
      refine kc_then (kc_each fun _ => kc_ite (kc_look hm _) (kc_pure _)) (by omega) fun _ => kc_ite ?_ (kc_pure _)
      refine kc_then (kc_look hm _) (by omega) fun _ => kc_then (kc_onF hm (calls_muOf (fun y => calls_one y) ..)) (by omega) fun _ =>
        kc_then (kc_look hm _) (by omega) fun _ => kc_then (kc_modify _) (by omega) fun _ => kc_ite ?_ (kc_pure _)
      refine kc_then (kc_each fun _ => kc_look hm _) (by omega) fun _ => kc_ite ?_ (kc_pure _)
      refine kc_then (k := 0) (kc_up (calls_sample _)) (by omega) fun _ => kc_ite (kc_pure _) ?_
      exact kc_then (kc_answers hm ..) (by omega) fun _ => kc_pure _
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
  | s x => exact Law.calls_map.2 (Law.calls_mono (hm.h _ x) (by omega))
  | f y => exact Law.calls_map.2 (Law.calls_mono (hm.f _ y) (by omega))
  | request i l free x =>
    rw [answer]
    split
    · exact Law.calls_map.2 ((kc_step hm _ _ _ _ _ _ _ _).run _)
    · trivial
  | _ => exact Law.calls_map.2 (calls_drawn _ _)
theorem calls_final (sharp o s) : Law.Calls c (final m sharp o s) (work ρ) :=
  calls_ite trivial (calls_elim trivial fun _ => Law.calls_map.2 (Law.calls_mono
    ((kc_onF hm (calls_verdict (fun y => calls_one y) ..)).run _) (by have := work_ge ρ; omega)))
omit hm in
theorem calls_inner {c : Low ρ W → Bool} (i S a lab v K) : Law.Calls c (inner (ρ := ρ) (W := W) i S a lab v K) ρ.n :=
  Law.calls_map.2 (Law.calls_mono (calls_each (n := 1) fun _ => calls_ite (calls_one _) (calls_pure _)) (by omega))
omit hm in
theorem calls_summed (i S a lab v K) : Law.Calls c (summed (ρ := ρ) (W := W) (R := R) i S a lab v K) n :=
  Law.calls_map.2 (calls_ite (calls_pure _) (calls_sample _))
omit hm in
theorem few_moved {c : Low ρ W → Bool} (split : Bool) : (moved (ρ := ρ) (W := W) split).Few c :=
  ⟨fun _ _ => calls_reads calls_one .., fun _ _ => Law.calls_mono (calls_one _) (by omega), fun _ _ => Law.calls_map.2 (calls_one _),
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, calls_inner⟩
omit hm in
theorem few_phase {c : Low ρ W → Bool} {μ : Masking ρ W} (h : ∀ i S a lab v K, Law.Calls c (μ i S a lab v K) ρ.n) (act named : Bool) :
    (phase μ act named).Few c where
  h b x := calls_reads calls_one true act b x
  f b y := calls_hashes calls_one act named b y
  close := (few_moved (ρ := ρ) (W := W) true).close
  plan g i a c' K := calls_planning calls_one (calls_hashes calls_one act named) g i a c' K
  shown := (few_moved (ρ := ρ) (W := W) true).shown
  mask := h
omit hm in
theorem calls_start : Law.Calls c (start : Prog Q R (Dealt.Input (Gs ρ W) × _)) n := fun _ _ _ _ _ _ => trivial
omit hm in
theorem calls_begin : Law.Calls c (begin : Prog Q R (Dealt.Input (Gs ρ W) × _)) n := Law.calls_map.2 calls_start
omit hm in
theorem steps_of {I' α' : Type} (L : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output I' R' α')
    {c : Q' ⊕ L.Z → Bool} (first : ∀ i, Law.Calls c (L.first i) (work ρ)) (host : ∀ x s, Law.Calls c (L.host x s) (work ρ))
    (last : ∀ a s, Law.Calls c (L.last a s) (work ρ)) : L.Steps isOra c (fun _ => True) (work ρ) :=
  ⟨fun i => Law.calls_iff.1 (first i), fun x s _ _ => Law.calls_iff.1 (host x s), fun a s _ => last a s⟩
end Rime.Mldsa87.Share
