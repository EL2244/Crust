import Sylvanite.Proof.Math.Quantum.PrfGuessInv
import Sylvanite.Proof.Math.Quantum.PrfExp
import Sylvanite.Proof.Math.Quantum.VeilStop
/-! Invariants and call counts of the adversary joined with the server. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}

section Generic
variable {X τ : Type} {RX : X → Type}

theorem cost_stopAt' (v : X → ℕ) {w : X → ℕ} {c : Comp X RX α} {n} (h : c.Cost w n) (k) :
    (stopAt v c k).Cost w n := by
  induction h generalizing k with
  | pure a n => exact .pure _ _
  | sample p f n _ ih => exact .sample _ _ _ fun b => ih b k
  | query x f n _ ih =>
    unfold stopAt
    split_ifs
    · exact .query _ _ _ fun r => ih r k
    · cases k with
      | zero => exact .pure _ _
      | succ k => exact .query _ _ _ fun r => ih r k

theorem hoare_stopAt {N : ∀ x, τ → RX x → τ → Prop} {C : X → τ → Prop} (v : X → ℕ)
    {c : Comp X RX α} {t P} (h : Hoare N C c t P) (k) :
    Hoare N C (stopAt v c k) t fun o t' => ∀ x, o = some x → C x t' := by
  induction c generalizing k t with
  | pure a => exact fun _ e => nomatch e
  | sample p f ih => exact fun b => ih b (h b) k
  | query x f ih =>
    unfold stopAt
    split_ifs
    · exact ⟨h.1, fun r t' e => ih r (h.2 r t' e) k⟩
    · cases k with
      | zero => rintro _ ⟨⟩; exact h.1
      | succ k => exact ⟨h.1, fun r t' e => ih r (h.2 r t' e) k⟩

theorem hoare_always {B σ : Type} [Fintype B] {N : ∀ x, τ → RX x → τ → Prop} {C : X → τ → Prop}
    {h : ∀ x, σ → KProg B (RX x × σ)} (π : σ → τ)
    (hh : ∀ x s ψ, Always (h x s) (fun o _ => N x (π s) o.1 (π o.2)) ψ) {c : Comp X RX α} {s P}
    (hc : Hoare N C c (π s) P) (ψ) : Always (c.sim h s) (fun o _ => P o.1 (π o.2)) ψ := by
  induction c generalizing s ψ with
  | pure a => exact hc
  | sample p f ih => exact fun b _ => ih b (hc b) ψ
  | query x f ih => exact (always_bind ..).2 ((hh x s ψ).mono fun o φ e => ih o.1 (hc.2 _ _ e) φ)
end Generic

variable (i : Fin u) (η : Grp S u → S.H.RT)

def NextW : ∀ x : WX S u RR M, Asked S → WXR x → Asked S → Prop
  | .srv q, ρ, r, ρ' => Next i η q ρ r ρ'
  | _, ρ, _, ρ' => ρ' = ρ

def AtW (n : ℕ) : WX S u RR M → Asked S → Prop
  | .act _, _ => True
  | .qry s _, ρ => Held i η n s ρ
  | .ask s _, ρ => Held i η n s ρ
  | .srv q, ρ => AtCall i η n q ρ

variable {i η}

theorem AtCall.mono {n m} (hm : n ≤ m) (q : IQ S u) (ρ) (h : AtCall i η n q ρ) :
    AtCall i η m q ρ := by
  cases q <;> first | trivial | exact Held.mono h hm | exact ⟨h.1.mono hm, h.2⟩

theorem hoare_srv {n β} {c : IM S u β} {ρ P} (h : Ho i η n c ρ P) :
    Hoare (NextW i η) (AtW i η n) (c.subst fun y => wcall (RR := RR) (M := M) (.srv y)) ρ P := by
  induction c generalizing ρ with
  | pure a => exact h
  | sample p f ih => exact fun b => ih b (h b)
  | query x f ih => exact ⟨h.1, fun r t' e => ih r (h.2 r t' e)⟩

/-- Blind evaluations. -/
abbrev wEv : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → ℕ := weight 0 (Sum.elim (fun _ => 0) PQ.wE)

theorem hoare_wired (K : Keys S u) {B : Adv S u RR M α} {qE} (hB : B.Cost wEv qE) {n N s ρ}
    (h : Held i η n s ρ) (hN : n + qE * S.P.nMain ≤ N) :
    Hoare (NextW i η) (AtW i η N) ((cut i B).sim (wire K) s) ρ fun _ _ => True := by
  induction hB generalizing n s ρ with
  | pure a m => trivial
  | sample p f m _ ih => exact fun b => ih b h hN
  | query x f m _ ih =>
    have hn : n ≤ N := by omega
    have srv : ∀ (q : PQ S u) (f : PR S u q → Adv S u RR M Unit), q ≠ .corrupt i →
        n + (q.wE + m) * S.P.nMain ≤ N →
        (∀ r {n s ρ}, Held i η n s ρ → n + m * S.P.nMain ≤ N →
          Hoare (NextW i η) (AtW i η N) ((f r).sim (wire K) s) ρ fun _ _ => True) →
        Hoare (NextW i η) (AtW i η N) ((Comp.query (.inr (.inr q)) f : Adv S u RR M Unit).sim
          (wire K) s) ρ fun _ _ => True := fun q f hq hN ih => by
      rw [Nat.add_mul] at hN
      exact (hoare_srv ((ho_server K hq h).mono (AtCall.mono (by omega)) fun _ _ h => h)).bind
        fun o ρ' h' => ih o.1 h' (by omega)
    rcases x with (I | q) | q | (_ | _ | j)
    · exact ⟨trivial, by rintro r _ rfl; exact ih r h (by simpa [weight] using hN)⟩
    · exact ⟨h.mono hn, by rintro r _ rfl; exact ih r h (by simpa [weight] using hN)⟩
    · exact ⟨h.mono hn, by rintro r _ rfl; exact ih r h (by simpa [weight] using hN)⟩
    · exact srv _ _ (by simp) hN ih
    · exact srv _ _ (by simp) hN ih
    · unfold cut
      split_ifs with e
      · trivial
      · exact srv _ _ (by simpa using e) hN ih

theorem cost_cut' {w} {B : Adv S u RR M α} {n} (h : B.Cost w n) : (cut i B).Cost w n := by
  induction h with
  | pure a n => exact .pure _ _
  | sample p f n _ ih => exact .sample _ _ _ ih
  | query x f n _ ih =>
    rcases x with o | q | (_ | _ | j)
    all_goals try exact .query _ _ _ ih
    unfold cut
    split_ifs
    · exact .pure _ _
    · exact .query _ _ _ ih

section
variable {w : IQ S u → ℕ} {a b : ℕ} (h0 : ∀ j q, w (.sym j q) = 0) (h1 : ∀ x c, w (.unveil x c) = 0)
include h0

theorem cost_chunks' (s : St S u) (x : Sess S u) : (chunks s x).Cost w 0 := by
  unfold chunks
  split_ifs
  · refine ((cost_forFin (m := 0) fun j => ?_).map _).mono (by simp)
    unfold symM
    split_ifs
    · exact .pure _ _
    · exact ((Cost.ask _).mono (h0 ..).le).map _
  · exact .pure _ _

include h1
theorem cost_settle' (s : St S u) : (settle s).Cost w 0 := by
  classical
  have : ∀ l : List (Sess S u), (l.forM fun x => do call (.unveil x (← chunks s x)) :
      IM S u PUnit).Cost w 0 := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons x l ih => exact ((cost_chunks' h0 s x).bind (m := 0) fun c =>
        (Cost.ask (IQ.unveil x c)).mono (h1 ..).le).bind fun _ => ih
  exact (this _).bind fun _ => .pure _ 0

theorem cost_server' (h2 : ∀ g a, w (.reveal g a) = 0) (h3 : ∀ p, w (.out p) = 0)
    (ha : ∀ g, w (.ht g) ≤ a) (hb : ∀ s x c, w (.hc s x c) ≤ b) (hb' : ∀ s x, w (.hide s x) ≤ b)
    (K : Keys S u) (q : PQ S u) (s) :
    (server K q s).Cost w (match q with | .eval .. => a + b | .value .. => a | _ => 0) := by
  have rv : ∀ g h μ γ l (s : St S u), (reveals g h μ γ l s).Cost w 0 := fun g h μ γ l s => by
    induction l generalizing s with
    | nil => exact .pure _ _
    | cons j l ih =>
      unfold reveals
      split_ifs
      · exact ih _
      · exact ((Cost.ask _).mono (h0 ..).le).bind (m := 0) fun _ => ih _
      · exact ((Cost.ask _).mono (h0 ..).le).bind (m := 0) fun _ =>
          ((Cost.ask _).mono (h2 ..).le).bind (m := 0) fun _ => ih _
  rcases q with ⟨j, t, ct, x⟩ | ⟨j, t, x⟩ | j
  · refine ((Cost.ask _).mono (ha _)).bind fun r => ?_
    split
    swap; · exact .pure _ _
    split_ifs
    rotate_left 2
    · exact .pure _ _
    all_goals
      split
      · exact .pure _ _
      refine ((rv ..).bind (m := b) fun s₁ => ((cost_settle' h0 h1 _).bind (m := b)
        fun s₂ => ?_).mono (by simp)).mono (by simp)
    · exact .pure _ _
    dsimp only
    split_ifs
    · exact (((Cost.ask _).mono (hb' ..)).map _).bind (m := 0) fun _ => .pure _ _
    · exact ((cost_chunks' h0 _ _).bind (m := b) fun c =>
        (((Cost.ask _).mono (hb ..)).map _).bind (m := 0) fun _ => .pure _ _).mono (by simp)
  · refine ((Cost.ask _).mono (ha _)).bind (m := 0) fun r => ?_
    split
    · exact ((Cost.ask _).mono (h3 _).le).map _
    · exact .pure _ _
  · exact (cost_settle' h0 h1 _).map _
end

/-- Reads of the tag hashes. -/
def wη : WX S u RR M → ℕ
  | .qry .. | .ask .. | .srv (.ht _) => 1
  | _ => 0

/-- Calls that can add an entry of the check hash, now or when it is unveiled. -/
def wS : WX S u RR M → ℕ
  | .qry .. | .ask .. | .srv (.hc ..) | .srv (.hide ..) => 1
  | _ => 0

def PQ.wV : PQ S u → ℕ | .value .. => 1 | _ => 0

/-- `T` hash queries, `qE` blind and `qV` direct evaluations. -/
structure Bounded (B : Adv S u RR M α) (T qE qV : ℕ) : Prop where
  hash : B.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T
  eval : B.Cost wEv qE
  value : B.Cost (weight 0 (Sum.elim (fun _ => 0) PQ.wV)) qV

variable (K : Keys S u) {B : Adv S u RR M α} {T qE qV : ℕ}

theorem cost_η (h : Bounded B T qE qV) : (wired K (cut i B)).Cost wη (T + qE + qV) := by
  refine Cost.sim ?_ (cost_cut' ((h.hash.add h.eval).add h.value)) _
  rintro ((I | q) | q | q) s
  iterate 3 exact (Cost.ask _).map _
  refine (Cost.subst (w := fun y => wη (RR := RR) (M := M) (.srv y)) (fun _ => Cost.ask _)
    (cost_server' (a := 1) (b := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ K q s)).mono ?_
  iterate 7 (intros; rfl)
  cases q <;> simp [weight, PQ.wE, PQ.wV]

theorem cost_S (h : Bounded B T qE qV) : (wired K (cut i B)).Cost wS (T + qE) := by
  refine Cost.sim ?_ (cost_cut' (h.hash.add h.eval)) _
  rintro ((I | q) | q | q) s
  iterate 3 exact (Cost.ask _).map _
  refine (Cost.subst (w := fun y => wS (RR := RR) (M := M) (.srv y)) (fun _ => Cost.ask _)
    (cost_server' (a := 0) (b := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ K q s)).mono ?_
  iterate 7 (intros; rfl)
  cases q <;> simp [weight, PQ.wE]

end Sylvanite.Suite.QPrf
