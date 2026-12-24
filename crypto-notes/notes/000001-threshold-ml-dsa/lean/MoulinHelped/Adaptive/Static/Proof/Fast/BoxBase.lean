-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxBase`.
import Common.Hops.Proof.LawSim
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxPlan
open Common.Hop MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask)
open scoped ENNReal
variable {G : Setup} {α σ τ : Type}

abbrev Hosts (G : Setup) (σ : Type) := (x : Ask G) → σ → PMF (Option Vals × σ)
variable {P : Trail G → Ask G → Prop} {h : Hosts G σ} {h' : Hosts G τ} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_one (one : ∀ a s, fin a s ≤ 1) (A : Caller G α) (s : σ) : Hop.val h fin A s ≤ 1 :=
  val_le_falls (fun _ => 1) one (fun _ _ => (Up.mean_const _ _).le) A s
theorem val_family_eq (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (last : ∀ a l t, Inv l t → avg (K t) (fin a) = fin' a t)
    (keep : ∀ l t x, Inv l t → P l x → ∀ r ∈ (h' x t).support, Fits x r.1 ∧ Inv ((x, r.1.isSome) :: l) r.2)
    (step : ∀ l t x F, Inv l t → P l x → avg (K t) (fun s => avg (h x s) F) = avg (h' x t) fun r => avg (K r.2) fun s => F (r.1, s))
    (A : Caller G α) : ∀ l t, Ruled P A l → Inv l t → avg (K t) (Hop.val h fin A) = Hop.val h' fin' A t := by
  induction A with
  | ret a => intro l t _ i; simp only [funext (val_ret h fin a), val_ret]; exact last a l t i
  | draw q k ih =>
    intro l t R i; simp only [funext (val_draw h fin q k), val_draw]
    rw [Up.mean_comm]; exact Up.mean_congr _ fun b hb => ih b l t (R b hb) i
  | ask x k ih =>
    intro l t R i; simp only [funext (val_ask h fin x k), val_ask]
    rw [step l t x _ i R.1]
    exact Up.mean_congr _ fun r hr => ih r.1 _ r.2 (R.2 _ (keep l t x i R.1 r hr).1) (keep l t x i R.1 r hr).2
theorem val_family_le (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (Φ : τ → ℝ≥0∞) (Lost : τ → Prop) (one : ∀ a s, fin a s ≤ 1)
    (lost : (∀ a t, Lost t → 1 ≤ fin' a t) ∧ ∀ x t, Lost t → ∀ r ∈ (h' x t).support, Lost r.2)
    (last : ∀ a l t, Inv l t → avg (K t) (fin a) ≤ fin' a t + Φ t)
    (step : ∀ l t x (F : Option Vals × σ → ℝ≥0∞) (Ψ : Option Vals × τ → ℝ≥0∞), Inv l t → P l x → (∀ r, F r ≤ 1) →
      (∀ r, Lost r.2 → 1 ≤ Ψ r) → (∀ r t', Fits x r → Inv ((x, r.isSome) :: l) t' → avg (K t') (fun s => F (r, s)) ≤ Ψ (r, t') + Φ t') →
      avg (K t) (fun s => avg (h x s) F) ≤ avg (h' x t) Ψ + Φ t)
    (A : Caller G α) : ∀ l t, Ruled P A l → Inv l t → avg (K t) (Hop.val h fin A) ≤ Hop.val h' fin' A t + Φ t := by
  have high (A : Caller G α) : ∀ t, Lost t → 1 ≤ Hop.val h' fin' A t := by
    induction A with
    | ret a => intro t e; rw [val_ret]; exact lost.1 a t e
    | draw q k ih => intro t e; rw [val_draw]; exact (Up.mean_const q 1).ge.trans (Up.mean_mono _ fun b _ => ih b t e)
    | ask x k ih => intro t e; rw [val_ask]; exact (Up.mean_const _ 1).ge.trans (Up.mean_mono _ fun r hr => ih _ _ (lost.2 x t e r hr))
  induction A with
  | ret a => intro l t _ i; simp only [funext (val_ret h fin a), val_ret]; exact last a l t i
  | draw q k ih =>
    intro l t R i; simp only [funext (val_draw h fin q k), val_draw]
    rw [Up.mean_comm, ← Up.mean_const q (Φ t), ← Up.mean_add]; exact Up.mean_mono _ fun b hb => ih b l t (R b hb) i
  | ask x k ih =>
    intro l t R i; simp only [funext (val_ask h fin x k), val_ask]
    exact step l t x _ _ i R.1 (fun _ => val_le_one one ..) (fun r e => high _ _ e) fun r t' f i' => ih r _ t' (R.2 r f) i'
theorem val_family_pot (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (Φ : τ → ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1)
    (last : ∀ a l t, Inv l t → avg (K t) (fin a) ≤ Φ t)
    (step : ∀ l t x (F : Option Vals × σ → ℝ≥0∞), Inv l t → P l x → (∀ r, F r ≤ 1) →
      (∀ r t', Fits x r → Inv ((x, r.isSome) :: l) t' → avg (K t') (fun s => F (r, s)) ≤ Φ t') → avg (K t) (fun s => avg (h x s) F) ≤ Φ t)
    (A : Caller G α) : ∀ l t, Ruled P A l → Inv l t → avg (K t) (Hop.val h fin A) ≤ Φ t := by
  induction A with
  | ret a => intro l t _ i; simp only [funext (val_ret h fin a)]; exact last a l t i
  | draw q k ih =>
    intro l t R i; simp only [funext (val_draw h fin q k)]
    rw [Up.mean_comm]; exact Up.mean_le _ fun b hb => ih b l t (R b hb) i
  | ask x k ih =>
    intro l t R i; simp only [funext (val_ask h fin x k)]
    exact step l t x _ i R.1 (fun _ => val_le_one one ..) fun r t' f i' => ih r _ t' (R.2 r f) i'
theorem mean_shift {N : Type} [Fintype N] [AddCommGroup N] (s : N → N) (hs : ∀ n m, s (n + s m) = s n) (g : N → ℝ≥0∞) :
    avg (unif N) (fun n => g (n + s n)) = avg (unif N) g := by
  have inj : Injective fun n => n + s n := fun n m e => by
    have e1 : s n = s m := by rw [← hs n n, ← hs m m]; exact congrArg s e
    have e' : n + s n = m + s m := e
    rw [e1] at e'; exact add_right_cancel e'
  exact Up.mean_unif_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)) g
theorem mean_resample {N S : Type} [Fintype N] [AddCommGroup N] [Fintype S] [AddCommGroup S] (φ : N → S) (T : S → N → N)
    (hT : ∀ δ n m, T δ (n + T δ m) = T δ n) (g : S → N → ℝ≥0∞) (hg : ∀ δ n, g (φ (n + T δ n)) (n + T δ n) = g (φ n + δ) n) :
    avg (unif N) (fun n => g (φ n) n) = avg (unif S) fun u => avg (unif N) (g u) := by
  rw [← Up.mean_const (unif S) (avg (unif N) _), Up.mean_comm (unif S) (unif N) g,
    Up.mean_congr (unif S) fun δ _ => (mean_shift (T δ) (hT δ) fun n => g (φ n) n).symm, Up.mean_comm]
  exact Up.mean_congr _ fun n _ => by simp only [hg]; exact Up.mean_unif_add' (φ n) fun u => g u n

variable {l : Trail G} {c x y : Call G} {b : Box G}
def Good : Trail G → Prop | [] => True | e :: l => Ok l e.1 ∧ Good l
def Sent (l : Trail G) (j : Party G) (d : Transcript G) : Prop := ∃ c : Call G, (.inr c, true) ∈ l ∧ c.seat = j ∧ c.dg = d
def Whole (l : Trail G) (d : Transcript G) : Prop := ∀ j ∈ honest d, Sent l j d
def Marked (l : Trail G) (b : Box G) : Prop := ∀ j d, (b.marks j d).isSome ↔ Sent l j d
theorem Sent.cons {j d} (e) (s : Sent l j d) : Sent (e :: l) j d := s.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
theorem sent_cons {j d} {r : Bool} : Sent ((.inr c, r) :: l) j d ↔ r ∧ c.seat = j ∧ c.dg = d ∨ Sent l j d := by
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => h.elim (fun ⟨e, h⟩ => ⟨c, by subst e; exact List.mem_cons_self, h⟩) (·.cons _)⟩
  rcases List.mem_cons.1 hx with h | h
  · cases h; exact .inl ⟨rfl, e⟩
  · exact .inr ⟨x, h, e⟩
theorem sent_open {j d no r} : Sent ((.inl no, r) :: l) j d ↔ Sent l j d :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, (List.mem_cons.1 hx).resolve_left nofun, e⟩, (·.cons _)⟩
theorem Good.ok (g : Good l) {z r} (h : (z, r) ∈ l) : ∃ l', l' <:+ l ∧ Ok l' z := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨l, List.suffix_cons _ _, g.1⟩
    · exact (ih g.2 h).imp fun _ h => ⟨h.1.trans (List.suffix_cons _ _), h.2⟩
theorem Good.formed (g : Good l) {r} (h : (.inr x, r) ∈ l) : x.Formed := let ⟨_, _, o⟩ := g.ok h; o.1
theorem Good.follows (g : Good l) {r} (h : (.inr x, r) ∈ l) (k : 0 < stage x.step) : ∃ y, (.inr y, true) ∈ l ∧ x.Follows y :=
  let ⟨_, s, o⟩ := g.ok h; (o.2.2.2 k).imp fun _ h => ⟨s.subset h.1, h.2⟩
theorem Good.lt (g : Good l) {r} (h : (.inr x, r) ∈ l) : x.no < G.maxRuns := by
  obtain ⟨_, s, o⟩ := g.ok h
  obtain ⟨y, hy⟩ := o.2.1
  obtain ⟨_, -, o'⟩ := g.ok (s.subset hy)
  exact o'.1
theorem Good.pair (g : Good l) {r r'} (h : (.inr x, r) ∈ l) (h' : (.inr y, r') ∈ l) : x = y ∧ r = r' ∨ x.Beside y ∨ y.Beside x := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    rcases List.mem_cons.1 h with e1 | h1 <;> rcases List.mem_cons.1 h' with e2 | h2
    · cases e1.trans e2.symm; exact .inl ⟨rfl, rfl⟩
    · subst e1; exact .inr (.inl (g.1.2.2.1 y r' h2))
    · subst e2; exact .inr (.inr (g.1.2.2.1 x r h1))
    · exact ih g.2 h1 h2
theorem Good.same (g : Good l) {r r'} (h : (.inr x, r) ∈ l) (h' : (.inr y, r') ∈ l) (e : x.dg = y.dg) : x.no = y.no ∧ x.step = y.step := by
  rcases g.pair h h' with ⟨rfl, -⟩ | B | B
  exacts [⟨rfl, rfl⟩, ⟨(B.same e.symm).1.symm, (B.same e.symm).2.symm⟩, B.same e]
theorem Good.batch (g : Good l) {r r'} (h : (.inr x, r) ∈ l) (h' : (.inr y, r') ∈ l) (e : x.no = y.no) : x.dg.task = y.dg.task ∧ x.hot = y.hot := by
  rcases g.pair h h' with ⟨rfl, -⟩ | B | B
  exacts [⟨rfl, rfl⟩, ⟨(B.batch e.symm).1.symm, (B.batch e.symm).2.symm⟩, B.batch e]
theorem Call.Beside.once (B : c.Beside x) (no : x.no = c.no) (seat : x.seat = c.seat) (st : stage c.step ≤ stage x.step) {τ}
    (h : τ ∈ x.ts) (h' : τ ∈ c.ts) : False := by
  have := B.chain no seat
  split_ifs at this
  exacts [by omega, this h h']
theorem Good.once (g : Good l) {r r'} (h : (.inr x, r) ∈ l) (h' : (.inr y, r') ∈ l) (no : x.no = y.no) (seat : x.seat = y.seat)
    (st : stage x.step = stage y.step) {τ} (hx : τ ∈ x.ts) (hy : τ ∈ y.ts) : x = y := by
  rcases g.pair h h' with ⟨e, -⟩ | B | B
  exacts [e, (B.once no.symm seat.symm st.le hy hx).elim, (B.once no seat st.ge hx hy).elim]
theorem Ok.fresh (o : Ok l (.inr c)) : ¬ Sent l c.seat c.dg := fun ⟨x, hx, e1, e2⟩ => by
  have B := o.2.2.1 x _ hx
  have := B.chain (B.same e2).1 e1
  rw [if_pos (by rw [Call.first, Call.first, e2, (B.same e2).2]), (B.same e2).2] at this
  omega
theorem back_back (d : Transcript G) (k n : ℕ) : back (back d k) n = back d (k + n) := by simp [back]
theorem Good.whole_back (g : Good l) {r} (h : (.inr x, r) ∈ l) (k : 0 < stage x.step) (w : Whole l x.dg) : Whole l (back x.dg 1) :=
  fun j hj => by
    obtain ⟨y, hy, rfl, e⟩ := w j hj
    obtain ⟨z, hz, F⟩ := g.follows hy (by rwa [(g.same hy h e).2])
    exact ⟨z, hz, F.1, e ▸ F.2.2.1⟩
theorem Call.Follows.ts (F : c.Follows x) : x.ts = c.ts := by
  rw [Call.ts, Call.ts, F.2.2.1, ← F.2.2.2.1, back]
  simp [List.getD_eq_getElem?_getD, add_comm]
theorem Call.Follows.first (F : c.Follows x) : x.first = c.first := by
  rw [Call.first, Call.first, F.2.2.1, back_back, ← F.2.2.2.1, add_comm]
theorem Marked.last (m : Marked l b) : b.Last c ↔ ∀ j ∈ (honest c.dg).erase c.seat, Sent l j c.dg :=
  forall₂_congr fun j _ => m j c.dg
theorem live_nodup (F : c.Formed) : c.live.Nodup := (F.ts.1.imp fun h => h.ne).filter _
theorem live_ts {τ} (h : τ ∈ c.live) : τ ∈ c.ts := (List.mem_filter.1 h).1
theorem live_length (F : c.Formed) : c.live.length ≤ 32 := by
  have : c.live.toFinset ⊆ range 32 := fun τ h => mem_range.2 (F.ts.2 τ (live_ts (List.mem_toFinset.1 h)))
  simpa [List.toFinset_card_of_nodup (live_nodup F)] using card_le_card this

def Lies (b : Box G) : Ask G → Prop
  | .inr c => stage c.step = 3 ∧ c.holds (b.last c) ∧ b.Last c ∧ ∃ τ ∈ c.live, ¬ b.True c τ
  | _ => False
def flagged : Hosts G (Box G × Bool) := fun x z => (boxI x z.1).map fun r => (r.1, r.2, z.2 || decide (Lies z.1 x))
def Masks : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : Caller G α), (∀ a, pay a ≤ 1) → Ruled Ok A [] →
  worth boxR pay A ≤ Hop.val flagged (fun a z => if z.2 then 1 else pay a) A ({}, false) +
    (G.maxRuns * 32 : ℕ) * ((Fintype.card MacField.K : ℝ≥0∞)⁻¹ + (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹)
def Rare : Prop := ∀ (G : Setup) (α : Type) (A : Caller G α), Ruled Ok A [] →
  Hop.val flagged (fun _ z => if z.2 then 1 else 0) A ({}, false) ≤ (G.maxRuns * 32 : ℕ) * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹
end MoulinHelped.Adaptive.Brief
