import Sylvanite.Proof.Math.Quantum.PrfGuess
/-! The second experiment again: the lists measured at different sessions have disjoint prefixes. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {B X σ τ α : Type} [Fintype B] {RX : X → Type}

theorem hoare_of_cost {upd : X → τ → τ} {C : X → τ → Prop} {w : X → ℕ}
    (h0 : ∀ x t, w x = 0 → C x t ∧ upd x t = t) {c : Comp X RX α} {n} (hc : c.Cost w n)
    (hn : n = 0) (t) : Hoare (fun x t _ t' => t' = upd x t) C c t fun _ t' => t' = t := by
  induction hc with
  | pure => rfl
  | sample p k n _ ih => exact fun b => ih b hn
  | query x k n _ ih =>
    refine ⟨(h0 x t (by omega)).1, fun r t' e => ?_⟩
    rw [e, (h0 x t (by omega)).2]; exact ih r (by omega)

/-- `tot_le` with a ghost state. -/
theorem tot_ghost {h : ∀ x, σ → KProg B (RX x × σ)} (hh : ∀ x s, Sub (h x s)) {upd : X → τ → τ}
    {C : X → τ → Prop} (I : τ → σ → Prop) {w : X → ℕ} {e : X → σ → Vec B → ℝ≥0∞}
    (Φ : τ → σ → Vec B → ℝ≥0∞)
    (step : ∀ x t s ψ, C x t → I t s → Always (h x s) (fun o _ => I (upd x t) o.2) ψ ∧
      e x s ψ + wp (h x s) (fun o => Φ (upd x t) o.2) ψ ≤ Φ t s ψ + w x * nsq ψ)
    {c : Comp X RX α} {n} (hc : c.Cost w n) {t P}
    (hC : Hoare (fun x t _ t' => t' = upd x t) C c t P) {s} (h0 : I t s) (ψ) :
    tot h e c s ψ ≤ Φ t s ψ + n * nsq ψ := by
  induction hc generalizing t s ψ with
  | pure a n => exact zero_le
  | sample p k n _ ih => exact ex_le_of_le p fun b _ => ih b (hC b) h0 ψ
  | query x k n _ ih =>
    obtain ⟨h1, h2⟩ := step x t s ψ hC.1 h0
    calc _ ≤ e x s ψ + wp (h x s) (fun o φ => Φ (upd x t) o.2 φ + n * nsq φ) ψ :=
          add_le_add le_rfl (wp_mono_always (h1.mono fun o φ ho => ih o.1 (hC.2 _ _ rfl) ho φ))
      _ ≤ Φ t s ψ + w x * nsq ψ + n * nsq ψ := by
          rw [wp_add, ← add_assoc]
          exact add_le_add h2 (wp_mul_nsq_le (hh x s) _ ψ)
      _ = _ := by rw [Nat.cast_add, add_mul, add_assoc]

theorem wp_pot_le {h : ∀ x, σ → KProg B (RX x × σ)} (hh : ∀ x s, Sub (h x s)) {w : X → ℕ}
    {Φ : σ → Vec B → ℝ≥0∞}
    (step : ∀ x s ψ, wp (h x s) (fun o => Φ o.2) ψ ≤ Φ s ψ + w x * nsq ψ)
    {c : Comp X RX α} {n} (hc : c.Cost w n) (s ψ) :
    wp (c.sim h s) (fun o => Φ o.2) ψ ≤ Φ s ψ + n * nsq ψ := by
  induction hc generalizing s ψ with
  | pure a n => exact le_self_add
  | sample p k n _ ih => exact ex_le_of_le p fun b _ => ih b s ψ
  | query x k n _ ih =>
    rw [wp_sim_query]
    refine (wp_mono (h x s) (fun o φ => ih o.1 o.2 φ) ψ).trans ?_
    rw [wp_add, Nat.cast_add, add_mul, ← add_assoc]
    exact add_le_add (step x s ψ) (wp_mul_nsq_le (hh x s) _ ψ)

theorem size_add {Q : Type} {R : Q → Type} [DecidableEq Q] {M : Reg Q} {p q r : Q → Prop}
    (d : ∀ c, ¬ (p c ∧ q c)) (o : ∀ c, p c ∨ q c → r c) (L : Log Q R) (db : Db R M) :
    size p L db + size q L db ≤ size r L db := by
  classical
  unfold size
  rw [Nat.add_add_add_comm]
  refine Nat.add_le_add ?_ ?_
  · induction L with
    | nil => simp
    | cons e L ih =>
      have := d e.1; have := o e.1
      by_cases a : p e.1 <;> by_cases b : q e.1 <;> by_cases c : r e.1 <;>
        simp_all <;> omega
  · rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ a b => d _ ⟨a.1, b.1⟩)]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.elim (fun a => ⟨o _ (.inl a.1), a.2⟩) fun a => ⟨o _ (.inr a.1), a.2⟩

theorem wp_cmeas_mul {Q β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] {M : Reg Q}
    (g : Part R → β) (L : Log Q R) (c : β → ℝ≥0∞) (ψ : Vec (Bas R M)) :
    wp (cmeas g L) (fun a φ => c a * nsq φ) ψ = ∑ b, c (g (view L b.2)) * ‖ψ b‖ₑ ^ 2 := by
  classical
  simp only [cmeas, wp_map, wp_measure, nsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single ⟨g (view L b.2), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩]
  · simp [proj]
  · intro j _ hj
    simp [proj, show ¬ g (view L b.2) = j.1 from fun e => hj (Subtype.ext e.symm)]
  · simp

end Sylvanite.Quantum

namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α β : Type}

abbrev Pfx (S : Suite) (u : ℕ) := Grp S u × S.P.Ct
def Sess.pfx (x : Sess S u) : Pfx S u := ((x.i, x.tag), x.ct)

/-- The prefixes of the sessions hidden so far. -/
def usedI : IQ S u → List (Pfx S u) → List (Pfx S u)
  | .hide _ x, l => x.pfx :: l
  | _, l => l
def NewI : IQ S u → List (Pfx S u) → Prop
  | .hide _ x, l => x.pfx ∉ l
  | _, _ => True
def usedW : WX S u RR M → List (Pfx S u) → List (Pfx S u)
  | .srv q, l => usedI q l
  | _, l => l
def NewW : WX S u RR M → List (Pfx S u) → Prop
  | .srv q, l => NewI q l
  | _, _ => True
def wHide : IQ S u → ℕ | .hide .. => 1 | _ => 0
def InSeen (s : St S u) (l : List (Pfx S u)) : Prop := ∀ p ∈ l, s.seen.lookup p ≠ none

abbrev Hu {α} (c : IM S u α) := Hoare (fun x t _ t' => t' = usedI x t) NewI c

theorem hu_zero {c : IM S u α} (h : c.Cost wHide 0) (l) : Hu c l fun _ l' => l' = l :=
  hoare_of_cost (fun x t e => by cases x <;> first | exact ⟨trivial, rfl⟩ | simp [wHide] at e) h rfl l

theorem hu_settle (s : St S u) (l) : Hu (settle s) l fun s' l' => l' = l ∧ s'.seen = s.seen := by
  classical
  have : ∀ l : List (Sess S u), (l.forM fun x => do call (.unveil x (← chunks s x)) :
      IM S u PUnit).Cost wHide 0 := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons x l ih => exact ((cost_chunks' (fun _ _ => rfl) s x).bind (m := 0) fun c =>
        Cost.ask (IQ.unveil x c)).bind fun _ => ih
  exact (hu_zero (this _) l).bind fun _ _ e => ⟨e, rfl⟩

theorem hu_reveals (g h μ γ js) (s : St S u) (l) :
    Hu (reveals g h μ γ js s) l fun s' l' => l' = l ∧ s'.seen = s.seen := by
  induction js generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons j js ih =>
    unfold reveals
    split_ifs
    · exact ih _
    · exact ⟨trivial, by rintro _ _ rfl; exact ih _⟩
    · refine ⟨trivial, ?_⟩
      rintro _ _ rfl
      refine And.intro trivial ?_
      rintro _ _ rfl
      exact ih _

theorem hu_server (K : Keys S u) (q : PQ S u) {s us} (h : InSeen s us) :
    Hu (server K q s) us fun o => InSeen o.2 := by
  rcases q with ⟨j, t, ct, w⟩ | ⟨j, t, x⟩ | j
  · refine ⟨trivial, ?_⟩
    rintro r vs rfl
    show Hoare _ _ (match S.H.toH r with | some h => _ | _ => _) _ _
    split
    swap; · exact h
    split_ifs with hs h0
    rotate_left 2
    · exact h
    all_goals
      split
      · exact h
      rename_i hseen
      refine (hu_reveals ..).bind fun s₁ l₁ h₁ => (hu_settle ..).bind fun s₂ l₂ h₂ => ?_
      have e : s₂.seen = s.seen := h₂.2.trans h₁.2
      have e' : l₂ = vs := h₂.1.trans h₁.1
      subst l₂
      have fin : ∀ r, ∀ p ∈ vs, ((((j, t), ct), r) :: s₂.seen).lookup p ≠ none := fun r p hp => by
        have := h p hp
        rw [List.lookup_cons, e]; split
        exacts [nofun, this]
    · exact fin _
    dsimp only
    split_ifs with hp
    · refine ⟨fun hm => h _ hm hseen, ?_⟩
      rintro d _ rfl
      exact List.forall_mem_cons.2 ⟨by simp [Sess.pfx], fin _⟩
    · refine (hu_zero (cost_chunks' (fun _ _ => rfl) _ _) _).bind ?_
      rintro c _ rfl
      refine And.intro trivial ?_
      rintro _ _ rfl
      exact fin _
  · refine ⟨trivial, ?_⟩
    rintro r _ rfl
    show Hoare _ _ (match S.H.toH r with | some _ => _ | _ => _) _ _
    split
    · exact ⟨trivial, by rintro _ _ rfl; exact h⟩
    · exact h
  · exact Hoare.map ((hu_settle _ _).mono (fun _ _ h => h) fun s' _ e p hp => e.2 ▸ h p (e.1 ▸ hp))

theorem hu_wired (K : Keys S u) (B : Adv S u RR M α) {s l} (h : InSeen s l) :
    Hoare (fun x t _ t' => t' = usedW x t) NewW (B.sim (wire K) s) l fun _ _ => True := by
  have srv : ∀ {β} {c : IM S u β} {l P}, Hu c l P → Hoare (fun x t _ t' => t' = usedW x t) NewW
      (c.subst fun y => wcall (RR := RR) (M := M) (.srv y)) l P := fun {β c l P} h => by
    induction c generalizing l with
    | pure a => exact h
    | sample p f ih => exact fun b => ih b (h b)
    | query x f ih => exact ⟨h.1, fun r t' e => ih r (h.2 r t' e)⟩
  induction B generalizing s l with
  | pure a => trivial
  | sample p f ih => exact fun b => ih b h
  | query x f ih =>
    rcases x with (I | q) | q | q
    iterate 3 exact ⟨trivial, by rintro r _ rfl; exact ih r h⟩
    exact (srv (hu_server K q h)).bind fun o _ h' => ih o.1 h'

variable [DecidableEq QR] [∀ q, Nonempty (RR q)] (K : Keys S u) (H : ∀ q, R S RR q)

/-- Check inputs whose prefix is not in `l`. -/
def Unused (l : List (Pfx S u)) (c : HC S u) : Prop := ∀ p, c = some p → p.1 ∉ l

open Classical in
noncomputable def wRel (rel : HC S u → Prop) : EQ K RR M → ℕ
  | .inl (.inl (.inl (.query _))) => 1
  | .inl (.inl (.inr (.ask c))) | .inl (.inl (.inr (.prog c _))) => if rel c then 1 else 0
  | _ => 0

theorem pot_add (rel) {c : EProg K RR M α} {m} (h : c.Cost (wRel K rel) m) (s ψ) :
    wp (c.sim (eL K H) s) (fun o => pot rel o.2.1) ψ ≤ pot rel s.1 ψ + m * nsq ψ := by
  refine wp_pot_le (eL_sub K H) (Φ := fun s => pot rel s.1) ?_ h s ψ
  rintro ((((I | q) | (x | ⟨x, r⟩)) | f) | q | q) s ψ
  all_goals simp only [eL, eK, wp_map]
  iterate 4 exact co_pot rel _ _ _
  · exact coX_pot rel (.inr f) _ _
  · exact le_self_add
  · rw [wp_coin, ex_const]; exact le_self_add

/-- The expected length of the list that is measured at the call. -/
noncomputable def listLen (x : Option (WX S u RR M)) (L : LC S u) (ψ : VC K (M := M)) : ℝ≥0∞ :=
  ∑ b, (knownChunks x (Quantum.view L b.2)).card * ‖ψ b‖ₑ ^ 2

theorem size_split {l : List (Pfx S u)} {s} {y : Sess S u} (h : y.pfx ∉ l) (L : LC S u)
    (db : Db (RC S u) (reg K M).left) :
    (knownChunks (some (.srv (.hide s y)) : Option (WX S u RR M)) (Quantum.view L db)).card +
      size (Unused (y.pfx :: l)) L db ≤ size (Unused l) L db := by
  classical
  obtain ⟨A, h1, h2⟩ := small_view (rel := fun c : HC S u => ∃ p, c = some p ∧ p.1 = y.pfx) L db
  have : (knownChunks (some (.srv (.hide s y)) : Option (WX S u RR M)) (Quantum.view L db)).card
      ≤ A.card := Finset.card_le_card_of_injOn y.pt
    (fun c hc => h2 _ ⟨_, rfl, rfl⟩ (by simpa [knownChunks] using hc))
    fun c _ c' _ e => by simpa [Sess.pt] using e
  refine (Nat.add_le_add_right (this.trans h1) _).trans ?_
  have d : ∀ c : HC S u, ¬ ((∃ p, c = some p ∧ p.1 = y.pfx) ∧ Unused (y.pfx :: l) c) := by
    rintro _ ⟨⟨p, rfl, e⟩, b⟩; exact b p rfl (by simp [e])
  have o : ∀ c : HC S u, (∃ p, c = some p ∧ p.1 = y.pfx) ∨ Unused (y.pfx :: l) c → Unused l c := by
    rintro c (⟨p, rfl, e⟩ | b)
    · rintro _ ⟨⟩; exact e ▸ h
    · exact fun p e m => b p e (List.mem_cons_of_mem _ m)
  exact size_add d o L db

variable (Z : Outs S u) (η : Eta S u) (G : Syms S u) (i : Fin u)

theorem stepL_sub (x : WX S u RR M) (s) : Sub (stepL K H Z η G i x s) :=
  (Sub.sim (eL_sub K H) _ _).map _

theorem stepL_pot (x : WX S u RR M) (l s ψ) (hx : NewW x l) (h : ∀ e ∈ s.1, e.1.pfx ∈ l) :
    Always (stepL K H Z η G i x s) (fun o _ => ∀ e ∈ o.2.1, e.1.pfx ∈ usedW x l) ψ ∧
    listLen K (some x) s.2.1 ψ +
      wp (stepL K H Z η G i x s) (fun o => pot (Unused (usedW x l)) o.2.2.1) ψ ≤
      pot (Unused l) s.2.1 ψ + wS x * nsq ψ := by
  classical
  obtain ⟨T, L, ρ⟩ := s
  have key : ∀ {γ} (c : EProg K RR M γ) (T' : List (Sess S u × S.H.Dig)) m,
      c.Cost (wRel K (Unused l)) m → (∀ e ∈ T', e.1.pfx ∈ l) →
      Always (((·, T') <$> c).sim (eL K H) (L, ρ)) (fun o _ => ∀ e ∈ o.1.2, e.1.pfx ∈ l) ψ ∧
      0 + wp (((·, T') <$> c).sim (eL K H) (L, ρ)) (fun o => pot (Unused l) o.2.1) ψ ≤
        pot (Unused l) L ψ + m * nsq ψ := fun c T' m hc hT => by
    rw [sim_map, always_map, wp_map, zero_add]
    exact ⟨.of_forall _ (fun _ _ => hT) _, pot_add K H _ hc (L, ρ) ψ⟩
  have z : ∀ x : WX S u RR M, (∀ v, knownChunks (some x) v = ∅) → listLen K (some x) L ψ = 0 :=
    fun x e => by simp [listLen, e]
  have one : ∀ c : HC S u, (if Unused l c then 1 else 0) ≤ 1 := fun c => by split_ifs <;> simp
  rw [stepL, always_map, wp_map]
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | _ | ⟨s, y⟩ | ⟨x, c⟩)
  case srv.hide =>
    refine ⟨fun d _ => List.forall_mem_cons.2 ⟨by simp [usedW, usedI],
      fun e he => List.mem_cons_of_mem _ (h e he)⟩, le_add_right ?_⟩
    refine (add_le_add le_rfl (ex_const _ (pot (Unused (y.pfx :: l)) L ψ)).le).trans ?_
    rw [listLen, pot, pot, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← add_mul, ← Nat.cast_add]
    gcongr
    exact size_split K hx L b.2
  all_goals rw [z _ fun _ => rfl]
  · exact key _ _ 0 (Cost.ask _) h
  · exact key _ _ 1 (Cost.ask _) h
  · exact key _ _ 1 (cost_eask K (fun _ => rfl) one _ _) h
  · exact key (pure _) _ 0 (.pure _ _) h
  · simp only [exec]
    split_ifs
    · exact key _ _ 0 (Cost.ask _) h
    · exact key (pure _) _ 0 (.pure _ _) h
  · exact key (pure _) _ 0 (.pure _ _) h
  · exact key (pure _) _ 0 (.pure _ _) h
  · exact key _ _ 1 ((Cost.ask _).mono (one _)) h
  · simp only [exec]
    split
    · rename_i d e
      obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
      refine key _ _ 0 ((Cost.ask _).mono (if_neg fun hu => hu _ rfl ?_).le)
        fun e he => h e (List.mem_filter.1 he).1
      exact h (x, d) (by simp [show T = _ from e'])
    · exact key (pure _) _ 0 (.pure _ _) h

variable {B : Adv S u RR M α} {T qE qV : ℕ}

theorem cost_w2 (h : Bounded B T qE qV) : (wired K (cut i B)).Cost w2 qE := by
  refine Cost.sim ?_ (cost_cut' h.eval) _
  rintro ((I | q) | q | q) s
  iterate 3 exact (Cost.ask _).map _
  refine (Cost.subst (w := fun y => w2 (RR := RR) (M := M) (.srv y)) (fun _ => Cost.ask _)
    (cost_server' (a := 0) (b := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ K q s)).mono ?_
  iterate 7 (intros; first | rfl | exact Nat.zero_le _)
  cases q <;> simp [weight, PQ.wE]

theorem sum_listLen (hB : Bounded B T qE qV) {n} (hn : qE ≤ n) :
    ∑ k : Fin n, wp ((upTo K Z η G i w2 B k).sim (eL K H) ([], []))
      (fun o => listLen K o.1 o.2.1) (start _ _) ≤ (T + qE : ℕ) := by
  have h1 := tot_eq_stop (stepL K H Z η (Function.update G i 0) i) (w := w2)
    (e := fun x s => listLen K (some x) s.2.1) (fun x s ψ e => by
      rcases x with _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;>
        first | (simp [w2] at e; done) | simp [listLen, knownChunks])
    ((cost_w2 K i hB).mono hn) ([], [], []) (start _ _)
  have h2 := tot_ghost (stepL_sub K H Z η (Function.update G i 0) i)
    (fun l s => ∀ e ∈ s.1, e.1.pfx ∈ l) (fun l s => pot (Unused l) s.2.1)
    (stepL_pot K H Z η _ i) (cost_S (i := i) K hB)
    (hu_wired K (cut i B) (l := []) (s := {}) nofun) (s := ([], [], [])) nofun (start _ _)
  have h3 : pot (Unused (S := S) (u := u) []) [] (start (RC S u) (reg K M).left) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      by_cases e : start (RC S u) (reg K M).left b = 0
      · simp [e]
      · simp [Nat.le_zero.1 (supp_start_of_le (rel := Unused []) (L := []) (t := 0) (by simp) b e)]
  rw [h1, h3, nsq_start, zero_add, mul_one] at h2
  refine le_trans (Finset.sum_le_sum fun k _ => le_of_eq ?_) h2
  rw [upTo, wp_sim_map, sim_sim, wp_map]
  congr 1; funext o φ
  rcases o with ⟨_ | x, s⟩
  · simp [listLen, knownChunks]
  · rfl

theorem wp_measure_len (x : Option (WX S u RR M)) (s : LC S u × Asked S) (φ) :
    wp (((x, ·) <$> ecall K (.inl (.inr (knownChunks x)))).sim (eL K H) s)
      (fun o φ => (o.1.2.card : ℝ≥0∞) * nsq φ) φ = listLen K x s.1 φ := by
  simp only [ecall, sim_map, sim_ask, wp_map, eL, eK, coX]
  exact wp_cmeas_mul (knownChunks x) s.1 (fun l => l.card) φ

open Classical in
/-- The second experiment, with the stop uniform among at least `qE` calls. -/
theorem exp2_le' (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) {ε₁ εT : ℝ≥0∞}
    (hS : S.H.Spread ε₁ εT) (hB : Bounded B T qE qV) (n) [NeZero n] (hn : qE ≤ n)
    (ht : ∀ g (x : Option (WX S u RR M)) l,
      (test2 i x l).eval g = PMF.pure (decide (Win2 i g x l))) :
    Ex (UF S) (fun F => (exp2 K G i B n).winAt K H (coe' F)) ≤
      (T + qE : ℕ) / (n : ℝ≥0∞) * (S.P.l : ℝ≥0∞)⁻¹ + clashErr S εT T qE qV := by
  refine avg_le' (fun F Z η k => EProg.winAt K (pre2 K Z η G i B k >>= fun o =>
      syms K (test2 i o.1 o.2)) H (coe' F)) _ _ (fun Z η k => win_le' K H
    (pre := pre2 K Z η G i B k) (test := fun o => test2 i o.1 o.2)
    (Win := fun g o => Win2 i g o.1 o.2) (fun o g => ht g o.1 o.2)
    (bad := fun o => Clash η.1 (qE * S.P.nMain + 1) (tags2 i o.1))
    (a := fun o => (S.P.l : ℝ≥0∞)⁻¹ * o.2.card) ?_) (fun Z η => ?_)
    fun F Z η₁ k => clash2_le K H G hS hB F Z η₁ k
  · rw [pre2, sim_bind, always_bind]
    refine (upTo_always K H Z η G i hB _ k).mono fun o φ h => ?_
    simp only [ecall, sim_map, sim_ask, always_map, eL, eK]
    refine .of_forall _ (fun o' φ' => ?_) _
    by_cases hc : Clash η.1 (qE * S.P.nMain + 1) (tags2 i o.1)
    · exact .inl hc
    exact .inr ((win2_le hl hS o'.1 h.1 hc).trans_eq (mul_comm _ _))
  · have e : ∀ k : ℕ, wp ((pre2 K Z η G i B k).sim (eL K H) ([], []))
        (fun o φ => (S.P.l : ℝ≥0∞)⁻¹ * o.1.2.card * nsq φ) (start _ _) = (S.P.l : ℝ≥0∞)⁻¹ *
        wp ((upTo K Z η G i w2 B k).sim (eL K H) ([], [])) (fun o => listLen K o.1 o.2.1)
          (start _ _) := fun k => by
      rw [pre2, wp_sim_bind, ← wp_const_mul]
      refine congrArg (wp _ · _) (funext fun o => funext fun φ => ?_)
      simp only [mul_assoc]
      exact (wp_const_mul ..).trans (congrArg _ (wp_measure_len K H o.1 o.2 φ))
    simp only [e]
    rw [Ex, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
    rw [mul_left_comm, mul_comm, ENNReal.div_eq_inv_mul]
    gcongr
    exact sum_listLen K H Z η G i hB hn

end Sylvanite.Suite.QPrf
