import Sylvanite.Proof.Math.Quantum.PrfVeilDefs
import Sylvanite.Proof.Math.Oracle.Loops
/-! Invariants and costs of the server of R1' and R2. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α β : Type}
  {K : Keys S u} {G : Syms S u} {Z : Outs S u} {η : Eta S u}
  {ok ok' : WX S u RR M → Veiled S u → Prop} {T : Veiled S u}

theorem Safe.mono {c : Comp (WX S u RR M) WXR α} {P P' : α → Veiled S u → Prop}
    (h : Safe G η ok c T P) (ho : ∀ x T, ok x T → ok' x T) (hP : ∀ a T, P a T → P' a T) :
    Safe G η ok' c T P' := by
  induction c generalizing T with
  | pure a => exact hP _ _ h
  | query x k ih => exact ⟨ho _ _ h.1, fun r hr => ih r (h.2 r hr)⟩
  | sample p k ih => exact fun b => ih b (h b)

theorem safe_bind (c : Comp (WX S u RR M) WXR α) (k : α → Comp (WX S u RR M) WXR β) (P) :
    Safe G η ok (c >>= k) T P ↔ Safe G η ok c T fun a T' => Safe G η ok (k a) T' P := by
  induction c generalizing T with
  | pure a => rfl
  | query x f ih => exact and_congr_right fun _ => forall₂_congr fun r _ => ih r
  | sample p f ih => exact forall_congr' fun b => ih b

theorem Safe.bind {c : Comp (WX S u RR M) WXR α} {k : α → Comp (WX S u RR M) WXR β} {P P'}
    (h : Safe G η ok c T P) (hk : ∀ a T', P a T' → Safe G η ok (k a) T' P') :
    Safe G η ok (c >>= k) T P' := (safe_bind ..).2 (h.mono (fun _ _ h => h) hk)

theorem Safe.sim {X σ : Type} {RX : X → Type} {h : ∀ x, σ → Comp (WX S u RR M) WXR (RX x × σ)}
    {I : σ → Veiled S u → Prop} (step : ∀ x s T, I s T → Safe G η ok (h x s) T fun o => I o.2)
    (c : Comp X RX α) {s T} (h0 : I s T) : Safe G η ok (c.sim h s) T fun o => I o.2 := by
  induction c generalizing s T with
  | pure a => exact h0
  | query x k ih => exact (step x s T h0).bind fun o T' h => ih o.1 h
  | sample p k ih => exact fun b => ih b h0

/-! ### The server -/

/-- `Safe` for programs of the server. -/
def SafeI (G : Syms S u) (η : Eta S u) (ok : WX S u RR M → Veiled S u → Prop) (c : IM S u α)
    (T : Veiled S u) (P : α → Veiled S u → Prop) : Prop :=
  Safe G η ok (c.subst fun y => wcall (.srv y)) T P

theorem SafeI.bind {c : IM S u α} {k : α → IM S u β} {P P'} (h : SafeI G η ok c T P)
    (hk : ∀ a T', P a T' → SafeI G η ok (k a) T' P') : SafeI G η ok (c >>= k) T P' := by
  rw [SafeI, subst_bind]; exact Safe.bind h hk

theorem SafeI.mono {c : IM S u α} {P P' : α → Veiled S u → Prop} (h : SafeI G η ok c T P)
    (hP : ∀ a T, P a T → P' a T) : SafeI G η ok c T P' := Safe.mono h (fun _ _ h => h) hP

theorem SafeI.map {c : IM S u α} {f : α → β} {P} (h : SafeI G η ok c T fun a => P (f a)) :
    SafeI G η ok (f <$> c) T P := h.bind fun _ _ h => h

theorem SafeI.call {q : IQ S u} {P} (h : ok (.srv q) T)
    (hP : ∀ r, Fits (M := M) (RR := RR) G η (.srv q) r → P r (next (M := M) (RR := RR) (.srv q) r T)) :
    SafeI G η ok (call q) T P := ⟨h, hP⟩

def RevOk (G : Syms S u) (η : Eta S u) (s : St S u) : Prop :=
  ∀ g a v, s.rev.lookup (g, a) = some v → ∃ h, S.H.toH (η.1 g) = some h ∧ v = G g.1 (h, a)

/-- The invariant between calls of the adversary. -/
def Inv' (G : Syms S u) (η : Eta S u) (s : St S u) (T : Veiled S u) : Prop :=
  Inv G η s T ∧ ∀ x ∈ s.hid, (s.seen.lookup ((x.i, x.tag), x.ct)).isSome

/-- `Ok` under the hypothesis `p`, and the corrupt keys are `l`. -/
def Ok₂ (G : Syms S u) (η : Eta S u) (p : Prop) (l : List (Fin u)) (x : WX S u RR M)
    (T : Veiled S u) : Prop := (p → Ok G η x T) ∧ ∀ l', x.cor = some l' → l' = l

variable {p : Prop} {l : List (Fin u)}

theorem safe_symM (i h μ γ) : SafeI G η (Ok₂ (M := M) (RR := RR) G η p l) (symM i h μ γ) T
    fun v T' => v = symOf (fun a => G i (h, a)) μ γ ∧ T' = T := by
  unfold symM symOf
  split
  · exact ⟨rfl, rfl⟩
  · exact .map (.call ⟨fun _ => trivial, nofun⟩ fun r hr => ⟨congrArg _ hr, rfl⟩)

theorem safe_forFin {n : ℕ} {c : Fin n → IM S u α} {v : Fin n → α}
    (h : ∀ j, SafeI G η ok (c j) T fun a T' => a = v j ∧ T' = T) :
    SafeI G η ok (forFin c) T fun a T' => a = v ∧ T' = T := by
  induction n with
  | zero => exact ⟨funext fun j => j.elim0, rfl⟩
  | succ n ih =>
    refine (h 0).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (ih fun j => h j.succ).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨Fin.cons_self_tail v, rfl⟩

theorem known_eq {s : St S u} {x : Sess S u} (hr : RevOk G η s)
    (ht : S.H.toH (η.1 (x.i, x.tag)) = some x.h) {j v} (h : s.known x j = some v) :
    v = symOf (fun a => G x.i (x.h, a)) (x.μ (S.P.chk j)) (x.γ (S.P.chk j)) := by
  unfold St.known at h
  unfold symOf
  split_ifs at h ⊢ with h0 <;> simp only [h0, if_true, if_false] at h
  · exact (Option.some.inj h).symm
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h', e, rfl⟩ := hr _ _ _ hw
    cases ht.symm.trans e; rfl

theorem safe_chunks (s : St S u) (x : Sess S u) :
    SafeI G η (Ok₂ (M := M) (RR := RR) G η p l) (chunks s x) T fun c T' => T' = T ∧
      (RevOk G η s → S.H.toH (η.1 (x.i, x.tag)) = some x.h → ¬ s.Pending x →
        c = trueChunks (G x.i) x) := by
  unfold chunks
  split
  · refine .map ((safe_forFin fun j => safe_symM ..).mono ?_)
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ _ _ => rfl⟩
  rename_i hc
  refine ⟨rfl, fun hr ht hp => funext fun γ => ?_⟩
  simp only [St.Pending, not_and, not_exists, not_forall, not_not] at hp
  by_cases hz : ∃ j : Fin S.P.nChk, j.val / S.P.f = γ.val ∧ s.known x j = some 0
  · obtain ⟨j, hj, h0⟩ := hz
    have m : j ∈ Finset.univ.filter fun j : Fin S.P.nChk => j.val / S.P.f = γ.val := by simpa using hj
    refine (Finset.prod_eq_zero m ?_).trans (Finset.prod_eq_zero m ?_).symm
    · simp [h0]
    · simp [← known_eq hr ht h0]
  · refine Finset.prod_congr rfl fun j hj => congrArg (· ^ _) ?_
    cases e : s.known x j with
    | some v => exact (congrArg (·.getD 0) e).trans (known_eq hr ht e)
    | none =>
      obtain ⟨j', h1, h2⟩ := hp hc j e
      exact absurd ⟨j', h1.trans (by simpa using hj), h2⟩ hz

theorem safe_unveils (s : St S u) (xs : List (Sess S u))
    (hx : p → RevOk G η s ∧ ∀ x ∈ xs, S.H.toH (η.1 (x.i, x.tag)) = some x.h ∧ ¬ s.Pending x) :
    SafeI G η (Ok₂ (M := M) (RR := RR) G η p l)
      (xs.forM fun x => do call (.unveil x (← chunks s x))) T
      fun _ T' => ∀ e ∈ T', e ∈ T ∧ e.1 ∉ xs := by
  induction xs generalizing T with
  | nil => exact fun e he => ⟨he, List.not_mem_nil⟩
  | cons x xs ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    refine SafeI.bind (P := fun _ T' => ∀ e ∈ T', e ∈ T ∧ e.1 ≠ x) ((safe_chunks s x).bind ?_) ?_
    · rintro c _ ⟨rfl, hc⟩
      refine .call ⟨fun hp => ?_, nofun⟩ fun _ _ e he => ?_
      · have := (hx hp).2 x List.mem_cons_self
        exact hc (hx hp).1 this.1 this.2
      · simp only [next] at he
        split_ifs at he with h
        · simpa using he
        · refine ⟨he, fun ex => h ?_⟩
          rw [List.lookup_isSome_iff]
          exact ⟨e, he, by simp [ex]⟩
    · intro _ T' h
      refine (ih fun hp => ⟨(hx hp).1, fun y hy => (hx hp).2 y (List.mem_cons_of_mem _ hy)⟩).mono
        fun _ _ h' e he => ⟨(h e (h' e he).1).1, ?_⟩
      simp [(h e (h' e he).1).2, (h' e he).2]

/-- The invariant without pending. -/
structure Pre (G : Syms S u) (η : Eta S u) (s : St S u) (T : Veiled S u) : Prop where
  rev : RevOk G η s
  tag : ∀ x ∈ s.hid, S.H.toH (η.1 (x.i, x.tag)) = some x.h
  veiled : ∀ e ∈ T, e.1 ∈ s.hid
  uniq : ∀ x ∈ s.hid, ∀ y ∈ s.hid, y.i = x.i → y.tag = x.tag → y.ct = x.ct → y = x
  seen : ∀ x ∈ s.hid, (s.seen.lookup ((x.i, x.tag), x.ct)).isSome

theorem sess_eq {s : St S u} {x : Sess S u} (hx : x ∈ s.hid)
    (h : ∀ y ∈ s.hid, y.i = x.i → y.tag = x.tag → y.ct = x.ct → y = x) :
    s.sess x.i x.tag x.ct = some x := by
  cases e : s.sess x.i x.tag x.ct with
  | none => simpa using List.find?_eq_none.1 e x hx
  | some y =>
    have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    rw [h y (List.mem_of_find?_eq_some e) this.1 this.2.1 this.2.2]

theorem Inv'.pre {s : St S u} (h : Inv' G η s T) : Pre G η s T :=
  ⟨h.1.rev, h.1.tag, h.1.veiled, fun x hx y hy a b c => by
    have := h.1.uniq y hy
    rw [a, b, c, h.1.uniq x hx] at this
    exact (Option.some.inj this).symm, h.2⟩

theorem Pre.inv {s : St S u} (h : Pre G η s T) (hp : ∀ x ∈ s.hid, s.Pending x) : Inv' G η s T :=
  ⟨⟨h.rev, h.tag, h.veiled, hp, fun x hx => sess_eq hx (h.uniq x hx)⟩, h.seen⟩

theorem safe_settle (s : St S u) (h : p → Pre G η s T) :
    SafeI G η (Ok₂ (M := M) (RR := RR) G η p l) (settle s) T fun s' T' =>
      s'.cor = s.cor ∧ s'.seen = s.seen ∧ (p → Inv' G η s' T') := by
  refine (safe_unveils s _ fun hp => ⟨(h hp).rev, fun x hx => ?_⟩).bind fun _ T' hT =>
    ⟨rfl, rfl, fun hp => Pre.inv ?_ fun x hx => ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨(h hp).tag x hx.1, hx.2⟩
  · have m : ∀ {x q}, x ∈ s.hid.filter q → x ∈ s.hid := fun h => (List.mem_filter.1 h).1
    refine ⟨(h hp).rev, fun x hx => (h hp).tag x (m hx), fun e he => ?_,
      fun x hx y hy => (h hp).uniq x (m hx) y (m hy), fun x hx => (h hp).seen x (m hx)⟩
    have := hT e he
    have h1 := (h hp).veiled e this.1
    simp only [List.mem_filter, h1, true_and, decide_eq_true_eq, not_not] at this ⊢
    exact this.2
  · simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2

theorem safe_reveals (g : Grp S u) {h} (hh : S.H.toH (η.1 g) = some h) (μ γ js) (s : St S u) :
    SafeI G η (Ok₂ (M := M) (RR := RR) G η p l) (reveals g h μ γ js s) T fun s' T' =>
      T' = T ∧ s'.cor = s.cor ∧ s'.seen = s.seen ∧ s'.hid = s.hid ∧ (RevOk G η s → RevOk G η s') := by
  induction js generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, id⟩
  | cons j js ih =>
    rw [reveals]
    split
    · exact ih s
    refine SafeI.bind (P := fun v T' => v = G g.1 (h, _) ∧ T' = T)
      (.call ⟨fun _ => trivial, nofun⟩ fun r hr => ⟨hr, rfl⟩) ?_
    rintro _ T ⟨rfl, rfl⟩
    have fin := (ih { s with rev := ((g, γ (S.P.main j) / μ (S.P.main j)),
        G g.1 (h, γ (S.P.main j) / μ (S.P.main j))) :: s.rev }).mono
      (P' := fun s' T'' => T'' = T ∧ s'.cor = s.cor ∧ s'.seen = s.seen ∧ s'.hid = s.hid ∧
        (RevOk G η s → RevOk G η s')) fun s' _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun hr => e
      fun g' a' v hv => by
        rw [List.lookup_cons] at hv
        split at hv
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.1 heq)
          exact ⟨h, hh, (Option.some.inj hv).symm⟩
        · exact hr _ _ _ hv⟩
    dsimp only
    split
    · exact SafeI.bind (P := fun _ T'' => T'' = T) (.call ⟨fun _ => trivial, nofun⟩ fun _ _ => rfl)
        fun _ _ e => e ▸ fin
    · exact fin

/-- The corrupt keys after a call. -/
def corAfter : PQ S u → List (Fin u) → List (Fin u)
  | .corrupt j, l => j :: l
  | _, l => l

theorem safe_server (q : PQ S u) (s : St S u) (h : p → Inv' G η s T) :
    SafeI G η (Ok₂ (M := M) (RR := RR) G η p s.cor) (server K q s) T fun o T' =>
      o.2.cor = corAfter q s.cor ∧ (p → Inv' G η o.2 T') := by
  have ht : ∀ g, SafeI G η (Ok₂ (M := M) (RR := RR) G η p s.cor) (call (.ht g)) T
      fun r T' => r = η.1 g ∧ T' = T := fun g =>
    .call ⟨fun _ => trivial, nofun⟩ fun r hr => ⟨hr, rfl⟩
  rcases q with ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | i
  · refine (ht _).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    dsimp only
    split
    swap; · exact ⟨rfl, h⟩
    rename_i h' hh
    split
    · exact ⟨rfl, h⟩
    split
    · exact ⟨rfl, h⟩
    rename_i hs
    refine (safe_reveals (i, t) hh ..).bind ?_
    rintro s₁ _ ⟨rfl, c₁, e₁, d₁, r₁⟩
    refine (safe_settle s₁ fun hp => ?_).bind ?_
    · have := (h hp).pre
      exact ⟨r₁ this.rev, d₁ ▸ this.tag, d₁ ▸ this.veiled, d₁ ▸ this.uniq, d₁ ▸ e₁ ▸ this.seen⟩
    rintro s₂ T₂ ⟨c₂, e₂, i₂⟩
    have c : s₂.cor = s.cor := c₂.trans c₁
    have sn : s₂.seen.lookup ((i, t), ct) = none := by rw [e₂, e₁]; exact hs
    have new : p → ∀ x ∈ s₂.hid, ¬ (x.i = i ∧ x.tag = t ∧ x.ct = ct) := fun hp x hx ⟨a, b, d⟩ => by
      have := (i₂ hp).2 x hx
      rw [a, b, d, sn] at this; cases this
    have fin : ∀ (s₃ : St S u) T₃ r, s₃.cor = s.cor → s₃.seen = s₂.seen → (p → Inv G η s₃ T₃ ∧
        ∀ x ∈ s₃.hid, x ∈ s₂.hid ∨ (x.i = i ∧ x.tag = t ∧ x.ct = ct)) → s₃.cor = s.cor ∧
        (p → Inv' G η { s₃ with seen := (((i, t), ct), r) :: s₃.seen } T₃) := by
      refine fun s₃ T₃ r c₃ e₃ i₃ => ⟨c₃, fun hp => ⟨?_, fun x hx => ?_⟩⟩
      · have I := (i₃ hp).1
        exact ⟨I.rev, I.tag, I.veiled, I.pending, I.uniq⟩
      · dsimp only
        rw [List.lookup_cons]
        split
        · rfl
        rename_i hne
        rcases (i₃ hp).2 x hx with hx | ⟨a, b, d⟩
        · rw [e₃]; exact (i₂ hp).2 x hx
        · simp [a, b, d] at hne
    split
    · exact fin s₂ _ _ c rfl fun hp => ⟨(i₂ hp).1, fun _ => .inl⟩
    split
    · rename_i hP
      refine ⟨⟨fun hp => ⟨(i₂ hp).1, hP, List.find?_eq_none.2 fun x hx => ?_⟩,
        fun _ e => (Option.some.inj e).symm.trans c⟩, fun d _ =>
        fin { s₂ with hid := _ :: s₂.hid } _ _ c rfl fun hp => ⟨?_, ?_⟩⟩
      · simpa using new hp x hx
      · have I := (i₂ hp).1
        refine ⟨I.rev, ?_, ?_, ?_, ?_⟩
        · exact List.forall_mem_cons.2 ⟨hh, I.tag⟩
        · exact List.forall_mem_cons.2 ⟨List.mem_cons_self,
            fun e he => List.mem_cons_of_mem _ (I.veiled e he)⟩
        · exact List.forall_mem_cons.2 ⟨hP, I.pending⟩
        · refine List.forall_mem_cons.2 ⟨List.find?_cons_of_pos (by simp), fun x hx => ?_⟩
          refine (List.find?_cons_of_neg ?_).trans (I.uniq x hx)
          simp only [decide_eq_true_eq]
          exact fun e => new hp x hx ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩
      · exact List.forall_mem_cons.2 ⟨.inr ⟨rfl, rfl, rfl⟩, fun _ => .inl⟩
    · refine (safe_chunks ..).bind ?_
      rintro _ _ ⟨rfl, -⟩
      exact ⟨⟨fun hp => (i₂ hp).1, fun _ e => (Option.some.inj e).symm.trans c⟩,
        fun d _ => fin s₂ _ _ c rfl fun hp => ⟨(i₂ hp).1, fun _ => .inl⟩⟩
  · refine (ht _).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    split
    · exact .map (.call ⟨fun _ => trivial, nofun⟩ fun _ _ => ⟨rfl, h⟩)
    · exact ⟨rfl, h⟩
  · refine .map ((safe_settle _ fun hp => ?_).mono fun _ _ h => ⟨h.1, h.2.2⟩)
    have := (h hp).pre
    exact ⟨this.rev, this.tag, this.veiled, this.uniq, this.seen⟩

/-- The corrupt keys after a call of the adversary. -/
def corStep : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → List (Fin u) → List (Fin u)
  | .inr (.inr q), l => corAfter q l
  | _, l => l

theorem safe_wire (x : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u)) (s : St S u) (h : p → Inv' G η s T) :
    Safe G η (Ok₂ G η p s.cor) (wire K x s) T fun o T' =>
      o.2.cor = corStep x s.cor ∧ (p → Inv' G η o.2 T') := by
  rcases x with (I | q) | q | q
  · exact ⟨⟨fun _ => trivial, nofun⟩, fun _ _ => ⟨rfl, h⟩⟩
  · exact ⟨⟨fun hp => (h hp).1, fun _ e => (Option.some.inj e).symm⟩, fun _ _ => ⟨rfl, h⟩⟩
  · exact ⟨⟨fun hp => (h hp).1, fun _ e => (Option.some.inj e).symm⟩, fun _ _ => ⟨rfl, h⟩⟩
  · exact safe_server q s h

theorem inv'_init : Inv' G η ({} : St S u) [] :=
  ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, nofun⟩

theorem safe_sim (B : Adv S u RR M α) {s} (h : Inv' G η s T) :
    Safe G η (Ok G η) (B.sim (wire K) s) T fun o => Inv' G η o.2 :=
  Safe.sim (fun x s _ h => (safe_wire (p := True) x s fun _ => h).mono (fun _ _ h => h.1 trivial)
    fun _ _ h => h.2 trivial) B h

theorem safe_wired (B : Adv S u RR M α) : Safe G η (Ok G η) (wired K B) [] fun _ _ => True :=
  (safe_sim B inv'_init).mono (fun _ _ h => h) fun _ _ _ => trivial

theorem safe_cor (B : Adv S u RR M α) {i} {s : St S u} (h : i ∈ s.cor) (T) :
    Safe G η (fun x _ => ∀ l, x.cor = some l → i ∈ l) (B.sim (wire K) s) T fun _ _ => True := by
  refine (Safe.sim (I := fun s _ => i ∈ s.cor) (fun x s T h => ?_) B h).mono (fun _ _ h => h)
    fun _ _ _ => trivial
  refine (safe_wire (p := False) x s nofun).mono (fun _ _ h' l e => h'.2 l e ▸ h) fun o _ h' => ?_
  rw [h'.1]
  rcases x with _ | _ | _ | _ | _ <;> simp [corStep, corAfter, h]

theorem safe_corrupt {i} (k) (s : St S u) (T) :
    Safe G η (fun x _ => ∀ l, x.cor = some l → i ∈ l)
      (Comp.sim (wire K) (.query (.inr (.inr (.corrupt i))) k : Adv S u RR M α) s) T
      fun _ _ => True := by
  refine Safe.bind (P := fun o _ => i ∈ o.2.cor) (SafeI.map ?_) fun o T' h => safe_cor _ h T'
  exact Safe.mono (safe_settle (p := False) (l := i :: s.cor) _ nofun)
    (fun _ _ h l e => h.2 l e ▸ List.mem_cons_self) fun _ _ h => h.1 ▸ List.mem_cons_self

theorem safe_cut (B : Adv S u RR M α) {i} {s : St S u} (h : i ∉ s.cor) (T) :
    Safe G η (fun x _ => ∀ l, x.cor = some l → i ∉ l) ((cut i B).sim (wire K) s) T
      fun _ _ => True := by
  induction B generalizing s T with
  | pure a => trivial
  | sample p k ih => exact fun b => ih b h T
  | query x k ih =>
    have step : i ∉ corStep x s.cor → Safe G η (fun x _ => ∀ l, x.cor = some l → i ∉ l)
        ((Comp.query x fun r => cut i (k r)).sim (wire K) s) T fun _ _ => True := fun hx =>
      ((safe_wire (p := False) x s nofun).mono (fun _ _ h' l e => h'.2 l e ▸ h)
        fun _ _ h => h).bind fun o T' h' => ih o.1 (h'.1 ▸ hx) T'
    rcases x with _ | _ | _ | _ | j
    iterate 4 exact step h
    by_cases e : j = i
    · simp only [cut, e, if_true]; trivial
    · simp only [cut, e, if_false]
      exact step (by simp [corStep, corAfter, h, Ne.symm e])

/-! ### Costs -/

theorem cost_cut {w} {B : Adv S u RR M α} {n} (h : B.Cost w n) (i) : (cut i B).Cost w n := by
  induction h with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ ih
  | query x k n _ ih =>
    rcases x with _ | _ | _ | _ | j
    iterate 4 exact .query _ _ _ ih
    simp only [cut]
    split
    · exact .pure _ _
    · exact .query _ _ _ ih

section
variable {w : IQ S u → ℕ} (hw : ∀ q, w q ≤ match q with | .hc .. | .hide .. => 1 | _ => 0)
include hw

theorem cost_call0 {q : IQ S u} (h : (match q with | .hc .. | .hide .. => 1 | _ => 0) = 0) :
    (call q).Cost w 0 := (Cost.ask q).mono ((hw q).trans h.le)

theorem cost0_chunks (s : St S u) (x) : (chunks s x).Cost w 0 := by
  unfold chunks
  split
  · refine ((cost_forFin (m := 0) fun j => ?_).mono (by simp)).map _
    unfold symM
    split
    · exact .pure _ _
    · exact (cost_call0 hw rfl).map _
  · exact .pure _ _

theorem cost0_settle (s : St S u) : (settle s).Cost w 0 := by
  refine Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure _ _
  generalize List.filter _ s.hid = xs
  induction xs with
  | nil => exact .pure _ _
  | cons x xs ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    exact Cost.bind (n := 0) (m := 0)
      ((cost0_chunks hw s x).bind (m := 0) fun _ => cost_call0 hw rfl) fun _ => ih

theorem cost0_reveals (g h μ γ js) (s : St S u) : (reveals g h μ γ js s).Cost w 0 := by
  induction js generalizing s with
  | nil => exact .pure _ _
  | cons j js ih =>
    rw [reveals]
    split
    · exact ih s
    refine (cost_call0 hw rfl).bind (m := 0) fun v => ?_
    dsimp only
    split
    · exact (cost_call0 hw rfl).bind (m := 0) fun _ => ih _
    · exact ih _

theorem cost0_server (q : PQ S u) (s) :
    (server K q s).Cost w (match q with | .eval .. => 1 | _ => 0) := by
  rcases q with ⟨i, t, ct, v⟩ | ⟨i, t, x⟩ | i
  · refine (cost_call0 hw rfl).bind (m := 1) fun _ => ?_
    dsimp only
    split
    swap; · exact .pure _ _
    split
    · exact .pure _ _
    split
    · exact .pure _ _
    refine (cost0_reveals hw ..).bind (m := 1) fun s₁ => (cost0_settle hw _).bind (m := 1) fun s₂ => ?_
    split
    · exact .pure _ _
    split
    · exact Cost.query' (n := 0) (fun _ => .pure _ _) (hw _)
    · exact (cost0_chunks hw ..).bind (m := 1) fun _ =>
        Cost.query' (n := 0) (fun _ => .pure _ _) (hw _)
  · refine (cost_call0 hw rfl).bind (m := 0) fun _ => ?_
    split
    · exact (cost_call0 hw rfl).map _
    · exact .pure _ _
  · exact (cost0_settle hw _).map _
end

theorem cost_sim {B : Adv S u RR M α} {T n} (hT : B.Cost wK T) (hn : B.Cost wE n) (s) :
    (B.sim (wire K) s).Cost w1 (T + n) ∧ (B.sim (wire K) s).Cost w2 n := by
  constructor
  · refine Cost.sim ?_ (hT.add hn) s
    rintro ((I | q) | q | q) s
    iterate 2 exact (Cost.ask _).map _
    · exact ((Cost.ask _).mono (by
        rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [w1, wK, wE, weight])).map _
    refine (Cost.subst (fun y => Cost.ask (w := w1) _)
      (cost0_server (fun y => by cases y <;> simp [w1]) q s)).mono ?_
    cases q <;> simp [wK, wE, weight]
  · refine Cost.sim ?_ hn s
    rintro ((I | q) | q | q) s
    iterate 3 exact (Cost.ask _).map _
    refine (Cost.subst (fun y => Cost.ask (w := w2) _)
      (cost0_server (fun y => by cases y <;> simp [w2]) q s)).mono ?_
    cases q <;> simp [wE, weight]

theorem cost_wired {B : Adv S u RR M α} {T n} (hT : B.Cost wK T) (hn : B.Cost wE n) :
    (wired K B).Cost w1 (T + n) ∧ (wired K B).Cost w2 n := cost_sim hT hn _

theorem cost_wired_cut {B : Adv S u RR M α} {T n} (hT : B.Cost wK T) (hn : B.Cost wE n) (i) :
    (wired K (cut i B)).Cost w1 (T + n) ∧ (wired K (cut i B)).Cost w2 n :=
  cost_wired (cost_cut hT i) (cost_cut hn i)

/-! ### The game with veiled points -/

variable [DecidableEq QR] {H : ∀ q, R S RR q}

theorem laid_agree (fx fx' : Quantum.Part (R S RR)) (q : Query (R S RR) M) :
    ((laid K fx q).left H).AgreeOff ((laid K fx' q).left H)
      fun w => ∃ c, q.at' w = some c ∧ fx' c ≠ fx c where
  keep _ w := by simp only [Query.left, laid, q.keeps]
  keep' _ w := by simp only [Query.left, laid, q.keeps]
  at_eq w h := by
    push Not at h
    simp only [Query.left, laid]
    cases e : q.at' w with
    | none => rfl
    | some c => simp only [Option.filter_some, h c e]
  σ_eq C w h := by
    push Not at h
    exact q.reads _ _ w fun c e => by simp only [h c e]

theorem cost_vask {w : VX K RR M → ℕ} {n} (h1 : ∀ c, w (.inl (.inr c)) ≤ n)
    (h2 : ∀ j x, w (.inr (.altAsk j x)) ≤ n) (s q) : (vask K G Z η H s q).Cost w n := by
  rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | _) | _ <;> try exact .pure _ _
  · simp only [vask]
    cases K.idx kid
    · exact .pure _ _
    · exact (Cost.ask _).mono (h1 _)
  · exact (Cost.ask _).mono (h2 _ _)

theorem wf_subst {c : Comp (WX S u RR M) WXR α} {P} (h : Safe G η (Ok G η) c T P) :
    (c.subst (toVeil K G Z η H)).Cost (meaning K G Z η H).wBad 0 := by
  induction c generalizing T with
  | pure a => exact .pure _ _
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h b)
  | query x k ih =>
    have one : ∀ y : VX K RR M, (meaning K G Z η H).Wf y →
        (vcall K y).Cost (meaning K G Z η H).wBad 0 := fun y hy =>
      (Cost.ask y).mono (by simp [Veil.wBad, hy])
    rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | _ | _ | ⟨x, c⟩)
    · exact (one _ (by exact trivial)).bind (m := 0) fun r => ih r (h.2 r trivial)
    · exact (one _ (by exact laid_agree _ _ q)).bind (m := 0) fun r => ih r (h.2 r trivial)
    · exact (cost_vask (by simp [Veil.wBad, Veil.Wf]) (by simp [Veil.wBad, Veil.Wf]) s q).bind
        (m := 0) fun r => ih r (h.2 r trivial)
    · exact ih _ (h.2 _ rfl)
    · exact ih _ (h.2 _ rfl)
    · exact ih _ (h.2 _ trivial)
    · exact ih _ (h.2 _ trivial)
    · exact (one _ (by exact trivial)).bind (m := 0) fun r => ih r (h.2 r trivial)
    · exact (one _ (by exact trivial)).bind (m := 0) fun r => ih r (h.2 r trivial)
    · obtain rfl : c = _ := h.1
      exact (one _ (by exact rfl)).bind (m := 0) fun r => ih r (h.2 r trivial)

theorem vgame_wf (B : Adv S u RR M α) :
    (vgame K G Z η H B).Cost (meaning K G Z η H).wBad 0 := (wf_subst (safe_wired B)).map _

theorem toVeil_wA (x : WX S u RR M) : (toVeil K G Z η H x).Cost Veil.wA (w1 x) := by
  rcases x with I | ⟨s, q⟩ | ⟨s, (_ | _ | _ | _ | _ | _) | q⟩ | (g | ⟨j, q⟩ | _ | _ | _ | _ | ⟨x, c⟩) <;>
    first
    | exact .pure _ _
    | exact Cost.ask _
    | (simp only [toVeil, vask]; cases K.idx _; exacts [.pure _ _, Cost.ask _])

theorem toVeil_wC (x : WX S u RR M) : (toVeil K G Z η H x).Cost Veil.wC (w2 x) := by
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | _ | _ | ⟨x, c⟩) <;>
    first | exact .pure _ _ | exact Cost.ask _ | exact cost_vask (fun _ => le_rfl) (fun _ _ => le_rfl) _ _

theorem vgame_cost {B : Adv S u RR M α} {T n} (hT : B.Cost wK T) (hn : B.Cost wE n) :
    (vgame K G Z η H B).Cost Veil.wA (T + n) ∧ (vgame K G Z η H B).Cost Veil.wC n :=
  ⟨(Cost.subst toVeil_wA (cost_wired hT hn).1).map _,
    (Cost.subst toVeil_wC (cost_wired hT hn).2).map _⟩

end Sylvanite.Suite.QPrf
