import RangeKeys.Proof.Agree
import Common.Tools.Law
/-! # How a step changes the state, on any answers to its needs -/
noncomputable section
namespace RangeKeys
open Common ShortLived Classical Finset Function
variable {G : Setting} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask _ k ih => exact fun b => ih b (hp b)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask _ k ih => exact ih
theorem leaves_any {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) :
    Leaves P' (p >>= f) := leaves_bind (leaves_true p) fun a _ => hf a
theorem leaves_map {P' : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> p) :=
  leaves_any p hf
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask _ k ih => exact fun b => ih b (hp b)
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_any (h x) fun r => ih r (hp r)
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw _ k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_any (h x s) fun r => ih r.1 (hp r.1) r.2
theorem leaves_serve_inv {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw _ k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind (hh x s hs) fun r hr => ih r.1 hr

@[simp] theorem put_same (s : State G) (κ l p) : (s.put κ l p).proc κ l = p := by simp [State.put]
theorem put_proc (s : State G) (κ l p κ' l') :
    (s.put κ l p).proc κ' l' = if κ' = κ ∧ l' = l then p else s.proc κ' l' := by
  unfold State.put
  by_cases h1 : κ' = κ
  · subst h1
    by_cases h2 : l' = l
    · subst h2; simp
    · simp [h2]
  · simp [h1]
@[simp] theorem put_dealt (s : State G) (κ l p) : (s.put κ l p).dealt = s.dealt := rfl
@[simp] theorem put_vouched (s : State G) (κ l p) : (s.put κ l p).vouched = s.vouched := rfl

/-- The changes that a step of party `l` in session `κ` can make, each with the tests that it has passed. -/
inductive Next (a : Rho × Mat) (s : State G) (κ : Fin G.U) (l : Party G) : State G → Prop
  | same : Next a s κ l s
  | dealt : Next a s κ l { s with dealt := update s.dealt κ (update (s.dealt κ) l True) }
  | got (i cm) : (s.proc κ l).got i = none → (i ∉ G.C → s.dealt κ i) →
      Next a s κ l (s.put κ l { s.proc κ l with got := update (s.proc κ l).got i (some cm) })
  | deal (d : Deal G) : (s.proc κ l).deal = none → d.Ok → (∀ i ∈ d.counted, (s.proc κ l).got i = some (d.cm i)) →
      Next a s κ l (s.put κ l { s.proc κ l with deal := some d })
  | plan (π : Plan G) : (s.proc κ l).plan = none → s.HoldsDeal κ l π.deal → π.Ok →
      Next a s κ l (s.put κ l { s.proc κ l with plan := some π })
  | key (π : Plan G) (t terms) : s.HoldsPlan κ l π → (s.proc κ l).t = none →
      Next a s κ l { s.put κ l { s.proc κ l with t := some t } with
        vouched := (l, G.str (PK.of a t) terms) :: s.vouched }
  | req (π : Plan G) (v r) : (s.proc κ l).plan = some π → (s.proc κ l).t ≠ none → v < π.size → (s.proc κ l).req v = none →
      Next a s κ l (s.put κ l { s.proc κ l with req := update (s.proc κ l).req v (some r) })
  | known (π : Plan G) (v r c) : s.HoldsRequest κ l π v r → (s.proc κ l).known v = none →
      Next a s κ l (s.put κ l { s.proc κ l with known := update (s.proc κ l).known v (some c) })

theorem respond_state (s : State G) (κ l π v c) : Leaves (fun r => r.2 = s) (respond s κ l π v c) := by
  unfold respond; split
  · exact leaves_map _ fun _ => rfl
  · rfl
theorem act_next (a : Rho × Mat) (s : State G) (κ l) (x : Ask G) : Leaves (fun r => Next a s κ l r.2) (act s κ l a x) := by
  cases x with
  | deal =>
    simp only [act]; split
    · exact .same
    · exact leaves_any _ fun _ => leaves_any _ fun _ => .dealt
  | take i =>
    simp only [act]; split
    · rename_i h; exact leaves_any _ fun _ => .got i _ h.2.2 fun _ => h.2.1
    · exact .same
  | give i cm =>
    simp only [act]; show Next _ _ _ _ _; split
    · rename_i h; exact .got i _ h.2 fun hi => absurd h.1 hi
    · exact .same
  | echoDeal d =>
    simp only [act]; show Next _ _ _ _ _; split
    · rename_i h; exact .deal d h.1 h.2.1 h.2.2
    · exact .same
  | spares =>
    simp only [act]; split
    · split
      · exact leaves_any _ fun _ => .same
      · exact .same
    · exact .same
  | echoPlan π =>
    simp only [act]; show Next _ _ _ _ _; split
    · rename_i h; exact .plan π h.1 h.2.1 h.2.2
    · exact .same
  | openKey =>
    simp only [act]; split
    · split
      · exact leaves_map _ fun _ => .same
      · exact .same
    · exact .same
  | vouch ops terms =>
    simp only [act]; split
    · split
      · rename_i h
        refine leaves_any _ fun o => ?_
        cases o with
        | none => exact .same
        | some pad => exact .key _ _ _ h.1 h.2
      · exact .same
    · exact .same
  | request v msg sum =>
    simp only [act]; split
    · split
      · rename_i h1 h2 h; exact leaves_any _ fun _ => .req _ v _ h1 (by simp [h2]) h.1 h.2
      · exact .same
    · exact .same
  | «open» v =>
    simp only [act]; split
    · split
      · exact leaves_map _ fun _ => .same
      · exact .same
    · exact .same
  | answer v ops =>
    simp only [act]; split
    · split
      · rename_i h
        cases hk : (s.proc κ l).known v with
        | some c => exact leaves_mono (respond_state ..) fun r hr => hr ▸ .same
        | none =>
          refine leaves_any _ fun o => ?_
          cases o with
          | none => exact .same
          | some pad =>
            refine leaves_any _ fun c => ?_
            split
            · exact leaves_mono (respond_state ..) fun r hr => hr ▸ .known _ v _ _ h hk
            · exact .same
      · exact .same
    · exact .same
/-- A move changes the state by a step of an honest party, or not at all. -/
theorem host_next (a : Rho × Mat) (s : State G) (x : Move G) :
    Leaves (fun r => r.2 = s ∨ ∃ κ l, l ∉ G.C ∧ Next a s κ l r.2) (host a x s) := by
  cases x with
  | hash x => exact leaves_map _ fun _ => .inl rfl
  | commit e op => exact leaves_map _ fun _ => .inl rfl
  | ask κ l x =>
    simp only [host]; split
    · exact .inl rfl
    · rename_i h; exact leaves_via (leaves_mono (act_next a s κ l x) fun r hr => .inr ⟨κ, l, h, hr⟩) _
  | sign i m =>
    simp only [host]; split
    · exact leaves_map _ fun _ => .inl rfl
    · exact .inl rfl
end RangeKeys
