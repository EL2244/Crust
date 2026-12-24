import Sylvanite.Proof.Math.Uc.MeaningBaseMore
/-! The environment's notes mirror the functionality's books. -/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure

section All
variable {Q : Type} {R : Q → Type} {α β σ : Type} {ok : ∀ q, R q → Prop}

/-- Every value that the program returns, when the answers are in `ok`, satisfies `P`. -/
def All (ok : ∀ q, R q → Prop) (P : α → Prop) : Comp Q R α → Prop
  | .pure a => P a
  | .query q k => ∀ r, ok q r → All ok P (k r)
  | .sample p k => ∀ b ∈ p.support, All ok P (k b)

namespace All
variable {P P' : α → Prop} {P₂ : β → Prop}

theorem of_forall (h : ∀ a, P a) (c : Comp Q R α) : All ok P c := by
  induction c with
  | pure a => exact h a
  | query q k ih => exact fun r _ => ih r
  | sample p k ih => exact fun b _ => ih b

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} (h : All ok P c)
    (hf : ∀ a, P a → All ok P₂ (f a)) : All ok P₂ (c >>= f) := by
  induction c with
  | pure a => exact hf a h
  | query q k ih => exact fun r hr => ih r (h r hr)
  | sample p k ih => exact fun b hb => ih b (h b hb)

theorem bind' {c : Comp Q R α} {f : α → Comp Q R β} (hf : ∀ a, All ok P₂ (f a)) :
    All ok P₂ (c >>= f) := (of_forall (P := fun _ => True) (fun _ => trivial) c).bind fun a _ => hf a

theorem map {c : Comp Q R α} {f : α → β} (h : All ok P c) (hf : ∀ a, P a → P₂ (f a)) :
    All ok P₂ (f <$> c) := h.bind hf

theorem map' {c : Comp Q R α} {f : α → β} (hf : ∀ a, P₂ (f a)) : All ok P₂ (f <$> c) := bind' hf

theorem and {c : Comp Q R α} (h : All ok P c) (h' : All ok P' c) :
    All ok (fun a => P a ∧ P' a) c := by
  induction c with
  | pure a => exact ⟨h, h'⟩
  | query q k ih => exact fun r hr => ih r (h r hr) (h' r hr)
  | sample p k ih => exact fun b hb => ih b (h b hb) (h' b hb)

theorem sim {G : Type} {RG : G → Type} {I : σ → Prop} {h : ∀ q, σ → Comp Q R (RG q × σ)}
    (hI : ∀ q s, I s → All ok (fun o => I o.2) (h q s)) (c : Comp G RG α) {s : σ} (hs : I s) :
    All ok (fun o => I o.2) (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact hs
  | query q k ih => exact (hI q s hs).bind fun o ho => ih _ ho
  | sample p k ih => exact fun b _ => ih b hs

theorem run {c : Comp Q R α} (hc : All ok P c) (h : ∀ q, σ → PMF (R q × σ))
    (hh : ∀ q s, ∀ o ∈ (h q s).support, ok q o.1) (s : σ) : ∀ o ∈ (c.run h s).support, P o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    exact ih _ (hc _ (hh _ _ _ ha)) _ o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, hb, ho⟩ := ho
    exact ih _ (hc b hb) _ o ho
end All
end All

/-- The notes hold the books, except for the tickets. -/
def Mirror (b : Notes) (f : Fn) : Prop := b.f = { f with tickets := b.f.tickets }

/-- The reference is held by a client or is an honest key's. -/
def Fn.Used (f : Fn) (r : Bytes) : Prop := some r ∈ f.held ∨ some r ∈ f.keys

structure Fn.Wf (f : Fn) : Prop where
  held : ∀ s, some s ∈ f.sessions → some s.ref ∈ f.held
  owner : ∀ i r, f.keys[i]?.join = some r → f.owner r = some i

/-- References in use stay in use and keep their owner. -/
def Fn.Stable (f g : Fn) : Prop := ∀ r, f.Used r → g.Used r ∧ g.owner r = f.owner r

theorem Fn.Stable.of_eq {f g : Fn} (hk : g.keys = f.keys) (hh : ∀ r ∈ f.held, r ∈ g.held) :
    f.Stable g := fun _ h =>
  ⟨h.imp (hh _) (hk ▸ id), by rw [Fn.owner, Fn.owner, hk]⟩

theorem Fn.spend_eq {f g : Fn} {i t n} (h : f.spend i t n = some g) :
    g = { f with tickets := g.tickets } := by
  unfold Fn.spend at h; split_ifs at h <;> cases h <;> rfl

/-- The response is the one that the key's honest server gave to the session's request. -/
def Fn.forced (f : Fn) (s : Session) (resp : Bytes) : Bool :=
  (f.owner s.ref).any fun i => ((i, s.tag, s.req), resp) ∈ f.answers

theorem Fn.settle_spec {f g : Fn} {pre v s resp w is} (h : f.settle pre v s resp w = some (is, g)) :
    ∃ ls : List (Option Bytes), is = ls.map (f.index s.ref) ∧ ls.length = s.inputs.length ∧
      ((v ∨ f.forced s resp) → ∀ l ∈ ls, l = none) ∧
      ∀ i ∈ f.owner s.ref, if f.served pre i s.tag (pre s.req) then g = f
        else f.spend i s.tag (ls.count none) = some g := by
  have key : ∀ ls : List (Option Bytes), (do
      guard (ls.length = s.inputs.length ∧ (v → ls.all (· = none)))
      let g ← match f.owner s.ref with
        | some i => if f.served pre i s.tag (pre s.req) then f else f.spend i s.tag (ls.count none)
        | none => f
      pure (ls.map (f.index s.ref), g) : Option _) = some (is, g) →
      is = ls.map (f.index s.ref) ∧ ls.length = s.inputs.length ∧ (v → ∀ l ∈ ls, l = none) ∧
      ∀ i ∈ f.owner s.ref, if f.served pre i s.tag (pre s.req) then g = f
        else f.spend i s.tag (ls.count none) = some g := by
    intro ls h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at h
    obtain ⟨-, ⟨h1, h2⟩, h⟩ := h
    cases ho : f.owner s.ref <;> simp only [ho] at h
    · cases h; exact ⟨rfl, h1, by simpa using h2, by simp⟩
    · split_ifs at h with c
      · cases h; exact ⟨rfl, h1, by simpa using h2, by simp [c]⟩
      · obtain ⟨g', hg, e⟩ := Option.bind_eq_some_iff.1 h
        cases e; exact ⟨rfl, h1, by simpa using h2, by simp [c, hg]⟩
  unfold Fn.settle at h
  dsimp only at h
  split_ifs at h with c
  · obtain ⟨a, b, -, d⟩ := key _ h
    exact ⟨_, a, b, fun _ => by simp, d⟩
  · cases w with
    | none => cases h
    | some ls =>
      obtain ⟨a, b, e, d⟩ := key _ h
      exact ⟨_, a, b, fun x => e (x.resolve_right c), d⟩

theorem Fn.settle_eq {f g : Fn} {pre v s resp w is} (h : f.settle pre v s resp w = some (is, g)) :
    g = { f with tickets := g.tickets } := by
  cases ho : f.owner s.ref with
  | none =>
    simp only [Fn.settle, ho] at h
    cases w with
    | none => cases h
    | some ls =>
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      cases h; rfl
  | some i =>
    obtain ⟨ls, -, -, -, d⟩ := Fn.settle_spec h
    have := d i ho
    split_ifs at this
    · rw [this]
    · exact Fn.spend_eq this

theorem Fn.settle_forced {f : Fn} {s resp} (h : f.forced s resp) (pre v w) :
    f.settle pre v s resp w ≠ none := by
  have h' := h
  unfold Fn.forced at h
  cases ho : f.owner s.ref with
  | none => simp [ho] at h
  | some i =>
    simp only [ho, Option.any_some, decide_eq_true_eq] at h
    have : f.served pre i s.tag (pre s.req) := List.any_eq_true.2 ⟨_, h, by simp⟩
    simp [Fn.settle, ho, h, this]

theorem Fn.grant_eq (f : Fn) (pre n i t req) :
    f.grant pre n i t req = { f with tickets := (f.grant pre n i t req).tickets } := by
  unfold Fn.grant; split_ifs <;> rfl

theorem Fn.wf_key {f : Fn} (h : f.Wf) {k : Option Bytes} (hk : ∀ r ∈ k, ¬ f.Used r) (g : Fn)
    (e₁ : g.keys = f.keys ++ [k]) (e₂ : g.held = f.held) (e₃ : g.sessions = f.sessions) :
    g.Wf ∧ f.Stable g := by
  have own : ∀ r, f.Used r → g.owner r = f.owner r := fun r hr => by
    have : k ≠ some r := fun e => hk r e hr
    rw [Fn.owner, Fn.owner, e₁]
    by_cases m : some r ∈ f.keys
    · simp [List.idxOf?, List.findIdx?_append, Option.or]
      rcases hx : List.findIdx? (· == some r) f.keys with _ | x
      · simp at hx; exact absurd rfl (hx _ m)
      · rfl
    · have : List.findIdx? (· == some r) f.keys = none := by
        simp; exact fun x hx e => m (e ▸ hx)
      simp [List.idxOf?, List.findIdx?_append, *]
  refine ⟨⟨fun s hs => e₂ ▸ h.held s (e₃ ▸ hs), fun i r hi => ?_⟩, fun r hr =>
    ⟨hr.imp (e₂ ▸ id) fun m => e₁ ▸ List.mem_append_left _ m, own r hr⟩⟩
  rw [e₁] at hi
  rcases lt_trichotomy i f.keys.length with l | l | l
  · rw [List.getElem?_append_left l] at hi
    have := h.owner i r hi
    rw [own r (.inr ?_), this]
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 hi
    exact e ▸ List.mem_of_getElem? ha
  · subst l
    simp at hi; subst hi
    have m : some r ∉ f.keys := fun m => hk r rfl (.inr m)
    have : List.findIdx? (· == some r) f.keys = none := by
      simp; exact fun x hx e => m (e ▸ hx)
    simp [Fn.owner, e₁, List.idxOf?, List.findIdx?_append, this]
  · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi

variable {Q O : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R}
  {W : World Q R O} {X : Simulator M W Leak} {free : Q → Prop} {v : Bool} {lim : ℕ∞}
  {ok : ∀ q : W.M.E ⊕ (Q ⊕ Point), SumR W.M.RE (SumR R fun _ => O) q → Prop}

theorem noteFinish_f (b : Notes) (j s resp out) : (noteFinish S v b j s resp out).f =
    { b.f with sessions := b.f.sessions.set j (some { s with isOpen := false })
               rejected := b.f.rejected + if out.isSome then 0 else 1 } := by
  unfold noteFinish
  cases out with
  | none => rfl
  | some ys => dsimp only [Option.isSome_some, if_true]; split <;> split_ifs <;> first | rfl | contradiction

/-- A step of the simulator changes tickets only. -/
theorem all_sim (q) (t : X.σ) (f : Fn) :
    All ok (fun o => o.2.2 = { f with tickets := o.2.2.tickets }) (sim X q (t, f)) := by
  rw [sim_eq]; exact .map' fun _ => rfl

/-- One call keeps the mirror and the form of the books. -/
theorem mirror_call {b : Notes} {f : Fn} (hm : Mirror b f) (hw : f.Wf) (q : Call free) (t : X.σ) :
    All ok (fun o => Mirror (note S v lim b q o.1) o.2.2 ∧ o.2.2.Wf ∧ f.Stable o.2.2)
      (functionality S X v lim q (t, f)) := by
  have same : ∀ g : Fn, g.keys = f.keys → g.held = f.held → g.sessions = f.sessions →
      g.Wf ∧ f.Stable g := fun g e₁ e₂ e₃ =>
    ⟨⟨fun s hs => e₂ ▸ hw.held s (e₃ ▸ hs), fun i r hi => by
      rw [Fn.owner, e₁]; exact hw.owner i r (e₁ ▸ hi)⟩, .of_eq e₁ (e₂ ▸ fun _ => id)⟩
  obtain ⟨bf, gi, wo, sh, de, va, ex, wr⟩ := b
  obtain ⟨tk, rfl⟩ : ∃ tk, bf = { f with tickets := tk } := ⟨_, hm⟩
  rcases q with ⟨q, h⟩ | src | i | i | ⟨i, tag, req⟩ | ⟨i, tag, x⟩ | ⟨i, tag, x, y⟩ |
    ld | ⟨k, tag, xs⟩ | ⟨j, resp⟩ <;> simp only [functionality, sim_eq]
  · exact .map' fun _ => ⟨rfl, same _ rfl rfl rfl⟩
  · rw [map_def, bind_assoc']
    refine .bind' fun ⟨⟨l, k⟩, _, _⟩ => ⟨rfl, Fn.wf_key hw (k := _) ?_ _ rfl rfl rfl⟩
    intro r hr hu
    simp only [Option.mem_def, Option.map_eq_some_iff, Option.filter_eq_some_iff] at hr
    obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hr
    simp only [decide_eq_true_eq] at ha
    exact hu.elim ha.2.1 ha.1
  · split_ifs with c
    · exact ⟨by simp [note, c, Mirror], same _ rfl rfl rfl⟩
    · exact .map' fun _ => ⟨by simp [note, c, Mirror], same _ rfl rfl rfl⟩
  · split_ifs with c
    · exact ⟨rfl, same _ rfl rfl rfl⟩
    · exact .map' fun _ => ⟨rfl, same _ rfl rfl rfl⟩
  · split_ifs with c
    · exact ⟨rfl, same _ rfl rfl rfl⟩
    rw [map_def, bind_assoc']
    refine .bind' fun ⟨⟨l, ok⟩, _, tk'⟩ => ?_
    cases ok
    · exact ⟨rfl, same _ rfl rfl rfl⟩
    simp only [pure_bind', Bool.not_true, Bool.false_eq_true, if_false, map_def, bind_assoc']
    refine .bind' fun _ => ?_
    rw [Fn.grant_eq]
    refine ⟨?_, same _ rfl rfl rfl⟩
    simp only [note, Option.elim, Mirror]
    rw [Fn.grant_eq]
  · split_ifs with c
    · exact ⟨by simp [note, Mirror], same _ rfl rfl rfl⟩
    rw [map_def, bind_assoc']
    refine .bind' fun ⟨⟨l, ok⟩, _, tk'⟩ => ?_
    cases ok
    · exact ⟨by simp [note, Mirror], same _ rfl rfl rfl⟩
    · refine .map' fun _ => ⟨?_, same _ rfl rfl rfl⟩
      simp only [note]; split <;> rfl
  · have hn : ∀ r, Mirror (note (free := free) (R := R) S v lim
        ⟨{ f with tickets := tk }, gi, wo, sh, de, va, ex, wr⟩ (.check i tag x y) r) f := fun r => by
      simp only [note]; split_ifs <;> rfl
    split_ifs with c
    · exact ⟨hn _, same _ rfl rfl rfl⟩
    rw [map_def, bind_assoc']
    refine .bind' fun ⟨⟨l, ok⟩, _, tk'⟩ => ?_
    simp only [pure_bind', map_def, bind_assoc']
    split_ifs <;> simp only [sim_eq, map_def, bind_assoc', pure_bind', pure_def]
    · exact .bind' fun _ => .bind' fun _ => ⟨hn _, same _ rfl rfl rfl⟩
    · exact .bind' fun _ => ⟨hn _, same _ rfl rfl rfl⟩
  · rw [map_def, bind_assoc']
    exact .bind' fun ⟨⟨l, k⟩, _, _⟩ => ⟨rfl, ⟨fun s hs => List.mem_append_left _ (hw.held s hs),
      hw.owner⟩, .of_eq rfl fun _ => List.mem_append_left _⟩
  · split
    · rename_i c
      exact ⟨by simp [note, Mirror, c], ⟨fun s hs => hw.held s (by simpa using hs), hw.owner⟩,
        .of_eq rfl fun _ => id⟩
    · rename_i ref c
      rw [map_def, bind_assoc']
      refine .bind' fun ⟨⟨l, k⟩, _, _⟩ => ⟨by simp [note, Mirror, c], ⟨fun s hs => ?_, hw.owner⟩,
        .of_eq rfl fun _ => id⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact hw.held s hs
      · obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 c
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (List.mem_singleton.1 hs).symm
        exact e ▸ List.mem_of_getElem? ha
  · split
    · rename_i c
      exact ⟨by simp [note, Mirror, c], same _ rfl rfl rfl⟩
    rename_i s c
    by_cases hl : lim ≤ f.rejected
    · rw [if_pos hl]; exact ⟨by simp [note, Mirror, c, hl], same _ rfl rfl rfl⟩
    rw [if_neg hl]
    have wf : ∀ g : Fn, g.keys = f.keys → g.held = f.held →
        g.sessions = f.sessions.set j (some { s with isOpen := false }) → g.Wf ∧ f.Stable g :=
      fun g e₁ e₂ e₃ => ⟨⟨fun s' hs => by
        rw [e₂]
        rcases List.mem_or_eq_of_mem_set (e₃ ▸ hs) with hs | hs
        · exact hw.held _ hs
        · obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 c
          cases hs; exact hw.held s (e ▸ List.mem_of_getElem? ha), fun i r hi => by
        rw [Fn.owner, e₁]; exact hw.owner i r (e₁ ▸ hi)⟩, .of_eq e₁ (e₂ ▸ fun _ => id)⟩
    rw [map_def, bind_assoc']
    refine .bind' fun ⟨⟨l, w⟩, _, tk'⟩ => ?_
    simp only [pure_bind']
    split
    · exact ⟨by simp [note, Mirror, c, hl, noteFinish_f], wf _ rfl rfl rfl⟩
    · rename_i is g hg
      split_ifs at hg
      rw [Fn.settle_eq hg]
      exact .map' fun _ => ⟨by simp [note, Mirror, c, hl, noteFinish_f], wf _ rfl rfl rfl⟩

end Sylvanite.Final.Uc
