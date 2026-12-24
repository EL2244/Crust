import Sylvanite.Proof.Math.Uc.QMixMid
import Sylvanite.Proof.Math.Uc.QRel
/-! Programs on an engine under the functionality's books, and how two sets of books are related. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Comp.Ends
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {c : Comp Q R α}

theorem map' {P' : β → Prop} (h : c.Ends P) {f : α → β} (e : ∀ a, P a → P' (f a)) : (f <$> c).Ends P' :=
  h.bind fun a ha => .pure _ (e a ha)

theorem of_map {P' : β → Prop} (c : Comp Q R α) {f : α → β} (e : ∀ a, P' (f a)) : (f <$> c).Ends P' :=
  (Ends.triv c).map' fun a _ => e a

theorem under (h : c.Ends P) (g : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    (c.sim g s).Ends fun o => P o.1 := by
  induction h generalizing s with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact Ends.bind' _ fun o => ih o.1 o.2
  | sample p k _ ih => exact .sample _ _ fun b => ih b s

theorem through (h : c.Ends P) (g : ∀ q, Comp Q' R' (R q)) : (c.subst g).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact Ends.bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem holds (h : c.Ends P) (g : ∀ q, σ → PMF (R q × σ)) (s) : ∀ o ∈ (c.run g s).support, P o.1 := by
  induction h generalizing s with
  | pure a ha => intro o ho; simp only [run_pure, PMF.mem_support_pure_iff] at ho; exact ho ▸ ha
  | query q k _ ih =>
    intro o ho
    rw [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨r, -, ho⟩ := ho
    exact ih r.1 r.2 o ho
  | sample p k _ ih =>
    intro o ho
    rw [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, -, ho⟩ := ho
    exact ih b s o ho
end Comp.Ends

theorem Joint.common {X τ α γ δ : Type} {RX : X → Type} {h h' : ∀ x, τ → PMF (RX x × τ)} {P : α → Prop}
    {w : X → ℕ} (hw : ∀ x t, w x = 0 → h x t = h' x t) {c : Comp X RX α} (hc : c.Ends P) (h0 : c.Cost w 0)
    {k : α → Comp X RX γ} {k' : α → Comp X RX δ} {Θ}
    (e : ∀ a, P a → Joint h h' Eq (k a) (k' a) Θ) : Joint h h' Eq (c >>= k) (c >>= k') Θ := by
  rintro u _ rfl
  have : ∀ u, c.run h u = c.run h' u := by
    clear hc
    induction c with
    | pure a => exact fun _ => rfl
    | sample p k ih => intro u; simp only [run_sample, fun b => ih b (h0.of_sample b)]
    | query q k ih =>
      intro u
      obtain ⟨h1, h2⟩ := h0.of_query
      simp only [run_query, hw q u (by omega), fun r => ih r (by simpa using h2 r)]
  rw [run_bind, run_bind, ← this]
  exact Lift.bind_same _ fun o ho => e _ (hc.holds h u o ho) _ _ rfl

namespace Final.Uc.Mix
open Quantum Model
variable {Q O : Type} {R : Q → Type} {Leak α β γ δ : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} {D : Dummy S}
  (Y : Engine M W Leak)

/-- A program on the engine, under the books `f`. -/
noncomputable def low (c : Front R Leak β) (t : Y.σ) (f : Fn) : W.M.Prog (β × Low Y) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (c.sim Y.serve t).sim access f

@[simp] theorem low_pure (a : β) (t f) : low Y (pure a) t f = pure (a, t, f) := rfl

theorem low_bind (c : Front R Leak β) (k : β → Front R Leak γ) (t f) :
    low Y (c >>= k) t f = low Y c t f >>= fun o => low Y (k o.1) o.2.1 o.2.2 := by
  simp only [low, sim_bind, map_def, bind_assoc', pure_bind']

theorem low_map (g : β → γ) (c : Front R Leak β) (t f) :
    low Y (g <$> c) t f = (fun o => (g o.1, o.2)) <$> low Y c t f := by
  simp only [map_def, low_bind]; rfl

theorem low_inner (q : SimQ) (t f) : low Y (inner q) t f = sim Y.toSimulator (.inr q) (t, f) := by
  simp only [low, inner, sim_ask]; rfl

theorem low_note (n t f) : low Y (note n) t f = ((), ·) <$> tell Y n (t, f) := by
  simp only [low, note, sim_ask, Engine.serve, sim_map, tell, Functor.map_map]

theorem low_hashed (P : Log Q R) (c : Comp Q R β) (t f) :
    low Y (hashed P c) t f = onOracle Y P c (t, f) := by
  induction c generalizing t f with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b t f)
  | query q k ih =>
    rw [onOracle, sim_query, hashed, subst_query]
    refine (low_bind ..).trans ?_
    congr 1
    · cases P.get q
      · simp only [Option.elim, low, sim_ask]; rfl
      · rfl
    · funext o; exact ih ..

abbrev Handler (W : World Q R O) (τ : Type) :=
  ∀ x : W.M.E ⊕ (Q ⊕ Point), τ → PMF (SumR W.M.RE (SumR R fun _ => O) x × τ)

open Classical in
/-- Counts classical reads at points in `Nm`. -/
noncomputable def wNm (Nm : Point → Prop) : W.M.E ⊕ (Q ⊕ Point) → ℕ
  | .inr (.inr p) => if Nm p then 1 else 0
  | _ => 0

/-- No point under this label is in `Nm`. -/
def Off (Nm : Point → Prop) (l : Option Bytes) : Prop := ∀ d ∈ l, ∀ r a, ¬ Nm (.other r (some d), a)

/-- Two handlers that differ at points which the engine does not read. -/
structure Apart {τ : Type} (Nm : Point → Prop) (h h' : Handler W τ) : Prop where
  other : ∀ p i, Nm p → p.1 ≠ .own i
  agree : ∀ q t, wNm Nm q = 0 → h q t = h' q t
  gate : ∀ L e, (W.gate L e).Cost (wNm Nm) 0
  step : ∀ q t, (Y.step q t).Cost (Sum.elim (wNm Nm) fun _ => 0) 0
  note : ∀ n t, (Y.note n t).Cost (Sum.elim (wNm Nm) fun _ => 0) 0
  finish : ∀ j r t, (Y.step (.inr (.finish j r)) t).Ends fun o => ∀ ls ∈ o.1.2, ∀ l ∈ ls, Off Nm l

section
variable {Y} {τ : Type} {Nm} {h h' : Handler W τ} (A : Apart Y Nm h h')
include A

theorem Apart.read {p : Point} (n : ¬ Nm p) : (read (W := W) p).Cost (wNm Nm) 0 :=
  (Cost.ask _).mono (by simp [wNm, n])

theorem Apart.own (i t x) : (Uc.read (W := W) (.own i, t, x)).Cost (wNm Nm) 0 :=
  A.read fun n => A.other _ i n rfl

theorem Apart.frame {c : W.M.Adv Triple (fun _ => Option O) β} {P} (hc : c.Ends P)
    (h0 : c.Cost (Sum.elim (wNm Nm) fun _ => 0) 0) {a f : Fn} (e₁ : a.corrupt = f.corrupt)
    (e₂ : a.tickets = f.tickets) {k : β × Fn → W.M.Prog γ} {k' : β × Fn → W.M.Prog δ} {Θ}
    (e : ∀ x tk, P x → Joint h h' Eq (k (x, { a with tickets := tk })) (k' (x, { f with tickets := tk })) Θ) :
    Joint h h' Eq (c.sim access a >>= k) (c.sim access f >>= k') Θ := by
  have e' : ({ corrupt := a.corrupt, tickets := a.tickets } : Fn) =
      { corrupt := f.corrupt, tickets := f.tickets } := by rw [e₁, e₂]
  rw [sim_access_frame c a, sim_access_frame c f, e']
  simp only [map_def, bind_assoc', pure_bind']
  refine .common A.agree (hc.under _ _) (Cost.sim ?_ h0 _) fun o ho => e _ _ ho
  rintro ((e | q | p) | ⟨i, t, x⟩) g
  · exact (A.gate _ _).map _
  · exact Cost.map (Cost.ask _) _
  · simp only [access]; split
    exacts [.pure _ _, Cost.map (Cost.ask _) _]
  · simp only [access]; split
    exacts [(A.own ..).map _, .pure _ _]

theorem Apart.low' {c : Front R Leak β} {P : β → Prop} (t) (hc : (c.sim Y.serve t).Ends fun o => P o.1)
    {a f : Fn} (e₁ : a.corrupt = f.corrupt)
    (e₂ : a.tickets = f.tickets) {k : β × Low Y → W.M.Prog γ} {k' : β × Low Y → W.M.Prog δ} {Θ}
    (e : ∀ x t tk, P x →
      Joint h h' Eq (k (x, t, { a with tickets := tk })) (k' (x, t, { f with tickets := tk })) Θ) :
    Joint h h' Eq (low Y c t a >>= k) (low Y c t f >>= k') Θ := by
  simp only [low, map_def, bind_assoc', pure_bind']
  refine A.frame hc (Cost.sim (w := fun _ => 0) ?_ (Cost.zero c) _) e₁ e₂ fun x tk hx => e _ _ _ hx
  rintro ((q | q) | n) t
  exacts [A.step _ _, A.step _ _, (A.note _ _).map _]

theorem Apart.low {c : Front R Leak β} {P : β → Prop} (hc : c.Ends P) (t)
    {a f : Fn} (e₁ : a.corrupt = f.corrupt)
    (e₂ : a.tickets = f.tickets) {k : β × Low Y → W.M.Prog γ} {k' : β × Low Y → W.M.Prog δ} {Θ}
    (e : ∀ x t tk, P x →
      Joint h h' Eq (k (x, t, { a with tickets := tk })) (k' (x, t, { f with tickets := tk })) Θ) :
    Joint h h' Eq (low Y c t a >>= k) (low Y c t f >>= k') Θ := A.low' t (hc.under _ _) e₁ e₂ e
end

theorem sim_simulator (u made) (q : Q ⊕ SimQ) (b : State D) (t f) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> ((fun o => (o.1.1, o.1.2, o.2)) <$>
      (fronted D u q (some made, b)).sim Y.serve t).sim access f =
    (fun o => (o.1.1, ((some made, o.1.2), o.2.1), o.2.2)) <$> low Y (front D made q b) t f := by
  simp only [fronted, boot, Option.elim, low, pure_bind, sim_map, Functor.map_map]; rfl

theorem sim_call (u made) (q : SimQ) (b : State D) (t f) :
    sim (simulator D Y u) (.inr q) (((some made, b), t), f) =
    (fun o => (o.1.1, ((some made, o.1.2), o.2.1), o.2.2)) <$> low Y (front D made (.inr q) b) t f :=
  sim_simulator Y u made (.inr q) b t f

/-! ### The relation -/

def Live (live : List (Option (Bytes × Bytes))) (r : Bytes) : Prop := ∃ pk, some (pk, r) ∈ live

variable (Len : D.St → ℕ → Prop) (Used : D.St → Prop) (made : List (Scheme.Given Leak))

def HeldRel (live : List (Option (Bytes × Bytes))) (ah : List (Option Bytes)) :
    Option (ℕ ⊕ S.CK) → Option Bytes → Prop
  | none, r => r = none
  | some (.inl k), r => ∃ x, r = some x ∧ ah[k]? = some r ∧ Live live x
  | some (.inr ck), r => r = some (S.cref ck) ∧ S.cref ck ∉ Inside.refs made

def SessRel (live : List (Option (Bytes × Bytes))) (as : List (Option Session))
    (bs : List (ℕ × (ℕ ⊕ D.St))) (j : ℕ) : Option (ℕ ⊕ Session × D.St) → Option Session → Prop
  | none, e => e = none
  | some (.inl i), e => ∃ x, e = some x ∧ as[i]? = some e ∧ Live live x.ref ∧ bs.lookup j = some (.inl i)
  | some (.inr (x, st)), e => ∃ o, e = some { x with isOpen := o } ∧ x.ref ∉ Inside.refs made ∧
      bs.lookup j = some (.inr st) ∧ if o then Len st x.inputs.length else Used st

structure Rel (s : Mid D) (a : Fn) (b : State D) (f : Fn) : Prop where
  corrupt : a.corrupt = f.corrupt
  tickets : a.tickets = f.tickets
  answers : a.answers = f.answers
  akeys : a.keys = made.map (·.2.map Prod.snd)
  distinct : ∀ (i j : ℕ) r, a.keys[i]? = some (some r) → a.keys[j]? = some (some r) → i = j
  fkeys : f.keys = s.live.map (·.map Prod.snd)
  sub : ∀ (i : ℕ) r, f.keys[i]? = some (some r) → a.keys[i]? = some (some r)
  live : b.live = s.live
  labels : b.labels = s.labels
  held : b.held = s.held
  loads : b.loads = s.loads ∧ s.loads = a.held.length
  starts : b.starts = s.starts ∧ s.starts = a.sessions.length
  valid : b.valid = s.valid
  patch : b.patch = s.patch
  rejected : f.rejected = s.rejected
  named : f.named = s.named
  anamed : a.named = b.named ++ (made.filterMap Prod.snd).reverse
  fheld : List.Forall₂ (HeldRel made s.live a.held) s.held f.held
  len : f.sessions.length = s.sessions.length
  sess : ∀ j x, s.sessions[j]? = some x → ∃ e, f.sessions[j]? = some e ∧
    SessRel Len Used made s.live a.sessions b.sessions j x e
  inj : ∀ (j j' i : ℕ), s.sessions[j]? = some (some (.inl i)) → s.sessions[j']? = some (some (.inl i)) → j = j'
  onto : ∀ (i : ℕ) e, a.sessions[i]? = some (some e) → ∃ j : ℕ, s.sessions[j]? = some (some (.inl i))

variable {Len Used made} {s : Mid D} {a : Fn} {b : State D} {f : Fn} (h : Rel Len Used made s a b f)
include h

theorem Rel.tk (tk) : Rel Len Used made s { a with tickets := tk } b { f with tickets := tk } :=
  { h with tickets := rfl }

theorem Rel.live_idx {r} (l : Live s.live r) : ∃ i : ℕ, f.keys[i]? = some (some r) := by
  obtain ⟨pk, l⟩ := l
  obtain ⟨i, e⟩ := List.getElem?_of_mem l
  exact ⟨i, by simp [h.fkeys, e]⟩

theorem Rel.mem_refs {r} : r ∈ Inside.refs made ↔ some r ∈ a.keys := by
  simp [h.akeys, Inside.refs]

theorem Rel.live_refs {r} (l : Live s.live r) : r ∈ Inside.refs made :=
  let ⟨_, e⟩ := h.live_idx l; h.mem_refs.2 (List.mem_of_getElem? (h.sub _ _ e))

theorem Rel.owner_live {r} (l : Live s.live r) : f.owner r = a.owner r := by
  obtain ⟨i, e⟩ := h.live_idx l
  have key : ∀ l : List (Option Bytes), l[i]? = some (some r) →
      (∀ j : ℕ, l[j]? = some (some r) → j = i) → l.idxOf? (some r) = some i := fun l e u => by
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 e
    refine List.idxOf?_eq_some_iff.2 ⟨hi, e, fun j hj e' => ?_⟩
    exact hj.ne (u j (by rw [← e']; exact List.getElem?_eq_getElem _))
  rw [Fn.owner, Fn.owner, key _ e fun j ej => h.distinct _ _ _ (h.sub _ _ ej) (h.sub _ _ e),
    key _ (h.sub _ _ e) fun j ej => h.distinct _ _ _ ej (h.sub _ _ e)]

theorem Rel.owner_other {r} (l : r ∉ Inside.refs made) : f.owner r = none := by
  rw [Fn.owner, List.idxOf?_eq_none_iff]
  intro m
  obtain ⟨i, e⟩ := List.getElem?_of_mem m
  exact l (h.mem_refs.2 (List.mem_of_getElem? (h.sub _ _ e)))

theorem Rel.back {j : ℕ} {e} (ej : f.sessions[j]? = some e) : ∃ x, s.sessions[j]? = some x ∧
    SessRel Len Used made s.live a.sessions b.sessions j x e := by
  have : j < s.sessions.length := h.len ▸ (List.getElem?_eq_some_iff.1 ej).1
  obtain ⟨e', h1, h2⟩ := h.sess j _ (List.getElem?_eq_getElem this)
  cases ej.symm.trans h1
  exact ⟨_, List.getElem?_eq_getElem this, h2⟩

theorem Rel.started (pre) {r} (l : r ∈ Inside.refs made) (t p) :
    f.started pre r t p = a.started pre r t p := by
  rw [Bool.eq_iff_iff]
  simp only [Fn.started, List.any_eq_true, Option.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, m, e, rfl, he⟩
    obtain ⟨j, ej⟩ := List.getElem?_of_mem m
    obtain ⟨x, -, hx⟩ := h.back ej
    rcases x with _ | i | ⟨x, st⟩
    · cases hx
    · obtain ⟨_, -, hx, -⟩ := hx; exact ⟨_, List.mem_of_getElem? hx, e, rfl, he⟩
    · obtain ⟨o, hx, n, -⟩ := hx
      cases hx; cases he; exact absurd l n
  · rintro ⟨_, m, e, rfl, he⟩
    obtain ⟨i, ei⟩ := List.getElem?_of_mem m
    obtain ⟨j, ej⟩ := h.onto i e ei
    obtain ⟨e', h1, x, rfl, h2, -⟩ := h.sess j _ ej
    cases ei.symm.trans h2
    exact ⟨_, List.mem_of_getElem? h1, e, rfl, he⟩

theorem Rel.key_some {i : ℕ} (l : (s.live.getD i none).isSome) :
    ∃ r, f.keys[i]? = some (some r) ∧ a.keys[i]? = some (some r) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 l
  have : f.keys[i]? = some (some k.2) := by
    rw [List.getD_eq_getElem?_getD] at e
    rw [h.fkeys, List.getElem?_map]
    cases e' : s.live[i]? with
    | none => simp [e'] at e
    | some x => simp only [e', Option.getD_some] at e; simp [e]
  exact ⟨_, this, h.sub _ _ this⟩

theorem Rel.key_none {i : ℕ} (l : ¬ (s.live.getD i none).isSome) : f.keys[i]?.join = none := by
  rw [List.getD_eq_getElem?_getD] at l
  rw [h.fkeys, List.getElem?_map]
  cases e' : s.live[i]? with
  | none => rfl
  | some x => cases x <;> simp_all

end Final.Uc.Mix
end Sylvanite
