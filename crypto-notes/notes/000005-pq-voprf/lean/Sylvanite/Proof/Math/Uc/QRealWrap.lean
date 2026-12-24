import Sylvanite.Proof.Math.Uc.QRealDefs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! With real clients on inputs of their own, the middle world is the wrapper on the real servers. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} {M : Model Q R}

namespace ToWrapper
section ev
variable {G σ τ β γ : Type} {RG : G → Type} (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
  (h : ∀ q, σ → Comp Q R (RG q × σ))

/-- One program against honest parties under H. -/
noncomputable def ev (c : M.Adv G RG β) (s : σ) (t : τ) : PMF ((β × σ) × τ) :=
  (serve h c s).run (M.at H e t₀).step t

theorem ev_pure (a : β) (s t) : ev H e t₀ h (.pure a) s t = PMF.pure ((a, s), t) := rfl
theorem ev_bind (c : M.Adv G RG β) (f : β → M.Adv G RG γ) (s t) :
    ev H e t₀ h (c >>= f) s t = (ev H e t₀ h c s t).bind fun o => ev H e t₀ h (f o.1.1) o.1.2 o.2 := by
  unfold ev; rw [serve_bind]; exact run_bind ..
theorem ev_map (c : M.Adv G RG β) (f : β → γ) (s t) :
    ev H e t₀ h (f <$> c) s t = (ev H e t₀ h c s t).bind fun o => PMF.pure ((f o.1.1, o.1.2), o.2) :=
  ev_bind H e t₀ h c (fun a => .pure (f a)) s t
theorem ev_call (q : G) (s t) :
    ev H e t₀ h (call q) s t = ((h q s).eval H).bind fun o => PMF.pure (o, t) := by
  unfold ev; rw [serve_call]; exact at_hon ..
theorem ev_hon (c : Comp Q R β) (s t) :
    ev H e t₀ h (alone (hon c)) s t = (c.eval H).bind fun a => PMF.pure ((a, s), t) := by
  unfold ev; rw [serve_alone, ← hon_map, at_hon, eval_map, PMF.map_comp]; rfl
theorem ev_coin (p : PMF β) (s t) :
    ev H e t₀ h (coin p) s t = p.bind fun a => PMF.pure ((a, s), t) :=
  (ev_hon H e t₀ h (coin p) s t).trans (by simp)
end ev

theorem drive_at {G σ τ β : Type} {RG : G → Type} (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ))
    (t : τ) (g : ∀ q, σ → M.Prog (RG q × σ)) (A : M.Adv G RG β) (s : σ) :
    drive (M := M) g A s = drive (M := M.at H e t) g A s := by
  unfold drive; congr 1; funext q s; cases q <;> rfl

/-! ### Lists -/

theorem lookup_put {β} (l : List (ℕ × β)) (j j' : ℕ) (b : β) :
    ((j, b) :: l.filter (·.1 ≠ j)).lookup j' = if j' = j then some b else l.lookup j' := by
  by_cases e : j' = j
  · simp [e]
  · rw [if_neg e, List.lookup_cons, beq_false_of_ne e]
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨a, c⟩ := x
      by_cases h : a = j
      · subst h; simpa [List.lookup_cons, beq_false_of_ne e] using ih
      · rw [List.filter_cons_of_pos (by simpa using h), List.lookup_cons, List.lookup_cons]
        cases j' == a; exacts [ih, rfl]

theorem owner_append {l : List (Option Bytes)} {a i} (h : l.idxOf? a = some i) (l') :
    (l ++ l').idxOf? a = some i := by
  simp only [List.idxOf?] at h ⊢
  rw [List.findIdx?_append, h]; rfl

theorem get_of_owner {l : List (Option Bytes)} {a i} (h : l.idxOf? a = some i) : l[i]? = some a := by
  obtain ⟨hi, e, -⟩ := List.idxOf?_eq_some_iff.1 h
  rw [List.getElem?_eq_getElem hi, e]

theorem get_append {β} {l : List β} {i : ℕ} {a} (h : l[i]? = some a) (l') : (l ++ l')[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

def erase {St} (e : ℕ × Own St) : ℕ × Own Unit :=
  (e.1, ⟨e.2.i, e.2.tag, e.2.lens, e.2.req, e.2.xs, (), (), e.2.reply⟩)

theorem erase_put {St} (l : List (ℕ × Own St)) (x : ℕ × Own St) :
    (x :: l.filter (·.1 ≠ x.1)).map erase = erase x :: (l.map erase).filter (·.1 ≠ x.1) := by
  rw [List.map_cons, List.filter_map]; rfl

theorem lookup_erase {St} (l : List (ℕ × Own St)) (j) :
    (l.map erase).lookup j = (l.lookup j).map fun e => (erase (j, e)).2 := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨a, c⟩ := x; simp only [List.map_cons, erase, List.lookup_cons] at ih ⊢; split <;> simp [ih]

theorem mem_lookup {β} {l : List (ℕ × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨x, y⟩ := x
    by_cases e : a = x
    · subst e; simp at h; simp [h]
    · simp [List.lookup_cons, beq_false_of_ne e] at h; simp [ih h]

variable [Fintype O] [Nonempty O] {K : Kit S O}

theorem nonces_length {n xs} (h : xs ∈ (nonces K n).support) : xs.length = n := by
  induction n generalizing xs with
  | zero => simpa [nonces] using h
  | succ n ih =>
    simp only [nonces, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨y, -, l, hl, rfl⟩ := h
    simp [ih hl]

/-! ### Values and tests -/

/-- Evaluation and its test under H. -/
def Val (H : ∀ q, R q) (val : S.SK → Bytes → Bytes → Option Bytes) : Prop :=
  ∀ sk t x, (∃ l, Gives H (S.evaluate sk t x) (l, val sk t x)) ∧
    ∀ y, ∃ l, Gives H (S.verify sk t x y) (l, decide (val sk t x = some y))

theorem exists_val {L : S.Last} {H} (h : S.LastLaws L H) : ∃ val, Val (S := S) H val := by
  have : ∀ sk t x, ∃ v : Option Bytes, (∃ l, Gives H (S.evaluate sk t x) (l, v)) ∧
      ∀ y, ∃ l, Gives H (S.verify sk t x y) (l, decide (v = some y)) := fun sk t x => by
    obtain ⟨o, -, -, l, l', ok, a, -, -, -, b⟩ := h.point sk t x
    exact ⟨_, ⟨l, a⟩, fun y => (b y).imp fun _ c => c.1⟩
  choose val hv using this
  exact ⟨val, hv⟩

section
variable {τ : Type} {H : ∀ q, R q} {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ t : τ}
  {val : S.SK → Bytes → Bytes → Option Bytes} (hv : Val H val) {sv : S.Servers} {i : ℕ} {sk : S.SK} {pk : Bytes}
  (hk : sv.keys[i]? = some (some (sk, pk)))

include hv hk
theorem ev_values (tag xs cl) :
    ev H e t₀ (both S.servers (S.clients ⊤)) (values i tag xs) (sv, cl) t = PMF.pure ((xs.map (val sk tag), sv, cl), t) := by
  unfold values
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, a⟩ := (hv sk tag x).1
    simp [List.mapM_cons, ev_bind, toS, ev_call, both, Scheme.servers, Scheme.onKey, hk, a,
      PMF.pure_map] at ih ⊢
    simp [ih, ev_pure]

theorem ev_valuesR (tag) (xs : List Bytes) :
    ev H e t₀ S.servers (xs.mapM fun x => Prod.snd <$> srv (.value i tag x)) sv t =
      PMF.pure ((xs.map (val sk tag), sv), t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, a⟩ := (hv sk tag x).1
    simp [List.mapM_cons, ev_bind, srv, ev_call, Scheme.servers, Scheme.onKey, hk, a,
      PMF.pure_map] at ih ⊢
    simp [ih, ev_pure]

theorem ev_checkList (tag) (l : List (Bytes × Bytes)) (cl) :
    ev H e t₀ (both S.servers (S.clients ⊤)) (l.mapM fun xy => Prod.snd <$> toS (.check i tag xy.1 xy.2)) (sv, cl) t =
      PMF.pure ((l.map fun xy => decide (val sk tag xy.1 = some xy.2), sv, cl), t) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, a⟩ := (hv sk tag x.1).2 x.2
    simp [List.mapM_cons, ev_bind, toS, ev_call, both, Scheme.servers, Scheme.onKey, hk, a,
      PMF.pure_map] at ih ⊢
    simp [ih, ev_pure]

theorem ev_testList (tag) (l : List (Bytes × Bytes)) (w) :
    ev H e t₀ S.servers (wrap lowReal (l.mapM fun xy => low (.test (i, tag, xy.1) xy.2)) w) sv t =
      PMF.pure (((l.map fun xy => decide (val sk tag xy.1 = some xy.2), w), sv), t) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, a⟩ := (hv sk tag x.1).2 x.2
    simp [List.mapM_cons, ev_bind, low, lowReal, srv, ev_call, Scheme.servers, Scheme.onKey, hk, a,
      PMF.pure_map] at ih ⊢
    simp [ih, ev_pure]

omit hv hk in
theorem wrap_hides (tag) (xs : List Bytes) (w : Bytes × List Triple) :
    wrap (M := M) (lowReal (Leak := Leak)) (xs.mapM fun x => low (.hide (i, tag, x))) w =
      .pure (xs.map fun _ => (), w.1, (xs.map (i, tag, ·)).reverse ++ w.2) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, low, lowReal] at ih ⊢; simp [ih]
end

/-! ### The invariant -/

abbrev Left (S : Scheme Q R Leak) := Mid × S.Servers × S.Clients
abbrev Right (S : Scheme Q R Leak) := Outer S × S.Servers

/-- The client key of honest key i. -/
def Canon (H : ∀ q, R q) (sv : S.Servers) (i : ℕ) (sk : S.SK) (ck : S.CK) : Prop :=
  ∃ pk l, sv.keys[i]? = some (some (sk, pk)) ∧ Made S H sk pk ∧
    Gives H (S.validate pk (some (S.ref sk))) (l, some ck)

def Started (H : ∀ q, R q) (val : S.SK → Bytes → Bytes → Option Bytes) (sv : S.Servers) (e : Own S.St) : Prop :=
  ∃ sk ck l, Canon H sv e.i sk ck ∧ May H (S.blind ck e.tag e.xs) (l, some (e.req, e.st₀)) ∧
    (∀ x ∈ e.xs, (val sk e.tag x).isSome) ∧ e.xs.length = S.nOut ∧ e.lens.length = S.nOut

structure Inv (H : ∀ q, R q) (val : S.SK → Bytes → Bytes → Option Bytes) (x : Left S) (y : Right S) : Prop where
  sv : x.2.1 = y.2
  f : x.1.f = y.1.f
  keys : x.1.keys = y.1.core.keys
  hidden : x.1.hidden = y.1.low.2
  off : y.1.off = false
  failed : y.1.core.failed = false
  ck : x.2.2.keys = y.1.core.clients.keys
  valid : x.2.2.valid = y.1.core.clients.valid
  sess : x.1.sessions = y.1.core.sessions.map erase
  len : x.2.2.sessions.length = y.1.f.sessions.length
  fkeys : y.1.f.keys = y.1.core.keys.map (·.map Prod.snd)
  skeys : y.1.core.keys = y.2.keys.map (·.map fun k => (k.2, S.ref k.1))
  made : ∀ k, some k ∈ y.2.keys → Made S H k.1 k.2
  masters : ∀ m ∈ y.2.masters, m.2 ∈ S.master.support
  held : y.1.f.held = y.1.core.clients.keys.map (·.map S.cref)
  canon : ∀ ck, some ck ∈ y.1.core.clients.keys → ∃ i sk, y.1.f.owner (S.cref ck) = some i ∧ Canon H y.2 i sk ck
  started : ∀ e ∈ y.1.core.sessions, Started H val y.2 e.2
  uniq : ∀ e ∈ y.1.core.sessions, y.1.core.sessions.lookup e.1 = some e.2
  lt : ∀ e ∈ y.1.core.sessions, e.1 < y.1.f.sessions.length
  link : ∀ (j : ℕ) s, y.1.f.sessions[j]? = some (some s) → ∃ e a, y.1.core.sessions.lookup j = some e ∧
    x.2.2.sessions[j]? = some (some (a, e.st)) ∧ y.1.f.owner s.ref = some e.i ∧ s.inputs.length = S.nOut

variable {C : S.ClientSim} {L : S.Last} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {τ : Type} {H : ∀ q, R q} {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ t : τ}
  {val : S.SK → Bytes → Bytes → Option Bytes} {lim : ℕ∞} {x : Left S} {y : Right S}

/-- The claim for one call. -/
def Step (K : Kit S O) (H : ∀ q, R q) (val : S.SK → Bytes → Bytes → Option Bytes) (e : ∀ x : M.E, τ → PMF (M.RE x × τ))
    (t₀ t : τ) (lim : ℕ∞) (x : Left S) (y : Right S) (q : Call fun _ : Q => False) : Prop :=
  Lift (fun o o' => o.1.1.2.m.any = true ∨
      (o.1.1.1 = o'.1.1.1 ∧ Inv H val (o.1.1.2, o.1.2) (o'.1.1.2, o'.1.2) ∧ o.2 = o'.2)) 0
    (ev H e t₀ (both S.servers (S.clients ⊤)) (mid K true lim q x.1) x.2 t)
    (ev H e t₀ S.servers (outer K lim q y.1) y.2 t)

theorem Inv.key (h : Inv H val x y) {i : ℕ} (hi : y.1.f.keys[i]?.join ≠ none) :
    ∃ sk pk, y.2.keys[i]? = some (some (sk, pk)) ∧ y.1.core.keys[i]?.join = some (pk, S.ref sk) := by
  rw [h.fkeys] at hi; rw [h.skeys] at hi ⊢
  rcases e : y.2.keys[i]? with _ | _ | ⟨sk, pk⟩ <;> simp [e] at hi ⊢

theorem Inv.touch (h : Inv H val x y) (p) : (x.1.touch p).m.any = true ∨
    Inv H val (x.1.touch p, x.2) (y.1.touch p, y.2) := by
  by_cases hp : p ∈ y.1.low.2
  · left; simp [Mid.touch, Marks.any, Marks.rare, h.hidden, hp]
  · exact .inr { h with off := by simp [Outer.touch, h.off, hp] }

theorem any_touch (s : Mid) (p) (h : s.m.any = true) : (s.touch p).m.any = true := by
  simp only [Mid.touch, Marks.any, Marks.rare, Bool.or_eq_true] at h ⊢; tauto

theorem any_touches (i t) (xs : List Bytes) (s : Mid) (h : s.m.any = true) :
    (xs.foldl (fun s x => s.touch (i, t, x)) s).m.any = true := by
  induction xs generalizing s with
  | nil => exact h
  | cons a xs ih => exact ih _ (any_touch s _ h)

theorem Inv.touches (i t) (xs : List Bytes) {x : Left S} {y : Right S} (h : Inv H val x y) :
    (xs.foldl (fun s x => s.touch (i, t, x)) x.1).m.any = true ∨
    Inv H val (xs.foldl (fun s x => s.touch (i, t, x)) x.1, x.2)
      (xs.foldl (fun s x => s.touch (i, t, x)) y.1, y.2) := by
  induction xs generalizing x y with
  | nil => exact .inr h
  | cons a xs ih => exact (h.touch (i, t, a)).elim (fun b => .inl (any_touches i t xs _ b)) fun b => ih b

theorem step_simple (h : Inv H val x y) (i : ℕ) : Step K H val e t₀ t lim x y (.corrupt i) ∧
    Step K H val e t₀ t lim x y (.upkeep i) ∧ (∀ a b, Step K H val e t₀ t lim x y (.value i a b)) ∧
    ∀ a b c, Step K H val e t₀ t lim x y (.check i a b c) := by
  obtain ⟨m, sv, cl⟩ := x
  obtain ⟨o, sv'⟩ := y
  obtain rfl : sv = sv' := h.sv
  have hf : m.f = o.f := h.f
  by_cases hi : o.f.keys[i]?.join = none
  · refine ⟨?_, ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩ <;>
      simp only [Step, mid, outer, hf, hi, if_true] <;> exact .pure (.inr ⟨rfl, h, rfl⟩)
  obtain ⟨sk, pk, hk, -⟩ := h.key hi
  dsimp only at hk
  refine ⟨?_, ?_, fun a b => ?_, fun a b c => ?_⟩ <;>
    simp [Step, mid, outer, hf, hi, Outer.run, core, low, lowReal, toS, srv, ev_map, ev_call, both,
      Scheme.servers, Scheme.onKey, hk, PMF.bind_map, PMF.pure_map, Function.comp_def]
  · exact .pure (.inr ⟨rfl, { h with f := rfl }, rfl⟩)
  · exact .bind_same _ fun _ _ => .pure (.inr ⟨rfl, h, rfl⟩)
  · exact .bind_same _ fun _ _ => .pure (by exact (h.touch (i, a, b)).imp_right fun z => ⟨rfl, z, rfl⟩)
  · exact .bind_same _ fun _ _ => .pure (by exact (h.touch (i, a, b)).imp_right fun z => ⟨rfl, z, rfl⟩)

theorem Canon.grow {sv sv' : S.Servers} {k} (e : sv'.keys = sv.keys ++ k) {i sk ck} (h : Canon H sv i sk ck) :
    Canon H sv' i sk ck := by
  obtain ⟨pk, l, a, b⟩ := h
  exact ⟨pk, l, e ▸ get_append a _, b⟩

theorem key_step (hl : Laws C L K reply setLens H) {sv : S.Servers} (hm : ∀ m ∈ sv.masters, m.2 ∈ S.master.support)
    (src) {o} (ho : May H (S.servers (.key src) sv) o) : ∃ k : Option (S.SK × Bytes), o.2.keys = sv.keys ++ [k] ∧
    o.1.2 = k.map (fun k => (k.2, S.ref k.1)) ∧ (∀ a ∈ k, Made S H a.1 a.2) ∧
    ∀ m ∈ o.2.masters, m.2 ∈ S.master.support := by
  have seed : ∀ p, May H (S.newSeed src sv) p → p.2.keys = sv.keys ∧ (∀ s ∈ p.1, s ∈ S.seed.support) ∧
      ∀ m ∈ p.2.masters, m.2 ∈ S.master.support := by
    intro p hp
    rcases src with _ | ⟨j, lab⟩
    · simp only [May, Scheme.newSeed, eval_map, eval_coin, PMF.mem_support_map_iff] at hp
      obtain ⟨s, hs, rfl⟩ := hp
      exact ⟨rfl, by simpa using hs, hm⟩
    · simp only [May, Scheme.newSeed] at hp
      split_ifs at hp
      · obtain rfl : p = (none, sv) := by simpa using hp
        exact ⟨rfl, by simp, hm⟩
      simp only [eval_bind, eval_coin, PMF.mem_support_bind_iff] at hp
      obtain ⟨⟨m, ms⟩, h1, s, h2, h3⟩ := hp
      have : m ∈ S.master.support ∧ ∀ a ∈ ms, a.2 ∈ S.master.support := by
        cases g : sv.masters.get j with
        | some r =>
          rw [ro_of_some _ g, PMF.mem_support_pure_iff] at h1; cases h1
          exact ⟨hm _ (Log.mem_of_get g), hm⟩
        | none =>
          rw [ro_of_none _ g, PMF.mem_support_map_iff] at h1
          obtain ⟨r, hr, h1⟩ := h1; cases h1
          exact ⟨hr, List.forall_mem_cons.2 ⟨hr, hm⟩⟩
      obtain ⟨s', hs', g⟩ := hl.derive m this.1 lab
      rw [g, PMF.mem_support_pure_iff] at h2
      subst h2
      obtain rfl := (PMF.mem_support_pure_iff ..).1 h3
      exact ⟨rfl, by simpa using hs', this.2⟩
  simp only [May, Scheme.servers, eval_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨s, sv'⟩, h1, h2⟩ := ho
  obtain ⟨a, b, c⟩ := seed _ h1
  cases s with
  | none =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h2
    exact ⟨none, congrArg (· ++ _) a, rfl, by simp, c⟩
  | some s =>
    simp only [eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨⟨l, k⟩, h3, h4⟩ := h2
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h4
    exact ⟨k, congrArg (· ++ _) a, rfl, fun z hz => ⟨s, b s rfl, l, by cases hz; exact h3⟩, c⟩

theorem step_key (hl : Laws C L K reply setLens H) (h : Inv H val x y) (src) :
    Step K H val e t₀ t lim x y (.key src) := by
  obtain ⟨m, sv, cl⟩ := x
  obtain ⟨o, sv'⟩ := y
  obtain rfl : sv = sv' := h.sv
  have hf : m.f = o.f := h.f
  simp only [Step, mid, outer, hf, Outer.run, core, low, lowReal, toS, srv, ev_map, ev_call, both, wrap_map,
    wrap_call, eval_map, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine .bind_same _ fun r hr => .pure ?_
  obtain ⟨k, h1, h2, h3, h4⟩ := key_step hl h.masters src hr
  by_cases b : (r.1.2.any fun k => some k.2 ∈ o.f.keys ∨ some k.2 ∈ o.f.held ∨ o.f.named.lookup k.1 ≠ none) = true
  · left; simp only [Marks.any, Marks.rare, b]; simp
  refine .inr ⟨rfl, { h with
    sv := rfl, f := rfl, keys := congrArg (· ++ _) h.keys, off := ?_, fkeys := ?_, skeys := ?_, made := ?_
    masters := h4, canon := fun ck c => ?_, started := fun e c => ?_, link := fun j s c => ?_ }, rfl⟩
  · exact Bool.or_eq_false_iff.2 ⟨h.off, by simpa using b⟩
  · simpa using h.fkeys
  · have := h.skeys; simp_all
  · intro a ha
    rcases List.mem_append.1 (h1 ▸ ha) with z | z
    exacts [h.made a z, h3 a (by simpa [eq_comm] using z)]
  · obtain ⟨i, sk, a, b⟩ := h.canon ck c
    exact ⟨i, sk, owner_append a _, b.grow h1⟩
  · obtain ⟨sk, ck, l, a, b⟩ := h.started e c
    exact ⟨sk, ck, l, a.grow h1, b⟩
  · obtain ⟨e, a, a1, a2, a3, a4⟩ := h.link j s c
    exact ⟨e, a, a1, a2, owner_append a3 _, a4⟩

theorem load_step (hl : Laws C L K reply setLens H) (ld) {cl cl' : S.Clients} (hv : cl.valid = cl'.valid) :
    Lift (fun o o' => ∃ k : Option S.CK, o.1 = o'.1 ∧ o.1.2 = k.map S.cref ∧ o.2.keys = cl.keys ++ [k] ∧
      o'.2.keys = cl'.keys ++ [k] ∧ o.2.valid = o'.2.valid ∧ o.2.sessions = cl.sessions ∧
      ∀ ck ∈ k, ∀ sk pk l ck', S.cref ck = S.ref sk → Made S H sk pk → Gives H (S.validate pk (some (S.ref sk))) (l, some ck') →
        May H (differs S pk ld) false → ck' = ck) 0
      ((S.clients ⊤ (.load ld) cl).eval H) ((S.clients ⊤ (.load ld) cl').eval H) := by
  rcases ld with ⟨pk, r⟩ | ⟨sh, r⟩
  · obtain ⟨⟨l, k⟩, g⟩ := hl.key.validate pk r
    simp only [Scheme.clients, eval_bind, g, PMF.pure_bind]
    refine .pure ⟨k, rfl, rfl, rfl, rfl, congrArg (· ++ _) hv, rfl, fun ck c sk pk' l' ck' e _ g' d => ?_⟩
    cases c
    obtain rfl : pk = pk' := by simpa [May, differs] using d
    exact hl.key.same _ _ _ _ _ _ _ g' g ((hl.pinned _ _ _ _ g').trans e.symm)
  · simp only [Scheme.clients, hv]
    split_ifs
    swap
    · exact .pure ⟨none, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    obtain ⟨⟨l, k⟩, g⟩ := hl.key.stored sh r
    simp only [eval_bind, g, PMF.pure_bind]
    refine .pure ⟨k, rfl, rfl, rfl, rfl, rfl, rfl, fun ck c sk pk' l' ck' e _ g' d => ?_⟩
    cases c
    obtain ⟨o, g2⟩ := hl.key.shorten pk'
    obtain rfl : o = some sh := by simpa [May, differs, g2, PMF.pure_map] using d
    have e1 := hl.pinned _ _ _ _ g'
    have e2 := hl.pinnedShort _ _ _ _ g
    exact (hl.key.short _ _ _ _ _ _ _ g' g2 (by rwa [e1, ← e, e2])).symm

theorem step_load (hl : Laws C L K reply setLens H) (h : Inv H val x y) (ld) :
    Step K H val e t₀ t lim x y (.cli (.load ld)) := by
  obtain ⟨m, sv, cl⟩ := x
  obtain ⟨o, sv'⟩ := y
  obtain rfl : sv = sv' := h.sv
  have hf : m.f = o.f := h.f
  have hkeys : m.keys = o.core.keys := h.keys
  simp only [Step, mid, outer, hf, hkeys, Outer.run, core, toC, ev_map, ev_bind, ev_call, ev_hon, both, wrap_map,
    wrap_alone, eval_map, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [← add_zero (0 : ℝ≥0∞)]
  refine (load_step hl ld h.valid).bind ?_
  rintro ⟨r, c⟩ - ⟨r', c'⟩ - ⟨k, rfl, h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  have fin : ∀ d : Bool, (d = false → ∀ ck ∈ k, ∀ i, o.f.owner (S.cref ck) = some i → ∃ sk, Canon H sv i sk ck) →
      Lift (fun o o' => o.1.1.2.m.any = true ∨
        (o.1.1.1 = o'.1.1.1 ∧ Inv H val (o.1.1.2, o.1.2) (o'.1.1.2, o'.1.2) ∧ o.2 = o'.2)) 0
      (PMF.pure (((r, { m with
        f := { o.f with held := o.f.held ++ [r.2], named := naming ld r.2 ++ o.f.named }, keys := o.core.keys
        m.alien := m.m.alien || r.2.any fun k => some k ∉ o.f.keys
        m.other := m.m.other || d
        m.odd := m.m.odd || r.2.any fun k => ¬ (o.f.wanted ld).all (· = k) }), sv, c), t))
      (PMF.pure (((r, { o with
        core := { o.core with clients := c' }
        f := { o.f with held := o.f.held ++ [r.2], named := naming ld r.2 ++ o.f.named }
        off := o.off || r.2.any fun k => some k ∉ o.f.keys ∨ ¬ (o.f.wanted ld).all (· = k) }), sv), t)) := by
    intro d hd
    refine .pure ?_
    refine (Bool.eq_false_or_eq_true _).imp_right fun b => ?_
    simp only [Marks.any, Marks.rare, Bool.or_eq_false_iff] at b
    refine ⟨rfl, { h with
      sv := rfl, f := rfl, keys := rfl, off := ?_, ck := ?_, valid := h4, len := h5 ▸ h.len, held := ?_
      canon := fun ck c => ?_, link := h5 ▸ h.link }, rfl⟩
    · have := h.off; cases hr : r.2 <;> simp_all
      exact b.2.2
    · exact h2.trans ((congrArg (· ++ _) h.ck).trans h3.symm)
    · have := h.held; simp_all
    · rcases List.mem_append.1 (h3 ▸ c) with z | z
      · exact h.canon ck z
      obtain rfl : some ck = k := by simpa using z
      have : some (S.cref ck) ∈ o.f.keys := by simpa [h1] using b.1.1.1.1.1.1.2
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 this)
      exact ⟨i, (hd b.1.1.1.1.2.2 ck rfl i hi).imp fun _ z => ⟨hi, z⟩⟩
  split
  · rename_i kk hk
    simp only [ev_bind, ev_hon, PMF.bind_bind, PMF.pure_bind, ev_pure, pure_def]
    refine .bind_left fun d hd => fin d ?_
    rintro rfl ck rfl i hi
    have g := get_of_owner hi
    obtain ⟨sk, pk, a, b⟩ := h.key (i := i) (by simp [g])
    have e : S.cref ck = S.ref sk := by
      have := h.fkeys; have := h.skeys; dsimp only at *; simp_all
    obtain rfl : (pk, S.ref sk) = kk := by simpa [h1, hi, b] using hk
    have md := h.made _ (List.mem_of_getElem? a)
    obtain ⟨s, hs, l, hg⟩ := md
    obtain ⟨l', ck', g', -⟩ := hl.honest.loads s hs l sk pk hg
    obtain rfl := h6 ck rfl sk pk l' ck' e ⟨s, hs, l, hg⟩ g' hd
    exact ⟨sk, pk, l', a, ⟨s, hs, l, hg⟩, g'⟩
  · rename_i hk
    simp only [ev_bind, PMF.pure_bind, ev_pure, pure_def]
    refine fin false ?_
    rintro - ck rfl i hi
    obtain ⟨sk, pk, a, b⟩ := h.key (i := i) (by simp [get_of_owner hi])
    simp [h1, hi, b] at hk

theorem find_erase (h : Inv H val x y) (i tag req) :
    x.1.find S i tag req = (y.1.core.find i tag req).map erase := by
  rw [Mid.find, h.sess, List.find?_map]; rfl

/-- Replacing session j by one with the same data. -/
theorem Inv.put (h : Inv H val x y) {j e e'} (he : y.1.core.sessions.lookup j = some e)
    (hs : Started H val y.2 e') (hi : e'.i = e.i) {cs} (hl : cs.length = x.2.2.sessions.length)
    (hc : ∀ j', j' ≠ j → cs[j']? = x.2.2.sessions[j']?) (hj : ∀ a, x.2.2.sessions[j]? = some (some (a, e.st)) →
      cs[j]? = some (some (a, e'.st))) (acc rej) :
    Inv H val (x.1.put j (erase (j, e')).2, x.2.1, { x.2.2 with sessions := cs, accepted := acc, rejected := rej })
      ({ y.1 with core := y.1.core.put j e' }, y.2) := by
  refine { h with
    sess := ?_, len := hl.trans h.len, started := ?_, uniq := ?_, lt := ?_, link := fun j' s c => ?_ }
  · exact (congrArg _ (congrArg _ h.sess)).trans (erase_put _ (j, e')).symm
  · exact List.forall_mem_cons.2 ⟨hs, fun a ha => h.started a (List.mem_filter.1 ha).1⟩
  · refine List.forall_mem_cons.2 ⟨by simp [Core.put], fun a ha => ?_⟩
    obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
    exact (lookup_put ..).trans ((if_neg (by simpa using a2)).trans (h.uniq a a1))
  · exact List.forall_mem_cons.2 ⟨h.lt (j, e) (mem_lookup he), fun a ha => h.lt a (List.mem_filter.1 ha).1⟩
  · obtain ⟨e₁, a, a1, a2, a3, a4⟩ := h.link j' s c
    by_cases b : j' = j
    · subst b
      obtain rfl : e = e₁ := Option.some.inj (he.symm.trans a1)
      exact ⟨e', a, by simp [Core.put], hj a a2, hi ▸ a3, a4⟩
    · exact ⟨e₁, a, (lookup_put ..).trans ((if_neg b).trans a1), (hc _ b).trans a2, a3, a4⟩

theorem step_eval (hl : Laws C L K reply setLens H) (hv : Val H val) (h : Inv H val x y) (i tag req) :
    Step K H val e t₀ t lim x y (.eval i tag req) := by
  have fe := find_erase h i tag req
  obtain ⟨m, sv, cl⟩ := x
  obtain ⟨o, sv'⟩ := y
  obtain rfl : sv = sv' := h.sv
  have hf : m.f = o.f := h.f
  have hkeys : m.keys = o.core.keys := h.keys
  by_cases hi : o.f.keys[i]?.join = none
  · simp only [Step, mid, outer, hf, hi, if_true]; exact .pure (.inr ⟨rfl, h, rfl⟩)
  obtain ⟨sk, pk, hk, hk'⟩ := h.key hi
  dsimp only at hk hk' fe
  rcases hfind : o.core.find i tag req with _ | ⟨j, s⟩
  · simp [Step, mid, outer, hf, hi, hkeys, fe, hfind, Outer.run, core, low, lowReal, toS, srv, ev_map, ev_bind,
      ev_call, both, Scheme.servers, Scheme.onKey, hk, PMF.bind_map, Function.comp_def]
    refine .bind_same _ fun r hr => ?_
    obtain ⟨l, _ | a⟩ := r
    · exact .pure (.inr ⟨rfl, { h with }, rfl⟩)
    have : ({ o.core with replayed := none } : Core S).find i tag req = none := hfind
    simp [this, ev_pure, ev_map]
    exact .pure (.inr ⟨rfl, { h with f := rfl, keys := rfl }, rfl⟩)
  have hm := List.mem_of_find?_eq_some hfind
  have hp : (s.i, s.tag, S.reqId s.req) = (i, tag, S.reqId req) := by simpa using List.find?_some hfind
  obtain ⟨rfl, rfl, hreq⟩ : s.i = i ∧ s.tag = tag ∧ S.reqId s.req = S.reqId req := by simpa using hp
  have put := fun a => h.put (e' := { s with reply := a }) (h.uniq _ hm) (h.started _ hm) rfl rfl
    (fun _ _ => rfl) (fun _ z => z) cl.accepted cl.rejected
  rcases hr : s.reply with _ | a
  · simp [Step, mid, outer, hf, hi, hkeys, fe, hfind, hr, erase, Outer.run, core, low, lowReal, toS, srv, ev_map, ev_bind,
      ev_call, both, Scheme.servers, Scheme.onKey, hk, PMF.bind_map, Function.comp_def]
    refine .bind_same _ fun r hr => ?_
    obtain ⟨l, _ | a⟩ := r
    · exact .pure (.inr ⟨rfl, { h with }, rfl⟩)
    have : ({ o.core with replayed := none } : Core S).find s.i s.tag req = some (j, s) := hfind
    obtain ⟨sk', ck, l₁, ⟨pk', l₀, c1, c2, c3⟩, c4, c5, c6⟩ := h.started _ hm
    obtain ⟨rfl, rfl⟩ : sk = sk' ∧ pk = pk' := by simpa [hk] using c1
    have cor := hl.correct sk pk l₀ ck c2 c3 _ _ _ _ _ c4 req l a hreq.symm hr
      (s.xs.map fun x => (val sk s.tag x).getD []) (by
        rw [List.forall₂_map_right_iff, List.forall₂_same]
        intro x hx
        obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 (c5 x hx)
        obtain ⟨l, g⟩ := (hv sk s.tag x).1
        exact ⟨l, by rwa [hv'] at g ⊢⟩)
    simp [this, ev_pure, ev_map, ev_bind, ev_hon]
    refine .bind_right fun z hz => ?_
    simp [cor z hz, tests, ev_map, ev_testList hv hk]
    refine .pure (.inr ⟨rfl, { put (some a) with f := ?_, failed := ?_ }, rfl⟩)
    · simp [Mid.put, hf]
    refine Bool.or_eq_false_iff.2 ⟨h.failed, decide_eq_false fun z => ?_⟩
    obtain ⟨⟨x, y⟩, z1, z2⟩ := List.mem_map.1 (List.mem_of_mem_take z)
    rw [List.zip_map_right] at z1
    obtain ⟨⟨x', y'⟩, z3, z4⟩ := List.mem_map.1 z1
    obtain rfl : x' = y' := by
      obtain ⟨n, hn, e⟩ := List.getElem_of_mem z3
      rw [List.getElem_zip] at e
      exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
    cases z4
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 (c5 x' (List.of_mem_zip z3).1)
    simp [hv'] at z2
  · simp [Step, mid, outer, hf, hi, hkeys, fe, hfind, hr, hk', erase, Outer.run, core, ev_map, ev_bind,
      ev_hon, PMF.bind_map, Function.comp_def]
    refine .bind_same _ fun r hr => ?_
    obtain ⟨l, _ | a⟩ := r
    · exact .pure (.inr ⟨rfl, { h with }, rfl⟩)
    simp [ev_pure, ev_map]
    exact .pure (.inr ⟨rfl, { h with f := rfl, keys := rfl }, rfl⟩)

theorem any_more {m : Marks} (h : m.any = true) (z a b : Bool) :
    ({ m with zero := m.zero || z, odd := m.odd || a || b } : Marks).any = true := by
  simp only [Marks.any, Marks.rare, Bool.or_eq_true] at h ⊢; tauto

theorem accept_end {sv : S.Servers} {cl : S.Clients} (i tag) (xs : List Bytes) (nok op : Bool) {x : Mid} {y : Outer S}
    (h : nok = false → Inv H val (x, sv, cl) (y, sv)) (z w) :
    let x' := xs.foldl (fun s a => s.touch (i, tag, a)) x
    let y' := xs.foldl (fun s a => s.touch (i, tag, a)) y
    ({ x'.m with zero := x'.m.zero || z, odd := x'.m.odd || nok || !op } : Marks).any = true ∨
    Inv H val ({ x' with own := w, m.zero := x'.m.zero || z, m.odd := x'.m.odd || nok || !op }, sv, cl)
      ({ y' with off := y'.off || !op || z }, sv) := by
  intro x' y'
  refine (Bool.eq_false_or_eq_true _).elim .inl fun b => ?_
  have b' := b
  simp only [Marks.any, Marks.rare, Bool.or_eq_false_iff] at b'
  rcases (h b'.2.1.2).touches i tag xs with c | c
  · exact absurd (any_more c z nok (!op)) (by simpa using b)
  · exact .inr { c with off := Bool.or_eq_false_iff.2 ⟨Bool.or_eq_false_iff.2 ⟨c.off, b'.2.2⟩, b'.1.2.2⟩ }

theorem step_start (hv : Val H val) (h : Inv H val x y) (k tag xs) :
    Step K H val e t₀ t lim x y (.cli (.start k tag xs)) := by
  obtain ⟨m, sv, cl⟩ := x
  obtain ⟨o, sv'⟩ := y
  obtain rfl : sv = sv' := h.sv
  have hf : m.f = o.f := h.f
  have hck : cl.keys = o.core.clients.keys := h.ck
  replace hck : ∀ {k : ℕ} {a}, o.core.clients.keys[k]? = a → cl.keys[k]? = a := fun e => hck ▸ e
  have hheld : o.f.held[k]? = o.core.clients.keys[k]?.map (·.map S.cref) := by rw [h.held, List.getElem?_map]
  have grow : ∀ (m' : Mid) (o' : Outer S) acc, Inv H val (m', sv, cl) (o', sv) → m'.f = o.f → Inv H val
      ({ m' with f.sessions := m'.f.sessions ++ [none], m := acc }, sv, { cl with sessions := cl.sessions ++ [none] })
      ({ o' with f.sessions := o'.f.sessions ++ [none] }, sv) := fun m' o' _ h _ =>
    { h with
      f := by simp [show m'.f = o'.f from h.f]
      len := by simpa using h.len
      lt := fun e c => (h.lt e c).trans_le (by simp)
      link := fun j s c => by
        have : o'.f.sessions[j]? = some (some s) := by
          rcases Nat.lt_or_ge j o'.f.sessions.length with z | z
          · rwa [List.getElem?_append_left z] at c
          · rw [List.getElem?_append_right z] at c; cases hh : j - o'.f.sessions.length <;> simp [hh] at c
        obtain ⟨e, a, a1, a2, a3⟩ := h.link j s this
        exact ⟨e, a, a1, get_append a2 _, a3⟩ }
  rcases hk : o.core.clients.keys[k]? with _ | _ | ck
  iterate 2
    simp [Step, mid, outer, hf, hheld, hk, hck hk, toC, ev_map, ev_call, ev_pure, both, Scheme.clients, PMF.pure_map]
    exact .pure (.inr ⟨rfl, { grow m o m.m h hf with f := by simp [hf], off := by simpa using h.off, failed := by simpa using h.failed }, rfl⟩)
  obtain ⟨i, sk, hi, hc⟩ := h.canon ck (List.mem_of_getElem? hk)
  have hi' : (o.core.keys.map (·.map Prod.snd)).idxOf? (some (S.cref ck)) = some i := h.fkeys ▸ hi
  dsimp only at hi
  cases hok : K.okLens (xs.map List.length)
  · simp [Step, mid, outer, hf, hheld, hk, hck hk, hi, hi', hok, Outer.run, core, toC, ev_map, ev_call, ev_hon, ev_pure, both,
      Scheme.clients, PMF.pure_map, PMF.bind_map, Function.comp_def, PMF.map_bind]
    refine .bind_same _ fun r _ => .pure ?_
    obtain ⟨l, _ | r⟩ := r
    · exact .inr ⟨rfl, { grow m o m.m h hf with f := by simp [hf], off := by simpa using h.off, failed := by simpa using h.failed }, rfl⟩
    · left; simp [Marks.any]
  simp [Step, mid, outer, hf, hheld, hk, hck hk, hi, hi', hok, Outer.run, core, toC, ev_map, ev_bind, ev_coin, ev_call,
    ev_hon, ev_pure, both, wrap_hides, -List.map_take, Scheme.clients, PMF.pure_map, PMF.bind_map, Function.comp_def, PMF.map_bind]
  refine .bind_same _ fun xs' hx => ?_
  have hx := nonces_length hx
  rw [List.take_of_length_le hx.le]
  refine .bind_same _ fun r hr => ?_
  have h' : Inv H val ({ m with hidden := (xs'.map (i, tag, ·)).reverse ++ m.hidden }, sv, cl)
      ({ o with low := (o.low.1, (xs'.map (i, tag, ·)).reverse ++ o.low.2) }, sv) :=
    { h with hidden := congrArg _ h.hidden }
  obtain ⟨l, _ | ⟨req, st⟩⟩ := r
  · exact .pure (.inr ⟨rfl, { grow _ _ m.m h' hf with f := by simp [hf], off := by simpa using h.off }, rfl⟩)
  obtain ⟨pk, l₀, c1, c2⟩ := hc
  simp [ev_bind, ev_values hv c1, ev_pure, Mid.put]
  refine .pure ?_
  refine (Bool.eq_false_or_eq_true _).imp_right fun b => ?_
  simp only [Marks.any, Marks.rare, Bool.or_eq_false_iff] at b
  have len : cl.sessions.length = o.f.sessions.length := h.len
  refine ⟨rfl, { h' with
    f := by simp [Mid.put, hf], off := ?_, sess := ?_, len := by simpa using h.len
    started := ?_, uniq := ?_, lt := ?_, link := fun j s c => ?_ }, rfl⟩
  · have := h.off; simp_all
  · refine Eq.trans ?_ (erase_put _ (o.f.sessions.length, ⟨i, tag, xs.map List.length, req, xs', st, st, none⟩)).symm
    simp [show m.sessions = _ from h.sess, erase]
  · refine List.forall_mem_cons.2 ⟨⟨sk, ck, l, ⟨pk, l₀, c1, c2⟩, hr, fun x hx => ?_, hx, by simpa using b.2.2⟩,
      fun a ha => h.started a (List.mem_filter.1 ha).1⟩
    have := b.1.2.2
    simp only [decide_eq_false_iff_not, not_exists, not_and] at this
    exact Option.isSome_iff_ne_none.2 (this x hx)
  · refine List.forall_mem_cons.2 ⟨by simp [Core.put], fun a ha => ?_⟩
    obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
    exact (lookup_put ..).trans ((if_neg (by simpa using a2)).trans (h.uniq a a1))
  · exact List.forall_mem_cons.2 ⟨by simp, fun a ha => (h.lt a (List.mem_filter.1 ha).1).trans_le (by simp)⟩
  · dsimp only at c
    rcases Nat.lt_or_ge j o.f.sessions.length with z | z
    · rw [List.getElem?_append_left z] at c
      obtain ⟨e, a, a1, a2, a3⟩ := h.link j s c
      exact ⟨e, a, (lookup_put ..).trans ((if_neg z.ne).trans a1), get_append a2 _, a3⟩
    · rw [List.getElem?_append_right z] at c
      have : j = o.f.sessions.length := by cases hh : j - o.f.sessions.length <;> simp [hh] at c; omega
      subst this
      obtain rfl : _ = s := by simpa using c
      exact ⟨_, _, (lookup_put ..).trans (if_pos rfl), by rw [← len]; exact List.getElem?_concat_length, hi, by simpa using b.2.2⟩

theorem step_finish (hv : Val H val) (h : Inv H val x y) (j resp) :
    Step K H val e t₀ t lim x y (.cli (.finish j resp)) := by
  obtain ⟨m, sv, cl⟩ := x
  obtain ⟨o, sv'⟩ := y
  obtain rfl : sv = sv' := h.sv
  have hf : m.f = o.f := h.f
  rcases hs : o.f.sessions[j]?.join with _ | s
  · simp only [Step, mid, outer, hf, hs]; exact .pure (.inr ⟨rfl, h, rfl⟩)
  by_cases hlim : lim ≤ o.f.rejected
  · simp only [Step, mid, outer, hf, hs, hlim, if_true]; exact .pure (.inr ⟨rfl, h, rfl⟩)
  obtain ⟨c, a, a1, a2, a3, a4⟩ := h.link j s (Option.join_eq_some_iff.1 hs)
  dsimp only at a1 a2 a3
  have a5 : m.sessions.lookup j = some (erase (j, c)).2 := by
    rw [show m.sessions = _ from h.sess, lookup_erase, a1]; rfl
  have st := h.started _ (mem_lookup a1)
  obtain ⟨sk, ck, l₁, ⟨pk, l₀, c1, -⟩, -, -, c6⟩ := id st
  dsimp only at c1 c6
  have put := fun st' r acc rej => h.put (e' := { c with st := st', reply := r }) (cs := cl.sessions.set j (some (a, st'))) a1 st rfl
    (by simp) (fun _ z => List.getElem?_set_ne (Ne.symm z)) (fun a' z => by
      obtain rfl : a = a' := by simpa [a2] using z
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 a2).1) acc rej
  have close : ∀ {x y}, Inv H val x y → y.1.f = o.f → ∀ n,
      Inv H val ({ x.1 with f := { o.f with sessions := o.f.sessions.set j (some { s with isOpen := false }), rejected := n } }, x.2)
        ({ y.1 with f := { o.f with sessions := o.f.sessions.set j (some { s with isOpen := false }), rejected := n } }, y.2) :=
    fun {x y} h e n => { h with
      f := rfl, len := by simpa [e] using h.len, fkeys := e ▸ h.fkeys, held := e ▸ h.held, canon := e ▸ h.canon
      lt := by simpa [e] using h.lt
      link := fun j' s' c => by
        have := h.link j'; rw [e] at this
        by_cases z : j = j'
        · subst z
          have hs' := Option.join_eq_some_iff.1 hs
          obtain rfl : _ = s' := by simpa [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hs').1] using c
          exact this s hs'
        · exact this s' (by simpa [List.getElem?_set_ne z] using c) }
  have a3' : ∀ ss, ({ o.f with sessions := ss } : Fn).owner s.ref = some c.i := fun _ => a3
  simp [Step, mid, outer, hf, hs, hlim, a1, a2, a5, Outer.run, core, toC, ev_map, ev_bind, ev_call,
    ev_hon, ev_pure, both, Scheme.clients, PMF.pure_map, PMF.bind_map, Function.comp_def, PMF.map_bind]
  refine .bind_same _ fun r hr => ?_
  obtain ⟨⟨l, _ | ys⟩, st'⟩ := r
  · simp [ev_pure, a3', erase]
    refine .pure ?_
    refine (Bool.eq_false_or_eq_true _).imp_right fun b => ?_
    simp only [Marks.any, Marks.rare, Bool.or_eq_false_iff] at b
    exact ⟨rfl, { close (put st' c.reply _ _) rfl (o.f.rejected + 1) with
      off := Bool.or_eq_false_iff.2 ⟨h.off, b.2.2⟩ }, rfl⟩
  have fin := fun r nok => accept_end (sv := sv) (cl := { cl with
      sessions := cl.sessions.set j (some (a, st')), accepted := cl.accepted ++ [⟨a.1, a.2.1, a.2.2, ys⟩] }) c.i s.tag s.inputs nok s.isOpen
    (x := { m.put j (erase (j, { c with st := st', reply := r })).2 with
      f := { o.f with sessions := o.f.sessions.set j (some { s with isOpen := false }) } })
    (y := { o with
      f := { o.f with sessions := o.f.sessions.set j (some { s with isOpen := false }) }
      core := { o.core.put j { c with st := st', reply := r } with failed := o.core.failed || nok } })
    fun z => { close (put st' r (cl.accepted ++ [⟨a.1, a.2.1, a.2.2, ys⟩]) cl.rejected) rfl o.f.rejected with
      failed := Bool.or_eq_false_iff.2 ⟨h.failed, z⟩ }
  cases hrep : c.reply <;>
    simp [ev_pure, a3', erase, hrep, ev_bind, ev_map, checks, tests, ev_values hv c1, ev_valuesR hv c1,
      ev_checkList hv c1, ev_testList hv c1, List.take_of_length_le a4.le] <;>
    exact .pure (by exact (fin _ _ _ _).imp_right fun z => ⟨rfl, z, rfl⟩)

theorem step_all (hl : Laws C L K reply setLens H) (hv : Val H val) (h : Inv H val x y) (q) :
    Step K H val e t₀ t lim x y q := by
  rcases q with ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
  exacts [z.elim, step_key hl h _, (step_simple h _).1, (step_simple h _).2.1, step_eval hl hv h _ _ _,
    (step_simple h _).2.2.1 _ _, (step_simple h _).2.2.2 _ _ _, step_load hl h _, step_start hv h _ _ _,
    step_finish hv h _ _]

theorem any_stays (q) (s : Mid) (h : s.m.any = true) :
    Leaves (fun o => o.2.m.any = true) (mid (M := M) K true lim q s) := by
  have key : ∀ m : Marks, (s.m.alien → m.alien) → (s.m.stale → m.stale) → (s.m.other → m.other) →
      (s.m.reused → m.reused) → (s.m.touched → m.touched) → (s.m.zero → m.zero) → (s.m.odd → m.odd) →
      m.any = true := by
    intro m; simp only [Marks.any, Marks.rare, Bool.or_eq_true] at h ⊢; tauto
  rcases q with ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [mid]
  · exact z.elim
  · exact .map _ fun _ => key _ id (by simp +contextual) id id id id id
  · split; exacts [.pure h, .map _ fun _ => h]
  · split; exacts [.pure h, .map _ fun _ => h]
  · split
    · exact .pure h
    split <;> refine .bind _ fun r => ?_ <;> split <;> try exact .pure h
    all_goals refine .pure ?_; split <;> (try split) <;> exact h
  · split; exacts [.pure h, .map _ fun _ => any_touch _ _ h]
  · split; exacts [.pure h, .map _ fun _ => any_touch _ _ h]
  · refine .bind _ fun _ => ?_
    split <;> exact .bind _ fun _ => .pure (key _ (by simp +contextual) id (by simp +contextual) id id id (by simp +contextual))
  · split
    · exact .map _ fun _ => key _ id id id (by simp +contextual) id id (by simp +contextual)
    split
    · exact .map _ fun _ => key _ id id id (by simp +contextual) id id (by simp +contextual)
    refine .bind _ fun _ => .bind _ fun _ => ?_
    split
    · exact .bind _ fun _ => .pure (key _ id id id (by simp +contextual [Mid.put]) id (by simp +contextual [Mid.put])
        (by simp +contextual [Mid.put]))
    · exact .pure (key _ id id id (by simp +contextual) id id (by simp +contextual))
  · split
    · exact .pure h
    split
    · exact .pure h
    refine .bind _ fun _ => ?_
    split
    · refine .pure ?_; dsimp only; split <;> exact h
    · exact .pure (key _ id id id id id id (by simp +contextual [Mid.put]))
    · split <;> exact .bind _ fun _ => .bind _ fun _ => .pure (any_more (any_touches _ _ _ _ (by exact h)) ..)

end ToWrapper
open ToWrapper

variable [Fintype O] [Nonempty O] {K : Kit S O} {C : S.ClientSim} {L : S.Last}
  {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St} {lim : ℕ∞}

theorem mid_wrapper {cKey cLoad cBlind cEval cFin cVal : ℕ} {α : Type} {Z : Env M (fun _ => False) Leak α}
    (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal) (E : α → Prop) :
    Pr (midRun K (S.clients ⊤) true lim Z) (fun o => E o.1.1 ∧ o.1.2.m.any = false) ≤
      Pr (S.real (wrapper K lim Z)) fun o => E o.1 ∧ o.2 = false := by
  unfold midRun midAdv Scheme.real wrapper
  rw [serve_wrap, serve_map, serve_wrap, run_map', run_map', run_map', run_map']
  simp only [Privacy.Pr_map]
  refine (h.avg.pr_le (ε := 0) fun H hl τ e t₀ => ?_).trans (add_zero _).le
  obtain ⟨val, hv⟩ := exists_val hl.last
  rw [drive_at H e t₀, drive_at H e t₀]
  refine (run_lift_of (M := M.at H e t₀) (Ψ := fun a b => a.2.1.m.any = true ∨ (a.1 = b.1 ∧ Inv H val a.2 b.2))
    fun t => (drive_until_bad (M := M.at H e t₀) (Inv H val) (fun x => x.1.m.any = true) (fun _ => False)
      ?_ (fun _ _ _ z => z.elim) ?_ Z ?_ t).mono
      (fun _ _ z => z.imp_right fun z => z.elim False.elim fun z => ⟨z.1, z.2.1⟩) le_rfl).pr_le ?_
  rotate_right
  · rintro a b (z | ⟨z, z'⟩) ⟨h1, h2⟩
    · exact absurd (h2 ▸ z) (by simp)
    · exact ⟨z ▸ h1, Bool.or_eq_false_iff.2 ⟨z'.off, z'.failed⟩⟩
  · intro q s t b o ho
    rw [through, run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    rw [drive, run_sim, PMF.mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    exact (any_stays q s.1 b).run _ _ o ho
  · intro q s s' t i _ _
    rw [through_serve, through_serve, run_map, run_map]
    exact Lift.map_iff ((step_all (e := e) (t₀ := t₀) (t := t) hl hv i q).mono (fun _ _ z => z.imp_right .inr) le_rfl)
  · constructor <;> simp

end Sylvanite.Final.Uc.Wrap
