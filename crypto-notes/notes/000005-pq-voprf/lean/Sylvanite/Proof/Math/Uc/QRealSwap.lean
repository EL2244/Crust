import Sylvanite.Proof.Math.Uc.QRealGo
import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Final.Early
/-! Simulated sessions do not depend on the inputs on which they run. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak τ : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {H : ∀ q, R q} (hl : Laws C L K reply setLens H) {lim : ℕ∞}

namespace Swap
abbrev CL (C : S.ClientSim) := Final.Clients S.CK ((S.CK × Bytes × List Bytes) × (C.St × Bool))
abbrev CR (C : S.ClientSim) := Final.Clients S.CK ((S.CK × Bytes × List Bytes) × C.St)

variable (H) in
/-- ck is honest key i. -/
def Canon (ks : List (Option (S.SK × Bytes))) (i : ℕ) (sk : S.SK) (pk : Bytes) (ck : S.CK) : Prop :=
  ks[i]? = some (some (sk, pk)) ∧ S.cref ck = S.ref sk ∧
    ∃ l, Gives H (S.validate pk (some (S.ref sk))) (l, some ck)

theorem Canon.grow {ks i sk pk ck} (h : Canon H ks i sk pk ck) (k : List (Option (S.SK × Bytes))) :
    Canon H (ks ++ k) i sk pk ck :=
  ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h.1).1, h.1], h.2⟩

/-- One session on both sides. -/
def Sess (ks : List (Option (S.SK × Bytes))) (fs : Option (Option Session)) (c : Option (Option
    ((Bytes × Bytes × List Bytes) × (S.CK × Bytes × List Bytes) × C.St × Bool))) (c' : Option (Option
    ((Bytes × Bytes × List Bytes) × (S.CK × Bytes × List Bytes) × C.St))) (o : Own Unit) : Prop :=
  ∃ e sk pk ck st st₀ l₀ a a₁ a₂ b, fs = some (some e) ∧ Canon H ks o.i sk pk ck ∧
    c = some (some (a₁, (ck, o.tag, e.inputs), setLens o.lens st, b)) ∧
    c' = some (some (a₂, (ck, o.tag, o.xs), st)) ∧ e.tag = o.tag ∧ e.req = o.req ∧
    e.inputs.length = S.nOut ∧ o.xs.length = S.nOut ∧ (∀ x ∈ o.xs, (valOf hl.last sk o.tag x).isSome) ∧
    May H (C.start ck o.tag (o.xs.map List.length)) (l₀, some (o.req, st₀)) ∧ Gives H (reply st₀) a ∧
    (e.isOpen → st = st₀) ∧ (¬ e.isOpen → ∃ u r x, May H (C.finish u r) (x, st)) ∧
    ∀ b, o.reply = some b → b = a

structure Inv (s : Mid) (sv : S.Servers) (c : CL C) (c' : CR C) : Prop where
  made : ∀ sk pk, some (sk, pk) ∈ sv.keys → Made S H sk pk
  masters : ∀ j m, sv.masters.get j = some m → m ∈ S.master.support
  keys : s.keys = sv.keys.map (·.map fun k => (k.2, S.ref k.1))
  fkeys : s.f.keys = sv.keys.map (·.map fun k => S.ref k.1)
  ckeys : c'.keys = c.keys
  valid : c'.valid = c.valid
  held : s.f.held = c.keys.map (·.map S.cref)
  canon : ∀ ck, some ck ∈ c.keys → ∃ i sk pk, s.f.owner (S.cref ck) = some i ∧ Canon H sv.keys i sk pk ck
  named : ∀ p ∈ s.f.named, ∃ l ck, Gives H (S.validate p.1 none) (l, some ck) ∧ S.cref ck = p.2
  len : c.sessions.length = s.f.sessions.length
  len' : c'.sessions.length = s.f.sessions.length
  sess : ∀ p ∈ s.sessions, Sess hl sv.keys s.f.sessions[p.1]? c.sessions[p.1]? c'.sessions[p.1]? p.2
  look : ∀ j e, s.f.sessions[j]? = some (some e) → (s.sessions.lookup j).isSome
  one : ∀ p ∈ s.sessions, s.sessions.lookup p.1 = some p.2
  answers : ∀ x ∈ s.f.answers, ∃ sk pk l, sv.keys[x.1.1]? = some (some (sk, pk)) ∧
    May H (S.blindEval sk x.1.2.1 x.1.2.2) (l, some x.2)

def clean (s : Mid) : Mid := { s with m.odd := false }

def Rel (x : Mid × S.Servers × CL C) (y : Mid × S.Servers × CR C) : Prop :=
  y.1 = clean x.1 ∧ y.2.1 = x.2.1 ∧ Inv hl x.1 x.2.1 x.2.2 y.2.2

def Bad (D : Prop) (x : Mid × S.Servers × CL C) : Prop := x.1.m.rare ∨ (D ∧ Dev (C := C) x.2.2)

variable {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ t : τ} {s : Mid} {sv : S.Servers} {c : CL C} {c' : CR C}
  {D : Prop}

theorem pinj {β} {a b : β} (h : PMF.pure a = PMF.pure b) : a = b := by
  simpa using congrArg PMF.support h

open Classical in
variable (C) in
noncomputable def mark (b : Bool) (d : Option (List C.Dev)) : Bool :=
  b || decide (∃ d', d = some d' ∧ ∃ a ∈ d', a ≠ C.one)

variable (C) in
def outs (a : S.CK × Bytes × List Bytes) (d : List C.Dev) : Comp Q R (List Bytes) :=
  (a.2.2.zip d).mapM fun xd => (·.getD []) <$> C.fn a.1 xd.2 a.2.1 xd.1

variable (C) in
noncomputable def cL : ∀ q : Cli (List Bytes), CL C → Comp Q R (q.Ans Leak × CL C) :=
  (S.reclient ((S.CK × Bytes × List Bytes) × (C.St × Bool))
    (fun ck t xs => Prod.map id (Option.map fun o => (o.1, (ck, t, xs), o.2)) <$>
      Prod.map id (Option.map (Prod.map id (·, false))) <$> C.start ck t (xs.map List.length))
    fun (a, st) resp => do
      let ((l, d), st) ← (fun o => (o.1, o.2, mark C st.2 o.1.2)) <$> C.finish st.1 resp
      let some d := d | pure ((l, none), a, st)
      let out ← outs C a d
      pure ((l, some out), a, st)).clients ⊤
variable (C) in
noncomputable def cR : ∀ q : Cli (List Bytes), CR C → Comp Q R (q.Ans Leak × CR C) :=
  (S.reclient ((S.CK × Bytes × List Bytes) × C.St)
    (fun ck t xs => Prod.map id (Option.map fun o => (o.1, (ck, t, xs), o.2)) <$>
      C.start ck t (xs.map List.length))
    fun (a, st) resp => do
      let ((l, d), st) ← C.finish st resp
      let some d := d | pure ((l, none), a, st)
      let out ← outs C a d
      pure ((l, some out), a, st)).clients ⊤
theorem cL_eq : cL C = (S.simulated C.marked false).clients ⊤ := by
  show _ = (S.reclient ((S.CK × Bytes × List Bytes) × (C.St × Bool)) (S.simulated C.marked false).blind
    (S.simulated C.marked false).finalize).clients ⊤
  unfold cL
  congr 2
  funext ⟨a, st⟩ resp
  exact congrArg (Bind.bind _) (funext fun ⟨⟨l, d⟩, st⟩ => by cases d <;> rfl)
theorem cR_eq : cR C = (S.simulated C false).clients ⊤ := by
  show _ = (S.reclient ((S.CK × Bytes × List Bytes) × C.St) (S.simulated C false).blind
    (S.simulated C false).finalize).clients ⊤
  unfold cR
  congr 2
  funext ⟨a, st⟩ resp
  exact congrArg (Bind.bind _) (funext fun ⟨⟨l, d⟩, st⟩ => by cases d <;> rfl)

def Out (D : Prop) {β : Type} (o : ((β × Mid) × S.Servers × CL C) × τ) (o' : ((β × Mid) × S.Servers × CR C) × τ) : Prop :=
  Bad (C := C) D (o.1.1.2, o.1.2) ∨
    (o.1.1.1 = o'.1.1.1 ∧ Rel hl (o.1.1.2, o.1.2) (o'.1.1.2, o'.1.2) ∧ o.2 = o'.2)

theorem fine {β : Type} {a a' : β} {s'} (h1 : a = a') (h2 : s' = clean s) (h : Inv hl s sv c c') :
    Lift (Out hl D) 0 (PMF.pure (((a, s), sv, c), t)) (PMF.pure (((a', s'), sv, c'), t)) :=
  Lift.pure (Φ := Out hl D) (Or.inr ⟨h1, ⟨h2, rfl, h⟩, rfl⟩)

theorem broken {β : Type} {a : β} {p} (h : Bad (C := C) D (s, sv, c)) :
    Lift (Out hl D) 0 (PMF.pure (((a, s), sv, c), t)) p :=
  Lift.of_forall fun _ m _ _ => by rw [PMF.mem_support_pure_iff] at m; subst m; exact Or.inl h

theorem dev_stays (q) (hd : Dev (C := C) c) : ∀ o, May H (cL C q c) o → Dev (C := C) o.2 := by
  obtain ⟨x, m, b⟩ := hd
  intro o ho
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, tg, xs⟩ | ⟨j, r⟩ <;> simp only [May, cL, Scheme.clients] at ho
  · simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho; exact ⟨x, m, b⟩
  · split_ifs at ho <;>
      simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
    · obtain ⟨_, -, rfl⟩ := ho; exact ⟨x, m, b⟩
    · subst ho; exact ⟨x, m, b⟩
  · split at ho <;>
      simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
    · obtain ⟨_, -, rfl⟩ := ho; exact ⟨x, List.mem_append_left _ m, b⟩
    · subst ho; exact ⟨x, List.mem_append_left _ m, b⟩
  · split at ho
    swap
    · obtain rfl : o = _ := by simpa using ho
      exact ⟨x, m, b⟩
    rename_i a st hj
    split_ifs at ho
    · obtain rfl : o = _ := by simpa using ho
      exact ⟨x, m, b⟩
    simp only [eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, pure_def, eval_pure,
      PMF.mem_support_pure_iff] at ho
    obtain ⟨y, ⟨_, ⟨z, -, rfl⟩, hy⟩, rfl⟩ := ho
    have e : y.2 = (st.1, z.2, mark C st.2.2 z.1.2) := by
      obtain ⟨⟨l, _ | d⟩, u⟩ := z <;> simp at hy
      · rw [hy]
      · obtain ⟨_, -, rfl⟩ := hy; rfl
    obtain ⟨n, hn⟩ := List.getElem?_of_mem m
    by_cases ej : j = n
    · subst ej
      obtain rfl : x = (a, st) := Option.some.inj (Option.some.inj (hn.symm.trans hj))
      exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hj).1),
        by rw [e]; simp only [mark]; rw [show st.2.2 = true from b]; rfl⟩
    · exact ⟨x, List.mem_of_getElem? ((List.getElem?_set_ne ej).trans hn), b⟩

theorem go_dev {β : Type} (hd : Dev (C := C) c) (p : M.Adv Both (BothR Leak) β) :
    ∀ o ∈ (go S H e t₀ (cL C) p (sv, c) t).support, Dev (C := C) o.1.2.2 :=
  drive_inv (M := M.at H e t₀) (fun s : S.Servers × CL C => Dev (C := C) s.2) (fun q s t b o ho => by
    rw [at_hon'] at ho
    obtain ⟨o₁, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    clear ho
    rcases q with q | q <;> simp only [both, eval_map] at h₁ <;>
      obtain ⟨o₂, h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
    exacts [b, dev_stays q b o₂ h₂]) p hd t

variable (e t₀ t s sv c c' lim D) in
/-- The goal of a step. -/
def Goal (q : Call fun _ : Q => False) : Prop :=
  Lift (Out hl D) 0 (go S H e t₀ (cL C) (mid K false lim q s) (sv, c) t)
    (go S H e t₀ (cR C) (mid K true lim q (clean s)) (sv, c') t)

variable {hl} (h : Inv hl s sv c c')
include h

theorem Inv.key {i : ℕ} (hi : ¬ s.f.keys[i]?.join = none) : ∃ sk pk, sv.keys[i]? = some (some (sk, pk)) := by
  rw [h.fkeys, List.getElem?_map] at hi
  rcases e : sv.keys[i]? with _ | _ | k <;> simp [e] at hi
  exact ⟨_, _, rfl⟩

theorem step_corrupt (i) : Goal hl lim e t₀ t s sv c c' D (.corrupt i) := by
  by_cases hi : s.f.keys[i]?.join = none <;> simp only [Goal, mid, clean, hi, if_true, if_false]
  · exact fine hl rfl rfl h
  obtain ⟨sk, pk, hk⟩ := h.key hi
  simp only [go_map, go_corrupt (s := (sv, _)) hk, PMF.pure_bind]
  exact fine hl rfl rfl { h with }

theorem step_upkeep (i) : Goal hl lim e t₀ t s sv c c' D (.upkeep i) := by
  by_cases hi : s.f.keys[i]?.join = none <;> simp only [Goal, mid, clean, hi, if_true, if_false]
  · exact fine hl rfl rfl h
  obtain ⟨sk, pk, hk⟩ := h.key hi
  simp only [go_map, go_upkeep (s := (sv, _)) hk, PMF.pure_bind, PMF.bind_bind]
  exact .bind_same _ fun _ _ => fine hl rfl rfl h

theorem step_value (i tg x) : Goal hl lim e t₀ t s sv c c' D (.value i tg x) := by
  by_cases hi : s.f.keys[i]?.join = none <;> simp only [Goal, mid, clean, hi, if_true, if_false]
  · exact fine hl rfl rfl h
  obtain ⟨sk, pk, hk⟩ := h.key hi
  simp only [go_map, go_value (s := (sv, _)) hk, PMF.pure_bind, PMF.bind_bind]
  exact .bind_same _ fun _ _ => fine hl rfl rfl { h with }

theorem step_check (i tg x y) : Goal hl lim e t₀ t s sv c c' D (.check i tg x y) := by
  by_cases hi : s.f.keys[i]?.join = none <;> simp only [Goal, mid, clean, hi, if_true, if_false]
  · exact fine hl rfl rfl h
  obtain ⟨sk, pk, hk⟩ := h.key hi
  simp only [go_map, go_check (s := (sv, _)) hk, PMF.pure_bind, PMF.bind_bind]
  exact .bind_same _ fun _ _ => fine hl rfl rfl { h with }

omit h in
theorem owner_grow {f : Fn} {r i} (h : f.owner r = some i) (k : List (Option Bytes)) :
    List.idxOf? (some r) (f.keys ++ k) = some i := by
  unfold Fn.owner List.idxOf? at *
  rw [List.findIdx?_append, h]; rfl

theorem key_support {src o} (ho : May H (S.servers (.key src) sv) o) :
    ∃ k, o.2.keys = sv.keys ++ [k] ∧ o.1.2 = k.map (fun k => (k.2, S.ref k.1)) ∧
      (∀ sk pk, k = some (sk, pk) → Made S H sk pk) ∧
      ∀ j m, o.2.masters.get j = some m → m ∈ S.master.support := by
  have hs : ∀ x, May H (S.newSeed src sv) x → (∀ sd, x.1 = some sd → sd ∈ S.seed.support) ∧
      ∀ j m, x.2.masters.get j = some m → m ∈ S.master.support := by
    intro x hx
    rcases src with _ | ⟨j, l⟩
    · simp [May, Scheme.newSeed] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨fun _ e => by cases e; exact ha, h.masters⟩
    · simp only [May, Scheme.newSeed] at hx
      split_ifs at hx
      · simp at hx; subst hx; exact ⟨nofun, h.masters⟩
      simp only [eval_bind, eval_coin, PMF.mem_support_bind_iff, pure_def, eval_pure,
        PMF.mem_support_pure_iff] at hx
      obtain ⟨⟨m, ms⟩, hm, sd, hsd, rfl⟩ := hx
      have mm : m ∈ S.master.support ∧ ∀ j m, ms.get j = some m → m ∈ S.master.support := by
        cases g : sv.masters.get j with
        | some r =>
          rw [ro_of_some _ g] at hm
          obtain ⟨rfl, rfl⟩ : m = r ∧ ms = sv.masters := by simpa using hm
          exact ⟨h.masters _ _ g, h.masters⟩
        | none =>
          rw [ro_of_none _ g] at hm
          obtain ⟨r, hr, x⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
          cases x
          refine ⟨hr, fun j' m' e => ?_⟩
          by_cases ej : j' = j
          · subst ej; rw [Log.get_cons_self] at e; cases e; exact hr
          · exact h.masters _ _ ((Log.get_cons_ne ej _ _).symm.trans e)
      obtain ⟨s', h1, h2⟩ := hl.derive m mm.1 l
      rw [h2] at hsd
      obtain rfl : sd = s' := by simpa using hsd
      exact ⟨fun _ e => by cases e; exact h1, mm.2⟩
  simp only [May, Scheme.servers, eval_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨_ | sd, s'⟩, h1, h2⟩ := ho
  · simp at h2; subst h2
    exact ⟨none, by rw [← (Scheme.newSeed_keys h1).1], rfl, nofun, (hs _ h1).2⟩
  · simp only [eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨k, h3, h2⟩ := h2
    simp at h2; subst h2
    exact ⟨k.2, by rw [← (Scheme.newSeed_keys h1).1], rfl,
      fun sk pk e => ⟨sd, (hs _ h1).1 _ rfl, k.1, e ▸ h3⟩, (hs _ h1).2⟩

omit h in
theorem Sess.grow {ks fs c c' o} (h : Sess hl ks fs c c' o) (k) : Sess hl (ks ++ k) fs c c' o := by
  obtain ⟨e, sk, pk, ck, st, st₀, l₀, a, a₁, a₂, b, h1, h2, h3⟩ := h
  exact ⟨e, sk, pk, ck, st, st₀, l₀, a, a₁, a₂, b, h1, h2.grow k, h3⟩

theorem step_key (src) : Goal hl lim e t₀ t s sv c c' D (.key src) := by
  simp only [Goal, mid, clean, go_map]
  erw [go_toS, go_toS]
  simp only [PMF.pure_bind, PMF.bind_bind]
  refine .bind_same _ fun o ho => fine hl rfl rfl ?_
  obtain ⟨k, h1, h2, h3, h4⟩ := key_support h ho
  refine { h with
    made := ?_, masters := h4, keys := ?_, fkeys := ?_, canon := ?_, named := ?_, sess := ?_
    answers := ?_ } <;> simp only [h1, h2]
  · intro sk pk m
    exact (List.mem_append.1 m).elim (h.made _ _) fun m => h3 _ _ (List.mem_singleton.1 m).symm
  · simp [h.keys]
  · cases k <;> simp [h.fkeys]
  · intro ck m
    obtain ⟨i, sk, pk, a, b⟩ := h.canon ck m
    exact ⟨i, sk, pk, owner_grow a _, b.grow _⟩
  · intro p m
    refine (List.mem_append.1 m).elim (fun m => ?_) (h.named p)
    obtain ⟨⟨sk, pk⟩, rfl, rfl⟩ : ∃ x, k = some x ∧ (x.2, S.ref x.1) = p := by simpa using m
    obtain ⟨sd, a, l, b⟩ := h3 _ _ rfl
    obtain ⟨l', ck, g, r⟩ := hl.honest.loads sd a l sk pk b
    obtain ⟨l'', g⟩ := hl.unpinned _ _ _ _ g
    exact ⟨_, _, g, r⟩
  · exact fun p m => (h.sess p m).grow _
  · intro x m
    obtain ⟨sk, pk, l, a, b⟩ := h.answers x m
    exact ⟨sk, pk, l, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], b⟩

theorem step_load (ld) : Goal hl lim e t₀ t s sv c c' D (.cli (.load ld)) := by
  have fin : ∀ (l : List Leak) (k : Option S.CK) (d : CL C) (d' : CR C), d.keys = c.keys ++ [k] →
      d'.keys = d.keys → d'.valid = d.valid → d.sessions = c.sessions → d'.sessions = c'.sessions →
      (∀ ck, k = some ck → (∀ r ∈ s.f.wanted ld, r = S.cref ck) ∧
        (∀ p ∈ naming ld (some (S.cref ck)), ∃ l ck, Gives H (S.validate p.1 none) (l, some ck) ∧ S.cref ck = p.2) ∧
        ∀ pk r l ck₀, Gives H (S.validate pk r) (l, some ck₀) → S.cref ck₀ = S.cref ck →
          May H (differs S pk ld) false → ck = ck₀) →
      (cL C (.load ld) c).eval H = PMF.pure ((l, k.map S.cref), d) →
      (cR C (.load ld) c').eval H = PMF.pure ((l, k.map S.cref), d') →
      Goal hl lim e t₀ t s sv c c' D (.cli (.load ld)) := by
    intro l k d d' e1 e2 e3 e4 e5 hk eL eR
    simp only [Goal, mid, clean, go_bind]
    erw [go_toC, go_toC]
    simp only [eL, eR, PMF.pure_bind]
    have inv : ∀ m : Marks, (∀ ck, k = some ck → ∃ i sk pk, s.f.owner (S.cref ck) = some i ∧ Canon H sv.keys i sk pk ck) →
        Inv hl { s with f.held := s.f.held ++ [k.map S.cref], f.named := naming ld (k.map S.cref) ++ s.f.named, m := m }
          sv d d' := fun m hc =>
      { h with
        ckeys := e2, valid := e3, held := by simp [e1, h.held]
        canon := fun ck x => (List.mem_append.1 (e1 ▸ x)).elim (h.canon ck)
          fun x => hc ck (List.mem_singleton.1 x).symm
        named := fun p x => (List.mem_append.1 x).elim (fun x => by
          cases k with
          | none => cases ld <;> simp [naming] at x
          | some ck => exact (hk ck rfl).2.1 p x) (h.named p)
        len := e4 ▸ h.len, len' := e5 ▸ h.len', sess := e4 ▸ e5 ▸ h.sess }
    cases k with
    | none =>
      simp only [Option.map_none, Option.bind_none, go_bind, go_pure, PMF.pure_bind]
      refine fine hl rfl ?_ (inv _ nofun)
      simp [clean]
    | some ck =>
      by_cases al : some (S.cref ck) ∈ s.f.keys
      swap
      · have : s.f.owner (S.cref ck) = none := by simpa [Fn.owner] using al
        simp only [Option.map_some, Option.bind_some, this, Option.bind_none, go_bind, go_pure, PMF.pure_bind]
        exact broken hl (.inl (by simp [Marks.rare, al]))
      obtain ⟨i, hi⟩ : ∃ i, s.f.owner (S.cref ck) = some i :=
        Option.isSome_iff_exists.1 (by simpa [Fn.owner] using al)
      have hi' : s.f.keys[i]? = some (some (S.cref ck)) := by
        obtain ⟨x, y, -⟩ := List.idxOf?_eq_some_iff.1 hi
        rw [List.getElem?_eq_getElem x, y]
      obtain ⟨sk, pk, hsk⟩ := h.key (i := i) (by simp [hi'])
      have hr : S.ref sk = S.cref ck := by simpa [h.fkeys, hsk] using hi'
      have : s.keys[i]?.join = some (pk, S.ref sk) := by simp [h.keys, hsk]
      simp only [Option.map_some, Option.bind_some, hi, this, go_bind, go_pure, go_hon, PMF.pure_bind, PMF.bind_bind]
      refine .bind_same _ fun b hb => ?_
      cases b
      swap
      · exact broken hl (.inl (by simp [Marks.rare]))
      obtain ⟨sd, a, l₁, b⟩ := h.made sk pk (List.mem_of_getElem? hsk)
      obtain ⟨l', ck₀, g, r⟩ := hl.honest.loads sd a l₁ sk pk b
      obtain rfl := (hk ck rfl).2.2 _ _ _ _ g (r.trans hr) hb
      refine fine hl rfl ?_ (inv _ fun _ x => by cases x; exact ⟨i, sk, pk, hi, hsk, r, _, g⟩)
      have := (hk ck rfl).1
      simp [clean]; exact ⟨by congr 1; exact decide_not, this⟩
  rcases ld with ⟨pk, r⟩ | ⟨sh, r⟩
  · obtain ⟨⟨l, k⟩, g⟩ := hl.key.validate pk r
    rw [Gives] at g
    refine fin [l] k _ _ ?_ ?_ ?_ ?_ ?_ ?_
      (by simp only [cL, Scheme.clients, eval_bind, g, PMF.pure_bind, pure_def, eval_pure]; rfl)
      (by simp only [cR, Scheme.clients, eval_bind, g, PMF.pure_bind, pure_def, eval_pure]; rfl)
    iterate 5 simp [h.ckeys, h.valid]
    rintro ck rfl
    obtain ⟨l', g'⟩ := hl.unpinned _ _ _ _ g
    refine ⟨fun x m => ?_, fun p m => ?_, fun pk' r' l ck₀ g₀ e d => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · obtain rfl : r = some x := by simpa using m
        exact (hl.pinned _ _ _ _ g).symm
      · obtain ⟨_, ck', g₁, e⟩ := h.named _ (Scheme.mem_of_lookup (by simpa using m))
        have := pinj (g'.symm.trans g₁)
        cases this; exact e.symm
    · obtain rfl : p = (pk, S.cref ck) := by simpa [naming] using m
      exact ⟨_, _, g', rfl⟩
    · obtain rfl : pk = pk' := by simpa [May, differs] using d
      exact hl.key.same _ _ _ _ _ _ _ g g₀ e.symm
  · by_cases vr : r ∉ c.valid.map Prod.fst
    swap
    · obtain ⟨⟨l, k⟩, g⟩ := hl.key.stored sh r
      rw [Gives] at g
      refine fin [l] k _ _ ?_ ?_ ?_ ?_ ?_ ?_
        (by simp only [cL, Scheme.clients, vr, if_false, eval_bind, g, PMF.pure_bind, pure_def, eval_pure]; rfl)
        (by simp only [cR, Scheme.clients, h.valid, vr, if_false, eval_bind, g, PMF.pure_bind, pure_def, eval_pure]; rfl)
      iterate 5 simp [h.ckeys, h.valid]
      rintro ck rfl
      have e := hl.pinnedShort _ _ _ _ g
      refine ⟨fun x m => ?_, fun p m => by simp [naming] at m, fun pk' r' l ck₀ g₀ e' d => ?_⟩
      · obtain rfl : x = r := by simpa [Fn.wanted] using m
        exact e.symm
      · obtain ⟨o, ho⟩ := hl.key.shorten pk'
        obtain rfl : o = some sh := by simpa [May, differs, ho, PMF.pure_map] using d
        exact hl.key.short _ _ _ _ _ _ _ g₀ ho (by rw [e', e]; exact g)
    · refine fin [] none _ _ ?_ ?_ ?_ ?_ ?_ nofun
        (by simp only [cL, Scheme.clients, vr, if_true, not_false_eq_true, pure_def, eval_pure]; rfl)
        (by simp only [cR, Scheme.clients, h.valid, vr, if_true, not_false_eq_true, pure_def, eval_pure]; rfl)
      iterate 5 simp [h.ckeys, h.valid]

omit h in
theorem lookup_put (j k : ℕ) (o : Own Unit) :
    (s.put j o).sessions.lookup k = if k = j then some o else s.sessions.lookup k := by
  simp only [Mid.put, List.lookup_cons]
  by_cases e : k = j
  · simp [e]
  · simp only [beq_false_of_ne e, e, if_false]
    induction s.sessions with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨a, b⟩ := x
      by_cases ea : a = j
      · subst ea; simpa [List.filter_cons, List.lookup_cons, beq_false_of_ne e] using ih
      · simp only [List.filter_cons, ne_eq, ea, not_false_eq_true, decide_true, if_true, List.lookup_cons]
        rw [← ih]

omit h in
theorem mem_put {j : ℕ} {o : Own Unit} {p} (m : p ∈ (s.put j o).sessions) :
    p = (j, o) ∨ (p ∈ s.sessions ∧ p.1 ≠ j) := by simpa [Mid.put] using m

/-- Replacing the entry of session j, when the other sessions are left alone. -/
theorem Inv.put {j : ℕ} {o : Own Unit} {fs : List (Option Session)} {d : CL C} {d' : CR C}
    (e1 : d.keys = c.keys) (e2 : d'.keys = c'.keys) (e3 : d.valid = c.valid) (e4 : d'.valid = c'.valid)
    (l1 : d.sessions.length = fs.length) (l2 : d'.sessions.length = fs.length)
    (o1 : ∀ k ≠ j, fs[k]? = s.f.sessions[k]?) (o2 : ∀ k ≠ j, d.sessions[k]? = c.sessions[k]?)
    (o3 : ∀ k ≠ j, d'.sessions[k]? = c'.sessions[k]?)
    (ho : Sess hl sv.keys fs[j]? d.sessions[j]? d'.sessions[j]? o) :
    Inv hl { s.put j o with f.sessions := fs } sv d d' :=
  { h with
    ckeys := e2.trans (h.ckeys.trans e1.symm), valid := e4.trans (h.valid.trans e3.symm)
    held := e1 ▸ h.held, canon := e1 ▸ h.canon, len := l1, len' := l2
    sess := fun p m => by
      rcases mem_put m with rfl | ⟨m, ne⟩
      · exact ho
      · show Sess hl _ fs[p.1]? _ _ _
        rw [o1 _ ne, o2 _ ne, o3 _ ne]; exact h.sess p m
    look := fun k e m => by
      show ((s.put j o).sessions.lookup k).isSome
      rw [lookup_put]
      split_ifs with ne
      · rfl
      · exact h.look k e ((o1 _ ne).symm.trans m)
    one := fun p m => by
      show (s.put j o).sessions.lookup p.1 = _
      rw [lookup_put]
      rcases mem_put m with rfl | ⟨m, ne⟩
      · simp
      · rw [if_neg ne]; exact h.one p m }

/-- The honest response of a session. -/
theorem Inv.answer {i sk pk ck tg lens l₀ req st₀ a} (hc : Canon H sv.keys i sk pk ck)
    (hs : May H (C.start ck tg lens) (l₀, some (req, st₀))) (ha : Gives H (reply st₀) a) :
    (∀ req', S.reqId req' = S.reqId req → (S.blindEval sk tg req').eval H = (K.again pk tg req' a).eval H) ∧
      (∀ o, May H (S.blindEval sk tg req) o → o.2 = some a) ∧
      ∀ o, May H (C.finish st₀ a) o → o.1.2 = some (lens.map fun _ => C.one) := by
  obtain ⟨sd, x, l, y⟩ := h.made sk pk (List.mem_of_getElem? hc.1)
  obtain ⟨l', g⟩ := hc.2.2
  obtain ⟨a', z, r⟩ := hl.honest.answer sd x l sk pk y l' ck g tg lens l₀ req st₀ hs
  obtain rfl : a' = a := pinj (z.symm.trans ha)
  exact r

theorem step_eval (i tg req) : Goal hl lim e t₀ t s sv c c' D (.eval i tg req) := by
  by_cases hi : s.f.keys[i]?.join = none
  · simp only [Goal, mid, clean, hi, if_true]; exact fine hl rfl rfl h
  obtain ⟨sk, pk, hk⟩ := h.key hi
  have hp : s.keys[i]?.join = some (pk, S.ref sk) := by simp [h.keys, hk]
  have ans : ∀ {s' : Mid} {l a}, May H (S.blindEval sk tg req) (l, some a) → Inv hl s' sv c c' →
      Inv hl { s' with f.answers := ((i, tg, req), a) :: s'.f.answers } sv c c' := fun hb h' =>
    { h' with
      answers := fun x m => by
        rcases List.mem_cons.1 m with rfl | m
        exacts [⟨sk, pk, _, hk, hb⟩, h'.answers x m] }
  rcases x : s.find S i tg req with _ | ⟨j, o⟩
  · have x' : Mid.find S (clean s) i tg req = none := x
    simp only [Goal, mid, x, x', hi, show (clean s).f = s.f from rfl, if_false, if_true, Option.bind_none,
      Bool.false_eq_true, go_bind, go_eval (s := (sv, _)) hk, PMF.bind_bind, PMF.pure_bind]
    refine .bind_same _ ?_
    rintro ⟨l, _ | a⟩ hb
    exacts [fine hl rfl rfl h, fine hl rfl rfl (ans hb h)]
  have x' : Mid.find S (clean s) i tg req = some (j, o) := x
  have m := List.mem_of_find?_eq_some x
  obtain ⟨rfl, rfl, r⟩ : o.i = i ∧ o.tag = tg ∧ S.reqId o.req = S.reqId req := by simpa using List.find?_some x
  obtain ⟨e', sk', pk', ck, st, st₀, l₀, a', a₁, a₂, b, h1, hc, h3, h4, h5, h6, h7, h8, h9, hs, ha, h10, h11, h12⟩ :=
    h.sess _ m
  obtain ⟨rfl, rfl⟩ : sk' = sk ∧ pk' = pk := by simpa [hk, eq_comm] using hc.1
  have ag := (h.answer hc hs ha).1 req r.symm
  cases y : o.reply with
  | none =>
    simp only [Goal, mid, x, x', y, hi, show (clean s).f = s.f from rfl, if_false, if_true, Option.bind_some,
      Bool.false_eq_true, go_bind, go_eval (s := (sv, _)) hk, PMF.bind_bind, PMF.pure_bind, Option.isSome_none]
    refine .bind_same _ ?_
    rintro ⟨l, _ | a⟩ hb
    · exact fine hl rfl rfl h
    refine fine hl rfl rfl (ans hb (h.put (fs := s.f.sessions) rfl rfl rfl rfl h.len h.len' (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_))
    refine ⟨e', sk', pk', ck, st, st₀, l₀, a', a₁, a₂, b, h1, hc, h3, h4, h5, h6, h7, h8, h9, hs, ha, h10, h11, ?_⟩
    rintro _ ⟨⟩
    exact hl.again _ _ _ _ l _ (by rw [May, ← ag]; exact hb)
  | some a =>
    obtain rfl := h12 a y
    simp only [Goal, mid, x, x', y, hi, hp, show (clean s).f = s.f from rfl, show (clean s).keys = s.keys from rfl,
      if_false, if_true, Option.bind_some, go_map, go_hon, ← ag,
      Bool.false_eq_true, go_bind, go_eval (s := (sv, _)) hk, PMF.bind_bind, PMF.pure_bind, Option.isSome_some]
    refine .bind_same _ ?_
    rintro ⟨l, _ | a⟩ hb
    exacts [fine hl rfl rfl h, fine hl rfl rfl (ans hb h)]

omit h in
theorem nonces_support {n xs} (m : xs ∈ (nonces K n).support) :
    ∃ ys : List O, ys.length = n ∧ xs = ys.map K.bytes := by
  induction n generalizing xs with
  | zero => exact ⟨[], rfl, by simpa [nonces] using m⟩
  | succ n ih =>
    simp only [nonces, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
    obtain ⟨y, -, l, m, rfl⟩ := m
    obtain ⟨ys, rfl, rfl⟩ := ih m
    exact ⟨y :: ys, rfl, rfl⟩

omit h in
theorem cL_start {k : ℕ} {ck} (hk : c.keys[k]? = some (some ck)) (tg xs) :
    (cL C (.start k tg xs) c).eval H = ((C.start ck tg (xs.map List.length)).eval H).map fun o =>
      (([o.1], o.2.map Prod.fst), { c with sessions := c.sessions ++
        [o.2.map fun r => ((S.cref ck, tg, xs), (ck, tg, xs), r.2, false)] }) := by
  simp only [cL, Scheme.clients, hk, eval_bind, eval_map,
    PMF.bind_map, PMF.map_comp, pure_def, eval_pure]
  rw [← PMF.bind_pure_comp]
  congr 1; funext ⟨l, o⟩; cases o <;> rfl

omit h in
theorem cR_start {k : ℕ} {ck} (hk : c'.keys[k]? = some (some ck)) (tg xs) :
    (cR C (.start k tg xs) c').eval H = ((C.start ck tg (xs.map List.length)).eval H).map fun o =>
      (([o.1], o.2.map Prod.fst), { c' with sessions := c'.sessions ++
        [o.2.map fun r => ((S.cref ck, tg, xs), (ck, tg, xs), r.2)] }) := by
  simp only [cR, Scheme.clients, hk, eval_bind, eval_map,
    PMF.bind_map, PMF.map_comp, pure_def, eval_pure]
  rw [← PMF.bind_pure_comp]
  congr 1; funext ⟨l, o⟩; cases o <;> rfl

/-- A start that opens no session. -/
theorem Inv.skip (hd : List Triple) (m : Marks) :
    Inv hl { s with f.sessions := s.f.sessions ++ [none], hidden := hd, m := m } sv
      { c with sessions := c.sessions ++ [none] } { c' with sessions := c'.sessions ++ [none] } :=
  { h with
    len := by simp [h.len], len' := by simp [h.len']
    sess := fun p x => by
      have y := h.sess p x
      have lt : p.1 < s.f.sessions.length := by
        obtain ⟨e, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := y
        exact (List.getElem?_eq_some_iff.1 h1).1
      simpa only [List.getElem?_append_left lt, List.getElem?_append_left (h.len ▸ lt),
        List.getElem?_append_left (h.len' ▸ lt)] using y
    look := fun j e x => h.look j e (by
      rcases lt_or_ge j s.f.sessions.length with lt | ge
      · simpa only [List.getElem?_append_left lt] using x
      · simp only [List.getElem?_append_right ge] at x
        have := List.mem_of_getElem? x
        simp at this) }

theorem step_start (hn : ∀ ys : List O, ys.length = S.nOut → K.okLens (ys.map fun y => (K.bytes y).length))
    (k tg xs) : Goal hl lim e t₀ t s sv c c' D (.cli (.start k tg xs)) := by
  have hh : s.f.held[k]?.join = (c.keys[k]?.join).map S.cref := by
    rw [h.held, List.getElem?_map]; rcases c.keys[k]? with _ | _ | _ <;> rfl
  cases hk : c.keys[k]?.join with
  | none =>
    simp only [Goal, mid, clean, hh, hk, Option.map_none, Option.bind_none, go_map]
    erw [go_toC, go_toC]
    have a : (cL C (.start k tg xs) c).eval H = PMF.pure (([], none), { c with sessions := c.sessions ++ [none] }) := by
      simp only [cL, Scheme.clients]
      rcases x : c.keys[k]? with _ | _ | _ <;> simp [x] at hk ⊢
    have b : (cR C (.start k tg xs) c').eval H = PMF.pure (([], none), { c' with sessions := c'.sessions ++ [none] }) := by
      simp only [cR, Scheme.clients, h.ckeys]
      rcases x : c.keys[k]? with _ | _ | _ <;> simp [x] at hk ⊢
    simp only [a, b, PMF.pure_bind]
    exact fine hl rfl (by simp [clean]) (h.skip _ _)
  | some ck =>
    have hk : c.keys[k]? = some (some ck) := Option.join_eq_some_iff.1 hk
    obtain ⟨i, sk, pk, ho, hc⟩ := h.canon ck (List.mem_of_getElem? hk)
    have hk' : c'.keys[k]? = some (some ck) := h.ckeys ▸ hk
    by_cases ok : K.okLens (xs.map List.length) <;>
      simp only [Goal, mid, clean, hh, hk, Option.join_some, Option.map_some, Option.bind_some, ho, ok,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, go_map, go_bind, go_coin,
        PMF.bind_bind, PMF.pure_bind]
    swap
    · erw [go_toC, go_toC]
      have bl : (Scheme.blanks (xs.map List.length)).map List.length = xs.map List.length := by
        simp [Scheme.blanks]
      simp only [Bool.false_eq_true, if_true, if_false, cL_start hk, cR_start hk', bl, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine .bind_same _ ?_
      rintro ⟨l, _ | o⟩ m
      · exact fine hl rfl (by simp [clean]) (h.skip _ _)
      · exact absurd (hl.start _ _ _ _ _ m).2.1 ok
    refine .bind_same _ fun xs' m => ?_
    obtain ⟨ys, hy, rfl⟩ := nonces_support m
    have tk : (ys.map K.bytes).take S.nOut = ys.map K.bytes := List.take_of_length_le (by simp [hy])
    have ok' : K.okLens ((ys.map K.bytes).map List.length) := by rw [List.map_map]; exact hn ys hy
    have ln : (ys.map K.bytes).length = S.nOut := by simp [hy]
    rw [tk]
    generalize ys.map K.bytes = xs' at ok' ln
    erw [go_toC, go_toC]
    have rl := hl.relen ck tg _ _ ok ok'
    simp only [Bool.false_eq_true, if_true, if_false, cL_start hk, cR_start hk', rl, PMF.bind_map, PMF.map_comp, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    refine .bind_same _ ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩ m
    · exact fine hl rfl (by simp [clean]) (h.skip _ _)
    have lx : xs.length = S.nOut := by
      simpa using (hl.start ck tg (xs.map List.length) _ _ (by
        rw [May, rl]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, m, rfl⟩)).1
    simp only [Prod.map, Option.map_some, id, go_bind, go_values hl.last (s := (sv, _)) hc.1, PMF.pure_bind,
      go_pure]
    by_cases z : none ∈ xs'.map (valOf hl.last sk tg)
    · exact broken hl (.inl (by simp only [Marks.rare, z, decide_true, Bool.or_true]))
    obtain ⟨sd, x, l₁, y⟩ := h.made sk pk (List.mem_of_getElem? hc.1)
    obtain ⟨l', g⟩ := hc.2.2
    obtain ⟨a, ha, -⟩ := hl.honest.answer sd x l₁ sk pk y l' ck g tg _ _ _ _ m
    refine fine hl rfl (by simp [clean, lx, Mid.put]) ?_
    have := h.put (j := s.f.sessions.length) (o := ⟨i, tg, xs.map List.length, req, xs', (), (), none⟩)
      (fs := s.f.sessions ++ [some ⟨S.cref ck, tg, req, xs, true⟩])
      (d := { c with sessions := c.sessions ++
        [some ((S.cref ck, tg, xs), (ck, tg, xs), setLens (xs.map List.length) st, false)] })
      (d' := { c' with sessions := c'.sessions ++ [some ((S.cref ck, tg, xs'), (ck, tg, xs'), st)] })
      rfl rfl rfl rfl (by simp [h.len]) (by simp [h.len'])
      (fun k ne => by grind) (fun k ne => by have := h.len; grind) (fun k ne => by have := h.len'; grind)
      ⟨⟨S.cref ck, tg, req, xs, true⟩, sk, pk, ck, st, st, l, a, (S.cref ck, tg, xs), (S.cref ck, tg, xs'), false,
        by simp, hc, by simp [← h.len], by simp [← h.len'], rfl, rfl,
        lx, ln, fun x m => by
          cases v : valOf hl.last sk tg x with
          | none => exact absurd (List.mem_map.2 ⟨x, m, v⟩) z
          | some _ => rfl, m, ha, fun _ => rfl, fun x => absurd rfl x, nofun⟩
    exact { this with }

omit h in
theorem cL_finish {j : ℕ} {a₁ a st b} (hj : c.sessions[j]? = some (some (a₁, a, st, b))) (resp) :
    (cL C (.finish j resp) c).eval H = ((C.finish st resp).eval H).bind fun o =>
      ((o.1.2.elim (pure none) fun d => some <$> outs C a d).eval H).map fun y => (([o.1.1], y), { c with
        sessions := c.sessions.set j (some (a₁, a, o.2, mark C b o.1.2))
        accepted := c.accepted ++ y.toList.map fun y => ⟨a₁.1, a₁.2.1, a₁.2.2, y⟩
        rejected := c.rejected + if y.isSome then 0 else 1 }) := by
  have : ¬ (⊤ : ℕ∞) ≤ c.rejected := by simp
  simp only [cL, Scheme.clients, hj, this, if_false, eval_bind, eval_map, PMF.bind_map, PMF.bind_bind]
  congr 1; funext ⟨⟨l, d⟩, st⟩
  cases d <;> simp [PMF.pure_map, PMF.map_comp, ← PMF.bind_pure_comp, Function.comp_def]

omit h in
theorem cR_finish {j : ℕ} {a₁ a st} (hj : c'.sessions[j]? = some (some (a₁, a, st))) (resp) :
    (cR C (.finish j resp) c').eval H = ((C.finish st resp).eval H).bind fun o =>
      ((o.1.2.elim (pure none) fun d => some <$> outs C a d).eval H).map fun y => (([o.1.1], y), { c' with
        sessions := c'.sessions.set j (some (a₁, a, o.2))
        accepted := c'.accepted ++ y.toList.map fun y => ⟨a₁.1, a₁.2.1, a₁.2.2, y⟩
        rejected := c'.rejected + if y.isSome then 0 else 1 }) := by
  have : ¬ (⊤ : ℕ∞) ≤ c'.rejected := by simp
  simp only [cR, Scheme.clients, hj, this, if_false, eval_bind, eval_map, PMF.bind_map, PMF.bind_bind]
  congr 1; funext ⟨⟨l, d⟩, st⟩
  cases d <;> simp [PMF.pure_map, PMF.map_comp, ← PMF.bind_pure_comp, Function.comp_def]

theorem Inv.outs {i sk pk ck} (hc : Canon H sv.keys i sk pk ck) (tg) (xs : List Bytes) (d : List C.Dev)
    (ln : d.length = xs.length) (hd : ∀ a ∈ d, a = C.one) :
    (outs C (ck, tg, xs) d).eval H = PMF.pure (xs.map fun x => (valOf hl.last sk tg x).getD []) := by
  obtain ⟨sd, x, l, y⟩ := h.made sk pk (List.mem_of_getElem? hc.1)
  obtain ⟨l', g⟩ := hc.2.2
  have f : ∀ x, (C.fn ck C.one tg x).eval H = PMF.pure (valOf hl.last sk tg x) := fun z => by
    obtain ⟨_, v⟩ := gives_evaluate hl.last sk tg z
    rw [hl.honest.names.full pk _ l' ck (by rw [g]; simp), hc.2.1, hl.honest.consistent sd x l sk pk y, v,
      PMF.pure_map]
  unfold Swap.outs
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rcases d with _ | ⟨a, d⟩
    · simp at ln
    obtain rfl := hd a (.head _)
    have := ih d (by simpa using ln) fun a m => hd a (.tail _ m)
    simp only [List.zip_cons_cons, List.mapM_cons, eval_bind, eval_map, f, PMF.pure_map, PMF.pure_bind] at this ⊢
    rw [this]; simp

omit h in
theorem touch_eq (l : List Bytes) (i tg) (s : Mid) : ∃ r m, ∀ b,
    l.foldl (fun s x => s.touch (i, tg, x)) { s with m.odd := b } =
      { s with reads := r, m.touched := m, m.odd := b } := by
  induction l generalizing s with
  | nil => exact ⟨_, _, fun _ => rfl⟩
  | cons x l ih =>
    obtain ⟨r, m, e⟩ := ih (s.touch (i, tg, x))
    exact ⟨r, m, e⟩

theorem step_finish (j resp) : Goal hl lim e t₀ t s sv c c' True (.cli (.finish j resp)) := by
  cases hj : s.f.sessions[j]?.join with
  | none => simp only [Goal, mid, clean, hj]; exact fine hl rfl rfl h
  | some e₀ =>
  by_cases li : lim ≤ s.f.rejected
  · simp only [Goal, mid, clean, hj, li, if_true]; exact fine hl rfl rfl h
  have hj' := Option.join_eq_some_iff.1 hj
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h.look j e₀ hj')
  have mo : (j, o) ∈ s.sessions := by
    obtain ⟨l₁, l₂, x, -⟩ := List.lookup_eq_some_iff.1 ho
    rw [x]; simp
  obtain ⟨_, sk, pk, ck, st, st₀, l₀, a, a₁, a₂, b, h1, hc, h3, h4, h5, h6, h7, h8, h9, hs, ha, h10, h11, h12⟩ :=
    h.sess _ mo
  obtain rfl : e₀ = _ := by simpa [hj'] using h1
  have lt : j < s.f.sessions.length := (List.getElem?_eq_some_iff.1 hj').1
  have an := h.answer hc hs ha
  have put : ∀ (o' : Own Unit) st' x b' (ac ac' rj rj'), o' = { o with reply := o'.reply } →
      (∀ y, o'.reply = some y → y = a) → May H (C.finish st resp) (x, st') →
      Inv hl { s.put j o' with f.sessions := s.f.sessions.set j (some { e₀ with isOpen := false }) } sv
        { c with sessions := c.sessions.set j (some (a₁, (ck, o.tag, e₀.inputs), setLens o.lens st', b'))
                 accepted := ac, rejected := rj }
        { c' with sessions := c'.sessions.set j (some (a₂, (ck, o.tag, o.xs), st'))
                  accepted := ac', rejected := rj' } := by
    intro o' st' x b' ac ac' rj rj' eo hr hm
    rw [eo]
    exact h.put rfl rfl rfl rfl (by simp [h.len]) (by simp [h.len'])
      (fun k ne => List.getElem?_set_ne ne.symm) (fun k ne => List.getElem?_set_ne ne.symm)
      (fun k ne => List.getElem?_set_ne ne.symm)
      ⟨_, sk, pk, ck, st', st₀, l₀, a, a₁, a₂, b', List.getElem?_set_self lt, hc,
        List.getElem?_set_self (h.len ▸ lt), List.getElem?_set_self (h.len' ▸ lt), h5, h6, h7, h8, h9, hs, ha,
        nofun, fun _ => ⟨_, _, _, hm⟩, hr⟩
  simp only [Goal, mid, clean, hj, li, if_false, if_true, Bool.false_eq_true, go_bind]
  erw [go_toC, go_toC]
  simp only [cL_finish h3, cR_finish h4, hl.relenFin, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, ho]
  refine .bind_same _ ?_
  rintro ⟨⟨l, _ | d⟩, st'⟩ hm
  · simp only [Prod.map, id, Option.elim, pure_def, eval_pure, PMF.pure_bind, go_pure']
    refine fine hl rfl ?_ { put o st' _ _ _ _ _ _ rfl h12 hm with }
    have : ¬ (e₀.isOpen ∧ ((o.i, e₀.tag, e₀.req), resp) ∈ s.f.answers) := fun ⟨x, y⟩ => by
      obtain ⟨sk', pk', l', z, w⟩ := h.answers _ y
      obtain ⟨rfl, rfl⟩ : sk' = sk ∧ pk' = pk := by simpa [hc.1, eq_comm] using z
      dsimp only at w
      rw [h5, h6] at w
      obtain rfl : resp = a := by simpa using an.2.1 _ w
      have := an.2.2 _ (h10 x ▸ hm)
      cases this
    simp only [clean, Mid.put, Bool.false_or]
    congr 2
    cases y : e₀.isOpen
    · rfl
    · exact decide_eq_false fun z => this ⟨y, z⟩
  have op : e₀.isOpen := by
    by_contra x
    obtain ⟨u, r, y, z⟩ := h11 x
    simpa using hl.honest.once _ _ _ _ z _ _ _ hm
  obtain rfl := h10 op
  by_cases dv : ∀ a ∈ d, a = C.one
  swap
  · simp only [Prod.map, id, Option.elim, eval_map, PMF.bind_map, Function.comp_def]
    refine .bind_left fun ys _ => Lift.of_forall fun x hx _ _ => Or.inl (Or.inr ⟨trivial, go_dev ?_ _ x hx⟩)
    exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (h.len ▸ lt)), by simpa [mark] using .inr (by simpa using dv)⟩
  obtain rfl := hl.exact _ _ _ _ _ _ hs _ ha _ _ _ _ hm dv
  have ln : d.length = S.nOut := by simpa [h8] using hl.honest.devs _ _ _ _ _ _ hs _ _ _ _ hm
  have tk : e₀.inputs.take S.nOut = e₀.inputs := List.take_of_length_le h7.le
  obtain ⟨r, m, tc⟩ := touch_eq e₀.inputs o.i e₀.tag (Mid.put
    { s with f.sessions := s.f.sessions.set j (some { e₀ with isOpen := false }) } j
    { o with reply := some (o.reply.getD resp) })
  have t1 := tc s.m.odd
  have t2 := tc false
  have inv := put { o with reply := some (o.reply.getD resp) } st' (l, some d) (mark C b (some d))
  simp only [Prod.map, id, Option.elim, eval_map, h.outs hc _ _ d (ln.trans h7.symm) dv,
    h.outs hc _ _ d (ln.trans h8.symm) dv, PMF.pure_map, PMF.pure_bind, tk]
  cases y : o.reply with
  | none =>
    simp only [y] at t1 t2 inv
    simp only [go_bind, go_pure, PMF.pure_bind, go_checks hl.last (s := (sv, _)) hc.1 rfl h9,
      go_values hl.last (s := (sv, _)) hc.1]
    erw [t1, t2]
    refine fine hl (by simp [h5]) (by simp [clean, op]) { inv _ _ _ _ trivial (by simp) hm with }
  | some a =>
    obtain rfl := h12 a y
    simp only [y] at t1 t2 inv
    simp only [go_bind, go_pure, PMF.pure_bind, go_values hl.last (s := (sv, _)) hc.1]
    erw [t1, t2]
    refine fine hl (by simp [h5]) (by simp [clean, op]) { inv _ _ _ _ trivial (by simp) hm with }

theorem step (hn : ∀ ys : List O, ys.length = S.nOut → K.okLens (ys.map fun y => (K.bytes y).length)) (q) :
    Goal hl lim e t₀ t s sv c c' True q := by
  rcases q with ⟨_, x⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
  exacts [x.elim, step_key h _, step_corrupt h _, step_upkeep h _, step_eval h _ _ _, step_value h _ _ _,
    step_check h _ _ _ _, step_load h _, step_start h hn _ _ _, step_finish h _ _]

omit h in
theorem rare_stays (q) (hs : s.m.rare) : Comp.Leaves (fun o => o.2.m.rare) (mid (M := M) K false lim q s) := by
  have tc : ∀ (l : List Bytes) i tg (s : Mid), s.m.rare →
      (l.foldl (fun s x => s.touch (i, tg, x)) s).m.rare := fun l i tg s hs => by
    induction l generalizing s with
    | nil => exact hs
    | cons x l ih => exact ih _ (by revert hs; simp only [Marks.rare, Mid.touch]; grind)
  have up : ∀ (m : Marks) z o, m.rare → ({ m with zero := m.zero || z, odd := o } : Marks).rare :=
    fun m z o => by simp only [Marks.rare]; grind
  rcases q with ⟨_, x⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact x.elim
  all_goals
    simp only [mid]
    repeat' first
      | split
      | refine Comp.Leaves.map _ fun _ => ?_
      | refine Comp.Leaves.bind _ fun _ => ?_
      | refine Comp.Leaves.pure ?_
  all_goals first
    | exact hs
    | exact up _ _ _ (tc _ _ _ _ hs)
    | (revert hs; simp only [Marks.rare, Mid.touch, Mid.put]; grind)

omit h in
theorem serve_wrap_at {G G' σ σ' α : Type} {RG : G → Type} {RG' : G' → Type}
    (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (g : ∀ q, σ' → Comp Q R (RG' q × σ')) (A : M.Adv G RG α) (s s') :
    (M.at H e t₀).run (serve (M := M) g (wrap k A s) s') = ((M.at H e t₀).run (drive (M := M.at H e t₀)
      (through (M := M.at H e t₀) k fun q s => hon (g q s)) A (s, s'))).map
      fun o => ((o.1, o.2.1), o.2.2) := by
  rw [← run_map' (M := M.at H e t₀), ← serve_wrap (M := M.at H e t₀), Cl.serve_at H e t₀]
  congr 2
  unfold wrap; congr 1; funext q s; cases q <;> rfl

end Swap
open Swap

theorem dummy_dec {cKey cLoad cBlind cEval cFin cVal : ℕ}
    (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal) {α : Type}
    {Z : Env M (fun _ => False) Leak α} (E : α → Prop) :
    Pr (dummyRun K C lim Z) (fun o => E o.1.1 ∧ o.1.2.m.rare = false ∧ ¬ Dev o.2.2) ≤
      Pr (midRun K ((S.simulated C false).clients ⊤) true lim Z)
        fun o => E o.1.1 ∧ o.1.2.m.any = false := by
  show Pr (midRun K ((S.simulated C.marked false).clients ⊤ : ∀ q, CL C → _) false lim Z) _ ≤
    Pr (midRun K ((S.simulated C false).clients ⊤ : ∀ q, CR C → _) true lim Z) _
  rw [← cL_eq, ← cR_eq]
  refine (h.avg.pr_le (ε := 0) fun H hl τ e t₀ => ?_).trans (add_zero _).le
  rw [midAdv, midAdv, serve_wrap_at, serve_wrap_at, Privacy.Pr_map, Privacy.Pr_map]
  refine (run_lift_of (M := M.at H e t₀) (ε := 0)
    (Ψ := fun o o' => Bad (C := C) True o.2 ∨ (o.1 = o'.1 ∧ Rel hl o.2 o'.2)) fun t =>
    (drive_until_bad (M := M.at H e t₀) (Rel hl) (Bad (C := C) True) (fun _ => False) ?_ (by simp) ?_ Z
      ⟨rfl, rfl, by constructor <;> first | rfl | simp⟩ t).mono
      (fun _ _ x => x.imp_right fun x => (x.resolve_left id).imp_right And.left) le_rfl).pr_le fun a b x y => ?_
  · rintro q ⟨s, sv, c⟩ t b o ho
    unfold through at ho
    erw [run_map] at ho
    obtain ⟨o₁, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact b.imp (fun b => ((rare_stays q b).of_sim _ _).run _ _ o₁ h₁) fun b => ⟨trivial, go_dev b.2 _ o₁ h₁⟩
  · rintro q ⟨s, sv, c⟩ ⟨s', sv', c'⟩ t ⟨e1, e2, i⟩ - -
    dsimp only at e1 e2 i
    subst s' sv'
    unfold through
    erw [run_map, run_map]
    exact Lift.map_iff ((step i h.nonce q).mono (fun _ _ x => x.imp_right .inr) le_rfl)
  · obtain ⟨x1, x2, -⟩ := x.resolve_left fun z => z.elim (by simp [y.2.1]) fun z => y.2.2 z.2
    exact ⟨x1 ▸ y.1, by rw [x2]; simpa [clean, Marks.any, Marks.rare] using y.2.1⟩

end Sylvanite.Final.Uc.Wrap
