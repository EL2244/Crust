import Sylvanite.Proof.Math.Cost.StrictDefs
import Sylvanite.Proof.Math.Nizk.Natural
/-! A server may refuse requests whose opening the forger has not hashed itself. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} {α β : Type}

/-! ### The three tables as one -/

def splitS (J : Log S.Q S.R) : S.Logs := (J.left, J.right.left, J.right.right)

theorem splitS_add (e) (J : Log S.Q S.R) : splitS (e :: J) = Logs.add e (splitS J) := by
  rcases e with ⟨q | q | q, r⟩ <;> rfl

theorem splitS_surj (L : S.Logs) : ∃ J, splitS J = L := by
  obtain ⟨a, b, c⟩ := L
  induction a with
  | cons e a ih => obtain ⟨J, h⟩ := ih; exact ⟨⟨.inl e.1, e.2⟩ :: J, by rw [splitS_add, h]; rfl⟩
  | nil =>
  induction b with
  | cons e a ih =>
    obtain ⟨J, h⟩ := ih; exact ⟨⟨.inr (.inl e.1), e.2⟩ :: J, by rw [splitS_add, h]; rfl⟩
  | nil =>
  induction c with
  | cons e a ih =>
    obtain ⟨J, h⟩ := ih; exact ⟨⟨.inr (.inr e.1), e.2⟩ :: J, by rw [splitS_add, h]; rfl⟩
  | nil => exact ⟨[], rfl⟩

theorem run_splitS (c : S.M α) (J : Log S.Q S.R) :
    c.run S.rom (splitS J) = (c.run (ro (unif S.R)) J).map fun o => (o.1, splitS o.2) :=
  (run_ro_split₃ (unif S.R) c J).symm

theorem outS_splitS (c : S.M α) (J : Log S.Q S.R) : outS c (splitS J) = out (unif S.R) c J := by
  rw [outS, run_splitS, PMF.map_comp]; rfl

theorem outS_run (c' : S.M β) (c : S.M α) (L : S.Logs) :
    ((c'.run S.rom L).bind fun o => outS c o.2) = outS c L := by
  obtain ⟨J, rfl⟩ := splitS_surj L
  rw [run_splitS, PMF.bind_map, outS_splitS, ← out_run _ c' c J]
  exact congrArg _ (funext fun o => outS_splitS c o.2)

theorem outS_bind (c : S.M α) (f : α → S.M β) (L : S.Logs) :
    outS (c >>= f) L = (c.run S.rom L).bind fun o => outS (f o.1) o.2 := by
  simp only [outS, run_bind, PMF.map_bind]

theorem run_hash_cached {q : S.HQ} {r} {L : S.Logs} (h : L.1.get q = some r) :
    (hash q).run S.rom L = PMF.pure (r, L) := by
  rw [run_hash_rom, ro_of_some _ h, PMF.pure_map]

theorem quiet_cl {c : S.M α} (h : c.Cost wCl 0) (L : S.Logs) :
    ∀ o ∈ (c.run S.rom L).support, o.2.2.1 = L.2.1 := by
  induction c generalizing L with
  | pure a => intro o ho; simp at ho; rw [ho]
  | sample p k ih =>
    intro o ho
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih b (h.of_sample b) L o ho
  | query q k ih =>
    intro o ho
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    have h1 := h.of_query
    rw [ih _ (by simpa using h1.2 b.1) _ o ho]
    rcases q with q | q | q
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb; rfl
    · simp [wCl] at h1
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; rfl

/-! ### The invariant -/

variable {X : S.OwnExt}

theorem Kept.nil : Kept X [] [] := ⟨fun q => by simp, fun _ _ => rfl⟩

theorem Kept.le {Λ L} (h : Kept X Λ L) : Log.Le Λ L := fun q r e => by
  rw [h.get] at e; split at e; exacts [e, by cases e]

theorem Kept.skip {Λ L} (h : Kept X Λ L) {q} (hq : X.keep q = false) (r) :
    Kept X Λ (⟨q, r⟩ :: L) := by
  refine ⟨fun q' => ?_, fun f hf => ?_⟩
  · rw [h.get]; split
    · rw [Log.get_cons_ne (by rintro rfl; simp_all)]
    · rfl
  · have : f ⟨q, r⟩ = none := by
      cases e : f ⟨q, r⟩; · rfl
      have := hf ⟨q, r⟩ (by simp [e]); simp_all
    simp [List.findSome?_append, h.first f hf, this]

theorem Kept.ro {Λ L} (h : Kept X Λ L) (q) : ∀ o ∈ (S.cl.ro q L).support,
    Kept X ((if X.keep q then [⟨q, o.1⟩] else []) ++ Λ) o.2 := by
  intro o ho
  by_cases hq : X.keep q = true
  swap
  · rw [if_neg hq, List.nil_append]
    rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
    exacts [h, h.skip (by simpa using hq) _]
  rw [if_pos hq, List.singleton_append]
  rcases mem_support_ro _ ho with ⟨e', e⟩ | ⟨-, -, e⟩ <;> rw [e]
  · refine ⟨fun q' => ?_, fun f hf => ?_⟩
    · by_cases e1 : q' = q
      · subst e1; simp [hq, e']
      · rw [Log.get_cons_ne e1, h.get]
    · rw [List.reverse_cons, List.findSome?_append, h.first f hf]
      cases e2 : L.reverse.findSome? f with
      | some b => rfl
      | none =>
        have := List.findSome?_eq_none_iff.1 e2 _ (List.mem_reverse.2 (Log.mem_of_get e'))
        simp [this]
  · refine ⟨fun q' => ?_, fun f hf => ?_⟩
    · by_cases e1 : q' = q
      · subst e1; simp [hq]
      · rw [Log.get_cons_ne e1, Log.get_cons_ne e1, h.get]
    · simp only [List.reverse_cons, List.findSome?_append, h.first f hf]

theorem Kept.rom {Λ} {L : S.Logs} (h : Kept X Λ L.2.1) (q) : ∀ o ∈ (S.rom q L).support,
    Kept X (X.note q o.1 ++ Λ) o.2.2.1 := by
  intro o ho
  rcases q with q | q | q
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho; exact h
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    exact h.ro q y hy
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; exact h

theorem Kept.free {Λ} {c : Comp S.cl.Q S.cl.R α} (hc : c.Cost (wKeep X) 0) {L} (h : Kept X Λ L) :
    ∀ o ∈ (c.run S.cl.ro L).support, Kept X Λ o.2 := by
  induction c generalizing L with
  | pure a => intro o ho; simp at ho; rw [ho]; exact h
  | sample p k ih =>
    intro o ho
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih b (hc.of_sample b) h o ho
  | query q k ih =>
    intro o ho
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    have h1 := hc.of_query
    have hq : ¬ X.keep q = true := fun e => by simp [wKeep, e] at h1
    have := h.ro q b hb
    rw [if_neg hq] at this
    exact ih _ (by simpa using h1.2 b.1) this o ho

theorem length_note (q : S.Q) (r) : (X.note q r).length ≤ 1 := by
  rcases q with q | q | q <;> simp only [OwnExt.note] <;> [simp; (split <;> simp); simp]

/-! ### The two servers -/

variable {ext : S.Ext} {c₀ : ℕ} {ε : ℕ → ℝ≥0∞} (V : Staged X ext c₀ ε) {σ : Type}

/-- What a server does after it has accepted a proof, and on a check. -/
structure Server (X : S.OwnExt) (σ : Type) where
  kid : S.H.Kid
  K : S.P.FullKey
  cont : S.cl.L → ClSt S.H → S.Request → σ → S.M (Option S.Response × σ)
  chk : S.H.Tag → S.H.Input → S.H.Out → S.M Bool
  chk_quiet : ∀ t x o, (chk t x o).Cost wCl 0
  cont_kept : ∀ Λ (L : S.Logs) st req s, Kept X Λ L.2.1 →
    L.2.1.evalLog (S.cl.verify st K req.π) = some true →
    ∀ o ∈ ((cont Λ st req s).run S.rom L).support, o.2.2.1 = L.2.1

variable (Y : Server X σ)

noncomputable def Server.gate (Λ : S.cl.L) (tag : S.H.Tag) (req : S.Request) (s : σ) :
    S.M (Option S.Response × σ) := do
  let some h := S.H.toH (← hash (.ht Y.kid tag)) | pure (none, s)
  if ← liftCl (S.cl.verify ⟨Y.kid, tag, h, req.ct⟩ Y.K req.π) then
    Y.cont Λ ⟨Y.kid, tag, h, req.ct⟩ req s
  else pure (none, s)

noncomputable def Server.plain : ∀ q : S.OQ, σ × S.cl.L → S.M (S.OR q × σ × S.cl.L)
  | .hash q, s => (fun r => (r, s.1, X.note q r ++ s.2)) <$> ask q
  | .eval tag req, s => (fun o => (o.1, o.2, s.2)) <$> Y.gate s.2 tag req s.1
  | .check t x o, s => (·, s) <$> Y.chk t x o

noncomputable def Server.strict : ∀ q : S.OQ, σ × S.cl.L → S.M (S.OR q × σ × S.cl.L)
  | .eval tag req, s => do
    if ← V.opened Y.kid s.2 tag req then Y.plain (.eval tag req) s else pure (none, s)
  | q, s => Y.plain q s

/-- What a table shows after `opened` has returned `b`. -/
def Opened (kid : S.H.Kid) (Λ : S.cl.L) (tag : S.H.Tag) (req : S.Request) (b : Bool) (L : S.Logs) :
    Prop :=
  Kept X Λ L.2.1 ∧ ∃ r, L.1.get (.ht kid tag) = some r ∧ ((S.H.toH r = none ∧ b = false) ∨
    ∃ h m, S.H.toH r = some h ∧ L.2.1.evalLog (V.pre ⟨kid, tag, h, req.ct⟩ req.π) = some m ∧
      b = decide (Λ.evalLog (V.walk ⟨kid, tag, h, req.ct⟩ req.π m) = some true))

theorem opened_spec {kid Λ tag req} {L : S.Logs} (h : Kept X Λ L.2.1) :
    ∀ o ∈ ((V.opened kid Λ tag req).run S.rom L).support, Opened V kid Λ tag req o.1 o.2 := by
  intro o ho
  rw [Staged.opened, run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨_, hx, ho⟩ := ho
  obtain ⟨x, hx', rfl⟩ := (PMF.mem_support_map_iff ..).1 (run_hash_rom _ L ▸ hx)
  have hg := ro_get _ hx'
  cases e : S.H.toH x.1 with
  | none =>
    simp only [e, pure_def, run_pure, PMF.mem_support_pure_iff] at ho
    subst ho; exact ⟨h, _, hg, .inl ⟨e, rfl⟩⟩
  | some hh =>
    simp only [e, run_bind, run_liftCl_rom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      pure_def, run_pure, PMF.mem_support_pure_iff] at ho
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := ho
    exact ⟨h.free (V.free ..) y hy, _, hg, .inr ⟨hh, y.1, e, Nizk.run_evalLog (V.det ..) hy, rfl⟩⟩

theorem run_gate {Λ tag req s r} {L : S.Logs} (hg : L.1.get (.ht Y.kid tag) = some r) :
    (Y.gate Λ tag req s).run S.rom L = match S.H.toH r with
      | none => PMF.pure ((none, s), L)
      | some h => ((S.cl.verify ⟨Y.kid, tag, h, req.ct⟩ Y.K req.π).run S.cl.ro L.2.1).bind fun o =>
        if o.1 then (Y.cont Λ ⟨Y.kid, tag, h, req.ct⟩ req s).run S.rom (L.1, o.2, L.2.2)
        else PMF.pure ((none, s), (L.1, o.2, L.2.2)) := by
  rw [Server.gate, run_bind, run_hash_cached hg, PMF.pure_bind]
  dsimp only
  cases S.H.toH r with
  | none => rfl
  | some h =>
    simp only [run_bind, run_liftCl_rom, PMF.bind_map]
    congr 1; funext o
    simp only [Function.comp]; split <;> rfl

/-- After an opening that the forger has hashed, the verifier asks nothing new. -/
theorem opened_cached {kid Λ tag req} {L : S.Logs} (h : Opened V kid Λ tag req true L) (K) :
    ∃ r hh b, L.1.get (.ht kid tag) = some r ∧ S.H.toH r = some hh ∧
      L.2.1.evalLog (S.cl.verify ⟨kid, tag, hh, req.ct⟩ K req.π) = some b := by
  obtain ⟨hk, r, hg, ⟨-, e⟩ | ⟨hh, m, e, h1, h2⟩⟩ := h
  · cases e
  obtain ⟨b, hb⟩ := V.cached _ _ K _ _ h1 (Nizk.evalLog_mono hk.le (of_decide_eq_true h2.symm))
  exact ⟨r, hh, b, hg, e, hb⟩

theorem strict_kept (q : S.OQ) (s : σ × S.cl.L) (L : S.Logs) (h : Kept X s.2 L.2.1) :
    ∀ o ∈ ((Y.strict V q s).run S.rom L).support,
      Kept X o.1.2.2 o.2.2.1 ∧ o.1.2.2.length ≤ s.2.length + OQ.wH q := by
  intro o ho
  cases q with
  | hash q =>
    simp only [Server.strict, Server.plain, run_map, run_ask, PMF.mem_support_map_iff] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact ⟨h.rom q x hx, by have := length_note (X := X) q x.1; simp [OQ.wH]; omega⟩
  | check t x y =>
    simp only [Server.strict, Server.plain, run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact ⟨quiet_cl (Y.chk_quiet ..) L x hx ▸ h, by simp⟩
  | eval t req =>
    simp only [Server.strict, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨b, L₁⟩, h1, ho⟩ := ho
    have hO := opened_spec V h _ h1
    cases b with
    | false => simp at ho; subst ho; exact ⟨hO.1, by simp⟩
    | true =>
      simp only [if_true, Server.plain, run_map, PMF.mem_support_map_iff] at ho
      obtain ⟨x, hx, rfl⟩ := ho
      refine ⟨?_, by simp⟩
      obtain ⟨r, hh, b, hg, e, hb⟩ := opened_cached V hO Y.K
      rw [run_gate Y hg, e] at hx
      simp only [run_ro_of_evalLog _ hb, PMF.pure_bind] at hx
      cases b with
      | false => simp at hx; subst hx; exact hO.1
      | true => exact Y.cont_kept _ L₁ _ _ _ hO.1 hb x hx ▸ hO.1

theorem miss_close {Λ tag req s} {L : S.Logs} (h : Opened V Y.kid Λ tag req false L)
    (k : Option S.Response × σ → S.M α) :
    Close (ε Λ.length) (outS (Y.gate Λ tag req s >>= k) L) (outS (k (none, s)) L) := by
  obtain ⟨hk, r, hg, ⟨e, -⟩ | ⟨hh, m, e, h1, h2⟩⟩ := h <;> rw [outS_bind, run_gate Y hg, e]
  · simp only [PMF.pure_bind]; exact .refl _ _
  have hm := V.miss _ _ _ Y.K _ _ hk h1 (of_decide_eq_false h2.symm)
  rw [← outS_run (liftCl (S.cl.verify ⟨Y.kid, tag, hh, req.ct⟩ Y.K req.π)) (k (none, s)),
    run_liftCl_rom, PMF.bind_map, PMF.bind_bind]
  refine (Close.bind_of_bad (ε := 0) (·.1 = true) hm fun o ho => .of_eq ?_).mono (by simp)
  simp [ho]

/-- **The hop.** -/
theorem plain_close (fin : α × σ × S.cl.L → S.M β) {c : Comp S.OQ S.OR α} {n m T : ℕ}
    (hn : c.Cost OQ.wE n) (hm : c.Cost OQ.wH m) (s : σ × S.cl.L) (L : S.Logs)
    (h : Kept X s.2 L.2.1) (hT : s.2.length + m ≤ T) :
    Close (n * ε T) (outS (c.sim Y.plain s >>= fin) L) (outS (c.sim (Y.strict V) s >>= fin) L) := by
  induction c generalizing n m s L with
  | pure a => exact .refl _ _
  | sample p k ih =>
    simp only [sim_sample, sample_bind, outS, run_sample, PMF.map_bind]
    exact Close.bind_left fun b _ => ih b (hn.of_sample b) (hm.of_sample b) s L h hT
  | query q k ih =>
    have hn' := hn.of_query
    have hm' := hm.of_query
    have next : Close (((n - OQ.wE q : ℕ) : ℝ≥0∞) * ε T)
        (outS (Y.strict V q s >>= fun o => (k o.1).sim Y.plain o.2 >>= fin) L)
        (outS (Y.strict V q s >>= fun o => (k o.1).sim (Y.strict V) o.2 >>= fin) L) := by
      rw [outS_bind, outS_bind]
      refine Close.bind_left fun o ho => ?_
      have := strict_kept V Y q s L h o ho
      exact ih _ (hn'.2 _) (hm'.2 _) _ _ this.1 (by omega)
    simp only [sim_query, bind_assoc]
    cases q with
    | hash q => exact next
    | check => exact next
    | eval t req =>
      refine (Close.trans (ε := ε T) ?_ next).mono (le_of_eq ?_)
      · rw [← outS_run (V.opened Y.kid s.2 t req), Server.strict, bind_assoc,
          outS_bind (V.opened ..)]
        refine Close.bind_left fun o ho => ?_
        have hO := opened_spec V h _ ho
        obtain ⟨b, L₁⟩ := o
        cases b with
        | true => exact .refl _ _
        | false =>
          simp only [Server.plain, bind_map_left]
          exact (miss_close V Y hO _).mono (V.mono (by omega))
      · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hn'.1; simp [OQ.wE] at this; omega⟩
        simp [OQ.wE]; ring

end Sylvanite.Cost
