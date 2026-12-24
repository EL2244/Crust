import NistP.Arith.StepSound
/-! # Soundness of the arithmetic checker -/
namespace NistP.Arith
open Isa

/-- The definitions hold for the atoms from `n` on. -/
def DefsHold (σ : Nat → W) (ρ : Nat → Int) : Nat → List Def → Prop
  | _, [] => True
  | n, d :: r => ρ n = d.eval σ ρ ∧ DefsHold σ ρ (n + 1) r

def DefsScoped : Nat → List Def → Prop
  | _, [] => True
  | n, d :: r => d.varsLt n = true ∧ DefsScoped (n + 1) r

theorem defs_exist (σ : Nat → W) : ∀ (l : List Def) (n : Nat) (ρ0 : Nat → Int), DefsScoped n l →
    ∃ ρ, (∀ i, i < n → ρ i = ρ0 i) ∧ DefsHold σ ρ n l
  | [], _, ρ0, _ => ⟨ρ0, fun _ _ => rfl, trivial⟩
  | d :: r, n, ρ0, h => by
    obtain ⟨ρ, h1, h2⟩ := defs_exist σ r (n + 1) (fun i => if i = n then d.eval σ ρ0 else ρ0 i) h.2
    have lt : ∀ i, i < n → ρ i = ρ0 i := fun i hi => by
      rw [h1 i (by omega)]; simp [Nat.ne_of_lt hi]
    refine ⟨ρ, lt, ?_, h2⟩
    rw [h1 n (by omega)]
    cases d with
    | div p k => simp only [Def.eval, ↓reduceIte]; rw [Poly.eval_congr h.1 lt]
    | quot p k => simp only [Def.eval, ↓reduceIte]; rw [Poly.eval_congr h.1 lt]
    | rne p k => simp only [Def.eval, ↓reduceIte]; rw [Poly.eval_congr h.1 lt]
    | wide n k => simp [Def.eval]
    | word lo m => simp [Def.eval]

theorem Inv.setNA {cx : Ctx} {w : World cx} {s : St} (I : Inv w s) (n : Nat) : Inv w { s with nA := n } :=
  ⟨I.atoms, I.facts, I.rep, I.mults, I.sat, I.ok, I.last, I.fe, I.wide, I.guess⟩

theorem run_sound (cx : Ctx) : ∀ (cert : List Cmd) (s s' : St), run cx cert s = some s' →
    ∃ l, DefsScoped s.nA l ∧ ∀ w : World cx, DefsHold w.σ w.ρ s.nA l → Inv w s → Inv w s'
  | [], s, s', h => by cases h; exact ⟨[], trivial, fun _ _ I => I⟩
  | c :: r, s, s', h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    obtain ⟨l, h1, h2⟩ := run_sound cx r t s' h
    unfold step at ht
    split at ht
    · simp only [Option.bind_eq_some_iff] at ht
      obtain ⟨u, hu, ht⟩ := ht
      split at ht
      · rename_i hc
        cases ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨u.2 :: l, ⟨hc.2, h1⟩, fun w hd I => h2 w hd.2 ((step1_sound I hc.1 hu hd.1).setNA _)⟩
      · cases ht
    · simp only [Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact ⟨l, h1, fun w hd I => h2 w hd ((step0_sound I hu).setNA _)⟩

theorem Inv.elemsOk {cx : Ctx} {w : World cx} {s : St} (I : Inv w s) {at' : Nat → Option Atom} {y : List W}
    (ha : At w.σ at' y) {env : List Int}
    (he : ∀ j p, s.fe.get j = some p → (cx.spec.m : Int) ∣ env.getD j 0 - p.eval w.ρ) :
    ∀ {es : List Fe} {vs : List Nat} {hs : List (Cof × Cof)}, Arith.elemsOk cx s at' es vs hs = true →
      Congr cx.spec.m (es.map (·.val cx.spec.out.words y)) (vs.map (env.getD · 0))
  | [], [], _, _ => ⟨rfl, by simp⟩
  | [], _ :: _, _, h => by simp [Arith.elemsOk] at h
  | _ :: _, [], _, h => by simp [Arith.elemsOk] at h
  | _ :: _, _ :: _, [], h => by simp [Arith.elemsOk] at h
  | e :: es, v :: vs, t :: hs, h => by
    simp only [Arith.elemsOk, Bool.and_eq_true] at h
    have ih := I.elemsOk ha he h.2
    refine ⟨by simpa using ih.1, fun k => ?_⟩
    cases k with
    | succ k => simpa using ih.2 k
    | zero =>
      have h1 := h.1
      split at h1
      · rename_i p q hp hq
        split at h1
        · rename_i d hd
          simp only [Option.bind_eq_some_iff] at hd
          obtain ⟨u, hu, hd⟩ := hd
          have a := he v q hq
          have b := I.addMults hd
          have c := Poly.dvd_of_allDvd (ρ := w.ρ) h1
          rw [I.addZeros hu, Poly.eval_sub, I.feOf ha hp] at b
          have := dvd_sub (dvd_sub c b) a
          simp only [List.map_cons, List.getD_cons_zero]
          convert this using 1; ring
        · cases h1
      · cases h1

theorem virt_vext (σ : Nat → W) : Virt (vext σ) := by
  intro n hn
  have : n % vbase < vbase := Nat.mod_lt _ (by decide)
  simp [vext, Nat.not_lt.2 hn, this]

theorem vext_atom (σ : Nat → W) {a : Atom} {k : Nat} (h : a.lt k = true) (hk : k ≤ vbase) : a.eval (vext σ) = a.eval σ := by
  cases a with
  | c v => rfl
  | n n => simp only [Atom.lt, decide_eq_true_eq] at h; simp [Atom.eval, vext, show n < vbase by omega]

theorem le_endNode : ∀ (l : List Stmt) (i : Nat), i ≤ endNode i l
  | [], _ => le_refl _
  | s :: r, i => le_trans (Nat.le_add_right _ _) (le_endNode r (i + s.width))

theorem catNat_congr {σ τ : Nat → W} : ∀ {l : List Slice}, (∀ s ∈ l, s.src.eval σ = s.src.eval τ) → catNat σ l = catNat τ l
  | [], _ => rfl
  | s :: r, h => by
    simp only [catNat]
    rw [h s (by simp), catNat_congr fun t ht => h t (by simp [ht])]

theorem vext_body (F : Calls) (σ : Nat → W) : ∀ (l : List Stmt) (i : Nat), wfBody i l = true → endNode i l ≤ vbase →
    (Sat F σ i l → Sat F (vext σ) i l) ∧ (Ok F (vext σ) l → Ok F σ l)
  | [], _, _, _ => ⟨id, fun _ _ h => by cases h⟩
  | s :: r, i, hw, he => by
    simp only [wfBody, Bool.and_eq_true, List.all_eq_true] at hw
    obtain ⟨h1, h2⟩ := vext_body F σ r _ hw.2 he
    have hi : i + s.width ≤ vbase := le_trans (le_endNode r _) he
    have ha : ∀ a ∈ s.atoms, a.eval (vext σ) = a.eval σ := fun a h => vext_atom σ (hw.1 a h) (by omega)
    have hn : ∀ j, j < s.width → vext σ (i + j) = σ (i + j) := fun j hj => by simp [vext, show i + j < vbase by omega]
    refine ⟨fun h => ⟨?_, h1 h.2⟩, fun h => ok_cons ?_ (h2 fun t ht => h t (by simp [ht]))⟩
    · have h := h.1
      cases s with
      | op o a b c =>
        simp only [Stmt.Sat] at h ⊢
        rw [ha a (by simp [Stmt.atoms]), ha b (by simp [Stmt.atoms]), ha c (by simp [Stmt.atoms]), ← h]
        exact hn 0 (by simp [Stmt.width])
      | cat l =>
        simp only [Stmt.Sat, catEval] at h ⊢
        rw [catNat_congr (τ := σ) fun t ht => ha _ (List.mem_map_of_mem ht), ← h]
        exact hn 0 (by simp [Stmt.width])
      | sel x alts =>
        simp only [Stmt.Sat] at h ⊢
        rw [ha x (by simp [Stmt.atoms])]
        have : (alts.getD (x.eval σ).toNat (.c 0)).eval (vext σ) = (alts.getD (x.eval σ).toNat (.c 0)).eval σ := by
          rw [List.getD_eq_getElem?_getD]
          cases e : alts[(x.eval σ).toNat]? with
          | none => rfl
          | some a => exact ha a (by simp [Stmt.atoms, List.mem_of_getElem? e])
        rw [this, ← h]
        exact hn 0 (by simp [Stmt.width])
      | app f args k =>
        simp only [Stmt.Sat] at h ⊢
        intro j hj
        rw [List.map_congr_left (g := (·.eval σ)) ha, ← h j hj]
        exact hn j hj
      | assert a => trivial
    · have h := h s (by simp)
      cases s with
      | app f args k =>
        simp only [Stmt.Ok] at h ⊢
        rwa [List.map_congr_left (g := (·.eval σ)) ha] at h
      | assert a => simp only [Stmt.Ok] at h ⊢; rwa [ha a (by simp [Stmt.atoms])] at h
      | _ => trivial

/-- STATUS: If the arithmetic checker accepts a certificate under assumed ranges of nodes, the word function meets its specification at the inputs where these hold. -/
theorem checkIf_sound (F : Calls) (spec : Spec) (A : List (Nat × Rng)) (calls : List (Nat × Spec)) (f : Fn)
    (cert : List Cmd) (h : Final) (hc : ∀ e ∈ calls, e.2.Holds (F.fn e.1) (F.pre e.1))
    (H : checkIf spec A calls f cert h = true) (x : List W) (hx : spec.inp.InRange x)
    (hA : ∀ e ∈ A, dec e.2.lo (f.nodes F.fn x e.1) ≤ e.2.hi) :
    f.Pre F x ∧ spec.out.InRange (f.eval F x) ∧ Congr spec.m (spec.out.vals (f.eval F x)) (spec.prog.eval (spec.inp.vals x)) := by
  simp only [checkIf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at H
  obtain ⟨⟨⟨wf, hb⟩, ho⟩, H⟩ := H
  obtain ⟨v1, v2⟩ := vext_body F (f.nodes F.fn x) _ _ wf hb
  split at H
  · rename_i s hs
    obtain ⟨l, h1, h2⟩ := run_sound _ _ _ _ hs
    obtain ⟨ρ, r1, r2⟩ := defs_exist (vext (f.nodes F.fn x)) l 1 (fun _ => 1) h1
    let w : World ⟨spec, f.nIn, calls⟩ :=
      ⟨F, vext (f.nodes F.fn x), ρ, x, f.body, r1 0 (by omega), virt_vext _, fun i hi => by
        have : i < vbase := lt_of_lt_of_le hi (le_trans (le_endNode _ _) hb)
        simp only [vext, this, ↓reduceIte]; exact f.nodes_in F x i hi, hx, hc⟩
    have I : Inv w s := h2 w r2
      { atoms := fun _ _ h => by cases h
        facts := fun _ _ h => by cases h
        rep := fun _ _ h => by cases h
        mults := fun _ _ h => by cases h
        sat := v1 (f.nodes_sat F x wf)
        ok := id
        last := fun _ h => by cases h
        fe := ⟨spec.inp.vals x, by simp [initSt, Side.vals], le_refl _, rfl, fun _ _ => rfl, fun _ _ h => by cases h⟩
        wide := fun _ _ _ h => by cases h
        guess := fun e he hv => by show dec _ (vext _ _) ≤ _; rw [vext_lt hv]; exact hA e he }
    simp only [finish, Bool.and_eq_true, List.isEmpty_iff] at H
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := H
    have ha : At w.σ (listAt f.outs) (f.eval F x) := by
      have := at_list w.virt f.outs
      rwa [List.map_congr_left (g := (·.eval (f.nodes F.fn x))) fun a h => vext_atom _ (ho a h) (le_refl _)] at this
    refine ⟨v2 (I.ok (by rw [b1]; intro _ h; cases h)), I.sideOk ha b3, ?_⟩
    obtain ⟨env, _, _, e3, _, e5⟩ := I.fe
    rw [b2] at e3
    have := I.elemsOk ha (fun j p hp => (e5 j p hp).2) b4
    rw [show env = _ from e3] at this
    exact this
  · cases H

/-- STATUS: If the arithmetic checker accepts a certificate, the word function meets its specification (ranges, and congruence to the straight-line program), given those of the functions it calls. -/
theorem check_sound (F : Calls) (spec : Spec) (calls : List (Nat × Spec)) (f : Fn) (cert : List Cmd) (h : Final)
    (hc : ∀ e ∈ calls, e.2.Holds (F.fn e.1) (F.pre e.1))
    (H : check spec calls f cert h = true) : spec.Holds (f.eval F) (f.Pre F) :=
  fun x hx => checkIf_sound F spec [] calls f cert h hc H x hx fun _ h => nomatch h

end NistP.Arith
