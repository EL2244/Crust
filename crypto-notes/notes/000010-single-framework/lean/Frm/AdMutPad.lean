import Frm.AdMut
import Frm.AdPadMain
namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Ad.Pad
open Frm.Ad.Sum (Par Done net)
set_option linter.unusedSectionVars false
variable {Pt L N X O : Type} [IntModule N] [IntModule X] [IntModule O] (P : Par Pt L N X O) (μ : Dist X)

/-- One hidden value. An honest member asks on a label (some), and the distinguisher may read the value (none). -/
@[reducible] noncomputable def held : Host Pt L X (Option (Pt × L)) (Option X) Empty Empty where
  σ := X × List (Pt × L)
  init := μ.map (·, [])
  hon c s q := .pure (match q with
    | some a => (none, (s.1, if a.1 ∉ c ∧ a.1 ∈ P.W a.2 then a :: s.2 else s.2))
    | none => (some s.1, s))
  adv _ _ e := e.elim
  val s := s.1
  log s := s.2
  keepH c s q r h := by
    cases supp_pure h; cases q
    · exact ⟨rfl, fun _ a => a⟩
    · refine ⟨rfl, fun _ a => ?_⟩; dsimp only; split
      · exact List.mem_cons_of_mem _ a
      · exact a
  keepA _ _ e := e.elim
abbrev PQ (Pt L : Type) := (Option (Pt × L) ⊕ Pt) ⊕ ((Pad.EA Pt L ⊕ Empty) ⊕ Unit)
abbrev PA (Pt L X O : Type) := (Option X ⊕ Unit) ⊕ ((Pad.EC Pt L X O ⊕ Empty) ⊕ List Pt)
abbrev SP' (Pt L X O : Type) := Simu ((Pad.EA Pt L ⊕ Empty) ⊕ Unit) ((Pad.EC Pt L X O ⊕ Empty) ⊕ List Pt) ((Sum.IA L ⊕ Empty) ⊕ Unit) ((Sum.IC Pt L O ⊕ Empty) ⊕ List Pt)
variable (fit : List Pt → Prop) (D : Dist N) (ps : List (Pads Pt O)) (σ : SP' Pt L X O)
noncomputable def reS : Step (List Pt × ((N × Table L (Pads Pt O)) × (X × List (Pt × L)))) (PQ Pt L) (PA Pt L X O) :=
  (engine P fit D ps (held P μ)).sys.step
theorem reS_own (c ω τ x K e G) : (reS P μ fit D ps (c, ((ω, τ), (x, K))) (.inr (.inl (.inl e)))).E G = (draw ps τ (label c K e)).E fun p =>
    G (.inr (.inl (.inl (answer P c K (fun i => P.sh ω i + P.base i x) p.1 (fun _ _ => 0) e))), (c, ((ω, p.2), (x, K)))) := by
  show ((((draw ps τ (label c K e)).map fun p => ((.inl (answer P c K (fun i => P.sh ω i + P.base i x) p.1 (fun _ _ => 0) e) : _ ⊕ Empty),
    ((ω, p.2), (x, K)))).map fun r => ((.inl r.1 : _ ⊕ List Pt), (c, r.2))).map fun r => ((.inr r.1 : PA Pt L X O), r.2)).E G = _
  simp only [E_map]
noncomputable def suA : Step (List Pt × (X × List (Pt × L))) ((Sum.IA L ⊕ Empty) ⊕ Unit) ((Sum.IC Pt L O ⊕ Empty) ⊕ List Pt) :=
  (sums P fit (held P μ)).adv
noncomputable def suH : Step (List Pt × (X × List (Pt × L))) (Option (Pt × L) ⊕ Pt) (Option X ⊕ Unit) := (sums P fit (held P μ)).hon
noncomputable def idP : Step (σ.τ × (List Pt × (X × List (Pt × L)))) (PQ Pt L) (PA Pt L X O) := fun s q => match q with
  | .inl h => ((suH P μ fit s.2 h).map fun r => (r.1, (s.1, r.2))).map fun r => (.inl r.1, r.2)
  | .inr a => (wrap σ.step (suA P μ fit) s a).map fun r => (.inr r.1, r.2)
/-- The sums while no value is revealed. -/
def bP : Step (List Pt × List (Pt × L)) ((Sum.IA L ⊕ Empty) ⊕ Unit) ((Sum.IC Pt L O ⊕ Empty) ⊕ List Pt) := fun s q => match q with
  | .inl (.inl .log) => .pure (.inl (.inl (.log s.2)), s)
  | .inl (.inl (.look _)) => .pure (.inl (.inl (.val none)), s)
  | .inl (.inr e) => e.elim
  | .inr _ => .pure (.inr s.1, s)
noncomputable def blindP : Step (σ.τ × (List Pt × List (Pt × L))) (PQ Pt L) (PA Pt L X O) := fun s q => match q with
  | .inl (.inl none) => .zero
  | .inl (.inl (some a)) => .pure (.inl (.inl none), (s.1, (s.2.1, if a.1 ∉ s.2.1 ∧ a.1 ∈ P.W a.2 then a :: s.2.2 else s.2.2)))
  | .inl (.inr i) => if fit (i :: s.2.1) then .pure (.inl (.inr ()), (s.1, (i :: s.2.1, s.2.2))) else .zero
  | .inr q => (wrap σ.step bP s q).map fun r => (.inr r.1, r.2)
theorem bP_keeps (s : List Pt × List (Pt × L)) (q) {r} (h : (bP (O := O) s q).Supp r) : r.2 = s := by
  rcases q with ((_ | _) | e) | _
  · cases supp_pure h; rfl
  · cases supp_pure h; rfl
  · exact e.elim
  · cases supp_pure h; rfl
variable {P μ fit D ps σ} {δ ε : Rat}
theorem no_simP (mD : D.mass = 1) (mμ : μ.mass = 1) {l : L} (hε : Spread μ (P.φ l) ε)
    (h : Realizes δ (engine P fit D ps (held P μ)) σ (sums P fit (held P μ))) (T : Prog (PQ Pt L) (PA Pt L X O) O)
    (ok : PQ Pt L → Prop) (hT : Only ok T) (I : List Pt × List (Pt × L) → Prop) (I0 : I ([], [])) (hid : ∀ s, I s → ∀ l, ¬ Done P s.1 s.2 l)
    (h0 : ¬ ok (.inl (.inl none))) (h1 : ∀ s a, I s → ok (.inl (.inl (some a))) → I (s.1, a :: s.2))
    (h2 : ∀ s i, I s → ok (.inl (.inr i)) → I (i :: s.1, s.2))
    (re : ∀ x ω (g : O → Rat), (T.run (reS P μ fit D ps) ([], ((ω, []), (x, [])))).E (fun r => g r.1) = g (P.φ l x)) : 1 - ε ≤ δ := by
  let k := fun a : PA Pt L X O => T.map fun y => match a with | .inl (.inl (some x)) => decide (y = P.φ l x) | _ => false
  have a := h _ (.ask (.inl (.inl none)) k) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
  rw [E_out, E_out] at a
  have e1 : (((μ.map (·, ([] : List (Pt × L)))).bind fun s => D.map fun ω => ((ω, ([] : Table L (Pads Pt O))), s)).map
      fun s => (([] : List Pt), s)).E (fun s => ((Prog.ask (.inl (.inl none)) k).run (reS P μ fit D ps) s).E fun r => ind r.1) = 1 := by
    simp only [E_map, E_bind]
    refine (E_congr _ fun x => (E_congr _ fun ω => ?_).trans mD).trans mμ
    rw [E_ask]
    refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ?_)))
    exact (E_run_map _ _ _ _ _).trans ((re x ω fun y => ind (decide (y = P.φ l x))).trans (by simp))
  have e2 : (((μ.map (·, ([] : List (Pt × L)))).map fun s => (([] : List Pt), s)).map fun s => (σ.t0, s)).E
      (fun s => ((Prog.ask (.inl (.inl none)) k).run (idP P μ fit σ) s).E fun r => ind r.1) ≤ ε := by
    simp only [E_map]
    refine Rat.le_trans (le_of_eq' (E_congr μ fun x => ?_)) (hε.guess (T.run (blindP P fit σ) (σ.t0, ([], []))) fun r => r.1)
    rw [E_ask]
    simp only [idP, E_map]
    show ((Dist.pure (some x, (x, []))).map fun r => ((.inl r.1 : Option X ⊕ Unit), (([] : List Pt), r.2))).E _ = _
    rw [E_map, E_pure]
    refine (E_run_map _ _ _ _ _).trans ?_
    refine run_emb (st := idP P μ fit σ) (st' := blindP P fit σ) (fun s => (s.1, (s.2.1, (x, s.2.2)))) ok (fun s => I s.2)
      (fun s q i o => ?_) hT (σ.t0, ([], [])) I0 _
    rcases q with ((_ | a) | j) | q
    · exact absurd o h0
    · refine ⟨fun G => ?_, fun r hr => ?_⟩
      · simp only [idP, blindP, E_map, E_pure]; exact (E_map _ _ _).trans (E_pure _ _)
      · cases supp_pure hr; dsimp only; split
        · exact h1 _ _ i o
        · exact i
    · refine ⟨fun G => ?_, fun r hr => ?_⟩
      · simp only [idP, blindP, E_map]
        show (if fit (j :: s.2.1) then Dist.pure ((.inr () : Option X ⊕ Unit), (j :: s.2.1, (x, s.2.2))) else Dist.zero).E _ = _
        split
        · rw [E_pure, E_pure]
        · rw [E_zero_dist, E_zero_dist]
      · simp only [blindP] at hr; split at hr
        · cases supp_pure hr; exact h2 _ _ i o
        · obtain ⟨_, m, _⟩ := hr; cases m
    · obtain ⟨t, s⟩ := s
      refine ⟨fun G => ?_, fun r hr => ?_⟩
      · simp only [idP, blindP, E_map, E_wrap]
        refine run_emb (st := suA P μ fit) (st' := bP) (fun s => (s.1, (x, s.2))) (fun _ => True) I (fun s q i _ => ⟨fun G => ?_,
          fun r hr => bP_keeps s q hr ▸ i⟩) (Only.all _) s i _
        rcases q with ((_ | l') | e) | _
        · exact (E_map _ _ _).trans ((E_pure _ _).trans (by simp only [bP, E_pure]))
        · refine (E_map _ _ _).trans ((E_pure _ _).trans ?_)
          simp only [bP, E_pure]; rw [if_neg (hid s i l')]
        · exact e.elim
        · exact (E_pure _ _).trans (by simp only [bP, E_pure])
      · obtain ⟨a, ha, rfl⟩ := supp_map hr
        obtain ⟨b, hb, rfl⟩ := supp_map ha
        exact run_keeps (fun _ => True) I (fun s q i _ r hr => bP_keeps s q hr ▸ i) (Only.all _) s i b hb
  have e3 : (σ.on (sums P fit (held P μ))).sys.step = idP P μ fit σ := funext fun s => funext fun q => by cases q <;> rfl
  rw [e3] at a
  have : (1 : Rat) ≤ ε + δ := Rat.le_trans (e1 ▸ a) (Rat.add_le_add_right.2 e2)
  grind
def shP : Option (PA Pt L X O) → X | some (.inr (.inl (.inl (.share (some s))))) => s | _ => 0
def msgP : Option (PA Pt L X O) → O | some (.inr (.inl (.inl (.msg (some y))))) => y | _ => 0
/-- **A qualified corrupt set defeats every simulator**: if the shares of c give φ of the value through rec and c may be corrupted. -/
theorem unqualified_needed (mD : D.mass = 1) (mμ : μ.mass = 1) {l : L} (hε : Spread μ (P.φ l) ε) {c : List Pt}
    (hf : ∀ p, p ⊆ c → p.length ≤ c.length → fit p) (rec : (Pt → X) → O)
    (hr : ∀ ω x e, (∀ j ∈ c, e j = P.sh ω j + P.base j x) → rec e = P.φ l x)
    (h : Realizes δ (engine P fit D ps (held P μ)) σ (sums P fit (held P μ))) : 1 - ε ≤ δ := by
  refine no_simP mD mμ hε h ((each (fun i => .inl (.inr i)) c).bind fun _ =>
    (each (fun i => .inr (.inl (.inl (.share i)))) c).map fun a => rec fun j => shP (Lss.lookup a j)) (fun q => ∀ a, q ≠ .inl (.inl a))
    ((each_only (fun _ _ e => nomatch e) c).bind fun _ => (each_only (fun _ _ e => nomatch e) c).bind fun _ => trivial)
    (fun s => s.2 = []) rfl (fun s i l ⟨a, j, b, n⟩ => by have := a j b n; rw [i] at this; cases this) (fun k => k _ rfl)
    (fun _ a _ k => absurd rfl (k _)) (fun _ _ i _ => i) fun x ω g => ?_
  rw [E_run_bind, E_each (st := reS P μ fit D ps) (fun _ => .inl (.inr ())) (fun p => (p, ((ω, []), (x, []))))
    (fun l p => l ⊆ c ∧ p ⊆ c ∧ l.length + p.length ≤ c.length) (fun i l p k => ?_) c [] ⟨fun _ a => a, fun _ a => (nomatch a), by simp⟩,
    E_run_map, E_each (st := reS P μ fit D ps) (fun i => .inr (.inl (.inl (.share (some (P.sh ω i + P.base i x))))))
    (fun _ => (c.reverse ++ [], ((ω, []), (x, [])))) (fun l _ => l ⊆ c) (fun i l p k => ⟨fun _ a => k (List.mem_cons_of_mem _ a), fun G => ?_⟩)
    c [] fun _ a => a]
  · exact congrArg g (hr ω x _ fun j hj => by rw [at_map _ hj]; rfl)
  · refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ?_)))
    have : i ∈ c.reverse ++ [] := by simpa using k List.mem_cons_self
    simp only [answer, this, if_true]; rfl
  · have m : i :: p ⊆ c := fun _ a => (List.mem_cons.1 a).elim (fun e => e ▸ k.1 List.mem_cons_self) fun a => k.2.1 a
    have n := k.2.2
    simp only [List.length_cons] at n
    refine ⟨⟨fun _ a => k.1 (List.mem_cons_of_mem _ a), m, by simp only [List.length_cons]; omega⟩, fun G => (E_map _ _ _).trans ?_⟩
    show (if fit (i :: p) then Dist.pure ((.inr () : Option X ⊕ Unit), (i :: p, ((ω, ([] : Table L (Pads Pt O))), (x, ([] : List (Pt × L))))))
      else Dist.zero).E _ = _
    rw [if_pos (hf _ m (by simp only [List.length_cons]; omega))]; exact E_pure _ _
/-- **Without pads no simulator exists**: if the weighted shares of a part V of the set give φ of the value through rec, it is known before
the member i has asked. No party is corrupted. -/
theorem pads_needed (mD : D.mass = 1) (mμ : μ.mass = 1) {l : L} (hε : Spread μ (P.φ l) ε) {V : List Pt} (hV : V ⊆ P.W l) {i : Pt}
    (hi : i ∈ P.W l) (ni : i ∉ V) (rec : (Pt → O) → O)
    (hr : ∀ ω x e, (∀ j ∈ V, e j = P.ψ l j (P.sh ω j + P.base j x)) → rec e = P.φ l x)
    (h : Realizes δ (engine P fit D [fun _ _ => 0] (held P μ)) σ (sums P fit (held P μ))) : 1 - ε ≤ δ := by
  refine no_simP mD mμ hε h ((each (fun j : {j // j ∈ V} => .inl (.inl (some (j.1, l)))) V.attach).bind fun _ =>
    (each (fun j => .inr (.inl (.inl (.msg j l)))) V).map fun a => rec fun j => msgP (Lss.lookup a j))
    (fun q => (∃ j ∈ V, q = .inl (.inl (some (j, l)))) ∨ ∃ a, q = .inr a)
    ((each_only (fun j => .inl ⟨j.1, j.2, rfl⟩) _).bind fun _ => (each_only (fun _ => .inr ⟨_, rfl⟩) V).bind fun _ => trivial)
    (fun s => s.1 = [] ∧ ∀ a ∈ s.2, a.1 ∈ V ∧ a.2 = l) ⟨rfl, fun _ a => nomatch a⟩ (fun s k l' ⟨a, j, b, n⟩ => ?_)
    (fun k => by rcases k with ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e) (fun s a k o => ⟨k.1, fun b m => ?_⟩)
    (fun _ _ _ k => by rcases k with ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e) fun x ω g => ?_
  · obtain rfl : l' = l := (k.2 _ (a j b n)).2
    exact ni (k.2 _ (a i hi (by rw [k.1]; exact List.not_mem_nil))).1
  · rcases List.mem_cons.1 m with rfl | m
    · rcases o with ⟨j, hj, e⟩ | ⟨_, e⟩ <;> cases e; exact ⟨hj, rfl⟩
    · exact k.2 b m
  let K := (V.attach.reverse ++ []).map fun j : {j // j ∈ V} => (j.1, l)
  let tb : List Pt → Table L (Pads Pt O) := fun p => if p = [] then [] else [(l, fun _ _ => 0)]
  rw [E_run_bind]
  refine (E_each (st := reS P μ fit D _) (fun _ => .inl (.inl none))
    (fun p : List {j // j ∈ V} => ([], ((ω, []), (x, p.map fun j => (j.1, l))))) (fun _ _ => True) (fun j _ p _ => ⟨trivial, fun G => ?_⟩)
    V.attach [] trivial _).trans ((E_run_map _ _ _ _ _).trans ?_)
  rotate_left
  · refine (E_each (st := reS P μ fit D _) (fun j => .inr (.inl (.inl (.msg (some (P.ψ l j (P.sh ω j + P.base j x)))))))
      (fun p => ([], ((ω, tb p), (x, K)))) (fun l _ => l ⊆ V) (fun j t p k => ⟨fun _ a => k (List.mem_cons_of_mem _ a), fun G => ?_⟩)
      V [] (fun _ a => a) _).trans (congrArg g (hr ω x _ fun j hj => by rw [at_map _ hj]; rfl))
    have m : (j, l) ∈ K := List.mem_map.2 ⟨⟨j, k List.mem_cons_self⟩, by simp, rfl⟩
    rw [reS_own]
    have z : P.ψ l j (P.sh ω j + P.base j x) + net (P.W l) (fun _ _ => (0 : O)) j + 0 = P.ψ l j (P.sh ω j + P.base j x) := by
      rw [Sum.net_zero]; grind
    simp only [label, m, if_true, draw, answer]
    by_cases e : p = []
    · rw [E_lazy_none (by simp [tb, e, Skel.look]), E_unif]; simp [tb, e, z]; grind
    · rw [E_lazy_some (y := fun _ _ => 0) (by simp [tb, e, Skel.look])]; simp [tb, e, z]
  · refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ?_)))
    simp only [List.not_mem_nil, not_false_eq_true, hV j.2, and_self, if_true, List.map_cons]; rfl

end Frm.Ad.Mut
