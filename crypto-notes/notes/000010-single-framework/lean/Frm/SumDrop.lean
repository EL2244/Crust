import Frm.SumHide
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb K L In Sl X U O HX HY A C α : Type}

/-- F_sum that tests only the claims keep x.chk of a conditional sum x. Requests still hold all reports. -/
noncomputable def cbox (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (keep : List (Claim X O) → List (Claim X O)) :
    Proto (GH Pt L X O) (BB Pb O) (BN Pt L X O ⊕ GN Pt L X O) (BD Pt L X O ⊕ GD Pt L X O) (Pt × Nat) (Option (Pb × X)) :=
  { gbox B Q' with
    net := fun s q => match q with
      | .inr (.look x) => .ret (.inr (.val (if AllAsked B.cor s.2 x ∧ (x.gate = true → Holds (keep x.chk) (s.1.c.val B.x0)) then
          some (x.r.fn (s.1.c.val B.x0)) else none)), s)
      | q => (gbox B Q').net s q }
theorem cbox_id (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) : cbox (Pb := Pb) B Q' id = gbox B Q' := by
  refine congrArg (Proto.mk _ (gbox B Q').t0 (gbox B Q').hon) (funext fun s => funext fun q => ?_)
  rcases q with q | (_ | x) <;> rfl

/-- A program of depth n + 1 for the set W on record 1: after the values vs it opens f a vs. -/
def onOne (W : List Pt) (n : Nat) (f : Sl → List O → X → O) (o0 : O) : Prg Pt Pb In Sl X O HX HY where
  once := true
  G _ := [1]
  W _ _ := some W
  next a _ _ vs := .ret (if vs.length ≤ n then some fun v => f a vs (v 1) else none)
  o0 := o0
theorem onOne_yields {W n} {f : Sl → List O → X → O} {o0 a p m vs φ}
    (h : Yields ((onOne (Pt := Pt) (Pb := Pb) (In := In) (HX := HX) (HY := HY) W n f o0).next a p m vs) (some φ)) : φ = fun v => f a vs (v 1) := by
  generalize e : some φ = o at h; cases h; split at e <;> cases e; rfl
theorem onOne_local {W n} {f : Sl → List O → X → O} {o0} : Local (onOne (Pt := Pt) (Pb := Pb) (In := In) (HX := HX) (HY := HY) W n f o0) :=
  fun _ _ _ _ _ h _ _ e => by rw [onOne_yields h]; exact congrArg _ (e 1 (List.mem_cons_self ..))

abbrev AP (Pt Sl X O HX HY A C α : Type) := Prog (RA Pt Unit Sl X O HX A) (RC Pt Unit Sl X O HY C) α
def toAll (x : Act Sl Unit O) : List Pt → AP Pt Sl X O HX HY A C α → AP Pt Sl X O HX HY A C α
  | [], k => k
  | i :: l, k => .ask (.inl (i, x)) fun _ => toAll x l k
def reports (W : List Pt) (a : Sl) : List O → AP Pt Sl X O HX HY A C α → AP Pt Sl X O HX HY A C α
  | [], k => k
  | y :: l, k => toAll (.report a y) W (reports W a l k)
def lookAt (x : GReq Pt (Lab Sl Unit) X O) (k : O → AP Pt Sl X O HX HY A C α) : AP Pt Sl X O HX HY A C α :=
  .ask (.inr (.inl (.inl (.inr (.look x))))) fun b => match b with
    | .inr (.inl (.inl (.inr (.val (some y))))) => k y
    | _ => Prog.fail
def claims (f : List O → X → O) (cl : List (Claim X O)) : List O → List (Claim X O)
  | [] => cl
  | y :: l => claims f (cl ++ [(fun v => f (vals cl) (v 1), y)]) l
theorem vals_claims (f : List O → X → O) : ∀ (l : List O) (cl), vals (claims f cl l) = vals cl ++ l
  | [], _ => (List.append_nil _).symm
  | y :: l, cl => by rw [claims, vals_claims f l, vals_snoc, List.append_assoc]; rfl

section real
variable (S : Src Pt Pb X A C) (uY : List HY) (W : List Pt) (n : Nat) (f : Sl → List O → X → O) (o0 : O) (kind : Nat → Kind) (P : Pol Pt)
  (B : BoxPar Pt X O) (keep : List (Claim X O) → List (Claim X O))
noncomputable abbrev realC := schemeS (onOne (Pb := Pb) (In := Unit) (HX := HX) W n f o0) kind P uY ((cbox B (fun _ => True) keep).on S)
noncomputable def cA : Step (RT Pt Pb Unit Sl X O HX HY S.σ) (RA Pt Unit Sl X O HX A) (RC Pt Unit Sl X O HY C) :=
  (realC S uY W n f o0 kind P B keep).adv
theorem cA_act (ps z i x G) : (cA S uY W n f o0 kind P B keep (ps, z) (.inl (i, x))).E G = if P.cor i then G (.inl (), (ps, z)) else
    ((party (onOne (HX := HX) W n f o0) kind P.ok i (ps i) x).run (rH S uY B fun _ => True) z).E fun r => G (.inl (), (put ps i r.1, r.2)) :=
  reA_act S uY _ kind P B _ ps z i x G
theorem cA_look (ps c log s) (τ : Table HX HY) (x G) : (cA S uY W n f o0 kind P B keep (ps, ((bx c log, s), τ)) (.inr (.inl (.inl (.inr (.look x)))))).E G =
    G (.inr (.inl (.inl (.inr (.val (if AllAsked B.cor log x ∧ (x.gate = true → Holds (keep x.chk) (c.val B.x0)) then
      some (x.r.fn (c.val B.x0)) else none))))), (ps, ((bx c log, s), τ))) :=
  (on_r (runS (onOne W n f o0) kind P) (((cbox B (fun _ => True) keep).on S).par (oracle uY)) ps _ _ G).trans
    ((padv_l ((cbox B (fun _ => True) keep).on S) (oracle uY) (bx c log, s) τ _ _).trans
      ((on_l (cbox B (fun _ => True) keep) S (bx c log) s _ _).trans (E_ret _ _ _ _)))
def rq (a : Sl) (cl : List (Claim X O)) : GReq Pt (Lab Sl Unit) X O :=
  ⟨⟨(a, (), cl.length + 1), W, [1], fun v => f a (vals cl) (v 1)⟩, cl, decide (kind (cl.length + 1) = .gated)⟩
def Ca (p : Pb) (w : X) (c : Cache Pb X) (log : GLog Pt Unit Sl X O) : Prop :=
  c 0 = none ∧ (c 1 = none ∨ c 1 = some (p, w)) ∧ (log ≠ [] → c 1 = some (p, w))
def Fit (cl : List (Claim X O)) : Prop := ∀ z ∈ cl, B.adm [1] z.1
variable {S W n f P B} {s : S.σ} {p : Pb} {w : X} (hS : ∀ i G, (S.hon s (i, 1)).E G = G (some (p, w), s))
  (hc : B.cor = P.cor) (ha : ∀ a vs, B.adm [1] fun v => f a vs (v 1)) (τ : Table HX HY)
theorem Ca.kept {c} {log : GLog Pt Unit Sl X O} (h : Ca p w c log) : c.keep 1 (p, w) 0 = none ∧ c.keep 1 (p, w) 1 = some (p, w) := by
  unfold Cache.keep
  rcases h.2.1 with e | e
  · simp only [e, Option.isSome_none, Bool.false_eq_true, if_false, put_self, and_true]; rw [put_ne _ _ (by decide)]; exact h.1
  · simp only [e, Option.isSome_some, if_true, and_true]; exact h.1
def Moves (x : Act Sl Unit O) (a : Sl) (cl : List (Claim X O)) (i : Pt) (y : PS Pt Pb Unit Sl X O) : Prop :=
  ∀ c log, Ca p w c log → ∃ c' log', Ca p w c' log' ∧ log ⊆ log' ∧ (kind (cl.length + 1) ≠ .silent → (i, rq W f kind a cl) ∈ log') ∧ ∀ G,
    ((party (onOne (HX := HX) W n f o0) kind P.ok i y x).run (rH S uY B fun _ => True) ((bx c log, s), τ)).E G =
      G ({ y with ph := put y.ph a (.at [p] W () cl fun v => f a (vals cl) (v 1)) }, ((bx c' log', s), τ))
include hS hc ha in
theorem run_advance {i a cl c log} (hi : i ∈ W) (ci : P.cor i = false) (hl : cl.length ≤ n) (fit : Fit B cl) (h : Ca p w c log) :
    ∃ c' log', Ca p w c' log' ∧ log ⊆ log' ∧ (kind (cl.length + 1) ≠ .silent → (i, rq W f kind a cl) ∈ log') ∧ ∀ G,
      ((advance (onOne (HX := HX) W n f o0) kind i a [p] W () cl).run (rH S uY B fun _ => True) ((bx c log, s), τ)).E G =
        G (.at [p] W () cl fun v => f a (vals cl) (v 1), ((bx c' log', s), τ)) := by
  have nx : ((onOne (HX := HX) (HY := HY) W n f o0).next a [p] () (vals cl)).prog = .ret (some fun v => f a (vals cl) (v 1)) := by
    simp only [onOne, vals_len, hl, if_true, HP.prog]
  by_cases k : kind (cl.length + 1) = .silent
  · refine ⟨c, log, h, fun _ z => z, fun z => absurd k z, fun G => ?_⟩
    simp only [advance, nx, inR, Prog.bind, k, if_true, E_ret]
  · refine ⟨c.keep 1 (p, w), (i, rq W f kind a cl) :: log, ⟨h.kept.1, .inr h.kept.2, fun _ => h.kept.2⟩, List.subset_cons_self _ _,
      fun _ => List.mem_cons_self .., fun G => ?_⟩
    simp only [advance, nx, inR, Prog.bind, k, if_false, E_ask, rH_box, gH_ask, E_ret]
    rw [if_pos ⟨hc ▸ ci, hi, trivial, ha _ _, fit⟩]
    show ((readAll i [1] c).run S.hon s).E _ = _
    simp only [readAll, E_run_bind, E_rdS, hS, after, h.kept.2, Option.map_some, Option.isSome_some, if_true, E_ret]; rfl
include hS hc ha in
theorem moves_begin {i a y} (ok : P.ok W) (hi : i ∈ W) (ci : P.cor i = false) (h1 : y.ph a = .idle) (h2 : (i, (), none) ∈ y.appr) :
    Moves (S := S) (W := W) (n := n) (f := f) (P := P) (B := B) (s := s) (p := p) (w := w) uY o0 kind τ (.begin a ()) a [] i y := fun c log h => by
  obtain ⟨c', log', r1, r2, r3, e⟩ := run_advance uY o0 kind hS hc ha τ (n := n) (a := a) (cl := []) (c := c.keep 1 (p, w)) (log := log) hi ci
    (Nat.zero_le _) (fun _ z => nomatch z) ⟨h.kept.1, .inr h.kept.2, fun _ => h.kept.2⟩
  refine ⟨c', log', r1, r2, r3, fun G => ?_⟩
  simp only [party, h1, show ∀ a, (onOne (Pb := Pb) (In := Unit) (HX := HX) (HY := HY) W n f o0).G a = [1] from fun _ => rfl, infos, E_run_bind, E_ask,
    rH_box, gH_info, hS, after, h.kept.2, Option.map_some, E_run_map, E_ret, Option.bind_some,
    show ∀ a q, (onOne (Pb := Pb) (In := Unit) (HX := HX) (HY := HY) W n f o0).W a q = some W from fun _ _ => rfl]
  rw [if_pos ⟨ok, hi, .inl h2⟩, E_run_map, e]
include hS hc ha in
theorem moves_report {i a y cl v} (hi : i ∈ W) (ci : P.cor i = false) (h1 : y.ph a = .at [p] W () cl fun v => f a (vals cl) (v 1))
    (hl : cl.length + 1 ≤ n) (fit : Fit B cl) : Moves (S := S) (W := W) (n := n) (f := f) (P := P) (B := B) (s := s) (p := p) (w := w) uY o0 kind τ
      (.report a v) a (cl ++ [(fun v => f a (vals cl) (v 1), v)]) i y := fun c log h => by
  obtain ⟨c', log', r1, r2, r3, e⟩ := run_advance uY o0 kind hS hc ha τ (n := n) (a := a) (cl := cl ++ [(fun v => f a (vals cl) (v 1), v)]) hi ci
    (by simpa using hl) (fun z m => (List.mem_append.1 m).elim (fit z) fun m => by cases List.mem_singleton.1 m; exact ha _ _) h
  exact ⟨c', log', r1, r2, r3, fun G => by simp only [party, h1]; rw [E_run_map, e]⟩
theorem run_each {x a cl} : ∀ (l : List Pt), l.Nodup → ∀ (ps : Pt → PS Pt Pb Unit Sl X O) c log, Ca p w c log →
    (∀ i ∈ l, P.cor i = false → Moves (S := S) (W := W) (n := n) (f := f) (P := P) (B := B) (s := s) (p := p) (w := w) uY o0 kind τ x a cl i (ps i)) →
    ∃ ps' c' log', Ca p w c' log' ∧ log ⊆ log' ∧
      (∀ i ∈ l, P.cor i = false → kind (cl.length + 1) ≠ .silent → (i, rq W f kind a cl) ∈ log') ∧
      (∀ i, ps' i = if i ∈ l ∧ P.cor i = false then
        { ps i with ph := put (ps i).ph a (.at [p] W () cl fun v => f a (vals cl) (v 1)) } else ps i) ∧
      ∀ (k : AP Pt Sl X O HX HY A C α) G, ((toAll x l k).run (cA S uY W n f o0 kind P B keep) (ps, ((bx c log, s), τ))).E G =
        (k.run (cA S uY W n f o0 kind P B keep) (ps', ((bx c' log', s), τ))).E G
  | [], _, ps, c, log, h, _ => ⟨ps, c, log, h, fun _ z => z, nofun, fun _ => by simp, fun _ _ => rfl⟩
  | i :: l, nd, ps, c, log, h, m => by
    have nd' := List.nodup_cons.1 nd
    by_cases ci : P.cor i = true
    · obtain ⟨ps', c', log', r1, r2, r3, r4, e⟩ := run_each l nd'.2 ps c log h fun j z => m j (List.mem_cons_of_mem _ z)
      refine ⟨ps', c', log', r1, r2, fun j z cj => r3 j ((List.mem_cons.1 z).resolve_left fun y => by rw [y, ci] at cj; cases cj) cj,
        fun j => ?_, fun k G => by rw [toAll, E_ask, cA_act, if_pos ci, e]⟩
      rw [r4]; by_cases y : j = i <;> simp [y, ci]
    · have ci' : P.cor i = false := by simpa using ci
      obtain ⟨c1, log1, a1, a2, a3, e1⟩ := m i List.mem_cons_self ci' c log h
      obtain ⟨ps', c', log', r1, r2, r3, r4, e⟩ := run_each l nd'.2
        (put ps i { ps i with ph := put (ps i).ph a (.at [p] W () cl fun v => f a (vals cl) (v 1)) }) c1 log1 a1 fun j z cj => by
          rw [put_ne _ _ fun (y : j = i) => nd'.1 (y ▸ z)]; exact m j (List.mem_cons_of_mem _ z) cj
      refine ⟨ps', c', log', r1, fun _ z => r2 (a2 z), fun j z cj k => (List.mem_cons.1 z).elim (fun y => y ▸ r2 (a3 k)) fun z => r3 j z cj k,
        fun j => ?_, fun k G => by rw [toAll, E_ask, cA_act, if_neg ci, e1, e]⟩
      rw [r4]
      by_cases y : j = i
      · subst y; simp [nd'.1, ci', put_self]
      · simp [y, put_ne _ _ y]
/-- All honest members wait at the claims cl, and have asked for the present step. -/
def At (a : Sl) (cl : List (Claim X O)) (ps : Pt → PS Pt Pb Unit Sl X O) (log : GLog Pt Unit Sl X O) : Prop :=
  Fit B cl ∧ ∀ i ∈ W, P.cor i = false → ((ps i).ph a = .at [p] W () cl fun v => f a (vals cl) (v 1)) ∧
    (kind (cl.length + 1) ≠ .silent → (i, rq W f kind a cl) ∈ log)
def SlotFrame (a : Sl) (ps ps' : Pt → PS Pt Pb Unit Sl X O) : Prop := ∀ i, (ps' i).appr = (ps i).appr ∧ ∀ b, b ≠ a → (ps' i).ph b = (ps i).ph b
theorem frame_of {a} {ps ps' : Pt → PS Pt Pb Unit Sl X O} {y}
    (h : ∀ i, ps' i = if i ∈ W ∧ P.cor i = false then { ps i with ph := put (ps i).ph a y } else ps i) : SlotFrame a ps ps' := fun i => by
  rw [h]; split
  · exact ⟨rfl, fun b e => put_ne _ _ e⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
include hS hc ha in
theorem run_begin (nd : W.Nodup) (ok : P.ok W) (a) {ps c log} (h : Ca p w c log)
    (hp : ∀ i ∈ W, (ps i).ph a = .idle ∧ (i, (), none) ∈ (ps i).appr) :
    ∃ ps' c' log', Ca p w c' log' ∧ At (W := W) (f := f) (P := P) (B := B) (p := p) kind a [] ps' log' ∧ SlotFrame a ps ps' ∧
      ∀ (k : AP Pt Sl X O HX HY A C α) G, ((toAll (.begin a ()) W k).run (cA S uY W n f o0 kind P B keep) (ps, ((bx c log, s), τ))).E G =
        (k.run (cA S uY W n f o0 kind P B keep) (ps', ((bx c' log', s), τ))).E G := by
  obtain ⟨ps', c', log', r1, _, r3, r4, e⟩ := run_each (α := α) uY o0 kind keep τ W nd ps c log h fun i z ci =>
    moves_begin uY o0 kind hS hc ha τ (n := n) ok z ci (hp i z).1 (hp i z).2
  exact ⟨ps', c', log', r1, ⟨nofun, fun i z ci => ⟨by rw [r4, if_pos ⟨z, ci⟩]; exact put_self _ _ _, r3 i z ci⟩⟩, frame_of r4, e⟩
include hS hc ha in
theorem run_reports (nd : W.Nodup) (a) : ∀ (l : List O) {cl ps c log}, cl.length + l.length ≤ n → Ca p w c log →
    At (W := W) (f := f) (P := P) (B := B) (p := p) kind a cl ps log →
    ∃ ps' c' log', Ca p w c' log' ∧ At (W := W) (f := f) (P := P) (B := B) (p := p) kind a (claims (f a) cl l) ps' log' ∧ SlotFrame a ps ps' ∧
      ∀ (k : AP Pt Sl X O HX HY A C α) G, ((reports W a l k).run (cA S uY W n f o0 kind P B keep) (ps, ((bx c log, s), τ))).E G =
        (k.run (cA S uY W n f o0 kind P B keep) (ps', ((bx c' log', s), τ))).E G
  | [], _, ps, c, log, _, h, t => ⟨ps, c, log, h, t, fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | y :: l, cl, ps, c, log, hl, h, t => by
    simp only [List.length_cons] at hl
    obtain ⟨ps1, c1, log1, r1, _, r3, r4, e⟩ := run_each (α := α) uY o0 kind keep τ W nd ps c log h fun i z ci =>
      moves_report uY o0 kind hS hc ha τ (n := n) (v := y) z ci (t.2 i z ci).1 (by omega) t.1
    obtain ⟨ps', c', log', a1, a2, a3, e'⟩ := run_reports nd a l (cl := cl ++ [(fun v => f a (vals cl) (v 1), y)]) (ps := ps1)
      (by simp only [List.length_append, List.length_singleton]; omega) r1
      ⟨fun z m => (List.mem_append.1 m).elim (t.1 z) fun m => by cases List.mem_singleton.1 m; exact ha _ _,
        fun i z ci => ⟨by rw [r4, if_pos ⟨z, ci⟩]; exact put_self _ _ _, r3 i z ci⟩⟩
    exact ⟨ps', c', log', a1, a2, fun i => ⟨(a3 i).1.trans (frame_of r4 i).1, fun b z => ((a3 i).2 b z).trans ((frame_of r4 i).2 b z)⟩,
      fun k G => by rw [reports, e, e']⟩
include hc in
theorem run_look {i a cl ps c log} (hi : i ∈ W) (ci : P.cor i = false) (h : Ca p w c log)
    (t : At (W := W) (f := f) (P := P) (B := B) (p := p) kind a cl ps log) (k1 : kind (cl.length + 1) ≠ .silent)
    (k2 : kind (cl.length + 1) = .gated → ∀ v : Nat → X, v 1 = w → Holds (keep cl) v) (k : O → AP Pt Sl X O HX HY A C α) (G) :
    ((lookAt (rq W f kind a cl) k).run (cA S uY W n f o0 kind P B keep) (ps, ((bx c log, s), τ))).E G =
      ((k (f a (vals cl) w)).run (cA S uY W n f o0 kind P B keep) (ps, ((bx c log, s), τ))).E G := by
  have m := (t.2 i hi ci).2 k1
  have v : c.val B.x0 1 = w := by simp only [Cache.val, h.2.2 (List.ne_nil_of_mem m), Option.map_some, Option.getD_some]
  rw [lookAt, E_ask, cA_look, if_pos ⟨⟨⟨i, m⟩, fun j z cj => (t.2 j z (hc ▸ cj)).2 k1⟩, fun g => k2 (of_decide_eq_true g) _ v⟩]
  simp only [rq, v]
end real

section top
variable {S : Src Pt (Option K) X Empty Empty} {D : Dist U} {ks : List K} {val : U → K → Nat → X} (V : Vault S D ks val)
  (uY : List HY) (W : List Pt) (n : Nat) (f : Sl → List O → X → O) (o0 : O) (kind : Nat → Kind) (P : Pol Pt)
  (B : BoxPar Pt X O) (keep : List (Claim X O) → List (Claim X O))
noncomputable def cS : Step (RT Pt (Option K) Unit Sl X O HX HY S.σ) (SH Pt Unit HX ⊕ RA Pt Unit Sl X O HX Empty)
    (SB (Option K) HY ⊕ RC Pt Unit Sl X O HY Empty) := (realC S uY W n f o0 kind P B keep).sys.step
theorem cS_hon (z q G) : (cS (S := S) (HX := HX) uY W n f o0 kind P B keep z (.inl q)).E G =
    (reH S uY (onOne W n f o0) kind P B (fun _ => True) z q).E fun r => G (.inl r.1, r.2) := E_map _ _ _
theorem real_appr (z) : ∀ (l : List (Appr Pt Unit)) (ps : Pt → PS Pt (Option K) Unit Sl X O), ∃ ps' : Pt → PS Pt (Option K) Unit Sl X O,
    (∀ i, (ps' i).ph = (ps i).ph) ∧ (∀ x ∈ l, x ∈ (ps' x.1).appr) ∧ ∀ (k : Prog _ _ α) G,
    ((approveAll l k).run (cS (S := S) (HX := HX) uY W n f o0 kind P B keep) (ps, z)).E G = (k.run (cS uY W n f o0 kind P B keep) (ps', z)).E G
  | [], ps => ⟨ps, fun _ => rfl, nofun, fun _ _ => rfl⟩
  | x :: l, ps => by
    obtain ⟨ps', a, b, e⟩ := real_appr z l ps
    refine ⟨put ps' x.1 { ps' x.1 with appr := x :: (ps' x.1).appr }, fun i => ?_, fun y m => ?_, fun k G => by
      rw [approveAll, e, E_ask, cS_hon, reH_appr]⟩
    · unfold put; split
      · next c => rw [c]; exact a _
      · exact a _
    · unfold put; split
      · next c => exact (List.mem_cons.1 m).elim (fun z => z ▸ List.mem_cons_self) fun z => List.mem_cons_of_mem _ (c ▸ b y z)
      · next c => exact b y ((List.mem_cons.1 m).resolve_left fun z => c (z ▸ rfl))
include V in
theorem real_guess (hD : D.mass = 1) (hk : ks ≠ []) (i : Pt) (T : AP Pt Sl X O HX HY Empty Empty K)
    (h : ∀ u x ps, (∀ j ∈ W, ∀ a, (ps j).ph a = .idle ∧ (j, (), none) ∈ (ps j).appr) → ∃ ps' c' log', c' 0 = none ∧ ∀ G,
      (T.run (cA S uY W n f o0 kind P B keep) (ps, ((bx (fun _ => none) [], V.st u x false), []))).E G =
        G (x, (ps', ((bx c' log', V.st u x false), [])))) :
    ((guess (W.map (·, (), none)) i T).out (realC S uY W n f o0 kind P B keep).sys).E ind = 1 := by
  refine (Comp.E_out _ _ _).trans ((E_reI S uY (onOne W n f o0) kind P B (fun _ => True) _).trans ?_)
  refine (E_bind _ _ _).trans ((E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _)).trans ((V.init _).trans ?_))
  have : ∀ u x, (((guess (W.map (·, (), none)) i T).run (cS uY W n f o0 kind P B keep)
      (fun _ => {}, ((bx (fun _ => none) [], V.st u x false), []))).E fun r => ind r.1) = 1 := fun u x => by
    obtain ⟨ps, a, b, e⟩ := real_appr (α := Bool) (HX := HX) uY W n f o0 kind P B keep ((bx (fun _ => none) [], V.st u x false), [])
      (W.map (·, (), none)) fun _ => {}
    obtain ⟨ps', c', log', z, e'⟩ := h u x ps fun j m a' => ⟨by rw [a], b (j, (), none) (List.mem_map_of_mem m)⟩
    rw [guess, e, E_run_bind]
    refine (run_inR (realC S uY W n f o0 kind P B keep) T _ _).trans ((e' _).trans ?_)
    show (((hit i x).run (cS uY W n f o0 kind P B keep) (ps', ((bx c' log', V.st u x false), []))).E fun r => ind r.1) = 1
    rw [hit, E_ask, cS_hon, reH_key, V.zero]
    simp [E_ret, after, Cache.keep, z, put_self]
  refine (E_congr _ fun u => (E_congr _ fun x => this u x).trans (mass_unif hk)).trans hD
end top

end Frm.Sum
