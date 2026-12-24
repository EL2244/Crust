import HashSignerSecurity.FiniteTypes
/-! The forgery game of the signature scheme on words, with random functions, and its bound. -/
open Classical Finset BigOperators
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds
open WordSigSet (L Sig lo draw)
variable (c : Cf) (S : WordSigSet.Set) [F : Fact (Fit S)] (U : Type)
/-- seeds; B on a seed (q, kR, P), on q (the secrets by address), on kR (randomisers by block and message); H on (P, words) -/
abbrev W0 := (U → Dg) × (Dg → Dg × Dg × Dg) × (Dg → ScF S → L K) × (Dg → Fin (2 ^ 16) × Dg → L K) × (Dg × Pt → Out)
inductive Q0 | pub (u : U) | sign (u : U) (m : Dg) | corrupt (u : U) | ev (x : Dg × Pt) | b11 (s : Dg) | b9 (k : Dg) | b12 (k : Dg)
inductive A0 | pub (p ak : Dg) | sig (g : Option (Sig K)) | seed (s : Dg) | out (y : Out) | keys (k : Dg × Dg × Dg) | secs (z : ScF S → L K) | rs (f : Fin (2 ^ 16) × Dg → L K)
variable {S U}
def Q0.isEval : Q0 U → Bool | .pub _ | .sign .. | .corrupt _ => false | _ => true
namespace W0
variable (w : W0 S U)
def O (p : Dg) (l : List K) : Out := w.2.2.2.2 (p, pt l)
def kp (u : U) : Dg × Dg × Dg := w.2.1 (w.1 u)
noncomputable def z (u : U) : WordSigSet.Sec := zOf S (ext S (w.2.2.1 (w.kp u).1))
noncomputable def ak (u : U) : Dg := key c (w.z u) S w.O (w.kp u).2.2
/-- the oracles: key, device, theft of a seed; one call of H; a whole slice of B -/
noncomputable def ans : Q0 U → A0 S
  | .pub u => .pub (w.kp u).2.2 (w.ak c u)
  | .sign u m => .sig (sign c (w.z u) S w.O (w.kp u).2.2 (fun j => w.2.2.2.1 (w.kp u).2.1 (.ofNat _ j, m)) m)
  | .corrupt u => .seed (w.1 u)
  | .ev x => .out (w.2.2.2.2 x)
  | .b11 s => .keys (w.2.1 s)
  | .b9 k => .secs (w.2.2.1 k)
  | .b12 k => .rs (w.2.2.2.1 k)
/-- the verifier accepts (m, g) under a key that was not stolen and never signed m; its calls are among those made -/
def Forge {α : Type} (θ : List (Q0 U × α)) : Prop := ∃ u m g, verify c S w.O (w.ak c u) m g ∧ ¬ asked θ (.corrupt u) ∧ ¬ asked θ (.sign u m) ∧ ∀ l ∈ calls c S w.O m g, asked θ (.ev (g.p, pt l))
def ForgeQ {α : Type} (Q : U → ℕ) (θ : List (Q0 U × α)) : Prop := ∃ u m g, Set.ncard {m | asked θ (.sign u m)} ≤ Q u ∧ verify c S w.O (w.ak c u) m g ∧ ¬ asked θ (.corrupt u) ∧ ¬ asked θ (.sign u m) ∧ ∀ l ∈ calls c S w.O m g, asked θ (.ev (g.p, pt l))
end W0
/-- at most e evaluations and Q u messages signed by key u in n steps, whatever the answers -/
def Budget0 (adv : List (Q0 U × A0 S) → Q0 U) (n e : ℕ) (Q : U → ℕ) : Prop :=
  ∀ ans, (run adv ans n).countP (·.1.isEval) ≤ e ∧ ∀ u, Set.ncard {m | asked (run adv ans n) (.sign u m)} ≤ Q u
/-! H from the functions of the abstract game; J = upper halves outside digests. -/
def isD (w : Pt) : Prop := w.1.length = 8 ∧ (w.1.getD 1 0).toNat % 2 ^ 32 % 16 = 8
def p8 (x : Dg × Pt) : Dg × (L K × K) × Dg := let g := (x.2.1.getD · 0); (x.1, ((g 0, g 2, g 3), 8 ^^^ g 1), ⟨g 4, g 5, g 6, g 7⟩)
def b8 (y : Dg × (L K × K) × Dg) : Dg × Pt := (y.1, pt (digI y.2.2 (join y.2.1)))
theorem p8_b8 (y) : p8 (b8 y) = y := Prod.ext rfl (Prod.ext (Prod.ext rfl (ChainSigSet.xc ..)) rfl)
theorem b8_p8 : ∀ {x}, isD x.2 → b8 (p8 x) = x
  | (_, ⟨[_, _, _, _, _, _, _, _], _⟩), _ => Prod.ext rfl (Subtype.ext (congrArg (_ :: · :: _) (ChainSigSet.xc ..)))
theorem isD_b8 {y : Dg × (L K × K) × Dg} (h : y.2.1.2 &&& 0xffffffff == 0) : isD (b8 y).2 := ⟨rfl, congrArg (· % 16) (WordSigSet.adc (c := realC) 8 h)⟩
abbrev Om (S U) [Fact (Fit S)] := (Dg × Pt → Dg) × World (ty S U)
instance : Nonempty (Om S U) := ⟨(fun _ => Z, fun _ => Z, fun _ => (Z, Z, Z), fun _ _ => (0, 0, 0), fun _ _ => (0, 0, 0), fun _ => Z, fun _ => (0, fun _ _ => false), fun _ => (fun _ => false, 0, 0, 0))⟩
noncomputable def adr (x : Dg × Pt) : Dg × AdF S × Pt := (x.1, code S (dec c S x.2.1), x.2)
noncomputable def lens : Lens (Om S U) (W0 S U) where
  get ω := (ω.2.seed, ω.2.B11, ω.2.B9, ω.2.B12, fun x => if isD x.2 then (spE S).symm (ω.2.H8 (p8 x), ω.2.Z8 (p8 x)) else (ω.2.H (adr c x), ω.1 x))
  set ω v := let O := v.2.2.2.2
    (fun x => if isD x.2 then ω.1 x else (O x).2, v.1, v.2.1, v.2.2.1, v.2.2.2.1, fun y => if ¬ isD y.2.2 ∧ adr c (y.1, y.2.2) = y then (O (y.1, y.2.2)).1 else ω.2.H y,
      fun y => if isD (b8 y).2 then (spE S (O (b8 y))).1 else ω.2.H8 y, fun y => if isD (b8 y).2 then (spE S (O (b8 y))).2 else ω.2.Z8 y)
  gs ω v := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun x => by
    by_cases h : isD x.2 <;> simp [World.H, World.H8, World.Z8, adr, h, b8_p8]))))
  sg ω v := Prod.ext (funext fun x => by by_cases h : isD x.2 <;> simp [h]) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext
    (funext fun y => by by_cases h : ¬ isD y.2.2 ∧ adr c (y.1, y.2.2) = y <;> simp only [World.H, h, ite_true, ite_false, not_false_eq_true, and_self])
    (Prod.ext (funext fun y => by by_cases h : isD (b8 y).2 <;> simp [World.H8, h, p8_b8]) (funext fun y => by by_cases h : isD (b8 y).2 <;> simp [World.Z8, h, p8_b8])))))))
noncomputable def psi : Q0 U → Qry (ty S U)
  | .pub u => .pub u | .sign u m => .sign u m | .corrupt u => .corrupt u | .b11 s => .b11 s | .b9 s => .b9 s | .b12 s => .b12 s
  | .ev x => if isD x.2 then .ev8 (p8 x) else .evH (adr c x)
def back : Qry (ty S U) → Q0 U
  | .pub u => .pub u | .sign u m => .sign u m | .corrupt u => .corrupt u | .b11 s => .b11 s | .b9 s => .b9 s | .b12 s => .b12 s
  | .evH x => .ev (x.1, x.2.2) | .ev8 y => .ev (b8 y)
/-- the answer of the game on words, computed from the answer of the abstract game -/
noncomputable def fa (J : Dg × Pt → Dg) : Q0 U → Ans (ty S U) → A0 S
  | .pub _, .pub p v => .pub p ((v.1 (code S (top S))).getD Z)
  | .ev x, .out o => .out (o, J x)
  | _, .sig p v r D => .sig (sT S (fun T => (v.1 (code S T)).getD Z) (ext S fun s => (v.2 s).getD (0, 0, 0)) p (join r) (ixb S D) (lvD S D))
  | _, .seed s => .seed s | _, .dig D z => .out ((spE S).symm (D, z)) | _, .keys k => .keys k | _, .secs z => .secs z | _, .rs f => .rs f
  | _, _ => .sig none
variable {c}
theorem back_psi (q : Q0 U) : back (psi (S := S) c q) = q := by
  cases q <;> try rfl
  rw [psi]; split
  · exact congrArg _ (b8_p8 ‹_›)
  · rfl
theorem psi_enc {p T M} (o : ok S T) (n : M.length = (kids S T).length) : ¬ isD (pt (enc c T M)) ∧ adr c (p, pt (enc c T M)) = (p, ⟨T, o⟩, mkF c S ⟨T, o⟩ M) := by
  have := dec_enc (c := c) F.out o n
  exact ⟨fun h => this.2.2 (pt_enc c S o n ▸ h.2), by rw [adr, pt_enc c S o n, this.1, code_ok o]; rfl⟩
variable (ω : Om S U)
local notation "w₀" => Lens.get (lens c) ω
local notation "V₀" u:max => tabW (abs S U) (mkF c S) (Prod.snd ω) u ∘ code S
theorem O_enc {p T M} (o : ok S T) (n : M.length = (kids S T).length) : (W0.O w₀ p (enc c T M)).1 = ω.2.H (p, ⟨T, o⟩, mkF c S ⟨T, o⟩ M) := by
  simp only [W0.O, lens, (psi_enc (p := p) o n).1, (psi_enc o n).2, ite_false]
theorem O_dig {p m} {r : L K × K} (h : r.2 &&& 0xffffffff == 0) : sp S (W0.O w₀ p (digI m (join r))) = (ω.2.H8 (p, r, m), ω.2.Z8 (p, r, m)) := by
  have := isD_b8 (y := (p, r, m)) h; have e := p8_b8 (p, r, m)
  simp only [b8] at this e; simp only [W0.O, lens, this, e, ite_true]; exact (spE S).apply_symm_apply _
theorem tab (u) : Tab c S (W0.O w₀ (ω.2.P u) · |>.1) (V₀ u) (ext S (ω.2.S u)) (W0.z w₀ u) := ⟨fun T o => by
  rw [Function.comp, code_ok o, tabW, Graph.tab_eq, msg_val]; exact O_enc ω o (List.length_map _), fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem ak_eq (u) : W0.ak c w₀ u = (V₀ u) (top S) := root_tab F.out (tab ω u)
theorem fa_real (q) : fa ω.1 q (real (abs S U) (mkF c S) ω.2 (psi c q)) = W0.ans c w₀ q := by
  cases q with
  | pub u => simp only [psi, real, fa, W0.ans, ak_eq, AbsDig.view]; rw [if_neg (by exact pub_code (T := top S) id)]; rfl
  | ev x => simp only [psi, W0.ans, lens]; split <;> rfl
  | sign u m =>
    have d := fun t => O_dig (c := c) ω (p := ω.2.P u) (m := m) (r := tp (fun o => ω.2.R u (o, m)) t) (WordSigSet.shl_low _)
    have z : (fun t => zero S (W0.O w₀ (ω.2.P u) (digI m (join (tp (fun o => ω.2.R u (o, m)) t))))) = _ := funext fun t => by rw [zero_sp, d]
    show _ = A0.sig (Option.bind (Option.map _ (ChainSigSet.grind (fun t => zero S (W0.O w₀ (ω.2.P u) (digI m (join (tp (fun o => ω.2.R u (o, m)) t))))) _ _)) _)
    rw [z, psi, real, show (abs S U).pick _ _ = Option.map _ (ChainSigSet.grind _ _ _) from rfl]
    cases ChainSigSet.grind _ _ _ with
    | none => rfl
    | some t =>
      refine congrArg A0.sig (.trans (sT_congr (V := V₀ u) (Z := ext S (ω.2.S u)) (fun T a => ?_) fun s a => ?_) (.trans ?_ (sgn_tab F.out (tab ω u) _ _).symm))
      · simp only [AbsDig.view]; rw [if_neg (by exact pub_code a)]; rfl
      · unfold ext; split; swap; rfl
        simp only [AbsDig.view]; rw [if_neg fun b => a.elim (· b.1) b.2]; rfl
      · rw [← show _ = ω.2.H8 _ from congrArg (·.1) (d t), sT, sT, List.map_congr_left fun i a => by rw [← lv_sp S _ (List.mem_range.1 a)]]; rfl
  | _ => rfl
theorem win {α β : Type} {θ : List (Q0 U × α)} {η : List (Qry (ty S U) × β)} (h : ∀ q, asked θ q ↔ asked η (psi c q)) : W0.Forge c w₀ θ → Win (abs S U) (mkF c S) ω.2 η := by
  rintro ⟨u, m, g, v, a, b, e⟩
  obtain ⟨r0, z0, ⟨M, n, x, y⟩, d⟩ := descent (V := V₀ u) (Z := ext S (ω.2.S u)) F.out v (List.Subset.refl _)
  have ev : ∀ {T M} (o : ok S T), M.length = (kids S T).length → enc c T M ∈ verC c (W0.O w₀ g.p · |>.1) S (W0.O w₀ g.p (digI m g.r)) g → asked η (.evH (g.p, ⟨T, o⟩, mkF c S ⟨T, o⟩ M)) := fun o n x => by
    have := (h _).1 (e _ (.tail _ x)); rwa [psi, if_neg (psi_enc (p := g.p) o n).1, (psi_enc o n).2] at this
  refine ⟨u, m, mt (h (.corrupt u)).2 a, mt (h (.sign u m)).2 b, ?_⟩
  by_cases p : g.p = ω.2.P u; swap
  · exact .inl ⟨_, _, p, ev _ n x, (O_enc ω _ n).symm.trans (y.trans ((ak_eq ω u).trans (congrArg _ (code_ok _))))⟩
  have s := O_dig (c := c) ω (p := g.p) (m := m) (r := join.symm g.r) r0
  have t := (h _).1 (e _ (.head _)); rw [show (g.p, pt (digI m g.r)) = b8 (g.p, join.symm g.r, m) from rfl, psi, if_pos (isD_b8 r0), p8_b8] at t
  rw [← p]; refine .inr ⟨_, t, of_decide_eq_true (by rw [← show _ = ω.2.Z8 _ from congrArg (·.2) s]; exact zero_sp S _ ▸ z0), or_iff_not_imp_left.2 fun N => or_iff_not_imp_left.2 fun E => ?_⟩
  rintro ⟨_, o⟩ ⟨i, l, rfl⟩
  obtain ⟨x, q⟩ := d (ak_eq ω u) (fun T M q => by_contra fun z => N ⟨⟨T, q.1⟩, M, _, ⟨ev _ q.2.1 q.2.2.1, (O_enc ω _ q.2.1).symm⟩, q.2.2.2.2, q.2.2.2.1, q.2.1.trans (kids_len ⟨T, q.1⟩).symm, by rwa [msg_val]⟩)
    (fun ⟨_, _, _, _, x, q, z⟩ => E ⟨⟨_, q.1⟩, x, _, ⟨ev _ q.2.1 q.2.2.1, (O_enc ω _ q.2.1).symm⟩, q.2.2.2.2, q.2.2.2.1, up_ch q.1 z⟩) i l
  rw [lv_sp S _ l, show (draw S _).1 = ixb S (sp S (W0.O w₀ g.p (digI m g.r))).1 from rfl, show sp S (W0.O w₀ g.p (digI m g.r)) = _ from s] at q
  exact ⟨x, _, ⟨ev _ q.2.1 q.2.2.1, (O_enc ω _ q.2.1).symm⟩, q.2.2.2.2⟩
theorem winQ {Q : U → ℕ} {α β : Type} {θ : List (Q0 U × α)} {η : List (Qry (ty S U) × β)} (h : ∀ q, asked θ q ↔ asked η (psi c q)) : W0.ForgeQ c w₀ Q θ → WinQ (abs S U) (mkF c S) Q ω.2 η := by
  rintro ⟨u, m, g, hQ, v, a, b, e⟩
  obtain ⟨r0, z0, ⟨M, n, x, y⟩, d⟩ := descent (V := V₀ u) (Z := ext S (ω.2.S u)) F.out v (List.Subset.refl _)
  have ev : ∀ {T M} (o : ok S T), M.length = (kids S T).length → enc c T M ∈ verC c (W0.O w₀ g.p · |>.1) S (W0.O w₀ g.p (digI m g.r)) g → asked η (.evH (g.p, ⟨T, o⟩, mkF c S ⟨T, o⟩ M)) := fun o n x => by
    have := (h _).1 (e _ (.tail _ x)); rwa [psi, if_neg (psi_enc (p := g.p) o n).1, (psi_enc o n).2] at this
  refine ⟨u, m, (congrArg Set.ncard (Set.ext fun m => h (.sign u m))).symm.trans_le hQ, mt (h (.corrupt u)).2 a, mt (h (.sign u m)).2 b, ?_⟩
  by_cases p : g.p = ω.2.P u; swap
  · exact .inl ⟨_, _, p, ev _ n x, (O_enc ω _ n).symm.trans (y.trans ((ak_eq ω u).trans (congrArg _ (code_ok _))))⟩
  have s := O_dig (c := c) ω (p := g.p) (m := m) (r := join.symm g.r) r0
  have t := (h _).1 (e _ (.head _)); rw [show (g.p, pt (digI m g.r)) = b8 (g.p, join.symm g.r, m) from rfl, psi, if_pos (isD_b8 r0), p8_b8] at t
  rw [← p]; refine .inr ⟨_, t, of_decide_eq_true (by rw [← show _ = ω.2.Z8 _ from congrArg (·.2) s]; exact zero_sp S _ ▸ z0), or_iff_not_imp_left.2 fun N => or_iff_not_imp_left.2 fun E => ?_⟩
  rintro ⟨_, o⟩ ⟨i, l, rfl⟩
  obtain ⟨x, q⟩ := d (ak_eq ω u) (fun T M q => by_contra fun z => N ⟨⟨T, q.1⟩, M, _, ⟨ev _ q.2.1 q.2.2.1, (O_enc ω _ q.2.1).symm⟩, q.2.2.2.2, q.2.2.2.1, q.2.1.trans (kids_len ⟨T, q.1⟩).symm, by rwa [msg_val]⟩)
    (fun ⟨_, _, _, _, x, q, z⟩ => E ⟨⟨_, q.1⟩, x, _, ⟨ev _ q.2.1 q.2.2.1, (O_enc ω _ q.2.1).symm⟩, q.2.2.2.2, q.2.2.2.1, up_ch q.1 z⟩) i l
  rw [lv_sp S _ l, show (draw S _).1 = ixb S (sp S (W0.O w₀ g.p (digI m g.r))).1 from rfl, show sp S (W0.O w₀ g.p (digI m g.r)) = _ from s] at q
  exact ⟨x, _, ⟨ev _ q.2.1 q.2.2.1, (O_enc ω _ q.2.1).symm⟩, q.2.2.2.2⟩
omit F in
theorem run_sim {Q A R B : Type} (ψ : Q → R) (β : R → Q) (f : Q → B → A) (hb : ∀ q, β (ψ q) = q) (adv : List (Q × A) → Q) (ans ans') :
    let Φ := fun e : R × B => (β e.1, f (β e.1) e.2); let θ := run (fun η => ψ (adv (η.map Φ))) ans'
    (∀ j q, (θ j).length = j → ans ((θ j).map Φ) q = f q (ans' (θ j) (ψ q))) → ∀ n, run adv ans n = (θ n).map Φ ∧ (θ n).length = n ∧ ∀ q, asked (run adv ans n) q ↔ asked (θ n) (ψ q) := by
  intro Φ θ h n; induction n with
  | zero => exact ⟨rfl, rfl, by simp [θ, run]⟩
  | succ n ih =>
    refine ⟨by rw [run, ih.1, h _ _ ih.2.1]; simp only [θ, Φ, run, List.map_cons, hb], congrArg (· + 1) ih.2.1, fun q => ?_⟩
    rw [run, asked_cons, ih.2.2, ih.1]; simp only [θ, run, asked_cons]
    exact or_congr_left ⟨congrArg ψ, fun e => (hb _).symm.trans ((congrArg β e).trans (hb _))⟩
omit F in
theorem pr_le' {Ω : Type} {i j : Fintype Ω} {E G : Ω → Prop} (h : ∀ ω, E ω → G ω) : @pr Ω i E ≤ @pr Ω j G := by cases Subsingleton.elim i j; exact pr_mono h
variable [Fintype U]
set_option synthInstance.maxSize 2000 in
noncomputable instance : Fintype (W0 S U) := .ofFinite _
set_option synthInstance.maxSize 2000 in
/-- EUF-CMA of the signature scheme, classical, H and B random: any number of keys, adaptive theft of seeds -/
theorem euf (adv : List (Q0 U × A0 S) → Q0 U) (n e : ℕ) (Q : U → ℕ) (hB : Budget0 adv n e Q) :
    pr (fun w : W0 S U => w.Forge c (run adv (fun _ => w.ans c) n)) ≤
      e * (eps1 (ty S U) + 𝔼 l : (u : U) → Fin (Q u) → Dig S, eps2 (abs S U) (1 / 2 ^ (2 * (S.v - 1))) l) + crd U ^ 2 / 2 * (5 / 2 ^ 256) := by
  rw [pr, ← (lens (S := S) (U := U) c).expect_get, ex_prod]
  refine expect_le univ_nonempty fun J _ => le_trans (pr_le' fun w a => ?_) ((forgery_bound_classical (Q := Q) (abs S U) (mkF c S) (fun η => psi c (adv (η.map fun x => (back x.1, fa J (back x.1) x.2)))) n e _ (mk_inj c) pr_lo
    (fun V T _ => pr_hit _ _) fun ans => ?_).trans (le_of_eq ?_))
  · exact win (J, w) (run_sim _ _ _ back_psi adv _ _ (fun _ q _ => (fa_real (J, w) q).symm) n).2.2 a
  · let a := fun (θ : List (Q0 U × A0 S)) q => fa J q (ans (run (fun η => psi c (adv (η.map fun x => (back x.1, fa J (back x.1) x.2)))) ans θ.length) (psi c q))
    have := run_sim (psi (S := S) c) _ (fa J) back_psi adv a ans (fun _ _ l => by simp only [a, List.length_map, l]) n
    refine ⟨le_trans (le_of_eq ?_) (hB a).1, fun u => le_trans (le_of_eq ?_) ((hB a).2 u)⟩
    · rw [this.1, List.countP_map]; exact congrArg (List.countP · _) (funext fun ⟨q, _⟩ => by cases q <;> rfl)
    · exact congrArg Set.ncard (Set.ext fun m => (this.2.2 (.sign u m)).symm)
  · simp only [crd, card_D]; push_cast; ring
end QuantumVerifier
#print axioms QuantumVerifier.euf
