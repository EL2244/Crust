import Frm.ArrComplete
import Frm.SumRuns
namespace Frm.Arr
open Skel Skel.Dist Comp Classical Lean.Grind
variable {K Pb In Sl X O HX HY : Type}

/-- Holders H, an allowed set W and the members V that take part, as the variant has them. -/
def Sets (a : Arr) (H W V : List (Fin a.N)) : Prop := Big a W ∧ match a.form with
  | .late => Among a H W ∧ V = W
  | .quorum v => Among a H W ∧ Quo.atLeast v W V
  | _ => H = W ∧ V = W
/-- **Such sets exist**, with all f corrupt parties of a world among the members. -/
theorem sets_full {a : Arr} (hv : a.valid = true) : ∃ (w : World a) (H W V : List (Fin a.N)), Sets a H W V ∧ w.bad.Nodup ∧
    w.bad.length = a.f ∧ w.bad ⊆ V := by
  obtain ⟨w, H, W, n, l, -, -, -, am, b, s⟩ := world_exists hv
  cases e : a.form with
  | late => exact ⟨w, H, W, W, ⟨b, by simp only [e]; exact ⟨am, trivial⟩⟩, n, l, s⟩
  | quorum v => exact ⟨w, H, W, W, ⟨b, by simp only [e]; exact ⟨am, (quorum_exists hv e w b).1⟩⟩, n, l, s⟩
  | _ => exact ⟨w, W, W, W, ⟨b, by simp only [e]; exact ⟨trivial, trivial⟩⟩, n, l, s⟩

variable [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O} {Γ : Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {G : a.form = .gated → Gate a K In Sl X O E.pad} {s : Sl} {H W V : List (Fin a.N)}
theorem all_of {α : Type} {p : α → Prop} (h : ∀ x, p x) : ∀ t : HP HX HY α, Std.All p t
  | .ret _ => h _
  | .ask _ k => fun y => all_of h (k y)
theorem Sets.sub (h : Sets a H W V) : V ⊆ H := by
  obtain ⟨-, h⟩ := h
  split at h
  · exact h.2 ▸ h.1.1
  · exact fun _ x => h.1.1 (h.2.2.1 x)
  · exact h.1 ▸ h.2 ▸ fun _ x => x
/-- Prepare the source by U, let the honest members of V approve m, and run d steps on the slot s. -/
noncomputable def session {A C : Type} (w : World a) (U : Prog A C (List Pb)) (s : Sl) (W V : List (Fin a.N)) (m : In) (d : Nat)
    (said : List O → O) : Prog (AQ (Fin a.N) Pb In Sl O HX A) (AB Pb O HY C) (List O) :=
  script U ((honest (cor a w) V).map (·, m, none)) fun p => ⟨s, p, m, W, V, d, said⟩
/-- The values of the first d maps, on public data and values drawn from r. -/
noncomputable def values (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY) (r : Dist (List Pb × (Nat → X))) (s : Sl) (m : In)
    (d : Nat) : Dist (List O) := r.bind fun x => ((Std.trace Γ s x.1 m x.2 d []).prog.run (lazy uY) []).map Prod.fst
theorem values_mass (hU : uY ≠ []) {r} (hr : r.mass = 1) (m d) : (values Γ uY r s m d).mass = 1 :=
  let ⟨I, l⟩ := live_oracle (HX := HX) hU 0
  mass_bind_supp hr fun _ _ => (Unif.map_mass _ _).trans
    ((tot_hp _).run (I := fun τ => I τ 0) (l.hon 0) (l.init [] ⟨1, List.mem_singleton.2 rfl, by decide⟩)).1
/-- For conditional release, the masks serve the session. -/
def Covered (G : a.form = .gated → Gate a K In Sl X O E.pad) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (q : Call (Fin a.N) Pb In Sl O) :
    Prop := ∀ e, Masks (G e) Γ q
/-- For conditional release, the value of each claimed step is the one that said gives on the earlier values. -/
def Kept (G : a.form = .gated → Gate a K In Sl X O E.pad) (said : List O → O) (vs : List O) : Prop :=
  ∀ e, Sum.Kept (G e).kind said vs
/-- The network of p obtains the values r by the script T, with probability 1. -/
def Obtains {A C : Type} (p : System a Pb In Sl O HX HY A C) (T : Prog (AQ (Fin a.N) Pb In Sl O HX A) (AB Pb O HY C) (List O))
    (r : Dist (List O)) : Prop := r.mass = 1 ∧ ∀ F, Test F → ((p.net.absorb T).out p.R.sys).E F = r.E F
/-- The network of p obtains by the script T each list of values with the property ok at least as often as r gives it. -/
def ObtainsIf {A C : Type} (p : System a Pb In Sl O HX HY A C) (T : Prog (AQ (Fin a.N) Pb In Sl O HX A) (AB Pb O HY C) (List O))
    (r : Dist (List O)) (ok : List O → Prop) : Prop :=
  r.mass = 1 ∧ ∀ F, Test F → r.E (fun vs => if ok vs then F vs else 0) ≤ ((p.net.absorb T).out p.R.sys).E F
/-- **If all values have the property, the network obtains them with probability 1.** -/
theorem ObtainsIf.all {A C : Type} {p : System a Pb In Sl O HX HY A C} {T r ok} (h : ObtainsIf p T r ok) (k : ∀ vs, r.Supp vs → ok vs) :
    Obtains p T r := by
  have e : ∀ F : List O → Rat, r.E (fun vs => if ok vs then F vs else 0) = r.E F := fun F => E_congr_supp fun vs x => if_pos (k vs x)
  refine ⟨h.1, fun F hF => ?_⟩
  have l := h.2 F hF
  have u := h.2 (fun x => 1 - F x) fun x => ⟨by have := (hF x).2; grind, by have := (hF x).1; grind⟩
  have m : r.E (fun _ => 1) = 1 := h.1
  have m' : ((p.net.absorb T).out p.R.sys).E (fun _ => 1) ≤ 1 := mass_le_one _
  rw [e] at l u
  rw [E_sub, E_sub, m] at u
  grind
theorem kept_of {said : List O → O} (h : ∀ e n, (G e).kind n ≠ .silent) (vs : List O) : Kept G said vs :=
  fun e _ _ _ z => absurd z (h e _)

variable (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ) (hU : uY ≠ []) (hW : Sets a H W V) (m : In) {d : Nat} (hd : 0 < d)
  (said : List O → O) (hc : Within (cap a) ((honest (cor a w) V).length * (d + 1)))
include hv hΓ hU hW hd hc
/-- **A session opens all its values whenever its claims are true**, on each system p that serves the sessions of the configuration, if after U the honest
members of V hold the records of the slot, with contents rc, and the slot names the holders H. -/
theorem session_opens {A C : Type} {S : Src (Fin a.N) Pb X A C} {p : System a Pb In Sl O HX HY A C}
    (hp : p.Serves (sessions Γ (cor a w) (rule a w E Γ G) 0 uY S)) (U : Prog A C (List Pb)) (rc : S.σ → Nat → Pb × X)
    (hm : (S.init.bind (U.run S.adv)).mass = 1)
    (h : ∀ r, (S.init.bind (U.run S.adv)).Supp r → Hold S.hon r.2 (honest (cor a w) V) (Γ.G s) (rc r.2) ∧
      r.1 = (Γ.G s).map (fun g => (rc r.2 g).1) ∧ Γ.W s r.1 = some H ∧ Covered G Γ ⟨s, r.1, m, W, V, d, said⟩) :
    ObtainsIf p (session w U s W V m d said)
      (values Γ uY ((S.init.bind (U.run S.adv)).map fun r => (r.1, fun g => (rc r.2 g).2)) s m d) (Kept G said) := by
  have ap : ∀ i ∈ V, cor a w i = false → (i, m, none) ∈ ((honest (cor a w) V).map (·, m, (none : Option (List (Fin a.N))))).reverse :=
    fun i x c => List.mem_reverse.2 (List.mem_map.2 ⟨i, mem_honest.2 ⟨x, c⟩, rfl⟩)
  have k : honest (cor a w) V ≠ [] ∧ ∀ p, Γ.W s p = some H → (∀ e, Masks (G e) Γ ⟨s, p, m, W, V, d, said⟩) →
      (rule a w E Γ G).may ⟨s, p, m, W, V, d, said⟩ ((honest (cor a w) V).map (·, m, none)).reverse := by
    obtain ⟨b, h⟩ := hW
    have hh := has_honest w hv (W := W)
    refine ⟨?_, fun p hH z => ⟨hd, b, z, ?_⟩⟩ <;> cases e : a.form <;> simp only [e] at h ⊢
    case refine_1.quorum v => exact hh.2 v V e h.2
    case refine_2.quorum v => exact ⟨⟨H, hH, h.1⟩, h.2, ap⟩
    case refine_1.late => exact h.2 ▸ hh.1 b
    case refine_2.late => exact ⟨⟨H, hH, h.1⟩, h.2, fun i x c => .inl (ap i (h.2 ▸ x) c)⟩
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals first | exact hh.1 b | exact ⟨hH, rfl, fun i x c => .inl (ap i x c)⟩
  have e : ∀ F, ((session w U s W V m d said).out (sessions Γ (cor a w) (rule a w E Γ G) 0 uY S).sys).E F =
      (values Γ uY ((S.init.bind (U.run S.adv)).map fun r => (r.1, fun g => (rc r.2 g).2)) s m d).E
        fun vs => if Kept G said vs then F vs else 0 := fun F => by
    refine (sessions_run (fun s p m vs => all_std (Std.all_imp (fun o h φ e => (h φ e).reads) (std_all (hΓ.maps s p m vs)))) U _ _ rc
      (fun r hr => ?_) F).trans (by simp only [values, E_bind, E_map]; rfl)
    obtain ⟨h1, h2, h3, h4⟩ := h r hr
    exact ⟨h1, h2, k.1, k.2 _ h3 h4, hc⟩
  have t := values_mass (Γ := Γ) (s := s) hU ((Unif.map_mass _ fun r : List Pb × S.σ => (r.1, fun g => (rc r.2 g).2)).trans hm) m d
  refine ⟨t, fun F hF => ?_⟩
  have := hp _ (session w U s W V m d said) F hF
  rwa [Rat.add_zero, out_absorb, e] at this

variable {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List (Fin a.N) → Pb} {n g : Nat} (hE : E.Total)
  (h1 : ∀ e, OneGate Γ (G e).kind (G e).at') (hk : gen.mass = 1) {u : List X} (hu : ∀ x, x ∈ u) {uM : ∀ h, List (X × (G h).M)}
  (hM : ∀ h x, x ∈ uM h)
omit hv hΓ hU hW hd hc in
theorem ObtainsIf.congr {A C : Type} {p : System a Pb In Sl O HX HY A C} {T r r' ok} (h : ObtainsIf p T (values Γ uY r s m d) ok)
    (e : Eqv r r') : ObtainsIf p T (values Γ uY r' s m d) ok :=
  have k : Eqv (values Γ uY r s m d) (values Γ uY r' s m d) := bind_congr e fun _ => Eqv.refl _
  ⟨(k _).symm.trans h.1, fun F hF => k _ ▸ h.2 F hF⟩
include hk
/-- On the standard source a session opens all its values whenever its claims are true, on each system p that serves the sessions of the configuration. -/
theorem trace_std {p : System a Pb In Sl O HX HY (Std.SA (Fin a.N)) (Pb ⊕ Bool)}
    (hp : p.Serves (sessions Γ (cor a w) (rule a w E Γ G) 0 uY (Std.stdSrc gen pub D mk n)))
    (hD : ∀ k, gen.Supp k → (D k).mass = 1) (hg : g < n) (hs : Γ.G s = [0, g + 1])
    (hH : ∀ k, gen.Supp k → Γ.W s [pub k, mk H] = some H)
    (hG : ∀ k, gen.Supp k → Covered G Γ ⟨s, [pub k, mk H], m, W, V, d, said⟩) :
    ObtainsIf p (session w (prepare mk g H (honest (cor a w) V)) s W V m d said)
      (values Γ uY (gen.bind fun k => (D k).map fun x => ([pub k, mk H], Std.two k x)) s m d) (Kept G said) := by
  let rc : Std.SSt (Fin a.N) X → Nat → Pb × X := fun s j => match j with
    | 0 => (pub s.k, s.k)
    | _ + 1 => (mk H, ((s.slot g).map (·.2)).getD 0)
  have tw : ∀ k x, (fun j => (rc (prepared g H (honest (cor a w) V) k x) j).2) = Std.two k x := fun k x => funext fun j => by
    cases j <;> simp only [rc, prepared, Std.two, put_self, Option.map_some, Option.getD_some]
  have e := run_prepare (gen := gen) (pub := pub) (D := D) (mk := mk) hg fun _ x => hW.sub (mem_honest.1 x : _ ∧ cor a w _ = false).1
  refine (session_opens hv hΓ hU hW m hd said hc hp _ rc
    ((e _).trans (mass_bind_supp hk fun k c => (Unif.map_mass _ _).trans (hD k c))) fun r hr => ?_).congr m fun F =>
      (E_map ..).trans ((e _).trans (by simp only [E_bind, E_map, tw]))
  obtain ⟨k, hk, hr⟩ := supp_bind (supp_eqv e hr)
  obtain ⟨x, hx, rfl⟩ := supp_map hr
  refine ⟨fun i hi j hj => ?_, by simp only [hs, List.map_cons, List.map_nil, rc, prepared], hH k hk, hG k hk⟩
  simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> simp [Std.stdSrc, prepared, rc, put_self, hi]
include hE h1 hu hM
/-- **On a dealer and the standard source a session opens all its values whenever its claims are true.** The dealer hands key and
slot to the honest members of V, these approve m, and the corrupt members follow the protocol. -/
theorem trace_dealt (hD : ∀ k, gen.Supp k → (D k).mass = 1) (hg : g < n) (hs : Γ.G s = [0, g + 1])
    (hH : ∀ k, gen.Supp k → Γ.W s [pub k, mk H] = some H)
    (hG : ∀ k, gen.Supp k → Covered G Γ ⟨s, [pub k, mk H], m, W, V, d, said⟩) :
    ObtainsIf (fullDealt a w E Γ uY _ (Dl.stdBorn gen pub D mk n) u G uM) (session w (prepare mk g H (honest (cor a w) V)) s W V m d said)
      (values Γ uY (gen.bind fun k => (D k).map fun x => ([pub k, mk H], Std.two k x)) s m d) (Kept G said) :=
  trace_std hv hΓ hU hW m hd said hc hk (complete_dealt hv _ hu hM hE hΓ h1) hD hg hs hH hG
omit hv hΓ hU hW hd hc hE h1 hk hu hM

/-- The masks of finGate serve d ≤ k + 1 steps on the slot s < g − 1 for the set of record s + 1, if one step is conditional. -/
theorem finGate_serves {K X : Type} [Field K] [Mod K X] {a : Arr} {kind : Nat → Sum.Kind} {pad : Dist K} {g k : Nat}
    {u : List (Sum.Covers K g k)} (hu : Lists u) (set : Nat → List (Fin a.N)) {Γ : Prg (Fin a.N) Pb In Nat X K HX HY} {j : Nat}
    (hj : ∀ s p m vs φ, Sum.Yields (Γ.next s p m vs) (some φ) → kind (vs.length + 1) = .gated → vs.length + 1 = j) :
    letI := selfMod (K := K)
    OneGate Γ kind (finGate (In := In) (X := X) a kind pad hu set).at' ∧ ∀ q : Call (Fin a.N) Pb In Nat K, q.a + 1 ∈ Γ.G q.a →
      q.a + 1 < g → q.d ≤ k + 1 → q.W = set (q.a + 1) → Masks (finGate (X := X) a kind pad hu set) Γ q :=
  ⟨oneGate_step (fun _ _ e => Nat.succ.inj e) hj, fun q h1 h2 h3 h4 cl φ l _ => ⟨h1, fun v => ⟨h2, by
    simp only [Sum.errs, Sum.req, List.length_map]; omega⟩, h4⟩⟩

end Frm.Arr
