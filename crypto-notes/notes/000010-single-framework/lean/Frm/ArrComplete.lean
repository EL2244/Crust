import Frm.ArrFull
import Frm.ArrWorld
namespace Frm.Arr
open Skel Comp Lean.Grind Frm.Lss
variable {K Pb In Sl X O HX HY A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O}
  {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} {S : Src (Fin a.N) Pb X A C}
  {G : a.form = .gated → Gate a K In Sl X O E.pad}

theorem zero_trans {H B A₁ C₁ A₂ C₂ A₃ C₃ : Type} {R : Res H B A₁ C₁} {I : Res H B A₂ C₂} {J : Res H B A₃ C₃} {σ τ}
    (h : Realizes 0 R σ I) (k : Realizes 0 I τ J) : Realizes 0 R (σ.comp τ) J := (h.trans k).mono (le_of_eq' (Rat.add_zero 0))
theorem std_all {α : Type} {q : α → Prop} : ∀ {h : HP HX HY α}, Key.HP.All q h → Std.All q h
  | .ret _, k => k
  | .ask _ _, k => fun y => std_all (k y)
theorem admits (hΓ : Fits a K (Lin K) Γ) (Q) : Late.Admits Γ (par a w K Q) :=
  ⟨fun _ => by rw [hΓ.echo]; exact Lss.lin_echo, fun s p m vs => std_all (hΓ.maps s p m vs)⟩
theorem live_less {H B : Type} {R : Res H B A C} {okH sh okA c n n'} (h : Live R okH sh okA c n) (l : n' ≤ n) : Live R okH sh okA c n' :=
  let ⟨I, h⟩ := h; ⟨I, h.mono, h.mass, fun s k => h.mono _ _ _ (h.init s k) l, h.hon, h.adv⟩
theorem _root_.Comp.Live.calls {H B : Type} {R : Res H B A C} {okH okH' sh okA c n} (h : Live R okH sh okA c n)
    (k : ∀ x, okH' x → okH x) : Live R okH' sh okA c n :=
  let ⟨I, h⟩ := h; ⟨I, h.mono, h.mass, h.init, fun m s q i o => h.hon m s q i (k q o), h.adv⟩
def Full.Free {H B N D : Type} (p : Full H B A C N D) : Prop := ∀ x, p.ok x

section form
variable {p : Layer a Pb In Sl X O A C}
theorem formF_live (hU : uY ≠ []) {n} (h : p.Live n) : (formF a w Γ uY (K := K) p).Live n := by
  unfold formF; split
  · exact Late.scheme_live Γ _ _ hU h
  · exact scheme_live Γ _ hU h
theorem formF_serves (hf : a.form = .echo ∨ a.form = .late) (hΓ : Fits a K (Lin K) Γ) (hS : Still S)
    (h : p.Serves ((fair (par a w K (Big a)) Late.whole (cap a)).on S)) :
    (formF a w Γ uY (K := K) p).Serves (sessions Γ (cor a w) (rule a w E Γ G) 0 uY S) := by
  unfold formF
  rcases hf with e | e <;> simp only [e]
  · refine zero_trans (Echo.echo_complete (P := pol a w) (B := par a w K (Big a)) (ρ := rule a w E Γ G) rfl hΓ.maps
      (by rw [hΓ.echo]; exact Lss.lin_echo) hS fun q l m => ?_) ((Realizes.parL h _).under _)
    obtain ⟨d, b, -, m⟩ := m
    simp only [e] at m
    exact ⟨m.2.1, m.1, b.1, b, b, m.2.2, .inr d⟩
  · refine zero_trans (Late.late_complete Γ (pol a w) (late a w) (par a w K (Big a)) rfl (admits hΓ _) uY S hS (rule a w E Γ G)
      fun q l m => ?_) (((Realizes.under _ h).parL _).under _)
    obtain ⟨d, b, -, m⟩ := m
    simp only [e] at m
    exact ⟨m.1, b, b, m.2.1 ▸ fun _ x => x, m.2.1, m.2.1 ▸ b.1,
      fun i x c => (m.2.2 i (m.2.1 ▸ x) c).imp_right fun k => ⟨rfl, k⟩, d⟩
end form

section gated
variable (e : a.form = .gated) {Y : Src (Fin a.N) Pb (Fin a.N → X × (G e).M) A' C'} {τ ok}
  {κ : Peek a (X × (G e).M) A C A' C'} (hv : a.valid = true)
include hv
theorem gatedF_live (hU : uY ≠ []) {n} (h : Live Y any anyA ok free n) : (gatedF a w E Γ uY (G e) Y τ ok κ).Live n := by
  have hs := (Arr.secure hv).2
  rw [e] at hs
  letI := (G e).mod
  exact (Dl.schemeS_live Γ _ hU _ (Sum.gateEngineAll_live _ _ h (E.flat hs.2.2.1).mass _ _ _ _)).weaken fun x o => ⟨o, by
    rcases x with _ | (_ | _ | (_ | _)) | _ <;> exact Nat.le_refl _⟩
theorem gatedF_serves (hΓ : Fits a K (Lin K) Γ) (h1 : OneGate Γ (G e).kind (G e).at') (hS : Still S) {Y₀}
    (D : letI := (G e).mod; Deals (sh a w E) (cor a w) (0, (G e).V.m0) (Sum.covered (G e).V S) Y₀) (hκ : Realizes 0 Y₀ κ Y) :
    (gatedF a w E Γ uY (G e) Y τ ok κ).Serves (sessions Γ (cor a w) (rule a w E Γ G) 0 uY S) := by
  obtain ⟨⟨-, hs⟩, -, -, -, -, hr⟩ := (valid_split a).1 hv
  rw [e] at hs hr
  letI := (G e).mod
  refine sums_complete_on (ρ := rule a w E Γ G) (P := pol a w) (B := par a w K fun _ => False) (γ := (G e).at')
    (Q' := Sum.GateSets (G e).V (G e).at' (fun _ => 0) (fun _ => a.deg) (G e).set) rfl (hΓ.once.trans hs.2.1)
    (fun s p m vs φ y => all_yields y (hΓ.maps s p m vs) φ rfl) h1 (fun q l m => ?_) (fun q vs h => h e) hS
    (zero_trans (Sum.gates_serve (B := par a w K fun _ => False) D (Sum.padsAllZero _ (E.flat hs.2.2.1).mass) (G e).mass
      (fun _ h => h) (fun _ _ h => h) (G e).bil
      (fun _ q g => ⟨(q.2.2 g).1, (q.2.2 g).2.1, fun _ q' g' e => by rw [(q'.2.2 g').2.2, e, (q.2.2 g).2.2]⟩)
      (Sum.shamir_mult (fun i j n _ => E.apart i j n) fun _ q => ⟨q.1, q.2.1⟩)) (((hκ.parL _).under _).under _))
  obtain ⟨d, b, k, m⟩ := m
  simp only [e] at m
  exact ⟨m.2.1, m.1, b.1, b, d, fun i x => m.2.2 i (mem_honest.1 x).1 (mem_honest.1 x).2,
    fun cl φ l _ _ _ => ⟨b.1, ⟨0, fun _ _ => rfl, Nat.le_trans hr.1 b.2⟩, k e cl φ l⟩⟩
end gated

theorem tags_quorum (hv : a.valid = true) {t : Nat} (h : a.deg + a.f + 1 ≤ t) {Q : List (Fin a.N) → Prop}
    (hQ : ∀ V, Q V → V.Nodup ∧ t ≤ V.length) : (sh a w E).Quorum (cor a w) Q :=
  shamir_quorum (fun i j n _ => E.apart i j n) fun V k => ⟨(hQ V k).1, 0, fun _ _ => rfl, by
    have := honest_len w (hQ V k).1; have := (hQ V k).2
    show a.deg + 1 ≤ (honest (cor a w) V).length
    omega⟩
variable {Y : Src (Fin a.N) Pb (Fin a.N → X) A' C'} {τ ok} {κ : Peek a X A C A' C'} (hv : a.valid = true)
include hv
theorem full_live (hE : E.Total) (hU : uY ≠ []) (hS : Answers S) (hY : ∀ n, Live Y any anyA ok free n) {n : Nat}
    (hn : Within (cap a) n) : (full a w E Γ uY S Y τ ok κ G).Live n := by
  unfold full
  split
  · next e => letI := (G e).mod; exact gatedF_live e hv hU ((deal_live _ (Sum.withMask_live (hS.at n) (G e).mass _) _ _).weaken
      fun x o => ⟨o, by cases x <;> exact Nat.le_refl _⟩)
  split
  · exact (Late.scheme_live Γ _ _ hU (Quo.engine_live (sh a w E) (par a w K (Big a)) (hY n) _)).weaken fun x o => ⟨o, by
      rcases x with _ | (_ | _ | _ | _) | _ <;> exact Nat.le_refl _⟩
  · exact (Dl.schemeS_live Γ _ hU _ (Sum.padEngineAll_live (hY n) hE.2.2 _ _ (par a w K fun _ => False) _)).weaken
      fun x o => ⟨o, by rcases x with _ | (_ | (_ | _) | _) | _ <;> exact Nat.le_refl _⟩
  · refine formF_live hU ?_
    unfold openerF
    split
    · next lam q e =>
      exact live_less ((Mac.engine_live _ (par a w K (Big a)) lam (Mac.dealt_live _ (hS.at q) _ _ (hE.1 lam) hE.2.1)).weaken
        fun x _ => by rcases x with _ | (_ | _) | _ <;> exact ⟨trivial, Nat.le_refl _⟩) (hn q (by simp only [cap, e]))
    · exact (engine_live (sh a w E) (par (O := O) a w K (Big a)) (hY n)).weaken fun x o =>
        ⟨o, by rcases x with _ | _ | _ <;> exact Nat.le_refl _⟩
theorem full_serves (hE : E.Total) (hΓ : Fits a K (Lin K) Γ) (h1 : ∀ e, OneGate Γ (G e).kind (G e).at') (hS : Still S) {Y₀}
    (D : Deals (sh a w E) (cor a w) 0 S Y₀) (hκ : Realizes 0 Y₀ κ Y) :
    (full a w E Γ uY S Y τ ok κ G).Serves (sessions Γ (cor a w) (rule a w E Γ G) 0 uY S) := by
  obtain ⟨⟨few, hs⟩, -, -, -, -, hr⟩ := (valid_split a).1 hv
  have op : a.Opens → (openerF (In := In) (Sl := Sl) a w E S Y τ ok κ).Serves ((fair (par a w K (Big a)) Late.whole (cap a)).on S) := by
    unfold openerF cap
    rintro (⟨e, k⟩ | ⟨⟨lam, n, e⟩, -⟩) <;> simp only [e]
    · exact zero_trans (lss_serves (B := par a w K (Big a)) D (tags_quorum hv k fun _ h => h) (fun _ _ h => h) _) ((hκ.parL _).under _)
    · exact Mac.serves_dealt (B := par a w K (Big a)) (hE.1 lam) (hides a w E few) (Dl.macs_spec w E hv e).2.2 (fun _ _ h => h) lam n
        hE.2.1
  unfold full
  split
  · next e =>
    letI := (G e).mod
    exact gatedF_serves e hv hΓ (h1 e) hS (dealtDeals _ _ _ _ (mass_pure _)) (dealt_reading _ _ _ _)
  next ng =>
  cases e : a.form with
  | echo => rw [e] at hs; exact formF_serves (.inl e) hΓ hS (op hs)
  | late => rw [e] at hs; exact formF_serves (.inr e) hΓ hS (op hs.1)
  | gated => exact absurd e ng
  | quorum v =>
    rw [e] at hs
    refine zero_trans (Late.late_complete Γ (pol a w) (quo a w v) (par a w K (Big a)) rfl (admits hΓ _) uY S hS (rule a w E Γ G)
      fun q l m => ?_) (((Realizes.under _ (zero_trans (Quo.quorum_serves (B := par a w K (Big a)) D
        (tags_quorum hv hs.2.1 fun _ ⟨_, _, h⟩ => ⟨h.1, h.2.2⟩) (fun _ _ h => h) _) ((hκ.parL _).under _))).parL _).under _)
    obtain ⟨d, b, -, m⟩ := m
    simp only [e] at m
    exact ⟨m.1, b, b, m.2.1.2.1, m.2.1, m.2.1.1, fun i x c => .inl (m.2.2 i x c), d⟩
  | sum =>
    rw [e] at hs hr
    have one : ∀ s p m v vs φ, ¬ Sum.Yields (Γ.next s p m (v :: vs)) (some φ) := fun s p m v vs φ y =>
      nomatch all_yields y (hΓ.depth hr.1 s p m v vs)
    refine sums_complete_on (P := pol a w) (B := par a w K fun _ => False) (γ := fun _ => 0) (Q' := Plain a) rfl
      (hΓ.once.trans hs.2.1) (fun s p m vs φ y => all_yields y (hΓ.maps s p m vs) φ rfl) (oneGate_depth_one one) (fun q l m => ?_)
      (fun q vs _ k v _ s => by unfold Sum.first at s; split at s <;> cases s) hS
      (zero_trans (Sum.summers_serve (B := par a w K fun _ => False) D (Sum.padsAllZero _ hE.2.2) (fun _ _ h => h)
        (Sum.shamir_sums (fun i j n _ => E.apart i j n) fun x h => ⟨h.1, h.2.1, 0, fun _ _ => rfl, Nat.le_trans hs.2.2.2 h.2.2⟩))
        (((hκ.parL _).parL _).under _))
    obtain ⟨d, b, -, m⟩ := m
    simp only [e] at m
    refine ⟨m.2.1, m.1, b.1, b, d, fun i x => m.2.2 i (mem_honest.1 x).1 (mem_honest.1 x).2, fun cl φ _ _ y _ => ⟨?_, b⟩⟩
    cases cl with
    | nil => rfl
    | cons c cl => exact absurd y (one _ _ _ c.2 (Sum.vals cl) φ)

variable (w E Γ uY S G)
/-- The system built on Sh, where the calls that keep the rules choose no sharing. MAC openings run on the dealer Mac.dealt. -/
noncomputable def onSh := full a w E Γ uY S ((deal (sh a w E) (cor a w) 0).on S) (Simu.id _ _) (Sum.elim DN.Reads any) (reading _ _ _ A C) G
variable {w E Γ uY S G}
/-- **A valid configuration on Sh runs its sessions**: what the machine for whole sessions returns, the network obtains. -/
theorem complete_sh (hE : E.Total) (hΓ : Fits a K (Lin K) Γ) (h1 : ∀ e, OneGate Γ (G e).kind (G e).at') (hS : Still S) :
    (onSh w E Γ uY S G).Serves (sessions Γ (cor a w) (rule a w E Γ G) 0 uY S) :=
  full_serves hv hE hΓ h1 hS (dealtDeals _ _ _ _ (mass_pure _)) (dealt_reading _ _ _ _)
/-- **A valid configuration on Sh does not stop** below the cap, if no sharing is chosen and the source does not stop. -/
theorem live_sh (hE : E.Total) (hU : uY ≠ []) (hS : Answers S) {n : Nat} (hn : Within (cap a) n) : (onSh w E Γ uY S G).Live n :=
  full_live hv hE hU hS (fun n => (deal_live _ (hS.at n) _ _).weaken fun x o => ⟨o, by cases x <;> exact Nat.le_refl _⟩) hn

variable (Z : Dl.Born S.init S.hon S.adv) {u : List X} (hu : ∀ x, x ∈ u) {uM : ∀ h, List (X × (G h).M)} (hM : ∀ h x, x ∈ uM h)
omit hv [CommRing K] [Mod K X] [Mod K O] in
theorem born_still (Z : Dl.Born S.init S.hon S.adv) : Still S :=
  ⟨Z.Ok, Z.ok0, fun s x r i k => Z.okS s x r k i, fun s q i => let ⟨o, e, _⟩ := Z.read s q.1 q.2 i; ⟨o, e⟩⟩
/-- Dl.arrangement_dealt, restated for fullDealt. -/
theorem secure_dealt (hΓ : Fits a K (Lin K) Γ) (hn : u.Nodup) (hu : ∀ x, x ∈ u)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam)
    (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S) (hM : ∀ h, (uM h).Nodup ∧ ∀ x, x ∈ uM h) :
    (fullDealt a w E Γ uY S Z u G uM).Ok (err a E 0) (ideal Γ (target a w) 0 uY S) := by
  have := Dl.arrangement_dealt (uY := uY) w E S Z hv hΓ hn hu hV G hG hM
  rwa [← fullDealt_pack] at this
include hu hM
/-- **A valid configuration on a dealer runs its sessions.** -/
theorem complete_dealt (hE : E.Total) (hΓ : Fits a K (Lin K) Γ) (h1 : ∀ e, OneGate Γ (G e).kind (G e).at') :
    (fullDealt a w E Γ uY S Z u G uM).Serves (sessions Γ (cor a w) (rule a w E Γ G) 0 uY S) := by
  unfold fullDealt
  split
  · next e =>
    letI := (G e).mod
    exact gatedF_serves e hv hΓ (h1 e) (born_still Z) (Dl.dealerDeals _ _ (Sum.covered (G e).V S) _ (fun _ => rfl)
      (Dl.unif_coins_mass (hM e) _)) (Realizes.refl _)
  split
  · next lam n e =>
    refine formF_serves ?_ hΓ (born_still Z) ?_
    · have := (Arr.defined hv).cases; simp only [e] at this; grind
    · simp only [cap, e]
      exact Mac.serves_dealer (par a w K (Big a)) Z (fun _ => rfl) (hides a w E (Arr.secure hv).1) (Dl.macs_spec w E hv e).2.2
        (fun _ _ h => h) (hE.1 lam) (Mac.dealLaw_mass _ _ (List.ne_nil_of_mem (hu 0)) _ _) lam n
  · exact full_serves hv hE hΓ h1 (born_still Z) (Dl.dealerDeals _ _ S Z (fun _ => rfl) (Dl.unif_coins_mass hu _)) (Realizes.refl _)
/-- **A valid configuration on a dealer does not stop** below the cap, under any calls, if the source does not stop. -/
theorem live_dealt (hE : E.Total) (hU : uY ≠ []) (hS : Answers S) {n : Nat} (hn : Within (cap a) n) :
    let p := fullDealt a w E Γ uY S Z u G uM
    Live p.R any anyA any p.cost n := by
  have fm : ∀ p : Layer a Pb In Sl X O A C, p.Free → (formF a w Γ uY (K := K) p).Free := fun p h => by
    unfold formF; split
    · rintro (_ | (_ | _) | _) <;> first | trivial | exact h _
    · rintro (_ | _ | _) <;> first | trivial | exact h _
  refine Live.weaken (okA := (fullDealt a w E Γ uY S Z u G uM).ok) ?_ fun x _ => ⟨(?_ : Full.Free _) x, Nat.le_refl _⟩
  · show Full.Live _ n
    unfold fullDealt
    split
    · next e =>
      letI := (G e).mod
      exact gatedF_live e hv hU ((Dl.dealerG_total _ _ (Dl.unif_coins_mass (hM e) _) (Y := Sum.covered (G e).V S) _
        (Sum.withMask_live hS (G e).mass _)).at n)
    split
    · next lam q e =>
      exact formF_live hU (live_less ((Mac.engine_live _ (par a w K (Big a)) lam ((Mac.dealer_live _ _ (hE.1 lam)
        (Mac.dealLaw_mass _ _ (List.ne_nil_of_mem (hu 0)) _ _) Z (hS.at q)).calls fun x _ => trivial)).weaken
        fun x _ => by rcases x with _ | (_ | _) | _ <;> exact ⟨trivial, Nat.le_refl _⟩) (hn q (by simp only [cap, e])))
    · exact full_live hv hE hU hS ((Dl.dealerG_total _ _ (Dl.unif_coins_mass hu _) Z hS).at) hn
  · unfold fullDealt
    split
    · rintro (_ | (_ | _ | _ | _) | _) <;> trivial
    split
    · exact fm _ fun _ => trivial
    unfold full
    split
    · contradiction
    split
    · rintro (_ | (_ | _ | _ | _) | _) <;> trivial
    · rintro (_ | (_ | (_ | _) | _) | _) <;> trivial
    · refine fm _ ?_
      unfold openerF; split
      · exact fun _ => trivial
      · rintro (_ | _ | _) <;> trivial
/-- **On a dealer the realization is two-sided** for each distinguisher whose coins have mass 1 and that stays below the cap. -/
theorem two_sided_dealt (hE : E.Total) (hU : uY ≠ []) (hS : Answers S) {n : Nat} (hn : Within (cap a) n)
    (hΓ : Fits a K (Lin K) Γ) (hd : u.Nodup) (hd' : ∀ h, (uM h).Nodup) (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam)
    (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S) :
    let p := fullDealt a w E Γ uY S Z u G uM
    ∀ T, Comp.Within any any p.cost n T →
      Ev.pr p.R T ≤ Ev.pr (ideal Γ (target a w) 0 uY S) (p.σ.absorb T) + err a E 0 ∧
      Ev.pr (ideal Γ (target a w) 0 uY S) (p.σ.absorb T) ≤ Ev.pr p.R T + err a E 0 := fun _ hT =>
  (live_dealt hv Z hu hM hE hU hS hn).two_sided (secure_dealt hv Z hΓ hd hu hV hG fun h => ⟨hd' h, hM h⟩) hT

end Frm.Arr
