import Frm.InvOne
import Frm.InvJoin
import Frm.EvJoin
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Ky Pk Sp In X O Out HX HY Ω Z A C : Type}

/-- The scheme F with its key stored as f k, and read back by g. -/
def _root_.Frm.Alg.stored {Pb : Type} (F : Alg Ky Pb In Out HX HY) (f : Ky → X) (g : X → Ky) : Alg X Pb In Out HX HY :=
  ⟨F.gen.map f, fun x => F.pub (g x), fun x => F.eval (g x)⟩
section
variable {Pb : Type} (F : Alg Ky Pb In Out HX HY) {f : Ky → X} {g : X → Ky} (h : ∀ k, g (f k) = k)
include h
theorem stored_cma (vf : Pb → In → Out → Prog HX HY Bool) (uY : List HY) (B) : cma (F.stored f g) vf uY B = cma F vf uY B :=
  (E_map _ _ _).trans (E_congr _ fun k => by simp only [Alg.stored, h])
theorem stored_le (P : Pol Pt) (once : Bool) (uY : List HY) : Le 0 ((F.stored f g).res P once uY) (F.res P once uY) := by
  refine Le.of_map (R := (F.stored f g).res P once uY) (R' := F.res P once uY) (fun s => (g s.1, s.2)) (fun G => ?_) ?_ ?_
  · simp only [Alg.res, Alg.stored, E_map, h]; exact E_map _ _ _
  · rintro ⟨k, τ, l, v⟩ (x | a | i) G <;> simp only [Alg.res, Alg.stored, E_map, E_pure] <;> first | exact E_map _ _ _ | exact E_pure _ _
  · rintro ⟨k, τ, l, v⟩ (x | _ | _ | i | m) G <;> simp only [Alg.res, Alg.stored, E_map, E_pure]
    case eval => split <;> simp only [E_map, E_zero_dist] <;> first | exact E_map _ _ _ | exact E_zero_dist _
    all_goals first | exact E_map _ _ _ | exact E_pure _ _
end

/-- The program of the class, which stops at depth d with no call of H. -/
def Cls.std (C : Cls Ky Pk Sp In X O HX HY) : Prg Pt (Pub Pt Pk Sp) In Nat X O HX HY :=
  { C.prg with next := fun a p m vs => if C.d ≤ vs.length then .ret none else C.prg.next a p m vs }
variable {D : Cls Ky Pk Unit In X O HX HY} (L : Plain D Out) (key : X → Ky)
def mkSlot (W : List Pt) : Pub Pt Pk Unit := .slot W ()
/-- The standard source of the class. The function key reads the key from record 0. -/
noncomputable def Cls.stdSrc (D : Cls Ky Pk Unit In X O HX HY) (key : X → Ky) (n : Nat) :=
  Std.stdSrc (Pt := Pt) (D.gen.map D.kval) (fun x => Pub.key (D.pk (key x))) (fun x => (D.slot (key x)).map (·.2)) mkSlot n
/-- The opened values from the public key, the input and the output. -/
def Plain.sim (_ : Nat) (p : List (Pub Pt Pk Unit)) (m : In) (o : Out) : Prog HX HY (List O) :=
  match p with
  | .key y :: _ => .ask (D.pt m) fun h => .coin (L.fake y m h o) .ret
  | _ => .ret []

theorem std_shape (C : Cls Ky Pk Sp In X O HX HY) : Std.Shape (C.std (Pt := Pt)) some C.d where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth _ _ _ _ h := if_pos h
  reads a p m vs := by
    simp only [Cls.std, Cls.prg]
    split
    · exact fun _ h => nomatch h
    · split
      · intro y φ h v v' e
        obtain ⟨ψ, -, rfl⟩ := Option.map_eq_some_iff.1 h
        show ψ _ _ = ψ _ _; rw [e 0 (by simp), e (a + 1) (by simp)]
      · exact fun _ h => nomatch h
theorem ev_trace (C : Cls Ky Pk Sp In X O HX HY) (k : Ky) (e : Sp × X) (a : Nat) (W : List Pt) (m : In) {τ h}
    (hτ : look τ (C.pt m) = some h) (j : Nat) : ∀ vs, Std.ev τ (Std.trace C.std a [.key (C.pk k), .slot W e.1] m
      (Std.two (C.kval k) e.2) j vs) = some (vs ++ C.go k e m h j vs) := by
  induction j with
  | zero => intro vs; simp [Std.trace, Std.ev, Cls.go]
  | succ j ih =>
    intro vs
    have : Std.ev τ ((C.std (Pt := Pt)).next a [.key (C.pk k), .slot W e.1] m vs) =
        some ((C.nx (C.pk k) e.1 m h vs).map fun ψ v => ψ (v 0) (v (a + 1))) := by
      simp only [Cls.std, Cls.prg]; split
      · next c => rw [C.stop _ _ _ _ _ c]; rfl
      · simp only [Std.ev, hτ, Option.bind]
    rw [Std.trace, Std.ev_bind, this, Cls.go]
    cases C.nx (C.pk k) e.1 m h vs with
    | none => simp [Std.ev]
    | some ψ => simp only [Option.map, Option.bind, ih, Std.two, List.append_assoc, List.singleton_append]
theorem run_trace (C : Cls Ky Pk Sp In X O HX HY) (hd : 0 < C.d) (k : Ky) (e : Sp × X) (a : Nat) (W : List Pt) (m : In)
    (uY : List HY) (τ G) : ((Std.trace C.std a [.key (C.pk k), .slot W e.1] m (Std.two (C.kval k) e.2) C.d []).prog.run (lazy uY) τ).E G =
      (lazy uY τ (C.pt m)).E fun r => G (C.go k e m r.1 C.d [], r.2) := by
  have t := fun τ h (hτ : look τ (C.pt m) = some h) => ev_trace C k e a W m hτ C.d []
  obtain ⟨κ, hκ⟩ : ∃ κ, Std.trace C.std a [.key (C.pk k), .slot W e.1] m (Std.two (C.kval k) e.2) C.d [] = .ask (C.pt m) κ := by
    obtain ⟨j, hj⟩ : ∃ j, C.d = j + 1 := ⟨C.d - 1, by omega⟩
    have : (C.std (Pt := Pt)).next a [.key (C.pk k), .slot W e.1] m [] = C.prg.next a [.key (C.pk k), .slot W e.1] m [] :=
      if_neg (Nat.not_le.2 hd)
    rw [hj, Std.trace, this]; exact ⟨_, rfl⟩
  rw [hκ] at t ⊢
  refine (E_ask _ _ _ _ _).trans (E_congr_supp fun r hr => Std.run_ev ?_ G)
  have := t r.2 r.1 (Run.lazy_ext hr).1
  simpa only [Std.ev, (Run.lazy_ext hr).1, Option.bind, List.nil_append] using this

variable {key} (hk : ∀ k, key (D.kval k) = k) (hd : 0 < D.d) {ε : Rat}
include hk hd
/-- **A class of this form is simulatable from the output** in the sense of the general theorem. -/
theorem Plain.outSim (hε : 0 ≤ ε) (h : L.Hides ε) (uY : List HY) : Std.OutSim (D.std (Pt := Pt)) (L.alg.stored D.kval key)
    (fun x => (D.slot (key x)).map (·.2)) mkSlot some D.d uY L.sim ε where
  key _ _ _ _ _ e := nomatch e
  slot x a g W m τ hx _ G hG := by
    obtain ⟨k, hs, rfl⟩ := supp_map hx
    simp only [Alg.stored, Plain.alg, hk, E_bind, E_map, Prog.bind, Plain.sim, E_ask, E_coin]
    refine Rat.le_trans (le_of_eq' ((E_congr _ fun e => run_trace D hd k e a W m uY τ G).trans (E_comm _ _ _))) ?_
    refine Rat.le_trans (E_mono_supp (g := fun r => ((L.ev k m r.1).bind (L.fake (D.pk k) m r.1)).E (fun l => G (l, r.2)) + ε)
      fun r _ => ?_) ?_
    · have := h k hs m r.1 (fun l => G (l, r.2)) fun _ => hG _
      rwa [E_map] at this
    · rw [E_add]
      refine Rat.le_trans (Std.ar2 (E_le_const _ hε fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2 (le_of_eq' (E_congr_supp fun r hr => ?_)))
      simp only [E_bind, E_lazy_some (Run.lazy_ext hr).1, E_ret]

variable (hε : 0 ≤ ε) (h : L.Hides ε) (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
include hε h hY
/-- **On the standard source the ideal execution realizes the plain algorithm**, by the general theorem. -/
theorem std_plain (x0 : X) : Realizes (n * ε) (ideal D.std P x0 uY (D.stdSrc key n)) (Std.simStd D.std P mkSlot some n L.sim)
    ((L.alg (Pt := Pt)).res P true uY) := by
  have e : D.stdSrc key n = Std.stdSrc ((L.alg (Pt := Pt)).stored D.kval key).gen ((L.alg (Pt := Pt)).stored D.kval key).pub
    (fun x => (D.slot (key x)).map (·.2)) (mkSlot (Pt := Pt)) n := rfl
  rw [e]
  exact Le.trans0 (Std.sim_realizes P x0 n hY hε (std_shape D) (L.outSim hk hd hε h uY)) (Le.simu _ (stored_le L.alg hk P _ uY))
/-- **On any MPC layer for the standard source**, forgery is at most EUF-CMA success against the plain algorithm plus δ + n ε. -/
theorem std_cma {δ : Rat} (Q : BoxPar Pt X O) (hc : Q.cor = P.cor) (hr : Q.Reads)
    {R : Res (BH Pt (Lab Nat In) X O) (BB (Pub Pt Pk Unit) O) A C} {σ} (hR : Realizes δ R σ ((box Q).on (D.stdSrc key n))) (vf T) :
    forge P true vf (scheme D.std P uY R) T ≤ cma (L.alg (Pt := Pt)) vf uY (Ev.toCma
      (((((σ.left HX HY).right _ _).comp (simRun D.std P Q _ _)).comp (Std.simStd D.std P mkSlot some n L.sim)).absorb T)) + (δ + n * ε) :=
  stored_cma L.alg hk vf uY _ ▸ Ev.engine_cma (Γ := D.std) P Q hc hr n hY hε (std_shape D) (L.outSim hk hd hε h uY) hR vf T

omit hd hε h hY
/-- The calls on the source drawn at the outset, as calls on the standard source. -/
def toStd (Pt Pk : Type) : Simu (SA Pt) (SC Pk Unit) (Std.SA Pt) (Pub Pt Pk Unit ⊕ Bool) := ⟨Unit, (), fun _ q => match q with
  | .pub => .ask .pub fun b => match b with | .inl (.key y) => .ret (.pk y, ()) | _ => Prog.fail
  | .give i => .ask (.give i) fun _ => .ret (.bit true, ())
  | .new a W => .ask (.new a W) fun b => .ret (match b with | .inr true => .sp () | _ => .bit false, ())
  | .hand a i => .ask (.hand a i) fun b => .ret (match b with | .inr true => .bit true | _ => .bit false, ())⟩
/-- The slots that the standard source has drawn, and fresh ones for the rest. -/
noncomputable def rest (D : Cls Ky Pk Unit In X O HX HY) (k : Ky) (sl : Nat → Option (List Pt × X)) (j : Nat) : Dist (Unit × X) :=
  if sl j = none then D.slot k else .pure ((), D.x0)
def fill (k : Ky) (s : Std.SSt Pt X) (xs : Nat → Unit × X) : SSt Pt Ky Unit X :=
  ⟨k, fun j => ((s.slot j).map fun z => ((), z.2)).getD (xs j), s.given, fun j => (s.slot j).map (·.1), s.handed⟩
noncomputable def sstep (D : Cls Ky Pk Unit In X O HX HY) (key : X → Ky) (n : Nat) (s : Std.SSt Pt X) (q : (Pt × Nat) ⊕ SA Pt) :
    Dist ((Option (Pub Pt Pk Unit × X) ⊕ SC Pk Unit) × (Unit × Std.SSt Pt X)) :=
  ((toStd Pt Pk).on (D.stdSrc key n)).sys.step ((), s) q
omit hk in
theorem src_step (s : Std.SSt Pt X) (c : D.kval (key s.k) = s.k) (q) (f : _ × SSt Pt Ky Unit X → Rat) (f' : _ × (Unit × Std.SSt Pt X) → Rat)
    (K : ∀ a (s' : Std.SSt Pt X), s'.k = s.k → (prodF (rest D (key s.k) s'.slot) (fun _ => (D.s0, D.x0)) (List.range n)).E
      (fun xs => f (a, fill (key s.k) s' xs)) ≤ f' (a, ((), s'))) :
    (prodF (rest D (key s.k) s.slot) (fun _ => (D.s0, D.x0)) (List.range n)).E
      (fun xs => ((D.src n).sys.step (fill (key s.k) s xs) q).E f) ≤ (sstep D key n s q).E f' := by
  unfold sstep
  rcases q with ⟨i, g⟩ | (_ | i | ⟨a, W⟩ | ⟨a, i⟩) <;> dsimp only [wrap, toStd, Cls.stdSrc, Std.stdSrc]
  · have : ∀ xs, ans D (fill (key s.k) s xs) i g = match g with
        | 0 => if i ∈ s.given then some (.key (D.pk (key s.k)), s.k) else none
        | g + 1 => if (g, i) ∈ s.handed then (s.slot g).map fun z => (mkSlot z.1, z.2) else none := fun xs => by
      cases g with
      | zero => simp only [ans, fill, c]
      | succ g => simp only [ans, fill]; cases s.slot g <;> rfl
    simp only [E_map, E_pure, this]; exact K _ s rfl
  · simp only [E_map, E_pure, Prog.run, E_bind]; exact K _ s rfl
  · simp only [E_map, E_pure, Prog.run, E_bind]
    exact K _ { s with given := i :: s.given } rfl
  · by_cases d : a < n ∧ s.slot a = none
    · have d' : ∀ xs, a < n ∧ (fill (key s.k) s xs).sets a = none := fun xs => ⟨d.1, by simp only [fill, d.2, Option.map]⟩
      simp only [E_map, E_pure, Prog.run, E_bind, if_pos d, if_pos (d' _)]
      rw [prodF_extract _ _ List.nodup_range (List.mem_range.2 d.1) ((), D.x0), show rest D (key s.k) s.slot a = D.slot (key s.k) from if_pos d.2]
      refine E_mono _ fun x => Rat.le_trans (le_of_eq' ?_) (K (.inr (.sp ())) { s with slot := put s.slot a (some (W, x.2)) } rfl)
      have e : setAt (rest D (key s.k) s.slot) a (.pure ((), D.x0)) = rest D (key s.k) (put s.slot a (some (W, x.2))) := funext fun j => by
        unfold setAt rest put; split <;> simp
      rw [e]
      refine E_congr _ fun xs => congrArg (fun z => f (.inr (.sp ()), z)) ?_
      simp only [fill, SSt.mk.injEq, true_and, and_true]
      constructor <;> funext j <;> unfold put <;> by_cases z : j = a <;> simp [z, d.2, setAt]
    · have d' : ∀ xs, ¬ (a < n ∧ (fill (key s.k) s xs).sets a = none) := fun xs z => d ⟨z.1, by simpa [fill] using z.2⟩
      simp only [E_map, E_pure, Prog.run, E_bind, if_neg d, if_neg (d' _)]
      exact K _ s rfl
  · have d' : ∀ xs, (∃ W, (fill (key s.k) s xs).sets a = some W ∧ i ∈ W) ↔ ∃ z, s.slot a = some z ∧ i ∈ z.1 := fun xs => by
      simp only [fill]; cases s.slot a <;> simp
    by_cases d : ∃ z, s.slot a = some z ∧ i ∈ z.1
    · simp only [E_map, E_pure, Prog.run, E_bind, if_pos d, if_pos ((d' _).2 d)]
      exact K _ { s with handed := (a, i) :: s.handed } rfl
    · simp only [E_map, E_pure, Prog.run, E_bind, if_neg d, if_neg fun z => d ((d' _).1 z)]
      exact K _ s rfl
/-- **The source whose slots are drawn at the outset realizes the standard source**, with no error. -/
theorem src_std : Realizes 0 (D.src (Pt := Pt) n) (toStd Pt Pk) (D.stdSrc key n) := by
  refine le_of_kernel (R := D.src n) (R' := (toStd Pt Pk).on (D.stdSrc key n))
    (fun t => (prodF (rest D (key t.2.k) t.2.slot) (fun _ => (D.s0, D.x0)) (List.range n)).map (fill (key t.2.k) t.2))
    (fun t => if D.kval (key t.2.k) = t.2.k then 0 else 1) (fun t => by split <;> decide) (fun f f' hf => ?_) ?_
  · have r : ((toStd Pt Pk).on (D.stdSrc key n)).init.E f' = D.gen.E fun k => f' ((), { k := D.kval k }) :=
      (E_map _ _ _).trans ((E_map (fun k => ({ k := k } : Std.SSt Pt X)) (D.gen.map D.kval) _).trans (E_map _ _ _))
    rw [r, Rat.add_zero]
    refine Rat.le_trans (le_of_eq' (E_bind _ _ _)) (E_mono _ fun k => ?_)
    have := hf ((), { k := D.kval k })
    have e : rest (Pt := Pt) D k (fun _ => none) = fun _ => D.slot k := funext fun _ => if_pos rfl
    simp only [hk, if_true, Rat.add_zero, e] at this; exact this
  · rintro ⟨⟨⟩, s⟩ q f f' tf tf' hf
    by_cases c : D.kval (key s.k) = s.k
    case neg =>
      simp only [if_neg c]
      have := E_nonneg (((toStd Pt Pk).on (D.stdSrc key n)).sys.step ((), s) q) fun r => (tf' r).1
      refine Rat.le_trans (E_le_const _ (c := 1) (by decide) fun s _ => E_le_const _ (by decide) fun y _ => (tf y).2) ?_
      grind
    refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (src_step n s c q f f' fun a s' e => ?_) ?_)
    · have := hf a ((), s'); simp only [E_map, e, if_pos c, Rat.add_zero] at this; exact this
    · exact le_of_eq' ((Rat.add_zero _).symm.trans (congrArg (_ + ·) (if_pos c).symm))
/-- **Runs on the arithmetic black box realize the standard source.** -/
theorem box_std {B : Round D Ω Z} (hB : B.Couples) :
    Realizes 0 (B.box (Pt := Pt) n) ((B.simu n).comp (toStd Pt Pk)) (D.stdSrc key n) :=
  ((box_realizes B n hB).trans (src_std hk n)).mono (le_of_eq' (Rat.add_zero 0))
omit hk

/-- The program of the class is simulatable from the output with error ε, and realizes the plain algorithm on the standard source. -/
def OnStd (L : Plain D Out) (key : X → Ky) (ε : Rat) : Prop := ∀ (Pt : Type) (P : Pol Pt) (n : Nat) (uY : List HY), uY ≠ [] →
  Std.OutSim (D.std (Pt := Pt)) (L.alg.stored D.kval key) (fun x => (D.slot (key x)).map (·.2)) mkSlot some D.d uY L.sim ε ∧
    Realizes (n * ε) (ideal D.std P D.x0 uY (D.stdSrc key n)) (Std.simStd D.std P mkSlot some n L.sim) ((L.alg (Pt := Pt)).res P true uY)
theorem onStd (hk : ∀ k, key (D.kval k) = k) (hd : 0 < D.d) (hε : 0 ≤ ε) (h : L.Hides ε) : OnStd L key ε :=
  fun _ P n uY hY => ⟨L.outSim hk hd hε h uY, std_plain L hk hd hε h P n hY _⟩
section
open Lean.Grind
variable {K G G₂ : Type} [Field K] [Mod K G] [Mod K G₂] {u : List K} (pt : In → HX)
theorem ecdsa_std (g : G) (conv : G → K) (hs : HY → K) {t : Nat}
    (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t) :
    OnStd (ecdsa u g conv pt hs) (·.1) (((nz u).length : Rat)⁻¹ * t) :=
  onStd _ (fun _ => rfl) (Nat.succ_pos 1) (Rat.mul_nonneg (inv_nonneg' Rat.natCast_nonneg) Rat.natCast_nonneg)
    (ecdsa_hides u g conv pt hs fun _ hx h => rare_zero u g conv ht hx (hs h))
theorem bbsOne_std (g₂ : G₂) (B : In → HY → G) (H : G) : OnStd (bbsPlus u g₂ pt B H) (·.1) 0 :=
  onStd _ (fun _ => rfl) Nat.one_pos Rat.le_refl (bbsPlus_hides u g₂ pt B H)
variable (hu : All u) {g₂ : G₂} (hg : g₂ ≠ 0)
include hu hg
theorem bbs_std (B : In → HY → K → G) : OnStd (bbs u g₂ pt B) (·.1) 0 :=
  onStd _ (fun _ => rfl) (Nat.succ_pos 1) Rat.le_refl (bbs_hides u g₂ pt hu hg B)
theorem bb_std (g : G) (sc : In → HY → K) : OnStd (bb u g₂ pt g sc) (·.1) 0 :=
  onStd _ (fun _ => rfl) Nat.one_pos Rat.le_refl (bb_hides u g₂ pt hu hg g sc)
theorem bbFull_std (g : G) (sc : In → HY → K) : OnStd (bbFull u g₂ pt g sc) (fun v => (v.1, v.2.1)) 0 :=
  onStd _ (fun _ => rfl) Nat.one_pos Rat.le_refl (bbFull_hides u g₂ pt hu hg g sc)
end

end Frm.Inv
