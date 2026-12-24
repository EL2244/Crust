import Sylvanite.Spec.Leak.QRedSim
import Sylvanite.Proof.Math.Leak.QPrfOuter
import Sylvanite.Proof.Math.Quantum.SimCost
import Sylvanite.Proof.Math.Leak.QStop
/-! What the thin simulator costs for the parties with leakage. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Sylvanite.Final
open Quantum Suite Seeding Bridge Nizk Consts Leak
open Sylvanite.Comp hiding pure

theorem Asks.cost' {Q α : Type} {R : Q → Type} {z : Q → ℕ} {ι : ∀ q, Comp Unit (fun _ => Unit) (R q)}
    (e : ∀ q, ∃ μ, ι q = ticks (z q) >>= fun _ => Comp.coin μ) {c : Comp Q R α} {n} (h : Asks ι c n) :
    c.Cost z n := by
  unfold Asks at h
  induction c generalizing n with
  | pure a => exact .pure ..
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  | query q k ih =>
    obtain ⟨μ, e⟩ := e q
    rw [subst_query, e] at h
    erw [bind_assoc'] at h
    have := of_ticks h
    exact Cost.query' (fun r => ih r (this.2.of_sample r)) (by omega)

theorem Asks.of_mapped {Q B α β : Type} {R : Q → Type} {RB : B → Type} {ι : ∀ q, Comp B RB (R q)}
    {f : α → β} {c : Comp Q R α} {n} (h : Asks ι (f <$> c) n) : Asks ι c n := by
  unfold Asks at h ⊢
  rw [subst_map] at h
  exact Cost.of_mapped h

theorem Scheme.works_retell {Q Q' Λ Λ' : Type} {R : Q → Type} {R' : Q' → Type} {M : Reg Q}
    {S : Scheme Q R Λ'} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {p : Q ⊕ SimQ → ℕ} {k e t g c : ℕ}
    (ρ : Retell Q R Λ Λ') {X₀ : QSim R R' M Λ} {w a} (h : X₀.Priced w a p)
    (hl : ∀ r t m, (ρ.look r t m).Cost (fun q => p (.inl q)) c)
    (hP : Scheme.PublicAt L E (fun q => p (.inl q)) g)
    (cap : ∀ ck t lens, lens.length ≠ S.nOut → (X.start ck t lens).Ends (·.2 = none))
    (hk : p (.inr (.key none)) ≤ k) (he : ∀ q, (∀ s, q ≠ .key s) → p (.inr q) ≤ e)
    (ht : ∀ i x n, p (.inr (.permit i x n)) ≤ t) (u) :
    (S.extend L X E u (ρ.sim X₀)).Works w (·.1.1.isSome) (u * k) a (fun q => p (.inl q))
      (e + c + g + S.nOut * (t + c)) :=
  Scheme.works_extend (ρ.priced h hl) hP cap hk
    (fun q h => Nat.add_le_add (he q h) (by cases q <;> first | exact le_rfl | exact Nat.zero_le _))
    (fun _ _ _ => Nat.add_le_add_right (ht ..) c) u

variable {P : Params} {C : Consts P}
namespace QPrfL
open QPrf QPrf.TS Suite.QPrf Model Scheme Setting

structure LightL {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
    (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))
    (sz : (C.seeding N).Q → ℕ) : Prop where
  key : ((mkK L T).subst (via₂ ρ)).QBound (2 ^ 42)
  validate : ∀ pk r, ((T.SL L).validate pk r).Cost (Sum.elim (fun _ => 1) sz) (2 ^ 30)
  start : ∀ k t l, ((T.XL L).start k t l).Cost (Sum.elim (fun _ => 1) sz) (7 * 2 ^ 43)
  finish : ∀ st r, ((T.XL L).finish st r).Cost (Sum.elim (fun _ => 1) sz) 1
  reply : ∀ st, ((T.EL L).reply st).Cost (Sum.elim (fun _ => 1) sz) 1
  again : ∀ pk t r r', ((T.EL L).again pk t r r').Cost (Sum.elim (fun _ => 1) sz) (2 ^ 31)

section
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (h : C.Fits) (f : ProofFits c k)

theorem lightL_lazy (z : LazySizes C c k) {T : Setting C (proofs C.hashes c k)}
    (eβ : T.β = bridge h (proofBytes h f)) {L} (hL : L.Ok) :
    LightL L T (lazyTyped T.β) (lazySize T.β) := by
  have l := light_lazy h f z eβ
  obtain ⟨kB, cB, B, n, G, main, ⟨bt, kt⟩, ⟨c1, c2, c3⟩, k1, k2⟩ := z
  have e := h.e
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul n B
  have a2 : (8 + P.e) * C.B ≤ 9 * 2 ^ 20 := Nat.mul_le_mul (by omega) B
  have a4 : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p := static_prices h f
  have p' := (lazy_prices h f).noCl
  refine ⟨?_, ?_, fun ck t ls => ?_, fun _ _ => (l.finish ..).map _, l.reply,
    fun _ _ _ _ => (Cost.of_mapped (l.again ..)).map _⟩ <;> clear l <;> rw [eβ]
  · unfold mkK
    erw [subst_subst]
    refine Asks.bind (n := 0) (m := 2 ^ 42) (.coin _) (fun s => ?_) le_rfl
    show Asks _ (match Function.partialInv encD s with | none => _ | some s => _) _
    split
    · exact .pure ..
    rename_i sd _
    refine Asks.subst ?_
    simp only [subst_ask]
    have g := p'.keyGen sd
    rw [← snd_keyGen hL] at g
    refine .bind (m := 1) (Asks.bind (m := P.n * P.n * C.B) g.of_mapped ?_ le_rfl) ?_
      ((Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul kt (?_ : _ ≤ 2 ^ 33)) a1) 1).trans
        (by norm_num))
    · rintro ⟨l, _ | k⟩
      exacts [.pure .., (asks_lift (Asks.map (p'.hExpA _) _)).map _]
    · rintro ⟨l, _ | ⟨a, k⟩⟩
      exacts [.pure .., .bind (asks_extra (p'.kid2 _)) (fun _ => .pure _ 0) le_rfl]
    · simp only [provePrice]; omega
  · refine fun _ _ => ((Cost.liftR ((p.wValidate T.W _).map _).cost).map _).mono ?_
    simp only [verifyPrice]; omega
  · dsimp only [XL, Leak.clientSim]
    split
    swap; · exact .pure ..
    split_ifs
    · exact .pure ..
    refine ((Cost.liftR (Cost.subst (w := fun
        | .inl (.kid ..) => 3
        | q => lazySize (bridge h (proofBytes h f)) (.inl q)) ?_ (Leak.cost_dummyBlind hL (a := 65) ?_ fun st K wit y r =>
        Asks.cost' (ι := onCl (Z := C.seeded c k) (spend (lazySize (bridge h (proofBytes h f)))))
          (fun _ => ⟨_, rfl⟩) (p.proveCl st K wit y r)))).map _).mono
      ((Nat.add_le_add_left (Nat.mul_le_mul bt (?_ : _ ≤ num(nonceBlocks + 2) * 2 ^ 32)) 65).trans (by norm_num))
    · rintro ((_ | _ | _ | _ | _ | _) | _)
      case inl.kid => exact (asks_lift (p.hKid ..)).cost
      all_goals exact Cost.ask _
    · exact (of_ticks (p.ht ..)).1.trans (by omega)
    · simp only [provePrice]; omega
end

variable {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey} {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) (n : ℕ)

theorem thin_cheapL {b sz cr} (ho : OuterL L T b) (z : SizesR E ρ sz 65 cr cr) (l : LightL L T ρ sz)
    (hr : cr ≤ 2 ^ 31) (hρ : ∀ q, (ρ q).Cost (fun b => if Used b then 0 else 1) 0) (k) :
    (thinOuterL L T k (thinSimOf T E ρ Pt hT d κ n (mkK L T))).Cheap k := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have hm : (T.SL L).nOut ≤ 31 := ho.cores.main.2
  have hm' : P.nMain ≤ 31 := hm
  have hP : PublicCosts (T.LL L) (T.EL L) _ _ _ := ⟨ho.last.reply, ho.last.again, ho.last.verdict⟩
  refine ⟨(spends_extend ((retell T.W).thrifty (thinSimOf_thrifty κ n _) (w := wTag) (fun q s => ?_)
    fun _ _ _ => afterTag_free T ..) (by norm_num) hC hP (by omega) (by norm_num) (by omega) k).onStr,
    (·.1.1.isSome), ?_, ?_⟩
  · have r : Reading E ρ 0 (fun _ => 0) (fun _ => 0) 0 0 0 :=
      ⟨fun _ => Cost.zero _, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ => Cost.zero _,
        fun _ _ _ => .inl (Cost.zero _)⟩
    have e : wL 0 1 1 (fun _ => 0) κ n = wSpent (RB Bytes Block) :=
      funext (by rintro ((_ | _) | _ | _) <;> rfl)
    refine Cost.mono_weight (fun x => (congrFun e x).ge) (cost_run (y := 1) (o := 1) r κ n s _
      ((Cost.ask _).mono ?_))
    rcases q with _ | ((_ | _ | _ | _ | _ | _) | _) | _ <;> exact le_rfl
  · have p := thinSim_priced (Pt := Pt) (hT := hT) (d := d) (a := 1) (y := 1) (o := 1) (v := fun _ => 1)
      (cv := 2 * cr) (k := 2 ^ 42) ⟨z.read, z.ht, z.hc, fun _ _ _ => ((z.verify ..).smul 2).mono_weight
        fun q => by have := z.pos (.inl (.inr (.inl q))); omega, z.aux⟩ κ n l.key
    have e : wL 1 1 1 (fun _ => 1) κ n = fun _ => 1 := funext (by rintro ((_ | _) | _ | _) <;> rfl)
    rw [e] at p
    have t : ∀ {β} {c : Comp (TQ C N) (TR C N) β} {m m'}, c.QBound m →
        c.Cost (Sum.elim (fun _ => 1) sz) m' →
        c.Cost (fun q => pSim P 1 1 (fun _ => 1) sz 65 (2 * cr) cr (2 ^ 42) (.inl q)) (m' + 67 * m) :=
      fun h h' => (h'.add (h.smul 67)).mono_weight (by rintro (_ | q) <;> simp [pSim])
    have tag : ∀ r x m w, (afterTag T.W r x m w).Cost
        (fun q => pSim P 1 1 (fun _ => 1) sz 65 (2 * cr) cr (2 ^ 42) (.inl q)) 132 := fun r x m w => by
      unfold afterTag; split
      · refine Cost.map (Cost.liftR ((Cost.ask _).mono ?_)) _
        exact Nat.add_le_add_right (z.ht ..) 67
      · exact .pure ..
    have rq : ∀ i x ls c s, ((T.SL L).slimRequest (T.XL L) (T.EL L) i x ls c s).Cost
        (fun q => pSim P 1 1 (fun _ => 1) sz 65 (2 * cr) cr (2 ^ 42) (.inl q)) (2 ^ 46 + 2 ^ 44) :=
      fun i x ls c s => by
        refine (t (hC.validate ..) (l.validate ..)).bind' (m := 2 ^ 46 + 2 ^ 43 + 2 ^ 42) ?_ (by omega)
        rintro ⟨_, _ | ck⟩
        · exact .pure ..
        refine (t (hC.start ..) (l.start ..)).bind' (m := 2 ^ 20) ?_ (by omega)
        rintro ⟨_, _ | ⟨req, st⟩⟩
        · exact .pure ..
        exact (t (hP.reply _) (l.reply _)).bind' (m := 0) (fun _ => .pure ..) (by omega)
    refine (works_retell (e := 2 ^ 33) (t := 65) (g := 2 ^ 46 + 2 ^ 45) (retell T.W) p
      (fun _ _ _ => tag ..) ⟨fun i x ls c s => ?_,
      fun _ _ _ _ _ => (rq ..).mono (by omega),
      fun _ _ => (t (hC.finish ..) (l.finish ..)).mono (by omega),
      fun _ _ _ _ => (t (hP.again ..) (l.again ..)).mono (by omega), fun _ _ _ _ _ => ?_⟩
      start_capL le_rfl (fun q h => ?_) (fun _ _ _ => le_rfl) k).onStr (by omega) fun _ => le_rfl
    · refine (rq ..).bind' (m := 2 ^ 44) ?_ (by omega)
      rintro ⟨⟨_, _ | ⟨req, st, resp⟩⟩, s⟩
      · exact .pure ..
      refine (t (hP.again ..) (l.again ..)).bind' (m := 2 ^ 43) ?_ (by omega)
      rintro ⟨_, _ | resp⟩
      · exact .pure ..
      exact (t (hC.finish ..) (l.finish ..)).bind' (m := 0) (fun _ => .pure ..) (by omega)
    · dsimp only [LL, Leak.lastT]; split_ifs
      exacts [((tag ..).map _).mono (by omega), .pure ..]
    · cases q <;> first | exact (h _ rfl).elim | (simp only [pSim]; omega)
  · intro v
    replace hρ := fun q => (hρ q).odd v
    have p : (thinSimOf T E ρ Pt hT d κ n (mkK L T)).Priced
        (wL 0 0 0 (fun b => if Used b then 0 else v b) κ n) (num(nonceBlocks + 2) * 0 + 9 * 0)
        (pSim P 0 0 (fun b => if Used b then 0 else v b) (fun _ => 0) 0 0 0 0) :=
      thinSim_priced ⟨hρ, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ => Cost.zero _,
        fun _ _ _ => .inl (Cost.zero _)⟩ κ n
        (Cost.subst (w := fun _ => 0) (cost_via₂ (z := fun _ => 0) hρ) (Cost.zero _))
    have e : wL 0 0 0 (fun b => if Used b then 0 else v b) κ n =
        Sum.elim (fun _ => 0) (Sum.elim (fun b => if Used b then 0 else v b) fun _ => 0) :=
      funext (by rintro ((_ | _) | _ | _) <;> rfl)
    rw [e] at p
    have f := freePublicL L T
    have t : ∀ {β} {c : Comp (TQ C N) (TR C N) β}, c.Cost Quantum.wStr 0 → c.Cost (fun q => pSim P 0 0
        (fun b => if Used b then 0 else v b) (fun _ => 0) 0 0 0 0 (.inl q)) 0 := fun h =>
      h.of_zero (by rintro (_ | _) e; exacts [absurd e one_ne_zero, rfl])
    have w := (works_retell (e := 0) (t := 0) (k := 0) (retell T.W) p
      (fun _ _ _ => t (free_afterTag T ..))
      ⟨fun _ _ _ _ _ => t (f.session ..),
      fun _ _ _ _ _ => t (f.request ..), fun _ _ => t (f.finish ..), fun _ _ _ _ => t (f.again ..),
      fun _ _ _ _ _ => t (f.verdict ..)⟩ start_capL le_rfl
      (fun q _ => by cases q <;> simp [pSim]) (fun _ _ _ => le_rfl) k).onStr (c' := 0)
        (h' := fun b => if Used b then 0 else v b) (by simp) fun _ => le_rfl
    rw [mul_zero] at w; exact w

end QPrfL
end Sylvanite.Final
