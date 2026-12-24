import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Uc.Data
import Sylvanite.Spec.Math.Uc.InstSuites
import Sylvanite.Proof.Math.Uc.BindLazy
/-! The simulator logs some strings of the reserved kind 0xbf, which it decodes by choice and which can be short. It never
reads them: its answers are the same if they are dropped from its log. -/
namespace Sylvanite.Witness.UcReserved
open Final Uc Model Nizk Bridge Hash
open Consts (proofBytes xTag_mem)
open _root_.Sylvanite.Comp hiding pure

theorem bind_alike {Q R α β γ} {c c' : Comp Q R α} {k : α → Comp Q R β} {g : α → α} {f : β → γ}
    (hc : g <$> c = g <$> c') (hk : ∀ a, f <$> k a = f <$> k (g a)) : f <$> (c >>= k) = f <$> (c' >>= k) := by
  have : ∀ c : Comp Q R α, f <$> (c >>= k) = (g <$> c) >>= fun a => f <$> k a := fun c => by
    rw [map_bind, bind_map_left]; exact congrArg _ (funext hk)
  rw [this, this, hc]

section Shape
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] {S : Scheme Q (fun _ => A) Leak}
  {X : S.ClientSim} (P : Shape S X O F) (out : Q → Bool)

/-- The log without the queries in `out`. -/
def cut (L : Log Q fun _ => A) : Log Q fun _ => A := L.filter fun e => !out e.1

theorem cut_cut (L : Log Q fun _ => A) : cut out (cut out L) = cut out L := by simp [cut]

theorem get_cut {q} (h : out q = false) (L : Log Q fun _ => A) : (cut out L).get q = L.get q := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨q', a⟩ := e
    unfold cut Log.get at *
    by_cases e : q = q'
    · subst e; simp [h]
    · rw [List.filter_cons]; split <;> simp [List.dlookup_cons_ne, e, ih]

theorem logged_cut {α} (c : Comp Q (fun _ => A) α) {L L'} (h : cut out L = cut out L') :
    Prod.map id (cut out) <$> P.logged c L = Prod.map id (cut out) <$> P.logged c L' := by
  induction c generalizing L L' with
  | pure a => exact congrArg (fun L => Comp.pure (a, L)) h
  | query q k ih =>
    refine congrArg (Comp.query q) (funext fun a => ih a ?_)
    cases o : out q
    · have : L.get q = L'.get q := by rw [← get_cut out o, h, get_cut out o]
      dsimp only; rw [this]; split
      · simpa [cut, o] using h
      · exact h
    · dsimp only; split <;> split <;> simpa [cut, o] using h
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b h)

variable (hr : ∀ L, P.resolve (cut out L) = P.resolve L) (hx : ∀ L, P.extract (cut out L) = P.extract L)
include hr hx

theorem keyFor_cut (keys ref L) : Prod.map id (cut out) <$> P.keyFor keys ref L =
    Prod.map id (cut out) <$> P.keyFor keys ref (cut out L) := by
  have e := fun L : P.L => (cut_cut out L).symm
  unfold Shape.keyFor; split
  · exact congrArg (fun L => Comp.pure (_, L)) (e L)
  have : Prod.map id (cut out) <$> P.foreign ref L = Prod.map id (cut out) <$> P.foreign ref (cut out L) := by
    unfold Shape.foreign; rw [hr]; split
    · exact congrArg (fun L => Comp.pure (_, L)) (e L)
    refine bind_alike (logged_cut P out _ (e L)) ?_
    rintro ⟨⟨_, _ | ck⟩, L⟩
    · exact congrArg (fun L => Comp.pure (_, L)) (e L)
    · dsimp only [Prod.map, id, Option.elim]; rw [hx]; exact logged_cut P out _ (e L)
  simpa only [Functor.map_map, Prod.map_map, Function.comp_id, Function.id_comp] using
    congrArg (Prod.map (none, ·) id <$> ·) this

variable [Fintype A] [Nonempty A] [Fintype O] [Nonempty O] (bytes : O → Bytes)

omit hr hx in
theorem lift_alike {α} {c c' : Comp Q (fun _ => A) α} {g : α → α} (h : g <$> c = g <$> c') :
    g <$> Shape.lift bytes c = g <$> Shape.lift bytes c' := by
  simp only [Shape.lift, alone, ← subst_map, h]

theorem step_cut (q s L) : Prod.map id (Prod.map id (cut out)) <$> (P.simulator bytes).step q (s, L) =
    Prod.map id (Prod.map id (cut out)) <$> (P.simulator bytes).step q (s, cut out L) := by
  have e := fun L : P.L => (cut_cut out L).symm
  rcases q with (e | q) | q
  · exact e.elim
  · refine bind_alike (lift_alike bytes (logged_cut P out _ (e L))) ?_
    rintro ⟨a, L⟩
    have stop := fun (s : P.State) (L : P.L) => congrArg (fun L => (Comp.pure (a, s, L) : Shape.Prog (Q := Q) (A := A) bytes (A × P.State × P.L))) (e L)
    dsimp only [Prod.map, id]; split
    · refine bind_alike (lift_alike bytes (keyFor_cut P out hr hx ..)) ?_
      rintro ⟨⟨i, _ | k⟩, L⟩
      · exact stop _ L
      simp only [Prod.map, id, map_bind]
      refine congrArg _ (funext ?_)
      rintro (_ | c)
      · exact stop _ L
      simp only [map_bind, map_pure, Prod.map, id, cut_cut]
    · exact stop _ L
  · simpa only [Functor.map_map, Shape.simulator, Prod.map, id] using
      congrArg ((fun o : (_ × P.State) × P.L => (o.1.1, o.1.2, o.2)) <$> ·) (lift_alike bytes (logged_cut P out (P.answer q s) (e L)))
end Shape

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

/-- Neither a hash of the key id nor a leaf or node with an index below 2^32. -/
def Stray : ZQ C c k → Prop
  | .inr (.kid0 ..) | .inr (.kid1 _) | .inr (.kid2 _) => False
  | .inl (.inr (.inr (.inl (.leaf j _)))) | .inl (.inr (.inr (.inl (.node j ..)))) => 2 ^ 32 ≤ j
  | _ => True

theorem kept_of {q : ZQ C c k} (n : ¬ Stray q) : kept q :=
  by_contra fun e => n (by unfold Stray; split <;> first | exact (e rfl).elim | trivial)

variable {T : Final.Setting C (proofs C.hashes c k)}

def reserved (b : Bytes) : Bool := kindOf b = 0xbf

theorem stray (s : Std T) {b y} (h : (T.β.dec b).map (·.1) = some y) (r : reserved b) : Stray y := by
  unfold Final.Setting.β at h
  rw [reserved, decide_eq_true_eq] at r
  rw [s.E] at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl := Bridge.dec_eq_some _ hx
  clear h hx
  have kd : ∀ {b j i}, j < 64 → i < 2 ^ 32 → wordAt b 0 = tag (C.dom 0x80 + j) i → kindOf b = 0x80 + j :=
    fun hj hi e => kindOf_eq T.fits.id (by omega) hi (e.trans (C.tag_dom 0x80 _ _))
  have xk : ∀ x, (C.xTag _ x).1 = 0 → kindOf (C.xEnc _ (proofBytes T.fits s.fits).w x) ≠ 0xbf := fun x e => by
    rw [kindOf_eq T.fits.id (by omega) (xTag_mem _ T.fits x).2 (C.wordAt_xEnc _ _ x), e]; decide
  obtain ⟨q, u⟩ := x
  by_contra n
  have e : kept q := kept_of n
  match q, u, r, n, e with
  | .inr (.kid0 a b), u, r, _, _ => exact xk ⟨.kid0 a b, u⟩ rfl r
  | .inr (.kid1 a), u, r, _, _ => exact xk ⟨.kid1 a, u⟩ rfl r
  | .inr (.kid2 a), u, r, _, _ => exact xk ⟨.kid2 a, u⟩ rfl r
  | .inl (.inr (.inr (.inl (.leaf i v)))), u, r, n, _ =>
    change kindOf (Option.getD (Wire.hashStr (C.pkCodec k).toWire (.leaf i v)) _) = _ at r
    have i32 : i < 2 ^ 32 := not_le.1 n
    rw [Wire.hashStr, if_pos i32] at r
    exact absurd ((kd (j := 2) (by omega) i32 (wordAt_zero ..)).symm.trans r) (by decide)
  | .inl (.inr (.inr (.inl (.node i a b)))), u, r, n, _ =>
    change kindOf (Option.getD (Wire.hashStr (C.pkCodec k).toWire (.node i a b)) _) = _ at r
    have i32 : i < 2 ^ 32 := not_le.1 n
    rw [Wire.hashStr, if_pos i32] at r
    exact absurd ((kd (j := 3) (by omega) i32 (wordAt_zero ..)).symm.trans r) (by decide)

theorem pre_cut (s : Std T) (L) {α} (d) (f : ZQ C c k → Option α) (hf : ∀ q, Stray q → f q = none) :
    (entries T.β (cut reserved L)).pre d f = (entries T.β L).pre d f := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold Entries.pre entries cut at *
    rw [List.filter_cons]
    cases h : T.β.dec e.1 with
    | none => split <;> simp [h, ih]
    | some x =>
      cases r : reserved e.1
      · simp [h, List.findSome?_cons, ih]
      · simp [h, List.findSome?_cons, ih, hf x.1 (stray s (by rw [h]; rfl) r)]

theorem leaf_cut (s : Std T) (L i) : ∀ n j d, (j + 1) * 2 ^ n ≤ 2 ^ 32 →
    (entries T.β (cut reserved L)).leaf i n j d = (entries T.β L).leaf i n j d
  | 0, j, d, h => pre_cut s L _ _ fun q hq => by
    split
    · exact if_neg (by simp only [Stray] at hq; omega)
    · rfl
  | n + 1, j, d, h => by
    have : 0 < 2 ^ n := by positivity
    rw [pow_succ] at h
    rw [Entries.leaf, Entries.leaf, pre_cut s L]
    · simp only [leaf_cut s L i n (2 * j + 1) _ (by nlinarith), leaf_cut s L i n (2 * j) _ (by nlinarith)]
    · intro q hq; split
      · exact if_neg (by simp only [Stray] at hq; nlinarith)
      · rfl

theorem resolve_cut (s : Std T) (L) : resolve T.W T.β (cut reserved L) = resolve T.W T.β L := by
  have : (entries T.β (cut reserved L)).key = (entries T.β L).key := funext fun kid => by
    unfold Entries.key
    rw [pre_cut s L]
    · congr 1; funext d; dsimp only
      rw [pre_cut s L, pre_cut s L] <;> intro q hq <;> split <;> first | rfl | exact hq.elim
    · intro q hq; split <;> first | rfl | exact hq.elim
  funext ref; rw [resolve, resolve, this]

theorem extract_cut (s : Std T) (L) : Uc.extract T.W T.β (cut reserved L) = Uc.extract T.W T.β L := by
  have h : (1 + 1) * 2 ^ k.logD ≤ 2 ^ 32 := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) s.lazyFits.pk.2.2; omega
  funext pk
  simp only [Uc.extract, Entries.extract, leaf_cut s L _ _ _ _ h]

theorem step_std (s : Std T) {setup} (q σ L) :
    Prod.map id (Prod.map id (cut reserved)) <$> (T.data setup).ucSim.step q (σ, L) =
      Prod.map id (Prod.map id (cut reserved)) <$> (T.data setup).ucSim.step q (σ, cut reserved L) :=
  step_cut (T.data setup).ucShape reserved (resolve_cut s)
    (fun L => funext₂ fun pk _ => congrArg (Comp.subst (lazyRead T.β)) (congrFun (extract_cut s L) pk)) _ q σ L

/-- In every suite, a step of the simulator of `uc` gives the same answer and the same state, strings of the reserved kind
apart, whether or not these strings are in its log. -/
theorem reserved_unread (s : SuiteId) (q σ L) :
    Prod.map id (Prod.map id (cut reserved)) <$> s.row.D.ucSim.step q (σ, L) =
      Prod.map id (Prod.map id (cut reserved)) <$> s.row.D.ucSim.step q (σ, cut reserved L) :=
  step_std (setup := (s.setup ·)) s.std q σ L

/-- The simulator does log strings of the reserved kind. -/
theorem reserved_logged (s : SuiteId) : ∃ b, reserved b ∧ s.row.D.ucShape.keep b := by
  refine ⟨s.setting.β.enc ⟨.inl (.inr (.inr (.inl (.node (2 ^ 32) 0 0)))), ()⟩, decide_eq_true ?_, ?_⟩
  · exact kindOf_eq s.setting.fits.id (by omega) (i := 0) (by omega) ((wordAt_zero ..).trans (s.C.tag_dom 0x80 63 0))
  · exact (congrArg (Option.any _) (s.setting.β.dec_enc _)).trans rfl

/-- It reads other entries: three hashes of the key id resolve a reference that the empty log does not. -/
theorem others_read (s : SuiteId) : ∃ L ref, s.row.D.ucShape.resolve L ref ≠ s.row.D.ucShape.resolve [] ref := by
  let β := s.setting.β
  refine ⟨[⟨β.enc ⟨.inr (.kid0 (0 : Digest) (0 : Digest)), ()⟩, 0⟩, ⟨β.enc ⟨.inr (.kid1 ⟨(0 : Digest), 0, 0, 0⟩), ()⟩, 0⟩,
    ⟨β.enc ⟨.inr (.kid2 ⟨0, [], 0, [], []⟩), ()⟩, 0⟩], kref s.C 0, ?_⟩
  change resolve _ β _ _ ≠ resolve _ β _ _
  have : digest 0 = 0 := rfl
  have inj : Function.Injective (kref s.C) := fun _ _ e => encD_injective (List.cons.inj e).2
  simp [resolve, Function.partialInv_left inj, entries, β.dec_enc, Entries.key, Entries.pre, this]
  exact nofun

end Sylvanite.Witness.UcReserved
