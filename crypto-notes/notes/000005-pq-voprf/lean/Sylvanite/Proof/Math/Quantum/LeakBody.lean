import Sylvanite.Proof.Math.Quantum.LazyBody
import Sylvanite.Spec.Leak.RedKey
/-! Properties of programs that the wrappers of the leaking forger keep. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Seeding Bridge Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {M : Reg Bytes}
  (ok : ∀ {α : Type}, (C.seeding N).M α → Prop) (p₀ : Op (RB Bytes Block) M → ℕ) (v : Bytes → ℕ)

/-- A graded property that holds of operations, strings, calls and the typed programs `ok`. -/
structure Closed {G : Type} {RG : G → Type}
    (Φ : ∀ {α : Type}, (qromT β M).Adv G RG α → ℕ → Prop) : Prop where
  pure : ∀ {α} (a : α) n, Φ (Pure.pure a) n
  bind : ∀ {α γ} {c : (qromT β M).Adv G RG α} {g : α → (qromT β M).Adv G RG γ} {n m},
    Φ c n → (∀ a, Φ (g a) m) → Φ (c >>= g) (n + m)
  sample : ∀ {α δ} (p : PMF δ) {c : δ → (qromT β M).Adv G RG α} {n}, (∀ b, Φ (c b) n) →
    Φ (.sample p c) n
  op : ∀ o, Φ (Comp.ask (.inl (.inl o))) (p₀ o)
  str : ∀ b, Φ (Comp.ask (.inl (.inr (.inl b)))) (v b)
  own : ∀ {α} {c : (C.seeding N).M α}, ok c → Φ (alone (hon (liftR c))) 0
  ask : ∀ q, Φ (call q) 0

variable {ok p₀ v} {G G' σ : Type} {RG : G → Type} {RG' : G' → Type}
  {Φ : ∀ {α : Type}, (qromT β M).Adv G RG α → ℕ → Prop}

theorem Closed.map (h : Closed (β := β) @ok p₀ v @Φ) {α γ} {c : (qromT β M).Adv G RG α} {n} (hc : Φ c n)
    (g : α → γ) : Φ (g <$> c) n := h.bind (m := 0) hc fun _ => h.pure _ _

theorem Closed.bind0 (h : Closed (β := β) @ok p₀ v @Φ) {α γ} {c : (qromT β M).Adv G RG α}
    {g : α → (qromT β M).Adv G RG γ} {n} (hc : Φ c 0) (hg : ∀ a, Φ (g a) n) : Φ (c >>= g) n :=
  Nat.zero_add n ▸ h.bind hc hg

theorem Closed.under (h : Closed (β := β) @ok p₀ v @Φ)
    {w : ∀ q : G', σ → (qromT β M).Adv G RG (RG' q × σ)} (hw : ∀ q s, Φ (w q s) 0) :
    Closed (β := β) (RG := RG') @ok p₀ v fun c n => ∀ s, Φ (wrap w c s) n where
  pure _ _ _ := h.pure _ _
  bind hc hg s := by rw [wrap_bind]; exact h.bind (hc s) fun _ => hg _ _
  sample p _ _ hc s := h.sample p fun b => hc b s
  op o s := (congrArg (Φ · (p₀ o))
    (wrap_alone w (Comp.ask (Sum.inl o : (qromT β M).E ⊕ TQ C N)) s)).mpr (h.map (h.op o) _)
  str b s := (congrArg (Φ · (v b))
    (wrap_alone w (Comp.ask (Sum.inr (.inl b) : (qromT β M).E ⊕ TQ C N)) s)).mpr
    (h.map (h.str b) _)
  own hc s := by rw [wrap_alone]; exact h.map (h.own hc) _
  ask q s := by rw [wrap_call]; exact hw q s

variable {Leak : Type} {W : (C.suite N).Codec} {Y : Parties C N Leak}

variable (ok) in
/-- The programs of the servers are `ok`. -/
structure Parties.Ok (Y : Parties C N Leak) : Prop where
  keyGen : ∀ s {α} (d : _ → α) (e : _ → _ → _ → _ → α), ok (Y.keyGen s >>= fun
    | (l, some (a, k)) => extra (Z := C.seeding N) (.kid2 k.π) >>= fun x => pure (e l a k x)
    | (l, none) => pure (d l))
  blindEval : ∀ k t r, ok (Y.blindEval k t r)
  verify : ∀ k t x y, ok (Y.verify k t x y)
  upkeep : ∀ k b, ok (Y.upkeep k b)

theorem Closed.srv (h : Closed (β := β) @ok p₀ v @Φ) (y : Y.Ok @ok) (Good) {q : Srv}
    (hq : wOther q = 0) (s) : Φ (alone (hon ((typed W Y Good).fresh.servers q s))) 0 ∧
    ∀ src s, Φ (alone (hon ((typed W Y Good).fresh.newSeed src s))) 0 := by
  have bind : ∀ {α γ} {c : Comp (TQ C N) (TR C N) α} {g : α → Comp (TQ C N) (TR C N) γ},
      Φ (alone (hon c)) 0 → (∀ a, Φ (alone (hon (g a))) 0) → Φ (alone (hon (c >>= g))) 0 :=
    fun a b => by rw [Model.hon_bind, alone_bind]; exact h.bind0 a b
  have map : ∀ {α γ} {c : Comp (TQ C N) (TR C N) α} (g : α → γ),
      Φ (alone (hon c)) 0 → Φ (alone (hon (g <$> c))) 0 := fun g a => bind a fun _ => h.pure _ _
  have coin : ∀ {α} (p : PMF α), Φ (alone (hon (Comp.coin p))) 0 :=
    fun p => h.sample p fun _ => h.pure _ _
  have key : ∀ {γ} s i (d : γ) c, (∀ a b, Φ (alone (hon (c a b))) 0) →
      Φ (alone (hon ((typed W Y Good).fresh.onKey s i d c))) 0 := fun s i d c a => by
    unfold onKey; split
    exacts [map _ (a _ _), h.pure _ _]
  have seed : ∀ src s, Φ (alone (hon ((typed W Y Good).fresh.newSeed src s))) 0 := by
    rintro (_ | ⟨j, l⟩) s
    · exact map _ (coin _)
    simp only [newSeed]; split
    exacts [h.pure _ _, bind (coin _) fun _ => bind (coin _) fun _ => h.pure _ _]
  refine ⟨?_, seed⟩
  cases q with
  | key src =>
    refine bind (seed _ _) ?_
    rintro ⟨_ | sd, s'⟩
    · exact h.pure _ _
    refine bind ?_ fun _ => h.pure _ _
    simp only [Scheme.fresh, typed]; split
    · exact h.pure _ _
    rename_i s₀ _
    refine h.own ?_
    convert y.keyGen s₀ (·, none) fun l a k d => (l, some ((k, C.encSk s₀ a d k.kid), W.pk (k.pk, k.π)))
      using 2
    funext ⟨l, o⟩
    rcases o with _ | ⟨a, k⟩ <;> rfl
  | corrupt i => rw [Scheme.servers]; apply key; exact fun _ _ => h.pure _ _
  | upkeep i =>
    rw [Scheme.servers]; apply key; exact fun _ _ => map _ (map _ (h.own (y.upkeep ..)))
  | eval i t r => rw [Scheme.servers]; apply key; exact fun _ _ => map _ (h.own (y.blindEval ..))
  | check i t x y' => rw [Scheme.servers]; apply key; exact fun _ _ => map _ (h.own (y.verify ..))
  | _ => cases hq

theorem Closed.guessed {Φ : ∀ {α : Type}, (qromT β M).Adv One (fun q => q.srv.Ans Leak) α → ℕ → Prop}
    (h : Closed (β := β) @ok p₀ v @Φ) (y : Y.Ok @ok) (Good u) [NeZero u]
    {A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery} (hA : Calls A wOther 0) {n}
    (hn : Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr b) => v b | _ => 0) A n) (m) :
    Φ ((typed W Y Good).fresh.guess u (upA β.lower askStr A) m) n := by
  refine h.sample _ fun i => h.map ?_ _
  generalize (({}, false) : (typed W Y Good).fresh.Servers × Bool) = s
  induction hn generalizing s with
  | pure a n => exact h.pure _ _
  | sample p g n _ ih => exact h.sample _ fun b => ih b (hA.of_sample b) s
  | query x g n _ ih =>
    obtain ⟨h0, hk⟩ := Cost.of_query hA
    replace h0 := Nat.le_zero.1 h0
    rw [upA, subst_query, wrap_bind]
    refine h.bind ?_ fun o => ih _ ((hk _).mono (Nat.sub_le ..)) _
    rcases x with (o | b) | q
    · rw [wrap_alone]; exact h.map (h.op o) _
    · rw [wrap_alone]; exact h.map (h.str b) _
    · rw [wrap_call]
      have own := fun s => (h.srv (W := W) y Good (q := q) h0 s).1
      cases q <;> simp only [others] <;> first | (cases h0; done) | skip
      case corrupt => exact h.map (own _) _
      case key => split; exacts [h.map (own _) _, h.map ((h.srv (W := W) y Good h0 s.1).2 _ _) _]
      all_goals split; exacts [h.map (h.ask _) _, h.map (own _) _]

open Leak in
theorem Closed.tell {Φ : ∀ {α : Type}, (qromT β M).Adv One (fun q => q.srv.Ans ℕ) α → ℕ → Prop}
    (h : Closed (β := β) @ok p₀ v @Φ) {gen} {k : List ℕ × Option (Bytes × Bytes)}
    (hg : ∀ pk π, (k.2.bind fun k => Function.partialInv W.pk k.1) = some (pk, π) →
      ok ((C.seeding N).lift (gen pk π)))
    (hl : ∀ pk, ok ((C.seeding N).lift (loadShown pk)))
    (hc : ∀ kid t x y b, ok ((C.seeding N).lift (checkShown W kid t x y b)))
    {A : OneAdv (qromT β M) Shown} {n}
    (hA : ∀ {Ψ : ∀ {α : Type}, (qromT β M).Adv One (fun q => q.srv.Ans Shown) α → ℕ → Prop},
      Closed (β := β) @ok p₀ v @Ψ → ∀ m, Ψ (A m) n) : Φ (told W gen A k) n := by
  unfold Leak.told
  split
  swap; · exact h.pure _ _
  rename_i e _
  refine h.bind0 (h.own (hg _ _ e)) fun g => h.bind0 (h.own (hl _)) fun ld =>
    h.map (hA (h.under fun q u => ?_) _ _) _
  cases q
  exacts [h.map (h.ask _) _, h.bind0 (h.ask _) fun _ => h.map (h.own (hc ..)) _,
    h.map (h.ask _) _]

open Leak

/-- The leaking forger asks no string and makes no operation of its own. -/
theorem forgerL_strings (L : N.Shows) (kept Good t u)
    {A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery} (hA : Calls A wOther 0) {n}
    (h : Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr b) => v b | _ => 0) A n) (pk π) :
    Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (cache (M := qromT β M) W t
      (redKey L W kept (guessOne L W Good β u A)) pk π) n := by
  have up : ∀ {G RG α} {w : ((qromT β M).E ⊕ TQ C N) ⊕ G → ℕ} (c : (C.seeding N).M α),
      (∀ q, w (.inl (.inr (.inr q))) = 0) →
      (alone (hon (liftR c)) : (qromT β M).Adv G RG α).Cost w 0 := fun {_ _ _ w} c hw =>
    Cost.subst (w := fun x => w (.inl x)) (fun _ => Cost.ask _)
      (Cost.subst (w' := fun x => w (.inl x)) (w := fun q => w (.inl (.inr q))) (fun q => Cost.ask _)
        (Cost.liftR ((Cost.zero c).mono_weight fun q => (hw q).le)))
  have cl : Closed (β := β) (RG := fun q : One => q.srv.Ans ℕ) (fun _ => True) p₀ v fun c n =>
      Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) c n :=
    ⟨fun _ _ => .pure _ _, .bind, fun _ _ _ h => .sample _ _ _ h, fun _ => Cost.ask _,
      fun _ => Cost.ask _, fun _ => up _ fun _ => rfl, fun _ => Cost.ask _⟩
  refine .bind' (n := 0) (m := n) (up _ fun _ => rfl) (fun ck => .map
    (Cost.sim (fun x c => ?_) (cl.tell (fun _ _ _ => trivial) (fun _ => trivial)
      (fun _ _ _ _ _ => trivial) fun hΨ m => hΨ.guessed ⟨fun _ _ _ _ => trivial, fun _ _ _ => trivial,
        fun _ _ _ _ => trivial, fun _ _ => trivial⟩ Good _ hA h m) _) _) (by omega)
  rcases x with (o | b | q) | ⟨info, req⟩ | ⟨info, x, y⟩ | _
  iterate 3 exact (Cost.ask _).map _
  · simp only [cached]
    split
    swap; · exact .pure _ _
    split
    exacts [(up _ fun _ => rfl).map _, (Cost.ask _).map _]
  · simp only [cached]
    split
    exacts [(Cost.ask _).map _, .pure _ _]
  · exact .pure _ _

variable {E : (C.suite N).cl.Thin} {DT : Finset E.T} {hD : (carve β E).Dom M DT} {O : Bytes → Block}
  {Gs : (C.suite N).SymQ → (C.suite N).P.F} {k : (C.suite N).Pub}
  {ρ ρ' : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {F F' : ∀ q, (C.seeding N).R q} {okCl okPk} (z : ReadAlike E W okCl okPk F F')
  (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (F q))
  (hρ' : ∀ q, (liftR (ρ' q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (F' q))
include z hρ hρ'

theorem ReadAlike.forgerL {L : N.Shows} {kept} (y : (parties L W).Ok fun c => SameT E F F' c)
    (Good t u) {A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery} (hA : Calls A wOther 0) (pk) {π}
    (hπ : okPk π) (hW : Function.Injective W.pk)
    (hg : SameT E F F' ((C.seeding N).lift (own L kept pk π))) : SameA hD O Gs k ρ ρ'
      (cache W t (redKey L W kept (guessOne L W Good β u A)) pk π) := by
  refine ((z.expandKey pk hπ).adv hρ hρ').bind fun ck => .map ?_ _
  have c₀ : Closed (β := β) (RG := fun q : One => q.srv.Ans ℕ) (fun c => SameT E F F' c) 0 0
      fun c _ => ∀ s, SameA hD O Gs k ρ ρ' (wrap (Final.cached W ck (W.pk (pk, π))) c s) :=
    ⟨fun _ _ _ => .pure _, fun a b s => by rw [wrap_bind]; exact (a s).bind fun _ => b _ _,
      fun p _ _ a s => .sample p fun b => a b s,
      fun o s => (congrArg _ (wrap_alone _ (Comp.ask (Sum.inl o : (qromT β M).E ⊕ TQ C N)) s)).mpr
        ((SameA.op o).map _),
      fun b s => (congrArg _ (wrap_alone _ (Comp.ask (Sum.inr (.inl b) : (qromT β M).E ⊕ TQ C N)) s)).mpr
        ((SameA.str b).map _),
      fun a s => by rw [wrap_alone]; exact (a.adv hρ hρ').map _,
      fun q s => by rw [wrap_call]; exact z.cached hρ hρ' _ _ _ _⟩
  refine c₀.tell (n := 0) (fun pk' π' e => ?_) (fun _ => ?_) (fun _ _ _ _ _ => ?_)
    (fun hΨ m => hΨ.guessed y Good _ hA ((Cost.zero A).mono_weight ?_) m) _
  · obtain ⟨⟩ : (pk, π) = (pk', π') := hW (partialInv_eq e)
    exact hg
  · exact (congrArg _ (subst_map ..)).mpr ((z.hash (.expA _)).map _)
  · unfold checkShown; split
    · exact (congrArg _ (subst_map ..)).mpr ((z.hash (.ht ..)).map _)
    · exact .pure _
  · rintro ((_ | _) | _) <;> exact le_rfl

end Sylvanite.Final
