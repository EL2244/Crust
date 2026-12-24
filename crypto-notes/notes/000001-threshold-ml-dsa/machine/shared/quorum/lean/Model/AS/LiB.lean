import Model.AS.LiA
namespace E2E.AS.Li
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AR
open E2E.SKC (TP isR ext)
open E2E.SKC.Li (tieC TE bud_fail)
attribute [local irreducible] unifT
variable {K : Kem1} {α β : Type}

theorem sync_te {x y : SB K} {tb} (h : Sync x tb) (g : TE x.1 y.1) : Sync y tb := fun p => (g p).trans (h p)
theorem mono {T : M K α} {n m : Nat} (h : Lift T n) (e : n ≤ m) : Lift T m :=
  let ⟨T', a, b⟩ := h; ⟨T', fun x => (a x).mono e, b⟩
theorem ret (v : α) (n : Nat) : Lift (K := K) (.ret v) n :=
  ⟨fun x => .ret (v, x), fun _ => trivial, fun _ _ x s tb f g h H _ => by simp only [M.ret, run, E_pure]; exact H v x s tb h⟩
theorem fail (n : Nat) : Lift (K := K) (α := α) .fail n :=
  ⟨fun _ => Prog.fail, fun _ => bud_fail _ _, fun _ _ _ _ _ _ _ _ _ _ => by unfold M.fail; rw [E_run_fail, E_run_fail]; exact Rat.le_refl⟩
theorem bind {T : M K α} {k : α → M K β} {n m : Nat} (h : Lift T n) (hk : ∀ a, Lift (k a) m) : Lift (T.bind k) (n + m) := by
  obtain ⟨T', a, b⟩ := h
  obtain ⟨k', hk'⟩ := Classical.axiomOfChoice hk
  refine ⟨fun x => (T' x).bind fun r => k' r.1 r.2, fun x => (a x).bind fun r => (hk' r.1).1 r.2, fun σ st x s tb f g h H g0 => ?_⟩
  unfold M.bind
  rw [E_run_bind, E_run_bind]
  exact b σ st x s tb _ _ h (fun v y t tb' h' => (hk' v).2 σ st y t tb' f g h' H g0) fun _ => E_nonneg _ g0
theorem thn {T : M K α} {k : α → M K β} {m : Nat} (h : Lift T 0) (hk : ∀ a, Lift (k a) m) : Lift (T.bind k) m :=
  mono (bind h hk) (by omega)
theorem pt {T : M K α} {n : Nat} (h : ∀ x : SB K, ∃ T₀ : M K α, Lift T₀ n ∧ T x = T₀ x) : Lift T n := by
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice h
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice fun x => (hF x).1
  exact ⟨fun x => G x x, fun x => (hG x).1 x, fun σ st x s tb f g a H g0 => by rw [(hF x).2]; exact (hG x).2 σ st x s tb f g a H g0⟩
theorem get {k : ISt K → M K α} {n : Nat} (h : ∀ b, Lift (k b) n) : Lift (.get k) n := pt fun x => ⟨k x.1, h _, rfl⟩
theorem ite {p : Prop} [Decidable p] {T T' : M K α} {n : Nat} (h : Lift T n) (h' : Lift T' n) : Lift (if p then T else T') n := by
  split <;> assumption
theorem ask (q : SQ K) (F : SA K → Option α) (T : M K α)
    (e : ∀ x, T x = .ask q fun a => match F a with | some v => .ret (v, x) | none => Prog.fail) : Lift T 0 := by
  refine ⟨fun x => .ask (.inl q) fun a => match a with
      | .inl a => (match F a with | some v => .ret (v, x) | none => Prog.fail)
      | .inr _ => Prog.fail, fun x => ⟨Nat.le_refl _, fun a => ?_⟩, fun σ st x s tb f g h H g0 => ?_⟩
  · cases a with
    | inl a => dsimp only; split; trivial; exact bud_fail _ _
    | inr _ => exact bud_fail _ _
  · rw [e]; simp only [run, E_bind, ext, E_map]
    refine E_mono _ fun r => ?_
    split
    · simp only [run, E_pure]; exact H _ _ _ _ h
    · rw [E_run_fail, E_run_fail]; exact Rat.le_refl
theorem l_gam (k : GK K) : Lift (gam k) 0 :=
  ask (.gam k) (fun a => match a with | .big b => some b | _ => none) _ fun _ => congrArg _ (funext fun a => by cases a <;> rfl)
theorem l_free (k : GK K) : Lift (free k) 0 := ask (.free k) (fun _ => some ()) _ fun _ => rfl
theorem l_learn (k : GK K) (v : Big) : Lift (learn k v) 0 := ask (.learn k v) (fun _ => some ()) _ fun _ => rfl
theorem l_idlP (pl) (c : Cmd) : Lift (K := K) (idlP pl c) 0 :=
  ask (.idl pl c) (fun a => match a with | .ans a r => some (a, r) | _ => none) _ fun _ => congrArg _ (funext fun a => by cases a <;> rfl)
theorem l_idl (c : Cmd) : Lift (K := K) (idl c) 0 := thn (l_idlP _ _) fun _ => ret _ _
theorem l_idlMsg (pl) (c : Cmd) : Lift (K := K) (idlMsg pl c) 0 := thn (l_idlP _ _) fun _ => by split; exact ret _ _; exact fail _
theorem l_look (k : GK K) : Lift (look' k) 0 := ite (l_gam k) (thn (l_free k) fun _ => l_gam k)
theorem l_patch (n : KN K) (m : Inner) : Lift (patch n m) 0 :=
  ⟨fun x => .ret ((), ({ x.1 with pend := x.1.pend.map fun e => if e.sk = n then { e with m := m } else e }, x.2)), fun _ => trivial,
   fun _ _ x s tb f g h H _ => by simp only [patch, run, E_pure]; exact H _ _ s tb h⟩
theorem l_each {f : α → M K β} (h : ∀ a, Lift (f a) 0) : ∀ l, Lift (eachM f l) 0
  | [] => ret _ _
  | a :: l => thn (h a) fun _ => thn (l_each h l) fun _ => ret _ _
theorem l_coin {γ : Type} (d : Dist γ) {k : γ → M K α} {n : Nat} (h : ∀ b, Lift (k b) n) : Lift (fun x => .coin d fun b => k b x) n := by
  obtain ⟨k', hk⟩ := Classical.axiomOfChoice h
  refine ⟨fun x => .coin d fun b => k' b x, fun x b _ => (hk b).1 x, fun σ st x s tb f g a H g0 => ?_⟩
  simp only [run, E_bind]
  exact E_mono _ fun b => (hk b).2 σ st x s tb f g a H g0

variable (cd : Codec) (nk cm : Nat)
theorem l_same {q : BQ K} (hq : SKC.Li.isTie q = 0) : Lift (fun x => .coin (kst K cd nk cm x q) .ret) 0 := by
  refine ⟨fun x => .coin (kst K cd nk cm x q) .ret, fun _ _ _ => trivial, fun σ st x s tb f g a H _ => ?_⟩
  simp only [run, E_bind, E_pure]
  exact E_mono_supp fun r hr => H r.1 r.2 s tb (sync_te a (kst_keep hq hr))
theorem l_tie (p : TP) : Lift (fun x => .coin (kst K cd nk cm x (.ro (tieC p))) .ret) 1 := by
  refine ⟨fun x => .ask (.inr p) fun a => match a with
      | .inr b => (if (look x.1.ro (tieC p)).isSome then .ret (.big b, x) else if b.y ∈ x.1.seen then Prog.fail
          else .ret (.big b, ({ x.1 with ro := (tieC p, b) :: x.1.ro, seen := b.y :: x.1.seen }, x.2)))
      | .inl _ => Prog.fail, fun x => ⟨Nat.le_refl _, fun a => ?_⟩, fun σ st x s tb f g a H g0 => ?_⟩
  · cases a with
    | inl _ => exact bud_fail _ _
    | inr b =>
      dsimp only; split
      · trivial
      · split
        · exact bud_fail _ _
        · trivial
  · simp only [run, E_bind, E_pure, ext, E_map]
    rw [kst_tie]
    have e : look x.1.ro (tieC p) = look tb p := a p
    cases q : look tb p with
    | some b =>
      rw [e, q, E_lazy_some q]
      simp only [Option.isSome_some, if_true, run, E_pure]; exact H _ _ _ _ a
    | none =>
      rw [e, q, E_lazy_none q, show Dist.unif (univ Big) = unifT Big by unfold unifT; rfl]
      refine E_mono _ fun b => ?_
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      split
      · rw [E_run_fail]; exact Rat.le_refl
      · simp only [run, E_pure]
        refine H _ _ _ _ fun p' => ?_
        show look ((tieC p, b) :: x.1.ro) (tieC p') = look ((p, b) :: tb) p'
        by_cases c : p = p'
        · subst c; simp [look]
        · have : (tieC p : Call K) ≠ tieC p' := fun z => c (by
            obtain ⟨_, _, _⟩ := p; obtain ⟨_, _, _⟩ := p'; injection z with z; injection z with z1 z2 z3
            exact Prod.ext z1 (Prod.ext z2 z3))
          simp only [look, if_neg c, if_neg this]; exact a p'
theorem l_impl (sh) (q : BQ K) : Lift (fun x => locImpl cd nk cm sh x q) (SKC.Li.isTie q) := by
  by_cases t : SKC.Li.isTie q = 0
  case neg =>
    obtain ⟨y, sd, l, rfl⟩ : ∃ y sd l, q = .ro (.pub (.tie y sd l)) := by
      unfold SKC.Li.isTie at t; split at t
      · exact ⟨_, _, _, rfl⟩
      · exact absurd rfl t
    exact l_tie cd nk cm (y, sd, l)
  rw [t]
  have same := l_same cd nk cm t
  refine pt fun x => ?_
  unfold locImpl; split
  · exact ⟨_, thn (l_idl _) fun a => by split; exact ret _ _; exact fail _, rfl⟩
  · split
    · exact ⟨_, thn (l_look _) fun _ => ret _ _, rfl⟩
    · exact ⟨_, same, rfl⟩
  · split
    · exact ⟨_, thn (l_look _) fun _ => ret _ _, rfl⟩
    · exact ⟨_, same, rfl⟩
  · split
    · exact ⟨_, same, rfl⟩
    · exact ⟨_, thn (l_gam _) fun _ => ret _ _, rfl⟩
  · exact ⟨_, same, rfl⟩
def viaM {Q A : Type} (impl : SB K → Q → Prog (SQ K) (SA K) (A × SB K)) (T : Prog Q A α) : M K α := fun x => T.via impl x
theorem l_via {Q A : Type} {c : Q → Nat} {impl : SB K → Q → Prog (SQ K) (SA K) (A × SB K)} (hi : ∀ q, Lift (fun x => impl x q) (c q))
    {T : Prog Q A α} {n : Nat} (h : Budget c T n) : Lift (viaM impl T) n := by
  induction T generalizing n with
  | ret v => exact ret v n
  | coin d k ih =>
    have : ∀ b, Lift (if d.Supp b then viaM impl (k b) else .fail) n := fun b => by
      split
      · exact ih b (h b ‹_›)
      · exact fail _
    obtain ⟨T', a, H⟩ := l_coin d this
    refine ⟨T', a, fun τ st x s tb f g e1 e2 e3 => Rat.le_trans (le_of_eq' ?_) (H τ st x s tb f g e1 e2 e3)⟩
    simp only [viaM, via, run, E_bind]
    exact E_congr_supp fun b hb => by rw [if_pos hb]; rfl
  | ask q k ih =>
    have h1 := h.1
    exact mono (bind (k := fun a => viaM impl (k a)) (hi q) fun a => ih a (h.2 a)) (by omega)
theorem l_loc (σ : Sh K) {T : BP K α} {n : Nat} (h : Budget SKC.Li.isTie T n) : Lift (loc cd nk cm σ T) n := l_via (l_impl cd nk cm σ.shown) h
theorem l_set (a : α) (L : AK.LSt K) : Lift (fun y => .ret (a, setL y L)) 0 :=
  ⟨fun y => .ret (a, setL y L), fun _ => trivial, fun _ _ x s tb f g h H _ => by simp only [run, E_pure]; exact H _ _ s tb h⟩
theorem l_locX (q : AK.BQX K) : Lift (fun x => locX cd nk cm x q) (tieX q) := by
  have same : tieX q = 0 → Lift (fun x => .coin (kx (boxI cd true) nk cm x q) .ret) 0 := fun hq => by
    refine ⟨fun x => .coin (kx (boxI cd true) nk cm x q) .ret, fun _ _ _ => trivial, fun σ st x s tb f g a H _ => ?_⟩
    simp only [run, E_bind, E_pure]
    exact E_mono_supp fun r hr => H r.1 r.2 s tb (sync_te a (kx_keep hq hr))
  cases q with
  | q y => exact bind (m := 0) (k := fun a => .ret (AK.BAX.a a)) (l_impl cd nk cm [] y) fun _ => ret _ _
  | _ => exact same rfl
theorem l_onX {T : AK.LSt K → AK.XP K (AK.BAA K × AK.LSt K)} {n : Nat} (h : ∀ L, Budget tieX (T L) n) : Lift (onX cd nk cm T) n :=
  pt fun x => ⟨_, bind (m := 0) (l_via (l_locX cd nk cm) (h x.2.L)) fun r => l_set r.1 r.2, rfl⟩

end E2E.AS.Li
