import Sylvanite.Witness.Uc.Hide
import Sylvanite.Witness.Uc
import Sylvanite.Spec.Uc.JkxClaims
/-!
Fig. 3 of JKX18 as transcribed hides the inputs of any set of users whose outputs the environment does not see, whatever
the simulator and also after a compromise. A toy scheme whose request contains the input is far from it.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx.Witness
open Model
open Sylvanite.Comp hiding pure

def blank : User → User
  | .idle => .idle
  | .waiting _ => .waiting []
  | .record _ p => .record [] p

-- `H` holds the sub-sessions of the users whose outputs are hidden.
variable (H : ℕ → Bool)

/-- A hidden output shows that it arrived. -/
def mask : Out → Out
  | .eval n y => .eval n (if H n then [] else y)
  | o => o

/-- The sub-sessions of the adversary and of the other users. -/
def seen (k : ℕ × Bool) : Bool := k.2 || !H k.1

/-- The state without the inputs and outputs of the users in `H`. -/
def erase (s : State) : State :=
  { s with user := fun k => if seen H k then s.user k else blank (s.user k), out := s.out.map (mask H) }

theorem erase_erase (s : State) : erase H (erase H s) = erase H s := by
  simp only [erase, List.map_map]; congr 1
  · funext k; split_ifs; · rfl
    cases s.user k <;> rfl
  · congr 1; funext o; cases o <;> simp +contextual [mask]

theorem erase_update (s : State) (k v) :
    (fun j => if seen H j then Function.update s.user k v j else blank (Function.update s.user k v j)) =
      Function.update (erase H s).user k (if seen H k then v else blank v) := by
  funext j; by_cases c : j = k <;> simp [c, erase]

theorem erase_user (s : State) (k) : (erase H s).user k = if seen H k then s.user k else blank (s.user k) := rfl

theorem idle_erase (s : State) (k) : (erase H s).user k = .idle ↔ s.user k = .idle := by
  rw [erase_user]; cases seen H k <;> cases s.user _ <;> simp [blank]

theorem erase_evalBy (s : State) (k x) : erase H (s.evalBy k x) = (erase H s).evalBy k (if seen H k then x else []) := by
  unfold State.evalBy
  by_cases c : s.user k = .idle
  · rw [if_pos c, if_pos ((idle_erase ..).2 c), erase]; congr 1
    exact (erase_update H s _ _).trans (by cases seen H k <;> rfl)
  · rw [if_neg c, if_neg ((idle_erase ..).not.2 c)]

theorem erase_prefixU (s : State) (k p) : erase H (s.prefixU k p) = (erase H s).prefixU k p := by
  have hu : (erase H s).used = s.used := rfl
  unfold State.prefixU
  rw [erase_user, hu]
  cases e : seen H k <;> rcases s.user k with _ | x | _ <;> try rfl
  all_goals
    by_cases c : p ∈ s.used
    · simp [c, blank]
    · simp only [c, blank, if_true, if_false, Bool.false_eq_true]
      rw [erase]; congr 1
      · exact (erase_update H s _ _).trans (by rw [e]; rfl)
      · cases k.2 <;> simp [mask, erase]

theorem erase_prefixS (s : State) (k p) : erase H (s.prefixS k p) = (erase H s).prefixS k p := by
  have : (∃ n x, (erase H s).user (n, false) = .record x (some p)) = ∃ n x, s.user (n, false) = .record x (some p) := by
    refine propext (exists_congr fun n => ?_)
    rw [erase_user]; cases seen H _ <;> cases s.user _ <;> simp [blank]
  by_cases c : s.sender k ≠ .waiting
  · rw [State.prefixS, State.prefixS, if_pos c, if_pos (show (erase H s).sender k ≠ _ from c)]
  rw [State.prefixS, State.prefixS, if_neg c, if_neg (show ¬ (erase H s).sender k ≠ _ from c), erase]
  congr 1
  · by_cases g : ∃ n x, s.user (n, false) = .record x (some p)
    · simp only [if_pos g, if_pos (this ▸ g)]; rfl
    · simp only [if_neg g, if_neg (this ▸ g)]; rfl
  · funext u; simp only [erase_user]; split_ifs <;> cases s.user u <;> rfl
  · cases k.2 <;> simp [mask, erase]

theorem erase_rcv (s : State) (srv k i) : (erase H s).rcv srv k i =
    (s.rcv srv k i).map fun o => (if seen H k then o.1 else [], erase H o.2) := by
  have ht : (erase H s).tx = s.tx := rfl
  unfold State.rcv
  rw [erase_user, ht]
  cases seen H k <;> rcases s.user k with _ | _ | ⟨x, p⟩ <;> try rfl
  all_goals
    simp only [blank, if_true, if_false, Bool.false_eq_true]
    split_ifs <;> rfl

theorem bind_eq {α β γ : Type} {p p' : PMF α} {E : α → γ} {f f' : α → PMF β} (h : p.map E = p'.map E)
    (hf : ∀ a a', E a = E a' → f a = f' a') : p.bind f = p'.bind f' := by
  have : Nonempty α := p.support_nonempty.to_subtype.map Subtype.val
  have k : ∀ a, f a = f' (Function.invFun E (E a)) := fun a => hf _ _ (Function.invFun_eq ⟨a, rfl⟩).symm
  calc p.bind f = (p.map E).bind (f' ∘ Function.invFun E) := by rw [PMF.bind_map]; congr 1; funext a; exact k a
    _ = p'.bind f' := by rw [h, PMF.bind_map]; congr 1; funext a; exact (k a).symm.trans (hf a a rfl)

/-- An outcome with its state seen through `e`. -/
abbrev through {β σ τ : Type} (e : σ → σ) (o : (β × σ) × τ) : β × σ × τ := (o.1.1, e o.1.2, o.2)

theorem sim_through {G G' σ τ α : Type} {RG : G → Type} {RG' : G' → Type} {h : ∀ q, τ → PMF (RG' q × τ)}
    {k k' : ∀ q, σ → Comp G' RG' (RG q × σ)} {e : σ → σ}
    (step : ∀ q s s' u, e s = e s' → ((k q s).run h u).map (through e) = ((k' q s').run h u).map (through e))
    (c : Comp G RG α) {s s'} (hs : e s = e s') (u : τ) :
    ((c.sim k s).run h u).map (through e) = ((c.sim k' s').run h u).map (through e) := by
  induction c generalizing s s' u with
  | pure a => simp [PMF.pure_map, through, hs]
  | sample p k ih => simp only [sim_sample, run_sample, PMF.map_bind, ih _ hs]
  | query q k ih =>
    simp only [sim_query, run_bind, PMF.map_bind]
    refine bind_eq (step q s s' u hs) ?_
    rintro ⟨⟨a, t⟩, v⟩ ⟨⟨a', t'⟩, v'⟩ r
    simp only [through, Prod.mk.injEq] at r
    obtain ⟨rfl, r, rfl⟩ := r
    exact ih a r v

variable {Q O : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {W : World Q R O} {free : Q → Prop} {len : ℕ}
  (a : Amend) (srv : Idx) (X : Simulator W M Leak) {τ : Type}
  {h : ∀ q : W.M.E ⊕ (Q ⊕ Point), τ → PMF (SumR W.M.RE (SumR R fun _ => O) q × τ)}
  {F : Point → O} (hF : ∀ p t, h (.inr (.inr p)) t = PMF.pure (F p, t))
include hF

theorem act_erase (q : Act W) (s : State) (u : τ) :
    ((act a srv q s).run h u).map (through (erase H)) = ((act a srv q (erase H s)).run h u).map (through (erase H)) := by
  have hc : (erase H s).compromised = s.compromised := rfl
  rcases q with q | ⟨_, e⟩ | (⟨i, x⟩ | _ | _ | _ | _ | ⟨n, c, i⟩) <;> simp only [act, hc]
  · simp [PMF.map_comp, Function.comp_def, through, erase_erase]
  · simp only [run_map, PMF.map_comp, Function.comp_def, through, erase_erase]; rfl
  · split_ifs <;> simp [PMF.map_comp, PMF.pure_map, Function.comp_def, through, erase_erase]
  · simp [PMF.pure_map, through, erase_evalBy, erase_erase, seen]
  · simp [PMF.pure_map, through, erase_prefixU, erase_erase]
  · split_ifs
    · have : ∀ (s : State) k, erase H (s.sndrBy k) = (erase H s).sndrBy k := fun s k => by
        unfold State.sndrBy; exact apply_ite (erase H) ..
      simp [PMF.pure_map, through, this, erase_erase]
    · simp [PMF.pure_map, through, erase_erase]
  · simp [PMF.pure_map, through, erase_prefixS, erase_erase]
  · rw [erase_rcv]
    rcases s.rcv srv (n, c) i with _ | ⟨x, s'⟩
    · simp [PMF.pure_map, through, erase_erase]
    · have e := erase_erase H s'
      cases c <;> simp only [Option.map_some, run_map, run_read hF, PMF.pure_map, through, if_true, if_false,
        Bool.false_eq_true, e, seen, Bool.true_or]
      simp only [erase, State.mk.injEq] at e ⊢
      by_cases c : H n = true <;> simp [mask, e, c]

theorem sim_erase (q) {s s' : X.σ × State} (e : Prod.map id (erase H) s = Prod.map id (erase H) s') (u : τ) :
    ((sim a srv X q s).run h u).map (through (Prod.map id (erase H))) =
      ((sim a srv X q s').run h u).map (through (Prod.map id (erase H))) := by
  obtain ⟨t, s⟩ := s; obtain ⟨t', s'⟩ := s'
  obtain ⟨rfl, e'⟩ : t = t' ∧ erase H s = erase H s' := by simpa using e
  have := congrArg (PMF.map fun o => (o.1.1, (o.1.2, o.2.1), o.2.2)) (sim_through (k := act a srv) (k' := act a srv)
    (fun q s s' u e => by rw [act_erase H a srv hF q s, act_erase H a srv hF q s', e]) (X.step q t) e' u)
  simp only [sim, run_map, PMF.map_comp] at this ⊢
  exact this

omit hF
/-- User `n` of `H` gets the input `g n x` in place of `x`. -/
def rename (g : ℕ → Input len → Input len) : In len ⊕ Net → In len ⊕ Net
  | .inl (.eval n v x) => .inl (.eval n v (if H n then g n x else x))
  | m => m

def veiled (g : ℕ → Input len → Input len) : ∀ q : (M.E ⊕ Q) ⊕ Call free len,
    Env M free len Leak (SumR (SumR M.RE R) (Call.Ans R Leak) q)
  | .inr (.party (.eval n v x)) => Prod.map (·.map (mask H)) id <$> call (RG := Call.Ans R Leak) (.party (.eval n v (if H n then g n x else x)))
  | .inr (.party m) => Prod.map (·.map (mask H)) id <$> call (RG := Call.Ans R Leak) (.party m)
  | .inr (.adv m) => Prod.map (·.map (mask H)) id <$> call (RG := Call.Ans R Leak) (.adv m)
  | q => Comp.ask q

/-- The environment `Z` with other inputs for the users in `H` and without their outputs. -/
def veil {α} (g : ℕ → Input len → Input len) (Z : Env M free len Leak α) : Env M free len Leak α := Z.subst (veiled H g)

include hF in
theorem receive_erase (g g' : ℕ → Input len → Input len) (m) {s s' : X.σ × State}
    (e : Prod.map id (erase H) s = Prod.map id (erase H) s') (u : τ) :
    ((receive a srv X (rename H g m) s).run h u).map (through (Prod.map id (erase H))) =
      ((receive a srv X (rename H g' m) s').run h u).map (through (Prod.map id (erase H))) := by
  obtain ⟨t, s⟩ := s; obtain ⟨t', s'⟩ := s'
  obtain ⟨rfl, e'⟩ : t = t' ∧ erase H s = erase H s' := by simpa using e
  have i : s.inited = s'.inited := (congrArg State.inited e' :)
  have d : s.sender = s'.sender := (congrArg State.sender e' :)
  have same : ((Pure.pure ((([], []) : Msg Leak), t, s) : W.M.Prog _).run h u).map (through (Prod.map id (erase H))) =
      ((Pure.pure ((([], []) : Msg Leak), t, s') : W.M.Prog _).run h u).map (through (Prod.map id (erase H))) := by
    simp [PMF.pure_map, through, e']
  have up : ∀ f : State → State, (∀ s, erase H (f s) = f (erase H s)) →
      Prod.map id (erase H) (t, f s) = Prod.map id (erase H) (t, f s') := fun f hf => by simp [hf, e']
  rcases m with (_ | x | ⟨n, v, x⟩ | n) | (_ | _ | _ | _) <;> simp only [rename, receive]
  · rw [i]; split_ifs
    exacts [same, sim_erase H a srv X hF _ (up (fun s => { s with inited := true, tx := 0 }) fun _ => rfl) u]
  · rw [i]; split_ifs
    · exact same
    all_goals
      simp only [run_bind, PMF.map_bind]
      refine bind_eq (by first | exact sim_erase H a srv X hF _ e u | exact same) ?_
      rintro ⟨⟨m, t, s⟩, v⟩ ⟨⟨m', t', s'⟩, v'⟩ r
      simp only [through, Prod.mk.injEq, Prod.map, id] at r
      obtain ⟨rfl, ⟨rfl, r⟩, rfl⟩ := r
      simp only [run_map, run_read hF, PMF.pure_map, through, Prod.map, id]
      simp only [erase, State.mk.injEq] at r ⊢
      simp [r]
  · have : s.user (n, false) = .idle ↔ s'.user (n, false) = .idle := by rw [← idle_erase H, e', idle_erase]
    simp only [ne_eq, this]
    by_cases c : s'.user (n, false) = .idle <;> simp only [c, not_true, not_false_iff, if_true, if_false]
    exacts [sim_erase H a srv X hF _ (by by_cases c : H n = true <;> simp [erase_evalBy, e', seen, c]) u, same]
  · rw [i, d]; split_ifs
    exacts [same, sim_erase H a srv X hF _ (up (·.sndrBy (n, false)) fun s => by
      unfold State.sndrBy; exact apply_ite (erase H) ..) u]
  · by_cases c : (!s.inited) = true
    · rw [if_pos c, if_pos (i ▸ c)]; exact same
    · rw [if_neg c, if_neg (i ▸ c)]
      exact sim_erase H a srv X hF _ (up (fun s => { s with compromised := true }) fun _ => rfl) u
  all_goals exact sim_erase H a srv X hF _ e u

/-- **Inputs are hidden in Fig. 3**, for every simulator and every set of users whose outputs are not seen. -/
theorem ideal_veil {ok α} (hW : W.M.Pointwise ok) (g g' : ℕ → Input len → Input len) (Z : Env M free len Leak α) :
    ideal a srv X (veil H g Z) = ideal a srv X (veil H g' Z) := by
  refine hW.run_eq fun G _ τ e t => ?_
  rw [at_run, at_run, veil, veil, sim_subst, sim_subst]
  have hF : ∀ p t', (W.M.at G e t).step (.inr (.inr p)) t' = PMF.pure (G (.inr p), t') := fun _ _ => rfl
  have fl : ∀ m {s s' : X.σ × State}, Prod.map id (erase H) s = Prod.map id (erase H) s' → ∀ u,
      (((fun o => (Prod.map (·.map (mask H)) id o.1, o.2)) <$> flush <$> receive a srv X (rename H g m) s).run
        (W.M.at G e t).step u).map (through (Prod.map id (erase H))) =
      (((fun o => (Prod.map (·.map (mask H)) id o.1, o.2)) <$> flush <$> receive a srv X (rename H g' m) s').run
        (W.M.at G e t).step u).map (through (Prod.map id (erase H))) := fun m _ _ r u => by
    have := congrArg (PMF.map fun o => ((o.2.1.2.out, o.1), (o.2.1.1, { o.2.1.2 with out := [] }), o.2.2))
      (receive_erase H a srv X hF g g' m r u)
    simp only [run_map, PMF.map_comp] at this ⊢
    exact this
  have := congrArg (PMF.map Prod.fst) (sim_through (h := (W.M.at G e t).step) (e := Prod.map id (erase H))
    (k := fun q s => (veiled H g q).sim (step a srv X) s) (k' := fun q s => (veiled H g' q).sim (step a srv X) s) ?_ Z
    (s := (X.init, {})) (s' := (X.init, {})) rfl t)
  · simpa only [run_map, PMF.map_comp, Function.comp_def, through] using this
  rintro (q | q | (_ | _ | ⟨n, v, x⟩ | _) | m) s s' u r <;> simp only [veiled, call, sim_map, sim_ask, step]
  · exact sim_erase H a srv X hF _ r u
  · simp [PMF.map_comp, Function.comp_def, through, r]
  exacts [fl (.inl .init) r u, fl (.inl (.offline _)) r u, fl (.inl (.eval n v x)) r u, fl (.inl (.sndr _)) r u,
    by cases m <;> exact fl (.inr _) r u]

/-! ### A request that contains the input -/

/-- One session on `x`; does its request begin with `x`? -/
def look (x : Input len) : Env M free len Leak Bool := do
  let _ ← call (RG := Call.Ans R Leak) (.party (.eval 0 [] x))
  let r ← call (RG := Call.Ans R Leak) (.adv (.key 0 []))
  pure (r.2.2.any (x.1 <+: ·))

theorem leaky_look (x y : Input len) (tag shown) : real (Uc.Witness.leaky (Uc.Witness.toy Q R)) ⊤
    (Prod.fst <$> under id tag shown (veil (fun _ => true) (fun _ _ => y) (look (M := M) (free := free) x))) =
      M.run (.pure (decide (x.1 <+: y.1))) := by
  have : decide (x.1 <+: y.1) = [[y.1].flatten ++ []].any (x.1 <+: ·) := by simp
  rw [this]; rfl

/-- No simulator brings `leaky toy` close to Fig. 3 on both inputs. -/
theorem leaky_fails {ok} (hW : W.M.Pointwise ok) (X : Simulator W M Unit) {x y : Input len} (ne : x ≠ y) (tag shown) :
    1 ≤ ∑ z ∈ {x, y}, gap (real (Uc.Witness.leaky (Uc.Witness.toy Q R)) ⊤
      (Prod.fst <$> under id tag shown (veil (fun _ => true) (fun _ _ => z) (look (M := M) (free := free) x))) true)
      (ideal a srv X (veil (fun _ => true) (fun _ _ => z) (look (free := free) x)) true) := by
  have : ¬ x.1 <+: y.1 := fun h => ne (Subtype.ext (h.eq_of_length (x.2.trans y.2.symm)))
  rw [Finset.sum_pair ne, leaky_look, leaky_look, ideal_veil _ a srv X hW (fun _ _ => y) fun _ _ => x]
  simp only [this, List.prefix_rfl, decide_true, decide_false, gap]
  refine le_trans ?_ (add_le_add le_sup_left le_sup_right)
  simpa using le_tsub_add

end Sylvanite.Final.Uc.Jkx.Witness
