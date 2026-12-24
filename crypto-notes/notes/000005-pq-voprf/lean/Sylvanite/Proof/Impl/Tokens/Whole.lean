import Sylvanite.Proof.Impl.Tokens.WholeSwap
import Sylvanite.Proof.Impl.Tokens.ClientGate
import Sylvanite.Proof.Impl.Tokens.Gate
import Sylvanite.Proof.Impl.Tokens.Unlink
import Sylvanite.Proof.Math.Final.Average
/-!
Lemmas for unlinkability with nothing refused on the code's behalf: the gate on Load closes only after a forgery under
some key, and the free and the gated clients agree until the flag is up.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Wh
open Sylvanite.Tok Sylvanite.Tok.Whole Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak α ι : Type} (S : Scheme Q R Leak) {M : Model Q R}
  (mac : Tok.Bytes → Tok.Bytes → Comp Q R Tok.Bytes) (own : ℕ → ι) [DecidableEq ι] (keys : Keys ι) (k : Kind) (b : Bool)

/-! ### The gate on Load closes only after a forgery under some key -/

theorem bis_fill (v : Shown) (j q w s sl) : Bis (fun o o' => o = ((o'.1, w), s))
    (serve (S.clients ⊤) (wrap (tokenClients (M := M) (Leak := Leak) k ⊤ b) (v.fill (keyed mac (List.ofFn (keys j))) q) w) s)
    (serve (M := M) (holders mac keys) (v.fill (fun m => call (RG := Many ι) (j, m)) q) sl) := by
  cases q <;> simp only [Shown.fill] <;> try exact .pure rfl
  split
  · simp only [keyed, wrap_map, wrap_alone, serve_map, serve_alone, serve_call, holders, holder, hon_map, Functor.map_map]
    exact (Bis.refl _).map fun a b e => e ▸ rfl
  · simp only [keyed, wrap_map, wrap_alone, serve_map, serve_alone, serve_call, holders, holder, hon_map, Functor.map_map]
    exact (Bis.refl _).map fun a b e => e ▸ rfl
  · exact .pure rfl

theorem bis_games (A : M.Adv UQ (UQ.Ans Leak) α) (v w s sl) :
    Bis (fun o o' => o = (((o'.1.1, o'.1.2.1), o'.1.2.2.1), o'.1.2.2.2))
      (serve (S.clients ⊤) (wrap (tokenClients k ⊤ b) (wrap (sealings mac own keys) A v) w) s)
      (serve (holders mac keys) (wrap (Whole.relay S own k b) A (v, w, s)) sl) := by
  induction A generalizing v w s sl with
  | pure a => exact .pure rfl
  | sample p f ih => exact .sample p fun r => ih r ..
  | query q f ih =>
    rcases q with q | q
    · exact .query q fun r => ih r ..
    · change Bis _ (serve _ (wrap _ (wrap _ (call (RG := UQ.Ans Leak) q >>= f) v) w) s)
        (serve _ (wrap _ (call (RG := UQ.Ans Leak) q >>= f) _) sl)
      simp only [wrap_bind, serve_bind, wrap_call, sealings, Whole.relay, bind_assoc]
      refine (bis_fill S mac keys k b v.1 _ q w s sl).bind ?_
      rintro _ ⟨ev, sl'⟩ rfl
      simp only [serve_alone, bind_map_left]
      exact .same _ fun o => ih _ ..

/-- `u` has the messages of all holders, and notes a forgery only if one of them does. -/
def Merged (sl : ι → Sealed) (u : Sealed) : Prop :=
  (∀ j, (sl j).msgs ⊆ u.msgs) ∧ (u.forged = true → ∃ j, (sl j).forged = true)

theorem merged_call (j) (m : MacQ) {sl u} (h : Merged sl u) : Bis (fun o o' => o.1 = o'.1 ∧ Merged o.2 o'.2)
    (hon (M := M) (holders mac keys (j, m) sl)) (hon (M := M) (holder mac (List.ofFn (keys j)) m u)) := by
  have up : ∀ (x y : Sealed), x.msgs ⊆ y.msgs → u.msgs ⊆ y.msgs → ((sl j).forged = true → x.forged = true) →
      (y.forged = true → u.forged = true ∨ x.forged = true) → Merged (Function.update sl j x) y := fun x y a b c d => by
    refine ⟨fun i => ?_, fun e => ?_⟩
    · by_cases e : i = j
      · subst e; rwa [Function.update_self]
      · rw [Function.update_of_ne e]; exact fun _ x => b (h.1 i x)
    · rcases d e with e | e
      · obtain ⟨i, z⟩ := h.2 e
        by_cases q : i = j
        · subst q; exact ⟨i, by rw [Function.update_self]; exact c z⟩
        · exact ⟨i, by rwa [Function.update_of_ne q]⟩
      · exact ⟨j, by rwa [Function.update_self]⟩
  cases m <;> simp only [holders, holder, hon_map, Functor.map_map] <;> refine (Bis.refl _).map ?_ <;> rintro a _ rfl
  · exact ⟨rfl, up _ _ (List.cons_subset_cons _ (h.1 j)) (List.subset_cons_self ..) id .inl⟩
  · refine ⟨rfl, up _ _ (h.1 j) (fun _ => id) (fun x => by simp [x]) fun x => ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at x ⊢
    exact x.imp_right fun x => .inr ⟨x.1, fun y => x.2 (h.1 j y)⟩

theorem merged_fill (v : Shown) (j q) {sl u} (h : Merged sl u) : Bis (fun o o' => o.1 = o'.1 ∧ Merged o.2 o'.2)
    (serve (M := M) (holders mac keys) (v.fill (fun m => call (RG := Many ι) (j, m)) q) sl)
    (serve (M := M) (holder mac (List.ofFn (keys j))) (v.fill (fun m => call (RG := MacQ.Ans) m) q) u) := by
  cases q <;> simp only [Shown.fill] <;> try exact .pure ⟨rfl, h⟩
  split
  · simp only [serve_map, serve_call]
    exact (merged_call mac keys j _ h).map fun _ _ e => ⟨by rw [e.1], e.2⟩
  · simp only [serve_map, serve_call]
    exact (merged_call mac keys j _ h).map fun _ _ e => ⟨by rw [e.1], e.2⟩
  · exact .pure ⟨rfl, h⟩

theorem relay_inv (q s sl) (h : ∃ u, Gate.Inv ⊤ s.1.1 s.2.1 u ∧ Merged sl u) :
    (serve (M := M) (holders mac keys) (Whole.relay S own k b q s) sl).Always fun o =>
      ∃ u, Gate.Inv ⊤ o.1.2.1.1 o.1.2.2.1 u ∧ Merged o.2 u := by
  obtain ⟨u, h, m⟩ := h
  simp only [Whole.relay, serve_bind, serve_alone, bind_map_left]
  refine (always_of_bis (merged_fill mac keys s.1.1 _ q m) (Gate.fill_inv (Leak := Leak) mac _ ⊤ h q)).bind ?_
  rintro ⟨e, sl'⟩ ⟨⟨_, u'⟩, ⟨rfl, m'⟩, ho⟩
  exact (Gate.always_fst (Gate.clients_inv k ⊤ b ho.1 _ ho.2) _).bind fun _ x => ⟨u', x, m'⟩

variable [Fintype ι]

theorem gated_le (l) (A : M.Adv UQ (UQ.Ans Leak) Bool) :
    Pr (M.run (Gate.game S k ⊤ b (armed mac own l A))) (fun o => o.2.gated = true) ≤
      ∑ j, macAdv mac (forger S mac own l k b j A) := by
  refine le_trans ?_ (many_le mac _)
  have : armed mac own l A = Comp.coin (PMF.uniformOfFintype (Keys ι)) >>= fun keys =>
      Prod.fst <$> wrap (sealings mac own keys) (Gate.kept l false A) ([], []) := by
    simp only [← kept_sealings]; rfl
  simp only [this, Gate.game, wrap_bind, serve_bind, wrap_coin, serve_map, serve_coin, bind_map_left, map_bind,
    run_coin_bind, pr_bind_ex, wrap_map, Functor.map_map]
  refine ex_mono _ fun keys _ => ?_
  rw [((bis_games S mac own keys k b (Gate.kept l false A) ([], []) {} {} fun _ => {}).map
    (g := fun o => (o.1.1, o.1.2.2.1)) (Ψ := Eq) fun _ _ e => e ▸ rfl).eq, run_map', run_map', Privacy.Pr_map, Privacy.Pr_map]
  refine PMF.toOuterMeasure_mono _ fun o ⟨hb, ho⟩ => ?_
  simp only [Final.Model.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨s, -, p, hp, rfl⟩ := ho
  obtain ⟨u, i, m⟩ := (always_serve_wrap (fun s sl => ∃ u, Gate.Inv ⊤ s.1.1 s.2.1 u ∧ Merged sl u)
    (relay_inv S mac own keys k b) _ (([], []), {}, {}) (fun _ => {})
    ⟨{}, ⟨.nil, fun _ h => by simp at h, nofun⟩, fun _ => by simp, nofun⟩).run _ _ p hp
  exact m.2 ((i.gate hb).resolve_right (ENat.natCast_lt_top _).not_ge)

/-! ### The free and the gated clients agree until the flag is up -/

omit [Fintype ι] [DecidableEq ι]

theorem gated_perform (w o ev f a) (h : w.gated = true) :
    (perform (M := M) (Leak := Leak) ⊤ w o ev f a).Always fun x => x.2.2.1.gated = true := by
  cases a <;> simp only [perform]
  case Read => change _ = true; split <;> exact h
  case Swap => change _ = true; split; exact h; dsimp only; split <;> exact h
  case Random => split; exact h; exact Comp.Always.map _ fun _ => h
  case Validate =>
    exact (Comp.Always.triv _).bind fun ⟨l, r⟩ _ => by change _ = true; split <;> exact h
  case Load => exact (Comp.Always.triv _).bind fun ⟨l, r⟩ _ => by change _ = true; split <;> simp [h]
  case Blind => split; exact h; split; exact h; exact (Comp.Always.triv _).bind fun _ _ => h
  case Finalize => split; exact h; exact (Comp.Always.triv _).bind fun _ _ => by change _ = true; simp [h]
  all_goals exact h

theorem enter_keeps (w : World) (n o r) : (w.enter n o r).2.gated = w.gated ∧ (w.enter n o r).2.checked = w.checked := by
  unfold World.enter; split <;> exact ⟨rfl, rfl⟩

theorem gated_stays (q w) (h : w.gated = true) :
    (tokenClients (M := M) (Leak := Leak) k ⊤ b q w).Always fun x => x.2.gated = true := by
  cases q <;> simp only [tokenClients]
  case new => change _ = true; split; (split <;> exact h); exact h
  case start => change _ = true; split; exact (enter_keeps ..).1.trans h; exact h
  case step =>
    split
    · split
      · exact Gate.always_map (gated_perform _ _ _ _ _ h) fun ⟨_, _, _, _⟩ x => (enter_keeps ..).1.trans x
      · exact h
    · exact h
  case reveal => exact h
  case pair => change _ = true; split; (split <;> exact h); exact h

/-- The keys counted as validated are among those that `Scheme.clients` lets load. -/
def Known (w : World) (t : S.Clients) : Prop := ∀ r ∈ w.checked, r ∈ t.valid.map Prod.fst

variable {H : ∀ q, R q} {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
  (hv : ∀ pk r l ck, (l, some ck) ∈ ((S.validate pk (some r)).eval H).support → S.cref ck = r)

abbrev Agree {β σ} (w : β → World) (o o' : (β × S.Clients) × σ) : Prop :=
  (w o'.1.1).gated = true ∨ o = o' ∧ Known S (w o'.1.1) o'.1.2

theorem valid_grows (q t) : (S.clients ⊤ q t).Always fun o => t.valid ⊆ o.2.valid := by
  rcases q with (_ | _) | _ | _ <;> simp only [Scheme.clients]
  · exact (Comp.Always.triv _).bind fun _ _ => List.subset_append_left ..
  · split; exact fun _ => id; exact (Comp.Always.triv _).bind fun _ _ _ => id
  · split; exact (Comp.Always.triv _).bind fun _ _ _ => id; exact fun _ => id
  · split
    · split; exact fun _ => id; exact (Comp.Always.triv _).bind fun _ _ _ => id
    · exact fun _ => id

/-- A call on which both agree, followed by a step that validates nothing. -/
theorem agree_call {β} {g : β → World} (q : Cli (List Final.Bytes)) {w t} (h : Known S w t) (hq : free S q t = S.clients ⊤ q t)
    (f : q.Ans Leak → β) (hf : ∀ a, (g (f a)).checked = w.checked) (u) :
    Lift (Agree S g) 0 ((serve (M := M) (free S) (f <$> call q) t).run (M.at H e t₀).step u)
      ((serve (M := M) (S.clients ⊤) (f <$> call q) t).run (M.at H e t₀).step u) := by
  simp only [serve_map, serve_call, hq]
  refine Lift.refl _ fun o ho => .inr ⟨rfl, ?_⟩
  have := (Gate.always_map ((valid_grows S q t).subst _) (f := fun o => (f o.1, o.2))
    (P' := fun o => Known S (g o.1) o.2) fun a x r hr => List.map_subset _ x (h r (hf a.1 ▸ hr))).run _ _ o ho
  exact this

include hv in
theorem agree_valid {β} {g : β → World} (pk ref) {w t} (h : Known S w t) (f : List Leak × Option Final.Bytes → β)
    (hf : ∀ a, ∀ r ∈ (g (f a)).checked, r ∈ w.checked ∨ r = ref ∧ a.2.isSome) (u) :
    Lift (Agree S g) 0 ((serve (M := M) (free S) (f <$> call (Cli.load (.full pk (some ref)))) t).run (M.at H e t₀).step u)
      ((serve (M := M) (S.clients ⊤) (f <$> call (Cli.load (.full pk (some ref)))) t).run (M.at H e t₀).step u) := by
  simp only [serve_map, serve_call, free]
  refine Lift.refl _ fun o ho => .inr ⟨rfl, ?_⟩
  rw [Comp.run_map, at_hon H e t₀] at ho
  simp only [Scheme.clients, Comp.eval_bind, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at ho
  obtain ⟨_, ⟨_, ⟨⟨l, c⟩, m, z⟩, rfl⟩, rfl⟩ := ho
  obtain rfl := (PMF.mem_support_pure_iff ..).1 z
  intro r hr
  rcases hf _ r hr with x | ⟨rfl, x⟩
  · exact List.map_subset _ (List.subset_append_left ..) (h r x)
  · cases c with
    | none => cases x
    | some c => simp [hv _ _ _ _ m]

include hv in
theorem agree_perform {w t} (h : Known S w t) (o ev f a u) :
    Lift (Agree S fun x => x.2.2.1) 0 ((serve (M := M) (free S) (perform ⊤ w o ev f a) t).run (M.at H e t₀).step u)
      ((serve (M := M) (S.clients ⊤) (perform ⊤ w o ev f a) t).run (M.at H e t₀).step u) := by
  have plain : ∀ x : List Leak × machine.Event × World × Obj, x.2.2.1.checked = w.checked → Lift (Agree S fun x => x.2.2.1) 0
      ((serve (M := M) (free S) (pure x) t).run (M.at H e t₀).step u)
      ((serve (M := M) (S.clients ⊤) (pure x) t).run (M.at H e t₀).step u) := fun x hx =>
    Lift.pure (.inr ⟨rfl, fun r hr => h r (hx ▸ hr)⟩)
  cases a <;> simp only [perform]
  case Read => exact plain _ (by split <;> rfl)
  case Swap => exact plain _ (by split; rfl; dsimp only; split <;> rfl)
  case Random =>
    split
    · exact plain _ rfl
    simp only [serve_map, serve_coin, Functor.map_map]
    exact Lift.refl _ fun o ho => .inr ⟨rfl, (Comp.Always.map (P := fun o => Known S o.1.2.2.1 o.2) _ fun _ => h).run _ _ o ho⟩
  case Validate ref pk =>
    refine agree_valid S e t₀ hv _ _ h _ (fun a r hr => ?_) u
    split at hr
    · exact .inl hr
    · rename_i z
      exact (List.mem_cons.1 hr).symm.imp_right fun x => ⟨x, by cases q : a.2 <;> simp_all⟩
  case Load ref sh =>
    by_cases q : bytesV ref.val ∈ t.valid.map Prod.fst
    · exact agree_call S e t₀ (.load (.short _ _)) h (by simp only [free, Scheme.clients, q, not_true, if_false]) _
        (fun a => by split <;> rfl) u
    · refine Lift.of_forall fun _ _ o ho => .inl ((Gate.always_fst (P := fun x => x.2.2.1.gated = true)
        ((Comp.Always.triv _).bind fun ⟨l, r⟩ _ => ?_) t).run _ _ o ho)
      have : bytesV ref.val ∉ w.checked := fun x => q (h _ x)
      change _ = true; split <;> simp [this]
  case Blind =>
    split
    · exact plain _ rfl
    split
    · exact plain _ rfl
    · exact agree_call S e t₀ (.start ..) h rfl _ (fun a => rfl) u
  case Finalize =>
    split
    · exact plain _ rfl
    · exact agree_call S e t₀ (.finish ..) h rfl _ (fun a => rfl) u
  all_goals exact plain _ rfl

include hv in
theorem agree_clients (q) {w t} (h : Known S w t) (u) :
    Lift (Agree S Prod.snd) 0 ((serve (M := M) (free S) (tokenClients k ⊤ b q w) t).run (M.at H e t₀).step u)
      ((serve (M := M) (S.clients ⊤) (tokenClients k ⊤ b q w) t).run (M.at H e t₀).step u) := by
  have plain : ∀ x : q.Ans Leak × World, x.2.checked = w.checked → Lift (Agree S Prod.snd) 0
      ((serve (M := M) (free S) (pure x) t).run (M.at H e t₀).step u)
      ((serve (M := M) (S.clients ⊤) (pure x) t).run (M.at H e t₀).step u) := fun x hx =>
    Lift.pure (.inr ⟨rfl, fun r hr => h r (hx ▸ hr)⟩)
  cases q <;> simp only [tokenClients]
  case new => exact plain _ (by split; (split <;> rfl); rfl)
  case start => exact plain _ (by split; exact (enter_keeps ..).2; rfl)
  case step =>
    split
    · split
      · simp only [serve_map, Comp.run_map]
        refine Lift.map_iff ((agree_perform S e t₀ hv h _ _ _ _ u).mono ?_ le_rfl)
        rintro _ ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ (x | ⟨rfl, x⟩)
        · exact .inl ((enter_keeps ..).1.trans x)
        · exact .inr ⟨rfl, fun r hr => x r ((enter_keeps ..).2 ▸ hr)⟩
      · exact plain _ rfl
    · exact plain _ rfl
  case reveal => exact plain _ rfl
  case pair => exact plain _ (by split; (split <;> rfl); rfl)

include hv in
theorem agree_game (A : M.Adv UQ (UQ.Ans Leak) α) {w t} (h : Known S w t) (u) :
    Lift (Agree S Prod.snd) 0 ((serve (M := M) (free S) (wrap (tokenClients k ⊤ b) A w) t).run (M.at H e t₀).step u)
      ((serve (M := M) (S.clients ⊤) (wrap (tokenClients k ⊤ b) A w) t).run (M.at H e t₀).step u) := by
  induction A generalizing w t u with
  | pure a => exact Lift.pure (.inr ⟨rfl, h⟩)
  | sample p f ih => exact Lift.bind_same p fun r _ => ih r h u
  | query q f ih =>
    rcases q with q | q
    · exact Lift.bind_same ((M.at H e t₀).step q u) fun o _ => ih o.1 h o.2
    · rw [show Comp.query (.inr q) f = call (RG := UQ.Ans Leak) q >>= f from rfl]
      simp only [wrap_bind, wrap_call, serve_bind, Comp.run_bind]
      rw [← zero_add (0 : ℝ≥0∞)]
      refine (agree_clients S k b e t₀ hv q h u).bind ?_
      rintro x - y - (z | ⟨rfl, z⟩)
      · exact Lift.of_forall fun _ _ o ho => .inl ((always_serve_wrap (fun w _ => w.gated = true)
          (fun q s t i => Gate.always_fst (gated_stays k b q s i) t) _ _ _ z).run _ _ o ho)
      · exact ih _ z _

end Sylvanite.Impl.Tok.Wh
