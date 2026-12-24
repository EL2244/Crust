import MoulinMajority.Model.Bytes.UniformKem
import MoulinMajority.Proof.UniformRelay.One
open MoulinMajority.ManyKeys MoulinMajority.OnBytes MoulinMajority.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.UniformRelay.Approved
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.ByteMove MoulinMajority.ByteMove.YCount MoulinMajority.OnBytes MoulinMajority.OnBytes.SolverCalls MoulinMajority.OnBytes.KemSolverCalls
open Common (Layer Nothing onBelow)
open Common.Hop (tools)
open Common.Hop.Made (reads_comp spends_up)
variable {I Q α I' Q' β Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem memo_kept (ν : (z : Z) → PMF (V z)) (p : Prog (Q' ⊕ Z) (Two R' V) β) : ∀ M T : Tab V, (∀ z v, M z = some v → T z = some v) →
    (Prod.fst <$> p.serve memo M).serve (keeps ν) T = p.serve (keeps ν) T := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q f ih => exact fun M T h => congrArg (Prog.draw q) (funext fun b => ih b M T h)
  | ask y f ih =>
    intro M T h
    rcases y with x | z
    · exact congrArg (Prog.ask x) (funext fun r => ih r M T h)
    have put {T' : Tab V} {v} (e : T' z = some v) (u : ∀ z v, T z = some v → T' z = some v) (y w) (g : update M z (some v) y = some w) :
        T' y = some w := by
      by_cases c : y = z
      · subst c; rw [update_self] at g; exact e.trans g
      · rw [update_of_ne c] at g; exact u _ _ (h _ _ g)
    change (Prod.fst <$> (memo (.inr z) M).bind _).serve _ T = (keeps ν (.inr z) T).bind _
    cases m : M z with
    | some v => simp only [memo, keeps, m, h z v m]; exact ih v M T h
    | none =>
      simp only [memo, m]
      change (keeps ν (.inr z) T).bind _ = _
      cases t : T z with
      | some v => simp only [keeps, t]; exact ih v _ T (put t fun _ _ e => e)
      | none =>
        simp only [keeps, t]
        refine congrArg (Prog.draw _) (funext fun v => ih v _ _ (put (by simp) fun y w e => ?_))
        have c : y ≠ z := fun c => by subst c; rw [t] at e; cases e
        simpa [c] using e
theorem sparing_run (L : Layer I R α I' R' β) (A) : (noRepeat L).run A = L.run A := by
  funext i
  have e (y : I × L.σ) (T) : ((A y.1).serve L.host y.2 >>= fun r => (noRepeat L).last r.1 r.2).serve (keeps L.ν) T =
      ((A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2).serve (keeps L.ν) T := by
    refine (Law.serve_bind ..).trans (Eq.trans ?_ (Law.serve_bind ..).symm)
    exact congrArg _ (funext fun r => memo_kept _ _ _ _ nofun)
  refine congrArg (Prod.fst <$> ·) ((Law.serve_bind ..).trans (Eq.trans ?_ (Law.serve_bind ..).symm))
  exact congrArg _ (funext fun r => e r.1 r.2)
theorem memo_calls (S : Finset Z) {o : Q' → Bool} {p : Prog (Q' ⊕ Z) (Two R' V) β} {n : ℕ}
    (h : Law.Calls (Sum.elim o fun z => decide (z ∉ S)) p n) (M : Tab V) :
    Law.Calls (Sum.elim o fun _ => true) (p.serve memo M) (n + (S.filter (M · = none)).card) := by
  induction p generalizing n M with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) M
  | ask y f ih =>
    rcases y with x | z
    · exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) M) (by have := h.1; simp at this ⊢; omega)⟩
    change Law.Calls _ ((memo (.inr z) M).bind _) _
    cases m : M z with
    | some v => simp only [memo, m]; exact Law.calls_mono (ih v (h.2 v) M) (Nat.add_le_add_right (Nat.sub_le ..) _)
    | none =>
      simp only [memo, m]
      have sub (v) : S.filter (update M z (some v) · = none) ⊆ (S.filter (M · = none)).erase z := fun y hy => by
        rw [Finset.mem_filter] at hy
        have c : y ≠ z := fun c => by subst c; simp at hy
        rw [update_of_ne c] at hy
        exact Finset.mem_erase.2 ⟨c, Finset.mem_filter.2 hy⟩
      have h1 := h.1
      by_cases c : z ∈ S
      · have e := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨c, m⟩ : z ∈ S.filter (M · = none))
        refine ⟨show 1 ≤ _ by omega, fun v => Law.calls_mono (ih v (h.2 v) _) ?_⟩
        have := Finset.card_le_card (sub v)
        simp [c]; omega
      · refine ⟨show 1 ≤ _ by simp [c] at h1; omega, fun v => Law.calls_mono (ih v (h.2 v) _) ?_⟩
        have := (Finset.card_le_card (sub v)).trans (Finset.card_erase_le)
        simp [c] at h1 ⊢; omega

theorem comp_draw {I₁ Q₁ α₁ γ : Type} {R₁ : Q₁ → Type} {L : Layer I R α I₁ R₁ α₁} {L' : Layer I₁ R₁ α₁ I' R' β} {a} {s : (L.comp L').σ}
    {q : PMF γ} {U} (e : L.last a s.1 = .draw q U) :
    (L.comp L').last a s = .draw q fun b => ((U b).serve (L'.inner L.V) s.2).bind fun r => right (L'.last r.1 r.2) := by
  show Prog.bind ((L.last a s.1).serve _ s.2) _ = _
  rw [e]; rfl
theorem sparing_last {γ : Type} {L : Layer I R α I' R' β} {a s} {q : PMF γ} {U} (e : L.last a s = .draw q U) (S : γ → Finset L.Z) {o n m}
    (h : ∀ b, Law.Calls (Sum.elim o fun z => decide (z ∉ S b)) (U b) n) (c : ∀ b, (S b).card ≤ m) :
    Law.Calls (Sum.elim o fun _ => true) ((noRepeat L).last a s) (n + m) := by
  refine Law.calls_map.2 ?_
  rw [e]
  exact fun b _ => Law.calls_mono (memo_calls (S b) (h b) _) (Nat.add_le_add_left ((Finset.card_filter_le ..).trans (c b)) _)

variable {G : Setup} (k : Kit G) (level : ℕ)
theorem ends_all {P : β → Prop} (h : ∀ a, P a) (p : Prog Q R β) : YCount.Ends P p := by
  induction p with
  | ret a => exact h a
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ih
theorem ends_then {γ : Type} {P : γ → Prop} (p : Prog Q R β) {f : β → Prog Q R γ} (h : ∀ a, YCount.Ends P (f a)) :
    YCount.Ends P (p.bind f) := ends_bind (ends_all h p)
theorem safe_pairs (x : SecretCall G) (s : Safe G) : YCount.Ends (fun r => r.2.pairs.length ≤ s.pairs.length + 1) (s.answer k false x) := by
  have le := Nat.le_succ s.pairs.length
  cases x
  case pair => exact ends_then _ fun _ => ends_then _ fun _ => ends_then _ fun _ => (List.length_append ..).le
  case enc h =>
    intro b _
    exact ends_then (Sum.elim (fun h => Safe.ringed (KemCall.enc h)) (fun _ => pure (some ([], []))) h) fun o => by cases o <;> exact le
  case wideMask => intro b _; exact ends_map (ends_all (fun _ => le) _)
  case outside => exact ends_then _ fun _ => ends_then _ fun _ => le
  case draws n x => simp only [Safe.answer]; cases x.input; exacts [le, ends_then _ fun _ => le]
  case refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [Safe.answer]; cases x.input; exacts [le, ends_then _ fun _ => le]
    · exact ends_then _ fun _ => le
  all_goals first | exact le | exact fun _ => le | exact fun _ _ => le | exact ends_then _ fun _ => le
theorem ends_serve {σ Q₁ : Type} {R₁ : Q₁ → Type} {P : β → Prop} {p : Prog Q R β} (h : YCount.Ends P p)
    (g : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)) (t : σ) : YCount.Ends (fun r => P r.1) (p.serve g t) := by
  induction p generalizing t with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb) t
  | ask x f ih => exact ends_then _ fun r => ih r.1 (h r.1) r.2
theorem low_grows : Grows ((safe k false).comp (toMany k)) Sec.isOra (Sum.elim (fun _ => false) fun _ => true)
    (fun j t => t.1.pairs.length ≤ j) 8 8 fun _ => 8 :=
  have st := safeMany_steps k
  ⟨fun i => (spends_ends (P' := fun y : _ × Safe G × _ => y.2.1.pairs.length ≤ 0) (st.first i) (ends_then _ fun _ => show ([] : List Bytes).length ≤ 0 from le_rfl)).imp fun _ _ e => e.2,
    fun x s j hx hs => (spends_ends (P' := fun y : _ × Safe G × _ => y.2.1.pairs.length ≤ s.1.pairs.length + 1) (st.host x s hx ⟨trivial, trivial⟩) (ends_map (ends_serve (safe_pairs k x s.1) _ s.2))).imp
      fun _ _ e => e.2.trans (Nat.succ_le_succ hs), fun a s _ _ => st.last a s ⟨trivial, trivial⟩, fun _ _ h => h.trans (Nat.le_succ _)⟩

def offV (y : List Bytes) : Vault G ⊕ Empty → Bool
  | .inl .look => false | .inl (.sec (.tag _ x) _) | .inl (.sec (.check _ x _) _) => decide (x ≠ y) | _ => true
def offS {Z : Type} (y : List Bytes) : SecretCall G ⊕ Z → Bool | .inl (.tag _ x) | .inl (.check _ x _) => decide (x ≠ y) | _ => true
def cell (y : List Bytes) (key : Bytes) : (kemBelow k level).Z := .inr (.inl (.prf key (label "echo") (encode y)))
def cells (y : List Bytes) (l : List Bytes) : Finset (kemBelow k level).Z := (([] :: l).map (cell k level y)).toFinset
theorem cell_mem (y) (l : List Bytes) (n : ℕ) : cell k level y (l.getD n []) ∈ cells k level y l := by
  refine List.mem_toFinset.2 (List.mem_map_of_mem ?_)
  rw [List.getD_eq_getElem?_getD]
  cases e : l[n]? with
  | none => exact List.mem_cons_self
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? e)
def pairs (w : Wires G) (u : Bytes) : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) Bool :=
  (·.any id) <$> ((w.stored ×ˢ w.stored).filter fun p => SameKey p.1 p.2).mapM fun p => do
    let τ ← askSec (.tag (p.1.2.2.2 p.2.1) [text "keyed", u]) rfl
    (!·) <$> askSec (.check (p.2.2.2.2 p.1.1) [text "keyed", u] τ) rfl
theorem pairs_calls (c : Vault G ⊕ Empty → Bool) (u) (ht : ∀ n h, c (.inl (.sec (.tag n [text "keyed", u]) h)) = false)
    (hc : ∀ n τ h, c (.inl (.sec (.check n [text "keyed", u] τ) h)) = false) (w : Wires G) : Law.Calls c (pairs w u) 0 :=
  Linking.Count.calls0_map _ (Linking.Count.calls0_mapM _ (fun _ => Linking.Count.calls0_bind (Linking.Count.calls0_ask (ht _ _)) fun _ => Linking.Count.calls0_map _ (Linking.Count.calls0_ask (hc _ _ _))) _)
def upper (o : Told' G) (s : (probed k level).σ) (f : Bool → Told' G × Bool) (u : Bytes) :=
  (f <$> pairs s.1 u).serve ((lowC (closing level)).inner Nothing) s.2 >>= fun r => right (V₀ := Nothing) ((lowC (closing level)).last r.1 r.2)
theorem upper_calls (o s f u) : Law.Calls (offS [text "keyed", u]) (upper k level o s f u) (2048 + s.2.2.2.reports.length) ∧
    Law.Calls (onBelow (!direct ·)) (upper k level o s f u) 0 := by
  have only : Law.Calls unprobed (f <$> pairs s.1 u) 0 := Law.calls_map.2 (pairs_calls _ u (fun _ _ => rfl) (fun _ _ _ => rfl) _)
  refine ⟨Law.calls_mono (Law.calls_bind.2 ((KemSolverCalls.serve_still ((lowC (closing level)).inner Nothing) _ unprobed (offV [text "keyed", u]) s.2
    (inner_still level _ _ s.2 (fun _ _ _ => le_rfl) fun _ _ _ _ => le_rfl) (d := 2048 + s.2.2.2.reports.length) only
    (Law.calls_map.2 (pairs_calls _ u (fun _ _ => by simp [offV]) (fun _ _ _ => by simp [offV]) _))).imp fun r m e => ?_)) (by omega),
    Law.calls_bind.2 ((KemSolverCalls.serve_still ((lowC (closing level)).inner Nothing) _ unprobed unprobed s.2
      (inner_still level _ _ s.2 (fun _ _ _ => le_rfl) fun _ _ _ _ => le_rfl) (d := 0) only only).imp
      fun _ _ _ => Law.calls_mono (calls_right (calls_right (Count.calls_side _ _))) (Nat.zero_le _))⟩
  exact Law.calls_mono (calls_true (low_last (p := closing level r.1 r.2.2.2) (Law.calls_map.2 (lost_all level r.1.1 r.2.2.2)) r.1 r.2))
    (by rw [e.1]; exact e.2)
theorem probed_draw (o : Told' G) (s : (probed k level).σ) :
    ∃ f, (probed k level).last o s = .draw (unif (Fin 64 → Fin 256)) fun b => upper k level o s f (List.ofFn b) := by
  obtain ⟨w, v, y, z⟩ := s
  obtain ⟨Y, e⟩ : ∃ Y, (lowC (closing level)).inner Nothing (.inl .look) (v, y, z) = .ret (Y, v, y, z) := ⟨_, rfl⟩
  refine ⟨fun b => (o, b || decide (¬ Matches w Y.2)), ?_⟩
  show Prog.bind (((lowC (closing level)).inner Nothing (.inl .look) (v, y, z)).bind _) _ = _
  rw [e]; rfl
theorem cells_card (y) (l : List Bytes) : (cells k level y l).card ≤ l.length + 1 := (List.toFinset_card_le _).trans (by simp)
theorem low_step (y) (S : Finset (kemBelow k level).Z) (t : ((safe k false).comp (toMany k)).σ)
    (hS : ∀ n, cell k level y (t.1.pairs.getD n []) ∈ S) (x) (hx : onBelow (!direct ·) x = false) :
    Law.Spends (Sum.elim (fun _ => false) fun x => decide (x ∉ S)) (((safe k false).comp (toMany k)).inner (probed k level).V x t)
      (offS y x).toNat fun r _ => r.2 = t := by
  rcases x with x | x
  · cases x with
    | ask g => exact ⟨Bool.toNat_le _, fun _ => rfl⟩
    | tag n x | check n x τ =>
      refine ⟨?_, fun _ => rfl⟩
      by_cases e : x = y
      · subst e; exact (congrArg Bool.toNat (decide_eq_false (not_not.2 (hS n)))).trans_le (Nat.zero_le _)
      · exact (Bool.toNat_le _).trans (by simp [offS, e])
    | _ => cases hx
  · exact ⟨Bool.toNat_le _, fun _ => rfl⟩
theorem lower_calls (o s f u) (t : ((safe k false).comp (toMany k)).σ) :
    Law.Calls (Sum.elim (fun _ => false) fun x => decide (x ∉ cells k level [text "keyed", u] t.1.pairs))
      (((upper k level o s f u).serve (((safe k false).comp (toMany k)).inner (probed k level).V) t).bind fun r =>
        right (((safe k false).comp (toMany k)).last r.1 r.2)) (2048 + s.2.2.2.reports.length) := by
  obtain ⟨u1, u2⟩ := upper_calls k level o s f u
  have := KemSolverCalls.serve_still _ _ _ _ t (low_step k level _ _ t (cell_mem k level _ _)) (d := 0) u2 u1
  exact Law.calls_bind.2 (this.imp fun _ _ _ => trivial)
attribute [local irreducible] Law.Calls upper cells in
theorem once_last (o : Told' G) (s : (kemBelow k level).σ) : Law.Calls (Sum.elim (fun _ => false) fun _ => true)
    ((noRepeat (kemBelow k level)).last o s) (2048 + s.1.2.2.2.reports.length + (s.2.1.pairs.length + 1)) :=
  let ⟨f, e⟩ := probed_draw k level o s.1
  sparing_last (comp_draw e) (fun b => cells k level [text "keyed", List.ofFn b] s.2.1.pairs)
    (fun b => lower_calls k level o s.1 f (List.ofFn b) s.2) fun _ => cells_card ..
attribute [local irreducible] Law.Calls in
theorem once_grows (hk : k.Ok) : ∃ Inv, Grows (noRepeat (kemBelow k level)) isOra (Sum.elim (fun _ => false) fun _ => true) Inv
    (8 + (0 * max 1 1 + 0 * 8)) (2 ^ 39 * max 1 1 + 2 ^ 30 * 8) fun j => 2049 + (2 ^ 19 + 2 ^ 30) * j := by
  have g := Grows.comp_of (L := probed k level) (Inv := Grown) (safeMany_profile k)
    ⟨probed_start k level _, probed_marks k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    ⟨probed_start k level _, probed_sent k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    (low_grows k) fun a s j h _ => below_last k level a s j h
  refine ⟨fun j s => Grown j s.1 ∧ s.2.1.pairs.length ≤ 0 + 2 ^ 30 * j, g.first, g.host, fun a s j h => ?_, g.up⟩
  have num {x y : ℕ} (u : x ≤ 2 ^ 19 * j) (v : y ≤ 0 + 2 ^ 30 * j) : 2048 + x + (y + 1) ≤ 2049 + (2 ^ 19 + 2 ^ 30) * j := by omega
  have := once_last k level a s
  exact Law.calls_mono this (num h.1.2.2.2 h.2)
theorem kemLinear : KemLinear := fun G k level n hk => by
  intro L
  obtain ⟨a1, I1, r1, s1, m1, -, -⟩ := leads_meeting k hk n 2 (α := OnBytes.Aim)
  obtain ⟨a2, I2, r2, s2, m2, -, -⟩ := leads_gate k 2
  obtain ⟨I3, g3⟩ := once_grows k level hk
  have r3 : (noRepeat (kemBelow k level)).Reads isOra (fun _ => false) (fun _ => ()) _ fun _ => 2 :=
    ⟨(below_reads k level).host, (below_reads k level).weigh⟩
  have r23 := reads_comp r2 r3
  have r := reads_comp r1 r23
  have g23 := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1 (.of_steps s2) (.of_steps m2) g3
  have g := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r23).1 (.of_steps s1) (.of_steps m1) g23
  refine ⟨fun A => ((kem_routine G k level n hk).1 A).trans ?_, ⟨fun _ x => _, fun _ => 2, rfl, ⟨r.host, fun _ => r.weigh ((), (), ())⟩,
    counted_of (fits := fun _ _ => True) g (fun _ _ _ => trivial) fun N => ?_⟩, kinds_comp none_kind (kinds_comp none_kind
      (show _ ∧ ∀ z, (kemBelow k level).V z ∈ kinds from kinds_comp (kinds_comp none_kind (kinds_comp none_kind ora_kind)) (kinds_comp flat_fun none_kind)))⟩
  · rw [tools.composes, tools.composes, tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (meeting k (coordinator n) OnBytes.Aim), tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (Approvals.approvalLayer k _), sparing_run]
  · simp only [id, max_self, show max 1 2 = 2 from rfl]
    omega
end MoulinMajority.UniformRelay.Approved
