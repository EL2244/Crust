import Gyre.Records.Quantum.Proof.SplitFresh
/-! # From the real parties to parties on drawn nonces and a table of keys -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open Gyre.Keyed (abs_inv drawn_late)
open Gyre.Keyed.Typed.Lifted (Route split_off spot_left)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β X : Type} {Y : X → Type}

theorem map_point {p p' : PMF α} (f : α → β) (r : β) (h : ∀ a, f a = r → p a = p' a) : p.map f r = p'.map f r := by
  simp only [PMF.map_apply]
  exact tsum_congr fun a => by split; exacts [h a (Eq.symm ‹_›), rfl]
/-- The listed members have distinct numbers, each with a place in a row of keys. -/
def Numbered (x : Proc p π) (M : Hellos p π) : Prop :=
  (∀ l, (M l).isSome → x.num l ≤ p.T) ∧ ∀ l l', (M l).isSome → (M l').isSome → x.num l = x.num l' → l = l'
def site (x : Proc p π) (sid : Digest) : Site := (sid, x.duty.who.com.point x.party)
/-- The keys of a dealing, from a table of rows at an address that has not dealt. -/
def keyFrom (row : Site → Prog X Y (Row p)) (D : List Address) (x : Proc p π) (sid : Digest) (M : Hellos p π) : Prog X Y (Pair p) :=
  if (sid, x.num x.party) ∈ D ∨ ¬ Numbered x M then sample (unif _) else do
    let k ← nth <$> row (site x sid)
    let (spare, coins) ← sample (unif ((Party p → Key) × (Party p → Key)))
    pure (fun l => if (M l).isSome then k (x.num l) else spare l, coins)
theorem via_keyFrom {X' : Type} {Y' : X' → Type} (f : (x : X) → Prog X' Y' (Y x)) (row D) (x : Proc p π) (sid M) :
    (keyFrom row D x sid M).via f = keyFrom (fun a => (row a).via f) D x sid M := by
  simp only [keyFrom, via_ite, via_bind, via_map, via_sample, via_pure]
theorem merge_mean {x : Proc p π} {M : Hellos p π} (h : Numbered x M) (F : (Party p → Key) → ℝ≥0∞) :
    (mean (unif (Row p)) fun v => mean (unif (Party p → Key)) fun s => F fun l => if (M l).isSome then nth v (x.num l) else s l) =
      mean (unif (Party p → Key)) F := by
  let e (l : Party p) : Fin (p.T + 1) ⊕ Party p := if c : (M l).isSome then .inl ⟨x.num l, Nat.lt_succ_of_le (h.1 l c)⟩ else .inr l
  have he : Injective e := fun a b u => by
    simp only [e] at u
    split_ifs at u with c c'
    exacts [h.2 a b c c' (by simpa using u), Sum.inr.inj u]
  rw [← mean_unif_comp he F, ← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ Key).symm, mean_unif_prod]
  refine unif_any fun v => unif_any fun s => congrArg F (funext fun l => ?_)
  by_cases c : (M l).isSome <;> simp [e, c, nth, Nat.lt_succ_of_le, h.1 l]
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable [Inhabited π.kem.EK]

abbrev High (p : Setup) (π : Primitives) := Real p π × Tab (In.Out (p := p) (π := π))
def top (non : Src p π) : (x : In p π ⊕ Move p π) → High p π → PMF (Two In.Out (fun _ => Sent p π) x × High p π)
  | .inl (.nonce ..), u => .pure (0, u)
  | .inl x, u => (ro In.law x u.2).map fun r => (r.1, u.1, r.2)
  | .inr mv, u => (lawWith (step₁ z non) (moveP z enc mat Γ H E mv u.1.1) (u.1.2, u.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)
theorem under_top (non) : under (ro In.law) (hostD z enc mat Γ H E call non) = top z enc mat Γ H E non := by
  funext x u
  rcases x with x | mv
  · cases x <;> simp only [under, hostD, top, lawWith_map, lawWith_call, PMF.map_comp, lawWith_pure, PMF.pure_map] <;> rfl
  · simp only [under, hostD, top, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
theorem top_steady (non) (x) (u : High p π) : ∀ r ∈ (top z enc mat Γ H E non x u).support, u.1.1.procs.length ≤ r.2.1.1.procs.length := by
  intro r hr
  rcases x with x | mv
  · have : r.2.1 = u.1 := by
      cases x <;> first | (rw [(PMF.mem_support_pure_iff ..).1 hr]; done) | (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl)
    rw [this]
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases (fresh_given z (fresh_move z enc mat Γ H E mv u.1.1) _).2.2 non w hw with h | h <;> dsimp only at h ⊢ <;> omega
variable (𝒜 : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (φ : α × Real p π → ℝ≥0∞)
theorem hop₁ : mean (lawWith (top z enc mat Γ H E tabled) 𝒜 (.start, fun _ => none)) (fun r => φ (r.1, r.2.1)) =
    mean (lawWith (top z enc mat Γ H E sampled) 𝒜 (.start, fun _ => none)) fun r => φ (r.1, r.2.1) := by
  have e : erase (p := p) (π := π) (fun _ => none) = fun _ => none := by funext y; cases y <;> rfl
  refine (abs_inv (fun u : High p π => (u.1, erase u.2)) (Inv := fun u => ∀ m, u.1.1.procs.length ≤ m → ∀ i t e, u.2 (.nonce m i t e) = none)
    (fun x u hu => ?_) (fun x u hu r hr m hm i t e => ?_) 𝒜 (fun _ _ _ _ _ => rfl) fun r => φ (r.1, r.2.1)).trans (by rw [e])
  · rcases x with x | mv
    · cases x
      case nonce => exact PMF.pure_map _ _
      all_goals simp only [top]; rw [← ro_erase rfl, PMF.map_comp, PMF.map_comp]; rfl
    · simp only [top]
      rw [← (fresh_erase z (fresh_move z enc mat Γ H E mv u.1.1) (u.1.2, u.2) (.inr (hu _ le_rfl))).1, PMF.map_comp, PMF.map_comp]; rfl
  · rcases x with x | mv
    · cases x
      case nonce => rw [(PMF.mem_support_pure_iff ..).1 hr] at hm ⊢; exact hu m hm ..
      all_goals
        obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        show w.2 _ = _
        rw [(mem_ro _ hw).1, update_of_ne (by simp)]; exact hu m hm i t e
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a, b⟩ := (fresh_erase z (fresh_move z enc mat Γ H E mv u.1.1) (u.1.2, u.2) (.inr (hu _ le_rfl))).2 w hw
      dsimp only at hm ⊢
      by_cases hn : m = u.1.1.procs.length
      · subst hn
        rcases a with a | a
        · omega
        · exact (a.2 i t e).trans (hu _ le_rfl i t e)
      · exact (b m hn i t e).trans (hu m (by rcases a with a | a; omega; exact a.1 ▸ hm) i t e)
theorem hop₂ (u F) : mean (lawWith (top z enc mat Γ H E sampled) 𝒜 u) F =
    mean (unif (Fin p.procs → Digest)) fun ν => mean (lawWith (top z enc mat Γ H E (given ν)) 𝒜 u) F := by
  have same {ν ν' : Fin p.procs → Digest} {n} (h : ∀ hn : n < p.procs, ν ⟨n, hn⟩ = ν' ⟨n, hn⟩) : nth ν n = nth ν' n := by
    unfold nth; split; exacts [h _, rfl]
  refine drawn_late (fun ν => top z enc mat Γ H E (given ν)) (fun u => {n | n.val < u.1.1.procs.length}) _
    (fun ν x u r hr n hn => lt_of_lt_of_le hn (top_steady z enc mat Γ H E _ x u r hr)) (fun ν ν' x u h => ?_)
    (fun ν ν' x u r h => ?_) (fun x u => ?_) F 𝒜 u
  · rcases x with x | mv
    · cases x <;> rfl
    · exact congrArg (PMF.map _) (PMF.ext fun r => (fresh_given z (fresh_move z enc mat Γ H E mv u.1.1) _).1 ν ν' r
        (.inl (same fun hn => h _ (Nat.lt_irrefl _))))
  · rcases x with x | mv
    · cases x <;> rfl
    · refine map_point _ _ fun a ha => (fresh_given z (fresh_move z enc mat Γ H E mv u.1.1) _).1 ν ν' a (or_iff_not_imp_right.2 fun b => ?_)
      subst ha
      exact same fun hn => h _ (by have := not_not.1 b; show _ < a.1.2.procs.length; dsimp only; omega)
  · rcases x with x | mv
    · cases x <;> exact (PMF.bind_const _ _).symm
    · simp only [top]; rw [(fresh_given z (fresh_move z enc mat Γ H E mv u.1.1) _).2.1, PMF.map_bind]

/-! ## Keys -/
section
variable (rd : (x : In p π) → Prog (In p π) In.Out x.Out) (non : Src p π)
/-- The parties with the rows `K`, over one table. -/
def rowed (K : Site → Row p) := under (ro In.law) (hostOpen z enc mat Γ H E rd non (keyFrom fun a => pure (K a)))
/-- The places of the addresses that have dealt. -/
def SpentSites (u : (Real p π × Trace p π) × Tab (In.Out (p := p) (π := π))) : Set Site := {a | a.address ∈ u.1.2.1}
theorem open_grows {X : Type} {Y : X → Type} (rd non key) (x) (u : Real p π × Trace p π) : Leaves (fun r => u.2.1 ⊆ r.2.2.1)
    (hostOpen (X := X) (Y := Y) z enc mat Γ H E rd non key x u) := by
  rcases x with x | mv
  · cases x <;> first | exact List.Subset.refl _ | exact Gyre.Engine.leaves_bind_all _ fun _ => List.Subset.refl _
  rcases deal_cases mv u.1.1.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
  · simp only [hostOpen, moveG_deal _ _ _ _ _ _ _ _ _ hx]
    refine Gyre.Engine.leaves_bind_all _ fun r => ?_
    cases r.1 with
    | none => exact List.Subset.refl _
    | some y => exact Gyre.Engine.leaves_bind_all _ fun _ => Gyre.Engine.leaves_bind_all _ fun _ => List.subset_cons_self _ _
  · simp only [hostOpen, moveG_other _ _ _ _ _ _ _ _ _ hd]
    exact Gyre.Engine.leaves_bind_all _ fun _ => List.Subset.refl _
theorem rowed_keeps (K x u) : ∀ r ∈ (rowed z enc mat Γ H E rd non K x u).support, SpentSites u ⊆ SpentSites r.2 := fun r hr a ha => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_leaves (open_grows z enc mat Γ H E rd non _ x u.1) _ w hw ha
theorem rowed_reads (K K' x u r) (h : ∀ a ∈ SpentSites r.2, K a = K' a) :
    rowed z enc mat Γ H E rd non K x u r = rowed z enc mat Γ H E rd non K' x u r := by
  rcases x with x | mv
  · cases x <;> rfl
  refine map_point _ _ fun w hw => ?_
  subst hw
  rcases deal_cases mv u.1.1.1.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
  swap; · simp only [hostOpen, moveG_other _ _ _ _ _ _ _ _ _ hd]
  simp only [hostOpen, moveG_deal _ _ _ _ _ _ _ _ _ hx, lawWith_seq, PMF.bind_apply]
  refine tsum_congr fun r => congrArg _ ?_
  rcases r with ⟨⟨_ | y, b⟩, t⟩
  · rfl
  by_cases e : K (site x y.1) = K' (site x y.1)
  · simp only [Option.elim, keyFrom, e]
  have no (K : Site → Row p) : lawWith (ro In.law) (keyFrom (fun a => pure (K a)) u.1.2.1 x y.1 M >>= fun k =>
      (fun w => (w.1.1, ({ u.1.1.1 with procs := u.1.1.1.procs.set n w.1.2 }, w.2), (y.1, x.num x.party) :: u.1.2.1, u.1.2.2)) <$>
        (dealRest enc x M o y.1 y.2 k).serve (hand z rd non) b) t w = 0 := by
    by_contra m
    have := lawWith_leaves (P := fun r : Sent p π × Real p π × Trace p π => (y.1, x.num x.party) ∈ r.2.2.1)
      (Gyre.Engine.leaves_bind_all _ fun _ => Gyre.Engine.leaves_bind_all _ fun _ => List.mem_cons_self) t w ((PMF.mem_support_iff _ _).2 m)
    exact e (h _ this)
  exact (no K).trans (no K').symm
theorem hop₃ (u F) : mean (lawWith (under (ro In.law) (hostOpen z enc mat Γ H E rd non fun _ _ _ _ => sample (unif _))) 𝒜 u) F =
    mean (unif (Site → Row p)) fun K => mean (lawWith (rowed z enc mat Γ H E rd non K) 𝒜 u) F := by
  refine drawn_late (rowed z enc mat Γ H E rd non) SpentSites _ (rowed_keeps z enc mat Γ H E rd non) (fun K K' x u h => ?_)
    (rowed_reads z enc mat Γ H E rd non) (fun x u => ?_) F 𝒜 u
  · rcases x with x | mv
    · cases x <;> rfl
    have (x : Proc p π) (sid M) : keyFrom (X := In p π) (Y := In.Out) (fun a => pure (K a)) u.1.2.1 x sid M = keyFrom (fun a => pure (K' a)) u.1.2.1 x sid M := by
      unfold keyFrom; split
      · rfl
      · rename_i c; simp only [h (site x sid) fun a => c (.inl a)]
    simp only [rowed, under, hostOpen, moveG, this]
  · rcases x with x | mv
    · cases x <;> exact (PMF.bind_const _ _).symm
    simp only [rowed, under, hostOpen, ← PMF.map_bind]
    refine congrArg _ ?_
    rcases deal_cases mv u.1.1.1.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
    swap; · simp only [moveG_other _ _ _ _ _ _ _ _ _ hd]; exact (PMF.bind_const _ _).symm
    simp only [moveG_deal _ _ _ _ _ _ _ _ _ hx, lawWith_seq]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨⟨_ | y, b⟩, t⟩
    · exact (PMF.bind_const _ _).symm
    simp only [Option.elim, keyFrom]
    split
    · exact (PMF.bind_const _ _).symm
    · rename_i c
      refine ext_mean fun ψ => ?_
      rw [mean_bind, resample' (site x y.1)]
      simp only [mean_lawWith_sample_seq, pure_bind, map_pure, LawfulMonad.bind_assoc, update_self, mean_const, mean_unif_prod]
      rw [mean_comm, mean_congr _ fun v _ => mean_comm _ _ _, mean_comm (unif (Row p))]
      exact congrArg _ (funext fun coins => (merge_mean (not_not.1 fun a => c (.inr a)) _).symm)
end
/-- The parties on one table and a table of rows, with the nonces `ν`. -/
def onRows (ν : Fin p.procs → Digest) : One p π (α × Real p π × Trace p π) :=
  𝒜.serve (hostOpen z enc mat Γ H E (fun x => call (R := Two In.Out fun _ => Row p) (.inl x)) (fun n _ _ _ => pure (nth ν n))
    (keyFrom fun a => call (R := Two In.Out fun _ => Row p) (.inr a))) (.start, [], [])
def keys₀ : Route (Two (In.Out (p := p) (π := π)) fun _ : Site => Row p) (In.Out (p := p) (π := π)) fun _ : Site => Row p := fun y => ⟨y, id⟩
theorem onRows_via {X' : Type} {Y' : X' → Type} (ν) (f : (y : In p π ⊕ Site) → Prog X' Y' (Two In.Out (fun _ => Row p) y)) :
    (onRows z enc mat Γ H E 𝒜 ν).via f = 𝒜.serve (hostOpen z enc mat Γ H E (fun x => f (.inl x)) (fun n _ _ _ => pure (nth ν n))
      (keyFrom fun a => f (.inr a))) (.start, [], []) := by
  simp only [onRows, via_serve, via_hostOpen, via_call, via_pure, via_keyFrom]
theorem real_rows : mean (lazy In.law (𝒜.serve (realHost z enc mat Γ H E) .start) fun _ => none) φ =
    mean (unif (Fin p.procs → Digest)) fun ν => mean (lazy law₁ (onRows z enc mat Γ H E 𝒜 ν) fun _ => none) fun r => φ (r.1, r.2.1) := by
  rw [(Same.serve_host 𝒜 (real_same z enc mat Γ H E) _).lazy_eq, Gyre.Late.Chain.lazy_ro, mean_map, mean_lawWith_serve]
  erw [under_top z enc mat Γ H E tabled]
  rw [hop₁, hop₂]
  refine congrArg _ (funext fun ν => ?_)
  rw [← under_top, ← mean_lawWith_serve (ψ := fun r => φ r.1),
    ← serve_abs Prod.fst (open_abs z enc mat Γ H E call (given ν)) 𝒜 (.start, [], []), mean_lawWith_map, mean_lawWith_serve, hop₃,
    split_off law₁ In.law keys₀ (fun _ _ e => e) fun _ => PMF.map_id _]
  refine unif_any fun K => ?_
  rw [onRows_via, show (fun x : In p π => keys₀.read K (.inl x)) = call from funext fun x => spot_left K x, Gyre.Late.Chain.lazy_ro, mean_map,
    mean_lawWith_serve]
  rfl
end Gyre.Records.Typed.Lifted
