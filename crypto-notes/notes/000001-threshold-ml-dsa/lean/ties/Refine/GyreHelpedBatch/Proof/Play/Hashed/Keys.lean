import Refine.GyreHelpedBatch.Proof.Play.Hashed.KeysMid
import Refine.GyreHelpedBatch.Proof.Play.Hashed.KeysLaw
import Refine.GyreHelped.Proof.Oracle
/-! # The hidden keys are apart from the function until one is guessed -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Guess
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open MeasureTheory
open scoped ENNReal
variable {c : Scene} {α : Type}

/-! ## What a whole run uses -/
/-- The inputs under keys of honest parties at which the function was read. -/
def opened (U : Spot c → Prop) : Set Inp := {z | Shaped c z ∧ (U (.dig z) ∨ U (.mac z) ∨ U (.back z))}
variable (ω : Table c.p lock) (key : Keys c)
theorem run_blind {β : Type} (B : Prog (Query c) Query.Reply β) (st t) : Blind (serveT (step ω key) B st t) := by
  induction B generalizing st t with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b st t
  | ask q k ih => exact ((tame_step ω key q st).blind t).bind fun r => ih _ _ _
theorem run_path {β : Type} (B : Prog (Query c) Query.Reply β) {Q : ℕ} (hB : B.Calls Sum.isRight Q) (st) {t L} (n : Noted t L) :
    Path (serveT (step ω key) B st t) L fun y L' => Noted y.2 L' ∧ (opened (· ∈ L')).encard ≤ (opened (· ∈ L)).encard + Q := by
  induction B generalizing st t L Q with
  | ret a => exact ⟨n, le_self_add⟩
  | draw l k ih => exact fun b => ih b (hB b) st n
  | ask q k ih =>
    refine ((tame_step ω key q st).path n).bind fun r L' ⟨n', s⟩ => (ih _ (hB.2 r.1.1) _ n').mono fun y L'' ⟨n'', e⟩ => ⟨n'', e.trans ?_⟩
    have sub : opened (· ∈ L') ⊆ opened (· ∈ L) ∪ {z | inputOf q = some z} := fun z ⟨sh, h⟩ => by
      rcases h with h | h | h <;> rcases s _ h with u | u | u <;>
        first | exact absurd sh u | exact .inr u | exact .inl ⟨sh, .inl u⟩ | exact .inl ⟨sh, .inr (.inl u)⟩ | exact .inl ⟨sh, .inr (.inr u)⟩
    have one : {z | inputOf q = some z}.encard ≤ (Sum.isRight q).toNat := by
      rcases q with a | z
      · simp [inputOf]
      · simp only [inputOf, Option.some.injEq, Set.setOf_eq_eq_singleton', Set.encard_singleton, Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, le_refl]
    calc _ ≤ (opened (· ∈ L)).encard + (Sum.isRight q).toNat + (Q - (Sum.isRight q).toNat : ℕ) := by
          gcongr; exact (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans (by gcongr))
      _ = _ := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hB.1]
def plainly (p : Reads c α) : Prog (Spot c) Spot.V α := p.via fun (x : Use c) => call (R := Spot.V) x.1
theorem Path.support {p : Reads c α} {L Ψ} (h : Path p L Ψ) {T : Common.Tab Spot.V} (d : ∀ s, T s ≠ none → s ∈ L) :
    ∀ r ∈ (lawWith (ro Spot.law) (plainly p) T).support, ∃ L', Ψ r.1 L' ∧ ∀ s, r.2 s ≠ none → s ∈ L' := by
  induction p generalizing L T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨L, h, d⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) d r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih y.1 (h y.1) (fun s hs => ?_) r hb
    rw [(mem_ro _ hy).1] at hs
    by_cases e : s = x.1
    · exact e ▸ List.mem_cons_self
    · rw [update_of_ne e] at hs; exact List.mem_cons_of_mem _ (d s hs)

/-! ## Spots under drawn keys -/
theorem party_lt (x : Role c.p) : party c x < c.M + c.N + 1 := by
  rcases x with a | i
  · have : a.val < c.M := a.2
    show a.val < _; omega
  · have : i.val < c.N := i.2
    show ite _ _ _ < _; split_ifs <;> omega
def slotOf (r : Run c.p) (z : Inp) : Slot c := match pairOf c z with
  | some x => (r, ⟨min (party c x.1) (party c x.2), (min_le_left _ _).trans_lt (party_lt _)⟩, ⟨max (party c x.1) (party c x.2), max_lt (party_lt _) (party_lt _)⟩)
  | none => (r, 0, 0)
theorem seatOf_eq (r : Run c.p) (z : Inp) : seatOf r z = ((slotOf r z).1, (slotOf r z).2.1.val, (slotOf r z).2.2.val) := by
  unfold seatOf slotOf; cases pairOf c z <;> rfl
theorem slotOf_congr (r : Run c.p) {z z' : Inp} (h : pairOf c z = pairOf c z') : slotOf r z = slotOf r z' := by simp only [slotOf, h]
def rekeyed (κ : Slot c → Key32) (r : Run c.p) (z : Inp) : Inp := (z.1, ofFn (κ (slotOf r z)) :: z.2.tail)
theorem pairOf_key (z : Inp) (s : Bytes) (h : z.2 ≠ []) : pairOf c (z.1, s :: z.2.tail) = pairOf c z := by
  obtain ⟨l, _ | ⟨a, p⟩⟩ := z
  · exact absurd rfl h
  · simp only [pairOf, List.tail_cons, List.getD_cons_succ]
def first : (x : Use c) → Prog (Point ⊕ Slot c) (Both c) x.V
  | (.dig z, _) => call (R := Both c) (.inl (.dig z))
  | (.mac z, _) => call (R := Both c) (.inl (.mac z))
  | (.front z, _) => .ask (.inl (.val z)) fun v => .ret fun i => flat v i
  | (.back z, _) => call (R := Both c) (.inl (.val z))
  | (.hid r (.dig z), _) => .ask (.inr (slotOf r z)) fun s => call (R := Both c) (.inl (.dig (z.1, ofFn s :: z.2.tail)))
  | (.hid r (.mac z), _) => .ask (.inr (slotOf r z)) fun s => call (R := Both c) (.inl (.mac (z.1, ofFn s :: z.2.tail)))
  | (.hid r (.val z), _) => .ask (.inr (slotOf r z)) fun s => call (R := Both c) (.inl (.val (z.1, ofFn s :: z.2.tail)))
def image (κ : Slot c → Key32) : Spot c → Spot c
  | .hid r (.dig z) => .dig (rekeyed κ r z) | .hid r (.mac z) => .mac (rekeyed κ r z) | .hid r (.val z) => .back (rekeyed κ r z)
  | s => s
def imageV (κ : Slot c → Key32) : (s : Spot c) → (image κ s).V ≃ s.V
  | .hid _ (.dig _) | .hid _ (.mac _) | .hid _ (.val _) | .dig _ | .mac _ | .front _ | .back _ => .refl _
def last (κ : Slot c → Key32) : (s : Spot c) → Prog (Spot c) Spot.V s.V
  | .hid r (.val z) => if cut z = 0 then call (R := Spot.V) (.back (rekeyed κ r z)) else split (.val (rekeyed κ r z))
  | s => imageV κ s <$> call (R := Spot.V) (image κ s)
def Placed : Spot c → Prop | .hid _ z => Shaped c z.inp ∧ z.inp.2.head? = some zeroKey | _ => True
theorem cut_shaped {z : Inp} (h : Shaped c z) : cut z = 0 := by
  unfold cut
  split_ifs with a b
  · obtain ⟨l, p⟩ := z
    rcases a with rfl | rfl
    · exact absurd h (plain_label (l := "coin") (by decide))
    · exact absurd h (plain_label (l := "degree") (by decide))
  · obtain ⟨l, p⟩ := z
    cases b; exact absurd h (plain_label (l := "lock") (by decide))
  · rfl
theorem lead_zero {n : ℕ} (h : n = 0) (v : Fin n → Fq) (s : Stream) : lead v s = s := by
  funext i; unfold lead; rw [dif_neg (by omega)]
theorem flat_lead (z : Inp) (v : Fin (cut z) → Fq) (s : Stream) : (fun i : Fin (cut z) => flat (lead v s) i) = v := by
  funext i
  have := cut_le z
  unfold flat lead
  rw [dif_pos (by omega), dif_pos i.2]
instance (s : Spot c) : MeasurableSpace s.V := ⊤
instance (s : Spot c) : DiscreteMeasurableSpace s.V := ⟨fun _ => trivial⟩
instance (s : Spot c) : Countable s.V := by rcases s with _ | _ | _ | _ | ⟨_, _ | _ | _⟩ <;> infer_instance
instance (s : Seat c) : DiscreteMeasurableSpace s.V := ⟨fun _ => trivial⟩
instance (s : Seat c) : Countable s.V := by rcases s with (_ | _ | _) | _ <;> infer_instance
theorem parts_same {p : Reads c α} (h : Blind p) (κ : Slot c → Key32) (φ : α → ℝ≥0∞) :
    mean (lazy Spot.law (((p.via first).via (withKeys κ)).via (split (c := c))) fun _ => none) φ =
      mean (lazy Spot.law ((plainly p).via (last κ)) fun _ => none) φ := by
  refine (drawn _ _ _ Spot.law _ φ).trans (Eq.trans (congrArg (lintegral _) (funext fun u => ?_)) (drawn _ _ _ Spot.law _ φ).symm)
  let a : (x : Use c) → x.V := fun x => match x with
    | (.dig z, _) => u (.dig z) | (.mac z, _) => u (.mac z) | (.front z, _) => u (.front z)
    | (.back z, _) => lead (u (.front z)) (u (.back z))
    | (.hid r (.dig z), _) => u (.dig (rekeyed κ r z)) | (.hid r (.mac z), _) => u (.mac (rekeyed κ r z))
    | (.hid r (.val z), _) => lead (u (.front (rekeyed κ r z))) (u (.back (rekeyed κ r z)))
  let b : (x : Use c) → x.V := fun x => match x with
    | (.back z, _) => u (.back z)
    | x => a x
  rw [via_via, via_via, plainly, via_via, fixed_via u (w := a), fixed_via u (w := b), h.fixed (w' := b)]
  · rintro ⟨_ | _ | _ | z | ⟨_, _ | _ | _⟩, _⟩ <;> first | rfl | exact lead_lead ..
  · rintro ⟨_ | _ | _ | _ | ⟨r, _ | _ | z⟩, _⟩
    any_goals rfl
    rw [via_call, last]
    split_ifs with e
    · exact congrArg PMF.pure (lead_zero (n := cut (rekeyed κ r z)) e ..).symm
    · rfl
  · rintro ⟨_ | _ | z | _ | ⟨_, _ | _ | _⟩, _⟩
    any_goals rfl
    exact congrArg PMF.pure (flat_lead ..)
/-- An input at which the function was read holds the hidden key of its pair in some run. -/
def Hit (κ : Slot c → Key32) (U : Spot c → Prop) : Prop := ∃ z ∈ opened U, ∃ r, z.2.head? = some (ofFn (κ (slotOf r z)))
theorem meets_cases {κ : Slot c → Key32} {T : Common.Tab Spot.V} (h : Meets (image κ) Placed T) : Stray (T · ≠ none) ∨ Hit κ (T · ≠ none) := by
  by_contra no
  obtain ⟨st, hit⟩ := not_or.1 no
  have placed {r z} (t : T (.hid r z) ≠ none) : Shaped c z.inp ∧ z.inp.2.head? = some zeroKey := by_contra fun n => st ⟨r, z, t, .inl n⟩
  have met {r} {z : Point} (t : T (.hid r z) ≠ none) (u : T (.dig (rekeyed κ r z.inp)) ≠ none ∨ T (.mac (rekeyed κ r z.inp)) ≠ none ∨
      T (.back (rekeyed κ r z.inp)) ≠ none) : False := by
    have ne : z.inp.2 ≠ [] := fun e => by have := (placed t).2; rw [e] at this; cases this
    have e := pairOf_key (c := c) z.inp (ofFn (κ (slotOf r z.inp))) ne
    refine hit ⟨rekeyed κ r z.inp, ⟨?_, u⟩, r, ?_⟩
    · unfold Shaped rekeyed; rw [e]; exact (placed t).1
    · have : slotOf r (rekeyed κ r z.inp) = slotOf r z.inp := slotOf_congr r e
      rw [this]; rfl
  have same {r r'} {z z' : Inp} (a : z.2.head? = some zeroKey) (b : z'.2.head? = some zeroKey) (e : rekeyed κ r z = rekeyed κ r' z') : z = z' := by
    obtain ⟨l, _ | ⟨x, p⟩⟩ := z <;> obtain ⟨l', _ | ⟨x', p'⟩⟩ := z' <;> cases a <;> cases b
    simp only [rekeyed, Prod.mk.injEq, List.cons.injEq, List.tail_cons] at e
    rw [e.1, e.2.2]
  rcases h with ⟨s, t, n⟩ | ⟨s, s', ne, t, t', e⟩
  · cases s <;> first | exact n True.intro | exact n (placed t)
  have two {r r' z} (t : T (.hid r z) ≠ none) (t' : T (.hid r' z) ≠ none) (ne : Spot.hid r z ≠ .hid r' z) : False :=
    st ⟨r, z, t, .inr ⟨r', fun e => ne (e ▸ rfl), t'⟩⟩
  rcases s with z | z | z | z | ⟨r, z | z | z⟩ <;> rcases s' with y | y | y | y | ⟨r', y | y | y⟩ <;> simp only [image] at e
  all_goals first
    | exact ne e
    | (cases e; first | exact met t (.inl t') | exact met t (.inr (.inl t')) | exact met t (.inr (.inr t'))
                      | exact met t' (.inl t) | exact met t' (.inr (.inl t)) | exact met t' (.inr (.inr t)))
    | (obtain rfl := same (placed t).2 (placed t').2 (by injection e); exact two t t' ne)
    | cases e
theorem key_guess {K W : Type} [Fintype (K → W)] [Nonempty (K → W)] [Fintype W] [Nonempty W] (b : K) (P : W → Prop) (h : ∀ v w, P v → P w → v = w) :
    mean (unif (K → W)) (fun κ => ind (P (κ b))) ≤ (Fintype.card W : ℝ≥0∞)⁻¹ := by
  rw [resample b, mean_comm]
  refine mean_le _ fun κ _ => ?_
  simp only [update_self]
  by_cases e : ∃ w, P w
  · obtain ⟨w, e⟩ := e
    exact (mean_mono _ fun v _ => ind_mono (p' := v = w) fun t => h v w t e).trans (by rw [mean_ind_eq, unif_apply])
  · exact mean_le _ fun v _ => (ind_neg fun t => e ⟨v, t⟩).le.trans bot_le
theorem key_card : (Fintype.card Key32 : ℝ≥0∞)⁻¹ = (2 ^ 256)⁻¹ := by
  rw [show Fintype.card Key32 = 256 ^ 32 by simp, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem union_le {ι β : Type} (s : Finset ι) (μ : PMF β) (E : ι → β → Prop) {ε : ℝ≥0∞} (h : ∀ i, mean μ (fun b => ind (E i b)) ≤ ε) :
    mean μ (fun b => ind (∃ i ∈ s, E i b)) ≤ #s * ε :=
  (mean_ind_exists_le ..).trans ((sum_le_sum fun i _ => h i).trans (by rw [sum_const, nsmul_eq_mul]))
theorem hit_chance [Fintype (Slot c → Key32)] [Nonempty (Slot c → Key32)] {U : Spot c → Prop} {Q : ℕ} (h : (opened U).encard ≤ Q) :
    mean (unif (Slot c → Key32)) (fun κ => ind (Hit κ U)) ≤ Q * c.runs * (2 ^ 256)⁻¹ := by
  have hf := Set.finite_of_encard_le_coe h
  have hc : hf.toFinset.card ≤ Q := by rw [hf.encard_eq_coe_toFinset_card] at h; exact_mod_cast h
  refine (mean_mono _ fun κ _ => ind_mono fun ⟨z, hz, r, e⟩ => ?_).trans ((union_le (hf.toFinset ×ˢ (univ : Finset (Fin c.runs))) _
    (fun x κ => x.1.2.head? = some (ofFn (κ (slotOf (c := c) x.2 x.1)))) fun x => (key_guess (slotOf (c := c) x.2 x.1)
      (fun v : Key32 => x.1.2.head? = some (ofFn v)) fun v w t u => List.ofFn_injective (Option.some.inj (t.symm.trans u))).trans_eq key_card).trans ?_)
  · rw [card_product, card_univ, Fintype.card_fin, Nat.cast_mul]
    gcongr
  · exact ⟨(z, r), mem_product.2 ⟨hf.mem_toFinset.2 hz, mem_univ _⟩, e⟩

theorem _root_.Refine.GyreHelpedBatch.Play.Hashed.keysApart_of (A : CodeMid) : KeysApart := by
  intro _ c named count n B Q Qc Qb Rk E a hB
  set p := mid named count n B with hp
  let φ (y : Prop × Trace c) := ind (Flagged y)
  have blind : Blind p := fun ω => (run_blind ω _ B _ _).bind fun _ => trivial
  have path : Path p [] fun y L => (Stray (· ∈ L) → y.2.twice) ∧ (opened (· ∈ L)).encard ≤ Q := fun ω =>
    (run_path ω _ B hB.hash _ (t := .empty) (L := []) ⟨fun _ => by simp [Trace.empty], fun ⟨_, _, h, _⟩ => by cases h⟩).bind
      fun _ L ⟨h1, h2⟩ => ⟨h1.2, h2.trans (by simp [opened])⟩
  let G := (p.via first).via toSeat
  have fx (γ : (z : Seat c) → z.V) : Common.fixed γ G = Common.fixed (fun x : Use c => valueOf γ x.1) p := by
    rw [show G = p.via fun x => (first x).via toSeat from via_via ..]
    refine fixed_via γ (fun x => ?_) p
    rcases x with ⟨_ | _ | _ | _ | ⟨r, z | z | z⟩, _⟩
    any_goals rfl
    all_goals
      have t : γ (.inr (seatOf r z)) = γ (.inr ((slotOf r z).1, (slotOf r z).2.1.val, (slotOf r z).2.2.val)) := by
        generalize seatOf_eq r z = e; revert e; generalize seatOf r z = s; rintro rfl; rfl
      simp only [valueOf]
      rw [t]; rfl
  have top : ENNReal.ofReal (chance (game named count n B)) ≤ mean (lazy Seat.law G fun _ => none) φ := by
    refine ENNReal.ofReal_toReal_le.trans (iInf_le_of_le (fun γ => mean (Common.fixed γ G) φ) (iInf_le_of_le (measurable_fixed G φ)
      (iInf_le_of_le (fun γ => ?_) (drawn _ _ _ Seat.law G φ).ge)))
    have := A c named count n B γ ind φ ind_le_one fun a b i => ind_mono i
    rw [one_mul, add_zero, mean_ind_true] at this
    show _ ≤ mean (Common.fixed γ G) φ
    rw [fx]
    exact this.trans (congrArg (mean · φ) (lawOf_via _ p)).le
  refine top.trans ?_
  rw [keys_first]
  have each (κ : Slot c → Key32) : mean (lazy Point.law ((p.via first).via (withKeys (fill (fun _ => none) κ))) fun _ => none) φ ≤
      mean (lawWith (ro Spot.law) (plainly p) fun _ => none) fun r => φ r.1 + ind (Hit κ (r.2 · ≠ none)) := by
    rw [show fill (c := c) (fun _ => none) κ = κ from rfl, split_law (c := c) _ (U := fun _ => none) φ fun _ => ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩,
      parts_same blind]
    refine (renamed_le Spot.law (imageV κ) Placed (fun s => ?_) (fun s hs => ?_) (fun _ => ind_le_one _) _ (T := fun _ => none)
      (fun _ _ h => by cases h) fun _ h => absurd rfl h).trans (mean_mono _ fun r hr => ?_)
    · rcases s with _ | _ | _ | _ | ⟨_, _ | _ | _⟩ <;> exact PMF.map_id _
    · rcases s with _ | _ | _ | _ | ⟨r, _ | _ | z⟩
      any_goals rfl
      rw [last, if_pos (cut_shaped (z := z) hs.1)]; rfl
    · split_ifs with m
      · obtain ⟨L, ⟨tw, -⟩, d⟩ := path.support (fun _ h => absurd rfl h) r hr
        rcases meets_cases m with ⟨s, z, t, w⟩ | h
        · rw [show φ r.1 = 1 from ind_pos (.inr (.inr (tw ⟨s, z, d _ t, w.imp_right fun ⟨r', ne, t'⟩ => ⟨r', ne, d _ t'⟩⟩)))]
          exact le_self_add
        · rw [ind_pos h]; exact le_add_self
      · exact le_self_add
  refine (mean_mono _ fun κ _ => each κ).trans ?_
  rw [mean_comm]
  have e : odds (lazyOne p) Flagged = mean (lawWith (ro Spot.law) (plainly p) fun _ => none) fun r => φ r.1 := by
    rw [odds, lazyOne, lawOf, Env.law_map, mean_map, ← lawOf_serve_peek, plainly, serve_via]
    simp only [serve_call]
    rfl
  rw [e, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨L, ⟨-, sz⟩, d⟩ := path.support (fun _ h => absurd rfl h) r hr
  rw [mean_add, mean_const]
  refine add_le_add le_rfl ?_
  exact @hit_chance c (_) (_) _ _ ((Set.encard_le_encard (s := opened (r.2 · ≠ none)) (t := opened (· ∈ L))
    fun z h => ⟨h.1, h.2.imp (d _) (Or.imp (d _) (d _))⟩).trans sz)
end Refine.GyreHelpedBatch.Play.Hashed.Guess
