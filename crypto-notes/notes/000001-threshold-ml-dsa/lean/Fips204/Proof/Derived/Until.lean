import Fips204.Proof.Derived.Search
/-! # The step from Game 1 to the ideal game and back, with the forger's calls priced as a search -/
noncomputable section
namespace Fips204.Derived
open Common Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {α β γ σ τ Q : Type} {A : Q → Type} {strong full : Bool} {G : Bytes → ℕ → Fin 256} {b : Bound} {T : Table} {l : Seen}

/-- Two hosts that agree until the left one's state is bad. -/
theorem run_until {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)} {Inv : σ → τ → Prop} {B : σ → Prop}
    (stay : ∀ x s, B s → ∀ r ∈ (h x s).support, B r.2)
    (hh : ∀ x s t, Inv s t → Both (fun r r' => B r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 0 (h x s) (h' x t))
    (p : Prog Q A α) {s : σ} {t : τ} (hs : Inv s t) :
    Both (fun r r' => B r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 0 (lawWith h p s) (lawWith h' p t) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact Both.pure (.inr ⟨rfl, hs⟩)
  | hs β l k ih =>
    rw [lawWith_sample_seq, lawWith_sample_seq, ← add_zero 0]
    exact (Both.refl l).bind fun a a' e => e ▸ ih a hs
  | hc x k ih =>
    rw [lawWith_call_seq, lawWith_call_seq, ← add_zero 0]
    refine (hh x s t hs).bind fun r r' e => e.elim (fun bad => both_all _ fun a ha _ => .inl (lawWith_inv stay _ bad a ha)) fun e => ?_
    rw [← e.1]; exact ih r.1 e.2
theorem stay_host (x : Bytes ⊕ Bytes) (s : State) (T : Table) (h : Bad b s.2) :
    ∀ r ∈ (run (hostL G b x s) T).support, Bad b r.1.2.2 := by
  intro r hr
  cases x <;> obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
  exacts [h, bad_stays (realSign G b _ _) h a ha]
theorem bad_forward (p : LongProg Bool) (q : PMF (Prop × Table)) (h : Bad b l) :
    Coupled (fun r' r => r'.1 → r.1.1 = true ∨ Bad b r.1.2) 1 0 q (run (p.serve logAll l) T) :=
  .of_forall _ fun a ha _ _ => .inr (bad_stays p h a ha)
theorem bad_back (p : LongProg Bool) (q : PMF (Prop × Table)) (h : Bad b l) :
    Coupled (fun r r' => r.1.1 = true ∧ ¬ Bad b r.1.2 → r'.1) 1 0 (run (p.serve logAll l) T) q :=
  never _ (fun a ha _ w => absurd (bad_stays p h a ha) w.2) _
theorem mem_runL {p : LongProg α} {r} (h : r ∈ (runL p l T).support) : (r.1.1, r.2) ∈ (run p T).support := by
  rw [← forget (l := l), PMF.mem_support_map_iff]; exact ⟨r, h, rfl⟩

/-- The key, equal tables, and the standard's log is the encoded log of the ideal signer. -/
def Agree (full : Bool) (k : Key) (K : Bytes) (t : Long) (u : State × Table) (u' : IdealLog × Table) : Prop :=
  u.1.1.1 = (k.shownKey full, skEncode ml65 (k.secret K (first t 64))) ∧ u.2 = u'.2 ∧ u.2 k.pk = some t ∧
    u.1.1.2 = u'.1.map (fun e => (e.1, e.2.map encodeSig)) ∧ ∀ e ∈ u'.1, ∀ s ∈ e.2, Valid s
variable (hb : b.ball ≤ 256) {k : Key} (h : k.Fits G b) {K : Bytes} (hK : K.length = 32) {t : Long}
  {u : State × Table} {u' : IdealLog × Table} (i : Agree full k K t u u')
include i in
theorem hash_until (y : Bytes) (f : Long → γ) :
    Both (fun r r' => Bad b r.2.1.2 ∨ r.1 = r'.1 ∧ Agree full k K t r.2 r'.2) 0
    ((run ((fun o => (f o, u.1)) <$> call y) u.2).map fun r => (r.1.1, r.1.2, r.2))
    ((run ((fun o => (f o, u'.1)) <$> call y) u'.2).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [run, run, lawWith_map, lawWith_map, lawWith_call, lawWith_call, ← i.2.1]
  refine (((Both.refl _).supp.mono ?_ le_rfl).map).map
  rintro r _ ⟨rfl, s, -⟩
  refine .inr ⟨rfl, i.1, rfl, ?_, i.2.2.2⟩
  obtain ⟨e, v⟩ := mem_ro _ s
  have e : r.2 = upd u.2 y r.1 := e
  show r.2 k.pk = _
  rw [e]
  by_cases x : k.pk = y
  · subst x; rw [upd_self, v t i.2.2.1]
  · rw [upd_ne _ x, i.2.2.1]
include hb h hK i in
theorem sign_until' (m : Bytes) (f : Option Bytes → γ) (f' : Option Sig → γ)
    (e : ∀ s : Option Sig, (∀ x ∈ s, Valid x) → f (s.map encodeSig) = f' s) :
    Both (fun r r' => Bad b r.2.1.2 ∨ r.1 = r'.1 ∧ Agree full k K t r.2 r'.2) 0
    ((run ((fun r => (f r.1, (u.1.1.1, (m, r.1) :: u.1.1.2), r.2)) <$> (realSign G b u.1.1.1.2 m).serve logAll u.1.2) u.2).map
      fun r => (r.1.1, r.1.2, r.2))
    ((run ((fun s => (f' s, (m, s) :: u'.1)) <$> Stock.sign short 55 b.tries k.a k.s m) u'.2).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [run, run, lawWith_map, lawWith_map, ← run, ← runL, realSign, runL_sample, ← i.2.1, ← zero_add 0, i.1]
  refine ((Both.left (Bad := fun _ => False) _ (by simp [ind]) fun rnd _ =>
    (sign_until k hb h hK i.2.2.1 m (List.ofFn rnd)).mono ?_ le_rfl).map).map
  rintro ⟨⟨s₁, l₁⟩, T₁⟩ ⟨s, T₂⟩ (bad | ⟨e₁, w, e₂, v⟩)
  · exact .inl bad
  dsimp only at e₁ e₂ w v ⊢
  subst e₁ e₂
  exact .inr ⟨e s v, rfl, rfl, w _ _ i.2.2.1, by rw [List.map_cons, ← i.2.2.2.1], List.forall_mem_cons.2 ⟨v, i.2.2.2.2⟩⟩
include i in
theorem last_eq' (a : Bytes × Bytes) : lastG strong G b a u.1.1 = verifyP G b call k.pk a.1 a.2 >>= fun v =>
    pure (@decide (v = some true ∧ if strong then (a.1, some a.2) ∉ u.1.1.2 else a.1 ∉ u.1.1.2.map Prod.fst)
      (propDecidable _)) := by
  rw [lastG, realLast, i.1, _root_.map_bind]; rfl
include hb h i in
theorem last_until {m sig ct z hint} (hl : sig.length = 3309) (e : sigDecode ml65 sig = (ct, z, some hint)) :
    Both (Until b fun a _ r' => (a = true ↔ r'.1)) 0 (runL (lastG strong G b (m, sig) u.1.1) u.1.2 u.2)
      (run (idealLast strong (PK.of k.a (toVec k.t)) m (toSig ct z hint) u'.1) u'.2) := by
  obtain ⟨d, c⟩ := encode_decode hl e
  rw [last_eq' i, idealLast, run, lawWith_seq, ← i.2.1]
  refine until_bind (verify_until k hb h m hl e) fun a _ _ r' v => Both.pure (.inr ((@decide_eq_true_iff _ (_)).trans (and_congr v ?_)))
  rw [i.2.2.2.1]
  cases strong
  · simp only [Bool.false_eq_true, if_false, List.map_map]; rfl
  · simp only [if_true]
    refine not_congr ⟨fun x => ?_, fun x => List.mem_map.2 ⟨_, x, by rw [Option.map_some, c]⟩⟩
    obtain ⟨⟨m', s⟩, a, x⟩ := List.mem_map.1 x
    obtain ⟨rfl, y⟩ : m' = m ∧ s.map encodeSig = some sig := Prod.mk.inj x
    obtain ⟨s', rfl, y'⟩ := Option.map_eq_some_iff.1 y
    rwa [← d, ← y', decode_encode (i.2.2.2.2 _ a s' rfl)]
include hb h i in
theorem until_forward (m : Bytes) (s : Sig) : Coupled (fun r' r => r'.1 → r.1.1 = true ∨ Bad b r.1.2) 1 0
    (run (idealLast strong (PK.of k.a (toVec k.t)) m s u'.1) u'.2) (runL (lastG strong G b (m, encodeSig s) u.1.1) u.1.2 u.2) := by
  by_cases v : Valid s
  · obtain ⟨l, e⟩ := decode_of_valid v
    have := (last_until (strong := strong) (m := m) hb h i l e).2
    rw [← (encode_decode l e).1, decode_encode v] at this
    exact this.mono (fun _ _ r w => r.elim .inr fun r => .inl (r.2 w)) le_rfl le_rfl
  · refine never _ (fun a ha c w => absurd ?_ v) _
    simp only [idealLast, accepts_calls, LawfulMonad.bind_assoc, pure_bind, mem_lawWith_seq, mem_lawWith_pure] at ha
    obtain ⟨_, -, _, -, _, -, o, -, rfl⟩ := ha
    exact ⟨by rw [w.1.1.2]; exact length_take (by norm_num) _, w.1.1.1, w.1.2⟩
include hb h i in
theorem until_back (m s : Bytes) : Coupled (fun r r' => r.1.1 = true ∧ ¬ Bad b r.1.2 → r'.1) 1 0
    (runL (lastG strong G b (m, s) u.1.1) u.1.2 u.2) (run (idealLast strong (PK.of k.a (toVec k.t)) m (decodeSig s) u'.1) u'.2) := by
  rcases Classical.em (s.length = 3309 ∧ ∃ ct z hint, sigDecode ml65 s = (ct, z, some hint)) with v | v
  · obtain ⟨l, ct, z, hint, e⟩ := v
    rw [(encode_decode l e).1]
    exact (last_until hb h i l e).1.mono (fun _ _ r w => r.elim (absurd · w.2) fun r => r.1 w.1) le_rfl le_rfl
  · refine never _ (fun a ha c w => absurd ?_ v) _
    have ha := mem_runL ha
    rw [last_eq' i] at ha
    simp only [verifyP, LawfulMonad.bind_assoc, pure_bind, mem_lawWith_seq, mem_lawWith_pure] at ha
    obtain ⟨_, -, _, -, _, -, o, -, x⟩ := ha
    have w := (@of_decide_eq_true _ (_) ((congrArg Prod.fst x).symm.trans w.1)).1
    rw [verifyMu_eq] at w
    split_ifs at w with l
    · cases w
    · refine ⟨not_not.1 (not_or.1 l).2, ?_⟩
      rcases e : sigDecode ml65 s with ⟨ct, z, _ | hint⟩
      · rw [e] at w; cases w
      · exact ⟨_, _, _, rfl⟩

theorem key_until (hs : b.bounded ≤ 1024) : Both (fun r r' => Keyed full G b (r.1.1, r.2) r') (matrixRate G b + keyRate b)
    (runL (realKey full G b) [] fun _ => none) (run (idealKey G b) fun _ => none) := by
  have := key_step (full := full) (G := G) hs good_empty
  rw [← realKey, ← forget (l := []), ← PMF.map_id (run (idealKey G b) _)] at this
  exact ⟨this.1.of_map, this.2.of_map⟩
theorem rates : matrixRate G b + keyRate b + (0 + 0) = .ofReal (matrixFails G b + keyFails b) := by
  rw [keyFails_eq, matrixFails, ← mean_ind, add_zero, add_zero,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (mean_ind_ne_top _ _),
    ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  rfl
theorem playL_eq (B : RealForger) : run (playL strong full G b B) (fun _ => none) =
    (runL (realKey full G b) [] fun _ => none).bind fun k => run ((B k.1.1.1).serve (hostL G b) ((k.1.1, []), k.1.2) >>= fun r =>
      (lastG strong G b r.1 r.2.1).serve logAll r.2.2) k.2 := lawWith_seq ..

section
variable {p : PMF ((Bool × Seen) × Table)} {p' : PMF (Prop × Table)} {e : ℝ}
  (bad : (mean p fun r => ind (Bad b r.1.2)).toReal ≤ e)
include bad
theorem of_forward (c : Coupled (fun r' r => r'.1 → r.1.1 = true ∨ Bad b r.1.2) 1 (matrixRate G b + keyRate b + (0 + 0)) p' p) :
    (mean p' fun r => ind r.1).toReal ≤ (mean p fun r => ind (r.1.1 = true)).toReal + (matrixFails G b + keyFails b + e) := by
  have := c (fun r => ind r.1) (fun r => ind (r.1.1 = true ∨ Bad b r.1.2)) (fun _ => ind_le_one _) fun _ _ r => ind_mono r
  rw [one_mul, rates] at this
  have one := toReal_le_add_ofReal (e := matrixFails G b + keyFails b) (mean_ind_ne_top _ _)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) this
  have cut : (mean p fun r => ind (r.1.1 = true ∨ Bad b r.1.2)) ≤
      (mean p fun r => ind (r.1.1 = true)) + mean p fun r => ind (Bad b r.1.2) := by
    rw [← mean_add]; exact mean_mono _ fun r _ => ind_or_le _ _
  have := toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) cut
  linarith
theorem of_back (c : Coupled (fun r r' => r.1.1 = true ∧ ¬ Bad b r.1.2 → r'.1) 1 (matrixRate G b + keyRate b + (0 + 0)) p p') :
    (mean p fun r => ind (r.1.1 = true)).toReal ≤ (mean p' fun r => ind r.1).toReal + (matrixFails G b + keyFails b + e) := by
  have := c (fun r => ind (r.1.1 = true ∧ ¬ Bad b r.1.2)) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => ind_mono r
  rw [one_mul, rates] at this
  have one := toReal_le_add_ofReal (e := matrixFails G b + keyFails b) (mean_ind_ne_top _ _)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) this
  have cut : (mean p fun r => ind (r.1.1 = true)) ≤
      (mean p fun r => ind (r.1.1 = true ∧ ¬ Bad b r.1.2)) + mean p fun r => ind (Bad b r.1.2) := by
    rw [← mean_add]
    exact mean_mono _ fun r _ => (ind_mono (by tauto)).trans (ind_or_le _ _)
  have := toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) cut
  linarith
end

variable {v : Gains} {N : ℕ}
/-- **Forward.** -/
theorem ideal_le_search (B : IdealForger Parts) (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024)
    (hv : v.Bounds Sum.isLeft (toReal full b.tries G b B)) (hB : Sends Sum.isLeft (toReal full b.tries G b B) N) :
    (if strong then (world G b).suf65 full b.tries B else (world G b).euf65 full b.tries B) ≤
      game1 strong full G b (toReal full b.tries G b B) + (matrixFails G b + keyFails b +
        max 0 (v.search 1 (N * (2 * b.tries + 1) + 5) (ballFails b))) := by
  have bad := bad_le strong full G b hv hB
  refine (ideal_eq b.tries B).trans_le ?_
  rw [game1_eq]
  refine of_forward bad ?_
  rw [playL_eq, run, lawWith_seq, ← one_mul 1]
  refine (key_until hs).2.bind ?_
  rintro _ ⟨⟨_, l⟩, T⟩ ⟨k, K, t, h, hK, -, v, e, rfl⟩
  cases e
  dsimp only
  rw [toReal_eq, k.keyOf_eq h, k.image_eq, k.of_shown, serve_map, bind_map_left, serve_via, ← run, run_serve, run_serve,
    ← one_mul 1]
  refine (run_until (Inv := Agree full k K t) (B := fun u => Bad b u.1.2) (fun x s bad r hr => ?_) (fun x u u' i => ?_) _
    ⟨rfl, rfl, v, rfl, fun _ h => absurd h List.not_mem_nil⟩).2.bind fun r' r e => e.elim
      (fun bad => bad_forward _ _ bad) fun ⟨e, i⟩ => e ▸ until_forward hb h i _ _
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_serve_inv (Inv := fun s _ => Bad b s.2) stay_host _ bad w hw
  unfold under
  rcases x with (y | y) | m <;> simp only [signer, fromReal, hostL, serve_map, serve_call, via_map, via_call, split, split_sign,
    Functor.map_map]
  · exact hash_until i y head
  · exact hash_until i y tail
  · exact sign_until' hb h hK i m (Option.map decodeSig) id decode_map
/-- **Back.** -/
theorem game1_le_search (B : RealForger) (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024)
    (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) :
    game1 strong full G b B ≤ (if strong then (world G b).suf65 full b.tries (toIdeal full b.tries G b B)
      else (world G b).euf65 full b.tries (toIdeal full b.tries G b B)) + (matrixFails G b + keyFails b +
        max 0 (v.search 1 (N * (2 * b.tries + 1) + 5) (ballFails b))) := by
  have bad := bad_le strong full G b hv hB
  refine le_of_le_of_eq ?_ (congrArg (· + _) (ideal_eq b.tries (toIdeal full b.tries G b B)).symm)
  rw [game1_eq, toIdeal_eq]
  refine of_back bad ?_
  rw [playL_eq, run, lawWith_seq, ← one_mul 1]
  refine (key_until hs).1.bind ?_
  rintro ⟨⟨_, l⟩, T⟩ _ ⟨k, K, t, h, hK, -, v, e, rfl⟩
  cases e
  dsimp only
  rw [k.image_eq, k.pkOf_eq, k.of_shown, serve_map, bind_map_left, serve_via, ← run, run_serve, run_serve, ← one_mul 1]
  refine (run_until (Inv := Agree full k K t) (B := fun u => Bad b u.1.2) (fun x s bad r hr => ?_) (fun x u u' i => ?_) _
    ⟨rfl, rfl, v, rfl, fun _ h => absurd h List.not_mem_nil⟩).1.bind fun r r' e => e.elim
      (fun bad => bad_back _ _ bad) fun ⟨e, i⟩ => e ▸ until_back hb h i _ _
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact stay_host _ _ _ bad w hw
  unfold under
  rcases x with y | m <;> simp only [signer, fromIdeal, hostL, serve_map, serve_seq, serve_pure, serve_call, via_map, via_call,
    split, split_sign, Functor.map_map, bind_map_left]
  · have := twice (T := u'.2) y fun o o' => ((Fin.append (head o) (tail o') : Long), u'.1)
    simp only [append_head_tail, run] at this
    rw [this]
    exact hash_until i y id
  · exact sign_until' hb h hK i m id (Option.map encodeSig) fun s _ => rfl
end Fips204.Derived
