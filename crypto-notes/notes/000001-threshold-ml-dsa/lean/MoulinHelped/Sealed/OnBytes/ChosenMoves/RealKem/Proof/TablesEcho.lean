import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.DataWide
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesEcho
/-! # A tag of an honest party passes only if it was made, for these laws -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600
variable [Data]

theorem primed_low (B : Caller (Prim.Ans (G := G))) : (primed G 7).chance B =
    (Game.on (belowLaw G) (pure ((), ())) (fun x s => (·, s) <$> lowly x) fun b _ => pure b).chance B := by
  rw [← on_via (ν' := wideLaw G) (fun z => (fun y => y) <$> call (Sum.inl z)) fun p =>
    tools.tables.1 _ _ _ _ _ (belowLaw G) (wideLaw G) Sum.inl (fun _ y => y) p Sum.inl_injective fun _ => PMF.map_id _]
  exact congrArg (fun h => (Game.on (wideLaw G) (pure ((), ())) h fun b _ => pure b).chance B) (funext fun x => funext fun s => by cases x <;> rfl)
theorem tell_run (B) : (learner G).run B () = Hop.play (pure ((), known G)) learning (fun b _ => pure b) B := by
  rw [← aside_alone (learner G).ν (Hop.play ..), alone, via_play]; rfl
theorem echo_step (x : Svc G) (K : Thin G × Learnt G) (T) (t : Mid G) (W : x.Ans × Thin G × Learnt G → Low G Bool) (W' : x.Ans × Mid G → Low G Bool)
    (d : ℝ≥0∞) (nb : ¬ x.bad) (A : Fits' K T t)
    (h : ∀ r s T t, Fits' s T t → lazy (belowLaw G) (W (r, s)) T true ≤ lazy (belowLaw G) (W' (r, t)) T true + d) :
    lazy (belowLaw G) (Law.nest thinning told' x K >>= W) T true ≤
      lazy (belowLaw G) (mid false false false false x t >>= W') T true + (d + (checking x).toNat * .ofReal (1 / 2 ^ 256)) := by
  obtain ⟨⟨K, kn⟩, le⟩ := K
  obtain ⟨⟨rfl, rfl, rfl⟩, e, u⟩ : (t.keys = K ∧ t.knows = kn ∧ t.learnt = le) ∧ _ := A
  have same {P : (Cell G ⊕ Extra G) ⊕ Ora → Prop} (p : Low G x.Ans) (a : Only P p) (f : x.Ans → Mid G) (made) (u : Unread made T)
      (keep : ∀ T z v, P z → Unread made T → Unread made (MoulinMajority.Linking.Guess.put T z v)) (hf : ∀ r, (f r).held = [] ∧ (f r).made = made)
      (l : Law.nest thinning told' x ((t.keys, t.knows), t.learnt) = (fun y => (y, ((f y).keys, (f y).knows), (f y).learnt)) <$> p)
      (r : mid false false false false x t = (fun y => (y, f y)) <$> p) :
      lazy (belowLaw G) (Law.nest thinning told' x ((t.keys, t.knows), t.learnt) >>= W) T true ≤
        lazy (belowLaw G) (mid false false false false x t >>= W') T true + (d + (checking x).toNat * .ofReal (1 / 2 ^ 256)) := by
    rw [l, r, bind_map_left, bind_map_left]
    exact (both_only keep a (fun r T v => h r _ T _ ⟨⟨rfl, rfl, rfl⟩, (hf r).1, (hf r).2 ▸ v⟩) T u).trans (add_le_add le_rfl le_self_add)
  have one : ∀ r : x.Ans, t.held = [] ∧ t.made = t.made := fun _ => ⟨e, rfl⟩
  have once {z : (Cell G ⊕ Extra G) ⊕ Ora} {β} (f : Below G z → β) (n : NoEcho z) : Only NoEcho (.ask z fun y => .ret (f y) : Low G β) := ⟨n, fun _ => trivial⟩
  cases x with
  | ora z | side z => exact same (.ask (.inr z) .ret) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one rfl rfl
  | ask x => exact same (look (.base x)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one rfl (by rw [mid, ask_base])
  | more x =>
    refine same (t.more x) (P := NoEcho) ?_ (fun _ => t) _ u Unread.put one ?_ rfl
    · cases x <;> simp only [Mid.more] <;> (try split_ifs) <;> exact ⟨trivial, fun _ => trivial⟩
    · cases x with
      | half k a b y => simp only [Law.nest, thinning, Prog.serve, told', learning, Mid.more]; split_ifs <;> rfl
      | _ => rfl
  | key p | hedge i => exact same (pure _) (P := NoEcho) trivial (fun _ => t) _ u Unread.put one rfl rfl
  | kem c x =>
    cases x with
    | encaps j m => exact same (peek (.made j m)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun y => { t with knows := (c, j, y) :: t.knows }) _ u Unread.put one rfl rfl
    | secret j y =>
      by_cases o : c = some j ∨ (c, j, y) ∈ t.knows
      · exact same (peek (.secret j y)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun k => { t with learnt := ((j, y), k) :: t.learnt }) _ u Unread.put one
          (by simp only [Law.nest, thinning, if_pos o]; rfl) (by simp only [mid, Mid.kem, if_pos o])
      · exact same (pure 0) (P := NoEcho) trivial (fun _ => t) _ u Unread.put one (by simp only [Law.nest, thinning, if_neg o]; rfl) (by simp only [mid, Mid.kem, if_neg o]; rfl)
  | wish i x =>
    have l : Law.nest thinning told' (.wish i x) ((t.keys, t.knows), t.learnt) = (·, (t.keys, t.knows), t.learnt) <$> (x.prim i t.keys).via lowly := by
      show _ <$> Prog.serve _ (_ <$> _) _ = _
      rw [MoulinHelped.Threshold.serve_map', serve_told (plain_prim ..)]; simp only [Functor.map_map]
    rcases x with ⟨κ, x⟩ | c | ⟨w, t', j⟩ | ⟨j, y, rid, out, R⟩ | ⟨w, th⟩ | ⟨ps, ρ, ρ'⟩ | ⟨y, ρ⟩
    rotate_left
    · exact same (look (.base (.hash (.part c.bytes)))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩
        (fun y => { t with seen := (.inr (.inr (.inl c)), y) :: t.seen, took := List.ofFn c.of ++ t.took }) _ u Unread.put one l rfl
    · exact same (peek (.sent i w t' j)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun c => { t with
        sends := ((i, w, t', j), c) :: t.sends
        early := t.early || decide (j ∉ G.corrupt ∧ (t.sends.lookup (i, w, t', j)).isNone ∧ c ∈ t.took) }) _ u Unread.put one l rfl
    · refine same (t.runKey i j y rid R >>= fun k => look (.base (.streams k (nums y R (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2))) >>= fun v =>
          t.pad i j y rid (if out then (i, j) else (j, i)) R >>= fun w => pure (update v .online w)) (P := NoEcho)
        ((only_run ..).bind fun _ => ⟨trivial, fun _ => (only_late ..).bind fun _ => trivial⟩) (fun _ => { t.note rid true with roles := (rid, R) :: t.roles }) _ u Unread.put one
        (l.trans (congrArg _ ((Hop.via_bind ..).trans (congr (congrArg _ (low_run ..)) (funext fun _ => (Hop.via_bind ..).trans (congrArg _ (funext fun _ =>
          (Hop.via_bind ..).trans (congr (congrArg _ (low_late ..)) rfl)))))))) ?_
      simp only [mid, Mid.wish, Bool.false_eq_true, false_and, if_false, _root_.map_bind]; rfl
    · refine same (look (.seeds i w th) >>= fun y => peek (.base (.source (y 0))) >>= fun k => wideOf <$> peek (.base (.wide k))) (P := NoEcho) ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
        (fun _ => t.note th true) _ u Unread.put one l ?_
      simp only [mid, Mid.wish, Bool.false_eq_true, false_and, if_false]; rfl
    · exact same (peek (.base (.context ps ρ ρ'))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l rfl
    · exact same (peek (.base (.cohort y ρ))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun v => { t with seen := (.inr (.inr (.inr (y, ρ))), widened v) :: t.seen }) _ u Unread.put one l rfl
    cases x with
    | ora z => exact same (.ask (.inr z) .ret) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l rfl
    | hash x => exact same (look (.base (.hash x.raw))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun y => { t with seen := (.inl x, y) :: t.seen }) _ u Unread.put one l rfl
    | nonce w => exact same (look (.nonce i w)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun y => { t with seen := (.inr (.inl (i, w)), y) :: t.seen }) _ u Unread.put one l rfl
    | seeds w th =>
      exact same (look (.seeds i w th)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t.note th false) _ u Unread.put one l
        (by simp only [mid, Mid.wish, Mid.want, Bool.false_eq_true, false_and, if_false])
    | pub x =>
      exact same (unspot i κ x <$> look (.base (spot i κ x))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l (by rw [mid, Mid.wish, Mid.want, ask_base]; rfl)
    | runKey j rid =>
      exact same (t.runKey i j (κ j) rid κ.new) (only_run ..) (fun _ => { t.note rid false with names := t.names ++ [((rid, pairOf i j), κ j)] }) _ u Unread.put one
        (l.trans (congrArg _ (low_run ..))) (by simp only [mid, Mid.wish, Mid.want, Bool.false_eq_true, false_and, if_false])
    | tag j v y =>
      exact same (t.echo i κ j true v y) (only_echo t i κ j true v y) (fun _ => { t with made := (κ j, i, j, v, y) :: t.made }) _
        (fun x m => u x fun c => m (.tail _ c)) (Unread.made (x := (κ j, i, j, v, y)) (.head _)) (fun _ => ⟨e, rfl⟩) (l.trans (congrArg _ (low_tag ..))) rfl
    | close l' v S last m =>
      have k : (t.closedBy i κ l' v S).keys = t.keys ∧ (t.closedBy i κ l' v S).knows = t.knows ∧ (t.closedBy i κ l' v S).learnt = t.learnt ∧
          (t.closedBy i κ l' v S).held = [] ∧ (t.closedBy i κ l' v S).made = t.made := by unfold Mid.closedBy; split_ifs <;> exact ⟨rfl, rfl, rfl, e, rfl⟩
      exact same _ (only_close t i κ l' v S last m) (fun _ => t.closedBy i κ l' v S) _ u Unread.put (fun _ => k.2.2.2) (by rw [k.1, k.2.1, k.2.2.1]; exact l)
        (by rw [mid, Mid.wish, Mid.want, if_neg (by simp), close_plain t e])
    | due v S y =>
      have a : (wantPrim i t.keys κ (.due v S y)).via lowly = (fun l => decide (y = total l)) <$> (others S i).mapM fun j => t.mark i κ .view j false v :=
        (Hop.via_map ..).trans (congrArg (_ <$> ·) ((via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => low_in t i κ .view j v))))
      exact same _ ((Only.mapM' (fun j => only_mark t i κ .view j false v) _).map _) (fun _ => t) _ u Unread.put one (l.trans (congrArg _ a))
        (by rw [mid, Mid.wish, Mid.want, if_neg (by simp), Functor.map_map])
    | expects v j y =>
      exact same _ ((only_mark t i κ .view j false v).map fun w => decide (y = w)) (fun _ => t) _ u Unread.put one
        (l.trans (congrArg _ ((Hop.via_map ..).trans (congrArg (_ <$> ·) (low_in ..))))) (by rw [mid, Mid.wish, Mid.want, if_neg (by simp), Functor.map_map])
    | deposit rid v S =>
      exact same _ (only_pad t i κ v S) (fun _ => { t.lay i κ v S with
          uses := (v, .inl rid) :: t.uses, named := if (t.named.lookup rid).isSome then t.named else (rid, v) :: t.named })
        _ u Unread.put one (l.trans (congrArg _ (low_pad ..))) (by rw [mid, Mid.wish, Mid.want, if_neg (by simp)]; simp only [lane_plain]; rfl)
    | verdict v S n m y =>
      exact same _ ((only_pad t i κ v S).map fun w => decide (∀ k, Owns S n i k → (y k).2 + ((m + w) k).2 = 0)) (fun _ => t.lay i κ v S) _ u Unread.put one
        (l.trans (congrArg _ ((Hop.via_map ..).trans (congrArg (_ <$> ·) (low_pad ..)))))
        (by rw [mid, Mid.wish, Mid.want, if_neg (by simp), Functor.map_map]; simp only [lane_plain, Bool.false_eq_true, if_false, add_zero]; rfl)
    | padded v S n own m =>
      rw [l, show ((Wish.old κ (Want.padded v S n own m)).prim i t.keys).via lowly = _ from (Hop.via_map ..).trans (congrArg (_ <$> ·) (low_pad t i κ v S)),
        mid, Mid.wish, Mid.want, if_neg (by simp), Mid.padded, lane_plain, Functor.map_map, bind_map_left, LawfulMonad.bind_assoc]
      refine (both_only Unread.put (only_pad t i κ v S) (fun r T w => ?_) T u).trans (add_le_add le_rfl le_self_add)
      dsimp only
      split <;> exact h _ _ T _ ⟨⟨rfl, rfl, rfl⟩, e, w⟩
    | check j v x y =>
      have l' := l.trans (congrArg _ ((Hop.via_map ..).trans (congrArg (_ <$> ·) (low_test t i κ j v x))))
      by_cases c : j ∈ G.corrupt
      · refine same _ (P := NoEcho) (Only.map _ ?_) (fun _ => t) _ u Unread.put one l' (by rw [mid, Mid.wish, Mid.want, if_pos (.inl c), Functor.map_map])
        simp only [Mid.echo, if_pos c]; exact (only_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩
      by_cases m : (κ j, j, i, v, x) ∈ t.made
      · exact same _ (Only.map _ (only_echo t i κ j false v x)) (fun _ => t) _ u (Unread.made (x := (κ j, j, i, v, x)) m) one l'
          (by rw [mid, Mid.wish, Mid.want, if_pos (.inr m), Functor.map_map])
      have n := u (κ j, j, i, v, x) m (marks (κ j) κ.new j i)
      have ee : t.echo i κ j false v x = peek (.echo (κ j) j i (marks (κ j) κ.new j i) v x) := by simp only [Mid.echo, if_neg c]; rfl
      rw [l', mid, Mid.wish, Mid.want, if_neg (not_or.2 ⟨c, m⟩), ee]
      refine (lazy_new _ n).trans_le (le_trans ?_ (le_trans (add_le_add (h false ((t.keys, t.knows), t.learnt) T t ⟨⟨rfl, rfl, rfl⟩, e, u⟩) le_rfl) (add_assoc ..).le))
      rw [← fill_true (W (false, (t.keys, t.knows), t.learnt)) n]
      have price : avg (unif Mac) (fun v => if y = v then 1 else 0) ≤ (checking (G := G) (.wish i (.old κ (.check j v x y)))).toNat * .ofReal (1 / 2 ^ 256) := by
        simp only [avg, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero, checking, Bool.toNat_true, Nat.cast_one, one_mul]
        rw [tsum_eq_single y fun b u => if_neg (Ne.symm u), if_pos rfl]
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
        norm_num
      refine le_trans ?_ (add_le_add le_rfl price)
      refine le_of_le_of_eq (avg_le_avg fun w _ => ?_) (avg_sum (unif Mac) _ _)
      by_cases q : y = w
      · rw [if_pos q]; exact (PMF.coe_le_one _ _).trans le_add_self
      · rw [if_neg q, add_zero]; exact le_of_eq (congrArg (fun b => lazy (belowLaw G) (W (b, (t.keys, t.knows), t.learnt)) _ true) (@decide_eq_false _ (Fintype.decidablePiFintype y w) q))
theorem primed_le (B : Caller (Svc.Ans (G := G))) (c : ℕ) (h : Law.Calls checking (B ()) c) (nb : Law.Calls Svc.bad (B ()) 0) :
    (primed G 7).chance ((learner G).run ((thin G).run B)) ≤ (tables G).chance B + c / 2 ^ 256 := by
  rw [primed_low, tables, staged, chance_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mul_one_div,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have e : Hop.play (pure ((), ())) (fun x s => (·, s) <$> lowly x) (fun b _ => pure b) ((learner G).run ((thin G).run B)) =
      .draw (unif (Keys G)) fun K => (B ()).serve (Law.nest thinning told') ((K, []), known G) >>= fun r => pure r.1 := by
    show Prog.serve _ ((learner G).run _ ()) () >>= _ = _
    rw [serve_const (h := lowly) fun _ => rfl, bind_map_left, tell_run]
    refine (bind_pure _).trans ?_
    show Prog.via _ (Prog.serve learning ((thin G).run B ()) (known G) >>= _) = _
    rw [Hop.via_bind, via_told, thin_play]
    refine congrArg (Prog.draw _) (funext fun K => ?_)
    show Prog.serve told' (Prog.serve thinning (B ()) (K, []) >>= _) (known G) >>= _ = _
    rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]; rfl
  rw [e]
  refine (lazy_drawn _ _ _).trans_le (le_trans ?_ (add_le_add (lazy_drawn _ _ _).ge le_rfl))
  rw [← avg_plus]
  refine avg_le_avg fun K _ => (counted_but (Rel := Fits') echo_step (B ()) c ((K, []), known G) _ ({ keys := K, learnt := known G } : Mid G) h nb
    ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl⟩).trans (le_of_eq (congrArg (fun q => lazy (belowLaw G) q (fun _ => none) true + _) ?_))
  exact congrArg _ (funext fun r => by simp)
theorem echoes : Echoes := fun _ B n h nb => primed_le B n h nb
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
