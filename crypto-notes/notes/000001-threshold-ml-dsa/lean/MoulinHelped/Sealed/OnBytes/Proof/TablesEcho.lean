import MoulinHelped.Sealed.OnBytes.Proof.TablesKeys
/-! # A tag of an honest party passes only if it was made -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinHelped.Threshold
open scoped ENNReal
variable {G : Setup} {V α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

theorem counted_but {Q Z σ τ : Type} {R : Q → Type} {W : Z → Type} {ν : (z : Z) → PMF (W z)} {h : (x : Q) → σ → Prog Z W (R x × σ)}
    {h' : (x : Q) → τ → Prog Z W (R x × τ)} {o bad : Q → Bool} {ε : ℝ≥0∞} {Rel : σ → Tab W → τ → Prop}
    (step : ∀ x s T t (K : R x × σ → Prog Z W Bool) (K' : R x × τ → Prog Z W Bool) (d : ℝ≥0∞), ¬ bad x → Rel s T t →
      (∀ r s T t, Rel s T t → lazy ν (K (r, s)) T true ≤ lazy ν (K' (r, t)) T true + d) →
      lazy ν (h x s >>= K) T true ≤ lazy ν (h' x t >>= K') T true + (d + (o x).toNat * ε)) (p : Prog Q R Bool) :
    ∀ (n : ℕ) s T t, Law.Calls o p n → Law.Calls bad p 0 → Rel s T t →
      lazy ν (p.serve h s >>= fun r => pure r.1) T true ≤ lazy ν (p.serve h' t >>= fun r => pure r.1) T true + n * ε := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => le_self_add
  | draw q k ih =>
    intro n s T t c c' r
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T).ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b hb => ih b n s T t (c b hb) (c' b hb) r
  | ask x k ih =>
    intro n s T t c c' r
    have e : (n : ℝ≥0∞) * ε = (n - (o x).toNat : ℕ) * ε + (o x).toNat * ε := by rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel c.1]
    show lazy ν ((h x s >>= _) >>= _) T true ≤ lazy ν ((h' x t >>= _) >>= _) T true + _
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, e]
    exact step x s T t _ _ _ (by simpa using c'.1) r fun y s T t r => ih y _ s T t (c.2 y) (by simpa using c'.2 y) r
theorem both_only {Z : Type} {W : Z → Type} {ν : (z : Z) → PMF (W z)} {P : Z → Prop} {I : Tab W → Prop}
    (keep : ∀ T z v, P z → I T → I (MoulinMajority.Linking.Guess.put T z v)) {p : Prog Z W α} (a : Only P p) {K K' : α → Prog Z W Bool} {d : ℝ≥0∞}
    (h : ∀ r T, I T → lazy ν (K r) T true ≤ lazy ν (K' r) T true + d) : ∀ T, I T → lazy ν (p >>= K) T true ≤ lazy ν (p >>= K') T true + d := by
  induction p with
  | ret x => exact h x
  | draw q k ih =>
    intro T i
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T).ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b _ => ih b (a b) T i
  | ask z k ih =>
    exact fun T i => both_ask (ν := ν) (ν' := ν) (z := z) (z' := z) (fun v => v) (PMF.map_id _) Option.map_id' fun v => ih v (a.2 v) _ (keep T z v a.1 i)
theorem Only.mapM' {Z A : Type} {W : Z → Type} {P : Z → Prop} {f : A → Prog Z W α} (a : ∀ x, Only P (f x)) (l : List A) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (a x).bind fun _ => ih.bind fun _ => trivial

def lowly : (x : Prim G) → Low G x.Ans
  | .ora z | .side z => .ask (.inr z) .ret
  | .ask x => look (.base x)
  | .eval u => cellAs u <$> look (cellOf u)
  | .nonce i s => look (.nonce i s)
  | .seeds i s th => look (.seeds i s th)
theorem primed_low (B : Caller (Prim.Ans (G := G))) : (primed G 3).chance B =
    (Game.on (belowLaw G) (pure ((), ())) (fun x s => (·, s) <$> lowly x) fun b _ => pure b).chance B := by
  rw [← on_via (ν' := wideLaw G) (fun z => (fun y => y) <$> call (Sum.inl z)) fun p =>
    tools.tables.1 _ _ _ _ _ (belowLaw G) (wideLaw G) Sum.inl (fun _ y => y) p Sum.inl_injective fun _ => PMF.map_id _]
  exact congrArg (fun h => (Game.on (wideLaw G) (pure ((), ())) h fun b _ => pure b).chance B) (funext fun x => funext fun s => by cases x <;> rfl)
theorem shut_pair {a b : Party G} : Shut (pairOf a b) ↔ ¬ (a ∈ G.corrupt ∨ b ∈ G.corrupt) := by
  unfold pairOf; rcases le_total a b with u | u <;> simp [Shut, u, and_comm]
theorem using_shut {K : Keys G} {u : Keyed G} (h : Shut u.pair) : using' K u = .ask (.eval u) .ret := if_pos h
theorem using_open {K : Keys G} {u : Keyed G} (h : ¬ Shut u.pair) : using' K u = asking (.keyed (K.1 u.pair) u) := if_neg h
variable (s : Mid G)
theorem low_mark (l a b v) : (using' s.keys (.mark l a b v)).via lowly = s.mark l a b v := by
  by_cases h : a ∈ G.corrupt ∨ b ∈ G.corrupt
  · rw [using_open (u := .mark l a b v) fun u => shut_pair.1 u h, Mid.mark, if_pos h]; rfl
  · rw [using_shut (u := .mark l a b v) (shut_pair.2 h), Mid.mark, if_neg h]; rfl
theorem low_echo (a b v e) : (using' s.keys (.echo a b v e)).via lowly = s.echo a b v e := by
  by_cases h : a ∈ G.corrupt ∨ b ∈ G.corrupt
  · rw [using_open (u := .echo a b v e) fun u => shut_pair.1 u h, Mid.echo, if_pos h]; rfl
  · rw [using_shut (u := .echo a b v e) (shut_pair.2 h), Mid.echo, if_neg h]; rfl
theorem lane_plain (rid i v j) : s.lane false rid i v j = if i ∈ G.corrupt ∨ j ∈ G.corrupt then look (.base (.keyed (s.keys.1 (pairOf i j)) (.pad v (pairOf i j))))
    else look (.pad v (pairOf i j)) := by unfold Mid.lane; cases rid <;> simp
theorem low_pad (i : Party G) (v S rid) : (padOf i S fun j => using' s.keys (.pad v (pairOf i j))).via lowly = padOf i S (s.lane false rid i v) :=
  (via_padOf ..).trans (congrArg (padOf i S) (funext fun j => by
    by_cases h : i ∈ G.corrupt ∨ j ∈ G.corrupt
    · rw [using_open (u := .pad v (pairOf i j)) fun u => shut_pair.1 u h, lane_plain, if_pos h]; rfl
    · rw [using_shut (u := .pad v (pairOf i j)) (shut_pair.2 h), lane_plain, if_neg h]; rfl))
theorem ask_base (x : Point G) : s.ask false x = look (.base x) := by
  cases x with
  | cover l y v i => simp only [Mid.ask]; split <;> simp
  | markHash v j i y => simp only [Mid.ask]; split <;> simp
  | _ => rfl
def NoEcho : Cell G ⊕ Ora → Prop | .inl (.echo ..) => False | _ => True
theorem only_mark (l a b v) : Only NoEcho (s.mark l a b v) := by unfold Mid.mark; split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
theorem only_pad (i : Party G) (v S rid) : Only NoEcho (padOf i S (s.lane false rid i v)) :=
  (Only.mapM' (fun j => Only.map _ (by
    rw [lane_plain]; split_ifs <;> exact ⟨trivial, fun _ => trivial⟩)) _).map _
def Unread (made : List (Party G × Party G × Dig × Tagged)) (T : Tab (Below G)) : Prop := ∀ a b v e, (a, b, v, e) ∉ made → T (.inl (.echo a b v e)) = none
theorem Unread.put {made} (T : Tab (Below G)) (z v) (n : NoEcho z) (h : Unread made T) : Unread made (MoulinMajority.Linking.Guess.put T z v) := fun a b w e m => by
  rw [put_ne _ _ fun u => by cases u; exact n]; exact h a b w e m
theorem Unread.made {made} {x : Party G × Party G × Dig × Tagged} (m : x ∈ made) (T : Tab (Below G)) (z v)
    (n : NoEcho z ∨ z = .inl (.echo x.1 x.2.1 x.2.2.1 x.2.2.2)) (h : Unread made T) : Unread made (MoulinMajority.Linking.Guess.put T z v) := fun a b w e u => by
  rw [put_ne _ _ fun c => by cases c; exact n.elim id fun c => by cases c; exact u m]; exact h a b w e u
/-- The state after a first close without ideal seals. -/
def Mid.closedBy (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) : Mid G := if s.Gave l v i then s else
  { s with formed := ((l, v, i), S) :: s.formed, fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Gave l v j).map (v, ·, i) ++ s.fresh }
theorem close_plain (e : s.held = []) (i l v S last m) : s.close false i l v S last m =
    (·, s.closedBy i l v S) <$> ((Want.close l v S last m).prim i s.keys).via lowly := by
  have a (l' : Label) (f g : Party G → Party G) : ((others S i).mapM fun j => using' s.keys (.mark l' (f j) (g j) v)).via lowly =
      (others S i).mapM fun j => s.mark l' (f j) (g j) v := (via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => low_mark s l' _ _ v))
  refine Eq.trans ?_ (congrArg (_ <$> ·) ((Hop.via_bind ..).trans (congr (congrArg _ (a l (fun _ => i) id)) (funext fun give =>
    (Hop.via_bind ..).trans (congr (congrArg _ (a l id fun _ => i)) rfl))))).symm
  rw [Mid.close, _root_.map_bind]
  refine congrArg _ (funext fun give => ?_)
  rw [_root_.map_bind]
  refine congrArg _ (funext fun due => ?_)
  by_cases g : s.Gave l v i <;> cases last <;>
    simp only [Mid.closedBy, g, if_true, if_false, pure_bind, e, Bool.false_eq_true, false_and, List.lookup_nil, Option.elim_none, List.append_nil,
      Hop.via_bind, via_mapM, _root_.map_bind, map_pure] <;> rfl
theorem only_close (i l v S last m) : Only NoEcho (((Want.close l v S last m).prim i s.keys).via lowly) := by
  have a (l' : Label) (f g : Party G → Party G) : Only NoEcho (((others S i).mapM fun j => using' s.keys (.mark l' (f j) (g j) v)).via lowly) := by
    rw [via_mapM]; exact Only.mapM' (fun j => by rw [low_mark]; exact only_mark ..) _
  simp only [Want.prim, Hop.via_bind]
  refine (a l (fun _ => i) id).bind fun _ => (a l id fun _ => i).bind fun _ => ?_
  cases last
  · exact ⟨trivial, fun _ => trivial⟩
  · simp only [if_true, Hop.via_bind, via_mapM]
    exact (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => ⟨trivial, fun _ => trivial⟩
def checking : Svc G → Bool := (· matches .want _ (.check ..))
theorem echo_step (x : Svc G) (K : Keys G × Unit) (T) (t : Mid G) (W : x.Ans × Keys G × Unit → Low G Bool) (W' : x.Ans × Mid G → Low G Bool) (d : ℝ≥0∞)
    (nb : ¬ x.bad) (A : t.keys = K.1 ∧ t.held = [] ∧ Unread t.made T)
    (h : ∀ r s T t, t.keys = s.1 ∧ t.held = [] ∧ Unread t.made T → lazy (belowLaw G) (W (r, s)) T true ≤ lazy (belowLaw G) (W' (r, t)) T true + d) :
    lazy (belowLaw G) (Law.nest thinning (fun x s => (·, s) <$> lowly x) x K >>= W) T true ≤
      lazy (belowLaw G) (mid false false false x t >>= W') T true + (d + (checking x).toNat * .ofReal (1 / 2 ^ 256)) := by
  obtain ⟨K, ⟨⟩⟩ := K
  obtain ⟨rfl, e, u⟩ : t.keys = K ∧ _ := A
  have same {P : Cell G ⊕ Ora → Prop} (p : Low G x.Ans) (a : Only P p) (f : x.Ans → Mid G) (made) (u : Unread made T)
      (keep : ∀ T z v, P z → Unread made T → Unread made (MoulinMajority.Linking.Guess.put T z v))
      (hf : ∀ r, (f r).keys = t.keys ∧ (f r).held = [] ∧ (f r).made = made)
      (l : Law.nest thinning (fun x s => (·, s) <$> lowly x) x (t.keys, ()) = (·, t.keys, ()) <$> p) (r : mid false false false x t = (fun y => (y, f y)) <$> p) :
      lazy (belowLaw G) (Law.nest thinning (fun x s => (·, s) <$> lowly x) x (t.keys, ()) >>= W) T true ≤
        lazy (belowLaw G) (mid false false false x t >>= W') T true + (d + (checking x).toNat * .ofReal (1 / 2 ^ 256)) := by
    rw [l, r, bind_map_left, bind_map_left]
    exact (both_only keep a (fun r T v => h r _ T _ ⟨(hf r).1, (hf r).2.1, (hf r).2.2 ▸ v⟩) T u).trans (add_le_add le_rfl le_self_add)
  have one : ∀ r : x.Ans, t.keys = t.keys ∧ t.held = [] ∧ t.made = t.made := fun _ => ⟨rfl, e, rfl⟩
  cases x with
  | ora z | side z => exact same (.ask (.inr z) .ret) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one rfl rfl
  | ask x => exact same (look (.base x)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one rfl (by rw [mid, ask_base])
  | key p | hedge i => exact same (pure _) (P := NoEcho) trivial (fun _ => t) _ u Unread.put one rfl rfl
  | want i x =>
    have hi : i ∉ G.corrupt := by simpa [Svc.bad] using nb
    have l : Law.nest thinning (fun x s => (·, s) <$> lowly x) (.want i x) (t.keys, ()) = (·, t.keys, ()) <$> (x.prim i t.keys).via lowly := by
      show _ <$> Prog.serve _ (_ <$> _) () = _
      rw [serve_map', serve_const fun _ => rfl]; simp only [Functor.map_map]
    cases x with
    | ora z => exact same (.ask (.inr z) .ret) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l rfl
    | hash x => exact same (look (.base (.hash x.raw))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun y => { t with seen := (.inl x, y) :: t.seen }) _ u Unread.put one l rfl
    | nonce w => exact same (look (.nonce i w)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun y => { t with seen := (.inr (i, w), y) :: t.seen }) _ u Unread.put one l rfl
    | seeds w th => exact same (look (.seeds i w th)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l rfl
    | pub x => exact same (look (.base x)) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l (by rw [mid, Mid.want, ask_base])
    | runKey j rid =>
      by_cases c : i ∈ G.corrupt ∨ j ∈ G.corrupt
      · rw [Want.prim, using_open (u := .run rid (pairOf i j)) fun u => shut_pair.1 u c] at l
        exact same (look (.base (.keyed (t.keys.1 (pairOf i j)) (.run rid (pairOf i j))))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l (by rw [mid, Mid.want, if_pos c])
      · rw [Want.prim, using_shut (u := .run rid (pairOf i j)) (shut_pair.2 c)] at l
        exact same (look (.key rid (pairOf i j))) (P := NoEcho) ⟨trivial, fun _ => trivial⟩ (fun _ => t) _ u Unread.put one l (by rw [mid, Mid.want, if_neg c])
    | tag j v y =>
      refine same (t.echo i j v y) (P := fun z => NoEcho z ∨ z = .inl (.echo i j v y)) ?_ (fun _ => { t with made := (i, j, v, y) :: t.made }) _
        (fun a b w e m => u a b w e fun c => m (.tail _ c)) (Unread.made (x := (i, j, v, y)) (.head _)) (fun _ => ⟨rfl, e, rfl⟩)
        (l.trans (congrArg _ (low_echo ..))) rfl
      unfold Mid.echo; split_ifs
      exacts [⟨.inl trivial, fun _ => trivial⟩, ⟨.inr rfl, fun _ => trivial⟩]
    | close l' v S last m =>
      refine same _ (only_close t i l' v S last m) (fun _ => t.closedBy i l' v S) _ u Unread.put (fun _ => ?_) l
        (by rw [mid, Mid.want, if_neg (by simp), close_plain t e])
      unfold Mid.closedBy; split_ifs <;> exact ⟨rfl, e, rfl⟩
    | due v S y =>
      have a : ((Want.due v S y).prim i t.keys).via lowly = (fun l => decide (y = total l)) <$> (others S i).mapM fun j => t.mark .view j i v :=
        (Hop.via_map ..).trans (congrArg (_ <$> ·) ((via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => low_mark t .view j i v))))
      exact same _ ((Only.mapM' (fun j => only_mark t .view j i v) _).map _) (fun _ => t) _ u Unread.put one (l.trans (congrArg _ a))
        (by rw [mid, Mid.want, if_neg (by simp), Functor.map_map])
    | expects v j y =>
      exact same _ ((only_mark t .view j i v).map fun w => decide (y = w)) (fun _ => t) _ u Unread.put one
        (l.trans (congrArg _ ((Hop.via_map ..).trans (congrArg (_ <$> ·) (low_mark ..))))) (by rw [mid, Mid.want, if_neg (by simp), Functor.map_map])
    | deposit rid v S =>
      exact same _ (only_pad t i v S (some rid)) (fun _ => { t with uses := (v, .inl rid) :: t.uses, named := if (t.named.lookup rid).isSome then t.named else (rid, v) :: t.named })
        _ u Unread.put one (l.trans (congrArg _ (low_pad ..))) (by rw [mid, Mid.want, if_neg (by simp)]; exact congrArg (_ <$> padOf i S ·) (funext fun j => by simp only [lane_plain]))
    | verdict v S n m y =>
      exact same _ ((only_pad t i v S none).map fun w => decide (∀ k, Owns S n i k → (y k).2 + ((m + w) k).2 = 0)) (fun _ => t) _ u Unread.put one
        (l.trans (congrArg _ ((Hop.via_map ..).trans (congrArg (_ <$> ·) (low_pad ..))))) (by rw [mid, Mid.want, if_neg (by simp), Functor.map_map]; simp)
    | padded v S n own m =>
      rw [l, show ((Want.padded v S n own m).prim i t.keys).via lowly = _ from (Hop.via_map ..).trans (congrArg (_ <$> ·) (low_pad t i v S none)),
        mid, Mid.want, if_neg (by simp), Mid.padded, Functor.map_map, bind_map_left, LawfulMonad.bind_assoc]
      refine (both_only Unread.put (only_pad t i v S none) (fun r T w => ?_) T u).trans (add_le_add le_rfl le_self_add)
      dsimp only
      split <;> exact h _ _ T _ ⟨rfl, e, w⟩
    | check j v x y =>
      have l' := l.trans (congrArg _ ((Hop.via_map ..).trans (congrArg (_ <$> ·) (low_echo t j i v x))))
      by_cases c : j ∈ G.corrupt
      · refine same _ (P := NoEcho) (Only.map _ ?_) (fun _ => t) _ u Unread.put one l' (by rw [mid, Mid.want, if_pos (.inl c), Functor.map_map])
        rw [Mid.echo, if_pos (.inl c)]; exact ⟨trivial, fun _ => trivial⟩
      by_cases m : (j, i, v, x) ∈ t.made
      · refine same _ (P := fun z => NoEcho z ∨ z = .inl (.echo j i v x)) (Only.map _ ?_) (fun _ => t) _ u (Unread.made (x := (j, i, v, x)) m) one l'
          (by rw [mid, Mid.want, if_pos (.inr m), Functor.map_map])
        unfold Mid.echo; split_ifs
        exacts [⟨.inl trivial, fun _ => trivial⟩, ⟨.inr rfl, fun _ => trivial⟩]
      have n := u j i v x m
      rw [l', mid, Mid.want, if_neg (not_or.2 ⟨c, m⟩), Mid.echo, if_neg (not_or.2 ⟨c, hi⟩)]
      refine (lazy_new _ n).trans_le (le_trans ?_ (le_trans (add_le_add (h false (t.keys, ()) T t ⟨rfl, e, u⟩) le_rfl) (add_assoc ..).le))
      rw [← fill_true (W (false, t.keys, ())) n]
      have price : avg (unif Mac) (fun v => if y = v then 1 else 0) ≤ (checking (G := G) (.want i (.check j v x y))).toNat * .ofReal (1 / 2 ^ 256) := by
        simp only [avg, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero, checking, Bool.toNat_true, Nat.cast_one, one_mul]
        rw [tsum_eq_single y fun b u => if_neg (Ne.symm u), if_pos rfl]
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
        norm_num
      refine le_trans ?_ (add_le_add le_rfl price)
      refine le_of_le_of_eq (avg_le_avg fun w _ => ?_) (avg_sum (unif Mac) _ _)
      by_cases q : y = w
      · rw [if_pos q]; exact (PMF.coe_le_one _ _).trans le_add_self
      · rw [if_neg q, add_zero]; exact le_of_eq (congrArg (fun b => lazy (belowLaw G) (W (b, t.keys, ())) _ true) (decide_eq_false q))
theorem primed_le (B : Caller (Svc.Ans (G := G))) (c : ℕ) (h : Law.Calls checking (B ()) c) (nb : Law.Calls Svc.bad (B ()) 0) :
    (primed G 3).chance ((thin G).run B) ≤ (tables G).chance B + c / 2 ^ 256 := by
  rw [primed_low, thin_on, tables, staged, chance_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mul_one_div,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (lazy_drawn _ _ _).trans_le (le_trans ?_ (add_le_add (lazy_drawn _ _ _).ge le_rfl))
  rw [← avg_plus]
  refine avg_le_avg fun K _ => (counted_but (Rel := fun (s : Keys G × Unit) T (t : Mid G) => t.keys = s.1 ∧ t.held = [] ∧ Unread t.made T) echo_step (B ()) c (K, ()) _
    ({ keys := K } : Mid G) h nb
    ⟨rfl, rfl, fun _ _ _ _ _ => rfl⟩).trans (le_of_eq (congrArg (fun q => lazy (belowLaw G) q (fun _ => none) true + _) ?_))
  exact congrArg _ (funext fun r => by simp)
end MoulinHelped.Sealed.OnBytes
